/*!
 * \file portfolio_solver.cpp
 * \brief A portfolio solving function that takes a vector of solvers and a
 *        term, and returns check_sat from the first solver that finishes
 * \author Amalee Wilson
 * \author Áron Ricardo Perez-Lopez
 * \date 2021
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include "smt-switch/portfolio_solver.h"

#include <fcntl.h>
#include <poll.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>

#include <array>
#include <cerrno>
#include <csignal>
#include <cstdio>
#include <cstring>
#include <exception>
#include <iostream>
#include <memory>
#include <string>
#include <utility>
#include <vector>

#include "smt-switch/exceptions.h"
#include "smt-switch/smt_defs.h"
#include "smt-switch/solver.h"
#include "smt-switch/solver_enums.h"
#include "smt-switch/solver_utils.h"
#include "smt-switch/sort.h"
#include "smt-switch/term_translator.h"

namespace {

using smt::Result;
using smt::SmtSolver;
using smt::Term;

// What a child writes before closing its pipe: this tag, then for an answer
// one of the result letters, and the explanation or error message.
constexpr char answer_tag = 'a';
constexpr char error_tag = 'e';
constexpr char sat_letter = 's';
constexpr char unsat_letter = 'u';
constexpr char unknown_letter = 'k';

// Writes all of data to fd, as far as the pipe lets it.
void write_all(int fd, const std::string & data)
{
  std::size_t done = 0;
  while (done < data.size())
  {
    ssize_t written = write(fd, &data[done], data.size() - done);
    if (written < 0)
    {
      if (errno == EINTR)
      {
        continue;
      }
      return;
    }
    done += static_cast<std::size_t>(written);
  }
}

// Runs in a child: solves term with solver and reports on fd. Never returns.
[[noreturn]] void solve_and_report(SmtSolver solver, Term term, int fd)
{
  std::string report;
  try
  {
    smt::TermTranslator to_solver(solver);
    solver->assert_formula(to_solver.transfer_term(term, smt::SortKind::BOOL));
    Result result = solver->check_sat();
    report = answer_tag;
    if (result.is_sat())
    {
      report += sat_letter;
    }
    else if (result.is_unsat())
    {
      report += unsat_letter;
    }
    else
    {
      report += unknown_letter;
      report += result.get_explanation();
    }
  }
  catch (const std::exception & e)
  {
    report = error_tag;
    report += e.what();
  }
  catch (...)
  {
    report = error_tag;
    report += "unknown exception";
  }
  write_all(fd, report);
  // Not exit(): the caller's exit handlers and static destructors, and any
  // output it had buffered, belong to the parent.
  _exit(0);
}

struct Child
{
  Child(pid_t child_pid, int child_fd, std::string child_label)
      : pid(child_pid), fd(child_fd), label(std::move(child_label))
  {
  }

  pid_t pid;
  int fd;
  std::string label;
  std::string report = "";
  bool reaped = false;
  int status = 0;
};

// The children of one portfolio_solve call. Kills and reaps every one of
// them however the call ends, so that none outlives it.
class Children
{
 public:
  // Room for count children, so that adding one cannot throw
  explicit Children(std::size_t count) { children_.reserve(count); }
  Children(const Children &) = delete;
  Children & operator=(const Children &) = delete;
  ~Children() { kill_and_reap(); }

  void add(Child child) { children_.push_back(std::move(child)); }
  std::vector<Child> & all() { return children_; }

  void kill_and_reap()
  {
    // Each child leads its own process group, so this also ends any process
    // it started itself.
    for (const Child & child : children_)
    {
      if (!child.reaped)
      {
        kill(-child.pid, SIGKILL);
      }
    }
    for (Child & child : children_)
    {
      if (child.fd >= 0)
      {
        close(child.fd);
        child.fd = -1;
      }
      while (!child.reaped)
      {
        if (waitpid(child.pid, &child.status, 0) >= 0 || errno != EINTR)
        {
          child.reaped = true;
        }
      }
    }
  }

 private:
  std::vector<Child> children_ = {};
};

// Why a child gave no answer, once it has been reaped.
std::string failure(const Child & child)
{
  std::string reason;
  if (!child.report.empty() && child.report[0] == error_tag)
  {
    reason = child.report.substr(1);
  }
  // Not const: macOS's wait macros read the status through an int *.
  else if (int status = child.status; WIFSIGNALED(status))
  {
    reason = "terminated by signal " + std::to_string(WTERMSIG(status)) + " ("
             + strsignal(WTERMSIG(status)) + ")";
  }
  else
  {
    reason = "exited without an answer";
  }
  return child.label + ": " + reason;
}

// Open a pipe whose ends any later exec closes, so that no program another
// child runs holds them. fds receives the read end, then the write end, or
// -1 for both if it fails. Returns 0, or the errno of the call that failed.
int make_cloexec_pipe(std::array<int, 2> & fds)
{
#ifdef __APPLE__
  // macOS has no pipe2, so the flag is set once the pipe exists, which
  // leaves a window where a fork in another thread inherits both ends.
  if (pipe(fds.data()) != 0)
  {
    fds.fill(-1);
    return errno;
  }
  for (int fd : fds)
  {
    if (fcntl(fd, F_SETFD, FD_CLOEXEC) != 0)
    {
      int fcntl_errno = errno;
      close(fds[0]);
      close(fds[1]);
      fds.fill(-1);
      return fcntl_errno;
    }
  }
#else
  if (pipe2(fds.data(), O_CLOEXEC) != 0)
  {
    fds.fill(-1);
    return errno;
  }
#endif
  return 0;
}

}  // namespace

namespace smt {

PortfolioSolver::PortfolioSolver(std::vector<SmtSolver> slvrs, Term trm)
    : solvers(std::move(slvrs)), portfolio_term(std::move(trm))
{
}

Result PortfolioSolver::portfolio_solve()
{
  // Otherwise each child would inherit, and later print, a copy of anything
  // the caller has buffered.
  std::cout.flush();
  std::cerr.flush();
  std::fflush(nullptr);

  Children children(solvers.size());
  for (const SmtSolver & solver : solvers)
  {
    // Everything that can throw comes before the fork, so that no child is
    // left untracked, neither killed nor reaped.
    std::string label = to_string(solver->get_kind());
    std::array<int, 2> fds = { { -1, -1 } };
    if (int pipe_errno = make_cloexec_pipe(fds); pipe_errno != 0)
    {
      throw SystemException(
          std::string("Could not create a pipe for a solver: ")
          + std::strerror(pipe_errno));
    }
    pid_t pid = fork();
    if (pid < 0)
    {
      const int error = errno;
      close(fds[0]);
      close(fds[1]);
      throw SystemException(std::string("Could not start a solver process: ")
                            + std::strerror(error));
    }
    if (pid == 0)
    {
      setpgid(0, 0);
      close(fds[0]);
      solve_and_report(solver, portfolio_term, fds[1]);
    }
    // Also here, so that the group exists even if the child has not run yet.
    setpgid(pid, pid);
    close(fds[1]);
    children.add(Child(pid, fds[0], std::move(label)));
  }

  // Read the reports as they come; a child's pipe closes when it exits.
  std::size_t running = children.all().size();
  while (running > 0)
  {
    std::vector<pollfd> polled;
    std::vector<Child *> polled_children;
    for (Child & child : children.all())
    {
      if (child.fd >= 0)
      {
        polled.push_back({ child.fd, POLLIN, 0 });
        polled_children.push_back(&child);
      }
    }
    if (poll(polled.data(),
             backend::narrow<nfds_t>(polled.size(), "a number of descriptors"),
             -1)
        < 0)
    {
      if (errno == EINTR)
      {
        continue;
      }
      const int error = errno;
      throw SystemException(std::string("Could not wait for the solvers: ")
                            + std::strerror(error));
    }
    for (std::size_t i = 0; i < polled.size(); ++i)
    {
      if (polled[i].revents == 0)
      {
        continue;
      }
      Child & child = *polled_children[i];
      char buffer[4096];
      ssize_t got = read(child.fd, buffer, sizeof buffer);
      if (got < 0 && errno == EINTR)
      {
        continue;
      }
      if (got > 0)
      {
        child.report.append(buffer, static_cast<std::size_t>(got));
        continue;
      }
      // The child is done, with or without a report.
      close(child.fd);
      child.fd = -1;
      --running;
      if (child.report.size() >= 2 && child.report[0] == answer_tag)
      {
        switch (child.report[1])
        {
          case sat_letter: return Result::sat();
          case unsat_letter: return Result::unsat();
          case unknown_letter: return Result::unknown(child.report.substr(2));
          default: break;
        }
      }
    }
  }

  // No child answered; reap them all to say why.
  children.kill_and_reap();
  std::string message = "No solver in the portfolio gave an answer:";
  for (const Child & child : children.all())
  {
    message += "\n  " + failure(child);
  }
  throw SolverException(message);
}

}  // namespace smt
