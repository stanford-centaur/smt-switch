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

#include <poll.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>

#include <cerrno>
#include <cstdio>
#include <cstring>
#include <exception>
#include <format>
#include <iostream>
#include <memory>
#include <string>
#include <utility>
#include <vector>

#include "smt-switch/exceptions.h"
#include "smt-switch/process_utils.h"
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

// One solver of the portfolio, running in a child process
struct Worker
{
  // Each child leads its own process group, so a kill also ends any process
  // it started itself.
  Worker(pid_t solver_pid,
         smt::backend::FileDescriptor solver_output,
         std::string solver_label)
      : process(solver_pid, true),
        from_solver(std::move(solver_output)),
        label(std::move(solver_label))
  {
  }

  smt::backend::ChildProcess process;
  smt::backend::FileDescriptor from_solver;
  std::string label;
  std::string report = "";
};

// Kills every worker's process, so that they die at the same time instead of
// one after another as they are reaped
void kill_all(const std::vector<Worker> & workers)
{
  for (const Worker & worker : workers)
  {
    worker.process.kill();
  }
}

// Why a worker gave no answer, once its process has been reaped.
std::string failure(const Worker & worker)
{
  std::string reason;
  if (!worker.report.empty() && worker.report[0] == error_tag)
  {
    reason = worker.report.substr(1);
  }
  // Not const: macOS's wait macros read the status through an int *.
  else if (int status = worker.process.status(); WIFSIGNALED(status))
  {
    reason = std::format("terminated by signal {} ({})",
                         WTERMSIG(status),
                         strsignal(WTERMSIG(status)));
  }
  else
  {
    reason = "exited without an answer";
  }
  return std::format("{}: {}", worker.label, reason);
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

  // A worker kills and reaps its process when destroyed, so that none
  // outlives this call. The room reserved here keeps adding one from
  // throwing.
  std::vector<Worker> workers;
  workers.reserve(solvers.size());
  for (const SmtSolver & solver : solvers)
  {
    // Everything that can throw comes before the fork, so that no child is
    // left untracked, neither killed nor reaped.
    std::string label = to_string(solver->get_kind());
    // its write end closes with it at the end of this iteration, so the
    // parent sees end-of-file once the child exits
    backend::Pipe report_pipe;
    pid_t pid = fork();
    if (pid < 0)
    {
      const int error = errno;
      throw SystemException(std::string("Could not start a solver process: ")
                            + std::strerror(error));
    }
    if (pid == 0)
    {
      setpgid(0, 0);
      solve_and_report(solver, portfolio_term, report_pipe.write_end.get());
    }
    // Also here, so that the group exists even if the child has not run yet.
    setpgid(pid, pid);
    workers.emplace_back(
        pid, std::move(report_pipe.read_end), std::move(label));
  }

  // Read the reports as they come; a child's pipe closes when it exits.
  std::size_t running = workers.size();
  while (running > 0)
  {
    std::vector<pollfd> polled;
    std::vector<Worker *> polled_workers;
    for (Worker & worker : workers)
    {
      if (worker.from_solver.get() >= 0)
      {
        polled.push_back({ worker.from_solver.get(), POLLIN, 0 });
        polled_workers.push_back(&worker);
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
      Worker & worker = *polled_workers[i];
      char buffer[4096];
      ssize_t got = read(worker.from_solver.get(), buffer, sizeof buffer);
      if (got < 0 && errno == EINTR)
      {
        continue;
      }
      if (got > 0)
      {
        worker.report.append(buffer, static_cast<std::size_t>(got));
        continue;
      }
      // The worker is done, with or without a report.
      worker.from_solver.reset();
      --running;
      if (worker.report.size() >= 2 && worker.report[0] == answer_tag)
      {
        kill_all(workers);
        switch (worker.report[1])
        {
          case sat_letter: return Result::sat();
          case unsat_letter: return Result::unsat();
          case unknown_letter: return Result::unknown(worker.report.substr(2));
          default: break;
        }
      }
    }
  }

  // No child answered; reap them all to say why.
  kill_all(workers);
  for (Worker & worker : workers)
  {
    worker.process.reap();
  }
  std::string message = "No solver in the portfolio gave an answer:";
  for (const Worker & worker : workers)
  {
    message += "\n  " + failure(worker);
  }
  throw SolverException(message);
}

}  // namespace smt
