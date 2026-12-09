/*!
 * \file process_utils.cpp
 * \brief Owners of the descriptors and child processes that solvers start
 * \author Áron Ricardo Perez-Lopez
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 */
#include "smt-switch/process_utils.h"

#include <fcntl.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>

#include <array>
#include <cerrno>
#include <csignal>
#include <string>
#include <system_error>
#include <utility>

#include "smt-switch/exceptions.h"

namespace smt::backend {

FileDescriptor::FileDescriptor(int descriptor) : fd(descriptor) {}

FileDescriptor::FileDescriptor(FileDescriptor && other) noexcept
    : fd(other.release())
{
}

FileDescriptor & FileDescriptor::operator=(FileDescriptor && other) noexcept
{
  if (this != &other)
  {
    reset();
    fd = other.release();
  }
  return *this;
}

FileDescriptor::~FileDescriptor() { reset(); }

int FileDescriptor::get() const { return fd; }

void FileDescriptor::reset()
{
  if (fd >= 0)
  {
    close(fd);
    fd = -1;
  }
}

int FileDescriptor::release() { return std::exchange(fd, -1); }

namespace {

[[noreturn]] void throw_pipe_failure(int error)
{
  throw SystemException("Failed to create a pipe: "
                        + std::generic_category().message(error));
}

}  // namespace

Pipe::Pipe()
{
  std::array<int, 2> fds = { { -1, -1 } };
#ifdef SMT_SWITCH_HAVE_PIPE2
  if (pipe2(fds.data(), O_CLOEXEC) != 0)
  {
    throw_pipe_failure(errno);
  }
  read_end = FileDescriptor(fds[0]);
  write_end = FileDescriptor(fds[1]);
#else
  // Without pipe2, the flag is set once the pipe exists, which leaves a
  // window where a fork in another thread inherits both ends.
  if (pipe(fds.data()) != 0)
  {
    throw_pipe_failure(errno);
  }
  read_end = FileDescriptor(fds[0]);
  write_end = FileDescriptor(fds[1]);
  // if this throws, destroying the members closes both ends
  for (int fd : fds)
  {
    if (fcntl(fd, F_SETFD, FD_CLOEXEC) != 0)
    {
      throw_pipe_failure(errno);
    }
  }
#endif
}

ChildProcess::ChildProcess(pid_t child, bool group)
    : pid(child), kills_group(group)
{
}

ChildProcess::ChildProcess(ChildProcess && other) noexcept
    : pid(std::exchange(other.pid, -1)),
      kills_group(other.kills_group),
      reaped(std::exchange(other.reaped, false)),
      wait_status(other.wait_status)
{
}

ChildProcess & ChildProcess::operator=(ChildProcess && other) noexcept
{
  if (this != &other)
  {
    reset();
    pid = std::exchange(other.pid, -1);
    kills_group = other.kills_group;
    reaped = std::exchange(other.reaped, false);
    wait_status = other.wait_status;
  }
  return *this;
}

ChildProcess::~ChildProcess() { reset(); }

void ChildProcess::kill() const
{
  // kill() would read a pid of 0 or -1 as a whole group of processes
  if (pid > 0 && !reaped)
  {
    ::kill(kills_group ? -pid : pid, SIGKILL);
  }
}

void ChildProcess::reap()
{
  if (pid > 0 && !reaped)
  {
    while (waitpid(pid, &wait_status, 0) < 0 && errno == EINTR)
    {
    }
    reaped = true;
  }
}

void ChildProcess::reset()
{
  kill();
  reap();
  pid = -1;
  reaped = false;
  wait_status = 0;
}

int ChildProcess::status() const { return wait_status; }

}  // namespace smt::backend
