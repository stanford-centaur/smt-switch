/*!
 * \file process_utils.h
 * \brief Owners of the descriptors and child processes that solvers start
 * \author Áron Ricardo Perez-Lopez
 * \date 2026
 * \copyright See the LICENSE file in the top-level source directory.
 */
#ifndef SMT_SWITCH_PROCESS_UTILS_H
#define SMT_SWITCH_PROCESS_UTILS_H

#include <sys/types.h>

namespace smt::backend {

/** A file descriptor, closed when destroyed or replaced */
class FileDescriptor
{
 public:
  FileDescriptor() = default;
  /** @param descriptor the descriptor to own, or -1 for none */
  explicit FileDescriptor(int descriptor);
  FileDescriptor(const FileDescriptor &) = delete;
  FileDescriptor & operator=(const FileDescriptor &) = delete;
  FileDescriptor(FileDescriptor && other) noexcept;
  FileDescriptor & operator=(FileDescriptor && other) noexcept;
  ~FileDescriptor();

  /** @return the descriptor, or -1 for none */
  int get() const;

  /** Closes the descriptor, leaving none. EINTR is not retried, as the
   *  descriptor is closed by then.
   */
  void reset();

  /** Gives up the descriptor without closing it, leaving none
   *  @return the descriptor, or -1 for none
   */
  int release();

 private:
  int fd = -1;
};

/** A pipe whose ends any later exec closes, so that no program another child
 *  runs holds them
 */
struct Pipe
{
  /** Opens the pipe
   *  @throws SystemException if the system cannot open one
   */
  Pipe();

  FileDescriptor read_end = {};
  FileDescriptor write_end = {};
};

/** A child process, killed and reaped when destroyed or replaced */
class ChildProcess
{
 public:
  ChildProcess() = default;
  /** @param child the pid of the child to own, or -1 for none
   *  @param group whether a kill is sent to the process group the child
   *         leads, so that it also ends any process the child started
   */
  ChildProcess(pid_t child, bool group);
  ChildProcess(const ChildProcess &) = delete;
  ChildProcess & operator=(const ChildProcess &) = delete;
  ChildProcess(ChildProcess && other) noexcept;
  ChildProcess & operator=(ChildProcess && other) noexcept;
  ~ChildProcess();

  /** Sends SIGKILL, unless there is no child or it has been reaped */
  void kill() const;

  /** Waits for the child to exit, unless there is no child or it has been
   *  reaped, and keeps its status
   */
  void reap();

  /** Kills and reaps the child, leaving none */
  void reset();

  /** @return the status reap() kept, as waitpid reports it */
  int status() const;

 private:
  pid_t pid = -1;
  bool kills_group = false;
  bool reaped = false;
  int wait_status = 0;
};

}  // namespace smt::backend

#endif  // SMT_SWITCH_PROCESS_UTILS_H
