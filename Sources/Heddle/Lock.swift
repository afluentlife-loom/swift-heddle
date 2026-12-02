// A lock around a value, the one thing here a platform supplies: on Apple's,
// OSAllocatedUnfairLock (an unfair lock, never a waiting thread's turn);
// elsewhere — Linux, Windows' WSL, Android — a pthread mutex. Build with
// -DHEDDLE_PTHREAD_LOCK to run the pthread one on a Mac, as the tests can.

#if canImport(os) && !HEDDLE_PTHREAD_LOCK
import os

struct Lock<State>: @unchecked Sendable {
    private let lock: OSAllocatedUnfairLock<State>

    init(_ initial: State) { lock = OSAllocatedUnfairLock(uncheckedState: initial) }

    func withLock<R>(_ body: (inout State) throws -> R) rethrows -> R {
        try lock.withLockUnchecked(body)
    }

    /// `body` under the lock if it is free now; nil, without waiting, if not.
    func withLockIfAvailable<R>(_ body: (inout State) throws -> R) rethrows -> R? {
        try lock.withLockIfAvailableUnchecked(body)
    }
}

#else
#if canImport(Glibc)
import Glibc
#elseif canImport(Musl)
import Musl
#elseif canImport(Bionic)
import Bionic
#elseif canImport(Darwin)
import Darwin
#endif

/// The mutex and the value in one allocation that never moves, as a pthread
/// mutex must not.
final class Lock<State>: @unchecked Sendable {
    private let mutex: UnsafeMutablePointer<pthread_mutex_t>
    private var state: State

    init(_ initial: State) {
        state = initial
        mutex = .allocate(capacity: 1)
        mutex.initialize(to: pthread_mutex_t())
        precondition(pthread_mutex_init(mutex, nil) == 0, "pthread_mutex_init")
    }

    deinit {
        pthread_mutex_destroy(mutex)
        mutex.deinitialize(count: 1)
        mutex.deallocate()
    }

    func withLock<R>(_ body: (inout State) throws -> R) rethrows -> R {
        pthread_mutex_lock(mutex)
        defer { pthread_mutex_unlock(mutex) }
        return try body(&state)
    }

    /// `body` under the lock if it is free now; nil, without waiting, if not.
    func withLockIfAvailable<R>(_ body: (inout State) throws -> R) rethrows -> R? {
        guard pthread_mutex_trylock(mutex) == 0 else { return nil }
        defer { pthread_mutex_unlock(mutex) }
        return try body(&state)
    }
}
#endif
