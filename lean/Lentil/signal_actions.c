#ifndef _WIN32
#define _POSIX_C_SOURCE 200809L
#endif
#include <stdint.h>

#ifndef _WIN32
#include <errno.h>
#include <signal.h>
#include <stdbool.h>
#include <stddef.h>

/* In the same order as TerminationSignals.ActionOp. */
enum { SAVE, OBSERVE, RESTORE };

struct disposition {
    struct sigaction original;
    bool saved;
};

static int update(int signum, struct disposition *slot, uint8_t op) {
    struct sigaction current;
    if (sigaction(signum, NULL, &current) == -1) {
        slot->saved = false;
        return errno;
    }

    switch (op) {
    case SAVE:
        slot->original = current;
        slot->saved = true;
        break;
    case OBSERVE:
        /* Startup can fail before reaching this signal. In particular a
         * pre-existing waiter may already have stopped since SAVE. */
        if ((current.sa_flags & SA_SIGINFO) || current.sa_handler == SIG_DFL ||
            current.sa_handler == SIG_IGN) {
            slot->saved = false;
            break;
        }
        /* While we are watching, libuv's own handler is observable without
         * linking to any private symbols. Never reinstall it after it stops. */
        if (!(slot->original.sa_flags & SA_SIGINFO) &&
            slot->original.sa_handler == current.sa_handler)
            slot->saved = false;
        break;
    case RESTORE:
        if (!slot->saved)
            break;
        /* A surviving watcher owns the disposition. Its handler address
         * cannot distinguish this watcher from a future, unrelated one. */
        slot->saved = false;
        if (!(current.sa_flags & SA_SIGINFO) && current.sa_handler == SIG_DFL &&
            sigaction(signum, &slot->original, NULL) == -1)
            return errno;
        break;
    }
    return 0;
}
#endif

/* Serialized by TerminationSignals. OBSERVE, both stops and RESTORE run
 * together on Lean's event loop. Attempt both signals even on error. */
uint32_t lentil_signal_actions(uint8_t op) {
#ifdef _WIN32
    /* Windows libuv uses console control events, not sigaction. */
    (void)op;
    return 0;
#else
    static struct disposition interrupt, terminate;
    int first = update(SIGINT, &interrupt, op);
    int second = update(SIGTERM, &terminate, op);
    return first ? first : second;
#endif
}
