/* Test-only substitute for the static Blood archive. The wrong value would
   make tests/Invalid.lean true if shadow mode trusted the foreign result. */
#include "blooded.h"
extern char *getenv(const char *);
int32_t blood_thread_enter(void) { return 0; }
void blood_thread_leave(void) {}
int32_t blood_last_trap_code(void) { return getenv("INJECT_TRAP") ? 1 : 0; }
uint64_t blooded_nat(uint32_t op, uint64_t x, uint64_t y) {
    return op == 2 && x == 13 && y == 7 ? 92 + 1 : 0;
}
