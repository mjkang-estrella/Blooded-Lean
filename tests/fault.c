/* Test-only substitute for the static Blood archive. It claims that every
   evaluated proposition is true, so shadow mode must notice and reject. */
#include "blooded.h"
extern char *getenv(const char *);
int32_t blood_thread_enter(void) { return 0; }
void blood_thread_leave(void) {}
int32_t blood_last_trap_code(void) { return getenv("INJECT_TRAP") ? 1 : 0; }
const char *blood_last_trap_msg(void) { return "injected"; }
uint64_t blooded_run(const uint64_t *code, size_t code_len, uint64_t *glob, size_t glob_len,
                     uint64_t *heap, size_t heap_len, uint64_t *stack, size_t stack_len,
                     uint64_t *regs, size_t regs_len, uint64_t *st, size_t st_len,
                     uint64_t *memo, size_t memo_len, const uint64_t *big, size_t big_len, uint64_t fuel) {
    uint64_t entry = st[2] >> 3;
    /* Compile the requested term first. This also registers Bool.true. */
    if (glob[4 * entry] == 0) { st[7] = entry; return 3; }
    for (size_t g = 0; g < glob_len; g += 4)
        if (glob[g] == 7 && glob[g + 1] == 1) { st[2] = (g / 4) << 3 | 2; return 1; }
    return 0;
}
uint64_t blooded_collect(const uint64_t *code, size_t code_len, uint64_t *glob, size_t glob_len,
                         uint64_t *from, size_t from_len, uint64_t *into, size_t into_len,
                         uint64_t *stack, size_t stack_len, uint64_t *regs, size_t regs_len,
                         uint64_t *st, size_t st_len, uint64_t *memo, size_t memo_len,
                         const uint64_t *big, size_t big_len) {
    return 0;
}
uint64_t blooded_unwind(const uint64_t *code, size_t code_len, uint64_t *glob, size_t glob_len,
                        uint64_t *heap, size_t heap_len, const uint64_t *stack, size_t stack_len,
                        uint64_t *st, size_t st_len) {
    return 0;
}
uint64_t blooded_linear(uint64_t *out, size_t out_len, uint64_t op, const uint64_t *x, size_t x_len, uint64_t xs,
                        const uint64_t *y, size_t y_len, uint64_t ys) {
    return 0;
}
uint64_t blooded_exponent(const uint64_t *x, size_t x_len) { return 0; }
