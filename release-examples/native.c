// Linux host for compare.mjs. Load the two cdylibs with private symbols.
// Each input record is key (or n), expected result, length, then u32 words.
#define _POSIX_C_SOURCE 200809L
#include <dlfcn.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { length = 65536, queries = 262144, sieves = 3 };
static uint32_t words[length], saved[length];

struct api {
    void *handle;
    int32_t (*trap)(void);
    void (*leave)(void);
    uint32_t (*search)(const uint32_t *, uint64_t, uint32_t);
    int64_t (*prime)(uint32_t);
};

static void *symbol(void *handle, const char *name) {
    void *p = dlsym(handle, name);
    if (!p) { fprintf(stderr, "%s\n", dlerror()); exit(1); }
    return p;
}

static struct api load(const char *file, int search) {
    void *h = dlopen(file, RTLD_NOW | RTLD_LOCAL);
    if (!h) { fprintf(stderr, "%s\n", dlerror()); exit(1); }
    struct api f = {.handle = h};
    int32_t (*enter)(void) = symbol(h, "blood_thread_enter");
    f.leave = symbol(h, "blood_thread_leave");
    f.trap = symbol(h, "blood_last_trap_code");
    if (search) f.search = symbol(h, "binary_search");
    else f.prime = symbol(h, "prime_count_efficient");
    if (enter() != 0 || f.trap() != 0) exit(1);
    return f;
}

static uint64_t now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) exit(1);
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

static uint64_t batch(struct api f) {
    uint64_t sum = 0, expected = sieves * 664579;
    if (f.search) {
        expected = 0;
        for (uint32_t i = 0; i < queries; i++) expected += (i * 2654435761u) >> 16;
    }
    uint64_t start = now();
    if (f.search) {
        for (uint32_t i = 0; i < queries; i++)
            sum += f.search(words, length, (i * 2654435761u) >> 16);
    } else {
        for (int i = 0; i < sieves; i++) sum += f.prime(10000000);
    }
    uint64_t elapsed = now() - start;
    if (sum != expected || f.trap()) exit(1);
    return elapsed;
}

int main(int argc, char **argv) {
    if (argc != 5) return 2;
    int search = strcmp(argv[1], "binary_search") == 0;
    if (!search && strcmp(argv[1], "prime_count_efficient")) return 2;
    int denied = !strcmp(argv[4], "--denied");
    if (denied && search) return 2;
    struct api funcs[2] = {load(argv[2], search), load(argv[3], search)};
    uint32_t key, expected, n, cases = 0;
    while (scanf("%" SCNu32 " %" SCNu32 " %" SCNu32, &key, &expected, &n) == 3) {
        if (n > length || (!search && n)) return 2;
        if (!search && (key > 10000000) != denied) return 2;
        for (uint32_t j = 0; j < n; j++)
            if (scanf("%" SCNu32, &saved[j]) != 1) return 2;
        memcpy(words, saved, n * sizeof(*words));
        for (int i = 0; i < 2; i++) {
            struct api f = funcs[i];
            int64_t result = search ? (int64_t)f.search(words, n, key) : f.prime(key);
            if (f.trap() != (denied ? 5 : 0) || result != expected || memcmp(words, saved, n * sizeof(*words))) {
                fprintf(stderr, "case %u in %s: got %" PRId64 ", expected %u, trap %d\n",
                        cases, argv[i+2], result, expected, f.trap());
                return 1;
            }
        }
        cases++;
    }
    if (!feof(stdin) || !cases) return 2;
    printf("%u\n", cases);
    if (!strcmp(argv[4], "--bench")) {
        for (uint32_t i = 0; i < length; i++) words[i] = i;
        for (int round = 0; round < 24; round++) {
            uint64_t ns[2];
            int first = round % 2;
            ns[first] = batch(funcs[first]);
            ns[1-first] = batch(funcs[1-first]);
            if (round >= 4) printf("%" PRIu64 " %" PRIu64 "\n", ns[0], ns[1]);
        }
    }
    for (int i = 1; i >= 0; i--) {
        funcs[i].leave();
        if (dlclose(funcs[i].handle)) return 1;
    }
    return 0;
}
