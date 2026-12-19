/* Count a single fresh process from exec to exit on Linux. No sampling,
   inherited events, kernel execution or system-wide monitoring. */
#define _GNU_SOURCE
#include <errno.h>
#include <inttypes.h>
#include <linux/perf_event.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#define READ_MISSES (PERF_COUNT_HW_CACHE_OP_READ << 8 | PERF_COUNT_HW_CACHE_RESULT_MISS << 16)
static const struct {
    const char *name;
    unsigned type;
    uint64_t event;
} events[] = {
    {"cycles", PERF_TYPE_HARDWARE, PERF_COUNT_HW_CPU_CYCLES},
    {"instructions", PERF_TYPE_HARDWARE, PERF_COUNT_HW_INSTRUCTIONS},
    {"llc_load_misses", PERF_TYPE_HW_CACHE, PERF_COUNT_HW_CACHE_LL | READ_MISSES},
    {"dtlb_load_misses", PERF_TYPE_HW_CACHE, PERF_COUNT_HW_CACHE_DTLB | READ_MISSES},
};
enum { count = sizeof events / sizeof events[0] };

static void fail(const char *msg) {
    perror(msg);
    exit(111);
}

static double now(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts)) fail("clock");
    return ts.tv_sec + 1e-9 * ts.tv_nsec;
}

int main(int argc, char **argv) {
    if (argc < 2) return 2;
    int start[2], fds[count], errors[count];
    if (pipe(start)) fail("pipe");
    pid_t pid = fork();
    if (pid < 0) fail("fork");
    if (!pid) {
        char c;
        close(start[1]);
        if (read(start[0], &c, 1) != 1) _exit(111);
        close(start[0]);
        execvp(argv[1], argv+1);
        _exit(111);
    }
    close(start[0]);
    for (unsigned i = 0; i < count; ++i) {
        struct perf_event_attr a = {
            .type = events[i].type, .size = sizeof a, .config = events[i].event,
            .read_format = PERF_FORMAT_TOTAL_TIME_ENABLED | PERF_FORMAT_TOTAL_TIME_RUNNING,
            .disabled = 1, .enable_on_exec = 1, .exclude_kernel = 1, .exclude_hv = 1,
        };
        fds[i] = syscall(SYS_perf_event_open, &a, pid, -1, -1, PERF_FLAG_FD_CLOEXEC);
        errors[i] = fds[i] < 0 ? errno : 0;
    }
    double begin = now();
    if (write(start[1], "x", 1) != 1) fail("start");
    close(start[1]);
    struct rusage u;
    int status;
    while (wait4(pid, &status, 0, &u) < 0)
        if (errno != EINTR) fail("wait4");
    double elapsed = now() - begin;
    fprintf(stderr, "{\"wall_s\":%.9f,\"user_s\":%.6f,\"sys_s\":%.6f,"
            "\"rss_kib\":%ld,\"minor_faults\":%ld,\"major_faults\":%ld",
            elapsed, u.ru_utime.tv_sec + 1e-6*u.ru_utime.tv_usec,
            u.ru_stime.tv_sec + 1e-6*u.ru_stime.tv_usec, u.ru_maxrss,
            u.ru_minflt, u.ru_majflt);
    for (unsigned i = 0; i < count; ++i) {
        uint64_t v[3];
        fprintf(stderr, ",\"%s\":", events[i].name);
        if (fds[i] < 0) {
            fprintf(stderr, "{\"errno\":%d}", errors[i]);
        } else {
            if (read(fds[i], v, sizeof v) != sizeof v) fail("read counter");
            fprintf(stderr, "{\"raw\":%"PRIu64",\"enabled_ns\":%"PRIu64",\"running_ns\":%"PRIu64"}",
                    v[0], v[1], v[2]);
            close(fds[i]);
        }
    }
    fprintf(stderr, "}\n");
    if (WIFEXITED(status)) return WEXITSTATUS(status);
    return 128 + WTERMSIG(status);
}
