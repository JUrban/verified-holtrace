/* Avoid inheriting Python's peak RSS into the measured child. Linux only. */
#define _GNU_SOURCE
#include <stdio.h>
#include <string.h>
#include <time.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <unistd.h>

static double seconds(struct timeval t) {
    return t.tv_sec + 1e-6 * t.tv_usec;
}

int main(int argc, char **argv) {
    int latency = argc >= 3 && !strcmp(argv[2], "--latency");
    if (argc != 2 && !latency) return 2;
    struct timespec begin, end;
    if (latency && clock_gettime(CLOCK_MONOTONIC, &begin)) return 2;
    pid_t pid = fork();
    if (pid < 0) return 2;
    if (pid == 0) {
        if (dup2(1, 2) < 0) _exit(2);
        if (latency) {
            argv[2] = argv[1];
            execv(argv[1], argv+2);
        } else execl(argv[1], argv[1], (char *)0);
        _exit(2);
    }
    int status;
    struct rusage usage;
    if (wait4(pid, &status, 0, &usage) != pid || !WIFEXITED(status)) return 2;
    if (latency) {
        if (clock_gettime(CLOCK_MONOTONIC, &end)) return 2;
        double elapsed = (end.tv_sec - begin.tv_sec) + 1e-9 * (end.tv_nsec - begin.tv_nsec);
        fprintf(stderr, "%.9f %ld ", elapsed, usage.ru_minflt);
    }
    fprintf(stderr, "%.6f %.6f %ld\n", seconds(usage.ru_utime),
            seconds(usage.ru_stime), usage.ru_maxrss);
    return WEXITSTATUS(status);
}
