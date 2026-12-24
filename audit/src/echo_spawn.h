/* Linux launcher for automatic streaming hints. No proof bytes or paths
   are arguments to the search. It receives two read-only files and one
   pipe for all output. Only the parent can report the checker's result. */
#include <dirent.h>
#include <limits.h>
#include <sys/syscall.h>
#include <sys/wait.h>

static void close_other_files(void) {
#ifdef SYS_close_range
    if (!syscall(SYS_close_range,4,~0u,0)) return;
#endif
    /* Older Linux versions. This caller is single threaded. */
    DIR *dir=opendir("/proc/self/fd");
    if (!dir) _exit(111);
    for (;;) {
        errno=0;
        struct dirent *entry=readdir(dir);
        if (!entry) {
            if (errno) _exit(111);
            break;
        }
        int fd=atoi(entry->d_name);
        if (fd>=4 && fd!=dirfd(dir) && close(fd)) _exit(111);
    }
    if (closedir(dir)) _exit(111);
}

static _Noreturn void run_search(const char *path, int goals, int proof, int writer) {
    /* Move sources out of the way first, even with closed stdio. */
    int g=fcntl(goals,F_DUPFD,4), b=fcntl(proof,F_DUPFD,4), w=fcntl(writer,F_DUPFD,4);
    if (g<0 || b<0 || w<0 || dup2(g,0)<0 || dup2(w,1)<0 ||
        dup2(w,2)<0 || dup2(b,3)<0) _exit(111);
    close_other_files();
    execl(path,path,(char *)NULL);
    _exit(111);
}

static struct input search_hints(int goals, int proof) {
    /* Resolve the companion next to the executable, independent of
       argv[0], the working directory and PATH. */
    char path[PATH_MAX];
    ssize_t len=readlink("/proc/self/exe",path,sizeof(path));
    if (len<0) error("/proc/self/exe");
    if ((size_t)len==sizeof(path)) { errno=ENAMETOOLONG; error("checker path"); }
    path[len]=0;
    char *name=strrchr(path,'/');
    const char helper[]="holtrace-goals-search";
    if (!name || (size_t)(name-path)+1+sizeof(helper)>sizeof(path)) {
        errno=ENAMETOOLONG;
        error("search path");
    }
    memcpy(name+1,helper,sizeof(helper));

    int channel[2];
    if (pipe(channel)) error("hint pipe");
    pid_t pid=fork();
    if (pid<0) error("fork search");
    if (pid==0) run_search(path,goals,proof,channel[1]);
    if (close(channel[1])) error("hint pipe");

    /* Drain before wait, including proposals larger than a pipe. Treat
       the result as an untrusted file. Never follow a child pointer. */
    unsigned char *data=NULL;
    size_t n=0, cap=0;
    for (;;) {
        if (n==cap) {
            if (cap>SIZE_MAX/2) { errno=EOVERFLOW; error("search output"); }
            cap=cap ? 2*cap : 16384;
            data=realloc(data,cap);
            if (!data) error("search output");
        }
        ssize_t got=read(channel[0],data+n,cap-n);
        if (got<0 && errno==EINTR) continue;
        if (got<0) error("hint pipe");
        if (!got) break;
        n+=got;
    }
    if (close(channel[0])) error("hint pipe");
    int status;
    while (waitpid(pid,&status,0)<0)
        if (errno!=EINTR) error("wait for search");
    if (!WIFEXITED(status) || WEXITSTATUS(status)) {
        if (WIFEXITED(status) && WEXITSTATUS(status)==100) {
            /* Keep search diagnostics on a single, labelled line. */
            fputs("hint search: ",stderr);
            for (size_t i=0;i<n && i<512 && data[i]!='\n';++i)
                fputc(data[i]>=32 && data[i]<127 ? data[i] : '?',stderr);
            fputc('\n',stderr);
            exit(100);
        }
        if (WIFSIGNALED(status))
            fprintf(stderr,"hint search stopped by signal %d\n",WTERMSIG(status));
        else
            fprintf(stderr,"cannot run hint search successfully: %s\n",path);
        exit(111);
    }
    return (struct input){data,n};
}
