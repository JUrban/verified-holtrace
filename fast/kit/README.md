# Checking Fermat's Last Theorem on one core

An **unverified** C checker for a HOL Light proof of Fermat's Last Theorem in
a binary format of large steps. Linux on x86-64 or aarch64, gcc, python3 (only to
time). It was tested on x86-64, and on aarch64 only in an emulator.

    ./run.sh            # a core with the highest clock, 7 runs of each
    ./run.sh 2 15       # core 2, 15 runs

By hand:

    gcc -O3 -march=native -w -o chk chk.c
    time taskset -c 2 ./chk -h -g fermat-goals.50 flt.ls

`-h` asks for huge pages. `-g` compares the theorem, its definitions and the
axioms with a goals file written without the proof. Exit status 0 is
acceptance. The time is that of the whole process with the file in the page
cache, so the first run after a reboot is slower. On a notebook: plug it in,
close what uses the processor, and look at the spread of the runs.

`flt.ls` was made beforehand by an untrusted converter; that is not in the time.
