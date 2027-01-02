Draft for Josef, to Hanno Becker and Daniel J. Bernstein. Not sent. **Do not
send yet:** the review of the code in `flt-check-5` that reads the file is not finished.

Before sending: put the kit somewhere they can download it, fill in LINK, and decide
about the licence. The kit contains Hanno's licence text for the parts that come from
holtrace-opt, and none for the rest, as verified-holtrace has none yet.

---

Could you time a single-core check of the FLT proof on your machine?

It is a small, **unverified** C checker for a binary form of the ATG proof, shortened
with holtrace-opt. It replays everything from the three axioms and compares the
statement with a goals file. An Intel Core Ultra 7 258V takes 0.90 s (median of 15 runs,
huge pages; 0.95 s with 4 KB pages), a Xeon Platinum 8173M 1.65 s.

    curl -fLO LINK/flt-check-5.tar.zst        # 115 MB, SHA-256 f44867c847b4e3fba9cc7b7a6d101488aa7edd9acb88e1e871425028f94b4d1d
    tar --zstd -xf flt-check-5.tar.zst && cd flt-check-5
    ./run.sh 2 15        # core 2, 15 runs

It needs Linux, gcc, python3 and 0.4 GB of memory. aarch64 works in an emulator; I have
no time from real hardware. Please send the whole output.

If you have time to look at the checker itself: FORMAT.md in the archive has the format
and the argument why it should be sound. Holes are what we most want to hear about.
