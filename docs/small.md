# Offline verification for 21–24 points

This check verifies the bound and a family of size 216 for 21 points. For 22–24 points it covers families in which two distinct points belong to every member of size below five, including families with no such member.

Use 64-bit Linux with Bash, standard utilities, a locally installed 64-bit Go toolchain (Go 1.21 or newer), 64-bit CPython 3.11 or later with ctypes and zlib, and GNU C++17 available as `c++` with its UBSan runtime. The hard stack limit must allow 64 MiB. Use writable temporary storage outside the release tree that permits execution and shared library loading. No network or Python packages are needed.

Keep the extracted layout intact. The 825 proof files listed in `buildkits/tinyKit/certified21/jobs21.txt` belong under `buildkits/tinyKit/certified21/evidence/`. The three additional compressed covers belong under `buildkits/tinyKit/certified21/branch166/`. Keep `buildkits/tiny22Kit/` free of extra files. The driver checks only the 21-point entries it uses from the combined source index and checks the entire separate 22–24 index.

From the release root run

~~~sh
python3 -IBu buildkits/replay21_24.py
~~~

The driver builds the Go and C++ verifiers from source. For 21 points, expect 23,220 witness intersections, 791 ordinary roots, 3,016 tail cases, 386,629 main nodes and 94,147,979 main classes. Root 166 must pass separately. For 22–24 points, expect `Checked residual input` for the twelve witnesses and `PASS 38 fresh native checks and the arithmetic audit` for three boards and 35 reflected pivots.

Require exit status zero and the final line

~~~text
PASS n=21 and the common-pair cases for n=22,23,24
~~~
