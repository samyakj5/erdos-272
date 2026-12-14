# Direct checks for 150–299

Use 64-bit Linux with CPython 3.11 or newer and Go 1.21 or newer installed locally. Both use only their standard libraries. Provide a writable Go build cache and an executable temporary directory. Keep `buildkits/upper150/` unchanged, without extra files, symbolic links or Python caches.

Run from the release root with assertions enabled.

```sh
python3 -IBu buildkits/upper_direct.py
```

The driver verifies the manifest and all 794 listed files, checks the gap and fee calculations, then runs `tables`, `small`, `high`, `contacts` and `special`. Require exit status zero and the final line `Passed upper150 direct checks only`.

The geometry groups have their own procedure. Run the direct checks before any procedure that adds files to the shared source tree.
