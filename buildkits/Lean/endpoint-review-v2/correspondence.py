"""Check the pinned source statements before compiling the adaptation."""
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent


def read(name, expected=None):
    raw = (HERE / name).read_bytes()
    if expected and sha256(raw).hexdigest() != expected:
        raise ValueError(f"Source digest mismatch for {name}")
    return raw.decode("utf-8")


def unique_after(text, prefix):
    if text.count(prefix) != 1:
        raise ValueError(f"Missing or ambiguous declaration marker {prefix!r}")
    return text.split(prefix, 1)[1]


def main():
    ref = read("source-272.lean.txt",
               "0cb0ce577a44238bf48789de396bba72ce5ffedef6a3572a4a233561a3596418")
    read("FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean",
         "def47ca6e921c684f5b90fab64aee3eda43b04b0b82bc5ae510207ebb1262a94")
    definitions = read("Definitions.lean")
    for prefix in ("def IsArithInterSet ", "noncomputable def maxArithInterCard "):
        a, b = (unique_after(src, prefix).split("\n\n", 1)[0]
                for src in (ref, definitions))
        if a != b:
            raise ValueError(f"Different definition for {prefix}")
    unique_after(definitions,
                 "def erdos_272.answer : ℕ → ℕ := fun n => n.choose 2 + (n+3)/4\n")
    statement = unique_after(ref, "theorem erdos_272 :\n    ").split(" := by", 1)[0]
    for filename, theorem in (("Bridge.lean", "full_statement_equiv"),
                              ("OuterBridge.lean", "remaining_21_299"),
                              ("OuterBridge.lean", "remaining_values_21_299")):
        body = unique_after(read(filename), "theorem " + theorem + " :\n    ")
        if not body.startswith("(" + statement + ") ↔"):
            raise ValueError(f"Wrong question in {theorem}")
    marker = "theorem erdos_272.variants.szabo_strong :"
    signature = unique_after(ref, marker).split(" := by", 1)[0]
    if not unique_after(read("Strong.lean"), marker).startswith(signature + " := by"):
        raise ValueError("Different linear-error signature")
    print("Pinned definitions, proposed answer and statement text match.")
    print("The full equality occurs as one side of equivalences.")


if __name__ == "__main__":
    main()
