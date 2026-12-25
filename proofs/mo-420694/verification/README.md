# Dyadic occupancy records for irrational rotations

This archive accompanies the paper of the same title. It includes the finite checks and a Lean proof of the qualitative block result. The two full integer records are distributed separately in `MO-420694-R6.zip`. A [Chinese companion note](MO-420694.md) contains additional computations, including the negative direction. Its section numbers differ from those in the paper.

## Start with the short checks

Run from the extracted root with Python 3.9 or newer. The first command also runs `verify420694.py`. No additional Python packages are needed for these commands.

```sh
python paper_tables.py
python sixth/light_check.py
python sixth/digit_bound.py sixth/digits.json
```

The first program reconstructs the graph of 322 offsets, checks the small-time tables and redoes the last table using only the **displayed** coordinates with an error of one unit in their last decimal places. The other programs recheck the small enumeration from the tighter certificate intervals and compute the decimal lengths with rounded integer powers. The checks use only a few seconds on a typical desktop. The sixth-level tests in this step assume the enclosed rows, their determinant and their parities. The next step verifies those inputs.

| Quantity | Expected result |
|---|---|
| Clique counts for sizes 1 through 6 | 322, 327, 106, 25, 1, 0 |
| First fivefold bin for sine, cosine | 823116029, 1191892412 |
| Lattice points in the rectangle | 20 |
| Winning coefficients for sine, cosine | (0,1), (3,18) |
| Decimal lengths of the sixth records | 123891307, 123891309 |

## Check the large integers

Use a fresh working copy of this directory, 64-bit Python, and the package in [requirements.txt](requirements.txt). The full run uses several GB of free memory and disk space. Tested with Python 3.12, gmpy2 2.3.2, GMP 6.3.0 and MPFR 4.2.2. Run Python without the `-O` flag. Names below refer to fresh outputs. Use different names if they already exist.

**From the published numbers.** Extract `R6-X.txt` and `R6-Y.txt` from the separate data archive into `sixth/decimal6/`. Each file contains exactly one ASCII decimal integer followed by LF. Do not resave through a text editor that changes line endings. Run from the archive root.

```sh
python -m pip install -r requirements.txt
cd sixth
python cert_pi.py 823116544 pi_chud.bin 12 --produce
python invert_record.py r6_cert.json pi_chud.bin decimal6
```

The first command after `cd` proves the required enclosure of pi by integer binary splitting and a tail bound. The integer file is 102889569 bytes, encoded unsigned big-endian. Its SHA-256 digest is `a4a1e13cd319f11ec619175924e16e5ebe8070d696331888be18ff261ba4ae7d`. The inverse check reconstructs the two rows and verifies the determinant, parities and coordinate bounds. It does not use the continued fraction search.

**From scratch.** With the certified file above, still in `sixth/`, generate both records without downloading the data archive.

```sh
python CFbasis.py 823116029 823116544 pi_chud.bin b6_
python records.py 823116029 823116544 pi_chud.bin b6_ fresh_
python light_check.py fresh_cert.json
python decimal_records.py fresh_ fresh_decimal
python digit_bound.py fresh_decimal/digits.json
python invert_record.py r6_cert.json pi_chud.bin fresh_decimal
```

The binary row files each hold the numerator then denominator. Each component is preceded by its length in bytes, encoded as an eight-byte unsigned big-endian integer. All row coordinates in [the certificate](sixth/r6_cert.json) are integer intervals scaled by the field `scale`. The list `candidates` stops at the larger winning numerator. The field `count` and the independent enumeration concern the entire rectangle.

**A quick regression.** These commands in `sixth/` exercise the search and reverse check at the smaller fifth record.

```sh
python cert_pi.py 512 demo_pi.bin 4 --produce
python CFbasis.py 55 512 demo_pi.bin demo_basis_
python records.py 55 512 demo_pi.bin demo_basis_ demo_
python decimal_records.py demo_ demo_decimal
python invert_record.py demo_cert.json demo_pi.bin demo_decimal
```

For a separate MPFR computation use `python large_pi.py 823116544 pi_mpfr.bin`. An integer check of that file is `python cert_pi.py 823116544 pi_mpfr.bin 12`. Timing, memory reporting and process priority are outside the mathematical tests.

## Formal scope

[DyadicSine.lean](DyadicSine.lean), [JointWindows.lean](JointWindows.lean) and [DyadicBlocks.lean](DyadicBlocks.lean) prove qualitative unboundedness and arbitrarily late simultaneous blocks of any prescribed finite length and multiplicity. The proofs of the asymptotic laws, the record thresholds and the external approximation results are outside these files. For a short reading route see [the open-arc proof](MO-420694-short-en.md).

With elan installed, go to the extracted root and run

```sh
lake update
lake exe cache get
lake build
```

The package pins Lean 4.33.1 and mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The local checks used a matching, already populated mathlib cache and compiled the three files in dependency order. The nine axiom reports and replay results are recorded in [verification.txt](verification.txt). The axiom list is `propext`, `Classical.choice` and `Quot.sound` in each case. Hashes of the original source files are in `SHA256SUMS`.

## Provenance

- [Anthony's MathOverflow question](https://mathoverflow.net/questions/420694) motivates the problem. [Left to Solve](https://lefttosolve.com/p/mo-420694) formalised the strict bound of five.
- [Aryan-Poonacha](https://github.com/lefttosolve2/open-math-agents/pull/96923) exhibited the positive five-point bin. [evstki](https://github.com/lefttosolve2/open-math-agents/pull/146793) proved unboundedness with an arbitrary lower index cutoff. Other relevant proofs are by [BillyBlaz](https://github.com/lefttosolve2/open-math-agents/pull/158080), [pankajarm](https://github.com/lefttosolve2/open-math-agents/pull/180516) and [ddanila](https://github.com/lefttosolve2/open-math-agents/pull/236770).
- The contributor proposed the general research direction. OpenAI Codex (GPT-6) selected the problem, developed the extensions, prepared and ran the formal and numerical checks, searched for sources and drafted the text. The verification record documents local computations. It makes no claim of peer review or of human verification of the full argument.

[中文计算说明](sixth/README.md) · [中文研究笔记](MO-420694.md)
