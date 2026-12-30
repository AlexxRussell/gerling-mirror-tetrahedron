# Verification Summary: I-06 (Gerling's Mirror Tetrahedron, Parts 2 and 3)

Date: 30 December 2026
Status: Private local staging copy. Zero external compute used.

## 1. Scoped Verification Status (Parts 2 and 3 Accepted; Part 1 Open)
- All 6/6 SHA-256 digests in `saved/strong1/SHA256SUMS` verified `OK`.
- All 3/3 SHA-256 digests in `results.sha256` verified `OK`.
- Independent mathematical assessment (`saved/strong-review.md`) accepts Parts 2 and 3 only:
  - Part 2: the explicit tetrahedron `(0,0,0), (4,0,0), (1,3,0), (1,1,3)` requires at least 3 pieces (and at least 3 distinct direct motions), even for arbitrary bounded nonconvex polyhedra with finitely many plane faces and connected interiors.
  - Part 3: for all sufficiently large `n`, there exists an `n`-simplex requiring at least `c(n+1)^{1/6}` measurable pieces (`|T cap H^{-1}T|/|T| <= C(n+1)^{-1/6}`).
- Scope note: Part 1 (`max_T m(T) in {3, 4, 5, 6}`) remains open. Unreviewed drafts exploring stronger bounds are excluded from the theorems of the manuscript.

## 2. Independent Dual-Mode Exact Replays
Every Python script was executed under both standard mode (`-B`) and optimised mode (`-B -O`), rewriting bare `assert` statements to explicit `RuntimeError` raises via AST transformation (`verify/run_o_safe.py`) where scripts contain `assert`s.
- **Part 2 exact arithmetic (`T_0`):** independent `Fraction`/`sympy` check verifies `6*vol = 36`, edge squares `[16,10,11,18,19,13]` (distinct squarefree parts `[1,10,11,2,19,13]`), facet cross products `(0,0,12), (0,-12,4), (9,-3,-2), (9,9,6)`, `(2*area)^2 = [144,160,94,198]` (distinct squarefree parts `[1,10,94,22]`), and squared cosines `1/10, 2/47, 2/11, 49/940, 49/220, 49/517` (non-constant at every facet).
- **Jessen tile-merging obstruction (`corners/identity.py`, `corners/half_angles.py 100`):** zero bare `assert`s; `identity.py` matches `identity.log` in `-B` and `-B -O`; `half_angles.py 100` matches `exact.log` (`186,624` assignments tested, identity only at all 4 corners, symmetric control rejects `36` choices).
- **Mesh failure counterexamples (`nets/nets.py`):** zero bare `assert`s; matches `nets.log` byte-for-byte in `-B` and `-B -O` (`90,890` indexed rational points across 17 resolutions up to `n = 10^{15}`, hole confirmed at every resolution).
- **Corrected small-shift ANNP bound (`annp/small_corrected.py`):** matches `corrected.log` in `-B` and AST-enforced `-B -O` (margin `27701/2530500`).
- **Missed open tetrahedron (`annp/tetrahedron_check.py`):** matches `tetrahedron.log` in `-B` and AST-enforced `-B -O` (`1140` interior points and boundary contact OK across 9 scales including `205/4096` and `3/10`).
- **AHLN exact C++20 exchange exclusion (`ahln/`):**
  - `identities.py`: matches `identities.log` in `-B` and AST-enforced `-B -O` (exact constants and 40 signed tuples).
  - `sides.sh` (`-ftrapv`): matches `sides.log` byte-for-byte (`20,800` exact covers retained across `84,000` side tests).
  - `check.sh` (`-ftrapv`, `U = 2^{20}`): matches `check.log` byte-for-byte (`prelim 56,861`, `middle 609,297`, `7,519,274` coupled checks, `84,555` offset rejections, `0` pending).
  - `replay.sh` (`-fsanitize=undefined -fno-sanitize-recover=all`, `U = 2^{21}`): matches `replay.log` byte-for-byte (`prelim 56,861`, `middle 598,417`, `7,862,629` coupled checks, `82,636` offset rejections, `0` pending).

## 3. Stock Lean `v4.37.1` `module`-Mode Suite (`lean/`)
- **8 modules, 41/41 audited theorems** across 5 roots (`ForcedLine`: 10, `FourModes`: 10, `GridFull`: 6, `MissedSimplex`: 7, `SmallBranch`: 8; supporting modules `GridBase`, `GridLow`, `GridHigh`), compiled in `47s` with `-DwarningAsError=true` (`build/` size `6.1M`, zero duplicate Mathlib cache).
- Uses the read-only shared Mathlib `v4.37.1` cache (rev `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`).
- **Axioms (`lean/audit.log`):** 41/41 strictly within `{propext, Classical.choice, Quot.sound}`. Zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `extern`, `implemented_by`, or `partial`. Only the two original `set_option maxHeartbeats` annotations (`850000` in `FourModes`, `1500000` in `GridLow`) appear.
- **Kernel replay (`lean/leanchecker.log`):** `leanchecker -v` exited 0 on all 5 roots. Full SHA-256 manifest in `lean/receipt.json`.
- Only non-fatal compiler warning: `Mathlib.Data.Real.Basic` deprecation notice in `v4.37.1`.

## 4. House-Style `amsart` Manuscript (`paper/`)
- Source: `paper/gerling-mirror-tetrahedron.tex`; compiled PDF: `paper/gerling-mirror-tetrahedron.pdf` (`160.5 KiB`, `tectonic` exit 0, zero warnings, zero overfulls, zero underfulls).
- House-style, PDF, and Tectonic log check: **1/1 PASS**.
- Canonical identity (`Alexander J. D. Russell`, ORCID `0009-0005-1759-4460`, `30 December 2026`), calm 3-sentence UK AI disclosure strictly before `\begin{thebibliography}`, zero em-dashes, no horizontal rules inside tables, no private markers.
