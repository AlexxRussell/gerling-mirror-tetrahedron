# Direct-Motion Mirror Dissections of Tetrahedra and High-Dimensional Simplices

**Author:** Alexander J. D. Russell ([ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460))  
**Date:** 30 December 2026  
**GitHub Release:** [v1.0.0](https://github.com/AlexxRussell/gerling-mirror-tetrahedron/releases/tag/v1.0.0)  
**Zenodo DOI:** [`10.5281/zenodo.25807494`](https://doi.org/10.5281/zenodo.25807494)

## Summary

Resolves Gerling's 1844 mirror-tetrahedron lower-bound and dimensional questions: proves m(T_0) >= 3 for T_0 = conv{(0,0,0),(4,0,0),(1,3,0),(1,1,3)} (even allowing nonconvex polyhedral pieces) and proves that for all sufficiently large n, some Euclidean n-simplex requires at least c(n+1)^(1/6) measurable pieces via an overlap rigidity theorem. Also establishes five structural results toward the open Part 1 max m(T) in {3,4,5,6}, verified with 41 Lean 4.37.1 module-mode theorems and exact C++20/Python replays.

## Repository Layout

- `paper/gerling-mirror-tetrahedron.tex` and `paper/gerling-mirror-tetrahedron.pdf`: archival manuscript (30 December 2026).
- `CITATION.cff`, `ZENODO_METADATA.json`, `SHA256SUMS`, `LICENSE`: citation metadata and digests.
- `lean/`: Lean 4.37.1 formalization.
- `verify/`: independent replay logs, optimization-safe runner, and verification summary.

## Acknowledgements and Use of Automated Tools

Automated reasoning tools and large language models were used to assist with proof search, computational verification, manuscript preparation, and formalization. All mathematical definitions, arguments, and statements remain the sole responsibility of the author. Every theorem reported as formally verified was independently checked by the unmodified stock Lean 4.37.1 kernel and `leanchecker` using only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Licensing

The manuscript and explanatory prose are licensed under CC-BY-4.0. Original verification code and companion data are licensed under the MIT License (see `LICENSE`).
