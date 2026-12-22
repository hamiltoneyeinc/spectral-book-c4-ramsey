# Exact Book and Quadrilateral-Book Ramsey Numbers via Spectral Moment Obstructions and Formal Verification

**Author:** Christopher Hamilton (ORCID: `0009-0007-5367-8615`)  
**Zenodo Permanent Archive:** [doi:10.5281/zenodo.25536723](https://doi.org/10.5281/zenodo.25536723) (Concept DOI: `10.5281/zenodo.25536722`) | **Summary Page:** [hamiltoneyeinc.github.io](https://hamiltoneyeinc.github.io/posts/spectral-book-c4-ramsey-20261222/) | **`leaps-in-bounds` PRs:** [#692](https://github.com/daniel-munro/leaps-in-bounds/pull/692), [#693](https://github.com/daniel-munro/leaps-in-bounds/pull/693)  
**Manuscript:** [10-page Preprint PDF](paper/main.pdf) | [LaTeX Source](paper/main.tex) | [Zenodo Metadata](zenodo.json) | [MIT License](LICENSE) | [Verification Receipt](receipts/verification_receipt.json) | [Figure Generator](scripts/build_figures.py)

## Summary

A 10-page mathematical preprint, ten Lean 4.33.1 formal proof modules (plus three shared base modules and two leaps-in-bounds adapter modules; zero sorry, leanchecker exit 0, standard axioms only), twelve dual-verified graph6 witness graphs, and standalone verification scripts determining eleven exact Ramsey numbers, forty-seven unconditional strict upper-bound improvements, and fifty machine-checked Lean 4.33.1 upper bounds across gap-five book Ramsey numbers, even gap-six book Ramsey numbers, and quadrilateral-book Ramsey numbers. For gap five, we prove R(B_m, B_{m+5}) <= 4m + 11 for m in {7, 8, 9, 10, 13, 15} and all thirty-one integers 17 <= m <= 50 where 4m + 20 is not a perfect square (37 strict improvements over Rousseau-Sheehan 1978), determining R(B_8, B_13) = 43 and R(B_10, B_15) = 51 (combining our Lean upper bounds with the externally credited December 18, 2026 witnesses submitted by laserbear), narrowing R(B_9, B_14) to {46, 47} (crediting laserbear and the Gordon Royle and Derek Holt 2020 vertex-transitive census) and R(B_7, B_12) <= 39 (crediting iFrav and himin397 for >= 37 on leaps-in-bounds main and akfldk1028 for pending PR #668 >= 38), and determining R(B_13, B_18) = 63, R(B_15, B_20) = 71, and R(B_18, B_23) = 83 via archived two-block cyclic witnesses dual-verified in Python. For even gap six, we prove R(B_m, B_{m+6}) <= 4m + 13 for m in {12, 14, 16, 18, 20, 22, 28} (7 strict improvements over 4m + 14) and determine R(B_14, B_20) = 69, R(B_16, B_22) = 77, and R(B_18, B_24) = 85 via archived orbit witnesses dual-verified in Python. For quadrilateral-book numbers, self-contained Mathlib-only Lean proofs (drawing shifted fifth-moment inspiration from zach7036/c4-star-ramsey, with zero external star-Ramsey axioms) prove the three exact values R(C_4, B_29) = 42, R(C_4, B_30) = 43, and R(C_4, B_31) = 44 together with three self-contained width-one windows R(C_4, B_32) in {45, 46} (improving the survey-derived bound 47 and matching the S(39) = 46 implication of zach7036/c4-star-ramsey), R(C_4, B_33) in {46, 47}, and R(C_4, B_21) in {32, 33} with six kernel-verified ER(5) and PG(2,7) witnesses.

## Headline Results

- **11 Exact Ramsey Values:** R(B_8, B_13) = 43 (external laserbear lower bound), R(B_10, B_15) = 51 (external laserbear lower bound), R(B_13, B_18) = 63, R(B_15, B_20) = 71, R(B_18, B_23) = 83, R(B_14, B_20) = 69, R(B_16, B_22) = 77, R(B_18, B_24) = 85 (upper bounds in Lean, lower witnesses dual-verified in Python), and R(C_4, B_29) = 42, R(C_4, B_30) = 43, R(C_4, B_31) = 44 (both upper and lower bounds proved inside Lean 4.33.1, with the archived lower witnesses also dual-verified in Python).
- **47 Unconditional Strict Upper-Bound Improvements (50 Lean 4.33.1 Upper Bounds Total):** 37 gap-five book upper bounds (m in {7,8,9,10,13,15} and all 31 non-square orders in 17 <= m <= 50), 7 even gap-six book upper bounds (m in {12,14,16,18,20,22,28}), and 3 unconditional exact C_4-book upper bounds (B_29 <= 42, B_30 <= 43, B_31 <= 44), plus 3 self-contained width-one C_4-book windows R(C_4, B_32) in {45, 46} (beating DS1 Rev. 18 / BoRa 47 and matching S(39)=46 from zach7036/c4-star-ramsey), R(C_4, B_33) in {46, 47}, and R(C_4, B_21) in {32, 33}.
- **12 Archived Explicit Witnesses & 4 Catalogue Certificates:** 6 orbit-structured book graphs (62v to 84v) and 6 ER(5) / PG(2,7) polarity subgraphs (31v to 45v) under witnesses/, plus leaps-in-bounds Lean adapters and certificate YAMLs under leaps_certificates/.

## Third-Party Credits and Priority Disclosures

- **laserbear:** Matching 42-vertex (B(8,13) >= 43) and 50-vertex (B(10,15) >= 51) lower-bound witnesses (December 18, 2026) and submission of the 45-vertex B(9,14) >= 46 witness in daniel-munro/leaps-in-bounds.
- **Gordon Royle and Derek Holt (2020):** Vertex-transitive graph census (DOI: 10.5281/zenodo.4010122), source of the 45-vertex B(9,14) >= 46 graph.
- **iFrav (Ruslan Varfolomeev) and himin397:** Merged B(7,12) >= 37 witness on leaps-in-bounds main.
- **akfldk1028:** Pending leaps-in-bounds PR #668 (December 22, 2026, 06:18:53Z) covering eight catalogued lower bounds including R(B_7, B_12) >= 38 (six of those eight overlapped our independent witnesses, which we withdrew from record claims and PR staging).
- **zach7036 (zach7036/c4-star-ramsey):** Methodological inspiration for the fifth-moment spectral polynomial bounds in C4Book31_32.lean and C4Book32_33_21.lean.

## Reproducible Verification Commands

1. **Clean-room witness and integrity replay (zero external dependencies):**
   ```bash
   sha256sum --strict -c SHA256SUMS
   env -i PATH=/usr/bin:/bin python3 scripts/verify_all.py
   ```
2. **Compile Lean 4.33.1 formal proofs and replay external kernel checker:**
   ```bash
   lake build
   lake env leanchecker UniversalRamsey BurndownWeapons Gap5RegularScout C4Book29_30 C4Book31_32 C4Book32_33_21 Gap6ClosureEven Gap6ClosureEvenExt Gap5ClosureEven Gap5ClosureOdd Gap5ClosureOddExt Gap5ClosureExt2 Gap5ClosureExt3
   ```
   *(Note: the two adapter modules under leaps_certificates/ target daniel-munro/leaps-in-bounds and import LeapsInBounds.Statements.BookRamsey; to build them inside a leaps-in-bounds checkout, copy lean/UniversalRamsey.lean, lean/Gap5RegularScout.lean, lean/Gap5ClosureEven.lean, lean/Gap5ClosureOdd.lean, and the two adapters into formal/LeapsInBounds/Proofs/ and prefix the three local imports `import UniversalRamsey` / `import Gap5RegularScout` with `LeapsInBounds.Proofs.`.)*
3. **Compile manuscript PDF from LaTeX source:**
   ```bash
   cd paper && export SOURCE_DATE_EPOCH=1797940800 && pdflatex -interaction=nonstopmode main.tex && pdflatex -interaction=nonstopmode main.tex
   ```

## Citation (BibTeX)

```bibtex
@misc{Hamilton2026UnifiedBookC4Ramsey,
  author = {Hamilton, Christopher},
  title  = {Exact Book and Quadrilateral-Book Ramsey Numbers via Spectral Moment Obstructions and Formal Verification},
  year   = {2026},
  doi    = {10.5281/zenodo.25536723},
  url    = {https://doi.org/10.5281/zenodo.25536723},
  note   = {Preprint and Lean 4.33.1 formal verification archive}
}
```
