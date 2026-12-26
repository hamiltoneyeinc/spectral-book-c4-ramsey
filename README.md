# Exact Book and Quadrilateral-Book Ramsey Numbers via Spectral Moment Obstructions and Formal Verification

**Author:** Christopher Hamilton (ORCID: `0009-0007-5367-8615`)  
**Zenodo Permanent Archive (v1.2.0):** [`doi:10.5281/zenodo.25657400`](https://doi.org/10.5281/zenodo.25657400) (Concept DOI: [`10.5281/zenodo.25536722`](https://doi.org/10.5281/zenodo.25536722); supersedes `v1.1.0` `10.5281/zenodo.25579406` and `v1.0.0` `10.5281/zenodo.25536723`) | **Summary Page:** [hamiltoneyeinc.github.io](https://hamiltoneyeinc.github.io/posts/spectral-book-c4-ramsey-20261222/) | **`leaps-in-bounds` PRs:** [#692](https://github.com/daniel-munro/leaps-in-bounds/pull/692), [#693](https://github.com/daniel-munro/leaps-in-bounds/pull/693)  
**Manuscript:** [Preprint PDF (`paper/main.pdf`)](paper/main.pdf) | [LaTeX Source](paper/main.tex) | [Zenodo Metadata](zenodo.json) | [MIT License](LICENSE) | [v1.2.0 Attribution Receipt](receipts/attribution_update_v120.json) | [Legacy v1.0.0 Receipt (frozen)](receipts/verification_receipt.json) | [Figure Generator](scripts/build_figures.py)

## Summary (v1.2.0, December 26, 2026)

A mathematical preprint, ten Lean 4.33.1 formal proof modules (plus three shared base modules and two `leaps-in-bounds` adapter modules; zero `sorry`, `leanchecker` exit 0, standard axioms only), twelve dual-verified `graph6` witness graphs, and standalone verification scripts supplying **50 machine-checked Lean 4.33.1 upper bounds** across gap-five books, even gap-six books, and quadrilateral-book graphs. Reconciled against all prior art surveyed through December 25, 2026 (including Luis Boza, August 24, 2026, `10.5281/zenodo.22086492`), **43 upper bounds were new strict improvements at release** and **7 of the 11 exact values in our original table advanced surveyed bounds** (plus **4 independent confirmations** of prior exact values by `latenights054` and Boza). Subsequent to v1.0.0, Adam Henriksson (`10.5281/zenodo.25566031` and `10.5281/zenodo.25566059`) paired 17 cyclic lower witnesses with our upper bounds to close 17 additional exact book Ramsey numbers.

## Headline Results (Reconciled v1.2.0 Counts)

- **7 New Exact Ramsey Values (+ 4 Independent Confirmations; + 17 Downstream Pairings by Henriksson):**
  - 6 solo off-diagonal book exact values: `R(B_13, B_18) = 63`, `R(B_15, B_20) = 71`, `R(B_18, B_23) = 83`, `R(B_14, B_20) = 69`, `R(B_16, B_22) = 77`, and `R(B_18, B_24) = 85` (upper bounds in Lean, lower witnesses dual-verified in Python).
  - 1 new quadrilateral-book upper-bound closure: `R(C_4, B_31) = 44`, closing Boza's `[44, 45]` interval (Boza Cor. 4.4 lower bound confirmed by our 43-vertex `PG(2,7)` witness; Chen and Zhong later claimed `= 44` independently, unrefereed).
  - 4 independent confirmations excluded from novelty claims: `R(B_8, B_13) = 43` and `R(B_10, B_15) = 51` (`latenights054`, `10.5281/zenodo.25510270`, 15h prior, with `laserbear` witnesses) and `R(C_4, B_29) = 42` and `R(C_4, B_30) = 43` (Luis Boza, `10.5281/zenodo.22086492`, Aug 24, 2026, Cor. 5.2).
- **43 New Unconditional Strict Upper-Bound Improvements (50 Lean 4.33.1 Upper Bounds Total):** 35 new gap-five book upper bounds (plus 2 independent at `m in {8, 10}`), 7 new even gap-six book upper bounds (`m in {12,14,16,18,20,22,28}`), and 1 new exact `C_4`-book upper bound (`B_31 <= 44`). After Henriksson's 17 pairings, these 43 priority-qualified advances split into 24 exact values (6 solo + 18 paired) and 19 remaining upper-only orders (17 gap-five: `m in {7,9,35..43,45..50}`; 2 even gap-six: `m in {12,28}`).
- **3 Self-Contained `C_4`-Book Width-One Windows (Non-Novel Confirmations / Weaker):** `R(C_4, B_32) in {45, 46}` (independent Lean confirmation of `<= 46` implied via Boza Cor. 3.2 and unrefereed `R(C_4, K_{1,39}) = 46` proofs by `suitedaces`, Waddle, and Jain), `R(C_4, B_33) in {46, 47}` (confirming Boza Table 2), and `R(C_4, B_21) in {32, 33}` (strictly weaker than Boza's exact `32`; retired from open targets).
- **12 Archived Explicit Witnesses & 4 Catalogue Certificates:** 6 orbit-structured book graphs (62v to 84v) and 6 `ER(5)` / `PG(2,7)` polarity subgraphs (31v to 45v, confirming Boza's lower bounds) under `witnesses/`, plus `leaps-in-bounds` Lean adapters and certificate YAMLs under `leaps_certificates/`.

## Third-Party Credits and Revision Note (v1.2.0)

- **Luis Boza (DOI `10.5281/zenodo.22086492`, August 24, 2026):** Priority for `R(C_4, B_21) = 32`, `R(C_4, B_29) = 42`, `R(C_4, B_30) = 43` (Cor. 5.2), lower bounds on `B_29..33` (Cor. 4.4), `B_33 in [46, 47]` and `B_22..28,34` (Table 2), and general star-transfer inequalities (Cor. 3.2, Prop. 3.4, Prop. 5.1). Revision `v1.2.0` updates counts, Figure 1, the visual proof card, and bibliography accordingly while keeping all Lean modules, adapters, witnesses, `scripts/verify_all.py`, and legacy `receipts/verification_receipt.json` (whose historical v1.0.0 counts/page fields are superseded by `receipts/attribution_update_v120.json`) byte-identical to `v1.0.0`.
- **`suitedaces` (July 24, 2026), Zach Waddle (`zach7036/c4-star-ramsey`, August 1, 2026), and Bhav Jain (DOI `10.5281/zenodo.24768980`, December 3, 2026):** Unrefereed proofs of `R(C_4, K_{1,39}) = 46` implying `R(C_4, B_32) <= 46` via Boza Cor. 3.2; Waddle's shifted fifth-moment method also inspired `C4Book31_32.lean` and `C4Book32_33_21.lean`.
- **Y. Chen and Y. Zhong (`ChenDuan01/ramsey-quadrilateral-books`, December 23, 2026, unrefereed):** Independent `q = 6` claim `R(C_4, B_31) = 44` posted 24 hours after our v1.0.0 release.
- **`latenights054` (DOI `10.5281/zenodo.25510270`, December 22, 2026, 02:08:10 UTC):** Priority for `R(B_8, B_13) = 43` and `R(B_10, B_15) = 51` in Lean 4 (using `laserbear`'s witnesses).
- **Adam Henriksson (December 23, 2026):** *Seven book Ramsey numbers at a difference of five pages* (`10.5281/zenodo.25566031`) and *Two cyclic blocks for book Ramsey numbers at gaps five and six* (`10.5281/zenodo.25566059`), pairing 17 cyclic lower witnesses with our v1.0.0 upper bounds.
- **`laserbear`, G. Royle & D. Holt (`10.5281/zenodo.4010122`), `iFrav` (R. Varfolomeev) & `himin397`, and `akfldk1028` (PR #668):** Book lower-bound witnesses and `leaps-in-bounds` certificates (including our withdrawal of 6 overlapping lower bounds in favor of `akfldk1028`; `laserbear` PR #773 later raised `B(10,20)` to `>= 59`).
- This version supersedes earlier versions and mirrors.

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
3. **Compile manuscript PDF from LaTeX source:**
   ```bash
   cd paper && export SOURCE_DATE_EPOCH=1797940800 && pdflatex -interaction=nonstopmode main.tex && pdflatex -interaction=nonstopmode main.tex
   ```

## Citation (BibTeX)

```bibtex
@misc{Hamilton2026UnifiedBookC4Ramsey,
  author  = {Hamilton, Christopher},
  title   = {Exact Book and Quadrilateral-Book Ramsey Numbers via Spectral Moment Obstructions and Formal Verification},
  year    = {2026},
  version = {1.2.0},
  doi     = {10.5281/zenodo.25657400},
  url     = {https://doi.org/10.5281/zenodo.25657400},
  note    = {Concept DOI 10.5281/zenodo.25536722; Preprint and Lean 4.33.1 formal verification archive}
}
```
