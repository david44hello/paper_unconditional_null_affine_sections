# Unions of Zero-Length 3-Plane Sections Typically Have Dimension Below Codimension Plus 5/4

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v4` (2027-01-01)  
**Permanent record:** https://mathpreprints.org/HCRNR.NGLVC  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25881030  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25838393

## Abstract

Let m ≥ 1 and k ≥ 2 be integers, and let K ⊂ ℝ^(m+k) be a fixed compact set. For a linear k-plane V and an integer 1 ≤ j < k, let S^j_V(K) be the set of points x ∈ K whose parallel section K ∩ (x + V) has zero j-dimensional Hausdorff measure; at j = 1 this includes all singleton section points where K ∩ (x + V) consists solely of x. We prove unconditional dimension bounds across all plane dimensions k, all orders 1 ≤ j < k, and all codimensions m ≥ 1, without assuming any translated tube maximal hypothesis. For three-planes (k = 3), we prove dim_H S^1_V(K) ≤ m + 1.225 for almost every V via a two-count strip estimate at two scales and two computer-assisted exact rational linear-program recurrences (specified in full in Appendix A55 so they can be repeated from the text, refining the five-scale bound m + 1.228 of Appendix A54), together with a pure-hand proof reaching dim_H S^1_V(K) ≤ m + 1.24999 (crossing the quarter threshold m + 5/4 reached by a companion two-radius hand proof), using the three-dimensional Kakeya set theorem of Guth, Wang, and Zahl as the only higher-dimensional Kakeya input. For higher planes, we obtain unconditional zero-length (S^1_V(K)) bounds m + 1.585 at k = 4 (using Guth, Wang, and Zahl) and m + 1.987 at k = 5 (adding Katz and Zahl's four-dimensional maximal estimate), together with dim_H S^j_V(K) ≤ m + max(j, (k - 1)/2) for all k ≥ 5 with sharper entries for 6 ≤ k ≤ 14, and the sharp bound m + j whenever j ≥ 2 and either k ≤ 2j + 1 or m ≤ j + 1 (and whenever j ≥ 5 and either k ≤ 2j + 2 or m ≤ j + 2). Completely without Kakeya input, successive projections establish dim_H S^j_V(K) ≤ max(m + j, (m + dim_H K)/2) when min(m, k - j) ≤ 2^(j-1), dim_H S^j_V(K) ≤ m + max(j, 0.4k + 0.55), the golden-ratio bound m + αk + 2/3 (where α = (3 - √5)/2) whenever j ≤ (1 - 2α)k + 0.96, and sharp m + j whenever 3j ≥ 2m + 3 or 5j ≥ 2k + 3. We also prove an unconditional codimension reduction (a bound m + d at a single m_0 ≥ k - d implies it for every m ≥ 1), an unconditional joint point–direction Hausdorff dimension bound mk + (m + dim_P K)/2 for zero-dimensional sections and mk + max(m + j, (m + dim_P K)/2) for integer orders 1 ≤ j < k covering all pairs including exceptional directions, and, in a separate conditional theorem (together with three-dimensional Kakeya), stronger small-plane zero-length bounds: m + 1.476, m + 1.711, m + 1.920, m + 2.0307 for k = 4, 5, 6, 7 assuming OpenAI's translated tube maximal preprint, or m + 1.476 at k = 4 and m + 1.780 at k = 5 assuming OpenAI's weighted four-dimensional Kakeya preprint. Except for the sharpened three-plane bound m + 1.225 (whose two exact rational linear-program recurrences are specified in full in Appendix A55, extending the m + 1.228 recurrence of Appendix A54 and improving the pure-hand bound m + 1.24999), all main theorems are proved completely by hand; earlier intermediate appendices superseded by these proofs also contain finite rational-arithmetic feasibility systems and verification procedures specified in full (independent reproduction requires solving for the rational multipliers). The general m + 1 singleton-section problem remains open.

## Contents

- `paper/unconditional_null_affine_sections_v4.pdf`: the paper (v4, 537 pages).
- `paper/unconditional_null_affine_sections_v4.tex`: its LaTeX source.
- `lean/`: Lean 4 proofs and verification instructions (see [lean/README.md](lean/README.md)).
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_unconditional_null_affine_sections/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_unconditional_null_affine_sections/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-31 15:40:09 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982484** (`2026-12-31 16:38:04 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_unconditional_null_affine_sections/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_unconditional_null_affine_sections/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2027-01-01 06:20:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982589** (`2027-01-01 06:36:29 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_unconditional_null_affine_sections/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_unconditional_null_affine_sections/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2027-01-01 09:15:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982605** (`2027-01-01 09:34:01 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_unconditional_null_affine_sections/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_unconditional_null_affine_sections/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2027-01-01 23:10:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982681** (`2027-01-01 23:35:52 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
