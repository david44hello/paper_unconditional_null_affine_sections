<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

The formalized theorems are proved using only Lean's three standard axioms, with no custom Lean axioms and no external results assumed (partial formalization; scope and unformalized parts listed below).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | proofs accepted by Lean 4's kernel | passed |
| nanoda | independent proof checker | passed |
| Comparator | the 5 compared theorems match their stated Lean declarations in RegistryChallenge.lean | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_unconditional_null_affine_sections/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization

Theorem numbers as in version 4 of the paper.

Paper: *Unions of Zero-Length 3-Plane Sections Typically Have Dimension Below Codimension Plus 5/4* (Zenodo DOI `10.5281/zenodo.25881030`; concept DOI `10.5281/zenodo.25838393`).

## Scope (Partial Formalization)

This repository contains a **partial** machine-checked Lean 4 (`v4.37.1`, `Mathlib v4.37.1`) formalization proving **Theorem 1.4 (Unconditional codimension reduction, Appendix A2)** in full generality together with **Borel Frostman's Lemma in `ℝⁿ`** — **5 compared theorems** in total (see [CLAIM_MAP.tsv](CLAIM_MAP.tsv) and [WHAT_TO_READ.md](WHAT_TO_READ.md)).

Every compared theorem and supporting lemma in `NullAffineSections/` is proved from Lean's three standard axioms alone, with zero custom Lean axioms, zero external hypotheses assumed, and zero `sorry` in the solution library (`sorry` appears only in the comparison statement file `RegistryChallenge.lean`).

### What Is Formalized

| Paper Location | Claim Summary | Lean Declaration | File |
| --- | --- | --- | --- |
| Theorem 1.4 (`thm:red`, Appendix A2) | Codimension reduction (`m₀ →` all `m ≥ 1`) for singleton sections `S_V(K)` with optional Hausdorff/packing caps `h, h' ≥ 0` | `NullAffineSections.theorem_1_4_singleton` | `NullAffineSections/CodimensionReduction.lean` |
| Theorem 1.4 (`thm:red`, Appendix A2) | Codimension reduction (`m₀ →` all `m ≥ 1`) for `j`-null sections `S^j_V(K)` (`0 < j ≤ k`) with optional caps `h, h' ≥ 0` | `NullAffineSections.theorem_1_4_null` | `NullAffineSections/CodimensionReduction.lean` |
| Theorem 1.4 (`thm:red`, Appendix A2) | Unbounded-sequence plane-dimension transfer (`m₀(k) ≥ max(1, k - d) →` all `m ≥ 1, k ≥ 2`) for singleton sections `S_V(K)` | `NullAffineSections.theorem_1_4_unbounded_k_singleton` | `NullAffineSections/CodimensionReduction.lean` |
| Theorem 1.4 (`thm:red`, Appendix A2) | Unbounded-sequence plane-dimension transfer (`m₀(k) ≥ max(1, k - d) →` all `m ≥ 1, k ≥ 2, k ≥ j`) for `j`-null sections `S^j_V(K)` | `NullAffineSections.theorem_1_4_unbounded_k_null` | `NullAffineSections/CodimensionReduction.lean` |
| Appendix A2 (GMT foundation) | Classical Borel Frostman's Lemma in `ℝⁿ`: any Borel set `E ⊆ ℝⁿ` with `dim_H(E) > s ≥ 0` supports a Borel probability measure `μ` with `μ(E) = 1` and `μ(B(x, r)) ≤ C r^s` | `NullAffineSections.borelFrostman` | `NullAffineSections/Frostman.lean` |

### What Is Not Formalized Yet

The remaining five main theorems of version 4 of the paper are not yet formalized in this deposit:

- **Theorem 1.1 (`thm:three`):** unconditional three-plane bound `dim_H S^1_V(K) ≤ m + 1.225` (and pure-hand `m + 1.24999`), which uses the 3D Kakeya theorem of Guth–Wang–Zahl and the two-scale strip / exact rational linear-program recurrences of Appendices A54–A55.
- **Theorem 1.2 (`thm:higher`):** unconditional higher-plane and sharp linear-order bounds (relying on Guth–Wang–Zahl and the 4D maximal estimate of Katz–Zahl).
- **Theorem 1.3 (`thm:elem`):** Kakeya-free successive-projection bounds (Appendices A34 and A37).
- **Theorem 1.5 (`thm:joint`):** joint point–direction Hausdorff dimension bound `mk + max(m + j, (m + dim_P K)/2)`.
- **Theorem 1.6 (`thm:cond`):** conditional small-plane zero-length bounds under translated tube maximal / weighted 4D Kakeya hypotheses.

## How to Verify

From this `lean/` directory with Lean `4.37.1` installed:

```bash
./scripts/check.sh
```

Or run each step directly:

```bash
lake build NullAffineSections RegistryChallenge RegistrySolution
lake env lean PrintAxioms.lean
lake --no-cache comparator
```

See [WHAT_TO_READ.md](WHAT_TO_READ.md) for a module-by-module reading guide and [CLAIM_MAP.tsv](CLAIM_MAP.tsv) for the full claim map.

## License

Copyright (C) Dave Goel 2026–now. All rights reserved. See [../LICENSE](../LICENSE).
