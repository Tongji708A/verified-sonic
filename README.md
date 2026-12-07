# Verified Sonic Universal & Updatable zk-SNARK Algebra in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-sonic/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-sonic/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Sonic: Zero-Knowledge SNARKs from Linear-Size Universal and Updatable Structured Reference Strings* by Mary Maller, Sean Bowe, Markulf Kohlweiss, and Sarah Meiklejohn (ACM CCS 2019, pp. 2111–2128 / [IACR ePrint 2019/099](https://eprint.iacr.org/2019/099)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Sonic** (19 machine-checked declarations across 4 modules, kernel trust level 0):

- **Laurent Constant-Term Constraint Encoding (`BivariateLaurentSystem.lean`)**: Proves that pairing `(a_i X^i, b_i X^{-i})` isolates `∑ a_i b_i` in the `X^0` constant coefficient while separating cross-wire products into non-zero `X^{i-j}` powers!
- **Sequential Updatable SRS (`UpdatableUniversalSRS.lean`)**: Proves one-honest-updater trapdoor unpredictability and monomial-power preservation `(x_0 · ∏ δ_j)^d`.
- **Helped Mode Amortization (`HelpedBatchAggregation.lean`)**: Proves batching soundness and `O(1)` amortized verifier cost across `m` proofs.
- **`X^0` SRS Gap Soundness (`SonicSoundnessExtractor.lean`)**: Exhibits an immediate circuit forgery if `g^{α x^0} = g^α` is accidentally included in Sonic's `α`-tagged SRS (letting a prover commit to a polynomial with non-zero constant term!), and proves extraction when `X^0` is excluded!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Sonic's Laurent constant-term encoding `ct_X(r(X, 1) · r(1, X) - t_lin(X, Y)) = 0` unifying multiplicative and linear gates | `laurentProd2_expansion`, `sonic_const_term_vanishes_iff_constraint`, `laurentConstTerm_add_left`, `laurentConstTerm_smul_left`, `embed_mul_gate_via_Y_powers` | [`BivariateLaurentSystem.lean`](VerifiedSonic/BivariateLaurentSystem.lean) |
| Sequential universal SRS update `x_{k+1} = x_k · δ_{k+1}` preserving monomial structure under non-zero contributors | `srsPower_update_mul`, `two_updates_associative`, `unit_update_preserves_invertibility`, `one_honest_updater_bijection`, `zero_delta_annihilates_positive_powers` | [`UpdatableUniversalSRS.lean`](VerifiedSonic/UpdatableUniversalSRS.lean) |
| Sonic's untrusted-helper mode amortizing `m` linear-polynomial `s(z_j, Y)` evaluations into `O(1)` marginal verifier checks | `helped_batch_sound_on_valid`, `helped_amortized_cost_beats_unhelped`, `two_challenge_helper_extract`, `symmetry_sXY_check`, `three_proof_vandermonde_helper_extract` | [`HelpedBatchAggregation.lean`](VerifiedSonic/HelpedBatchAggregation.lean) |
| Missing-`α x^0` SRS gap forgery counterexample (if `α · 1` is exposed in SRS!) and constant-term soundness extraction | `srs_zero_power_leak_forgery`, `concrete_int_zero_power_forgery`, `gap_constrained_comm_forces_zero_const`, `gap_constrained_ring_unit_two` | [`SonicSoundnessExtractor.lean`](VerifiedSonic/SonicSoundnessExtractor.lean) |

Total machine-checked declarations audited: **19** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Catastrophic Constant-Term Forgery If `g^{α x^0}` Is Included in Sonic's SRS ([`SonicSoundnessExtractor.lean`](VerifiedSonic/SonicSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Sonic forces the constant term of `t(X, Y)` to be `0` precisely by omitting `i = 0` from `{g^{α x^i}}_{i ≠ 0}`; including `i = 0` allows a prover to commit to `t(X, Y) = c_0 ≠ 0` with a valid `α`-tag and forge unsatisfied circuits!
   - **Our Solution**: We formalize this `i = 0` leakage forgery witness and prove that restricting `α`-tagged SRS powers to `i ≠ 0` forces the committed constant coefficient to vanish.
2. **Zero-Multiplier SRS Annihilation (`δ = 0`, [`UpdatableUniversalSRS.lean`](VerifiedSonic/UpdatableUniversalSRS.lean))**:
   - **Open Problem During Verification**: A malicious SRS updater choosing `δ = 0` collapses all powers `x'^i = 0` for `i ≥ 1`.
   - **Our Solution**: We prove non-degeneracy preservation whenever every update proof enforces `IsUnit δ`.

## Scope

This repository mechanizes Laurent constant-term gate encoding, sequential SRS updatability, helped-mode batch amortization, and missing-zero-exponent soundness of Sonic.

## Axiom Audit

[`VerifiedSonic/Audit/Axioms.lean`](VerifiedSonic/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedSonic/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_sonic,
  author       = {Xu, Hao},
  title        = {{Verified Sonic}: A {Lean~4} Formalization of Bivariate {Laurent} Constraint Polynomials, Updatable {SRS} Chains, Helped Batching, and Missing-Zero-Power Soundness},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-sonic}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Sonic: Zero-Knowledge SNARKs from Linear-Size Universal and Updatable Structured Reference Strings* by Mary Maller, Sean Bowe, Markulf Kohlweiss, and Sarah Meiklejohn (ACM CCS 2019, pp. 2111–2128 / [IACR ePrint 2019/099](https://eprint.iacr.org/2019/099)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
