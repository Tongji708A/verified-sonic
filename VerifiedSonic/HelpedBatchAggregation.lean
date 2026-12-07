import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Sonic's untrusted-helper mode batches `m` openings of `s(z_j, y)`. The helper performs one
heavy check; the verifier combines the `m` claimed evaluations with public random weights.
A few random challenges then extract the low-degree error polynomial.
-/

namespace VerifiedSonic.HelpedBatchAggregation

variable {R : Type*} [CommRing R]

/-- Weighted sum of opening errors `evalS j - claimedS j`. -/
def helpedBatchAggregate {m : ℕ} (randW evalS claimedS : Fin m → R) : R :=
  ∑ j : Fin m, randW j * (evalS j - claimedS j)

/-- Gap between `s(z, y)` and the swapped opening `s'(y, z)`. -/
def symmetryGap (s_zy s_yz : R) : R :=
  s_zy - s_yz

theorem helped_batch_sound_on_valid {m : ℕ} (evalS claimedS randW : Fin m → R)
    (h : ∀ j : Fin m, evalS j = claimedS j) :
    ∑ j : Fin m, randW j * (evalS j - claimedS j) = 0 := by
  refine Finset.sum_eq_zero ?_
  intro j _
  rw [h j, sub_self, mul_zero]

theorem helped_amortized_cost_beats_unhelped (heavyCheck lightCheck m : ℕ)
    (hLight : 2 * lightCheck ≤ heavyCheck) (hPos : heavyCheck > 0) (hm : m ≥ 3) :
    m * lightCheck + heavyCheck < m * heavyCheck := by
  nlinarith

theorem two_challenge_helper_extract (d0 d1 γ1 γ2 inv : R)
    (h1 : d0 + γ1 * d1 = 0) (h2 : d0 + γ2 * d1 = 0) (hinv : (γ1 - γ2) * inv = 1) :
    d0 = 0 ∧ d1 = 0 := by
  have hdiff : (γ1 - γ2) * d1 = 0 := by
    have hsub : (d0 + γ1 * d1) - (d0 + γ2 * d1) = 0 := by
      rw [h1, h2, sub_self]
    have hring : (d0 + γ1 * d1) - (d0 + γ2 * d1) = (γ1 - γ2) * d1 := by ring
    rw [← hring]
    exact hsub
  have hd1 : d1 = 0 := by
    calc
      d1 = 1 * d1 := by ring
      _ = ((γ1 - γ2) * inv) * d1 := by rw [hinv]
      _ = inv * ((γ1 - γ2) * d1) := by ring
      _ = inv * 0 := by rw [hdiff]
      _ = 0 := by ring
  refine ⟨?_, hd1⟩
  rw [hd1, mul_zero, add_zero] at h1
  exact h1

theorem symmetry_sXY_check (s_zy s_yz : R) (h : symmetryGap s_zy s_yz = 0) :
    s_zy = s_yz :=
  sub_eq_zero.mp h

theorem three_proof_vandermonde_helper_extract
    (d0 d1 d2 a b c invAB invAC invBC : R)
    (ha : d0 + a * d1 + a ^ 2 * d2 = 0)
    (hb : d0 + b * d1 + b ^ 2 * d2 = 0)
    (hc : d0 + c * d1 + c ^ 2 * d2 = 0)
    (hab : (a - b) * invAB = 1)
    (hac : (a - c) * invAC = 1)
    (hbc : (b - c) * invBC = 1) :
    d0 = 0 ∧ d1 = 0 ∧ d2 = 0 := by
  have pair :
      ∀ (x y : R) (inv : R),
        d0 + x * d1 + x ^ 2 * d2 = 0 →
        d0 + y * d1 + y ^ 2 * d2 = 0 →
        (x - y) * inv = 1 →
        d1 + (x + y) * d2 = 0 := by
    intro x y inv hx hy hinv
    have hsub :
        (d0 + x * d1 + x ^ 2 * d2) - (d0 + y * d1 + y ^ 2 * d2) = 0 := by
      rw [hx, hy, sub_self]
    have hring :
        (d0 + x * d1 + x ^ 2 * d2) - (d0 + y * d1 + y ^ 2 * d2) =
          (x - y) * (d1 + (x + y) * d2) := by ring
    have hfac : (x - y) * (d1 + (x + y) * d2) = 0 := by
      rw [← hring]
      exact hsub
    calc
      d1 + (x + y) * d2 = 1 * (d1 + (x + y) * d2) := by ring
      _ = ((x - y) * inv) * (d1 + (x + y) * d2) := by rw [hinv]
      _ = inv * ((x - y) * (d1 + (x + y) * d2)) := by ring
      _ = inv * 0 := by rw [hfac]
      _ = 0 := by ring
  have hAB : d1 + (a + b) * d2 = 0 := pair a b invAB ha hb hab
  have hAC : d1 + (a + c) * d2 = 0 := pair a c invAC ha hc hac
  have hgap : (b - c) * d2 = 0 := by
    have hsub : (d1 + (a + b) * d2) - (d1 + (a + c) * d2) = 0 := by
      rw [hAB, hAC, sub_self]
    have hring :
        (d1 + (a + b) * d2) - (d1 + (a + c) * d2) = (b - c) * d2 := by ring
    rw [← hring]
    exact hsub
  have hd2 : d2 = 0 := by
    calc
      d2 = 1 * d2 := by ring
      _ = ((b - c) * invBC) * d2 := by rw [hbc]
      _ = invBC * ((b - c) * d2) := by ring
      _ = invBC * 0 := by rw [hgap]
      _ = 0 := by ring
  have hd1 : d1 = 0 := by
    rw [hd2, mul_zero, add_zero] at hAB
    exact hAB
  have hd0 : d0 = 0 := by
    rw [hd1, hd2, mul_zero, mul_zero, add_zero, add_zero] at ha
    exact ha
  exact ⟨hd0, hd1, hd2⟩

end VerifiedSonic.HelpedBatchAggregation
