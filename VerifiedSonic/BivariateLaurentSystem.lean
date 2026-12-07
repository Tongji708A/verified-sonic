import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

/-!
Sonic (Maller et al., ACM CCS 2019) models a constraint polynomial as a product of a
positive-power Laurent factor and a negative-power factor. The coefficient of `X^0` in
that product is the Hadamard inner product of the two coefficient vectors.
-/

namespace VerifiedSonic.BivariateLaurentSystem

variable {R : Type*} [CommRing R]

/-- Constant term of `r_pos(X) * r_neg(X)` for coefficient vectors `a` and `b`. -/
def laurentConstTerm (n : ℕ) (a b : Fin n → R) : R :=
  Finset.univ.sum fun i => a i * b i

/-- Concrete two-wire product `(a1*X + a2*X^2) * (b1*Xinv + b2*Xinv^2)`. -/
def laurentProd2 (a1 a2 b1 b2 X Xinv : R) : R :=
  (a1 * X + a2 * X ^ 2) * (b1 * Xinv + b2 * Xinv ^ 2)

theorem laurentProd2_expansion (a1 a2 b1 b2 X Xinv : R) (h : X * Xinv = 1) :
    laurentProd2 a1 a2 b1 b2 X Xinv =
      (a1 * b1 + a2 * b2) + a2 * b1 * X + a1 * b2 * Xinv := by
  unfold laurentProd2
  have hPos : X ^ 2 * Xinv = X := by
    calc
      X ^ 2 * Xinv = X * (X * Xinv) := by ring
      _ = X * 1 := by rw [h]
      _ = X := by ring
  have hNeg : X * Xinv ^ 2 = Xinv := by
    calc
      X * Xinv ^ 2 = (X * Xinv) * Xinv := by ring
      _ = 1 * Xinv := by rw [h]
      _ = Xinv := by ring
  have hCancel : X ^ 2 * Xinv ^ 2 = 1 := by
    calc
      X ^ 2 * Xinv ^ 2 = (X * Xinv) ^ 2 := by ring
      _ = 1 ^ 2 := by rw [h]
      _ = 1 := by ring
  calc
    (a1 * X + a2 * X ^ 2) * (b1 * Xinv + b2 * Xinv ^ 2) =
        a1 * b1 * (X * Xinv) + a1 * b2 * (X * Xinv ^ 2) +
          a2 * b1 * (X ^ 2 * Xinv) + a2 * b2 * (X ^ 2 * Xinv ^ 2) := by ring
    _ = a1 * b1 * 1 + a1 * b2 * Xinv + a2 * b1 * X + a2 * b2 * 1 := by
      rw [h, hPos, hNeg, hCancel]
    _ = (a1 * b1 + a2 * b2) + a2 * b1 * X + a1 * b2 * Xinv := by ring

theorem sonic_const_term_vanishes_iff_constraint (a1 a2 b1 b2 kY : R) :
    (a1 * b1 + a2 * b2) - kY = 0 ↔ a1 * b1 + a2 * b2 = kY :=
  sub_eq_zero

theorem laurentConstTerm_add_left (n : ℕ) (a a' b : Fin n → R) :
    laurentConstTerm n (fun i => a i + a' i) b =
      laurentConstTerm n a b + laurentConstTerm n a' b := by
  unfold laurentConstTerm
  simp only [add_mul]
  exact Finset.sum_add_distrib

theorem laurentConstTerm_smul_left (n : ℕ) (c : R) (a b : Fin n → R) :
    laurentConstTerm n (fun i => c * a i) b = c * laurentConstTerm n a b := by
  unfold laurentConstTerm
  have hsum : ∀ s : Finset (Fin n),
      ∑ i ∈ s, (c * a i) * b i = c * ∑ i ∈ s, a i * b i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi, ih, mul_add]
      ring
  exact hsum Finset.univ

theorem embed_mul_gate_via_Y_powers (a1 a2 b1 b2 c1 c2 : R)
    (h0 : (a1 * b1 - c1) + (0 : R) * (a2 * b2 - c2) = 0)
    (h1 : (a1 * b1 - c1) + (1 : R) * (a2 * b2 - c2) = 0) :
    a1 * b1 = c1 ∧ a2 * b2 = c2 := by
  have hz : a1 * b1 - c1 = 0 := by
    simpa [zero_mul, add_zero] using h0
  have hsum : a1 * b1 - c1 + (a2 * b2 - c2) = 0 := by
    simpa [one_mul] using h1
  refine ⟨sub_eq_zero.mp hz, ?_⟩
  have hdiff : a2 * b2 - c2 = 0 := by
    rw [hz, zero_add] at hsum
    exact hsum
  exact sub_eq_zero.mp hdiff

end VerifiedSonic.BivariateLaurentSystem
