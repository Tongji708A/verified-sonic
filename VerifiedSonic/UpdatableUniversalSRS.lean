import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Ring

/-!
Sonic (Maller et al., ACM CCS 2019) uses a sequential updatable universal
structured reference string. Each updater multiplies the secret trapdoor by a
fresh scalar, and the published monomials are powers of that trapdoor.
-/

namespace VerifiedSonic.UpdatableUniversalSRS

variable {R : Type*} [CommRing R]

/-- One sequential SRS update: multiply the previous trapdoor by a fresh scalar. -/
def updateTrapdoor (x delta : R) : R :=
  x * delta

/-- Degree-`d` monomial of the universal SRS for trapdoor `x`. -/
def srsPower (x : R) (d : ℕ) : R :=
  x ^ d

theorem srsPower_update_mul (x delta : R) (d : ℕ) :
    srsPower (updateTrapdoor x delta) d = srsPower x d * delta ^ d := by
  unfold srsPower updateTrapdoor
  exact mul_pow x delta d

theorem two_updates_associative (x d1 d2 : R) :
    updateTrapdoor (updateTrapdoor x d1) d2 = updateTrapdoor x (d1 * d2) := by
  unfold updateTrapdoor
  ring

theorem unit_update_preserves_invertibility (x delta invX invD : R)
    (hx : x * invX = 1) (hd : delta * invD = 1) :
    updateTrapdoor x delta * (invX * invD) = 1 := by
  unfold updateTrapdoor
  calc
    (x * delta) * (invX * invD) = (x * invX) * (delta * invD) := by ring
    _ = 1 * 1 := by rw [hx, hd]
    _ = 1 := by ring

/-- An honest updater who knows a two-sided inverse of the previous trapdoor
induces a bijection `delta ↦ x_prev * delta`. A uniform update scalar therefore
yields a uniform new trapdoor. -/
theorem one_honest_updater_bijection (x_prev invPrev : R) (h : x_prev * invPrev = 1) :
    (∀ delta : R, invPrev * updateTrapdoor x_prev delta = delta) ∧
      (∀ x_new : R, updateTrapdoor x_prev (invPrev * x_new) = x_new) := by
  constructor
  · intro delta
    unfold updateTrapdoor
    calc
      invPrev * (x_prev * delta) = (invPrev * x_prev) * delta := by rw [← mul_assoc]
      _ = (x_prev * invPrev) * delta := by rw [mul_comm invPrev x_prev]
      _ = 1 * delta := by rw [h]
      _ = delta := by rw [one_mul]
  · intro x_new
    unfold updateTrapdoor
    calc
      x_prev * (invPrev * x_new) = (x_prev * invPrev) * x_new := by rw [← mul_assoc]
      _ = 1 * x_new := by rw [h]
      _ = x_new := by rw [one_mul]

theorem zero_delta_annihilates_positive_powers (x : R) (d : ℕ) (hd : 1 ≤ d) :
    srsPower (updateTrapdoor x 0) d = 0 := by
  unfold srsPower updateTrapdoor
  rw [mul_zero]
  have hd0 : d ≠ 0 := by omega
  exact zero_pow hd0

end VerifiedSonic.UpdatableUniversalSRS
