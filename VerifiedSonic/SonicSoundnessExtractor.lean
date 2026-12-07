import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Int.Basic

/-!
Sonic (Maller et al.) checks an `α`-tagged commitment by the pairing equation
`tag = alpha * comm`. The SRS is supposed to publish only the shifted powers
`alpha * xinv` and `alpha * x`, omitting the constant basis element `alpha * x^0`.
If that element leaks, a prover can tag an arbitrary constant error and still
pass the check. Two independent evaluations of a gap-constrained commitment
(no `x^0` basis) recover the constant and force it to vanish.
-/

namespace VerifiedSonic.SonicSoundnessExtractor

/-- Leaked SRS element `alpha * x^0`, together with the legitimate shifts. -/
def leakedTag {R : Type*} [CommRing R]
    (alpha xinv x c_neg1 c_0 c_1 : R) : R :=
  c_neg1 * (alpha * xinv) + c_0 * alpha + c_1 * (alpha * x)

/-- Claimed commitment polynomial evaluated at the trapdoor. -/
def claimedComm {R : Type*} [CommRing R]
    (xinv x c_neg1 c_0 c_1 : R) : R :=
  c_neg1 * xinv + c_0 + c_1 * x

/--
If `alpha` itself sits in the SRS, the linear combination
`c_neg1 * (alpha * xinv) + c_0 * alpha + c_1 * (alpha * x)`
equals `alpha * (c_neg1 * xinv + c_0 + c_1 * x)` for every coefficient,
including every nonzero constant error `c_0`. The pairing check accepts an
unsatisfied circuit.
-/
theorem srs_zero_power_leak_forgery
    {R : Type*} [CommRing R]
    (alpha xinv x c_neg1 c_0 c_1 : R)
    (hunsat : c_0 ≠ 0) :
    leakedTag alpha xinv x c_neg1 c_0 c_1 =
      alpha * claimedComm xinv x c_neg1 c_0 c_1 ∧
      c_0 ≠ 0 := by
  refine ⟨?_, hunsat⟩
  unfold leakedTag claimedComm
  ring

/-- Explicit integer witness: constant error `42` still passes the check. -/
theorem concrete_int_zero_power_forgery :
    let alpha : ℤ := 3
    let xinv : ℤ := 5
    let x : ℤ := 7
    let c_neg1 : ℤ := 11
    let c_0 : ℤ := 42
    let c_1 : ℤ := 13
    c_0 = 42 ∧ c_0 ≠ 0 ∧
      leakedTag alpha xinv x c_neg1 c_0 c_1 =
        alpha * claimedComm xinv x c_neg1 c_0 c_1 := by
  decide

/--
A gap-constrained commitment has no constant basis element, so the prover
opens `c_neg1 * xinv + c_1 * x`. If that equals the target Laurent value
`target_neg1 * xinv + c_0 + target_1 * x` at both `(1, 1)` and `(-1, -1)`,
adding the two integer equations yields `2 * c_0 = 0`, hence `c_0 = 0`.
-/
theorem gap_constrained_comm_forces_zero_const
    (c_neg1 c_1 target_neg1 c_0 target_1 : ℤ)
    (hPos :
      c_neg1 * (1 : ℤ) + c_1 * (1 : ℤ) =
        target_neg1 * (1 : ℤ) + c_0 + target_1 * (1 : ℤ))
    (hNeg :
      c_neg1 * (-1 : ℤ) + c_1 * (-1 : ℤ) =
        target_neg1 * (-1 : ℤ) + c_0 + target_1 * (-1 : ℤ)) :
    c_0 = 0 := by
  have htwice : (2 : ℤ) * c_0 = 0 := by
    linarith
  omega

/--
Same cancellation in any commutative ring where `2` is a unit: the sum and
difference of the two openings isolate `2 * c0`, and multiplying by the
inverse of `2` kills the constant.
-/
theorem gap_constrained_ring_unit_two
    {R : Type*} [CommRing R]
    (inv2 a b a' c0 b' : R)
    (h2 : (2 : R) * inv2 = 1)
    (hPlus : a + b = a' + c0 + b')
    (hMinus : -a - b = -a' + c0 - b') :
    c0 = 0 := by
  have hSum :
      (a + b) + (-a - b) = (a' + c0 + b') + (-a' + c0 - b') := by
    rw [hPlus, hMinus]
  have hLeft : (a + b) + (-a - b) = 0 := by
    ring
  have hRight : (a' + c0 + b') + (-a' + c0 - b') = (2 : R) * c0 := by
    ring
  have htwice : (2 : R) * c0 = 0 := by
    rw [hLeft, hRight] at hSum
    exact hSum.symm
  calc
    c0 = (1 : R) * c0 := by ring
    _ = ((2 : R) * inv2) * c0 := by rw [h2]
    _ = inv2 * ((2 : R) * c0) := by ring
    _ = inv2 * 0 := by rw [htwice]
    _ = 0 := by ring

end VerifiedSonic.SonicSoundnessExtractor
