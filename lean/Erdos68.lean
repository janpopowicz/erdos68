/-
Finite denominator restrictions for Erdős problem 68.
These statements leave the irrationality question open.
-/
module
public import Erdos68.Farey
public import Erdos68.Bounds

namespace E68
set_option exponentiation.threshold 3000001

public theorem bigFact_eq : (1000000 : ℕ).factorial = bigFact := by
  obtain ⟨x, bx, ex⟩ := bigFactProof
  have ef : fact = cutoff.factorial := (headProof.sound (by decide) rfl).1
  have ht := (bx.sound (by decide)).1
  rw [← ef, pow_one, pow_one] at ht
  exact ht.symm.trans ex

/-- No reduced fraction assumption is needed. -/
public theorem denominator_restrictions (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hs : (∑' n : ℕ, 1 / ((n + 2).factorial - 1 : ℝ)) = (p : ℝ) / q) :
    10 ^ 3000000 < q ∧ 10 ^ 220000 < q / Nat.gcd q (1000000 : ℕ).factorial := by
  have hp : S * q = p := (eq_div_iff (by exact_mod_cast hq.ne' : (q:ℝ) ≠ 0)).mp hs
  have h := numericalScaled.sound enclosureProof hq hp
  rw [← bigFact_eq] at h
  exact ⟨numerical.unscaled enclosureProof hq hp, h⟩

#print axioms denominator_restrictions
end E68
