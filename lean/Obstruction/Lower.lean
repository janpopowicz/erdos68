/- A lower bound for the reduced denominator with two free endpoints. -/
module
public import Obstruction.Denominator
public import Obstruction.Reciprocals

@[expose] public section
open Finset
namespace E68.Obstruction
noncomputable section

variable {N m M H p : ℕ}

theorem cutoff_log (N : ℕ) (hp : p.Prime) :
    F N * (1 / (p:ℝ)) ≤ cutoff N p * Real.log p + Real.log p := by
  have hh : (N.factorial : ℝ) ≤ (p.factorial : ℝ)^(cutoff N p+1) := by
    exact_mod_cast (cutoff_max N hp.two_le).le
  have h := Real.log_le_log (by positivity) hh
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at h
  have he := mul_le_mul_of_nonneg_left (log_factorial_upper p)
    (show (0:ℝ) ≤ (cutoff N p:ℝ)+1 by positivity)
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (by exact_mod_cast hp.pos : 0 < (p:ℝ))]
  exact (h.trans he).trans_eq (by ring)

theorem log_den_bound (hm : m ≤ M) (hM : 32 ≤ M) (hH : M ≤ H) (hN : H*H ≤ N) :
    F N * (Real.log (Real.log H + 2) - Real.log (Real.log M + 13)) - Real.log 4 * H ≤
      Real.log (approx N m).den := by
  let s := H.primesLE \ M.primesLE
  have hg (p : ℕ) (hp : p ∈ s) : p.Prime ∧ M < p ∧ p*p ≤ N := by
    obtain ⟨hl,hu⟩ := mem_sdiff.mp hp
    obtain ⟨h,hh⟩ := Nat.mem_primesLE.mp hl
    exact ⟨hh,lt_of_not_ge (fun e => hu (Nat.mem_primesLE.mpr ⟨e,hh⟩)),
      (Nat.mul_le_mul h h).trans hN⟩
  have he (p : ℕ) (hp : p ∈ s) : (approx N m).den.factorization p = cutoff N p := by
    obtain ⟨h,hl,hu⟩ := hg p hp
    exact prime_survives h (by omega) hu (by omega)
  have hc : s ⊆ (approx N m).den.factorization.support := by
    intro p hp
    obtain ⟨h,hl,hu⟩ := hg p hp
    rw [Finsupp.mem_support_iff, he p hp]
    exact (h.pos.trans_le (cutoff_large (by omega) hu)).ne'
  have hu : ∑ p ∈ s, (cutoff N p : ℝ) * Real.log p ≤ Real.log (approx N m).den := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hc
      (fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (log_nat_nonneg p)))
    apply sum_le_sum
    intro p hp
    rw [he p hp]
  have ht : ∑ p ∈ s, Real.log p ≤ Real.log 4 * H := by
    refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x (show (0:ℝ) ≤ H by positivity))
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun p _ _ => log_nat_nonneg p)
  rw [sub_le_iff_le_add]
  calc
    _ ≤ F N * ∑ p ∈ s, (1:ℝ)/p :=
      mul_le_mul_of_nonneg_left (reciprocal_interval (by omega : 0 < M) hH)
        (log_nat_nonneg _)
    _ ≤ ∑ p ∈ s, ((cutoff N p : ℝ) * Real.log p + Real.log p) := by
      rw [mul_sum]
      exact sum_le_sum fun p hp => cutoff_log N (hg p hp).1
    _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add hu ht

end
end E68.Obstruction
