/- Elementary explicit prime sum estimates from Legendre and Chebyshev. -/
module
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
open Finset
namespace E68.Obstruction
noncomputable section

def F (n : ℕ) := Real.log n.factorial
def weight (p : ℕ) := Real.log p / ((p : ℝ)-1)
def weightedPrimes (n : ℕ) := ∑ p ∈ n.primesLE, weight p

variable {n p : ℕ}

theorem log_nat_nonneg (n : ℕ) : 0 ≤ Real.log n := by
  by_cases hn : n = 0
  · simp [hn]
  exact Real.log_nonneg (Nat.one_le_cast.mpr (by omega))

theorem log_factorial_lower (n : ℕ) : (n : ℝ) * Real.log n - n ≤ F n := by
  induction n with
  | zero => simp [F]
  | succ n ih =>
    by_cases hn : n = 0
    · norm_num [hn,F]
    have hn' : 0 < (n : ℝ) := by positivity
    have hg := Real.log_le_sub_one_of_pos (show 0 < (n+1 : ℝ)/n by positivity)
    rw [Real.log_div (by positivity) hn'.ne'] at hg
    have ht := mul_le_mul_of_nonneg_left hg hn'.le
    rw [mul_sub (n : ℝ) (_ / _), mul_div_cancel₀ _ hn'.ne'] at ht
    unfold F at *
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Real.log_mul (by positivity) (by positivity)]
    linarith

theorem log_factorial_upper (n : ℕ) : F n ≤ (n : ℝ) * Real.log n := by
  have h : (n.factorial : ℝ) ≤ (n : ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
  exact (Real.log_le_log (by positivity) h).trans_eq (Real.log_pow _ _)

theorem log_factorial_prime_sum (n : ℕ) :
    F n = ∑ p ∈ n.primesLE, (n.factorial.factorization p : ℝ) * Real.log p := by
  have h : n.factorial.primeFactors = n.primesLE := by
    ext p
    rw [Nat.mem_primeFactors, Nat.mem_primesLE]
    exact ⟨fun ⟨hp,hd,_⟩ => ⟨(Nat.Prime.dvd_factorial hp).mp hd,hp⟩,
      fun ⟨h,hp⟩ => ⟨hp,(Nat.Prime.dvd_factorial hp).mpr h,Nat.factorial_ne_zero _⟩⟩
  rw [F, Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization, h]

theorem valuation_range (hp : p.Prime) (hn : 0 < n) :
    (n.factorial.factorization p : ℝ) ≤ n / ((p : ℝ)-1) ∧
    n / ((p : ℝ)-1) ≤ n.factorial.factorization p + ((Nat.log p n : ℝ)+1) := by
  have hd := List.sum_le_length_nsmul (p.digits n) (p-1)
    (fun i hi => Nat.le_sub_one_of_lt (Nat.digits_lt_base hp.one_lt hi))
  rw [Nat.length_digits p n hp.one_lt hn.ne', smul_eq_mul] at hd
  have he := Nat.sub_one_mul_factorization_factorial (n := n) hp
  have h₁ : n.factorial.factorization p * (p-1) ≤ n := by rw [mul_comm, he]; omega
  have h₂ : n ≤ (n.factorial.factorization p + (Nat.log p n+1)) * (p-1) := by
    rw [add_mul, mul_comm _ (p-1), he]
    omega
  have hg : (0 : ℝ) < p-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  rw [le_div_iff₀ hg, div_le_iff₀ hg, ← Nat.cast_one, ← Nat.cast_sub hp.one_lt.le]
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

theorem weightedPrimes_lower (hn : 0 < n) :
    Real.log n - 1 ≤ weightedPrimes n := by
  have h : F n ≤ n * weightedPrimes n := by
    rw [log_factorial_prime_sum, weightedPrimes, mul_sum]
    apply sum_le_sum
    intro p hp
    simpa only [weight, div_mul_eq_mul_div, mul_div_assoc, mul_comm (Real.log p)] using
      mul_le_mul_of_nonneg_right (valuation_range (Nat.mem_primesLE.mp hp).2 hn).1 (log_nat_nonneg p)
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n by positivity)
  rw [mul_sub, mul_one]
  exact (log_factorial_lower n).trans h

theorem weightedPrimes_upper (hn : 0 < n) :
    weightedPrimes n ≤ Real.log n + 10 := by
  have h : n * weightedPrimes n ≤ F n + (Chebyshev.psi n + Chebyshev.theta n) := by
    rw [log_factorial_prime_sum, weightedPrimes, mul_sum,
      Chebyshev.psi_eq_sum_mul_log_prime, Chebyshev.theta_eq_sum_primesLE_log,
      ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    have he := mul_le_mul_of_nonneg_right (valuation_range (Nat.mem_primesLE.mp hp).2 hn).2
      (log_nat_nonneg p)
    rw [add_mul, add_mul, one_mul] at he
    simpa only [weight, div_mul_eq_mul_div, mul_div_assoc, mul_comm (Real.log p)] using he
  have hg := Chebyshev.psi_le_const_mul_self (show (0 : ℝ) ≤ n by positivity)
  have ht := Chebyshev.theta_le_log4_mul_x (show (0 : ℝ) ≤ n by positivity)
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n by positivity)
  nlinarith [log_factorial_upper n, mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) n)]

end
end E68.Obstruction
