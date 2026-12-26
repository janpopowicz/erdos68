/- Exact comparison with the real series. This uses only the general tail
   inequalities from Erdos68.Series, independently of any large calculation. -/
module
public import Obstruction.Denominator
public import Erdos68.Series

@[expose] public section
open Finset
namespace E68.Obstruction
noncomputable section

def fullTerm (n : ℕ) := 1 / ((n.factorial:ℝ)-1)
def scaledError (N m : ℕ) : ℝ := ((approx N m).den : ℝ) * (S - (approx N m:ℝ))

variable {N n : ℕ}

theorem finite_geometric (x : ℝ) (hx : 1 < x) (k : ℕ) :
    1/(x-1) - ∑ j ∈ Icc 1 k, (x^j)⁻¹ = 1/(x^k * (x-1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ k+1), ← sub_sub, ih, pow_succ]
    have hn : x - 1 ≠ 0 := by linarith
    have hp : 0 < x := by linarith
    field_simp
    ring

theorem single_error (N m : ℕ) (hn : 2 ≤ n) :
    0 ≤ fullTerm n - (summand N m n:ℝ) ∧
    fullTerm n - (summand N m n:ℝ) ≤ 2/(N.factorial:ℝ) := by
  have ht := fact_two hn
  have hf := fact_pos N
  unfold fullTerm summand
  split
  · rw [Rat.cast_inv, Rat.cast_natCast, Nat.cast_sub (Nat.factorial_pos n),
      Nat.cast_one, one_div, sub_self]
    exact ⟨le_rfl, by positivity⟩
  · simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    simp only [Nat.cast_pow]
    rw [finite_geometric _ (by linarith)]
    have hu : (N.factorial:ℝ) < (n.factorial:ℝ)^(cutoff N n+1) := by
      exact_mod_cast cutoff_max N hn
    rw [pow_succ] at hu
    have hg : (0:ℝ) < (n.factorial:ℝ)-1 := by linarith
    refine ⟨by positivity, ?_⟩
    rw [div_le_div_iff₀ (by positivity) hf]
    nlinarith [mul_le_mul_of_nonneg_left ht
      (show (0:ℝ) ≤ (n.factorial:ℝ)^(cutoff N n) by positivity)]

theorem full_split (hN : 1 ≤ N) :
    S = ∑ n ∈ Icc 2 N, fullTerm n + residual 0 N := by
  induction N, hN using Nat.le_induction with
  | base => simpa using S_eq
  | succ N hn ih =>
    rw [ih, residual_split 0 hn, sum_Icc_succ_top (by omega : 2 ≤ N+1), add_assoc]
    simp [fullTerm, residualTerm]

theorem tail_lower (hN : 1 ≤ N) :
    1 / ((N+1).factorial:ℝ) < residual 0 N := by
  refine lt_of_lt_of_le ?_ ((residual_estimate 0 hN).1.le_tsum 0
    fun i _ => (residualTerm_pos 0 hN i).le)
  simp only [residualTerm, add_zero, pow_zero, one_mul]
  have ht := fact_two (n := N+1) (by omega)
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

theorem tail_upper (hN : 1 ≤ N) :
    residual 0 N ≤ 4 / (N.factorial:ℝ) := by
  refine (residual_estimate 0 hN).2.trans ?_
  simp only [powerTerm, zero_add, add_zero, pow_one, ← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_left (by norm_num) (fact_pos _)
    (by exact_mod_cast Nat.factorial_le (Nat.le_succ N))

theorem error_bounds (m : ℕ) (hN : 1 ≤ N) :
    1 / ((N+1).factorial:ℝ) < S - (approx N m : ℝ) ∧
    S - (approx N m : ℝ) ≤ (2*N+4)/(N.factorial:ℝ) := by
  rw [full_split hN, approx, Rat.cast_sum, add_sub_right_comm, ← sum_sub_distrib]
  have hl := sum_nonneg (s := Icc 2 N) (fun n hn => (single_error N m (mem_Icc.mp hn).1).1)
  have hu := sum_le_sum (s := Icc 2 N) (fun n hn => (single_error N m (mem_Icc.mp hn).1).2)
  rw [sum_const, nsmul_eq_mul, Nat.card_Icc] at hu
  constructor
  · exact lt_of_lt_of_le (tail_lower hN) (le_add_of_nonneg_left hl)
  · refine (add_le_add hu (tail_upper hN)).trans ?_
    have he : (↑(N+1-2 : ℕ) : ℝ) ≤ N := by exact_mod_cast (show N+1-2 ≤ N by omega)
    rw [← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (fact_pos _).le

end
end E68.Obstruction
