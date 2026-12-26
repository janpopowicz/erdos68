/- A concrete exponent for a family of splits, including every fixed split. -/
module
public import Obstruction.Lower
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
namespace E68.Obstruction
noncomputable section

variable {N m M : ℕ}
set_option exponentiation.threshold 2500

theorem log_large (hM : 3^400 ≤ M) : (400:ℝ) ≤ Real.log M := by
  have he : (3:ℝ)^400 ≤ M := by exact_mod_cast hM
  have h := Real.log_le_log (by positivity) he
  rw [Real.log_pow] at h
  norm_num at h
  linarith [Real.log_three_gt_d9]

theorem log_ratio_sixth (hM : 3^400 ≤ M) :
    (53:ℝ)/50 ≤ Real.log (Real.log (↑(M^3 : ℕ) : ℝ) + 2) - Real.log (Real.log M + 13) := by
  have hl := log_large hM
  rw [Nat.cast_pow, Real.log_pow]
  norm_num
  have hg := Real.log_le_sub_one_of_pos
    (show (0:ℝ) < (Real.log M + 13) / Real.log M by
      exact div_pos (by linarith) (by linarith))
  rw [Real.log_div (by linarith) (by linarith)] at hg
  have hu : (Real.log M + 13) / Real.log M ≤ 1 + (13:ℝ)/400 := by
    rw [div_le_iff₀ (by linarith : 0 < Real.log M)]
    linarith
  have ht := Real.log_le_log (show (0:ℝ) < 3 * Real.log M by linarith)
    (show 3 * Real.log M ≤ 3 * Real.log M + 2 by linarith)
  rw [Real.log_mul (by norm_num) (by linarith)] at ht
  linarith [Real.log_three_gt_d9]

theorem factorial_log_large (h : 3^400 ≤ N) : 399 * (N:ℝ) ≤ F N := by
  have he := mul_le_mul_of_nonneg_left (log_large h) (Nat.cast_nonneg (α := ℝ) N)
  linarith [log_factorial_lower N]

theorem log_den_sixth (hm : m^6 ≤ N) (hn : 3^2400 ≤ N) :
    (21:ℝ)/20 * F N ≤ Real.log (approx N m).den := by
  let M := max m (3^400)
  have he : M^6 ≤ N := by
    rcases max_choice m (3^400) with h|h
    · change (max _ _)^6 ≤ _
      rw [h]; exact hm
    · change (max _ _)^6 ≤ _
      rw [h, ← pow_mul]; exact hn
  have hM : 3^400 ≤ M := le_max_right _ _
  have h₀ : 32 ≤ M := le_trans (by decide : 32 ≤ 3^400) hM
  have hu : M^3 ≤ N := (Nat.pow_le_pow_right (by omega : 0 < M) (by decide : 3 ≤ 6)).trans he
  have h' : M^3 * M^3 ≤ N := by rwa [← pow_add]
  have hl : M ≤ M^3 := Nat.le_self_pow (by decide) _
  have hmM : m ≤ M := le_max_left _ _
  refine le_trans ?_ (log_den_bound hmM h₀ hl h')
  have hf := factorial_log_large (hM.trans (hl.trans hu))
  have hy := mul_le_mul_of_nonneg_left (log_ratio_sixth hM)
    (show 0 ≤ F N from log_nat_nonneg _)
  have hx := mul_le_mul_of_nonneg_right
    (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4))
    (Nat.cast_nonneg (α := ℝ) (M^3))
  have hz : (↑(M^3 : ℕ) : ℝ) ≤ N := by exact_mod_cast hu
  linarith [Nat.cast_nonneg (α := ℝ) N]

theorem den_size_sixth (hm : m^6 ≤ N) (hn : 3^2400 ≤ N) :
    Real.exp (F N / 25) * (N+1).factorial ≤ ((approx N m).den : ℝ) := by
  have hN : 3^400 ≤ N := (Nat.pow_le_pow_right (by decide : 0 < 3)
    (by decide : 400 ≤ 2400)).trans hn
  have hp : (0:ℝ) < (approx N m).den := by exact_mod_cast Rat.den_pos _
  apply (Real.log_le_log_iff (by positivity) hp).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Real.log_mul (by positivity) (by positivity)]
  have he := log_den_sixth hm hn
  have ht := factorial_log_large hN
  unfold F at *
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < N + 1 by positivity),
    Nat.cast_nonneg (α := ℝ) N]

end
end E68.Obstruction
