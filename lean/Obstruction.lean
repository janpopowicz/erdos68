/- A family of geometric truncations fails the small-tail test.
   No hypothesis on the rationality of the limiting series is used. -/
module
public import Obstruction.Error
public import Obstruction.Sixth

@[expose] public section
open Filter
namespace E68.Obstruction
noncomputable section
set_option exponentiation.threshold 2500

variable {N m : ℕ}

theorem scaled_lower (m : ℕ) (hN : 1 ≤ N) :
    ((approx N m).den : ℝ) / (N+1).factorial < scaledError N m := by
  have hp : (0:ℝ) < (approx N m).den := by exact_mod_cast Rat.den_pos _
  simpa only [scaledError, ← mul_div_assoc, mul_one] using
    mul_lt_mul_of_pos_left (error_bounds m hN).1 hp

/-- At every cutoff past the stated bound and every split m ≤ N^(1/6),
the positive tail multiplied by the fully reduced denominator exceeds (N!)^(1/25). -/
theorem scaled_sixth (hm : m^6 ≤ N) (hn : 3^2400 ≤ N) :
    Real.exp (F N / 25) < scaledError N m := by
  have hN : 1 ≤ N := (Nat.one_le_pow _ _ (by decide : 0 < 3)).trans hn
  exact lt_of_le_of_lt ((le_div_iff₀ (fact_pos _)).mpr (den_size_sixth hm hn)) (scaled_lower m hN)

theorem divergence_sixth {s : ℕ → ℕ} (h : ∀ᶠ N in atTop, (s N)^6 ≤ N) :
    Tendsto (fun N => scaledError N (s N)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h, eventually_ge_atTop (3^2400 : ℕ)] with N hm hn
  have hN : 3^400 ≤ N := (Nat.pow_le_pow_right (by decide : 0 < 3)
    (by decide : 400 ≤ 2400)).trans hn
  exact le_trans (by linarith [factorial_log_large hN, Nat.cast_nonneg (α := ℝ) N] :
    (N:ℝ) ≤ F N/25 + 1) ((Real.add_one_le_exp _).trans (scaled_sixth hm hn).le)

theorem scale_ratio {M d : ℕ} (hM : 3^400 ≤ M) (hd : 1 ≤ d) :
    Real.log d - Real.log 2 ≤
      Real.log (Real.log (↑(M^d : ℕ) : ℝ) + 2) - Real.log (Real.log M + 13) := by
  have hl := log_large hM
  have hm : 0 < Real.log M := by linarith
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rw [Nat.cast_pow, Real.log_pow]
  have h₁ := Real.log_le_log (mul_pos hd' hm) (show (d:ℝ) * Real.log M ≤ d * Real.log M + 2 by
    linarith)
  have h₂ := Real.log_le_log (show 0 < Real.log M + 13 by linarith)
    (show Real.log M + 13 ≤ 2 * Real.log M by linarith)
  rw [Real.log_mul hd'.ne' hm.ne'] at h₁
  rw [Real.log_mul (by norm_num) hm.ne'] at h₂
  linarith

theorem scaled_power {d : ℕ} (k : ℕ) (hd : 1 ≤ d)
    (hg : (k : ℝ) + 3 ≤ Real.log d - Real.log 2)
    (hm : m^(d+d) ≤ N) (hn : (3^400)^(d+d) ≤ N) :
    (N:ℝ) ≤ scaledError N m / (N.factorial:ℝ)^k := by
  let M := max m (3^400)
  have he : M^(d+d) ≤ N := by
    rcases max_choice m (3^400) with h|h
    · change (max _ _)^(d+d) ≤ _
      rw [h]; exact hm
    · change (max _ _)^(d+d) ≤ _
      rw [h]; exact hn
  have hM : 3^400 ≤ M := le_max_right _ _
  have hmM : m ≤ M := le_max_left _ _
  have h₀ : 32 ≤ M := le_trans (by decide : 32 ≤ 3^400) hM
  have hu : M^d ≤ N := (Nat.pow_le_pow_right (by omega : 0 < M) (by omega : d ≤ d+d)).trans he
  have hl : M ≤ M^d := Nat.le_self_pow (by omega) _
  have hN := h₀.trans (hl.trans hu)
  have hy := log_den_bound hmM h₀ hl (show M^d * M^d ≤ N by rwa [← pow_add])
  have hf := factorial_log_large (hM.trans (hl.trans hu))
  have hz : (↑(M^d : ℕ) : ℝ) ≤ N := by exact_mod_cast hu
  have ht := mul_le_mul_of_nonneg_left (hg.trans (scale_ratio hM hd))
    (show 0 ≤ F N from log_nat_nonneg _)
  have hx := mul_le_mul_of_nonneg_right
    (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4))
    (Nat.cast_nonneg (α := ℝ) (M^d))
  have hp : (0:ℝ) < (approx N m).den := by exact_mod_cast Rat.den_pos _
  have hn' : 0 < N := by omega
  have hpos : (0:ℝ) < N := by positivity
  rw [le_div_iff₀ (pow_pos (fact_pos _) _)]
  refine le_trans ?_ (scaled_lower m hn').le
  rw [le_div_iff₀ (fact_pos _)]
  apply (Real.log_le_log_iff (by positivity) hp).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hpos.ne' (by positivity),
    Real.log_pow, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
    Real.log_mul (by positivity) (by positivity)]
  unfold F at *
  linarith [Real.log_le_sub_one_of_pos hpos,
    Real.log_le_sub_one_of_pos (show (0:ℝ) < N + 1 by positivity)]

/-- For a fixed or subpolynomial split, the scaled error grows faster than
every fixed power of the factorial. -/
theorem divergence_subpolynomial {s : ℕ → ℕ}
    (h : ∀ d : ℕ, ∀ᶠ N in atTop, (s N)^d ≤ N) (k : ℕ) :
    Tendsto (fun N => scaledError N (s N) / (N.factorial:ℝ)^k) atTop atTop := by
  obtain ⟨d,hd⟩ := exists_nat_gt (Real.exp ((k:ℝ) + 3 + Real.log 2))
  have hp : (0:ℝ) < d := (Real.exp_pos _).trans hd
  have hg := (Real.le_log_iff_exp_le hp).mpr hd.le
  refine tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h (d+d), eventually_ge_atTop ((3^400)^(d+d):ℕ)] with N hm hn
  exact scaled_power (d := d) k (by exact_mod_cast hp : 0 < d) (by linarith) hm hn

#print axioms scaled_sixth
#print axioms divergence_sixth
#print axioms divergence_subpolynomial

end
end E68.Obstruction
