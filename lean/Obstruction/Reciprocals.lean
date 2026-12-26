/- Telescoping the weighted prime sum gives a lower bound for the reciprocal sum. -/
module
public import Obstruction.Weighted

@[expose] public section
open Finset
namespace E68.Obstruction
noncomputable section

def recipPrimes (n : ℕ) := ∑ p ∈ n.primesLE, (1:ℝ) / p

variable {n M H p : ℕ}

theorem weight_le_one (hp : p.Prime) : weight p ≤ 1 := by
  have hh : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  rw [weight, div_le_iff₀ (by linarith : 0 < (p:ℝ)-1), one_mul]
  exact Real.log_le_sub_one_of_pos (by linarith)

theorem weightedPrimes_nonneg (n : ℕ) : 0 ≤ weightedPrimes n := by
  refine sum_nonneg fun p hp => ?_
  have h : (1:ℝ) ≤ p := Nat.one_le_cast.mpr (Nat.mem_primesLE.mp hp).2.one_lt.le
  exact div_nonneg (log_nat_nonneg p) (sub_nonneg.mpr h)

theorem weightedPrimes_succ (hp : (n+1).Prime) :
    weightedPrimes (n+1) = weightedPrimes n + weight (n+1) := by
  have hn : n+1 ∉ n.primesLE := fun h => (Nat.lt_succ_self n).not_ge (Nat.mem_primesLE.mp h).1
  simp only [weightedPrimes, Nat.primesLE_succ, hp, ↓reduceIte, sum_insert hn, add_comm]

theorem recipPrimes_succ (hp : (n+1).Prime) :
    recipPrimes (n+1) = recipPrimes n + 1 / ((n:ℝ)+1) := by
  have hn : n+1 ∉ n.primesLE := fun h => (Nat.lt_succ_self n).not_ge (Nat.mem_primesLE.mp h).1
  simp only [recipPrimes, Nat.primesLE_succ, hp, ↓reduceIte, sum_insert hn, Nat.cast_add,
    Nat.cast_one, add_comm]

theorem weighted_step (hp : (n+1).Prime) :
    Real.log (weightedPrimes (n+1)+3) - Real.log (weightedPrimes n+3) ≤ 1/((n:ℝ)+1) := by
  have h := weightedPrimes_nonneg n
  have h' := weightedPrimes_nonneg (n+1)
  have he : (((n:ℝ)+1)) * weight (n+1) ≤ weightedPrimes n + 3 := by
    have hc : ((n:ℝ)+1) * weight (n+1) = Real.log (n+1 : ℕ) + weight (n+1) := by
      have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by have := hp.one_lt; omega)
      unfold weight
      rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      field_simp
    rw [hc]
    have hb := weightedPrimes_lower (Nat.succ_pos n)
    rw [weightedPrimes_succ hp] at hb
    linarith [weight_le_one hp]
  rw [← Real.log_div (by linarith) (by linarith)]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [weightedPrimes_succ hp]
  field_simp
  linarith

theorem recip_mono :
    Monotone fun n => recipPrimes n - Real.log (weightedPrimes n + 3) := by
  apply monotone_nat_of_le_succ
  intro n
  by_cases hp : (n+1).Prime
  · rw [recipPrimes_succ hp]
    linarith [weighted_step hp]
  · simp [recipPrimes, weightedPrimes, Nat.primesLE_succ, hp]

/-- An elementary bound uniform in both endpoints. -/
theorem reciprocal_interval (hM : 0 < M) (hH : M ≤ H) :
    Real.log (Real.log H + 2) - Real.log (Real.log M + 13) ≤
      ∑ p ∈ H.primesLE \ M.primesLE, (1:ℝ)/p := by
  have he : ∑ p ∈ H.primesLE \ M.primesLE, (1:ℝ)/p = recipPrimes H - recipPrimes M := by
    rw [eq_sub_iff_add_eq]
    exact sum_sdiff (Nat.primesLE_mono hH)
  rw [he]
  have h₁ : Real.log (Real.log H+2) ≤ Real.log (weightedPrimes H + 3) :=
    Real.log_le_log (by linarith [log_nat_nonneg H])
      (by linarith [weightedPrimes_lower (hM.trans_le hH)])
  have h₂ : Real.log (weightedPrimes M+3) ≤ Real.log (Real.log M + 13) :=
    Real.log_le_log (by linarith [weightedPrimes_nonneg M]) (by linarith [weightedPrimes_upper hM])
  have hg := recip_mono hH
  dsimp only at hg
  linarith

end
end E68.Obstruction
