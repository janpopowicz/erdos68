/- Analysis of the residual terms and power sums. -/
module
public import Erdos68.Raw
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section
namespace E68

def S : ℝ := ∑' n : ℕ, 1 / ((n + 2).factorial - 1 : ℝ)

def powerTerm (k i j : ℕ) : ℝ := 1 / ((↑(i+1+j).factorial : ℝ) ^ k)
def residualTerm (k i j : ℕ) : ℝ :=
  1 / ((↑(i+1+j).factorial : ℝ) ^ k * ((↑(i+1+j).factorial : ℝ) - 1))

def powerSum (k i : ℕ) : ℝ := ∑' j, powerTerm k i j
def residual (k i : ℕ) : ℝ := ∑' j, residualTerm k i j

theorem fact_pos (n : ℕ) : (0 : ℝ) < ↑n.factorial := by
  exact_mod_cast Nat.factorial_pos n

theorem fact_two {n : ℕ} (h : 2 ≤ n) : (2 : ℝ) ≤ ↑n.factorial := by
  have t : 2 ≤ n.factorial := Nat.one_lt_factorial.mpr h
  exact_mod_cast t

theorem S_eq : S = residual 0 1 := by
  unfold S residual
  apply tsum_congr
  intro j
  simp [residualTerm, show 1+1+j = j+2 by omega]

theorem powerTerm_pos (k i j : ℕ) : 0 < powerTerm k i j :=
  div_pos one_pos (pow_pos (fact_pos _) k)

theorem powerTerm_half {k i : ℕ} (hk : 0 < k) (j : ℕ) :
    powerTerm k i (j+1) ≤ powerTerm k i j / 2 := by
  unfold powerTerm
  rw [← Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul, mul_pow, div_div,
    mul_comm ((↑(i + 1 + j + 1) : ℝ) ^ k)]
  have g : (2:ℝ) ≤ ↑(i+1+j+1) := by exact_mod_cast (show 2 ≤ i+1+j+1 by omega)
  have h : (2:ℝ) ≤ (↑(i+1+j+1) : ℝ)^k :=
    g.trans (by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ (↑(i+1+j+1) : ℝ)) (show 1 ≤ k by omega))
  have g' := fact_pos (i+1+j)
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem power_estimate {k i : ℕ} (hk : 0 < k) :
    Summable (powerTerm k i) ∧ powerSum k i ≤ 2 * powerTerm k i 0 := by
  have h := hasSum_geometric_two' (2 * powerTerm k i 0)
  have g (n : ℕ) : powerTerm k i n ≤ (2 * powerTerm k i 0) / 2 / 2^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        _ ≤ powerTerm k i n / 2 := powerTerm_half hk n
        _ ≤ ((2 * powerTerm k i 0) / 2 / 2^n) / 2 := by gcongr
        _ = _ := by rw [pow_succ]; ring
  have hs := Summable.of_nonneg_of_le (fun n => (powerTerm_pos k i n).le) g h.summable
  exact ⟨hs, (hs.tsum_le_tsum g h.summable).trans_eq h.tsum_eq⟩

theorem residualTerm_pos (k : ℕ) {i : ℕ} (hi : 0 < i) (j : ℕ) :
    0 < residualTerm k i j := by
  have h := fact_two (n:=i+1+j) (by omega)
  exact div_pos one_pos (mul_pos (pow_pos (fact_pos _) k) (by linarith))

theorem residual_estimate (k : ℕ) {i : ℕ} (hi : 0 < i) :
    Summable (residualTerm k i) ∧ residual k i ≤ 4 * powerTerm (k+1) i 0 := by
  obtain ⟨hc, hu⟩ := power_estimate (i:=i) (k:=k+1) (by omega)
  have h (n : ℕ) : residualTerm k i n ≤ 2 * powerTerm (k+1) i n := by
    have g := fact_two (n:=i+1+n) (by omega)
    have g' : 0 < (↑(i+1+n).factorial : ℝ)-1 := by linarith
    have hf := fact_pos (i+1+n)
    unfold residualTerm powerTerm
    rw [pow_succ]
    field_simp
    linarith
  have hc' := hc.mul_left (2:ℝ)
  have hr := Summable.of_nonneg_of_le (fun n => (residualTerm_pos k hi n).le) h hc'
  refine ⟨hr, (hr.tsum_le_tsum h hc').trans ?_⟩
  rw [tsum_mul_left]
  unfold powerSum at hu
  linarith

theorem power_split {k i : ℕ} (hk : 0 < k) :
    powerSum k i = 1 / ((↑(i+1).factorial : ℝ)^k) + powerSum k (i+1) := by
  unfold powerSum
  rw [(power_estimate hk).1.tsum_eq_zero_add]
  congr 1
  apply tsum_congr
  intro n
  unfold powerTerm
  rw [show i+1+(n+1)=i+1+1+n by omega]

theorem residual_split (k : ℕ) {i : ℕ} (hi : 0 < i) :
    residual k i = residualTerm k i 0 + residual k (i+1) := by
  unfold residual
  rw [(residual_estimate k hi).1.tsum_eq_zero_add]
  congr 1
  apply tsum_congr
  intro n
  unfold residualTerm
  rw [show i+1+(n+1)=i+1+1+n by omega]

theorem residual_next (k : ℕ) {i : ℕ} (hi : 0 < i) :
    residual k i = powerSum (k+1) i + residual (k+1) i := by
  unfold residual powerSum
  rw [← ((power_estimate (k:=k+1) (by omega)).1.tsum_add (residual_estimate (k+1) hi).1)]
  apply tsum_congr
  intro n
  have g := fact_two (n:=i+1+n) (by omega)
  have g' : 0 < (↑(i+1+n).factorial : ℝ)-1 := by linarith
  have hf := fact_pos (i+1+n)
  unfold residualTerm powerTerm
  rw [pow_succ]
  field_simp
  ring

end E68
