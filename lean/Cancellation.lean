/-
Sparse zeros of sums of inverse factorial powers in a prime field.
This is one ingredient of the argument for the denominators of geometric truncations.
-/
module
public import Cancellation.Count
@[expose] public section
open Finset
namespace E68.Cancellation
noncomputable section

variable {p a R D H K : ℕ} [Fact p.Prime]

def zeroCount (p b K a R : ℕ) [Fact p.Prime] : ℕ :=
  ∑ k ∈ range K, #((range R).filter fun r => prefixSum p (b+k) (a+r) = 0)

def targetCount (b K a R : ℕ) (c : ℕ → ℕ → ZMod p) : ℕ :=
  ∑ k ∈ range K, #((range R).filter fun r => prefixSum p (b+k) (a+r) = c k r)

omit [Fact p.Prime] in
def variation (K R : ℕ) (c : ℕ → ℕ → ZMod p) : ℕ :=
  ∑ k ∈ range K, #(changes (c k) (R-1))

theorem rectangle_bound (hR : a+R ≤ p) (hD : 0 < D) (hH : 0 < H) (b K : ℕ)
    (c : ℕ → ℕ → ZMod p) :
    targetCount b K a R c ≤
      variation K R c + K * (R/D+1) +
        D * (R * (D * (K/H+1)) + H^D * (D * (H * D)) * K) := by
  unfold targetCount variation
  refine (sum_le_sum (s := range K) (fun k _ => row_bound hR hD (b+k) (c k))).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, card_range, sum_comm]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _d ∈ Icc 1 D, (R * (D * (K/H+1)) + H^D * (D * (H * D)) * K) := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hl,hu⟩ := mem_Icc.mp hd
      refine (single_gap hR hl hH b K).trans ?_
      have he := Nat.pow_le_pow_right hH hu
      gcongr
    _ = _ := by simp

theorem times_quotient_add_one (n m : ℕ) (h : m ≤ n) : m * (n/m+1) ≤ 2*n := by
  rw [mul_add, mul_one, mul_comm m (n/m), two_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self _ _) h

/-- Arbitrary target values in each row. Each change of target costs at most one extra hit. -/
theorem inverse_factorial_targets (b : ℕ) (c : ℕ → ℕ → ZMod p) (hp : a+R ≤ p)
    (hD : 0 < D) (hK : D^3 ≤ K) (hR : D^(3*D+7) ≤ R) :
    D * targetCount b K a R c ≤ D * variation K R c + 5*K*R := by
  have hd : D ≤ R := (Nat.le_self_pow (by omega : 3*D+7 ≠ 0) D).trans hR
  have h₁ := times_quotient_add_one R D hd
  have h₂ := times_quotient_add_one K (D^3) hK
  have h₃ : (D^3)^D * D^7 ≤ R := by rwa [← pow_mul, ← pow_add]
  refine (Nat.mul_le_mul_left D (rectangle_bound hp hD (pow_pos hD 3) b K c)).trans ?_
  calc
    _ = D * variation K R c + K * (D * (R/D+1)) + R * (D^3 * (K/(D^3)+1)) + K * ((D^3)^D * D^7) := by ring
    _ ≤ D * variation K R c + K*(2*R) + R*(2*K) + K*R := by gcongr
    _ = _ := by ring

/-- Count pairs (k,r) with b ≤ k < b+K and a ≤ r < a+R ≤ p
for which the first r+1 inverse factorials raised to k sum to zero modulo p.
The proportion is at most 5/D, uniformly in the initial positions and prime. -/
theorem inverse_factorial_zeros (b : ℕ) (hp : a+R ≤ p)
    (hD : 0 < D) (hK : D^3 ≤ K) (hR : D^(3*D+7) ≤ R) :
    D * zeroCount p b K a R ≤ 5*K*R := by
  have t := inverse_factorial_targets b (fun _ _ : ℕ => (0 : ZMod p)) hp hD hK hR
  simpa only [zeroCount, targetCount, variation, changes, ne_eq, not_true_eq_false, filter_false, card_empty, sum_const_zero,
    mul_zero, zero_add] using t

/-- For every positive integer m, the exceptional fraction is at most 1/m
on every sufficiently large rectangle, uniformly in the prime and both shifts. -/
theorem inverse_factorial_zero_density (m : ℕ) (hm : 0 < m) :
    ∃ B : ℕ, ∀ {p : ℕ} [Fact p.Prime] (b a K R : ℕ),
      B ≤ K → B ≤ R → a+R ≤ p → m * zeroCount p b K a R ≤ K*R := by
  let D := 5*m
  refine ⟨max (D^3) (D^(3*D+7)), ?_⟩
  intro p h b a K R hK hR hp
  have t := inverse_factorial_zeros b hp (show 0 < 5*m by omega)
    ((le_max_left _ _).trans hK) ((le_max_right _ _).trans hR)
  rw [mul_assoc, mul_assoc 5 K R] at t
  exact Nat.le_of_mul_le_mul_left t (by decide)

#print axioms inverse_factorial_targets
#print axioms inverse_factorial_zeros
#print axioms inverse_factorial_zero_density
end
end E68.Cancellation
