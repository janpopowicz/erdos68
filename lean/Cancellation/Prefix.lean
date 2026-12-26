/- Relate inverse factorial sums to the polynomial power sums. -/
module
public import Cancellation.Blocks

@[expose] public section
open Finset Polynomial
namespace E68.Cancellation
noncomputable section

variable {p r s d : ℕ} [Fact p.Prime]

def prefixSum (p k r : ℕ) [Fact p.Prime] : ZMod p :=
  ∑ i ∈ range (r+1), ((i.factorial : ZMod p)⁻¹)^k

theorem fact_ne_zero (hr : r < p) : (r.factorial : ZMod p) ≠ 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hn : (↑(r+1) : ZMod p) ≠ 0 := by
      intro h
      have := ZMod.val_natCast_of_lt hr
      rw [h, ZMod.val_zero] at this
      omega
    rw [Nat.factorial_succ, Nat.cast_mul]
    exact mul_ne_zero hn (ih (by omega))

theorem prefix_diff (k : ℕ) (hr : r < p) (e : r = s+d) :
    (r.factorial : ZMod p)^k * (prefixSum p k r - prefixSum p k s) = segment (r : ZMod p) d k := by
  have ht : r+1 = s+1+d := by omega
  unfold prefixSum segment
  rw [ht, sum_range_add, add_sub_cancel_left, mul_sum]
  rw [Fin.sum_univ_eq_sum_range
    (fun j => (eval (r : ZMod p) (descPochhammer (ZMod p) j))^k)]
  rw [← sum_range_reflect
    (fun j => (eval (r : ZMod p) (descPochhammer (ZMod p) j))^k)]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [descPochhammer_eval_eq_descFactorial, ← mul_pow]
  congr 1
  have eq : r.factorial = (r.descFactorial (d-1-i)) * (s+1+i).factorial := by
    conv => lhs; rw [← Nat.factorial_mul_descFactorial (show d-1-i ≤ r by omega)]
    rw [show r-(d-1-i) = s+1+i by omega, mul_comm]
  rw [eq, Nat.cast_mul, mul_inv_cancel_right₀ (fact_ne_zero (by omega : s+1+i < p))]

theorem pair_zero (k : ℕ) (hr : r < p) (e : r = s+d) (h1 : prefixSum p k s = 0)
    (h2 : prefixSum p k r = 0) : segment (r : ZMod p) d k = 0 := by
  rw [← prefix_diff k hr e, h1, h2, sub_zero, mul_zero]

end
end E68.Cancellation
