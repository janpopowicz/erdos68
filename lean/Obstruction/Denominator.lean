/- Prime powers that survive reduction of the entire rational sum. -/
module
public import Obstruction.Factorial
public import Mathlib.Data.Rat.Lemmas

@[expose] public section
open Nat Finset
namespace E68.Obstruction

def summand (N m n : ℕ) : ℚ :=
  if n < m then (↑(n.factorial-1) : ℚ)⁻¹
  else ∑ j ∈ Icc 1 (cutoff N n), (↑(n.factorial^j) : ℚ)⁻¹

def approx (N m : ℕ) : ℚ :=
  ∑ n ∈ Icc 2 N, summand N m n

def denExp (p : ℕ) (q : ℚ) := q.den.factorization p

variable {N n p m k : ℕ}

theorem denExp_add_le (p : ℕ) (x y : ℚ) :
    denExp p (x+y) ≤ max (denExp p x) (denExp p y) := by
  have h := (Nat.factorization_le_iff_dvd (Rat.den_nz _) (Nat.lcm_ne_zero x.den_nz y.den_nz)).mpr
    (Rat.add_den_dvd_lcm x y) p
  rw [Nat.factorization_lcm x.den_nz y.den_nz, Finsupp.sup_apply] at h
  exact h

theorem denExp_add_of_lt {x y : ℚ} (h : denExp p y < denExp p x) :
    denExp p (x+y) = denExp p x := by
  have hu := denExp_add_le p x y
  have hl := denExp_add_le p (x+y) (-y)
  have he : denExp p (-y) = denExp p y := by simp [denExp]
  rw [add_neg_cancel_right, he] at hl
  omega

theorem denExp_sum_lt {s : Finset ℕ} {f : ℕ → ℚ} (hk : 0 < k)
    (h : ∀ i ∈ s, denExp p (f i) < k) : denExp p (∑ i ∈ s, f i) < k := by
  induction s using Finset.induction_on with
  | empty => simpa [denExp] using hk
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact lt_of_le_of_lt (denExp_add_le _ _ _)
      (max_lt (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi)))

theorem denExp_sum {s : Finset ℕ} {f : ℕ → ℚ} {i : ℕ}
    (hi : i ∈ s) (hk : 0 < k) (he : denExp p (f i) = k)
    (hl : ∀ j ∈ s, j ≠ i → denExp p (f j) < k) :
    denExp p (∑ j ∈ s, f j) = k := by
  rw [← add_sum_erase _ _ hi]
  have h : denExp p (∑ j ∈ s.erase i, f j) < k :=
    denExp_sum_lt hk fun j hj => hl j (mem_erase.mp hj).2 (mem_erase.mp hj).1
  exact (denExp_add_of_lt (h.trans_eq he.symm)).trans he

theorem denExp_inv {a : ℕ} (ha : a ≠ 0) :
    denExp p (a : ℚ)⁻¹ = a.factorization p := by
  have he : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  simp [denExp, Rat.den_inv_of_ne_zero he]

theorem denExp_factorial (n j p : ℕ) :
    denExp p (↑(n.factorial^j) : ℚ)⁻¹ = j * n.factorial.factorization p := by
  rw [denExp_inv (pow_ne_zero _ (factorial_ne_zero _)), factorization_pow,
    Finsupp.smul_apply, smul_eq_mul]

theorem denExp_at_prime (hp : p.Prime) (hl : 32 ≤ p) (hN : p*p ≤ N) (hm : m ≤ p) :
    denExp p (summand N m p) = cutoff N p := by
  have hk : 1 ≤ cutoff N p := (by omega : 1 ≤ p).trans (cutoff_large hl hN)
  have hv : p.factorial.factorization p = 1 := by
    simpa [factorial_one] using Nat.factorization_factorial_mul (n := 1) hp
  simp only [summand, show ¬ p < m by omega, ↓reduceIte]
  refine denExp_sum (mem_Icc.mpr ⟨hk, le_rfl⟩) hk ?_ ?_
  · rw [denExp_factorial, hv, mul_one]
  · intro j hj hn
    rw [denExp_factorial, hv, mul_one]
    exact lt_of_le_of_ne (mem_Icc.mp hj).2 hn

theorem denExp_head (hp : p.Prime) (hn : 2 ≤ n) (hlt : n < p) :
    denExp p (↑(n.factorial-1) : ℚ)⁻¹ < p := by
  have hd : n.factorial - 1 ≠ 0 := by have := one_lt_factorial.mpr hn; omega
  rw [denExp_inv hd]
  refine lt_of_not_ge fun h => ?_
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hd) ((hp.pow_dvd_iff_le_factorization hd).mpr h)
  have hlt' := (factorial_lt (by omega : 0 < n)).mpr hlt
  have := factorial_le_pow p
  omega

theorem denExp_away (hp : p.Prime) (hl : 32 ≤ p) (hN : p*p ≤ N)
    (hm : m ≤ p) (hn : 2 ≤ n) (hne : n ≠ p) :
    denExp p (summand N m n) < cutoff N p := by
  have hk := cutoff_large hl hN
  unfold summand
  split
  · exact lt_of_lt_of_le (denExp_head hp hn (by omega)) hk
  · apply denExp_sum_lt (by omega)
    intro j hj
    rw [denExp_factorial]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (mem_Icc.mp hj).2) (cutoff_unique hp hl hN hne)

/-- For every sufficiently large prime p in [m,√N], the exact exponent at p
in the reduced denominator is the largest k with (p!)^k ≤ N!. -/
theorem prime_survives (hp : p.Prime) (hl : 32 ≤ p) (hN : p*p ≤ N) (hm : m ≤ p) :
    (approx N m).den.factorization p = cutoff N p := by
  have hg : p ≤ N := (Nat.le_mul_of_pos_right _ hp.pos).trans hN
  have hk := cutoff_large hl hN
  exact denExp_sum (mem_Icc.mpr ⟨hp.two_le, hg⟩) (by omega) (denExp_at_prime hp hl hN hm)
    (fun n hn hne => denExp_away hp hl hN hm (mem_Icc.mp hn).1 hne)

end E68.Obstruction
