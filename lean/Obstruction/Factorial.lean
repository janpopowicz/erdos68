/- A uniform unique maximum for primes up to the square root scale. -/
module
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
open Nat
namespace E68.Obstruction

/-- Largest exponent j such that (n!)^j ≤ N!, for n ≥ 2. -/
def cutoff (N n : ℕ) := Nat.log n.factorial N.factorial

variable {N n p u : ℕ}

theorem cutoff_spec (N n : ℕ) :
    n.factorial ^ cutoff N n ≤ N.factorial :=
  Nat.pow_log_le_self _ (Nat.factorial_ne_zero _)

theorem cutoff_max (N : ℕ) (hn : 2 ≤ n) :
    N.factorial < n.factorial ^ (cutoff N n + 1) :=
  Nat.lt_pow_succ_log_self (Nat.one_lt_factorial.mpr hn) _

/-- Bounding the successive blocks of p factors by comparing their entries with
(1,...,p), (2,...,2p) in steps of 2, and so on. -/
theorem factorial_rectangle (p u : ℕ) :
    (p.factorial)^u * (u.factorial)^p ≤ (p*u).factorial := by
  induction u with
  | zero => simp
  | succ u ih =>
    have h (i : ℕ) (hi : i ≤ p) :
        i.factorial * (u+1)^i ≤ (p*u+1).ascFactorial i := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [factorial_succ, Nat.ascFactorial_succ, pow_succ]
        calc
          _ = ((i+1)*(u+1)) * (i.factorial * (u+1)^i) := by ring
          _ ≤ _ := Nat.mul_le_mul (by nlinarith [Nat.mul_le_mul_right u hi]) (ih (by omega))
    rw [Nat.mul_succ, ← Nat.factorial_mul_ascFactorial (p*u) p, pow_succ, Nat.factorial_succ, mul_pow]
    calc
      _ = (p.factorial^u * u.factorial^p) * (p.factorial * (u+1)^p) := by ring
      _ ≤ _ := Nat.mul_le_mul ih (h p le_rfl)

theorem factorial_v_block (hp : p.Prime) {r : ℕ} (hr : r < p) :
    (p*u+r).factorial.factorization p = u.factorial.factorization p + u := by
  induction r with
  | zero => simpa using Nat.factorization_factorial_mul (n := u) hp
  | succ r ih =>
    have hd : ¬ p ∣ p*u+r+1 := Nat.not_dvd_of_lt_of_lt_mul_succ (by omega : p*u < p*u+r+1)
      (by rw [Nat.mul_succ]; omega)
    rw [← Nat.add_assoc, Nat.factorial_succ, Nat.factorization_mul (by omega) (factorial_ne_zero _),
        Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hd, zero_add]
    exact ih (by omega)

theorem small_power (hp : 32 ≤ p) : (p+1)^6 ≤ 2^p := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ p hp ih =>
    apply Nat.le_of_mul_le_mul_left (c := 16^6) _ (by decide)
    calc
      _ = (16*(p+1+1))^6 := (mul_pow _ _ _).symm
      _ ≤ (17*(p+1))^6 := Nat.pow_le_pow_left (by omega) _
      _ = 17^6*(p+1)^6 := mul_pow _ _ _
      _ ≤ (16^6*2) * 2^p := Nat.mul_le_mul (by decide) ih
      _ = _ := by rw [pow_succ 2 p]; ring

theorem factorial_base_two (hu : 1 ≤ u) : 2^(u-1) ≤ u.factorial := by
  induction u, hu using Nat.le_induction with
  | base => decide
  | succ u hu ih =>
    rw [show u+1-1 = u-1+1 by omega, pow_succ', factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

theorem block_price (hp : p.Prime) (hl : 32 ≤ p) (hu : 2 ≤ u) :
    (p+1).factorial ^ (u.factorial.factorization p + u) ≤ (p*u).factorial := by
  let t := u.factorial.factorization p
  have ht : (p-1)*t ≤ u :=
    (Nat.sub_one_mul_factorization_factorial hp).le.trans (Nat.sub_le _ _)
  have he : t+u+p*t ≤ 3*u := by
    have hg : (p+1)*t ≤ 2*((p-1)*t) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right t (by omega)
    rw [add_mul, one_mul] at hg
    omega
  have h : (p+1)^(t+u+p*t) ≤ u.factorial^p := by
    calc
      _ ≤ (p+1)^(6*(u-1)) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = ((p+1)^6)^(u-1) := pow_mul _ _ _
      _ ≤ (2^p)^(u-1) := Nat.pow_le_pow_left (small_power hl) _
      _ = (2^(u-1))^p := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ _ := Nat.pow_le_pow_left (factorial_base_two (by omega)) _
  change (p+1).factorial ^ (t+u) ≤ _
  rw [factorial_succ, mul_pow, pow_add p.factorial]
  have hle : p.factorial ≤ (p+1)^p :=
    (factorial_le_pow p).trans (Nat.pow_le_pow_left (by omega) _)
  calc
    _ = p.factorial^u * ((p+1)^(t+u) * p.factorial^t) := by ring
    _ ≤ p.factorial^u * ((p+1)^(t+u) * ((p+1)^p)^t) := by gcongr
    _ = p.factorial^u * (p+1)^(t+u+p*t) := by rw [pow_add _ (t+u), pow_mul]
    _ ≤ p.factorial^u * u.factorial^p := Nat.mul_le_mul_left _ h
    _ ≤ _ := factorial_rectangle _ _

/-- Every factorial after p costs at least (p+1)! per unit of valuation. -/
theorem factorial_price (hp : p.Prime) (hl : 32 ≤ p) (hn : p < n) :
    (p+1).factorial ^ (n.factorial.factorization p) ≤ n.factorial := by
  have hr := Nat.mod_lt n hp.pos
  have hv : n.factorial.factorization p = (n/p).factorial.factorization p + n/p := by
    conv => lhs; rw [← Nat.div_add_mod n p]
    exact factorial_v_block hp hr
  rw [hv]
  by_cases hu : 2 ≤ n/p
  · exact (block_price hp hl hu).trans (factorial_le (Nat.mul_div_le _ _))
  · have hg := Nat.le_div_iff_mul_le hp.pos |>.2 (show 1*p ≤ n by omega)
    rw [show n/p = 1 by omega, factorization_factorial_eq_zero_of_lt (by omega : 1 < p),
      zero_add, pow_one]
    exact factorial_le hn

theorem cutoff_large (hl : 32 ≤ p) (hN : p*p ≤ N) : p ≤ cutoff N p := by
  have ht : 1 ≤ p.factorial := factorial_pos _
  apply Nat.le_log_of_pow_le (Nat.one_lt_factorial.mpr (by omega))
  exact (Nat.le_mul_of_pos_right _ (pow_pos ht p)).trans
    ((factorial_rectangle p p).trans (factorial_le hN))

theorem cutoff_drop (hl : 32 ≤ p) (hN : p*p ≤ N) : cutoff N (p+1) < cutoff N p := by
  have hu := cutoff_large hl hN
  have h : p.factorial ≤ (p+1) ^ cutoff N p :=
    (factorial_le_pow p).trans <| (Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right (by omega) hu)
  apply Nat.log_lt_of_lt_pow (factorial_ne_zero N)
  refine (cutoff_max N (by omega : 2 ≤ p)).trans_le ?_
  rw [factorial_succ, mul_pow, pow_succ, mul_comm]
  exact Nat.mul_le_mul_right _ h

theorem cutoff_unique (hp : p.Prime) (hl : 32 ≤ p) (hN : p*p ≤ N) (hn : n ≠ p) :
    cutoff N n * n.factorial.factorization p < cutoff N p := by
  rcases lt_or_gt_of_ne hn with h|h
  · rw [factorization_factorial_eq_zero_of_lt h, mul_zero]
    exact lt_of_lt_of_le (by omega) (cutoff_large hl hN)
  · refine lt_of_le_of_lt ?_ (cutoff_drop hl hN)
    apply Nat.le_log_of_pow_le (Nat.one_lt_factorial.mpr (by omega))
    rw [mul_comm, pow_mul]
    exact (Nat.pow_le_pow_left (factorial_price hp hl h) _).trans (cutoff_spec N n)

end E68.Obstruction
