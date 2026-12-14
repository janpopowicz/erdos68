/- Binary splitting for the original terms and for fixed powers of factorials. -/
module
public import Erdos68.Series
@[expose] public section
noncomputable section
namespace E68

def HValid (i n : ℕ) (u : Triple) : Prop :=
  u.2.2 = (i+n).factorial ∧ 0 < u.2.1 ∧
  residual 0 i = (u.1 : ℝ) / u.2.1 + residual 0 (i+n)

theorem one_head {i : ℕ} (hi : 0 < i) : HValid i 1 (single i i.factorial) := by
  have h : 1 < (i+1).factorial := Nat.one_lt_factorial.mpr (by omega)
  have e : single i i.factorial = (1,(i+1).factorial-1,(i+1).factorial) := by
    simp [single, Nat.factorial_succ]
  rw [e]
  refine ⟨rfl, Nat.sub_pos_of_lt h, ?_⟩
  rw [residual_split 0 hi]
  simp [residualTerm, Nat.cast_sub h.le]

theorem merge_head {i n r : ℕ} {u v : Triple} (a : HValid i n u) (b : HValid (i+n) r v) :
    HValid i (n+r) (hjoin u v) := by
  obtain ⟨_,hu,au⟩ := a
  obtain ⟨e,hv,bv⟩ := b
  unfold HValid
  rw [← Nat.add_assoc]
  refine ⟨e, mul_pos hu hv, ?_⟩
  rw [au, bv]
  simp only [hjoin, Nat.cast_add, Nat.cast_mul]
  have h1 : (0:ℝ) < u.2.1 := by exact_mod_cast hu
  have h2 : (0:ℝ) < v.2.1 := by exact_mod_cast hv
  field_simp
  ring

theorem head_valid (d i n : ℕ) (hi : 0 < i) (hn : 0 < n) (hn' : n ≤ 2^d) :
    HValid i n (head d i i.factorial n) := by
  induction d generalizing i n with
  | zero =>
    simp only [pow_zero] at hn'
    obtain rfl : n = 1 := by omega
    exact one_head hi
  | succ d ih =>
    rw [head]
    split
    · obtain rfl : n = 1 := by omega
      exact one_head hi
    · rw [pow_succ] at hn'
      have a := ih i (n/2) hi (by omega) (by omega)
      have b := ih (i+n/2) (n-n/2) (by omega) (by omega) (by omega)
      rw [← a.1] at b
      have c := merge_head a b
      rw [Nat.add_sub_of_le (Nat.div_le_self n 2)] at c
      exact c

def PValid (k i n : ℕ) (u : Pair) : Prop :=
  i.factorial^k * u.2 = (i+n).factorial^k ∧
  powerSum k i = (u.1 : ℝ) / (↑(i+n).factorial : ℝ)^k + powerSum k (i+n)

theorem one_segment {k i : ℕ} (hk : 0 < k) : PValid k i 1 (1,(i+1)^k) := by
  refine ⟨?_, ?_⟩
  · simp [Nat.factorial_succ, mul_pow, mul_comm]
  · simpa only [Nat.cast_one] using (power_split (i:=i) hk)

theorem merge_segment {k i n r : ℕ} {u v : Pair} (a : PValid k i n u)
    (b : PValid k (i+n) r v) : PValid k i (n+r) (join u v) := by
  obtain ⟨au,ap⟩ := a
  obtain ⟨bv,bp⟩ := b
  unfold PValid
  rw [← Nat.add_assoc]
  constructor
  · simp only [join, ← mul_assoc, au, bv]
  · have e : (↑(i+n).factorial : ℝ)^k * v.2 = (↑(i+n+r).factorial : ℝ)^k := by
      exact_mod_cast bv
    have h1 := fact_pos (i+n)
    have h2 := fact_pos (i+n+r)
    rw [ap, bp]
    simp only [join, Nat.cast_add, Nat.cast_mul]
    field_simp
    rw [← e]
    ring

theorem segment_valid (d k i n : ℕ) (hk : 0 < k) (hn : 0 < n) (hn' : n ≤ 2^d) :
    PValid k i n (segment d k i n) := by
  induction d generalizing i n with
  | zero =>
    simp only [pow_zero] at hn'
    obtain rfl : n = 1 := by omega
    exact one_segment hk
  | succ d ih =>
    rw [segment]
    split
    · obtain rfl : n = 1 := by omega
      exact one_segment hk
    · rw [pow_succ] at hn'
      have a := ih i (n/2) (by omega) (by omega)
      have b := ih (i+n/2) (n-n/2) (by omega) (by omega)
      have c := merge_segment a b
      rw [Nat.add_sub_of_le (Nat.div_le_self n 2)] at c
      exact c

theorem Block.sound {k i n : ℕ} {u : Pair} (a : Block k i n u) (hk : 0 < k) :
    PValid k i n u := by
  induction a with
  | leaf d i n p h =>
    rw [← h.2.2]
    exact segment_valid d k i n hk h.1 h.2.1
  | merge _ _ a b => exact merge_segment a b

end E68
