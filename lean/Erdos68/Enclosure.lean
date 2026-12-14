/- A kernel-checked interface between the natural-number certificate and S. -/
module
public import Erdos68.Blocks
@[expose] public section
noncomputable section
namespace E68

def Bounded (D U W : ℕ) (x : ℝ) : Prop :=
  (U:ℝ) ≤ D * x ∧ (D:ℝ) * x ≤ U + (W:ℝ)

theorem Bounded.add {D U V W Y : ℕ} {a b : ℝ} (p : Bounded D U W a)
    (q : Bounded D V Y b) : Bounded D (U+V) (W+Y) (a+b) := by
  unfold Bounded at *
  push_cast
  rw [mul_add]
  constructor <;> linarith [p.1,p.2,q.1,q.2]

theorem round_down (D u v : ℕ) (hv : 0 < v) : Bounded D (D*u/v) 1 ((u:ℝ)/v) := by
  have hp : (0:ℝ) < v := by exact_mod_cast hv
  unfold Bounded
  rw [← mul_div_assoc, le_div_iff₀ hp, div_le_iff₀ hp]
  constructor
  · exact_mod_cast Nat.div_mul_le_self (D*u) v
  · rw [mul_comm (_ + _)]
    exact_mod_cast (Nat.lt_mul_div_succ (D*u) hv).le

theorem Direct.sound {D i n f g b A : ℕ} (a : Direct D i n f g b A)
    (hi : 0 < i) (hf : f=i.factorial) :
    g=(i+n).factorial ∧ Bounded D A b (residual 0 i - residual 0 (i+n)) := by
  induction a with
  | leaf d i n f g u h =>
    subst f
    obtain ⟨hn,hb,eg,eu⟩ := h
    obtain ⟨e,hv,eq⟩ := head_valid d i n hi hn hb
    refine ⟨eg.symm.trans e, ?_⟩
    rw [eq, add_sub_cancel_right, ← eu]
    exact round_down _ _ _ hv
  | merge _ _ a b =>
    obtain ⟨eg,ha⟩ := a hi hf
    obtain ⟨ej,hb⟩ := b (by omega) eg
    rw [← Nat.add_assoc]
    refine ⟨ej, ?_⟩
    have hc := ha.add hb
    rw [sub_add_sub_cancel] at hc
    exact hc

theorem power_tail {D i k : ℕ} (hi : 0 < i) (hk : 0 < k) (h : D ≤ i.factorial^k) :
    Bounded D 0 1 (powerSum k i) := by
  have hD : (D : ℝ) ≤ (i.factorial:ℝ)^k := by exact_mod_cast h
  have hh : 2 * powerTerm k i 0 ≤ 1 / ((i.factorial:ℝ)^k) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    have g := powerTerm_half (i:=j) hk 0
    simp only [powerTerm, Nat.add_zero, Nat.succ_eq_add_one] at *
    linarith
  have hs := (power_estimate (i:=i) hk).2.trans hh
  have hn : 0 ≤ powerSum k i := tsum_nonneg fun j => (powerTerm_pos k i j).le
  constructor
  · simpa using mul_nonneg (Nat.cast_nonneg (α:=ℝ) D) hn
  · simp only [Nat.cast_zero, Nat.cast_one, zero_add]
    calc
      _ ≤ (i.factorial:ℝ)^k * (1 / (i.factorial:ℝ)^k) := by gcongr
      _ = 1 := by have hp := fact_pos i; field_simp

theorem Cols.sound {D m f k t B : ℕ} (c : Cols D m f k t B)
    (hm : 0 < m) (hf : f=m.factorial) :
    Bounded D B (2*t) (residual k m - residual (k+t) m) := by
  induction c with
  | @leaf k n x A a h =>
    obtain ⟨e,p⟩ := a.sound (by omega)
    rw [← hf] at e
    obtain ⟨bound,eq⟩ := h
    rw [cval, e] at eq
    rw [e] at bound
    have ho := round_down D x.1 ((m+n).factorial^(k+1)) (pow_pos (Nat.factorial_pos _) _)
    rw [eq, Nat.cast_pow] at ho
    have g := ho.add (power_tail (i:=m+n) (k:=k+1) (by omega) (by omega) bound)
    rw [Nat.add_zero, ← p] at g
    rw [residual_next k hm, add_sub_cancel_right]
    exact g
  | merge _ _ a b =>
    have g := a.add b
    rw [sub_add_sub_cancel, Nat.add_assoc] at g
    rw [Nat.mul_add]
    exact g

theorem residual_tail {D i k : ℕ} (hi : 0 < i) (h : D ≤ (i+1).factorial^(k+1)) :
    Bounded D 0 4 (residual k i) := by
  have hD : (D : ℝ) ≤ ((i+1).factorial:ℝ)^(k+1) := by exact_mod_cast h
  have hu := (residual_estimate k hi).2
  have hn : 0 ≤ residual k i := tsum_nonneg fun j => (residualTerm_pos k hi j).le
  constructor
  · simpa using mul_nonneg (Nat.cast_nonneg (α:=ℝ) D) hn
  · simp only [Nat.cast_zero, Nat.cast_ofNat, zero_add]
    calc
      _ ≤ ((i+1).factorial:ℝ)^(k+1) * (4 * powerTerm (k+1) i 0) := by gcongr
      _ = 4 := by
        have hp := fact_pos (i+1)
        simp only [powerTerm, Nat.add_zero]
        field_simp

theorem Enclosure.sound {D U W : ℕ} (e : Enclosure D U W) : 0 < D ∧ Bounded D U W S := by
  cases e with
  | @intro n f b t A B U W a c h =>
    obtain ⟨hD,ht,hU,hW⟩ := h
    obtain ⟨ef,ha⟩ := a.sound (by decide) rfl
    have hc := c.sound (by omega) ef
    rw [ef, ← Nat.factorial_succ] at ht
    have g := (ha.add hc).add (residual_tail (i:=1+n) (k:=t) (by omega) ht)
    rw [Nat.zero_add, sub_add_sub_cancel, sub_add_cancel, ← S_eq, Nat.add_zero, hU] at g
    exact ⟨hD, g.1, g.2.trans (add_le_add_right (by exact_mod_cast hW) _)⟩

#print axioms Enclosure.sound
end E68
