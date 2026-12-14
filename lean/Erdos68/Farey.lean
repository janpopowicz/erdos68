/- A determinant-one pair certifies a lower bound for every denominator. -/
module
public import Erdos68.Enclosure
@[expose] public section
noncomputable section
namespace E68

theorem gap {a b c d : ℕ} (e : b*c = a*d+1) {x : ℝ} (l : (a:ℝ) < x*b) (r : x*d < c)
    {p : ℤ} {q : ℕ} (hq : 0 < q) (hx : x*q = p) : b+d ≤ q := by
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hl : (a:ℤ)*q < p*b := by
    have g : (a:ℝ)*q < p*b := by
      rw [← hx, mul_right_comm x (q:ℝ)]
      exact mul_lt_mul_of_pos_right l hqr
    exact_mod_cast g
  have hr : p*d < (c:ℤ)*q := by
    have g : (p:ℝ)*d < c*(q:ℝ) := by
      rw [← hx, mul_right_comm x (q:ℝ)]
      exact mul_lt_mul_of_pos_right r hqr
    exact_mod_cast g
  have hu : 1 ≤ p*b-(a:ℤ)*q := by omega
  have hv : 1 ≤ (c:ℤ)*q-p*d := by omega
  have he : (b:ℤ)*c = (a:ℤ)*d+1 := by exact_mod_cast e
  have h : (b:ℤ)+d ≤ q := by
    calc
      _ = (b:ℤ)*1 + d*1 := by ring
      _ ≤ (b:ℤ)*((c:ℤ)*q-p*d) + d*(p*b-(a:ℤ)*q) :=
        add_le_add (mul_le_mul_of_nonneg_left hv (by simp)) (mul_le_mul_of_nonneg_left hu (by simp))
      _ = q := by linear_combination (q:ℤ) * he
  exact_mod_cast h

theorem Witness.sound {D U W F Z : ℕ} (w : Witness D U W F Z) (e : Enclosure D U W)
    {p : ℤ} {q : ℕ} (hq : 0 < q) (hs : S*q = p) :
    Z < q / Nat.gcd q F := by
  obtain ⟨hd,h1,h2⟩ := e.sound
  have hD : (0:ℝ) < D := by exact_mod_cast hd
  cases w with
  | intro a b c d h =>
    obtain ⟨_,_,he,hl,hr,hz⟩ := h
    have l : (a:ℝ) < F*S*b := by
      apply lt_of_mul_lt_mul_right _ hD.le
      calc
        (a:ℝ)*D < (F:ℝ)*U*b := by exact_mod_cast hl
        _ ≤ F*((D:ℝ)*S)*b := by gcongr
        _ = _ := by ring
    have r : F*S*d < (c:ℝ) := by
      apply lt_of_mul_lt_mul_right _ hD.le
      calc
        F*S*d*D = F*((D:ℝ)*S)*d := by ring
        _ ≤ (F:ℝ)*(U+(W:ℝ))*d := by gcongr
        _ < (c:ℝ)*D := by exact_mod_cast hr
    let g := Nat.gcd q F
    have eq : ((q/g : ℕ) : ℝ) * g = q := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left q F)
    have ef : ((F/g : ℕ) : ℝ) * g = F := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right q F)
    have hg : (0:ℝ) < g := by exact_mod_cast Nat.gcd_pos_of_pos_left F hq
    have hq' := Nat.div_gcd_pos_of_pos_left F hq
    apply hz.trans_le (gap he l r (p:=((F/g : ℕ) : ℤ)*p) hq' _)
    apply mul_right_cancel₀ hg.ne'
    push_cast
    calc
      _ = F*S*(((q/g : ℕ):ℝ) * g) := by ring
      _ = F*p := by rw [eq, mul_assoc, hs]
      _ = ((F/g : ℕ) : ℝ) * p * g := by rw [mul_right_comm, ef]

theorem Witness.unscaled {D U W Z : ℕ} (w : Witness D U W 1 Z) (e : Enclosure D U W)
    {p : ℤ} {q : ℕ} (hq : 0 < q) (hs : S*q = p) : Z < q := by
  simpa using w.sound e hq hs

#print axioms Witness.sound
end E68
