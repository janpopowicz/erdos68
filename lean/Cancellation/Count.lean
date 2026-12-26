/- Count in an arbitrary rectangular window. -/
module
public import Cancellation.Prefix

@[expose] public section
open Finset
namespace E68.Cancellation
noncomputable section

variable {p a R D H d K : ℕ} [Fact p.Prime]

def segmentZeros (p a R d k : ℕ) [Fact p.Prime] : Finset ℕ :=
  (range R).filter fun r => segment (↑(a+r) : ZMod p) d k = 0

/-- Positions where the target changes between j and j+1, for j < r. -/
def changes (c : ℕ → ZMod p) (r : ℕ) : Finset ℕ :=
  (range r).filter fun j => c (j+1) ≠ c j

omit [Fact p.Prime] in
theorem changes_mono (c : ℕ → ZMod p) : Monotone (changes c) :=
  fun _ _ h => filter_subset_filter _ (range_mono h)

omit [Fact p.Prime] in
theorem same_target {c : ℕ → ZMod p} {s r : ℕ} (h : s ≤ r)
    (hj : #(changes c r) ≤ #(changes c s)) : c r = c s := by
  induction r, h using Nat.le_induction with
  | base => rfl
  | succ r h ih =>
    have he := eq_of_subset_of_card_le (changes_mono c (Nat.le_succ_of_le h)) hj
    have hh : c (r+1) = c r := by
      by_contra hn
      have hm : r ∈ changes c (r+1) := mem_filter.mpr ⟨mem_range.mpr (by omega), hn⟩
      rw [← he] at hm
      exact Nat.not_lt_of_le h (mem_range.mp (mem_filter.mp hm).1)
    exact hh.trans (ih ((card_le_card (changes_mono c (Nat.le_succ r))).trans hj))

def isolated (p a R D k : ℕ) [Fact p.Prime] (c : ℕ → ZMod p) : Finset ℕ :=
  ((range R).filter fun r => prefixSum p k (a+r) = c r) \
    (Icc 1 D).biUnion fun d => segmentZeros p a R d k

theorem isolated_increases {r s : ℕ} (hR : a+R ≤ p) (hD : 0 < D) {k : ℕ} {c : ℕ → ZMod p}
    (hs : s ∈ isolated p a R D k c) (hr : r ∈ isolated p a R D k c) (hlt : s < r) :
    s/D + #(changes c s) < r/D + #(changes c r) := by
  by_contra! h
  have hdiv : s/D ≤ r/D := Nat.div_le_div_right hlt.le
  have hmon := card_le_card (changes_mono c hlt.le)
  have heq : r/D = s/D := by omega
  have hi := Nat.lt_div_mul_add (a := r) hD
  rw [heq] at hi
  have hmul := Nat.div_mul_le_self s D
  obtain ⟨hr',hn⟩ := mem_sdiff.mp hr
  obtain ⟨hi',he⟩ := mem_filter.mp hr'
  have hu := mem_range.mp hi'
  have hj := (mem_filter.mp (mem_sdiff.mp hs).1).2
  apply hn
  refine mem_biUnion.mpr ⟨r-s, mem_Icc.mpr ⟨by omega,by omega⟩, mem_filter.mpr ⟨hi',?_⟩⟩
  rw [← prefix_diff k (by omega : a+r < p) (by omega : a+r = a+s+(r-s)), hj, he,
    same_target hlt.le (by omega : #(changes c r) ≤ #(changes c s)), sub_self, mul_zero]

theorem isolated_card (hR : a+R ≤ p) (hD : 0 < D) (k : ℕ) (c : ℕ → ZMod p) :
    #(isolated p a R D k c) ≤ #(changes c (R-1)) + (R / D + 1) := by
  conv => rhs; rw [← card_range (#(changes c (R-1)) + (R / D + 1))]
  refine card_le_card_of_injOn (fun r => r/D + #(changes c r)) ?_ ?_
  · intro r hr
    have he := mem_range.mp (mem_filter.mp (mem_sdiff.mp hr).1).1
    have hd : r/D ≤ R/D := Nat.div_le_div_right he.le
    have ht := card_le_card (changes_mono c (by omega : r ≤ R-1))
    exact mem_range.mpr (by dsimp; omega)
  · intro i hi j hj he
    rcases lt_trichotomy i j with h|h|h
    · exact ((isolated_increases hR hD hi hj h).ne he).elim
    · exact h
    · exact ((isolated_increases hR hD hj hi h).ne he.symm).elim

theorem row_bound (hR : a+R ≤ p) (hD : 0 < D) (k : ℕ) (c : ℕ → ZMod p) :
    #((range R).filter fun r => prefixSum p k (a+r) = c r) ≤
      #(changes c (R-1)) + (R/D+1) + ∑ d ∈ Icc 1 D, #(segmentZeros p a R d k) := by
  let T := (Icc 1 D).biUnion fun d => segmentZeros p a R d k
  have hs : ((range R).filter fun r => prefixSum p k (a+r) = c r) ⊆
      isolated p a R D k c ∪ T := by
    intro i hi
    by_cases h : i ∈ T
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩)
  exact (card_le_card hs).trans <| (card_union_le _ _).trans <|
    Nat.add_le_add (isolated_card hR hD _ _) card_biUnion_le

theorem bad_positions (hR : a+R ≤ p) (H d : ℕ) :
    #((range R).filter fun r => (↑(a+r) : ZMod p) ∈ bad p d H) ≤ H^d * (d * (H * d)) := by
  refine (card_le_card_of_injOn (fun r : ℕ => (↑(a+r) : ZMod p))
    (fun r hr => (mem_filter.mp hr).2) ?_).trans bad_card
  intro i hi j hj e
  have hi := mem_range.mp (mem_filter.mp hi).1
  have hj := mem_range.mp (mem_filter.mp hj).1
  have h := congrArg ZMod.val e
  dsimp at h
  rw [ZMod.val_natCast_of_lt (by omega : a+i < p), ZMod.val_natCast_of_lt (by omega : a+j < p)] at h
  omega

theorem single_gap (hR : a+R ≤ p) (hd : 0 < d) (hH : 0 < H) (b K : ℕ) :
    ∑ k ∈ range K, #(segmentZeros p a R d (b+k)) ≤
      R * (d * (K/H+1)) + H^d * (d * (H * d)) * K := by
  simp only [segmentZeros, card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ r ∈ range R, (d * (K/H+1) +
        if (↑(a+r) : ZMod p) ∈ bad p d H then K else 0) := by
      refine sum_le_sum fun r _ => ?_
      rw [← card_filter]
      split
      · exact le_add_left ((card_filter_le _ _).trans (card_range _).le)
      · next h => simpa only [add_zero] using segment_count h hd hH b K
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter]
      simp only [sum_const, smul_eq_mul, card_range]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (bad_positions hR H d)) _

end
end E68.Cancellation
