/- A uniformly bounded exceptional set in a prime field. -/
module
public import Cancellation.Polynomial

@[expose] public section
open Finset Polynomial
namespace E68.Cancellation
noncomputable section

variable {p d H : ℕ} [Fact p.Prime]

def bad (p d H : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  univ.biUnion fun e : Fin d → Fin H =>
    (table (ZMod p) (fun i => (e i).val)).det.roots.toFinset

theorem bad_card : #(bad p d H) ≤ H^d * (d * (H * d)) := by
  unfold bad
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _e : Fin d → Fin H, d * (H * d) := by
      exact sum_le_sum fun e _ => (Multiset.toFinset_card_le _).trans <|
        (card_roots' _).trans (det_degree _ _ (fun i => (e i).isLt))
    _ = _ := by simp

theorem eval_det_ne {x : ZMod p} (hx : x ∉ bad p d H)
    (e : Fin d → Fin H) (he : StrictMono e) :
    eval x (table (ZMod p) (fun i => (e i).val)).det ≠ 0 := by
  intro h
  apply hx
  refine mem_biUnion.mpr ⟨e, mem_univ _, Multiset.mem_toFinset.mpr ?_⟩
  have hm : StrictMono (fun i => (e i).val) := fun _ _ h' => he h'
  exact (mem_roots (det_ne_zero _ _ hm)).mpr h

/-- Power sum of falling factorials of x, with lengths from 0 to d-1. -/
def segment (x : ZMod p) (d k : ℕ) : ZMod p :=
  ∑ j : Fin d, (eval x (descPochhammer (ZMod p) j.val)) ^ k

theorem segment_few {x : ZMod p} (hx : x ∉ bad p d H) (hd : 0 < d) (s : ℕ) :
    #((range H).filter fun k => segment x d (s+k) = 0) < d := by
  by_contra! h
  let T := (range H).filter fun k => segment x d (s+k) = 0
  let f : Fin d ↪o ℕ := T.orderEmbOfCardLe h
  have hm : ∀ i, f i < H ∧ segment x d (s+f i) = 0 := by
    intro i
    exact (and_congr mem_range Iff.rfl).mp (mem_filter.mp (T.orderEmbOfCardLe_mem h i))
  let e : Fin d → Fin H := fun i => ⟨f i, (hm i).1⟩
  have he : StrictMono e := fun _ _ h' => f.strictMono h'
  let A := table (ZMod p) (fun i => (e i).val)
  let M := (evalRingHom x).mapMatrix A
  have hn : M.det ≠ 0 := by
    unfold M
    rw [← RingHom.map_det]
    exact eval_det_ne hx e he
  let v : Fin d → ZMod p := fun j => (eval x (descPochhammer (ZMod p) j.val)) ^ s
  have eq : M.mulVec v = 0 := by
    funext i
    change (∑ j : Fin d, eval x ((descPochhammer (ZMod p) j.val) ^ f i) * v j) = 0
    simpa [segment, v, pow_add, mul_comm] using (hm i).2
  have hv := Matrix.eq_zero_of_mulVec_eq_zero hn eq
  have bad0 := congrFun hv (⟨0,hd⟩ : Fin d)
  simp [v] at bad0

theorem by_blocks {K H c : ℕ} (hH : 0 < H) (T : Finset ℕ) (hT : T ⊆ range K)
    (hc : ∀ b : ℕ, #((range H).filter fun r => b+r ∈ T) ≤ c) :
    #T ≤ c * (K/H + 1) := by
  let f : ℕ → ℕ := fun k => k / H
  have hm : ∀ k ∈ T, f k ∈ range (K/H+1) :=
    fun k hk => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (hT hk)).le))
  rw [← card_range (K/H+1)]
  refine card_le_mul_card_image_of_maps_to hm c ?_
  intro b _
  refine (card_le_card_of_injOn (fun k => k%H) ?_ ?_).trans (hc (H*b))
  · intro k hk
    obtain ⟨hk,he⟩ := mem_filter.mp hk
    rw [← he]
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hH), by unfold f; rwa [Nat.div_add_mod]⟩
  · intro i hi j hj hij
    have e : i / H = j / H := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    exact (Nat.div_add_mod i H).symm.trans <| by rw [e, show i%H=j%H from hij, Nat.div_add_mod]

theorem segment_count {x : ZMod p} (hx : x ∉ bad p d H) (hd : 0 < d) (hH : 0 < H)
    (b K : ℕ) : #((range K).filter (fun k => segment x d (b+k) = 0)) ≤ d * (K/H+1) := by
  apply by_blocks hH _ (filter_subset _ _)
  intro j
  refine (card_le_card ?_).trans (segment_few hx hd (b+j)).le
  intro r hr
  obtain ⟨hr,ht⟩ := mem_filter.mp hr
  exact mem_filter.mpr ⟨hr, by rw [add_assoc]; exact (mem_filter.mp ht).2⟩

end
end E68.Cancellation
