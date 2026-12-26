/- A determinant used to bound simultaneous factorial congruences. -/
module
public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

@[expose] public section
open Finset Polynomial
namespace E68.Cancellation

variable {d H : ℕ}

theorem unique_max {e : Fin d → ℕ} (he : StrictMono e) {σ : Equiv.Perm (Fin d)}
    (hs : σ ≠ 1) :
    (∑ i : Fin d, e (σ i) * i.val) < ∑ i : Fin d, e i * i.val := by
  have hv : StrictMono (fun i : Fin d => i.val) := fun _ _ h => h
  apply (he.monotone.monovary hv.monotone).sum_comp_perm_mul_lt_sum_mul_iff.mpr
  intro h
  have hm : Monotone σ := by
    intro i j hij
    rcases hij.eq_or_lt with rfl|hij
    · exact le_rfl
    · exact he.le_iff_le.mp (h (hv hij))
  have hi := hm.strictMono_of_injective σ.injective
  exact hs (Equiv.ext fun i => le_antisymm (hi.le_id i) (hi.id_le i))

noncomputable section
variable (F : Type*) [Field F]

/-- Row i records the exponent e i. Column j uses the jth falling factorial. -/
def table (e : Fin d → ℕ) : Matrix (Fin d) (Fin d) F[X] :=
  Matrix.of fun i j => (descPochhammer F j.val) ^ e i

theorem term_ne_zero (e : Fin d → ℕ) (σ : Equiv.Perm (Fin d)) (i : Fin d) :
    table F e (σ i) i ≠ 0 :=
  pow_ne_zero _ (monic_descPochhammer F i.val).ne_zero

theorem term_degree (e : Fin d → ℕ) (σ : Equiv.Perm (Fin d)) :
    (∏ i : Fin d, table F e (σ i) i).natDegree = ∑ i : Fin d, e (σ i) * i.val := by
  rw [natDegree_prod _ _ (fun i _ => term_ne_zero F e σ i)]
  simp [table, natDegree_pow, descPochhammer_natDegree]

/-- The diagonal product is the unique highest-degree term in the determinant. -/
theorem det_ne_zero (e : Fin d → ℕ) (he : StrictMono e) : (table F e).det ≠ 0 := by
  let v := ∑ i : Fin d, e i * i.val
  have h : ((table F e).det).coeff v ≠ 0 := by
    rw [Matrix.det_apply, finsetSum_coeff, Finset.sum_eq_single (1 : Equiv.Perm (Fin d))]
    · have hdeg : (∏ i : Fin d, table F e ((1 : Equiv.Perm (Fin d)) i) i).natDegree = v :=
        term_degree F e 1
      rw [map_one, one_smul, ← hdeg, coeff_natDegree, leadingCoeff_ne_zero]
      exact prod_ne_zero_iff.mpr fun i _ => term_ne_zero F e 1 i
    · intro σ _ hs
      rw [coeff_smul, coeff_eq_zero_of_natDegree_lt, smul_zero]
      rw [term_degree]
      exact unique_max he hs
    · simp
  exact fun hz => h (by rw [hz, coeff_zero])

theorem det_degree (e : Fin d → ℕ) (he : ∀ i, e i < H) :
    (table F e).det.natDegree ≤ d * (H * d) := by
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine (natDegree_smul_le _ _).trans ?_
  rw [term_degree]
  calc
    _ ≤ ∑ _i : Fin d, H * d := sum_le_sum fun i _ => Nat.mul_le_mul (he _).le i.isLt.le
    _ = d * (H * d) := by simp

end
end E68.Cancellation
