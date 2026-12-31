import ParallelCount
import ParallelLaw
namespace GN53.Full.Parallel
noncomputable section
open Finset Project MeasureTheory
open scoped Classical

def invNum (r : ℕ) : ℝ := (r:ℝ)⁻¹
def bill (R : Finset ℝ) (H : ℕ) (z : ℝ × ℝ) :=
  ∑ x ∈ R, charge H invNum (mark z.1 x) (mark z.2 x)

lemma bill_eq (R : Finset ℝ) (H : ℕ) (z : ℝ × ℝ) :
    bill R H z = ∑ x ∈ R, ∑ r ∈ Icc 1 H, hit x r z.1 * hit x r z.2 := by
  refine sum_congr rfl fun x _ => sum_congr rfl fun r hr => ?_
  have hp : 0 < r := (mem_Icc.mp hr).1
  unfold invNum hit ind
  rw [mul_inv_cancel₀ (by positivity : (r:ℝ) ≠ 0)]
  split_ifs <;> simp_all

lemma bill_nn (R : Finset ℝ) (H : ℕ) (z : ℝ × ℝ) : 0 ≤ bill R H z :=
  sum_nonneg fun _ _ => charge_nn H (fun _ => by unfold invNum; positivity) _ _

lemma series (H : ℕ) :
    (∑ r ∈ Icc 1 H, (8/(r:ℝ))*(8/r)) ≤ 128 - 128/((H:ℝ)+1) := by
  induction H with
  | zero => norm_num
  | succ n ih =>
    have I : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext k
      simp only [mem_Icc,mem_insert]
      omega
    rw [I,sum_insert (by simp)]
    push_cast
    refine (add_le_add_right ih _).trans ?_
    field_simp
    nlinarith

lemma bill_int (R : Finset ℝ) (H : ℕ) : Integrable (bill R H) Torus.square := by
  rw [funext (bill_eq R H)]
  exact integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun r _ =>
    (hit_int x r).mul_prod (hit_int x r)

theorem bill_avg {R : Finset ℝ} (hR : ∀ x ∈ R, 8 ≤ x) (H : ℕ) :
    (∫ z, bill R H z ∂Torus.square) ≤ (R.card:ℝ)*128 := by
  simp_rw [bill_eq]
  unfold Torus.square
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun r _ =>
    (hit_int x r).mul_prod (hit_int x r)),← nsmul_eq_mul,← sum_const (s := R)]
  apply sum_le_sum
  intro x hx
  rw [integral_finsetSum _ (fun r _ => (hit_int x r).mul_prod (hit_int x r))]
  refine le_trans ?_ ((series H).trans (sub_le_self _ (by positivity)))
  apply sum_le_sum
  intro r hr
  rw [integral_prod_mul]
  have h := hit_bound (hR x hx) (show 0 < r from (mem_Icc.mp hr).1)
  have hn : 0 ≤ ∫ z, hit x r z ∂Torus.unit := by
    apply integral_nonneg
    intro z
    unfold hit ind
    split <;> norm_num
  exact mul_le_mul h h hn (by positivity)

#print axioms bill_avg
end
end GN53.Full.Parallel
