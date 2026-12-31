import ParallelPool
namespace GN53.Full.Parallel
noncomputable section
open Finset Project MeasureTheory
open scoped Classical
variable {R S T : Finset ℝ} {X δ : ℝ}

lemma kernel_int (x y : ℝ) (hd : 0 ≤ δ) :
    Integrable (fun z : ℝ × ℝ => kernel (mark z.1) (mark z.2) δ x y) Torus.square := by
  let f := fun p : (ℤ × ℤ) × (ℤ × ℤ) =>
    if p.1.1*p.2.2-p.2.1*p.1.2 = 0 then δ / (num p.1.1 p.1.2 : ℝ) else 0
  have hm : Measurable (fun z : ℝ × ℝ =>
      ((mark z.1 x,mark z.1 y),(mark z.2 x,mark z.2 y))) := by
    unfold mark rounded slope
    fun_prop
  refine Integrable.of_bound ((measurable_of_countable f).comp hm).aestronglyMeasurable δ ?_
  apply Filter.Eventually.of_forall
  intro z
  change ‖kernel (mark z.1) (mark z.2) δ x y‖ ≤ δ
  rw [Real.norm_eq_abs]
  unfold kernel
  split
  · rw [abs_of_nonneg (by positivity)]
    by_cases h : num (mark z.1 x) (mark z.1 y) = 0
    · simp [h,hd]
    apply div_le_self hd
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  simpa using hd

theorem average (hs : spaced R) (hX : 8 ≤ X) (hR : ∀ x ∈ R, X ≤ x ∧ x ≤ 2*X)
    (hS : S ⊆ R) (hT : T ⊆ R) (hd : 0 ≤ δ) :
    (∫ z : ℝ × ℝ, pairs (kernel (mark z.1) (mark z.2) δ) S T ∂Torus.square) ≤
      δ * (8064 * R.card) := by
  let H := ⌊2*X⌋₊
  have h := bill_avg (R := R) (fun x hx => hX.trans (hR x hx).1) H
  refine le_trans (b := ∫ z, δ * (63 * bill R H z) ∂Torus.square) ?_ ?_
  · apply integral_mono_ae _ (((bill_int R H).const_mul 63).const_mul δ)
    · filter_upwards [box_ae] with z hz
      exact pool_bound hs hz.1 hX hR hS hT hd
    exact integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
      kernel_int x y hd
  rw [integral_const_mul,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (by linarith) hd

#print axioms average
end
end GN53.Full.Parallel
