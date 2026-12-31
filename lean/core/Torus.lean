import CondJoint
namespace GN53.Full.Torus
noncomputable section
open MeasureTheory Finset Project Cond
open scoped Classical
set_option maxHeartbeats 1800000

def unit : Measure ℝ := volume.restrict (Set.Ioc 0 1)
instance ip : IsProbabilityMeasure unit := ⟨by simp [unit]⟩
def square := unit.prod unit
instance ip2 : IsProbabilityMeasure square := by unfold square; infer_instance

theorem translate (f : ℝ → ℝ) (hf : Function.Periodic f 1) (c : ℝ) :
    (∫ x, f (x+c) ∂unit) = ∫ x, f x ∂unit := by
  unfold unit
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    intervalIntegral.integral_comp_add_right]
  simpa [add_comm] using hf.intervalIntegral_add_eq c 0

lemma integr {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) : Integrable f μ :=
  (integrable_const (μ:=μ) (1:ℝ)).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa using hb x)

theorem move (f : ℝ × ℝ → ℝ) (hf : Measurable f) (hb : ∀ z, |f z| ≤ 1)
    (h1 : ∀ x y : ℝ, f (x+1,y) = f (x,y)) (h2 : ∀ x y : ℝ, f (x,y+1) = f (x,y))
    (a b : ℝ) :
    (∫ z, f (z.1+a,z.2+b) ∂square) = ∫ z, f z ∂square := by
  unfold square
  have h : Integrable (fun z : ℝ × ℝ => f (z.1+a,z.2+b)) (unit.prod unit) :=
    integr (hf.comp (show Measurable (fun z : ℝ × ℝ => (z.1+a,z.2+b)) by fun_prop)) (fun _ => hb _)
  rw [integral_prod _ h,
    integral_prod _ (integr hf hb)]
  have e (x : ℝ) : (∫ y, f (x+a,y+b) ∂unit) = ∫ y, f (x+a,y) ∂unit :=
    translate (fun y => f (x+a,y)) (h2 (x+a)) b
  simp only [e]
  apply translate (fun x => ∫ y, f (x,y) ∂unit) _ a
  intro x
  simp only [h1]

theorem fiberwise {ν : Measure ℝ} [IsProbabilityMeasure ν] (a b : ℝ → ℤ) (x : ℝ)
    (f : ℝ × ℝ → ℝ) (hf : Measurable f) (hb : ∀ z, |f z| ≤ 1)
    (h1 : ∀ u v : ℝ, f (u+1,v) = f (u,v)) (h2 : ∀ u v : ℝ, f (u,v+1) = f (u,v)) :
    (∫ z, (∫ l, f (shift a b x z l) ∂ν) ∂square) = ∫ z, f z ∂square := by
  have hi : Integrable (fun z : (ℝ × ℝ) × ℝ => f (shift a b x z.1 z.2)) (square.prod ν) :=
    integr (hf.comp (show Measurable (fun z : (ℝ × ℝ) × ℝ => shift a b x z.1 z.2)
      by unfold shift; fun_prop)) (fun _ => hb _)
  have e (l : ℝ) : (∫ z, f (shift a b x z l) ∂square) = ∫ z, f z ∂square := by
    simpa only [shift,sub_eq_add_neg] using move f hf hb h1 h2 (-(l*b x)) (l*a x)
  rw [integral_integral_swap hi]
  simp only [e]
  simp
#print axioms fiberwise
end
end GN53.Full.Torus
