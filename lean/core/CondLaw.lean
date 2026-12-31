import CondBox
namespace GN53.Full.Cond
noncomputable section
open MeasureTheory Project Finset
open scoped Classical

variable {B t i j : ℕ} {R : Finset ℝ} {w : Marks B R}
    {η x W q : ℝ} {N : ℝ → Finset ℝ} {μ : ℕ → ℝ} {ν : Measure ℝ}

lemma periodic_event (w : Marks B R) (N : ℝ → Finset ℝ) (μ : ℕ → ℝ)
    (t : ℕ) (η x : ℝ) (i j : ℕ) (p : ℝ × ℝ) (a b : ℤ) :
    jointInd w N μ t η x i j (p.1+a,p.2+b) = jointInd w N μ t η x i j p := by
  unfold jointInd overload
  rw [periodic_hits]

theorem joint_integral [IsProbabilityMeasure ν] (g : Geometry w t) (hB : 1 ≤ B) (ht : 4 ≤ t)
    (hi : i < t) (hx : x ∈ w.pool i) (h : Input w N μ t η x j ν W q)
    (hit : (∫ z, ind (x ∈ w.hits t η z i) ∂box) = width B t η i) :
    (∫ z, ind (x ∈ w.hits t η z i ∧ overload N (w.hits t η) μ t x j z) ∂box) ≤
      width B t η i * q := by
  let f := jointInd w N μ t η x i j
  have hm : Measurable f := measurable_joint _ _ _ _ _ _ _ _
  have hb (p) : ‖f p‖ ≤ 1 := by unfold f jointInd ind; split <;> simp
  have h1 (v : ℝ) : Function.Periodic (fun u => f (u,v)) 1 := by
    intro u
    simpa [f] using periodic_event w N μ t η x i j (u,v) 1 0
  have h2 (u : ℝ) : Function.Periodic (fun v => f (u,v)) 1 := by
    intro v
    simpa [f] using periodic_event w N μ t η x i j (u,v) 0 1
  let k := fun (z : ℝ × ℝ) (l : ℝ) => f (shift w.a w.b x z l)
  have hint : Integrable (Function.uncurry k) (box.prod ν) := by
    have hk : Measurable (Function.uncurry k) :=
      hm.comp (show Measurable (fun z : (ℝ × ℝ) × ℝ => shift w.a w.b x z.1 z.2)
        by unfold shift; fun_prop)
    exact Integrable.of_bound hk.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => hb _)
  have hall (l : ℝ) : (∫ z, k z l ∂box) = ∫ z, f z ∂box := by
    simpa only [k,shift,sub_eq_add_neg] using translate hm hb h1 h2 (-(l*w.b x)) (l*w.a x)
  have law : (∫ z, ∫ l, k z l ∂ν ∂box) = ∫ z, f z ∂box := by
    rw [integral_integral_swap hint]
    simp [hall]
  have hs : Integrable (fun z => ind (x ∈ w.hits t η z i)) box := by
    have hme : Measurable (fun z => ind (x ∈ w.hits t η z i)) :=
      Measurable.ite (measurable_hit _ _ _ _ _) measurable_const measurable_const
    apply Integrable.of_bound hme.aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun z => by unfold ind; split <;> simp
  change (∫ z, f z ∂box) ≤ _
  rw [← law,← hit,mul_comm,← integral_const_mul]
  exact integral_mono hint.integral_prod_left (hs.const_mul q) (fiber g hB ht hi hx h)

#print axioms joint_integral
end
end GN53.Full.Cond
