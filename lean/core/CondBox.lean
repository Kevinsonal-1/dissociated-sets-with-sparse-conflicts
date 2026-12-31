import CondJoint
namespace GN53.Full.Cond
noncomputable section
open MeasureTheory Project Finset
open scoped Classical

def unit : Measure ℝ := volume.restrict (Set.Ioc 0 1)
instance unit_prob : IsProbabilityMeasure unit where
  measure_univ := by simp [unit,Real.volume_Ioc]
def box : Measure (ℝ × ℝ) := unit.prod unit
instance box_prob : IsProbabilityMeasure box := by unfold box; infer_instance

lemma slide {f : ℝ → ℝ} (h : Function.Periodic f 1) (c : ℝ) :
    (∫ z, f (z+c) ∂unit) = ∫ z, f z ∂unit := by
  unfold unit
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    intervalIntegral.integral_comp_add_right]
  simpa only [zero_add,add_comm 1 c] using h.intervalIntegral_add_eq c 0

lemma translate {f : ℝ × ℝ → ℝ} (hm : Measurable f) (hb : ∀ z, ‖f z‖ ≤ 1)
    (ha : ∀ y, Function.Periodic (fun x => f (x,y)) 1)
    (hd : ∀ x, Function.Periodic (fun y => f (x,y)) 1)
    (c d : ℝ) :
    (∫ z, f (z.1+c,z.2+d) ∂box) = ∫ z, f z ∂box := by
  have hi : Integrable f box := Integrable.of_bound hm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall hb)
  have hi' : Integrable (fun z : ℝ × ℝ => f (z.1+c,z.2+d)) box :=
    Integrable.of_bound (hm.comp (by fun_prop : Measurable
      (fun z : ℝ × ℝ => (z.1+c,z.2+d)))).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun z => hb _)
  have h : Function.Periodic (fun x => ∫ y, f (x,y) ∂unit) 1 := by
    intro x
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => ha y x)
  unfold box at *
  rw [integral_prod _ hi',integral_prod _ hi]
  exact (integral_congr_ae (Filter.Eventually.of_forall fun x => slide (hd (x+c)) d)).trans
    (slide h c)

variable {B t i j : ℕ} {R : Finset ℝ} {w : Marks B R}
    {η x W q : ℝ} {N : ℝ → Finset ℝ} {μ : ℕ → ℝ} {ν : Measure ℝ}

lemma periodic_hits (w : Marks B R) (t : ℕ) (η : ℝ) (p : ℝ × ℝ) (a b : ℤ) :
    w.hits t η (p.1+a,p.2+b) = w.hits t η p := by
  funext i
  have e (y : ℝ) : Int.fract (w.raw (p.1+a,p.2+b) y) = Int.fract (w.raw p y) := by
    rw [show w.raw (p.1+a,p.2+b) y = w.raw p y + ((a*w.a y+b*w.b y:ℤ):ℝ) by
      simp only [Marks.raw,Int.cast_add,Int.cast_mul]; ring,Int.fract_add_intCast]
  unfold Marks.hits
  exact filter_congr fun y _ => by rw [e]

lemma measurable_hit (w : Marks B R) (t : ℕ) (η : ℝ) (i : ℕ) (x : ℝ) :
    MeasurableSet {p | x ∈ w.hits t η p i} := by
  have hf : Measurable (fun p => Int.fract (w.raw p x)) :=
    Measurable.fract (by unfold Marks.raw; fun_prop)
  by_cases hx : x ∈ w.pool i
  · simp only [Marks.hits,mem_filter,hx,true_and]
    exact (measurableSet_lt measurable_const hf).inter (measurableSet_le hf measurable_const)
  · simp [Marks.hits,hx]

lemma measurable_joint (w : Marks B R) (N : ℝ → Finset ℝ) (μ : ℕ → ℝ)
    (t : ℕ) (η x : ℝ) (i j : ℕ) :
    Measurable (jointInd w N μ t η x i j) := by
  have he (p : ℝ × ℝ) : (∑ y ∈ w.hits t η p j, Pick.edge (Adj N) x y) =
      ∑ y ∈ w.pool j, if y ∈ w.hits t η p j then Pick.edge (Adj N) x y else 0 := by
    rw [← sum_filter,show (w.pool j).filter (fun y => y ∈ w.hits t η p j) =
      w.hits t η p j by ext y; simp [Marks.hits]]
  have hf : Measurable (fun p => ∑ y ∈ w.hits t η p j, Pick.edge (Adj N) x y) := by
    simp_rw [he]
    exact Finset.measurable_fun_sum _ fun y _ =>
      Measurable.ite (measurable_hit w t η j y) measurable_const measurable_const
  exact Measurable.ite ((measurable_hit w t η i x).inter
    (measurableSet_lt measurable_const hf)) measurable_const measurable_const

#print axioms measurable_joint
#print axioms translate
end
end GN53.Full.Cond
