import CondLaw
namespace GN53.Full.Cond
noncomputable section
open MeasureTheory Project Finset
open scoped Classical
set_option maxHeartbeats 1800000

lemma arc_mass {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) (d : ℝ) :
    (∫ l, ind (a < Int.fract (l+d) ∧ Int.fract (l+d) ≤ b) ∂unit) = b-a := by
  let f := fun l => ind (a < Int.fract l ∧ Int.fract l ≤ b)
  have hp : Function.Periodic f 1 := fun l => by simp [f]
  rw [slide hp d]
  unfold unit
  rw [← integral_Ico_eq_integral_Ioc]
  have hs : Set.Ioc a b ⊆ Set.Ico (0:ℝ) 1 := fun _ hx =>
    ⟨ha.trans hx.1.le, hx.2.trans_lt hb⟩
  calc
    _ = ∫ l in Set.Ico (0:ℝ) 1, (Set.Ioc a b).indicator (fun _ => (1:ℝ)) l := by
      apply setIntegral_congr_fun measurableSet_Ico
      intro l hl
      simp only [f,Int.fract_eq_self.mpr hl,Set.indicator,Set.mem_Ioc,ind]

    _ = b-a := by
      rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_self_of_subset_right hs]
      simp [Real.volume_real_Ioc,hab]

variable {B t i j : ℕ} {R : Finset ℝ} {w : Marks B R}
    {η x W q : ℝ} {N : ℝ → Finset ℝ} {μ : ℕ → ℝ} {ν : Measure ℝ}

lemma hit_mass (hx : x ∈ w.pool i) (hn : w.a x ≠ 0)
    (ha : 0 ≤ B * (∑ k ∈ range i, target B t η k))
    (hd : 0 ≤ width B t η i) (hb : target B t η i < 1) :
    (∫ z, ind (x ∈ w.hits t η z i) ∂box) = width B t η i := by
  let f := fun z => ind (x ∈ w.hits t η z i)
  have hm : Measurable f :=
    Measurable.ite (measurable_hit _ _ _ _ _) measurable_const measurable_const
  have h1 (v : ℝ) : Function.Periodic (fun u => f (u,v)) 1 := by
    intro u
    have e := periodic_hits w t η (u,v) 1 0
    simp only [Int.cast_one,Int.cast_zero,add_zero] at e
    simp only [f,e]
  have h2 (u : ℝ) : Function.Periodic (fun v => f (u,v)) 1 := by
    intro v
    have e := periodic_hits w t η (u,v) 0 1
    simp only [Int.cast_one,Int.cast_zero,add_zero] at e
    simp only [f,e]
  have hnorm (p) : ‖f p‖ ≤ 1 := by unfold f ind; split <;> simp
  let k := fun (z : ℝ × ℝ) (l : ℝ) => f (z.1+l/w.a x,z.2+0)
  have hint : Integrable (Function.uncurry k) (box.prod unit) := by
    have hk : Measurable (Function.uncurry k) :=
      hm.comp (show Measurable (fun z : (ℝ × ℝ) × ℝ => (z.1.1+z.2/w.a x,z.1.2+0))
        by fun_prop)
    exact Integrable.of_bound hk.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => hnorm _)
  have hall (l : ℝ) : (∫ z, k z l ∂box) = ∫ z, f z ∂box :=
    translate hm hnorm h1 h2 _ _
  have hline (z : ℝ × ℝ) : (∫ l, k z l ∂unit) = width B t η i := by
    have er (l : ℝ) : w.raw (z.1+l/w.a x,z.2+0) x = l + w.raw z x := by
      unfold Marks.raw
      simp only [add_mul,div_mul_cancel₀ _ (show (w.a x:ℝ) ≠ 0 by exact_mod_cast hn)]
      ring
    have hab : B * (∑ k ∈ range i, target B t η k) ≤ target B t η i := by
      rw [target_step B t η i]
      exact le_add_of_nonneg_right hd
    simp only [k,f,Marks.hits,mem_filter,hx,true_and,er]
    rw [arc_mass ha hab hb, target_step B t η i]
    ring
  have e := integral_integral_swap hint
  change (∫ z, ∫ l, k z l ∂unit ∂box) = ∫ l, ∫ z, k z l ∂box ∂unit at e
  simp only [hline,hall] at e
  simpa [f] using e.symm

lemma Geometry.hit (g : Geometry w t) (hB : 1 ≤ B) (hi : i < t)
    (hx : x ∈ w.pool i) (he : 0 < η) (hs : η ≤ 1) :
    (∫ z, ind (x ∈ w.hits t η z i) ∂box) = width B t η i := by
  have hb : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hb0 : (0:ℝ) < B := by linarith
  have hd (k : ℕ) : 0 ≤ width B t η k := by unfold width; positivity
  have hn (k : ℕ) : 0 ≤ acc B t η k := by
    induction k with
    | zero => simp [acc]
    | succ k ih => rw [acc]; exact add_nonneg (by positivity) (hd k)
  have hp (k : ℕ) : 0 ≤ target B t η k :=
    add_nonneg (mul_nonneg hb0.le (hn k)) (hd k)
  have hl := single_le_sum (f := target B t η) (fun k _ => hp k) (mem_range.mpr hi)
  have hu := target_total hB t he
  have htop : target B t η i < 1 := by nlinarith [hp i]
  refine hit_mass hx ?_ (mul_nonneg hb0.le (sum_nonneg fun k _ => hp k)) (hd i) htop
  obtain ⟨X,hX,h⟩ := g.band
  have h1 := (h x (w.inside i hx)).1
  have h2 := g.slope
  have h3 : 1 ≤ w.u * x := by nlinarith
  have h4 : radius B i ≤ 1/2 := by
    unfold radius
    have hl' : (4:ℝ) ≤ 4*B*((i:ℝ)+1) := by nlinarith
    have hh : (4:ℝ) ≤ 4*B*((i:ℝ)+1)*((i:ℝ)+2) := by nlinarith
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h5 := (abs_le.mp (w.ha i x hx)).1
  intro ez
  rw [ez,Int.cast_zero] at h5
  linarith

theorem joint_box [IsProbabilityMeasure ν] (g : Geometry w t) (hB : 1 ≤ B) (ht : 4 ≤ t)
    (hi : i < t) (hx : x ∈ w.pool i) (he : 0 < η) (hs : η ≤ 1)
    (h : Input w N μ t η x j ν W q) :
    (∫ z, ind (x ∈ w.hits t η z i ∧ overload N (w.hits t η) μ t x j z) ∂box) ≤
      width B t η i * q :=
  joint_integral g hB ht hi hx h (g.hit hB hi hx he hs)

#print axioms Geometry.hit
#print axioms joint_box
end
end GN53.Full.Cond
