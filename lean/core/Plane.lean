import Strip
import SievePlan
namespace GN53.Full.Clamp
noncomputable section
open Finset Project MeasureTheory Sieve
open scoped Classical
set_option maxHeartbeats 2500000

lemma both (Y : Finset ℝ) (u v : ℝ) (B i : ℕ) :
    raw B (draw (u,v)) Y i = pass (pass Y (radius B i) u) (radius B i) v := by
  ext x
  simp only [raw, pass, mem_filter, and_assoc]
  rfl

lemma twice {Y : Finset ℝ} {u v e : ℝ} {B i : ℕ}
    (h : 2*radius B i ≤ 1) (hr : 0 ≤ radius B i)
    (a : ¬ fail Y (radius B i) e u)
    (b : ¬ fail (pass Y (radius B i) u) (radius B i) e v) :
    |((raw B (draw (u,v)) Y i).card:ℝ) - Sieve.density B i * Y.card| ≤ 2*e := by
  have h' := not_lt.mp a
  have h'' := not_lt.mp b
  have m := mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ 2*radius B i)
  have hl := mul_le_of_le_one_right ((abs_nonneg _).trans h') h
  have h3 := m.trans hl
  rw [← abs_of_nonneg (by positivity : 0 ≤ 2*radius B i), ← abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*radius B i)] at h3
  rw [both]
  unfold Sieve.density
  obtain ⟨l,r⟩ := abs_le.mp h''
  obtain ⟨l',r'⟩ := abs_le.mp h3
  exact abs_le.mpr ⟨by linarith only [l,l'],by linarith only [r,r']⟩

lemma slice_total {Y : Finset ℝ} {B t : ℕ} {e p : ℝ}
    (small : ∀ i < t, 0 ≤ radius B i ∧ 2*radius B i ≤ 1)
    (single : ∀ U ⊆ Y, ∀ i < t, Torus.unit.real {u | fail U (radius B i) e u} ≤ p) :
    prob (fun z => ¬ regular B t (2*e) (draw z) Y) ≤ (t:ℝ)*p + t*p := by
  let A := {z | ¬ regular B t (2*e) (draw z) Y}
  let U := fun i => {u | fail Y (radius B i) e u}
  let W := ⋃ i ∈ range t, U i
  have mc : MeasurableSet W := MeasurableSet.biUnion (range t).countable_toSet (fun i _ => meas _ _ _)
  have hm : MeasurableSet A := measurable_failure _ _ _ _
  have hW : Torus.unit.real W ≤ t*p := by
    refine (measureReal_biUnion_finset_le _ U).trans ?_
    simpa using sum_le_sum (s:=range t) (g:=fun _ => p)
      (f:=fun i => Torus.unit.real (U i)) (fun i hi => single Y (Subset.refl Y) i (mem_range.mp hi))
  let f := A.indicator (1 : ℝ × ℝ → ℝ)
  let g := W.indicator (1 : ℝ → ℝ)
  have hi : Integrable f (Torus.unit.prod Torus.unit) := (integrable_const _).indicator hm
  have hg : Integrable g Torus.unit := (integrable_const _).indicator mc
  have hdom (u : ℝ) : (∫ v, f (u,v) ∂Torus.unit) ≤ g u + t*p := by
    have hh : MeasurableSet {v | (u,v) ∈ A} :=
      hm.preimage (show Measurable (fun v => (u,v)) by fun_prop)
    have eq : (∫ v, f (u,v) ∂Torus.unit) = Torus.unit.real {v | (u,v) ∈ A} := by
      rw [← integral_indicator_one hh]
      simp [f,Set.indicator]
    rw [eq]
    by_cases hu : u ∈ W
    · rw [show g u = 1 by simp [g,hu]]
      have : 0 ≤ (t:ℝ)*p := measureReal_nonneg.trans hW
      simpa using (measureReal_mono (μ:=Torus.unit)
        (Set.subset_univ {v | (u,v) ∈ A})).trans (le_add_of_nonneg_right this)
    rw [show g u = 0 by simp [g,hu],zero_add]
    let E := fun i => {v | fail (pass Y (radius B i) u) (radius B i) e v}
    have sub : {v | (u,v) ∈ A} ⊆ ⋃ i ∈ range t, E i := by
      intro v hv
      by_contra h
      apply hv
      intro i hi'
      exact twice (small i hi').2 (small i hi').1
        (fun bad => hu (Set.mem_iUnion₂.mpr ⟨i,mem_range.mpr hi',bad⟩))
        (fun bad => h (Set.mem_iUnion₂.mpr ⟨i,mem_range.mpr hi',bad⟩))
    refine (measureReal_mono (μ:=Torus.unit) sub (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ E).trans ?_)
    simpa using sum_le_sum (s:=range t) (g:=fun _ => p)
      (f:=fun i => Torus.unit.real (E i)) (fun i hi =>
        single _ (filter_subset _ _) i (mem_range.mp hi))
  change Torus.square.real A ≤ _
  rw [← integral_indicator_one hm]
  unfold Torus.square
  rw [integral_prod _ hi]
  refine (integral_mono hi.integral_prod_left (hg.add (integrable_const _)) hdom).trans ?_
  change (∫ u, g u + t*p ∂Torus.unit) ≤ _
  rw [integral_add hg (integrable_const _),integral_const,probReal_univ,one_smul]
  unfold g
  rw [integral_indicator_one mc]
  exact add_le_add hW le_rfl
theorem concentration {B t M T : ℕ} {R : Finset ℝ} {A lam c e : ℝ}
    (hm : 0 < M) (hA : 0 ≤ A) (hb : Freq.Bound M A)
    (ht : 0 < T) (hd : ∀ i < t, 1/(T:ℝ) ≤ radius B i)
    (hr : ∀ i < t, radius B i+1/(T:ℝ) < 1/2)
    (hs : spaced R) (hY : ∀ x ∈ R, 8 ≤ x)
    (hl : 0 < lam) (hv : Freq.covBudget R.card M 8 1 A ≤ c*lam^2)
    (he : 2*(lam+2*R.card*(1/(T:ℝ))) ≤ e) (U : Finset ℝ) (hU : U ⊆ R) :
    prob (fun z => ¬ regular B t e (draw z) U) ≤
      t*(((T:ℝ)+1)*(c+c)) + t*(((T:ℝ)+1)*(c+c)) := by
  have hm' : ∀ z, regular B t (2*(lam+2*R.card*(1/(T:ℝ)))) (draw z) U →
      regular B t e (draw z) U := fun _ h i hi => (h i hi).trans he
  refine (measureReal_mono (μ:=Torus.square)
    (show {z | ¬ regular B t e (draw z) U} ⊆
      {z | ¬ regular B t (2*(lam+2*R.card*(1/(T:ℝ)))) (draw z) U}
      from fun z => mt (hm' z)) (measure_ne_top _ _)).trans ?_
  apply slice_total
  · intro i hi
    have h : (0:ℝ) < 1/T := by positivity
    constructor <;> linarith [hd i hi,hr i hi]
  intro V hV i hi
  have sub := hV.trans hU
  exact one hm hA hb ht (hd i hi) (hr i hi) (fun x hx y hy => hs x (sub hx) y (sub hy))
    (card_le_card sub) (fun x hx => hY x (sub hx)) hl hv
#print axioms concentration
#print axioms slice_total
end
end GN53.Full.Clamp
