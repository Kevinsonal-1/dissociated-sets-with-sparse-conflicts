import ProjectPair

namespace GN53.Full.Project
noncomputable section
open MeasureTheory Finset
open scoped Classical
set_option maxHeartbeats 1800000

variable {Ω : Type*} [MeasurableSpace Ω] [Nonempty Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν]

/-- Choose one actual sample per realized pattern. All functions on samples
are integrable after this replacement, even if the original law is nonatomic. -/
theorem finite_law {ι : Type*} [Finite ι] (event : ι → Ω → Prop)
    (hm : ∀ i, MeasurableSet {w | event i w}) :
    ∃ p : Avg Ω, ∀ f : Ω → ℝ,
      (∀ w z, (∀ i, event i w ↔ event i z) → f w = f z) →
      p.E f = ∫ w, f w ∂ν := by
  let code : Ω → ι → Bool := fun w i => if event i w then true else false
  have hc : Measurable code := by
    apply Measurable.of_eval
    intro i
    exact Measurable.ite (hm i) measurable_const measurable_const
  let rep := Function.invFun code
  have hs (w : Ω) : code (rep (code w)) = code w :=
    Function.invFun_eq ⟨w,rfl⟩
  have hi (f : Ω → ℝ) : Integrable (fun w => f (rep (code w))) ν :=
    ((SimpleFunc.ofFinite (f ∘ rep)).comp code hc).integrable_of_isFiniteMeasure
  let E : (Ω → ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun f => ∫ w, f (rep (code w)) ∂ν
    map_add' := fun f g => integral_add (hi f) (hi g)
    map_smul' := fun c f => by
      simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,integral_const_mul] }
  have he {f g : Ω → ℝ} (h : ∀ w, f w ≤ g w) : E f ≤ E g :=
    integral_mono (hi f) (hi g) (fun w => h _)
  have hk (c : ℝ) : E (fun _ => c) = c := by
    change (∫ _ : Ω, c ∂ν) = c
    simp
  refine ⟨⟨E,he,hk⟩,?_⟩
  intro f hf
  change (∫ w, f (rep (code w)) ∂ν) = _
  apply integral_congr_ae
  filter_upwards with w
  apply hf
  intro i
  have h := congrFun (hs w) i
  by_cases e : event i w <;> simp [code,e] at h ⊢ <;> exact h
#print axioms finite_law

theorem projection_law {t : ℕ} {R P : Finset ℝ} {V : Ω → ℕ → Finset ℝ}
    {bad : ℝ → Ω → Prop} (sub : ∀ w, ∀ i < t, V w i ⊆ R)
    (hm : ∀ i < t, ∀ x ∈ R, MeasurableSet {w | x ∈ V w i})
    (hb : ∀ s ∈ P, MeasurableSet {w | bad s w}) :
    ∃ p : Avg Ω, ∀ f : Ω → ℝ,
      (∀ w z, (∀ i < t, V w i = V z i) → (∀ s ∈ P, bad s w ↔ bad s z) → f w = f z) →
      p.E f = ∫ w, f w ∂ν := by
  let ev : (Fin t × ↥R) ⊕ ↥P → Ω → Prop :=
    Sum.elim (fun a w => a.2.val ∈ V w a.1.val) (fun s => bad s.val)
  have hme : ∀ a, MeasurableSet {w | ev a w} := by
    rintro (⟨i,x⟩|s)
    · exact hm i i.isLt x x.property
    · exact hb s s.property
  obtain ⟨p,hp⟩ := finite_law ν ev hme
  refine ⟨p,fun f h => hp f ?_⟩
  intro w z hz
  apply h w z _ (fun s hs => hz (.inr ⟨s,hs⟩))
  intro i hi
  ext x
  by_cases hx : x ∈ R
  · exact hz (.inl (⟨i,hi⟩,⟨x,hx⟩))
  exact iff_of_false (mt (@sub w i hi x) hx) (mt (@sub z i hi x) hx)
#print axioms projection_law

end
end GN53.Full.Project
