import SieveRoom
namespace GN53.Full.Sieve
noncomputable section
open Finset Project
open scoped Classical
set_option maxHeartbeats 2000000
variable {Ω : Type*} (p : Avg Ω) {R : Finset ℝ}
    {N : ℝ → Finset ℝ} {B t : ℕ} {e h c g : ℝ}

lemma mean_card (f : ℝ → Ω → Prop)
    (hf : ∀ x ∈ R, p.E (fun w => ind (f x w)) ≤ c) :
    p.E (fun w => ((R.filter fun x => f x w).card:ℝ)) ≤ R.card * c := by
  have eq (w : Ω) : ((R.filter fun x => f x w).card:ℝ) =
      ∑ x ∈ R, ind (f x w) := by simp [ind]
  simp_rw [eq]
  rw [p.sum R (fun x w => ind (f x w))]
  simpa using (sum_le_sum hf)

theorem select (z : Ω → Slopes) (P : Ω → Prop)
    (hh : 0 < h)
    (conc : ∀ U ⊆ R, p.E (fun w => ind (¬ regular B t e (z w) U)) ≤ c)
    (tail : ∀ x ∈ R, p.E (fun w =>
      ind (t^12 < Int.gcd (a (z w) x) (b (z w) x))) ≤ g)
    (small : c + R.card*c/h + R.card*g/h + p.E (fun w => ind (¬ P w)) < 1) :
    ∃ w, Success B t e h (z w) R N ∧ P w := by
  let f (w : Ω) := ind (¬ regular B t e (z w) R)
  let u (w : Ω) := ((bad B t e (z w) R N).card:ℝ)
  let v (w : Ω) := ((large t (z w) R).card:ℝ)
  have hu : p.E u ≤ R.card*c := by
    refine le_trans (p.mono ?_) (mean_card p (R := R)
    (fun x w => ¬ regular B t e (z w) (Cond.neighbors N x R))
    (fun x _ => conc _ (filter_subset _ _)))
    intro w
    unfold u bad
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    simp only [mem_filter] at hx ⊢
    exact hx
  have hv : p.E v ≤ R.card*g := by
    refine le_trans (p.mono ?_) (mean_card p (R := R)
    (fun x w => t^12 < Int.gcd (a (z w) x) (b (z w) x)) tail)
    intro w
    unfold v large
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    simp only [mem_filter] at hx ⊢
    exact hx
  have score : p.E (fun w => f w + u w/h + v w/h + ind (¬ P w)) < 1 := by
    rw [p.add,p.add,p.add,p.div,p.div]
    exact lt_of_le_of_lt (add_le_add
      (add_le_add (add_le_add (conc R (Subset.refl R))
        (div_le_div_of_nonneg_right hu hh.le)) (div_le_div_of_nonneg_right hv hh.le))
      le_rfl) small
  by_contra hn
  apply score.not_ge
  rw [← p.const 1]
  apply p.mono
  intro w
  have hu0 : 0 ≤ u w / h := by unfold u; positivity
  have hv0 : 0 ≤ v w / h := by unfold v; positivity
  have hf : 0 ≤ f w := ind_nn _
  have hp := ind_nn (¬ P w)
  by_cases hm : regular B t e (z w) R
  · by_cases hw : P w
    · by_cases h₁ : u w ≤ h
      · have h₂ : h < v w := lt_of_not_ge fun h₂ => hn ⟨w,⟨hm,h₁,h₂⟩,hw⟩
        linarith [(one_lt_div hh).mpr h₂]
      linarith [(one_lt_div hh).mpr (lt_of_not_ge h₁)]
    linarith [show ind (¬ P w) = 1 by simp [ind,hw]]
  linarith [show f w = 1 by simp [f,ind,hm]]

#print axioms mean_card
#print axioms select
end
end GN53.Full.Sieve
