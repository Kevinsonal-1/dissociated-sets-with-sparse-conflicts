import PeelFinal
namespace GN53.Full.Peel
open Real Freq Filter Asymptotics Finset
noncomputable section

def admissible (M : ℕ) : Set ℝ := {x | 1 ≤ x ∧ Bound M x}
def D (M : ℕ) := sInf (admissible M)

lemma feasible (M : ℕ) : (admissible M).Nonempty := by
  refine ⟨max 1 (M:ℝ),le_max_left _ _,?_⟩
  intro s hs hm
  have h (a) (ha : a ∈ s) (b) (_ : b ∈ s) : kernel a b ≤ 1 := by
    have hp : 0 < (a:ℝ) := by exact_mod_cast hs a ha
    unfold kernel
    apply (div_le_one (hp.trans_le (le_max_left _ _))).mpr
    exact le_trans (by exact_mod_cast Nat.le_of_dvd (hs a ha) (Nat.gcd_dvd_left a b)) (le_max_left _ _)
  refine (sum_le_sum fun a ha => sum_le_sum (h a ha)).trans ?_
  simp only [sum_const,nsmul_eq_mul,mul_one]
  exact mul_le_mul_of_nonneg_left (le_trans (by exact_mod_cast hm) (le_max_right _ _)) (by positivity)

theorem one_le_D (M : ℕ) : 1 ≤ D M :=
  le_csInf (feasible M) (fun _ hx => hx.1)

theorem bound_D (M : ℕ) : Bound M (D M) := by
  intro s hs hm
  by_cases h : s.Nonempty
  · have hc : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr h
    rw [mul_comm,← div_le_iff₀ hc]
    apply le_csInf (feasible M)
    intro x hx
    rw [div_le_iff₀ hc,mul_comm x]
    exact hx.2 s hs hm
  · simp [not_nonempty_iff_eq_empty.mp h]

theorem log_D {B : ℕ} (hb : 1 < B) :
    (fun t : ℕ => log (D (B^t))) =o[atTop] (fun t : ℕ => √(t:ℝ)) := by
  apply Asymptotics.isLittleO_iff.mpr
  intro η hη
  filter_upwards [eventual_bound hb hη] with t ht
  have h : D (B^t) ≤ exp (η * √(t:ℝ)) := csInf_le
    (show BddBelow (admissible (B^t)) from ⟨1,fun _ h => h.1⟩)
    ⟨Real.one_le_exp (by positivity),ht⟩
  have h1 := one_le_D (B^t)
  rw [Real.norm_of_nonneg (Real.log_nonneg h1),Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact (Real.log_le_iff_le_exp (by linarith)).mpr h

#print axioms bound_D
#print axioms one_le_D
#print axioms log_D
end
end GN53.Full.Peel
