import PeelSlab
import PeelProduct
namespace GN53.Full.Peel
open Finset Real Freq
noncomputable section
variable {ε R S X : ℝ}

/-- Doubling the logarithm of the lower endpoint doubles at least
the logarithmic distance from the reference scale R. -/
theorem tail (he : 0 < ε) (hr : 1 ≤ R) (hs : R < S) (k : ℕ)
    (hx : S ≤ X) (s : Finset ℕ)
    (hp : ∀ p ∈ s, Nat.Prime p ∧ X < p ∧ (p:ℝ) ≤ X^(2^k : ℕ)) :
    ∑ p ∈ s, weight ε R S p ≤ 256*k + 512 / (ε * log (X/R)) := by
  have hr' : 0 < R := by linarith
  induction k generalizing X s with
  | zero =>
    have e : s = ∅ := eq_empty_iff_forall_notMem.mpr fun p h =>
      (hp p h).2.1.not_ge (by simpa using (hp p h).2.2)
    have hl := log_pos ((one_lt_div hr').mpr (hs.trans_le hx))
    rw [e,sum_empty]
    positivity
  | succ k ih =>
    have hX : 1 < X := by linarith
    have hX' : 0 < X := by linarith
    have hl := log_pos ((one_lt_div hr').mpr (hs.trans_le hx))
    have hq : 2 * log (X/R) ≤ log (X^2/R) := by
      rw [log_div hX'.ne' hr'.ne', log_div (by positivity) hr'.ne', log_pow]
      push_cast
      linarith [log_nonneg hr]
    have hpart := slab hX (s.filter fun p => (p:ℝ) ≤ X^2) (by
      intro p h
      obtain ⟨ha,hb⟩ := mem_filter.mp h
      exact ⟨(hp p ha).1,(hp p ha).2.1,hb⟩)
    have htail := ih (X := X^2) (by nlinarith) (s.filter fun p => ¬(p:ℝ) ≤ X^2) (by
      intro p h
      obtain ⟨ha,hb⟩ := mem_filter.mp h
      refine ⟨(hp p ha).1,lt_of_not_ge hb,?_⟩
      rw [← pow_mul,← pow_succ']
      exact (hp p ha).2.2)
    have hdiv : 512 / (ε * log (X^2/R)) ≤ 256 / (ε * log (X/R)) := by
      rw [div_le_div_iff₀ (mul_pos he (by linarith)) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hq he.le]
    rw [← sum_filter_add_sum_filter_not s (fun p => (p:ℝ) ≤ X^2)]
    have h := mul_le_mul_of_nonneg_left hpart
      (show 0 ≤ 64 * (1 + 1 / (ε * log (X/R))) by positivity)
    rw [mul_sum] at h
    refine le_trans (add_le_add (le_trans ?_ h) htail) ?_
    · refine sum_le_sum fun p hp' => ?_
      have hu := (hp p (mem_filter.mp hp').1).2.1
      have e : ¬(p:ℝ) ≤ S := (hx.trans_lt hu).not_ge
      rw [weight,ite_eq_right e]
      have hlog := Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hu.le hr'.le)
      have hb := one_div_le_one_div_of_le (mul_pos he hl) (mul_le_mul_of_nonneg_left hlog he.le)
      refine (mul_le_mul_of_nonneg_left (add_le_add_right hb 1)
        (show 0 ≤ 64 / (p:ℝ) by positivity)).trans_eq ?_
      ring
    · push_cast
      simp only [div_eq_mul_inv] at hdiv ⊢
      linarith only [hdiv]

#print axioms tail

lemma root_step {a b : ℝ} (ha : 0 ≤ a) (he : a + 1 = b) :
    2 * √a + 1/√b ≤ 2 * √b := by
  have hb : 0 < b := by linarith
  have h := Real.sqrt_le_sqrt (show a ≤ b by linarith)
  have h' := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr h)
  rw [add_comm, ← le_sub_iff_add_le,div_le_iff₀ (Real.sqrt_pos.mpr hb)]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb.le]

lemma roots (s : Finset ℕ) (hs : ∀ p ∈ s, 0 < p) :
    ∑ p ∈ s, rate p ≤ 2 * √(s.card : ℝ) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s.Nonempty
    · let m := s.max' h
      have hm : m ∈ s := max'_mem s h
      have sub : s ⊆ Icc 1 m := fun p hp => mem_Icc.mpr ⟨hs p hp,le_max' s p hp⟩
      have hc : s.card ≤ m := by simpa using card_le_card sub
      have he : ((s.erase m).card:ℝ) + 1 = s.card := by exact_mod_cast card_erase_add_one hm
      have hn : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr h
      rw [← sum_erase_add s rate hm]
      refine le_trans (add_le_add (ih _ (erase_ssubset hm)
        (fun p hp => hs p (mem_erase.mp hp).2)) ?_) (root_step (by positivity) he)
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn) (Real.sqrt_le_sqrt (by exact_mod_cast hc))
    · simp [not_nonempty_iff_eq_empty.mp h]

#print axioms roots
end
end GN53.Full.Peel
