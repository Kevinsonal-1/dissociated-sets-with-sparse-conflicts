import OddBound
namespace GN53.Full

/-- Claimed minimum pool size, for the three indicated bases in the range below. -/
def critical (b d D : ℕ) : ℕ :=
  if b = 4 then
    if Even D then (d-1)*(D+2)+1 else (d-1)*(D+1)+2
  else (d-1)*(D+1)+1

theorem exact234 :
    ∃ K d₀ : ℕ, 1 ≤ K ∧ ∀ b d D : ℕ, 2 ≤ b → b ≤ 4 → d₀ ≤ d →
      K*b^d ≤ critical b d D →
      ∀ m : ℕ, Threshold (b-1) d D m ↔ critical b d D ≤ m := by
  obtain ⟨K₂,n₂,h₂,f₂⟩ := binary_exact
  obtain ⟨K₃,n₃,h₃,f₃⟩ := ternary_exact
  obtain ⟨K₄,n₄,h₄,f₄⟩ := four_even_exact
  obtain ⟨K₅,n₅,h₅,f₅⟩ := four_odd_exact
  refine ⟨K₂+K₃+K₄+K₅,n₂+n₃+n₄+n₅,by omega,?_⟩
  intro b d D hl hu hd hk m
  interval_cases b
  · simp only [critical,show (2:ℕ) ≠ 4 by decide,ite_false] at hk ⊢
    exact f₂ d D (by omega) ((Nat.mul_le_mul_right _ (by omega : K₂ ≤ K₂+K₃+K₄+K₅)).trans hk) m
  · simp only [critical,show (3:ℕ) ≠ 4 by decide,ite_false] at hk ⊢
    exact f₃ d D (by omega) ((Nat.mul_le_mul_right _ (by omega : K₃ ≤ K₂+K₃+K₄+K₅)).trans hk) m
  · rcases Nat.even_or_odd D with he|ho
    · simp only [critical,ite_true,he] at hk ⊢
      obtain ⟨t,ht⟩ := he
      rw [show D = 2*t by omega] at hk ⊢
      exact f₄ d t (by omega) ((Nat.mul_le_mul_right _ (by omega : K₄ ≤ K₂+K₃+K₄+K₅)).trans hk) m
    · have he : ¬ Even D := Nat.not_even_iff_odd.mpr ho
      simp only [critical,ite_true,he,ite_false] at hk ⊢
      obtain ⟨t,ht⟩ := ho
      rw [ht] at hk ⊢
      exact f₅ d t (by omega) ((Nat.mul_le_mul_right _ (by omega : K₅ ≤ K₂+K₃+K₄+K₅)).trans hk) m

#print axioms exact234
end GN53.Full
