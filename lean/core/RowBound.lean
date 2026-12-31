import Mathlib
open Finset
namespace GN53.Full
variable {α : Type*} [DecidableEq α]

lemma capped_sum (s bad : Finset α) (w : α → ℕ) {h a b : ℕ} (hs : bad.card ≤ h)
    (hb : ∀ x ∈ s, w x ≤ b) (ha : ∀ x ∈ s, x ∉ bad → w x ≤ a) :
    ∑ x ∈ s, w x ≤ s.card * a + h*b := by
  have decomp : ∑ x ∈ s, w x = (∑ x ∈ s \ bad, w x) + ∑ x ∈ s ∩ bad, w x := by
    rw [← sum_union (by
      exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (mem_inter.mp hy).2)]
    congr 1
    ext x
    simp
  rw [decomp]
  apply Nat.add_le_add
  · exact (sum_le_card_nsmul _ _ a (fun x hx => ha x (mem_sdiff.mp hx).1
        (mem_sdiff.mp hx).2)).trans (by
          rw [smul_eq_mul]
          exact Nat.mul_le_mul_right a (card_le_card sdiff_subset))
  · exact (sum_le_card_nsmul _ _ b (fun x hx => hb x (mem_inter.mp hx).1)).trans (by
          rw [smul_eq_mul]
          exact Nat.mul_le_mul_right b ((card_le_card inter_subset_right).trans hs))

theorem grid_hit (s : Finset α) (w : α → α → ℕ) {h a b : ℕ}
    (hb : ∀ x ∈ s, ∀ y ∈ s, w x y ≤ b)
    (big : s.card*(s.card*a+h*b) + h*(s.card*b) < ∑ x ∈ s, ∑ y ∈ s, w x y)
    (bad : Finset α) (hc : bad.card ≤ h)
    (more : α → Finset α) (hm : ∀ x ∈ s, x ∉ bad → (more x).card ≤ h) :
    ∃ x ∈ s, x ∉ bad ∧ ∃ y ∈ s, y ∉ more x ∧ a < w x y := by
  by_contra! hn
  apply big.not_ge
  apply capped_sum s bad _ hc
  · intro x hx
    simpa using sum_le_card_nsmul s (w x) b (hb x hx)
  · intro x hx hn'
    exact capped_sum _ _ _ (hm x hx hn') (hb x hx) (hn x hx hn')

#print axioms grid_hit
end GN53.Full
