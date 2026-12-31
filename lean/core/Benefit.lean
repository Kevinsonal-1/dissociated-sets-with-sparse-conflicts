import Mathlib
open Finset
namespace GN53.Full
noncomputable section
variable {α : Type*} [DecidableEq α] (N : α → Finset α) (c : ℕ)
def cover (s : Finset α) := s.biUnion N
def gain (s : Finset α) := s.card * c - (cover N s).card

lemma cover_bound (s : Finset α) (h : ∀ x ∈ s, (N x).card ≤ c) :
    (cover N s).card ≤ s.card * c := by
  unfold cover
  exact card_biUnion_le.trans ((sum_le_sum h).trans (by simp))

lemma gain_add {s t : Finset α} (hd : Disjoint s t)
    (hs : ∀ x ∈ s, (N x).card ≤ c) (ht : ∀ x ∈ t, (N x).card ≤ c) :
    gain N c s + gain N c t ≤ gain N c (s ∪ t) := by
  have h₁ := cover_bound N c s hs
  have h₂ := cover_bound N c t ht
  unfold gain cover at *
  rw [card_union_of_disjoint hd,add_mul,union_biUnion]
  have := card_union_le (s.biUnion N) (t.biUnion N)
  omega

lemma insert_biUnion (x : α) (s : Finset α) (f : α → Finset α) :
    (insert x s).biUnion f = f x ∪ s.biUnion f := by
  ext y
  simp

lemma pair_inter {x y : α} (h : x ≠ y) (hx : (N x).card ≤ c) (hy : (N y).card ≤ c) :
    (N x ∩ N y).card ≤ gain N c {x,y} := by
  have := card_union_add_card_inter (N x) (N y)
  simp only [gain,cover,card_pair h,insert_biUnion,singleton_biUnion]
  omega

theorem gain_pairs (s : Finset α) (h : ∀ x ∈ s, (N x).card ≤ c) :
    gain N c s ≤ ∑ x ∈ s, ∑ y ∈ s, gain N c {x,y} := by
  induction s using Finset.induction_on with
  | empty => simp [gain,cover]
  | @insert x s hx ih =>
    have hs : ∀ y ∈ s, (N y).card ≤ c := fun y hy => h y (mem_insert_of_mem hy)
    have hc := h x (mem_insert_self _ _)
    have hcov : (N x ∩ cover N s).card ≤ ∑ y ∈ s, gain N c {x,y} := by
      unfold cover
      rw [inter_biUnion]
      exact card_biUnion_le.trans (sum_le_sum fun y hy =>
        pair_inter N c (fun he => hx (he.symm ▸ hy)) hc (hs y hy))
    have step : gain N c (insert x s) ≤ gain N c {x,x} +
        (∑ y ∈ s, gain N c {x,y}) + gain N c s := by
      have ht := card_union_add_card_inter (N x) (cover N s)
      unfold gain at hcov ⊢
      rw [card_insert_of_notMem hx, add_mul, one_mul,show cover N (insert x s) =
        N x ∪ cover N s from insert_biUnion _ _ _]
      simp only [insert_eq_of_mem (mem_singleton_self x),card_singleton,one_mul,
        show cover N {x} = N x by simp [cover]]
      omega
    rw [sum_insert hx,sum_insert hx]
    exact step.trans (Nat.add_le_add_left ((ih hs).trans (sum_le_sum fun _ _ =>
      sum_le_sum_of_subset (subset_insert _ _))) _)

#print axioms gain_pairs
end
end GN53.Full
