import FourPair
open Finset
namespace GN53.Full
noncomputable section
set_option maxHeartbeats 1800000

lemma big_band {Q N D} (ins : Instance Q N D) (hm : 11 ≤ Q.card) {X : ℝ}
    (hx : 2 ≤ X) (band : ∀ x ∈ Q, X ≤ x ∧ x ≤ 2*X) : 5 ≤ X := by
  by_contra! lt
  let f := fun x : ℝ => ⌊x⌋₊
  have bounds (x : ℝ) (h : x ∈ Q) : (f x:ℝ) ≤ x ∧ x < f x + (1:ℝ) := by
    exact ⟨Nat.floor_le (by linarith [(band x h).1]),Nat.lt_floor_add_one _⟩
  have inj : Set.InjOn f (Q : Set ℝ) := by
    intro x hx y hy he
    have l := bounds x hx
    rw [he] at l
    have l' := bounds y hy
    by_contra ne
    rcases le_abs.mp (ins.dist x hx y hy ne) with h|h <;> linarith
  have sub : Q.image f ⊆ range 10 := by
    intro z hz
    obtain ⟨x,h,rfl⟩ := mem_image.mp hz
    exact mem_range.mpr (by exact_mod_cast (show (f x:ℝ) < 10 by linarith [(bounds x h).1,(band x h).2]))
  have h := card_le_card sub
  rw [card_image_iff.mpr inj,card_range] at h
  omega

def ratioSet (Q : Finset ℝ) (x : ℝ) :=
  Q.filter (fun y => |3*x-2*y| < 1 ∨ |3*y-2*x| < 1)

lemma match_ratio {Q N D} (ins : Instance Q N D) (hm : 11 ≤ Q.card) (x : ℝ) :
    (ratioSet Q x).card ≤ 1 := by
  obtain ⟨X,hx,band⟩ := ins.band
  have h5 := big_band ins hm hx band
  apply card_le_one.mpr
  intro y hy z hz
  obtain ⟨h1,h2⟩ := mem_filter.mp hy
  obtain ⟨h3,h4⟩ := mem_filter.mp hz
  obtain ⟨yl,yu⟩ := band y h1
  obtain ⟨zl,zu⟩ := band z h3
  by_contra ne
  have g := ins.dist y h1 z h3 ne
  simp only [abs_lt] at h2 h4
  rcases h2 with h|h <;> rcases h4 with h'|h' <;>
    rcases le_abs.mp g with a|a <;> linarith

def augmented (Q : Finset ℝ) (N : ℝ → Finset ℝ) (x : ℝ) := N x ∪ ratioSet Q x

lemma augmented_ok {Q N D} (ins : Instance Q N D) (hm : 11 ≤ Q.card) :
    Instance Q (augmented Q N) (D+1) := by
  refine ⟨ins.band,ins.dist,?_,?_,?_,?_⟩
  · intro x hx
    exact (card_union_le _ _).trans (Nat.add_le_add (ins.cap x hx) (match_ratio ins hm x))
  · exact fun x hx => union_subset (ins.inside x hx) (filter_subset _ _)
  · exact fun x hx => mem_union_left _ (ins.self x hx)
  · intro x hx y hy h
    rcases mem_union.mp h with h|h
    · exact mem_union_left _ (ins.sym x hx y hy h)
    · exact mem_union_right _ (mem_filter.mpr ⟨hy,(mem_filter.mp h).2.symm⟩)

#print axioms augmented_ok
end
end GN53.Full
