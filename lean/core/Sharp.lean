import Ternary
namespace GN53.Full
open Finset
noncomputable section
set_option maxHeartbeats 2000000

theorem blocks (r D : ℕ) :
    ∃ (Q : Finset ℝ) (N : ℝ → Finset ℝ), Instance Q N D ∧ Q.card = r*(D+1) ∧
    ∀ B : ℕ, ¬ Goal Q N B (r+1) := by
  let m := r*(D+1)
  let X : ℝ := m+2
  let f : ℕ → ℝ := fun i => X+i
  let Q := (range m).image f
  let tag : ℝ → ℕ := fun x => ⌊x-X⌋₊ / (D+1)
  let N : ℝ → Finset ℝ := fun x => Q.filter (fun y => tag y = tag x)
  have tagf (i : ℕ) : tag (f i) = i / (D+1) := by simp [tag,f]
  have bound : ∀ x ∈ Q, tag x < r := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [tagf,Nat.div_lt_iff_lt_mul (by omega)]
    exact mem_range.mp hi
  have inj : Function.Injective f := by
    intro i j h
    simpa [f] using h
  refine ⟨Q,N,?_,?_,?_⟩
  · constructor
    · refine ⟨X,by unfold X; linarith [Nat.cast_nonneg (α:=ℝ) m],?_⟩
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      have lt : (i:ℝ) < m := by exact_mod_cast mem_range.mp hi
      unfold f X
      constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i]
    · intro x hx y hy hxy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      have ne : i ≠ j := fun e => hxy (congrArg f e)
      unfold f
      rcases lt_or_gt_of_ne ne with h|h
      · have le : (i:ℝ)+1 ≤ j := by exact_mod_cast h
        linarith [neg_le_abs (X+i-(X+j))]
      · have le : (j:ℝ)+1 ≤ i := by exact_mod_cast h
        linarith [le_abs_self (X+i-(X+j))]
    · intro x _
      let g := fun j : ℕ => f (j+(D+1)*tag x)
      have sub : N x ⊆ (range (D+1)).image g := by
        intro y hy
        obtain ⟨hy,he⟩ := mem_filter.mp hy
        obtain ⟨i,_,rfl⟩ := mem_image.mp hy
        rw [tagf] at he
        exact mem_image.mpr ⟨i%(D+1),mem_range.mpr (Nat.mod_lt _ (by omega)),
          by unfold g; rw [← he,Nat.mod_add_div]⟩
      exact (card_le_card sub).trans (card_image_le.trans (card_range _).le)
    · exact fun x _ => filter_subset _ _
    · exact fun x hx => mem_filter.mpr ⟨hx,rfl⟩
    · exact fun x _ y hy h => mem_filter.mpr ⟨hy,(mem_filter.mp h).2.symm⟩
  · exact (card_image_of_injective _ inj).trans (card_range _)
  · rintro B ⟨s,hs,hc,hf,_⟩
    have hi : Set.InjOn tag (s : Set ℝ) := by
      intro x hx y hy h
      exact hf y hy x hx (mem_filter.mpr ⟨hs hx,h⟩)
    have sub : s.image tag ⊆ range r := by
      intro j hj
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (bound x (hs hx))
    have h := card_le_card sub
    rw [card_image_iff.mpr hi,hc,card_range] at h
    omega

def Threshold (B d D m : ℕ) : Prop :=
  ∀ (Q : Finset ℝ) (N : ℝ → Finset ℝ), Instance Q N D → m ≤ Q.card → Goal Q N B d

theorem ternary_exact :
    ∃ K d₀ : ℕ, 1 ≤ K ∧ ∀ d D : ℕ, d₀ ≤ d → K*3^d ≤ (d-1)*(D+1)+1 →
      ∀ m : ℕ, Threshold 2 d D m ↔ (d-1)*(D+1) < m := by
  obtain ⟨K,t,hK,h⟩ := ternary
  refine ⟨K,max t 1,hK,?_⟩
  intro d D hd he m
  constructor
  · intro ht
    by_contra! le
    obtain ⟨Q,N,ins,card,bad⟩ := blocks (d-1) D
    have e : d-1+1 = d := by omega
    rw [e] at bad
    exact bad 2 (ht Q N ins (le.trans card.ge))
  · intro lt Q N ins hm
    exact h Q N D d ins ((le_max_left _ _).trans hd) (by omega) (by omega)

#print axioms blocks
#print axioms ternary_exact
end
end GN53.Full
