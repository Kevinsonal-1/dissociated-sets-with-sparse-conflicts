import Sharp
namespace GN53.Full
open Finset
noncomputable section
set_option maxHeartbeats 1800000

def WordGap (b : ℕ) (s : Finset ℝ) (L : ℝ) : Prop :=
  ∀ u v : ℝ → ℕ, (∀ x ∈ s, u x < b ∧ v x < b) → (∃ x ∈ s, u x ≠ v x) →
    ∀ r : ℝ, L ≤ r → ∀ z : ℤ,
      1 ≤ |(∑ x ∈ s, (u x:ℝ)*x) - (∑ x ∈ s, (v x:ℝ)*x) + z*r|

theorem words_of_ring {B s L} (h : RingSep B s L) : WordGap (B+1) s L := by
  intro u v bound ne r hr z
  let c := fun x => (u x : ℤ) - v x
  have hc : ∀ x ∈ s, |c x| ≤ (B:ℤ) := by
    intro x hx
    have := bound x hx
    unfold c
    rw [abs_le]
    omega
  obtain ⟨x,hx,hne⟩ := ne
  have hh := h c hc ⟨x,hx,by unfold c;omega⟩ r hr z
  simpa only [c,Int.cast_sub,Int.cast_natCast,sub_mul,sum_sub_distrib] using hh

theorem ternary_words :
    ∃ K d₀ : ℕ, 1 ≤ K ∧
    ∀ (Q : Finset ℝ) (N : ℝ → Finset ℝ) (D d : ℕ), Instance Q N D → d₀ ≤ d →
    K*3^d ≤ Q.card → (d-1)*(D+1) < Q.card →
    ∃ s ⊆ Q, s.card = d ∧ Free N s ∧
      ∀ X : ℝ, 0 ≤ X → (∀ x ∈ Q, X ≤ x ∧ x ≤ 2*X) → WordGap 3 s (4*d*X+1) := by
  obtain ⟨K,t,hK,h⟩ := ternary
  refine ⟨K,t,hK,?_⟩
  intro Q N D d ins hd hm hw
  obtain ⟨s,hs,hc,hf,hp⟩ := h Q N D d ins hd hm hw
  refine ⟨s,hs,hc,hf,?_⟩
  intro X hx band
  have hh := words_of_ring (uniform_moduli hx (fun x hh => band x (hs hh)) hp)
  rw [hc] at hh
  norm_num at hh
  exact hh

#print axioms words_of_ring
#print axioms ternary_words
end
end GN53.Full
