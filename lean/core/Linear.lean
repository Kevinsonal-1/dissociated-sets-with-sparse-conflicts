import FullChain
namespace GN53.Full
open Finset
noncomputable section
set_option maxHeartbeats 1700000

theorem linear {B : ℕ} (hb : 1 ≤ B) :
    ∃ K d₀ : ℕ, 1 ≤ K ∧
    ∀ (Q : Finset ℝ) (N : ℝ → Finset ℝ) (D d : ℕ), Instance Q N D → d₀ ≤ d →
    K*(B+1)^d ≤ Q.card → Room d D Q.card → Goal Q N B d := by
  obtain ⟨K,t₀,hK,h⟩ := fullExpansion hb 0
  refine ⟨K,t₀,hK,?_⟩
  intro Q N D d ins hd hm hr
  have hem : Sep B ∅ := by simp [Sep]
  obtain ⟨s,hs,_,hc,hf,hp⟩ := h Q N D ins ∅ (empty_subset _) (by simp)
    (by simp [Free]) hem d hd (by simpa [cover] using hm) (by simpa [cover] using hr)
  exact ⟨s,hs,by simpa using hc,hf,hp⟩

def RingSep (B : ℕ) (s : Finset ℝ) (L : ℝ) : Prop :=
  ∀ c : ℝ → ℤ, (∀ x ∈ s, |c x| ≤ (B:ℤ)) → (∃ x ∈ s, c x ≠ 0) →
    ∀ r : ℝ, L ≤ r → ∀ z : ℤ, 1 ≤ |(∑ x ∈ s, (c x:ℝ)*x) + z*r|

lemma uniform_moduli {B : ℕ} {s : Finset ℝ} {X : ℝ}
    (hx : 0 ≤ X) (band : ∀ x ∈ s, X ≤ x ∧ x ≤ 2*X) (h : Sep B s) :
    RingSep B s (2*B*s.card*X+1) := by
  intro c hc hn r hr z
  by_cases hz : z = 0
  · simpa [hz] using h c hc hn
  have hza : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |z| by have ht := abs_pos.mpr hz; omega)
  have hu : |∑ x ∈ s, (c x:ℝ)*x| ≤ 2*B*s.card*X := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _x ∈ s, (B:ℝ)*(2*X) := by
        apply sum_le_sum
        intro x hxs
        rw [abs_mul,abs_of_nonneg (hx.trans (band x hxs).1)]
        exact mul_le_mul (by exact_mod_cast hc x hxs) (band x hxs).2
          (hx.trans (band x hxs).1) (by positivity)
      _ = _ := by rw [sum_const,nsmul_eq_mul];ring
  have hr' : 0 ≤ r := le_trans (by positivity) hr
  have hl : r ≤ |(z:ℝ)*r| := by
    rw [abs_mul,abs_of_nonneg hr']
    exact le_mul_of_one_le_left hr' hza
  let S := ∑ x ∈ s, (c x:ℝ)*x
  have hs : |(z:ℝ)*r| ≤ |S+(z:ℝ)*r| + |S| := by
    simpa only [add_sub_cancel_left] using abs_sub (S+z*r) S
  change 1 ≤ |S+(z:ℝ)*r|
  change |S| ≤ _ at hu
  linarith

theorem linear_ring {B : ℕ} (hb : 1 ≤ B) :
    ∃ K d₀ : ℕ, 1 ≤ K ∧
    ∀ (Q : Finset ℝ) (N : ℝ → Finset ℝ) (D d : ℕ), Instance Q N D → d₀ ≤ d →
    K*(B+1)^d ≤ Q.card → Room d D Q.card →
    ∃ s ⊆ Q, s.card = d ∧ Free N s ∧
      ∀ X : ℝ, 0 ≤ X → (∀ x ∈ Q, X ≤ x ∧ x ≤ 2*X) → RingSep B s (2*B*d*X+1) := by
  obtain ⟨K,d₀,hK,h⟩ := linear hb
  refine ⟨K,d₀,hK,?_⟩
  intro Q N D d ins hd hm hr
  obtain ⟨s,hs,hc,hf,hp⟩ := h Q N D d ins hd hm hr
  refine ⟨s,hs,hc,hf,?_⟩
  intro X hx band
  rw [← hc]
  exact uniform_moduli hx (fun x hh => band x (hs hh)) hp
#print axioms linear
#print axioms linear_ring
end
end GN53.Full


