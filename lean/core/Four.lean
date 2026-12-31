import FourGraph
open Finset
namespace GN53.Full
noncomputable section
set_option maxHeartbeats 1700000

lemma four_binary {Q N D d} (ins : Instance Q N D) (hd : 2 ≤ d)
    (hm : 4^d ≤ Q.card) (hw : (d-1)*(D+2) < Q.card) : Binary Q N 3 d := by
  have pow : ∀ j : ℕ, 2*j < 4^j := by
    intro j
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ]; omega
  have hex := lt_of_lt_of_le (pow d) hm
  have hq : Q.Nonempty := card_pos.mp (by omega)
  let a := Q.min' hq
  let b := Q.max' hq
  have ha : a ∈ Q := min'_mem Q hq
  have hb : b ∈ Q := max'_mem Q hq
  have lo : ∀ x ∈ Q, a ≤ x := fun x hx => min'_le Q x hx
  have hi : ∀ x ∈ Q, x ≤ b := fun x hx => le_max' Q x hx
  have ne : a ≠ b := by
    intro he
    have hs : Q ⊆ {a} := fun x hx => mem_singleton.mpr
      (le_antisymm ((hi x hx).trans he.ge) (lo x hx))
    have hc := card_le_card hs
    rw [card_singleton] at hc
    omega
  have hh : 11 ≤ Q.card := by
    have h16 : 4^2 ≤ 4^d := Nat.pow_le_pow_right (by decide) hd
    omega
  obtain ⟨S,sub,hc,hf,omitPair⟩ := avoid_edge (augmented_ok ins hh) hw (by omega) (by omega) ha ne
  refine ⟨S,sub,by omega,?_,four_pairs ins lo hi ha hb sub omitPair ?_⟩
  · exact fun x hx y hy e => hf x hx y hy (mem_union_left _ e)
  · intro x hx y hy ne
    by_contra! bad
    exact ne.symm (hf x hx y hy (mem_union_right _ (mem_filter.mpr ⟨sub hy,Or.inl bad⟩)))

theorem four_upper :
    ∃ K d₀ : ℕ, 1 ≤ K ∧
    ∀ (Q : Finset ℝ) (N : ℝ → Finset ℝ) (D d : ℕ), Instance Q N D → d₀ ≤ d →
    K*4^d ≤ Q.card → (d-1)*(D+2) < Q.card → Goal Q N 3 d := by
  obtain ⟨K,t,hK,h⟩ := fullReduction (B:=3) (by decide) 0
  refine ⟨K,max t 2,hK,?_⟩
  intro Q N D d ins hd hm hw
  have hm' : 4^d ≤ Q.card := (Nat.le_mul_of_pos_left _ hK).trans hm
  have hle : (d-1)*D ≤ Q.card := by rw [Nat.mul_add] at hw; omega
  exact (h Q N D d ins ((le_max_left _ _).trans hd) hm
    (by simpa using Nat.mul_le_mul_left (d^2) hle)).mpr
      (four_binary ins ((le_max_right _ _).trans hd) hm' hw)
theorem four_even_exact :
    ∃ K d₀ : ℕ, 1 ≤ K ∧ ∀ d t : ℕ, d₀ ≤ d → K*4^d ≤ (d-1)*(2*t+2)+1 →
      ∀ m : ℕ, Threshold 3 d (2*t) m ↔ (d-1)*(2*t+2) < m := by
  obtain ⟨K,n,hK,h⟩ := four_upper
  refine ⟨K,max n 2,hK,?_⟩
  intro d t hd he m
  constructor
  · intro ht
    have e : d-1+1 = d := by omega
    exact Ratio.ratio_lower (t:=t) (B:=3) (by omega) (by decide) (by rw [e];exact ht)
  · intro lt Q N ins hm
    exact h Q N (2*t) d ins ((le_max_left _ _).trans hd) (by omega) (by omega)
#print axioms four_upper
#print axioms four_even_exact
end
end GN53.Full
