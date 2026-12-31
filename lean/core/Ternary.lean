import FreePick
import ThreePair
open Finset
namespace GN53.Full
noncomputable section
set_option maxHeartbeats 1700000

lemma ternary_binary {Q N D d} (ins : Instance Q N D) (hd : 2 ≤ d)
    (hm : 3^d ≤ Q.card) (hw : (d-1)*(D+1) < Q.card) : Binary Q N 2 d := by
  have pow : ∀ j : ℕ, 2*j < 3^j := by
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
  obtain ⟨S,sub,hc,hf,omitPair⟩ := avoid_edge ins hw (by omega) (by omega) ha ne
  exact ⟨S,sub,by omega,hf,ternary_pairs ins lo hi ha hb sub omitPair⟩

theorem ternary :
    ∃ K d₀ : ℕ, 1 ≤ K ∧
    ∀ (Q : Finset ℝ) (N : ℝ → Finset ℝ) (D d : ℕ), Instance Q N D → d₀ ≤ d →
    K*3^d ≤ Q.card → (d-1)*(D+1) < Q.card → Goal Q N 2 d := by
  obtain ⟨K,t,hK,h⟩ := fullReduction (B:=2) (by decide) 0
  refine ⟨K,max t 2,hK,?_⟩
  intro Q N D d ins hd hm hw
  have hm' : 3^d ≤ Q.card := (Nat.le_mul_of_pos_left _ hK).trans hm
  have hle : (d-1)*D ≤ Q.card := by rw [Nat.mul_add,Nat.mul_one] at hw; omega
  exact (h Q N D d ins ((le_max_left _ _).trans hd) hm
    (by simpa using Nat.mul_le_mul_left (d^2) hle)).mpr
      (ternary_binary ins ((le_max_right _ _).trans hd) hm' hw)
#print axioms ternary
end
end GN53.Full
