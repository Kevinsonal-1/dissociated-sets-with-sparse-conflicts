import Linear
open Finset
namespace GN53.Full
noncomputable section
set_option maxHeartbeats 1700000
variable {Q : Finset ℝ} {N : ℝ → Finset ℝ} {D : ℕ}

lemma push_free (ins : Instance Q N D) {S : Finset ℝ} {x : ℝ}
    (hx : x ∈ Q) (hs : S ⊆ Q) (skip : ∀ y ∈ S, y ∉ N x) (f : Free N S) :
    Free N (insert x S) := by
  intro a ha b hb e
  rcases mem_insert.mp ha with rfl|haS <;> rcases mem_insert.mp hb with rfl|hb
  · rfl
  · exact (skip b hb e).elim
  · exact (skip a haS (ins.sym _ hx _ (hs haS) e)).elim
  · exact f a haS b hb e

lemma greedy_free (ins : Instance Q N D) (d : ℕ) (S : Finset ℝ)
    (hs : S ⊆ Q) (hm : d = 0 ∨ (d-1)*(D+1) < S.card) :
    ∃ T ⊆ S, T.card = d ∧ Free N T := by
  induction d generalizing S with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp [Free]⟩
  | succ d ih =>
    have hw : d*(D+1) < S.card := by simpa using hm
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt hw)
    have hq := hs hx
    obtain ⟨T,ht,hc,hf⟩ := ih (S \ N x) (sdiff_subset.trans hs) (by
      cases d with
      | zero => exact Or.inl rfl
      | succ j =>
        right
        rw [Nat.succ_mul] at hw
        simp only [Nat.add_sub_cancel]
        have h := card_le_card_sdiff_add_card (s := S) (t := N x)
        have he := ins.cap x hq
        omega)
    have skip : ∀ y ∈ T, y ∉ N x := fun y hy => (mem_sdiff.mp (ht hy)).2
    have sub := ht.trans sdiff_subset
    exact ⟨insert x T,insert_subset hx sub,
      by rw [card_insert_of_notMem (fun h => skip x h (ins.self x hq)),hc],
      push_free ins hq (sub.trans hs) skip hf⟩

lemma avoid_edge (ins : Instance Q N D) {d : ℕ} (hw : d*(D+1) < Q.card)
    (hd : d ≠ 0) (hex : 2*d < Q.card) {a b : ℝ} (ha : a ∈ Q) (hab : a ≠ b) :
    ∃ S ⊆ Q, S.card = d+1 ∧ Free N S ∧ (a ∉ S ∨ b ∉ S) := by
  by_cases h : ∃ x ∈ Q, x ≠ a ∧ x ∈ N a
  · obtain ⟨x,hx,ne,hn⟩ := h
    have aa := ins.sym x hx a ha hn
    obtain ⟨T,ht,hc,hf⟩ := greedy_free ins d (Q \ N x) sdiff_subset (by
      right
      have h := card_le_card_sdiff_add_card (s := Q) (t := N x)
      have he := ins.cap x hx
      have heq : d*(D+1) = (d-1)*(D+1)+(D+1) := by
        rw [← Nat.succ_mul, show (d-1).succ = d by omega]
      omega)
    have skip : ∀ y ∈ T, y ∉ N x := fun y hy => (mem_sdiff.mp (ht hy)).2
    have sub := ht.trans sdiff_subset
    refine ⟨insert x T,insert_subset hx sub,?_,push_free ins hx sub skip hf,Or.inl ?_⟩
    · rw [card_insert_of_notMem (fun h => skip x h (ins.self x hx)),hc]
    · simp [Ne.symm ne,show a ∉ T from fun h => skip a h aa]
  · have heq : d*(D+1) = (d-1)*(D+1)+(D+1) := by
      rw [← Nat.succ_mul, show (d-1).succ = d by omega]
    obtain ⟨T,ht,hc,hf⟩ := greedy_free ins d (Q \ {a,b}) sdiff_subset (by
      right
      have hl := card_le_card_sdiff_add_card (s := Q) (t := ({a,b} : Finset ℝ))
      rw [card_pair hab] at hl
      by_cases hz : D = 0
      · subst D; simp only [zero_add,mul_one] at *; omega
      · omega)
    have sub := ht.trans sdiff_subset
    have dis : ∀ y ∈ T, y ≠ a ∧ y ≠ b := by
      intro y hy
      simpa using (mem_sdiff.mp (ht hy)).2
    have skip : ∀ y ∈ T, y ∉ N a :=
      fun y hy e => h ⟨y,sub hy,(dis y hy).1,e⟩
    refine ⟨insert a T,insert_subset ha sub,?_,push_free ins ha sub skip hf,Or.inr ?_⟩
    · rw [card_insert_of_notMem (fun h => (dis a h).1 rfl),hc]
    · simp [Ne.symm hab,show b ∉ T from fun hb => (dis b hb).2 rfl]
#print axioms avoid_edge
end
end GN53.Full
