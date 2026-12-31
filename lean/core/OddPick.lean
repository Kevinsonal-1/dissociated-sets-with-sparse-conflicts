import Four
open Finset
namespace GN53.Full
noncomputable section
set_option maxHeartbeats 2100000
variable {Q : Finset ℝ} {N : ℝ → Finset ℝ} {D : ℕ}

lemma match_even (ins : Instance Q N D) (hm : 11 ≤ Q.card) (S : Finset ℝ)
    (hs : S ⊆ Q) (full : ∀ x ∈ S, ∃ y ∈ S, y ∈ ratioSet Q x) :
    ∃ k : ℕ, S.card = 2*k := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases he : S = ∅
    · exact ⟨0,by simp [he]⟩
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr he
    obtain ⟨y,hy,hxy⟩ := full x hx
    have hyx : x ∈ ratioSet Q y := mem_filter.mpr ⟨hs hx,(mem_filter.mp hxy).2.symm⟩
    have ne : x ≠ y := by
      obtain ⟨X,hX,band⟩ := ins.band
      intro e
      have h := (mem_filter.mp hxy).2
      simp only [e,or_self,abs_lt] at h
      linarith [(band y (hs hy)).1]
    let T := (S.erase x).erase y
    have ts : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
    have sz : T.card = S.card-1-1 := by
      unfold T
      rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hy⟩),card_erase_of_mem hx]
    have htwo : 2 ≤ S.card := by
      have hh := card_le_card (insert_subset hx (singleton_subset_iff.mpr hy))
      rwa [card_pair ne] at hh
    have st : T ⊂ S := ⟨ts,fun h => by have := card_le_card h;omega⟩
    obtain ⟨k,hk⟩ := ih T st (ts.trans hs) (by
      intro z hz
      obtain ⟨nzy,hz'⟩ := mem_erase.mp hz
      obtain ⟨nzx,hzs⟩ := mem_erase.mp hz'
      obtain ⟨w,hw,hwz⟩ := full z hzs
      have hzw : z ∈ ratioSet Q w := mem_filter.mpr ⟨hs hzs,(mem_filter.mp hwz).2.symm⟩
      refine ⟨w,mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,hw⟩⟩,hwz⟩
      · intro e
        rw [e] at hzw
        exact nzx (card_le_one.mp (match_ratio ins hm y) z hzw x hyx)
      · intro e
        rw [e] at hzw
        exact nzy (card_le_one.mp (match_ratio ins hm x) z hzw y hxy))
    exact ⟨k+1,by omega⟩

lemma odd_pick (ins : Instance Q N D) (hm : 11 ≤ Q.card) (t : ℕ) (ht : D = 2*t+1)
    (d : ℕ) (S : Finset ℝ) (hs : S ⊆ Q) (hw : d = 0 ∨ (d-1)*(D+1) < S.card) :
    ∃ T ⊆ S, T.card = d ∧ Free (augmented Q N) T := by
  induction d generalizing S with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp [Free]⟩
  | succ d ih =>
    have size : d*(D+1) < S.card := by simpa using hw
    have ex : ∃ x ∈ S, d = 0 ∨ (d-1)*(D+1) < (S \ augmented Q N x).card := by
      obtain ⟨x,hx⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt size)
      cases d with
      | zero => exact ⟨x,hx,Or.inl rfl⟩
      | succ j =>
        rw [Nat.succ_mul] at size
        simp only [Nat.add_sub_cancel]
        by_cases full : ∀ a ∈ S, ∃ y ∈ S, y ∈ ratioSet Q a
        · obtain ⟨k,hk⟩ := match_even ins hm S hs full
          have eq : j*(D+1) = 2*(j*(t+1)) := by rw [ht];ring
          have he := (augmented_ok ins hm).cap x (hs hx)
          have hh := card_le_card_sdiff_add_card (s:=S) (t:=augmented Q N x)
          exact ⟨x,hx,Or.inr (by omega)⟩
        · push Not at full
          obtain ⟨a,ha,no⟩ := full
          have sub : S \ N a ⊆ S \ augmented Q N a := by
            intro y hy
            obtain ⟨h1,h2⟩ := mem_sdiff.mp hy
            exact mem_sdiff.mpr ⟨h1,fun e => (mem_union.mp e).elim h2 (no y h1)⟩
          have hh := card_le_card_sdiff_add_card (s:=S) (t:=N a)
          have he := ins.cap a (hs ha)
          exact ⟨a,ha,Or.inr (lt_of_lt_of_le (by omega) (card_le_card sub))⟩
    obtain ⟨x,hx,hg⟩ := ex
    obtain ⟨T,hT,hc,hf⟩ := ih _ (sdiff_subset.trans hs) hg
    have skip : ∀ y ∈ T, y ∉ augmented Q N x := fun y hy => (mem_sdiff.mp (hT hy)).2
    have sub := hT.trans sdiff_subset
    have hi := augmented_ok ins hm
    exact ⟨insert x T,insert_subset hx sub,
      by rw [card_insert_of_notMem (fun h => skip x h (hi.self x (hs hx))),hc],
      push_free hi (hs hx) (sub.trans hs) skip hf⟩

lemma four_odd_binary {Q N D d} (ins : Instance Q N D) (t : ℕ) (ht : D = 2*t+1) (hd : 2 ≤ d)
    (hm : 4^d ≤ Q.card) (hw : (d-1)*(D+1)+1 < Q.card) : Binary Q N 3 d := by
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
  obtain ⟨S,hts,hc,hf⟩ := odd_pick ins hh t ht d (Q.erase a) (erase_subset _ _) (by
    right
    rw [card_erase_of_mem ha]
    omega)
  have sub := hts.trans (erase_subset _ _)
  have omitPair : a ∉ S ∨ b ∉ S := Or.inl (fun h => notMem_erase _ _ (hts h))
  refine ⟨S,sub,by omega,?_,four_pairs ins lo hi ha hb sub omitPair ?_⟩
  · exact fun x hx y hy e => hf x hx y hy (mem_union_left _ e)
  · intro x hx y hy ne
    by_contra! bad
    exact ne.symm (hf x hx y hy (mem_union_right _ (mem_filter.mpr ⟨sub hy,Or.inl bad⟩)))

theorem four_odd_upper :
    ∃ K d₀ : ℕ, 1 ≤ K ∧
    ∀ (Q : Finset ℝ) (N : ℝ → Finset ℝ) (D d : ℕ), Instance Q N D → Odd D → d₀ ≤ d →
    K*4^d ≤ Q.card → (d-1)*(D+1)+1 < Q.card → Goal Q N 3 d := by
  obtain ⟨K,t,hK,h⟩ := fullReduction (B:=3) (by decide) 0
  refine ⟨K,max t 2,hK,?_⟩
  intro Q N D d ins ho hd hm hw
  obtain ⟨j,hj⟩ := ho
  have hm' : 4^d ≤ Q.card := (Nat.le_mul_of_pos_left _ hK).trans hm
  have hle : (d-1)*D ≤ Q.card := by rw [Nat.mul_add] at hw; omega
  exact (h Q N D d ins ((le_max_left _ _).trans hd) hm
    (by simpa using Nat.mul_le_mul_left (d^2) hle)).mpr
      (four_odd_binary ins j hj ((le_max_right _ _).trans hd) hm' hw)

#print axioms odd_pick
#print axioms four_odd_upper
end
end GN53.Full
