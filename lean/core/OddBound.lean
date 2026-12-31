import OddPick
namespace GN53.Full.Ratio
open Finset
noncomputable section
set_option maxHeartbeats 2600000

lemma no_double {B : ℕ} (hB : 3 ≤ B) {x y : ℝ} (ne : x ≠ y)
    (rel : 2*x = y) : ¬ Sep B {x,y} := by
  intro h
  let c := fun z : ℝ => if z=x then (2:ℤ) else -1
  have b : ∀ z ∈ ({x,y} : Finset ℝ), |c z| ≤ (B:ℤ) := by
    intro z _
    unfold c
    split <;> norm_num <;> omega
  have w := h c b ⟨x,by simp,by simp [c]⟩
  rw [sum_insert (by simp [ne]),sum_singleton] at w
  norm_num [c,ne.symm,rel] at w

theorem odd_blocks (r t : ℕ) (hr : 0 < r) :
    ∃ (Q : Finset ℝ) (N : ℝ → Finset ℝ), Instance Q N (2*t+1) ∧
    Q.card = r*(2*t+2)+1 ∧ ∀ B : ℕ, 3 ≤ B → ¬ Goal Q N B (r+1) := by
  let : NeZero r := ⟨hr.ne'⟩
  let P := (univ : Finset (Idx r t)).image pt
  let key : ℝ → Idx r t := Function.invFun pt
  have left : ∀ i : Idx r t, key (pt i) = i := Function.leftInverse_invFun pt_inj
  have right : ∀ x ∈ P, pt (key x) = x := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [left]
  let row := fun i : Idx r t =>
    (univ : Finset (Fin (t+1) × Bool)).image (fun j => (i.1,j))
  have row_mem (i j : Idx r t) : j ∈ row i ↔ j.1 = i.1 := by
    simp [row,Prod.ext_iff,eq_comm]
  let N := fun x : ℝ => ((row (key x)).erase (mate (key x))).image pt
  have edge (i j : Idx r t) : pt j ∈ N (pt i) ↔ j ≠ mate i ∧ j.1 = i.1 := by
    unfold N
    rw [left]
    constructor
    · intro h
      obtain ⟨u,hu,e⟩ := mem_image.mp h
      rw [← pt_inj e,← row_mem]
      exact mem_erase.mp hu
    · rintro ⟨hne,he⟩
      exact mem_image_of_mem pt (mem_erase.mpr ⟨hne,(row_mem _ _).mpr he⟩)
  have ins : Instance P N (2*t) := by
    constructor
    · refine ⟨8*(size r t:ℝ),?_,?_⟩
      · have hp : 1 ≤ (size r t:ℝ) := by
          exact_mod_cast (show 1 ≤ size r t by unfold size; exact Nat.mul_pos hr (by omega))
        linarith
      · intro x hx
        obtain ⟨i,_,rfl⟩ := mem_image.mp hx
        exact pt_band i
    · intro x hx y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      exact pt_gap i j
    · intro x _
      apply card_image_le.trans
      have hmem : mate (key x) ∈ row (key x) := (row_mem _ _).mpr rfl
      rw [card_erase_of_mem hmem]
      have hu : (row (key x)).card ≤ (t+1)*2 := by
        unfold row
        apply card_image_le.trans
        simp
      omega
    · intro x _
      exact image_mono pt (subset_univ _)
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact (edge i i).mpr ⟨(mate_ne i).symm,rfl⟩
    · intro x hx y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      rw [edge,edge]
      rintro ⟨hne,eq⟩
      refine ⟨?_,eq.symm⟩
      intro e
      apply hne
      rw [e]
      simp [mate]
  let u : Idx r t := (0,0,false)
  let X : ℝ := 8*(size r t:ℝ)
  let Y := 2*X
  have hp : 1 ≤ (size r t:ℝ) := by
    exact_mod_cast (show 1 ≤ size r t by unfold size; exact Nat.mul_pos hr (by omega))
  have hu : pt u = X := by
    simp [X,pt,val,num,u]
    ring
  have huP : X ∈ P := hu ▸ (show pt u ∈ P from mem_image_of_mem _ (mem_univ _))
  have hX : 2 ≤ X := by unfold X; linarith
  have limit : ∀ x ∈ P, X ≤ x ∧ x+1 ≤ Y := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    refine ⟨(pt_band i).1,?_⟩
    have ht := num_lt i
    unfold Y X pt
    exact_mod_cast (show val i+1 ≤ 2*(8*size r t) by unfold val;split <;> omega)
  have hY : Y ∉ P := fun h => by linarith [(limit Y h).2]
  let L := ((row u).erase u).image pt
  have Lsub : L ⊆ P := image_mono pt (subset_univ _)
  have Lcap : L.card ≤ 2*t+1 := by
    apply card_image_le.trans
    rw [card_erase_of_mem ((row_mem u u).mpr rfl)]
    have he : (row u).card ≤ (t+1)*2 := by
      unfold row
      apply card_image_le.trans
      simp
    omega
  let Q := insert Y P
  let A := fun x => if x=Y then insert Y L else if x ∈ L then insert Y (N x) else N x
  have notY (x) (hx : x ∈ P) : x ≠ Y := by rintro rfl; contradiction
  have Aold (x) (hx : x ∈ P) : A x = if x ∈ L then insert Y (N x) else N x := by
    simp only [A,ite_eq_right (notY x hx)]
  have AY : A Y = insert Y L := by simp [A]
  have old (x) (hx : x ∈ P) : N x ⊆ A x := by
    rw [Aold x hx]; split
    · exact subset_insert _ _
    · exact Subset.rfl
  have adj (x) (hx : x ∈ P) : Y ∈ A x ↔ x ∈ L := by
    have hn : Y ∉ N x := fun h => hY (ins.inside x hx h)
    rw [Aold x hx];split
    · rename_i hh; simp [hh]
    · rename_i hh; simp [hh,hn]
  have sub : P ⊆ Q := subset_insert _ _
  have fresh : Instance Q A (2*t+1) := by
    constructor
    · refine ⟨X,hX,?_⟩
      intro x hx
      rcases mem_insert.mp hx with e|e
      · rw [e];unfold Y;constructor <;> linarith
      · obtain ⟨h1,h2⟩ := limit x e
        exact ⟨h1,le_trans (by linarith : x ≤ Y) le_rfl⟩
    · intro x hx y hy ne
      rcases mem_insert.mp hx with e|e
      · rw [e] at ne ⊢
        have h := (limit y ((mem_insert.mp hy).resolve_left (Ne.symm ne))).2
        linarith [le_abs_self (Y-y)]
      rcases mem_insert.mp hy with h|h
      · rw [h];linarith [neg_le_abs (x-Y),(limit x e).2]
      exact ins.dist x e y h ne
    · intro x hx
      rcases mem_insert.mp hx with e|e
      · rw [e,AY]
        exact (card_insert_le _ _).trans (Nat.add_le_add_right Lcap _)
      rw [Aold x e]
      have hn := ins.cap x e
      split
      · exact (card_insert_le _ _).trans (Nat.add_le_add_right hn _)
      · omega
    · intro x hx
      rcases mem_insert.mp hx with e|e
      · rw [e,AY];exact insert_subset (mem_insert_self _ _) (Lsub.trans sub)
      rw [Aold x e]
      split
      · exact insert_subset (mem_insert_self _ _) ((ins.inside x e).trans sub)
      · exact (ins.inside x e).trans sub
    · intro x hx
      rcases mem_insert.mp hx with e|e
      · rw [e,AY];simp
      exact old x e (ins.self x e)
    · intro x hx y hy h
      rcases mem_insert.mp hx with e|e <;> rcases mem_insert.mp hy with f|f
      · rw [e,f,AY];simp
      · rw [e] at h ⊢
        rw [AY]; exact mem_insert_of_mem ((adj y f).mp h)
      · rw [f,AY] at h
        rw [f];exact (adj x e).mpr ((mem_insert.mp h).resolve_left (notY x e))
      · apply old x e
        apply ins.sym x e y f
        rw [Aold y f] at h
        split at h
        · exact (mem_insert.mp h).resolve_left (notY x e)
        · exact h
  refine ⟨Q,A,fresh,?_,?_⟩
  · unfold Q
    rw [card_insert_of_notMem hY]
    unfold P
    rw [card_image_of_injective _ pt_inj]
    simp only [card_univ,Idx,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    ring
  · rintro B hb ⟨s,hs,hc,hf,sp⟩
    let tag := fun x => if x = Y then u.1 else (key x).1
    have missed (x) (hx : x ∈ P) (hxs : x ∈ s) (hys : Y ∈ s) (e : (key x).1 = u.1) : False := by
      by_cases eq : key x = u
      · have ex : x = X := (right x hx).symm.trans ((congrArg pt eq).trans hu)
        exact no_double hb (notY x hx) (by rw [ex])
          (hereditary sp (insert_subset hxs (singleton_subset_iff.mpr hys)))
      · have hL : x ∈ L := mem_image.mpr ⟨key x,mem_erase.mpr ⟨eq,(row_mem _ _).mpr e⟩,right x hx⟩
        exact (notY x hx) (hf Y hys x hxs (by rw [AY];exact mem_insert_of_mem hL))
    have inj : Set.InjOn tag (s : Set ℝ) := by
      intro x hx y hy eq
      rcases mem_insert.mp (hs hx) with ex|ex <;> rcases mem_insert.mp (hs hy) with ey|ey
      · exact ex.trans ey.symm
      · rw [ex] at hx
        simp only [tag,ex,ite_true,ite_eq_right (notY y ey)] at eq
        exact (missed y ey hy hx eq.symm).elim
      · rw [ey] at hy
        simp only [tag,ey,ite_true,ite_eq_right (notY x ex)] at eq
        exact (missed x ex hx hy eq).elim
      · simp only [tag,ite_eq_right (notY x ex),ite_eq_right (notY y ey)] at eq
        have piece : Sep B {x,y} := hereditary sp (insert_subset hx (singleton_subset_iff.mpr hy))
        by_cases em : key y = mate (key x)
        · have ey' : pt (mate (key x)) = y := by rw [← em,right y ey]
          have hm := bad_mate hb (key x)
          rw [ey',right x ex] at hm
          exact (hm piece).elim
        · have ad := (edge (key x) (key y)).mpr ⟨em,eq.symm⟩
          rw [right x ex,right y ey] at ad
          exact (hf x hx y hy (old x ex ad)).symm
    have count := card_le_univ (s.image tag)
    rw [card_image_iff.mpr inj,hc,Fintype.card_fin] at count
    omega

end
end GN53.Full.Ratio
namespace GN53.Full
theorem four_odd_exact :
    ∃ K d₀ : ℕ, 1 ≤ K ∧ ∀ d t : ℕ, d₀ ≤ d → K*4^d ≤ (d-1)*(2*t+2)+2 →
      ∀ m : ℕ, Threshold 3 d (2*t+1) m ↔ (d-1)*(2*t+2)+1 < m := by
  obtain ⟨K,n,hK,h⟩ := four_odd_upper
  refine ⟨K,max n 2,hK,?_⟩
  intro d t hd he m
  constructor
  · intro ht
    obtain ⟨Q,N,ins,card,bad⟩ := Ratio.odd_blocks (d-1) t (by omega)
    rw [show d-1+1 = d by omega] at bad
    by_contra! le
    exact bad 3 (by decide) (ht Q N ins (le.trans card.ge))
  · intro lt Q N ins hm
    exact h Q N (2*t+1) d ins ⟨t,rfl⟩ ((le_max_left _ _).trans hd) (by omega) (lt_of_lt_of_le lt hm)
#print axioms Ratio.odd_blocks
#print axioms four_odd_exact
end GN53.Full
