import RatioBlock
namespace GN53.Full.Ratio
open Finset
noncomputable section
set_option maxHeartbeats 2200000

theorem ratio_blocks (r t : ℕ) (hr : 0 < r) :
    ∃ (Q : Finset ℝ) (N : ℝ → Finset ℝ), Instance Q N (2*t) ∧
    Q.card = r*(2*t+2) ∧ ∀ B : ℕ, 3 ≤ B → ¬ Goal Q N B (r+1) := by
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
  refine ⟨P,N,ins,?_,?_⟩
  · unfold P
    rw [card_image_of_injective _ pt_inj]
    simp only [card_univ,Idx,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    ring
  · rintro B hb ⟨s,hs,hc,hf,hp⟩
    let tag := fun x => (key x).1
    have inj : Set.InjOn tag (s : Set ℝ) := by
      intro x hx y hy eq
      have piece : Sep B {x,y} := hereditary hp (insert_subset hx (singleton_subset_iff.mpr hy))
      by_cases em : key y = mate (key x)
      · have ey : pt (mate (key x)) = y := by rw [← em,right y (hs hy)]
        have hm := bad_mate hb (key x)
        rw [ey,right x (hs hx)] at hm
        exact (hm piece).elim
      · have adj := (edge (key x) (key y)).mpr ⟨em,eq.symm⟩
        rw [right x (hs hx),right y (hs hy)] at adj
        exact (hf x hx y hy adj).symm
    have count := card_le_univ (s.image tag)
    rw [card_image_iff.mpr inj,hc,Fintype.card_fin] at count
    omega

theorem ratio_lower {r t B m : ℕ} (hr : 0 < r) (hb : 3 ≤ B)
    (h : Threshold B (r+1) (2*t) m) : r*(2*t+2) < m := by
  obtain ⟨P,N,ins,card,bad⟩ := ratio_blocks r t hr
  by_contra! le
  exact bad B hb (h P N ins (le.trans card.ge))
#print axioms ratio_lower
end
end GN53.Full.Ratio
