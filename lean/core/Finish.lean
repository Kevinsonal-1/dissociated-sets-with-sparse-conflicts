import Reduction
import Frame
import Chooser
namespace GN53.Full
noncomputable section
open Finset Pick Pick.Sharp
open scoped Classical
set_option maxHeartbeats 1600000

def Contains (B : ℕ) (E P : Finset ℝ) :=
  ∀ c : ℝ → ℤ, (∀ x ∈ E, |c x| ≤ (B:ℤ)) → ∑ x ∈ E, (c x:ℝ)*x ∈ P

lemma Frame.extendSep {B d : ℕ} {P E : Finset ℝ} {A : ℕ → Finset ℝ}
    (f : Frame B d P A) (hB : 1 ≤ B) (he : Sep B E) (hp : Contains B E P)
    {x : ℕ → ℝ} (hx : ∀ i < d, x i ∈ A i)
    (hd : Disjoint E ((range d).image x)) :
    Sep B (E ∪ (range d).image x) := by
  intro c hc hn
  rw [sum_union hd, sum_image (f.inj hB hx)]
  have hc' : ∀ y ∈ E, |c y| ≤ (B:ℤ) := fun y hy => hc y (mem_union_left _ hy)
  have hcx : ∀ i < d, |(c ∘ x) i| ≤ (B:ℤ) := fun i hi =>
    hc (x i) (mem_union_right _ (mem_image_of_mem _ (mem_range.mpr hi)))
  by_contra! h
  have hz := f.noCancel hx hcx (hp c hc') h
  have hn' : ∃ y ∈ E, c y ≠ 0 := by
    obtain ⟨y,hy,hne⟩ := hn
    rcases mem_union.mp hy with hye | hyt
    · exact ⟨y,hye,hne⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hyt
    exact (hne (hz i (mem_range.mp hi))).elim
  have eq : ∑ i ∈ range d,(c (x i):ℝ)*x i = 0 := sum_eq_zero fun i hi => by
    have hh : c (x i) = 0 := hz i (mem_range.mp hi)
    rw [hh,Int.cast_zero,zero_mul]
  rw [eq,add_zero] at h
  exact h.not_ge (he c hc' hn')

def Adj (N : ℝ → Finset ℝ) (x y : ℝ) := y ∈ N x

structure Pools (B t : ℕ) (N : ℝ → Finset ℝ) (R P : Finset ℝ) where
  A : ℕ → Finset ℝ
  μ : ℕ → ℝ
  L : ℕ
  rate : ℝ
  frame : Frame B t P A
  sub : ∀ i < t, A i ⊆ R
  cut : L ≤ t
  pos : ∀ i < t, 0 < μ i
  sizes : ∀ i < t, μ i / 4 < (viable rate (Adj N) A μ L t i).card
  room : ∀ j < t, L ≤ j → (j:ℝ) * (rate * μ j) < (viable rate (Adj N) A μ L t j).card
  edges : (∑ j ∈ range L, ∑ i ∈ range j,
      16 * Pick.count (Adj N) (A i) (A j) / (μ i * μ j)) < 1

theorem finish {Q N D} (ins : Instance Q N D) {B t : ℕ} (hB : 1 ≤ B)
    {E P : Finset ℝ} (hE : E ⊆ Q) (hf : Free N E) (hs : Sep B E)
    (hp : Contains B E P) (w : Pools B t N (Q \ cover N E) P) :
    ∃ s ⊆ Q, E ⊆ s ∧ s.card = t+E.card ∧ Free N s ∧ Sep B s := by
  obtain ⟨x,hx,hfree⟩ := prune_greedy w.rate (Adj N) w.A w.μ w.cut w.pos
    w.sizes w.room w.edges
  let T := (range t).image x
  have st : T ⊆ Q \ cover N E := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact w.sub i (mem_range.mp hi) (hx i (mem_range.mp hi))
  have dis : ∀ y ∈ E, ∀ z ∈ T, z ∉ N y :=
    fun y hy z hz hn => (mem_sdiff.mp (st hz)).2 (mem_biUnion.mpr ⟨y,hy,hn⟩)
  have hd : Disjoint E T := disjoint_left.mpr fun y hy hz =>
    dis y hy y hz (ins.self y (hE hy))
  have ht : T ⊆ Q := st.trans sdiff_subset
  refine ⟨E ∪ T,union_subset hE ht,subset_union_left,?_,?_,
    w.frame.extendSep hB hs hp hx hd⟩
  · rw [card_union_of_disjoint hd,show T.card=t by
          unfold T;rw [card_image_of_injOn (w.frame.inj hB hx),card_range],add_comm]
  intro y hy z hz hn
  rcases mem_union.mp hy with hy|hy <;> rcases mem_union.mp hz with hz|hz
  · exact hf y hy z hz hn
  · exact (dis y hy z hz hn).elim
  · exact (dis z hz y hy (ins.sym z (hE hz) y (ht hy) hn)).elim
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    by_contra h
    exact hfree i (mem_range.mp hi) j (mem_range.mp hj)
      (fun e => h (congrArg x e.symm)) (Ne.symm h) hn

/-- Only a simultaneous distribution and phase construction remains here. -/
def Supply (B : ℕ) := ∀ F : ℕ, ∃ K t₀ : ℕ, 1 ≤ K ∧
  ∀ (Q : Finset ℝ) (N : ℝ → Finset ℝ) (D : ℕ), Instance Q N D →
    ∀ R ⊆ Q, ∀ P : Finset ℝ, P.card ≤ (2*B+1)^F →
    ∀ t ≥ t₀, K*(B+1)^t ≤ R.card → Room t D R.card →
      Nonempty (Pools B t N R P)

theorem expand_of_supply {B} (hB : 1 ≤ B) (h : Supply B) : Expansion B := by
  intro F
  obtain ⟨K,t₀,hK,h⟩ := h F
  refine ⟨K,t₀,hK,?_⟩
  intro Q N D ins E hE hef hf hs t ht hm hr
  obtain ⟨P,hp,hp'⟩ := offsets B E
  obtain ⟨w⟩ := h Q N D ins _ sdiff_subset P (hp.trans
    (Nat.pow_le_pow_right (by omega) hef)) t ht hm hr
  exact finish ins hB hE hf hs hp' w

theorem chain {B} (hB : 1 ≤ B) (C : ℕ) (h : Supply B) : Reduction B C :=
  reduce hB C (expand_of_supply hB h)

#print axioms finish
#print axioms chain
end
end GN53.Full
