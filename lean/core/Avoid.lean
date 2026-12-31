import Mathlib
open Finset
namespace GN53.Full
noncomputable section
open scoped Classical
def Sep (B : ℕ) (E : Finset ℝ) : Prop :=
  ∀ c : ℝ → ℤ, (∀ x ∈ E, |c x| ≤ (B : ℤ)) → (∃ x ∈ E, c x ≠ 0) →
    1 ≤ |∑ x ∈ E, (c x : ℝ)*x|

def spaced (Q : Finset ℝ) := ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → 1 ≤ |x-y|

lemma near_card {Q : Finset ℝ} (hq : spaced Q) (s : ℝ) {a : ℤ} (ha : a ≠ 0) :
    (Q.filter fun x => |(a : ℝ)*x + s| < 1).card ≤ 2 := by
  let T := Q.filter fun x => |(a : ℝ)*x+s| < 1
  let f := fun x : ℝ => decide (0 ≤ (a:ℝ)*x+s)
  have hi : Set.InjOn f T := by
    intro x hx y hy he
    obtain ⟨hxq,hx'⟩ := mem_filter.mp hx
    obtain ⟨hyq,hy'⟩ := mem_filter.mp hy
    by_contra h
    have hz : (1:ℝ) ≤ |(a:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |a| by have := abs_pos.mpr ha; omega)
    have hl := one_le_mul_of_one_le_of_one_le hz (hq x hxq y hyq h)
    rw [← abs_mul,mul_sub] at hl
    have hs : (0 ≤ (a:ℝ)*x+s) ↔ (0 ≤ (a:ℝ)*y+s) := by simpa [f] using he
    have := abs_lt.mp hx'
    have hyh := abs_lt.mp hy'
    apply (not_lt.mpr hl)
    rw [abs_lt]
    by_cases hv : 0 ≤ (a:ℝ)*x+s
    · have := hs.mp hv; constructor <;> linarith
    · have := mt hs.mpr hv; constructor <;> linarith
  have ht := card_le_univ (T.image f)
  rw [card_image_of_injOn hi] at ht
  simpa using ht

lemma offsets (B : ℕ) (E : Finset ℝ) :
    ∃ P : Finset ℝ, P.card ≤ (2*B+1)^E.card ∧
      ∀ c : ℝ → ℤ, (∀ x ∈ E, |c x| ≤ (B:ℤ)) → ∑ x ∈ E, (c x:ℝ)*x ∈ P := by
  induction E using Finset.induction_on with
  | empty => exact ⟨{0},by simp,by simp⟩
  | @insert x E hx ih =>
    obtain ⟨P,hp,hs⟩ := ih
    let Z := Icc (-(B:ℤ)) (B:ℤ)
    have hz : Z.card = 2*B+1 := by unfold Z; rw [Int.card_Icc]; omega
    refine ⟨(P ×ˢ Z).image (fun t => (t.2:ℝ)*x+t.1),card_image_le.trans ?_,?_⟩
    · rw [card_product,hz,card_insert_of_notMem hx,pow_succ]
      exact Nat.mul_le_mul_right _ hp
    · intro c hc
      rw [sum_insert hx]
      refine mem_image.mpr ⟨(∑ y ∈ E,(c y:ℝ)*y,c x),mem_product.mpr ⟨hs c
        (fun y hy => hc y (mem_insert_of_mem hy)),?_⟩,rfl⟩
      exact mem_Icc.mpr (abs_le.mp (hc x (mem_insert_self _ _)))

def toll (B f : ℕ) := f + (2*B+1)^f * (2*B+1) * 2

theorem avoid {Q E : Finset ℝ} {B f : ℕ} (hq : spaced Q) (he : Sep B E)
    (hf : E.card ≤ f) :
    ∃ bad : Finset ℝ, bad.card ≤ toll B f ∧
      ∀ x ∈ Q, x ∉ bad → x ∉ E ∧ Sep B (insert x E) := by
  obtain ⟨P,hp,hs⟩ := offsets B E
  let Z := (Icc (-(B:ℤ)) (B:ℤ)).erase 0
  let W := P ×ˢ Z
  let T := fun t : ℝ × ℤ => Q.filter fun x => |(t.2:ℝ)*x+t.1| < 1
  have hw : W.card ≤ (2*B+1)^f * (2*B+1) := by
    unfold W
    rw [card_product]
    refine Nat.mul_le_mul (hp.trans (Nat.pow_le_pow_right (by omega) hf)) ?_
    unfold Z
    exact (card_erase_le).trans (by rw [Int.card_Icc]; omega)
  refine ⟨E ∪ W.biUnion T, (card_union_le _ _).trans (Nat.add_le_add hf ?_),?_⟩
  · refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => 2) ?_).trans ?_)
    · intro t ht
      exact near_card hq t.1 (mem_erase.mp (mem_product.mp ht).2).1
    · simpa using Nat.mul_le_mul_right 2 hw
  intro x hx hbad
  simp only [mem_union,not_or] at hbad
  refine ⟨hbad.1,?_⟩
  intro c hc hn
  have hc' := fun y hy => hc y (mem_insert_of_mem hy : y ∈ insert x E)
  rw [sum_insert hbad.1]
  by_cases hz : c x = 0
  · simp only [hz,Int.cast_zero,zero_mul,zero_add]
    apply he c hc'
    obtain ⟨y,hy,hn⟩ := hn
    exact ⟨y,(mem_insert.mp hy).resolve_left (fun h => hn (h ▸ hz)),hn⟩
  by_contra! h
  apply hbad.2
  exact mem_biUnion.mpr ⟨(∑ y ∈ E,(c y:ℝ)*y,c x),mem_product.mpr
    ⟨hs c hc',mem_erase.mpr ⟨hz,mem_Icc.mpr (abs_le.mp (hc x (mem_insert_self _ _)))⟩⟩,
    mem_filter.mpr ⟨hx,h⟩⟩

#print axioms avoid
end
end GN53.Full
