import Benefit
import Avoid
import RowBound
open Finset
namespace GN53.Full
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000

def pairsOK (B : ℕ) (s : Finset ℝ) := ∀ x ∈ s, ∀ y ∈ s, Sep B {x,y}

theorem extract (N : ℝ → Finset ℝ) (s : Finset ℝ) (B c k a L : ℕ)
    (sp : spaced s) (hp : pairsOK B s) (cap : ∀ x ∈ s, (N x).card ≤ c)
    (hk : 0 < k)
    (big : s.card*(s.card*a+toll B (2*k)*(k*a)) +
      toll B (2*k)*(s.card*(k*a)) < L * gain N c s) :
    ∃ E ⊆ s, E.card ≤ 2*k ∧ Sep B E ∧ k*a ≤ L * gain N c E := by
  by_cases hh : ∃ x ∈ s, ∃ y ∈ s, k*a ≤ L * gain N c {x,y}
  · obtain ⟨x,hx,y,hy,h⟩ := hh
    refine ⟨{x,y},insert_subset hx (singleton_subset_iff.mpr hy),?_,hp x hx y hy,h⟩
    have := card_insert_le x ({y} : Finset ℝ)
    rw [card_singleton] at this
    omega
  push Not at hh
  let w := fun x y => L * gain N c {x,y}
  have ht : L * gain N c s ≤ ∑ x ∈ s, ∑ y ∈ s, w x y := by
    simpa only [mul_sum,w] using Nat.mul_le_mul_left L (gain_pairs N c s cap)
  have loop : ∀ j ≤ k, ∃ E ⊆ s, E.card ≤ 2*j ∧ Sep B E ∧ j*a ≤ L * gain N c E := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨∅,empty_subset _,by simp,by simp [Sep],by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨E,hE,hcard,hs,hg⟩ := ih (by omega)
      obtain ⟨bad,hbad,hgood⟩ := avoid sp hs (show E.card ≤ 2*k by omega)
      have more : ∀ x, ∃ t : Finset ℝ, t.card ≤ toll B (2*k) ∧
          (x ∈ s → x ∉ bad → ∀ y ∈ s, y ∉ t → y ∉ insert x E ∧
            Sep B (insert y (insert x E))) := by
        intro x
        by_cases hx : x ∈ s ∧ x ∉ bad
        · have hc := card_insert_le x E
          obtain ⟨t,ht',hz⟩ := avoid sp (hgood x hx.1 hx.2).2
            (show (insert x E).card ≤ 2*k by omega)
          exact ⟨t,ht',fun _ _ => hz⟩
        · exact ⟨∅,by simp,fun ha hb => (hx ⟨ha,hb⟩).elim⟩
      choose t htb htg using more
      obtain ⟨x,hx,hu,y,hy,hv,hw⟩ := grid_hit s w
        (fun x hx y hy => (hh x hx y hy).le) (big.trans_le ht) bad hbad t
        (fun x _ _ => htb x)
      obtain ⟨hn,hnew⟩ := htg x hx hu y hy hv
      have hxe := (hgood x hx hu).1
      have hye : y ∉ E := fun hy' => hn (mem_insert_of_mem hy')
      have hsub : ({x,y} : Finset ℝ) ⊆ s := insert_subset hx (singleton_subset_iff.mpr hy)
      have hadd := gain_add N c (show Disjoint E ({x,y} : Finset ℝ) by
        simp [disjoint_insert_right,hxe,hye])
        (fun z hz => cap z (hE hz)) (fun z hz => cap z (hsub hz))
      have eq : E ∪ {x,y} = insert y (insert x E) := by ext z; simp; tauto
      refine ⟨E ∪ {x,y},union_subset hE hsub,?_,eq.symm ▸ hnew,?_⟩
      · rw [eq]
        have := card_insert_le x E
        have := card_insert_le y (insert x E)
        omega
      · rw [Nat.succ_mul]
        exact (Nat.add_le_add hg hw.le).trans (by rw [← mul_add];exact Nat.mul_le_mul_left L hadd)
  exact loop k le_rfl
#print axioms extract
end
end GN53.Full
