import Targets
open Finset
namespace GN53.Full
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000

def rounded (x : ℝ) : ℤ := ⌊x + 1/2⌋
lemma uniqueRound {w : ℤ} {r : ℝ} (h : |(w:ℝ) + r| < 1/2) : w = rounded (-r) := by
  unfold rounded
  symm
  apply Int.floor_eq_iff.mpr
  constructor <;> linarith [(abs_lt.mp h).1,(abs_lt.mp h).2]

structure Marks (B : ℕ) (R : Finset ℝ) where
  u : ℝ
  v : ℝ
  a : ℝ → ℤ
  b : ℝ → ℤ
  pool : ℕ → Finset ℝ
  hu : |u| ≤ 1/4
  hv : |v| ≤ 1/4
  inside : ∀ i, pool i ⊆ R
  ha : ∀ i, ∀ x ∈ pool i, |(a x:ℝ)-u*x| ≤ radius B i
  hb : ∀ i, ∀ x ∈ pool i, |(b x:ℝ)-v*x| ≤ radius B i

namespace Marks
variable {B t : ℕ} {R P : Finset ℝ} (w : Marks B R)
def offset (s : ℝ) := (rounded (-(w.u*s)),rounded (-(w.v*s)))

def bad (η s : ℝ) (ω : ℝ × ℝ) : Prop :=
  w.offset s ≠ (0,0) ∧ ∃ l : ℤ,
    |ω.1*(w.offset s).1+ω.2*(w.offset s).2+l| < η

def raw (ω : ℝ × ℝ) (x : ℝ) : ℝ := ω.1*w.a x + ω.2*w.b x
def hits (t : ℕ) (η : ℝ) (ω : ℝ × ℝ) (i : ℕ) :=
  (w.pool i).filter fun x =>
    B*(∑ j ∈ range i,target B t η j) < Int.fract (w.raw ω x) ∧
    Int.fract (w.raw ω x) ≤ target B t η i

theorem frame (hB : 1 ≤ B) {η : ℝ} (hη : 0 < η) (h1 : η ≤ 1)
    (ω : ℝ × ℝ) (ho : ∀ s ∈ P, ¬ w.bad η s ω) :
    Nonempty (Frame B t P (w.hits t η ω)) := by
  refine ⟨⟨w.u,w.v,ω.1,ω.2,η,radius B,target B t η,w.a,w.b,
    fun x => -⌊w.raw ω x⌋,w.hu,w.hv,h1,radius_sum hB t,target_total hB t hη,
    fun i _ x hx => w.ha i x (mem_filter.mp hx).1,
    fun i _ x hx => w.hb i x (mem_filter.mp hx).1,?_,?_,?_⟩⟩
  · intro i _ x hx
    rw [Int.cast_neg,← sub_eq_add_neg]
    change |Int.fract (w.raw ω x)| ≤ _
    rw [abs_of_nonneg (Int.fract_nonneg _)]
    exact (mem_filter.mp hx).2.2
  · intro i _ x hx
    rw [Int.cast_neg,← sub_eq_add_neg]
    exact (mem_filter.mp hx).2.1
  · intro s hs a b ha hb hn l
    by_contra! h
    have he : w.offset s = (a,b) := Prod.ext (uniqueRound ha).symm (uniqueRound hb).symm
    apply ho s hs
    unfold bad
    rw [he]
    exact ⟨fun e => hn.elim (fun ha => ha (congrArg Prod.fst e)) (fun hb => hb (congrArg Prod.snd e)), l,h⟩

#print axioms frame
end Marks
end
end GN53.Full
