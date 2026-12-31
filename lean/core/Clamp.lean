import SieveUniform
import FreqArc
import Arc
namespace GN53.Full.Clamp
noncomputable section
open Finset Sieve Project
open scoped Classical
set_option maxHeartbeats 2200000

def n (x : ℝ) := ⌊x/8⌋
def offset (x a : ℝ) := x/8+1/2 + a*Int.fract (x/8)
def test (r x u : ℝ) := |(rounded (slope u*x):ℝ) - slope u*x| ≤ r
def window (r w : ℝ) := Freq.arcI (1/2-r) (1/2+r) w
def proxy (x a u : ℝ) := offset x a + u * n x

lemma mult {Y : Finset ℝ} (hs : spaced Y) (k : ℤ) :
    (Y.filter fun y => n y = k).card ≤ 8 := by
  let T := Y.filter fun y => n y = k
  have hx (x : ℝ) (h : x ∈ T) : 0 ≤ x-8*k ∧ x-8*k < 8 := by
    have h' := Int.floor_eq_iff.mp (show ⌊x/8⌋ = k from (mem_filter.mp h).2)
    constructor <;> linarith [h'.1,h'.2]
  refine le_trans (b:=(range 8).card) ?_ (by simp)
  apply card_le_card_of_injOn (fun x : ℝ => ⌊x-8*k⌋₊)
  · intro x h
    exact mem_range.mpr ((Nat.floor_lt (hx x h).1).mpr (by norm_num; exact (hx x h).2))
  intro x h y i eq
  change ⌊x-8*k⌋₊ = ⌊y-8*k⌋₊ at eq
  have h1 := Nat.floor_le (hx x h).1
  have h2 := Nat.lt_floor_add_one (x-8*k)
  rw [eq] at h1 h2
  by_contra ne
  apply (hs x (mem_filter.mp h).1 y (mem_filter.mp i).1 ne).not_gt
  exact abs_lt.mpr ⟨by linarith [Nat.lt_floor_add_one (y-8*k)],by linarith [Nat.floor_le (hx y i).1]⟩

lemma repr_test (r x u : ℝ) :
    test r x u ↔ |Int.fract (slope u*x+1/2)-1/2| ≤ r := by
  rw [test,rounded,Int.fract,← abs_neg ((slope u*x+1/2) - _ - _)]
  ring_nf

lemma close {a u ε : ℝ} (hu : u ∈ Set.Ioc (0:ℝ) 1) (ha : |u-a| < ε) (x : ℝ) :
    |(slope u*x+1/2) - proxy x a u| < ε := by
  rw [show slope u*x+1/2 - proxy x a u = (u-a)*Int.fract (x/8) by
    unfold proxy offset n Sieve.slope Int.fract
    rw [min_eq_left hu.2,max_eq_right hu.1.le]
    ring,abs_mul,abs_of_nonneg (Int.fract_nonneg (x/8))]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Int.fract_lt_one _).le).trans_lt ha

lemma transfer {x y r ε : ℝ} (h : |Int.fract x - 1/2| ≤ r)
    (he : |x-y| < ε) (hr : r+ε < 1/2) :
    |Int.fract y - 1/2| < r+ε := by
  obtain ⟨h1,h2⟩ := abs_le.mp h
  obtain ⟨e1,e2⟩ := abs_lt.mp he
  unfold Int.fract at h1 h2 ⊢
  have eq : ⌊y⌋ = ⌊x⌋ := Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
  rw [eq]
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

lemma sandwich {a u ε r : ℝ} (hu : u ∈ Set.Ioc (0:ℝ) 1) (ha : |u-a| < ε)
    (hr : r+ε < 1/2) (x : ℝ) :
    (window (r-ε) (proxy x a u) → test r x u) ∧ (test r x u → window (r+ε) (proxy x a u)) := by
  have h := close hu ha x
  rw [repr_test]
  unfold window Freq.arcI
  constructor
  · rintro ⟨l,b⟩
    rw [abs_sub_comm] at h
    have hh := transfer (r:=r-ε) (x:=proxy x a u) (abs_le.mpr ⟨by linarith,by linarith⟩)
      h (by linarith [abs_nonneg (proxy x a u - (slope u*x+1/2))])
    linarith
  intro ht
  obtain ⟨hl,hu'⟩ := abs_lt.mp (transfer ht h hr)
  constructor <;> linarith

#print axioms sandwich
#print axioms mult
end
end GN53.Full.Clamp
