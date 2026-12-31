import Criterion

namespace GN53.Full.Sieve
noncomputable section
open Finset Project
open scoped Classical
set_option maxHeartbeats 2000000

structure Slopes where
  u : ℝ
  v : ℝ
  hu : 1/8 ≤ u ∧ u ≤ 1/4
  hv : 1/8 ≤ v ∧ v ≤ 1/4

def a (s : Slopes) (x : ℝ) := rounded (s.u*x)
def b (s : Slopes) (x : ℝ) := rounded (s.v*x)
def density (B i : ℕ) := 4 * (radius B i)^2
def raw (B : ℕ) (s : Slopes) (U : Finset ℝ) (i : ℕ) :=
  U.filter fun x => |(a s x:ℝ)-s.u*x| ≤ radius B i ∧ |(b s x:ℝ)-s.v*x| ≤ radius B i

def regular (B t : ℕ) (e : ℝ) (s : Slopes) (U : Finset ℝ) :=
  ∀ i < t, |((raw B s U i).card:ℝ) - density B i * U.card| ≤ e

def bad (B t : ℕ) (e : ℝ) (s : Slopes) (R : Finset ℝ) (N : ℝ → Finset ℝ) :=
  R.filter fun x => ¬ regular B t e s (Cond.neighbors N x R)
def large (t : ℕ) (s : Slopes) (R : Finset ℝ) :=
  R.filter fun x => t^12 < Int.gcd (a s x) (b s x)

variable {Q R : Finset ℝ} {N : ℝ → Finset ℝ} {B t D F L i : ℕ} {s : Slopes} {e h : ℝ}

def marks (B t : ℕ) (e : ℝ) (s : Slopes) (R : Finset ℝ) (N : ℝ → Finset ℝ) :
    Marks B R where
  u := s.u
  v := s.v
  a := a s
  b := b s
  pool i := raw B s R i \ (bad B t e s R N ∪ large t s R)
  hu := abs_le.mpr ⟨by linarith [s.hu.1],s.hu.2⟩
  hv := abs_le.mpr ⟨by linarith [s.hv.1],s.hv.2⟩
  inside _ _ hx := (mem_filter.mp (mem_sdiff.mp hx).1).1
  ha _ _ hx := (mem_filter.mp (mem_sdiff.mp hx).1).2.1
  hb _ _ hx := (mem_filter.mp (mem_sdiff.mp hx).1).2.2

theorem retained {x : ℝ} (hx : x ∈ (marks B t e s R N).pool i) :
    regular B t e s (Cond.neighbors N x R) ∧ Int.gcd (a s x) (b s x) ≤ t^12 := by
  have xr := (marks B t e s R N).inside i hx
  have hh := (mem_sdiff.mp hx).2
  simp [bad,large,xr] at hh
  exact hh

theorem band (ins : Instance Q N D) (sub : R ⊆ Q) (hm : 10 ≤ R.card) :
    ∃ X : ℝ, 8 ≤ X ∧ ∀ y ∈ R, X ≤ y ∧ y ≤ 2*X := by
  obtain ⟨X,_,hh⟩ := ins.band
  refine ⟨X,?_,fun y hy => hh y (sub hy)⟩
  by_contra! hn
  have hc : R.card ≤ (range 9).card := by
    apply card_le_card_of_injOn (fun x => ⌊x-X⌋₊)
    · intro x hx
      apply mem_range.mpr
      have := hh x (sub hx)
      exact Nat.floor_lt (by linarith) |>.mpr (by norm_num; linarith)
    intro x hx y hy eq
    have h₁ := hh x (sub hx)
    have h₂ := hh y (sub hy)
    have h₃ := Nat.floor_le (show 0 ≤ x-X by linarith)
    have h₄ := Nat.lt_floor_add_one (x-X)
    change ⌊x-X⌋₊ = ⌊y-X⌋₊ at eq
    rw [eq] at h₃ h₄
    by_contra hne
    exact (ins.dist x (sub hx) y (sub hy) hne).not_gt
      (abs_lt.mpr ⟨by linarith [Nat.lt_floor_add_one (y-X)],
        by linarith [Nat.floor_le (show 0 ≤ y-X by linarith)]⟩)
  rw [card_range] at hc
  omega

theorem geom (ins : Instance Q N D) (sub : R ⊆ Q) (hm : 10 ≤ R.card) :
    Cond.Geometry (marks B t e s R N) t :=
  ⟨fun x hx y hy => ins.dist x (sub hx) y (sub hy),s.hu.1,band ins sub hm,
    fun _ _ _ hx => (retained hx).2⟩

structure Success (B t : ℕ) (e h : ℝ) (s : Slopes) (R : Finset ℝ)
    (N : ℝ → Finset ℝ) : Prop where
  main : regular B t e s R
  sources : ((bad B t e s R N).card:ℝ) ≤ h
  gcd : ((large t s R).card:ℝ) ≤ h

theorem lower (ok : Success B t e h s R N) (hi : i < t) :
    density B i * R.card - e - 2*h ≤ ((marks B t e s R N).pool i).card := by
  have cc : (raw B s R i).card ≤ ((marks B t e s R N).pool i).card +
      ((bad B t e s R N).card + (large t s R).card) := by
    have u := card_union_le (bad B t e s R N) (large t s R)
    have v := card_sdiff_add_card_inter (raw B s R i) (bad B t e s R N ∪ large t s R)
    have z := card_le_card (inter_subset_right (s₁ := raw B s R i)
      (s₂ := bad B t e s R N ∪ large t s R))
    change (raw B s R i).card ≤ (raw B s R i \ _).card + _
    omega
  have cc' := Nat.cast_le (α := ℝ) |>.mpr cc
  push_cast at cc'
  linarith [(abs_le.mp (ok.main i hi)).1,ok.sources,ok.gcd]

theorem upper (ins : Instance Q N D) (sub : R ⊆ Q) {x : ℝ}
    (hx : x ∈ (marks B t e s R N).pool i) {j : ℕ} (hj : j < t) :
    ((Cond.neighbors N x ((marks B t e s R N).pool j)).card:ℝ) ≤ density B j * D + e := by
  have xr := (marks B t e s R N).inside i hx
  have c : Cond.neighbors N x R ⊆ (N x).erase x := by
    intro y hy
    obtain ⟨hy,hn,ha⟩ := mem_filter.mp hy
    exact mem_erase.mpr ⟨Ne.symm hn,ha.elim id (ins.sym x (sub xr) y (sub hy))⟩
  have d := card_le_card c
  rw [card_erase_of_mem (ins.self x (sub xr))] at d
  have dd : (Cond.neighbors N x R).card ≤ D := by have := ins.cap x (sub xr); omega
  have inc : Cond.neighbors N x ((marks B t e s R N).pool j) ⊆
      raw B s (Cond.neighbors N x R) j := by
    intro y hy
    obtain ⟨hy,ha⟩ := mem_filter.mp hy
    obtain ⟨yr,hr⟩ := mem_filter.mp (mem_sdiff.mp hy).1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨yr,ha⟩,hr⟩
  have hd := mul_le_mul_of_nonneg_left (show ((Cond.neighbors N x R).card:ℝ) ≤ D by
    exact_mod_cast dd) (show 0 ≤ density B j by unfold density; positivity)
  have hc := Nat.cast_le (α := ℝ) |>.mpr (card_le_card inc)
  linarith [(abs_le.mp ((retained hx).1 j hj)).2]

#print axioms geom
#print axioms lower
#print axioms upper
end
end GN53.Full.Sieve
