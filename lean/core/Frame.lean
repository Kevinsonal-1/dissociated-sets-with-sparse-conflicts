import Phase
import Avoid
namespace GN53.Full
noncomputable section
open Finset
set_option maxHeartbeats 1800000

/-- Two rounded coordinates and a shared phase. All inequalities are pointwise.
The finite set P indexes signed sums on the prescribed points. -/
structure Frame (B d : ℕ) (P : Finset ℝ) (A : ℕ → Finset ℝ) where
  u : ℝ
  v : ℝ
  θ : ℝ
  ψ : ℝ
  η : ℝ
  ρ : ℕ → ℝ
  U : ℕ → ℝ
  a : ℝ → ℤ
  b : ℝ → ℤ
  z : ℝ → ℤ
  hu : |u| ≤ 1/4
  hv : |v| ≤ 1/4
  small : η ≤ 1
  errors : B * (∑ i ∈ range d, ρ i) < (1:ℝ)/4
  total : B * (∑ i ∈ range d, U i) < η
  ha : ∀ i < d, ∀ x ∈ A i, |(a x:ℝ)-u*x| ≤ ρ i
  hb : ∀ i < d, ∀ x ∈ A i, |(b x:ℝ)-v*x| ≤ ρ i
  hi : ∀ i < d, ∀ x ∈ A i, |θ*a x + ψ*b x + z x| ≤ U i
  lo : ∀ i < d, ∀ x ∈ A i, B * (∑ j ∈ range i, U j) < θ*a x + ψ*b x + z x
  avoid : ∀ s ∈ P, ∀ w w' : ℤ, |(w:ℝ)+u*s| < 1/2 → |(w':ℝ)+v*s| < 1/2 →
      (w ≠ 0 ∨ w' ≠ 0) → ∀ l : ℤ, η ≤ |θ*w+ψ*w'+l|

variable {B d : ℕ} {P : Finset ℝ} {A : ℕ → Finset ℝ}

lemma Frame.noCancel (f : Frame B d P A) {x : ℕ → ℝ} (hx : ∀ i < d, x i ∈ A i)
    {c : ℕ → ℤ} (hc : ∀ i < d, |c i| ≤ (B:ℤ)) {s : ℝ} (hs : s ∈ P)
    (h : |s+∑ i ∈ range d, (c i:ℝ)*x i| < 1) :
    ∀ i < d, c i = 0 := by
  let p := fun i => f.θ*f.a (x i) + f.ψ*f.b (x i) + f.z (x i)
  let w := dot d c (f.a ∘ x)
  let w' := dot d c (f.b ∘ x)
  let l := dot d c (f.z ∘ x)
  have high : ∀ i < d, |p i| ≤ f.U i := fun i hi => f.hi i hi _ (hx i hi)
  have eq : ∑ i ∈ range d, (c i:ℝ)*p i = f.θ*w + f.ψ*w' + l := by
    unfold w w' l dot p
    push_cast
    simp only [Function.comp_apply,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have ht := (sum_bound hc high).trans_lt f.total
  rw [eq] at ht
  have hu : |(w:ℝ)+f.u*s| < 1/2 :=
    round_near hc f.hu f.errors (a:=f.a ∘ x) (fun i hi => f.ha i hi _ (hx i hi)) h
  have hv : |(w':ℝ)+f.v*s| < 1/2 :=
    round_near hc f.hv f.errors (a:=f.b ∘ x) (fun i hi => f.hb i hi _ (hx i hi)) h
  have hn : ¬ (w ≠ 0 ∨ w' ≠ 0) := fun hh => ht.not_ge (f.avoid s hs w w' hu hv hh l)
  push Not at hn
  rw [hn.1,hn.2] at ht eq
  simp only [Int.cast_zero,mul_zero,zero_add] at ht eq
  have hl : |l| < (1:ℤ) := by exact_mod_cast ht.trans_le f.small
  have hl' : l=0 := by have := abs_lt.mp hl;omega
  rw [hl',Int.cast_zero] at eq
  exact dominant hc high (fun i hi => f.lo i hi _ (hx i hi)) eq

lemma Frame.inj (f : Frame B d P A) (hB : 1 ≤ B)
    {x : ℕ → ℝ} (hx : ∀ i < d, x i ∈ A i) :
    Set.InjOn x (range d) := by
  have hlt (i j : ℕ) (hi : i < j) (hj : j < d) : x i ≠ x j := by
    have hpos : ∀ k < d, 0 ≤ f.U k := fun k hk =>
      (abs_nonneg _).trans (f.hi k hk _ (hx k hk))
    have h1 : f.U i ≤ ∑ k ∈ range j, f.U k := single_le_sum
      (fun k hk => hpos k (lt_trans (mem_range.mp hk) hj)) (mem_range.mpr hi)
    have hi' := lt_trans hi hj
    have h2 := le_trans (le_abs_self _) (f.hi i hi' _ (hx i hi'))
    have h3 := f.lo j hj _ (hx j hj)
    have h4 : (1:ℝ) ≤ B := by exact_mod_cast hB
    intro he
    rw [he] at h2
    nlinarith [hpos i hi']
  intro i hi j hj e
  rcases lt_trichotomy i j with h|h|h
  · exact (hlt i j h (mem_range.mp hj) e).elim
  · exact h
  · exact (hlt j i h (mem_range.mp hi) e.symm).elim

#print axioms Frame.noCancel
#print axioms Frame.inj
end
end GN53.Full
