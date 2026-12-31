import ParallelAvg
import Directed
import SieveJoint
namespace GN53.Full.Parallel
noncomputable section
open Finset Project MeasureTheory
open scoped Classical
variable {R : Finset ℝ} {X : ℝ} {z : ℝ × ℝ}

def good (R : Finset ℝ) (X : ℝ) (z : ℝ × ℝ) :=
  (z.1 ∈ Set.Ioc (0:ℝ) 1 ∧ z.2 ∈ Set.Ioc (0:ℝ) 1) ∧
  bill R ⌊2*X⌋₊ z ≤ 512*R.card

lemma bad_meas (R : Finset ℝ) (X : ℝ) : MeasurableSet {z | ¬ good R X z} := by
  have hm : Measurable (bill R ⌊2*X⌋₊) := by
    unfold bill
    apply Finset.measurable_fun_sum
    intro x _
    have h : Measurable (fun z : ℝ × ℝ => (mark z.1 x,mark z.2 x)) := by
      unfold mark rounded slope
      fun_prop
    exact (measurable_of_countable (fun p : ℤ × ℤ => charge ⌊2*X⌋₊ invNum p.1 p.2)).comp h
  exact ((measurableSet_Ioc.prod measurableSet_Ioc).inter
    (measurableSet_le hm measurable_const)).compl

theorem bad_prob (hX : 8 ≤ X) (hR : ∀ x ∈ R, X ≤ x ∧ x ≤ 2*X) (hm : 0 < R.card) :
    Torus.square.real {z | ¬ good R X z} ≤ 1/4 := by
  let H := ⌊2*X⌋₊
  have h := bill_avg (R := R) (fun x hx => hX.trans (hR x hx).1) H
  let A := {z | ¬ good R X z}
  have hi : Integrable (A.indicator (1 : ℝ × ℝ → ℝ)) Torus.square :=
    (integrable_const _).indicator (bad_meas R X)
  have ub : (∫ z, A.indicator (1 : ℝ × ℝ → ℝ) z * (512*(R.card:ℝ)) ∂Torus.square) ≤
      (R.card:ℝ)*128 := by
    refine le_trans (integral_mono_ae (hi.mul_const _) (bill_int R H) ?_) h
    filter_upwards [box_ae] with z hz
    by_cases he : z ∈ A
    · rw [Set.indicator_of_mem he,Pi.one_apply,one_mul]
      exact le_of_not_ge fun hle => he ⟨hz,hle⟩
    rw [Set.indicator_of_notMem he,zero_mul]
    exact bill_nn _ _ _
  rw [integral_mul_const,integral_indicator_one (bad_meas R X)] at ub
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 512*(R.card:ℝ))
  linarith

lemma slope_eq {u : ℝ} (hu : u ∈ Set.Ioc (0:ℝ) 1) : Sieve.slope u = slope u := by
  unfold Sieve.slope slope
  rw [min_eq_left hu.2,max_eq_right hu.1.le,add_comm]

theorem directed_bound (hs : spaced R) (hX : 8 ≤ X)
    (hR : ∀ x ∈ R, X ≤ x ∧ x ≤ 2*X) (hz : good R X z)
    (B t F i j : ℕ) (e : ℝ) (N : ℝ → Finset ℝ) :
    let w := Sieve.marks B t e (Sieve.draw z) R N
    pairs (Torus.directed w t (eps B F) i j) (w.pool i) (w.pool j) ≤
      width B t (eps B F) i * (32256 * R.card) := by
  intro w
  have ha : w.a = mark z.1 := by
    funext x
    change rounded (Sieve.slope z.1*x) = _
    rw [slope_eq hz.1.1]
    rfl
  have hb : w.b = mark z.2 := by
    funext x
    change rounded (Sieve.slope z.2*x) = _
    rw [slope_eq hz.1.2]
    rfl
  have hd : 0 ≤ width B t (eps B F) i := by
    have := eps_pos B F
    unfold width
    positivity
  change pairs (kernel w.a w.b (width B t (eps B F) i)) _ _ ≤ _
  rw [ha,hb]
  exact (pool_bound hs hz.1.1 hX hR (w.inside i) (w.inside j) hd).trans
    (mul_le_mul_of_nonneg_left (by linarith [hz.2]) hd)

#print axioms bad_meas
#print axioms bad_prob
#print axioms directed_bound

open Sieve


theorem joint {Q R : Finset ℝ} {N : ℝ → Finset ℝ} {B t D : ℕ} {e h c : ℝ}
    (ins : Instance Q N D) (sub : R ⊆ Q) (hm : 10 ≤ R.card) (ht : 4 ≤ t)
    (hh : 0 < h)
    (mc : ∀ U ⊆ R, MeasurableSet {w | ¬ regular B t e (draw w) U})
    (conc : ∀ U ⊆ R, prob (fun w => ¬ regular B t e (draw w) U) ≤ c)
    (small : c + R.card*c/h + R.card*(64/((t^12:ℕ):ℝ))/h + 1/4 < 1) :
    ∃ z, Success B t e h (draw z) R N ∧
      ∀ F i j : ℕ,
        let w := marks B t e (draw z) R N
        pairs (Torus.directed w t (eps B F) i j) (w.pool i) (w.pool j) ≤
          width B t (eps B F) i * (32256 * R.card) := by
  obtain ⟨X,hX,hR⟩ := Sieve.band ins sub hm
  have hb : prob (fun w => ¬ good R X w) ≤ 1/4 := bad_prob hX hR (by omega)
  obtain ⟨z,hz,hg⟩ := Sieve.simultaneous (N := N) ins sub hm ht hh (good R X)
    (bad_meas R X) mc conc (lt_of_le_of_lt (add_le_add le_rfl hb) small)
  exact ⟨z,hz,fun F i j => directed_bound (fun x hx y hy => ins.dist x (sub hx) y (sub hy))
    hX hR hg B t F i j e N⟩

#print axioms joint
end
end GN53.Full.Parallel

