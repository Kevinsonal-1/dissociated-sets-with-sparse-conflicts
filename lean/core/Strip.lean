import Slice
namespace GN53.Full.Clamp
noncomputable section
open Finset Project MeasureTheory
open scoped Classical
set_option maxHeartbeats 2400000
variable {Y : Finset ℝ} {M m T : ℕ} {A r lam c : ℝ}

def pass (Y : Finset ℝ) (r u : ℝ) := Y.filter fun x => test r x u
def fail (Y : Finset ℝ) (r e u : ℝ) :=
  e < |((pass Y r u).card:ℝ) - Y.card*(2*r)|

lemma meas (Y : Finset ℝ) (r e : ℝ) : MeasurableSet {u | fail Y r e u} := by
  have h (x : ℝ) : MeasurableSet {u | test r x u} := by
    unfold test Sieve.slope rounded
    apply measurableSet_le <;> fun_prop
  have eq : (fun u => ((pass Y r u).card:ℝ)) = fun u => ∑ x ∈ Y, ind (test r x u) := by
    funext u
    have hs := sum_filter (s:=Y) (p:=fun x => test r x u) (f:=fun _ => (1:ℝ))
    simp only [sum_const,nsmul_eq_mul,mul_one] at hs
    exact hs.trans (sum_congr rfl fun x _ => by unfold ind;split_ifs <;> rfl)
  have hm : Measurable (fun u => ((pass Y r u).card:ℝ)) := by
    rw [eq]
    exact Finset.measurable_fun_sum _ fun x _ =>
      Measurable.ite (h x) measurable_const measurable_const
  exact measurableSet_lt measurable_const (hm.sub measurable_const).abs

theorem one (hm : 0 < M) (hA : 0 ≤ A) (hb : Freq.Bound M A)
    (ht : 0 < T) (hd : 1/(T:ℝ) ≤ r) (hr : r+1/(T:ℝ) < 1/2)
    (hs : spaced Y) (hy : Y.card ≤ m) (hY : ∀ x ∈ Y, 8 ≤ x)
    (hl : 0 < lam) (hv : Freq.covBudget m M 8 1 A ≤ c*lam^2) :
    Torus.unit.real {u | fail Y r (lam + 2*m*(1/(T:ℝ))) u} ≤
      ((T:ℝ)+1)*(c+c) := by
  let ε := 1/(T:ℝ)
  let U := {u | fail Y r (lam + 2*m*ε) u}
  let E := fun (k : ℕ) (v : ℝ) => {u | lam < |Z Y ((k:ℝ)/T) v u|}
  let W := fun k => E k (r-ε) ∪ E k (r+ε)
  have he : 0 < ε := by unfold ε; positivity
  have dom : U ∩ Set.Ioc (0:ℝ) 1 ⊆ ⋃ k ∈ range (T+1), W k := by
    intro u hu
    obtain ⟨bad,t⟩ := hu
    let k := ⌊u*T⌋₊
    have hp : 0 < (T:ℝ) := by positivity
    have hk : (k:ℝ) ≤ u*T := Nat.floor_le (mul_nonneg t.1.le hp.le)
    have hk' : k ≤ T := by exact_mod_cast hk.trans (mul_le_of_le_one_left hp.le t.2)
    have ha : |u - (k:ℝ)/T| < ε := by
      rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hp).mpr hk))]
      unfold ε
      rw [sub_lt_iff_lt_add,← add_div,lt_div_iff₀ hp,add_comm]
      exact Nat.lt_floor_add_one _
    refine Set.mem_iUnion₂.mpr ⟨k,mem_range.mpr (by omega),?_⟩
    by_contra hw
    obtain ⟨h1,h2⟩ := not_or.mp hw
    have hl' := (abs_le.mp (not_lt.mp (show ¬ lam < |Z Y ((k:ℝ)/T) (r-ε) u| from h1))).1
    have hr' := (abs_le.mp (not_lt.mp (show ¬ lam < |Z Y ((k:ℝ)/T) (r+ε) u| from h2))).2
    rw [card_eq hY] at hl' hr'
    have low : (Y.filter fun x => window (r-ε) (proxy x ((k:ℝ)/T) u)) ⊆ pass Y r u := by
        intro x hx
        exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(sandwich t ha hr x).1 (mem_filter.mp hx).2⟩
    have high : pass Y r u ⊆ Y.filter fun x => window (r+ε) (proxy x ((k:ℝ)/T) u) := by
      intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(sandwich t ha hr x).2 (mem_filter.mp hx).2⟩
    have aux := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hy) he.le
    change lam+2*m*ε < |((pass Y r u).card:ℝ)-Y.card*(2*r)| at bad
    apply bad.not_ge
    apply abs_le.mpr
    constructor
    · linarith only [hl',aux,Nat.cast_le (α:=ℝ) |>.mpr (card_le_card low)]
    · linarith only [hr',aux,Nat.cast_le (α:=ℝ) |>.mpr (card_le_card high)]
  have eq : Torus.unit.real U = Torus.unit.real (U ∩ Set.Ioc (0:ℝ) 1) := by
    apply measureReal_congr
    filter_upwards [show ∀ᵐ x ∂Torus.unit, x ∈ Set.Ioc (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioc] with x hx
    simp [hx]
  rw [eq]
  refine (measureReal_mono (μ:=Torus.unit) dom (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ W).trans ?_)
  have h' : r+ε < 1/2 := hr
  have h'' : ε ≤ r := hd
  refine (sum_le_sum (g:=fun _ => c+c) fun k _ => (measureReal_union_le _ _).trans
    (add_le_add (slice hm hA hb (by linarith : 0 ≤ r-ε) (by linarith) hs hy hl hv _)
       (slice hm hA hb (by linarith : 0 ≤ r+ε) h' hs hy hl hv _))).trans_eq ?_
  simp [mul_add]
#print axioms one
end
end GN53.Full.Clamp
