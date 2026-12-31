import Clamp
namespace GN53.Full.Clamp
noncomputable section
open Finset Project MeasureTheory
open scoped Classical
set_option maxHeartbeats 2000000
variable {Y : Finset ℝ} {M m : ℕ} {A r lam c : ℝ}

def Z (Y : Finset ℝ) (a r u : ℝ) :=
  Cond.centered Y n (fun x => offset x a) (window r) (2*r) u

lemma card_eq (hY : ∀ x ∈ Y, 8 ≤ x) (a r u : ℝ) :
    Z Y a r u = ((Y.filter fun x => window r (proxy x a u)).card:ℝ) - Y.card*(2*r) := by
  have hh : Y.filter (fun x => n x ≠ 0) = Y := by
    apply filter_eq_self.mpr
    intro x hx
    have : (1:ℤ) ≤ ⌊x/8⌋ := Int.le_floor.mpr (by norm_num;linarith [hY x hx])
    unfold n
    omega
  unfold Z Cond.centered
  rw [hh,sum_sub_distrib,sum_const,nsmul_eq_mul]
  congr 1
  have hs := sum_filter (s:=Y) (p:=fun x => window r (proxy x a u)) (f:=fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at hs
  rw [hs]
  apply sum_congr rfl
  intro x _
  change ind (window r (proxy x a u)) = _
  unfold ind
  split_ifs <;> rfl

lemma Zmeas (Y : Finset ℝ) (a r : ℝ) : Measurable (Z Y a r) := by
  unfold Z Cond.centered
  apply Finset.measurable_fun_sum
  intro x _
  exact (Freq.hit_meas (1/2-r) (1/2+r) (n x) (offset x a)).sub measurable_const

lemma slice (hm : 0 < M) (hA : 0 ≤ A) (hb : Freq.Bound M A)
    (hd : 0 ≤ r) (hr : r < 1/2) (hs : spaced Y) (hy : Y.card ≤ m)
    (hl : 0 < lam) (hv : Freq.covBudget m M 8 1 A ≤ c*lam^2) (a : ℝ) :
    Torus.unit.real {u | lam < |Z Y a r u|} ≤ c := by
  have hp : Freq.Pair Torus.unit (window r) (2*r) := by
    have h := Freq.arc_pair (u:=1/2-r) (v:=1/2+r) (by linarith) (by linarith) (by linarith)
    rw [show (1:ℝ)/2+r-(1/2-r)=2*r by ring] at h
    exact h
  obtain ⟨hi,hu⟩ := Freq.moment hb hA (by positivity) hm hp m 8 Y n
    (fun x => offset x a) hy (mult hs)
  have hv' : (∫ u, |Z Y a r u|^2 ∂Torus.unit) ≤ c*lam^2 := by
    simp only [sq_abs]
    refine hu.trans (le_trans ?_ hv)
    unfold Freq.covBudget
    push_cast
    gcongr
    linarith
  have hme := measurableSet_lt (measurable_const (a:=lam)) (Zmeas Y a r).abs
  rw [← integral_indicator_one hme]
  have he : ({u | lam < |Z Y a r u|} : Set ℝ).indicator (1 : ℝ → ℝ) =
      fun u => ind (lam < |Z Y a r u|) := by
    funext u
    simp [Set.indicator,ind]
  rw [he]
  exact Cond.cheb (Z:=fun u => |Z Y a r u|) hl (by simp only [sq_abs];exact hi)
    hv' (fun _ h => h.le)
#print axioms slice
end
end GN53.Full.Clamp
