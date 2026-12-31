import Grid
import Bez
import CondHit
namespace GN53.Full.Torus
noncomputable section
open MeasureTheory Project Finset
set_option maxHeartbeats 2000000
variable {f : ℝ → ℝ}

def wave (f : ℝ → ℝ) (n : ℤ) (c l : ℝ) := f (c+l*n)

lemma Test.wave_ok (h : Test f) (n : ℤ) (c : ℝ) : Test (wave f n c) := by
  refine ⟨h.meas.comp (show Measurable (fun l : ℝ => c+l*n) by fun_prop),fun _ => h.bound _,?_⟩
  intro x k
  unfold wave
  rw [show c+(x+k)*n=c+x*n+((k*n:ℤ):ℝ) by push_cast; ring,h.period]

lemma Test.int (h : Test f) : Integrable f unit := integr h.meas h.bound

lemma Test.per (h : Test f) : Function.Periodic f 1 := fun x => by simpa using h.period x 1

lemma Test.prod {g : ℝ → ℝ} (h : Test f) (k : Test g) : Test (fun z => f z * g z) := by
  refine ⟨h.meas.mul k.meas,fun z => ?_,fun x n => ?_⟩
  · rw [abs_mul]
    simpa using mul_le_mul (h.bound z) (k.bound z) (abs_nonneg _) zero_le_one
  · rw [h.period,k.period]

theorem average (h : Test f) {n : ℤ} (hn : n ≠ 0) (c : ℝ) :
    (∫ z, wave f n c z ∂unit) = ∫ z, f z ∂unit := by
  let g := fun x => f (x+c)
  have hg : Test g := by
    refine ⟨h.meas.comp (show Measurable (fun x : ℝ => x+c) by fun_prop),
      fun _ => h.bound _,?_⟩
    intro x k
    unfold g
    rw [add_right_comm,h.period]
  have hi (x y : ℝ) : IntervalIntegrable g volume x y := by
    rw [intervalIntegrable_iff]
    let _ : IsFiniteMeasure (volume.restrict (Set.uIoc x y)) :=
      ⟨by simp [Set.uIoc,Real.volume_Ioc]⟩
    exact integr hg.meas hg.bound
  have aux := hg.per.intervalIntegral_add_zsmul_eq n 0 hi
  simp only [zsmul_eq_mul,mul_one,zero_add] at aux
  have nr : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have eq : (∫ z, wave f n c z ∂unit) = ∫ z, g z ∂unit := by
    have step (z : ℝ) : wave f n c z = g (z*n) := by unfold wave g; rw [add_comm]
    simp only [step,unit,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    rw [intervalIntegral.integral_comp_mul_right g nr,zero_mul,one_mul,aux,smul_eq_mul,
      inv_mul_cancel_left₀ nr]
  exact eq.trans (translate f h.per c)

#print axioms average
end
end GN53.Full.Torus
