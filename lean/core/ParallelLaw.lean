import Parallel
namespace GN53.Full.Parallel
noncomputable section
open Finset Project MeasureTheory
open scoped Classical

def slope (z : ℝ) := (z+1)/8
def mark (z x : ℝ) := rounded (slope z * x)
def hit (x : ℝ) (r : ℕ) (z : ℝ) := ind ((r:ℤ) ∣ mark z x)
lemma hit_int (x : ℝ) (r : ℕ) : Integrable (hit x r) Torus.unit := by
  refine Torus.integr ?_ ?_
  · exact (measurable_of_countable (fun n : ℤ => ind ((r:ℤ) ∣ n))).comp
      (Int.measurable_floor.comp (show Measurable (fun z => slope z*x+1/2) by
        unfold slope; fun_prop))
  intro z
  unfold hit ind
  split <;> norm_num

theorem hit_bound {x : ℝ} (hx : 8 ≤ x) {r : ℕ} (hr : 0 < r) :
    (∫ z, hit x r z ∂Torus.unit) ≤ 8/(r:ℝ) := by
  have xp : 0 < x := by linarith
  have rp : (0:ℝ) < r := by positivity
  let I := Icc 1 ⌊x/r⌋₊
  let S := fun n : ℕ => Set.Ico ((8*(r:ℝ)*n-4)/x-1) ((8*(r:ℝ)*n+4)/x-1)
  let F := fun n : ℕ => (S n).indicator (1 : ℝ → ℝ)
  have fi (n : ℕ) (_ : n ∈ I) : Integrable (F n) Torus.unit :=
    (integrable_const _).indicator measurableSet_Ico
  have nn (n : ℕ) (z : ℝ) : 0 ≤ F n z :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have av (n : ℕ) : (∫ z, F n z ∂Torus.unit) ≤ 8/x := by
    unfold F Torus.unit
    rw [integral_indicator_one (show MeasurableSet (S n) from measurableSet_Ico),
      measureReal_restrict_apply (show MeasurableSet (S n) from measurableSet_Ico)]
    refine le_trans (b := volume.real (S n)) (measureReal_mono Set.inter_subset_left
      (by unfold S; rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)) ?_
    unfold S
    rw [Real.volume_real_Ico, max_le_iff]
    constructor
    · apply le_of_eq; ring
    · positivity
  calc
    _ ≤ ∫ z, ∑ n ∈ I, F n z ∂Torus.unit := by
      apply integral_mono_ae (hit_int _ _) (integrable_finsetSum I fi)
      unfold Torus.unit
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      obtain ⟨hz,hz'⟩ := hz
      unfold hit ind
      split
      next h =>
        obtain ⟨k,hk⟩ := h
        have h0 := Int.floor_le (slope z*x+1/2)
        have h1 := Int.lt_floor_add_one (slope z*x+1/2)
        change (mark z x:ℝ) ≤ _ at h0
        change _ < (mark z x:ℝ) + 1 at h1
        rw [hk,Int.cast_mul,Int.cast_natCast] at h0 h1
        unfold slope at h0 h1
        have kp : 0 < (k:ℝ) := by
          apply pos_of_mul_pos_right _ rp.le
          nlinarith
        have kp' : 0 < k := by exact_mod_cast kp
        have kn : (k.toNat:ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg kp'.le
        have km : k.toNat ∈ I := by
          apply mem_Icc.mpr
          refine ⟨by omega,Nat.le_floor ?_⟩
          rw [kn,le_div_iff₀ rp]
          nlinarith
        refine le_trans ?_ (single_le_sum (f := fun n => F n z) (fun n _ => nn n z) km)
        have hzS : z ∈ S k.toNat := by
          unfold S
          rw [Set.mem_Ico,kn,sub_le_iff_le_add,div_le_iff₀ xp,lt_sub_iff_add_lt,lt_div_iff₀ xp]
          constructor <;> nlinarith
        simp [F,hzS]
      exact sum_nonneg fun n _ => nn n z
    _ ≤ ∑ _n ∈ I, 8/x := by
      rw [integral_finsetSum I fi]
      exact sum_le_sum fun n _ => av n
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have h : (I.card:ℝ) ≤ x/r := by
        simpa [I,Nat.card_Icc] using (Nat.floor_le (by positivity : 0 ≤ x/r))
      exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 8/x)).trans
        (by apply le_of_eq; field_simp)

#print axioms hit_bound
end
end GN53.Full.Parallel


