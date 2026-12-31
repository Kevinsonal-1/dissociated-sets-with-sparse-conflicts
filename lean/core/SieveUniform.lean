import SieveGcd
namespace GN53.Full.Sieve
noncomputable section
open MeasureTheory Project
open scoped Classical
set_option maxHeartbeats 1800000

def slope (r : ℝ) := (1 + max 0 (min r 1))/8

lemma inRange (r : ℝ) : 1/8 ≤ slope r ∧ slope r ≤ 1/4 := by
  unfold slope
  constructor
  · linarith [le_max_left (0:ℝ) (min r 1)]
  · linarith [show max 0 (min r 1) ≤ 1 from max_le (by norm_num) (min_le_right _ _)]

def draw (w : ℝ × ℝ) : Slopes := ⟨slope w.1,slope w.2,inRange _,inRange _⟩

def cell (x : ℝ) (i : ℤ) := Set.Icc (8*((i:ℝ)-1/2)/x - 1) (8*((i:ℝ)+1/2)/x - 1)

lemma cell_mem {x r : ℝ} {i : ℤ} (hx : 0 < x) (hr : r ∈ Set.Ioc (0:ℝ) 1)
    (hi : rounded (slope r*x) = i) : r ∈ cell x i := by
  unfold rounded slope at hi
  rw [min_eq_left hr.2,max_eq_right hr.1.le] at hi
  obtain ⟨hl,hu⟩ := Int.floor_eq_iff.mp hi
  exact ⟨sub_le_iff_le_add.mpr ((div_le_iff₀ hx).mpr (by linarith)),
    le_sub_iff_add_le.mpr ((le_div_iff₀ hx).mpr (by linarith))⟩

def pairEvent (x : ℝ) (i j : ℤ) := {w : ℝ × ℝ | a (draw w) x = i ∧ b (draw w) x = j}

lemma measurable_pair (x : ℝ) (i j : ℤ) : MeasurableSet (pairEvent x i j) := by
  unfold pairEvent a b draw slope rounded
  exact (measurableSet_eq_fun (by fun_prop) measurable_const).inter
    (measurableSet_eq_fun (by fun_prop) measurable_const)

theorem uniform_atom {x : ℝ} (hx : 0 < x) (i j : ℤ) :
    Torus.square.real (pairEvent x i j) ≤ 64/x^2 := by
  have len (k : ℤ) : volume.real (cell x k) = 8/x := by
    rw [cell,Real.volume_real_Icc]
    have he : 8*((k:ℝ)+1/2)/x - 1 - (8*((k:ℝ)-1/2)/x - 1) = 8/x := by ring
    rw [he,max_eq_left (by positivity)]
  unfold Torus.square Torus.unit
  rw [Measure.prod_restrict,measureReal_restrict_apply (measurable_pair x i j)]
  have inc : pairEvent x i j ∩ (Set.Ioc (0:ℝ) 1 ×ˢ Set.Ioc (0:ℝ) 1) ⊆
      cell x i ×ˢ cell x j := by
    intro w hw
    exact ⟨cell_mem hx hw.2.1 hw.1.1, cell_mem hx hw.2.2 hw.1.2⟩
  have hf : (volume.prod volume) (cell x i ×ˢ cell x j) ≠ ⊤ := by
    rw [Measure.prod_prod,cell,cell,Real.volume_Icc,Real.volume_Icc]
    finiteness
  refine (measureReal_mono inc hf).trans ?_
  rw [measureReal_def,Measure.prod_prod,ENNReal.toReal_mul]
  change volume.real (cell x i) * volume.real (cell x j) ≤ _
  rw [len,len]
  exact le_of_eq (by ring)

#print axioms uniform_atom
end
end GN53.Full.Sieve
