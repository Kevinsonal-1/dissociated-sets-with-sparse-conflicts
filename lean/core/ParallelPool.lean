import ParallelMean
namespace GN53.Full.Parallel
noncomputable section
open Finset Project MeasureTheory
open scoped Classical

variable {R : Finset ℝ} {z : ℝ × ℝ} {X : ℝ}

lemma bounds {u : ℝ} (hz : u ∈ Set.Ioc (0:ℝ) 1) (hX : 8 ≤ X)
    {x : ℝ} (hx : X ≤ x ∧ x ≤ 2*X) :
    0 < mark u x ∧ (mark u x).toNat ≤ ⌊2*X⌋₊ ∧
    |(mark u x:ℝ)-slope u*x| ≤ 1/2 := by
  have h : 1/8 ≤ slope u ∧ slope u ≤ 1/4 := by
    unfold slope
    constructor <;> linarith [hz.1,hz.2]
  have e : (mark u x:ℝ) ≤ slope u*x+1/2 := Int.floor_le _
  have e' : slope u*x+1/2 < (mark u x:ℝ)+1 := Int.lt_floor_add_one _
  have a : (0:ℝ) < mark u x := by nlinarith [h.1,hx.1]
  have b : 0 < mark u x := by exact_mod_cast a
  refine ⟨b,Nat.le_floor ?_,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  rw [show ((mark u x).toNat:ℝ) = mark u x by exact_mod_cast Int.toNat_of_nonneg b.le]
  nlinarith [h.2,hx.1,hx.2]

def kernel (a b : ℝ → ℤ) (δ x y : ℝ) :=
  if Cond.freq a b x y = 0 then δ / (num (a x) (a y) : ℝ) else 0

theorem pool_bound (hs : spaced R) (hz : z.1 ∈ Set.Ioc (0:ℝ) 1)
    (hX : 8 ≤ X) (hR : ∀ x ∈ R, X ≤ x ∧ x ≤ 2*X)
    {S T : Finset ℝ} (hS : S ⊆ R) (hT : T ⊆ R) {δ : ℝ} (hd : 0 ≤ δ) :
    pairs (kernel (mark z.1) (mark z.2) δ) S T ≤
      δ * (63 * bill R ⌊2*X⌋₊ z) := by
  have hu : 1/8 ≤ slope z.1 := by unfold slope; linarith [hz.1]
  have h (x) (hx : x ∈ R) := bounds hz hX (hR x hx)
  have hn : ∀ r, 0 ≤ invNum r := fun _ => by unfold invNum; positivity
  let C := fun x => charge ⌊2*X⌋₊ invNum (mark z.1 x) (mark z.2 x)
  refine le_trans (b := δ * (63 * ∑ x ∈ S, C x)) ?_
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => charge_nn _ hn _ _))
        (by norm_num)) hd)
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro x hx
  have hx' := hS hx
  have hb (y) (hy : y ∈ T) : 0 < mark z.1 y ∧ mark z.1 y ≤ 6*mark z.1 x := by
    refine ⟨(h y (hT hy)).1,?_⟩
    have e : (mark z.1 y:ℝ) ≤ 6*mark z.1 x := by
      nlinarith [(abs_le.mp (h y (hT hy)).2.2).2,(abs_le.mp (h x hx').2.2).1,
        (hR x hx').1,(hR y (hT hy)).2,mul_le_mul_of_nonneg_left
          (show y ≤ 2*x by linarith [(hR x hx').1,(hR y (hT hy)).2])
          (show 0 ≤ slope z.1 by linarith)]
    exact_mod_cast e
  have eq := row (b := mark z.2) (fun y hy w hw => hs y (hT hy) w (hT hw)) hu
    (h x hx').1 hb (fun y hy => (h y (hT hy)).2.2)
    (fun y hy _ => (reduce_ratio (h x hx').1 (hb y hy).1).2.1.trans (h x hx').2.1) hn
  refine le_trans ?_ (mul_le_mul_of_nonneg_left eq hd)
  rw [mul_sum]
  apply sum_le_sum
  intro y _
  simp only [kernel,invNum,div_eq_mul_inv]
  split <;> simp

lemma box_ae : ∀ᵐ z ∂Torus.square,
    z.1 ∈ Set.Ioc (0:ℝ) 1 ∧ z.2 ∈ Set.Ioc (0:ℝ) 1 := by
  have h : ∀ᵐ u ∂Torus.unit, u ∈ Set.Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  unfold Torus.square
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.prod measurableSet_Ioc)).mpr
  filter_upwards [h] with u hu
  filter_upwards [h] with v hv
  exact ⟨hu,hv⟩

theorem select (hs : spaced R) (hX : 8 ≤ X) (hR : ∀ x ∈ R, X ≤ x ∧ x ≤ 2*X)
    (hm : 0 < R.card) (P : ℝ × ℝ → Prop)
    (hi : Integrable (fun z => ind (¬ P z)) Torus.square)
    (hp : (∫ z, ind (¬ P z) ∂Torus.square) < 3/4) :
    ∃ z : ℝ × ℝ, (z.1 ∈ Set.Ioc (0:ℝ) 1 ∧ z.2 ∈ Set.Ioc (0:ℝ) 1) ∧ P z ∧
      ∀ S ⊆ R, ∀ T ⊆ R, ∀ δ : ℝ, 0 ≤ δ →
      pairs (kernel (mark z.1) (mark z.2) δ) S T ≤ δ * (32256 * R.card) := by
  let H := ⌊2*X⌋₊
  have h := bill_avg (R := R) (fun x hx => hX.trans (hR x hx).1) H
  have m : 0 < (R.card:ℝ) := by exact_mod_cast hm
  by_contra hn
  have lb : (∫ _ : ℝ × ℝ, 512*(R.card:ℝ) ∂Torus.square) ≤
      ∫ z, ind (¬ P z) * (512*(R.card:ℝ)) + bill R H z ∂Torus.square := by
    apply integral_mono_ae (integrable_const _) ((hi.mul_const _).add (bill_int R H))
    filter_upwards [box_ae] with z hz
    by_cases e : P z
    · have hbig : 512*(R.card:ℝ) ≤ bill R H z := by
        by_contra! hl
        apply hn
        refine ⟨z,hz,e,?_⟩
        intro S hS T hT δ hd
        exact (pool_bound hs hz.1 hX hR hS hT hd).trans
          (mul_le_mul_of_nonneg_left (by unfold H at hl; linarith) hd)
      simpa [ind,e] using hbig
    simpa [ind,e] using bill_nn R H z
  rw [integral_add (hi.mul_const _) (bill_int R H),integral_mul_const,integral_const] at lb
  simp only [probReal_univ,one_smul] at lb
  rw [integral_mul_const] at lb
  linarith [mul_lt_mul_of_pos_right hp m]

#print axioms select
#print axioms pool_bound
end
end GN53.Full.Parallel


