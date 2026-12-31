import Parallel
namespace GN53.Full.Parallel
noncomputable section
open Finset Project
open scoped Classical

variable {Y : Finset ℝ} {u : ℝ} {a b : ℝ → ℤ} {x : ℝ}

lemma fiber (hs : spaced Y) (hu : 1/8 ≤ u) (hx : 0 < a x)
    (hb : ∀ y ∈ Y, 0 < a y ∧ a y ≤ 6*a x)
    (hr : ∀ y ∈ Y, |(a y:ℝ)-u*y| ≤ 1/2) {r : ℕ} (hp : 0 < r) :
    (Y.filter fun y => num (a x) (a y) = r).card ≤ 63*r := by
  let t := fun y => 8*(u*y - a y + 1/2)
  have ht (y) (hy : y ∈ Y) : 0 ≤ t y ∧ t y ≤ 8 := by
    unfold t
    constructor <;> linarith [(abs_le.mp (hr y hy)).1, (abs_le.mp (hr y hy)).2]
  let f := fun y => (num (a y) (a x),⌊t y⌋₊)
  refine le_trans (b := ((range (6*r+1)) ×ˢ (range 9)).card) ?_ (by simp; omega)
  apply card_le_card_of_injOn f
  · intro y hy
    obtain ⟨hy,e⟩ := mem_filter.mp hy
    have eq := (reduce_ratio hx (hb y hy).1).2.2.2
    rw [e] at eq
    have h : (num (a y) (a x) : ℤ) ≤ 6*r := by
      apply le_of_mul_le_mul_right _ hx
      rw [← eq]
      nlinarith [(hb y hy).2]
    exact mem_product.mpr ⟨mem_range.mpr (by change num (a y) (a x) < 6*r+1; omega),mem_range.mpr (Nat.lt_succ_of_le
      (Nat.floor_le_of_le (by norm_num; exact (ht y hy).2)))⟩
  intro y hy z hz he
  obtain ⟨hy,ey⟩ := mem_filter.mp hy
  obtain ⟨hz,ez⟩ := mem_filter.mp hz
  have eq := (reduce_ratio hx (hb y hy).1).2.2.2
  have eq' := (reduce_ratio hx (hb z hz).1).2.2.2
  have h1 : num (a y) (a x) = num (a z) (a x) := congrArg Prod.fst he
  have h2 : ⌊t y⌋₊ = ⌊t z⌋₊ := congrArg Prod.snd he
  rw [ey,h1] at eq
  rw [ez] at eq'
  have ea := mul_left_cancel₀ (by positivity : (r:ℤ) ≠ 0) (eq.trans eq'.symm)
  have e := Nat.floor_le (ht y hy).1
  have e' := Nat.lt_floor_add_one (t y)
  rw [h2] at e e'
  have es : |t y-t z| < 1 := abs_lt.mpr
    ⟨by linarith [Nat.lt_floor_add_one (t z)], by linarith [Nat.floor_le (ht z hz).1]⟩
  unfold t at es
  rw [ea,show 8 * (u*y-(a z:ℝ)+1/2) - 8 * (u*z-(a z:ℝ)+1/2) =
    (8*u)*(y-z) by ring,abs_mul,abs_of_nonneg (by linarith : 0 ≤ 8*u)] at es
  by_contra hne
  exact es.not_ge (one_le_mul_of_one_le_of_one_le (by linarith) (hs y hy z hz hne))

def charge (H : ℕ) (f : ℕ → ℝ) (A C : ℤ) :=
  ∑ r ∈ Icc 1 H, if (r:ℤ) ∣ A ∧ (r:ℤ) ∣ C then (r:ℝ)*f r else 0

lemma charge_nn (H : ℕ) {f : ℕ → ℝ} (hf : ∀ r, 0 ≤ f r) (A C : ℤ) :
    0 ≤ charge H f A C := by
  apply sum_nonneg
  intro r _
  split
  · exact mul_nonneg (by positivity) (hf r)
  · exact le_rfl

theorem row (hs : spaced Y) (hu : 1/8 ≤ u) (hx : 0 < a x)
    (hb : ∀ y ∈ Y, 0 < a y ∧ a y ≤ 6*a x)
    (hr : ∀ y ∈ Y, |(a y:ℝ)-u*y| ≤ 1/2) {H : ℕ}
    (hH : ∀ y ∈ Y, Cond.freq a b x y = 0 → num (a x) (a y) ≤ H)
    {f : ℕ → ℝ} (hf : ∀ r, 0 ≤ f r) :
    (∑ y ∈ Y, if Cond.freq a b x y = 0 then f (num (a x) (a y)) else 0) ≤
      63 * charge H f (a x) (b x) := by
  let S := Y.filter fun y => Cond.freq a b x y = 0
  have hm : ∀ y ∈ S, num (a x) (a y) ∈ Icc 1 H := by
    intro y hy
    obtain ⟨hy,h⟩ := mem_filter.mp hy
    exact mem_Icc.mpr ⟨(reduce_ratio hx (hb y hy).1).1,hH y hy h⟩
  rw [← sum_filter,← sum_fiberwise_of_maps_to hm]
  unfold charge
  rw [mul_sum]
  apply sum_le_sum
  intro r h
  rw [sum_congr (s₂ := S.filter fun y => num (a x) (a y) = r)
    (g := fun _ => f r) rfl (fun y hy => congrArg f (mem_filter.mp hy).2),sum_const,nsmul_eq_mul]
  split
  · have hcard : (S.filter fun y => num (a x) (a y) = r).card ≤ 63*r :=
      (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans
        (fiber hs hu hx hb hr (mem_Icc.mp h).1)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hf r)
  next hn =>
    have e : (S.filter fun y => num (a x) (a y) = r) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨hy,ey⟩ := mem_filter.mp hy
      obtain ⟨hy,eq⟩ := mem_filter.mp hy
      exact hn (ey ▸ divides hx (hb y hy).1 eq)
    simp [e]

#print axioms row
end
end GN53.Full.Parallel

