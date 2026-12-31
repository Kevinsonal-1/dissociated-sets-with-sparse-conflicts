import Score
namespace GN53.Full.Cond
open Finset
open scoped Classical
noncomputable section

def freq (a b : ℝ → ℤ) (x y : ℝ) := a x * b y - b x * a y

lemma mult_bound {Y : Finset ℝ} {a b : ℝ → ℤ} {x u : ℝ}
    (hs : spaced Y) (hu : 1/8 ≤ u)
    (hx : 0 < a x) (hb : ∀ y ∈ Y, 0 ≤ a y ∧ a y ≤ 6*a x)
    (hr : ∀ y ∈ Y, |(a y:ℝ)-u*y| ≤ 1/2) (k : ℤ) :
    (Y.filter fun y => freq a b x y = k).card ≤ (6 * Int.gcd (a x) (b x) + 1)*9 := by
  let g := Int.gcd (a x) (b x)
  let r := fun y => (g:ℝ)*a y / a x
  let s := fun y => 8*(u*y - a y + 1/2)
  have ax : 0 < (a x:ℝ) := by exact_mod_cast hx
  have gp : 0 < (g:ℝ) := by
    exact_mod_cast Int.gcd_pos_of_ne_zero_left (b x) hx.ne'
  have rr (y) (hy : y ∈ Y) : 0 ≤ r y ∧ r y ≤ 6*(g:ℝ) := by
    have h1 : 0 ≤ (a y:ℝ) := by exact_mod_cast (hb y hy).1
    have h2 : (a y:ℝ) ≤ 6*a x := by exact_mod_cast (hb y hy).2
    unfold r
    exact ⟨by positivity, (div_le_iff₀ ax).mpr (by nlinarith)⟩
  have ss (y) (hy : y ∈ Y) : 0 ≤ s y ∧ s y ≤ 8 := by
    unfold s
    constructor <;> linarith [(abs_le.mp (hr y hy)).1, (abs_le.mp (hr y hy)).2]
  let f := fun y => (⌊r y⌋₊,⌊s y⌋₊)
  suffices h : (Y.filter fun y => freq a b x y = k).card ≤
      ((range (6*g+1)) ×ˢ (range 9)).card by simpa [g] using h
  apply card_le_card_of_injOn f
  · intro y hy
    have hy' := (mem_filter.mp hy).1
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_of_le
      (by push_cast; exact (rr y hy').2))),mem_range.mpr (Nat.lt_succ_of_le
      (Nat.floor_le_of_le (by norm_num; exact (ss y hy').2)))⟩
  intro y hy z hz he
  obtain ⟨hy,ey⟩ := mem_filter.mp hy
  obtain ⟨hz,ez⟩ := mem_filter.mp hz
  have close (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (e : ⌊p⌋₊ = ⌊q⌋₊) :
      |p-q| < 1 := by
    have ep := Nat.floor_le hp
    have ep' := Nat.lt_floor_add_one p
    rw [e] at ep ep'
    exact abs_lt.mpr ⟨by linarith [Nat.lt_floor_add_one q], by linarith [Nat.floor_le hq]⟩
  have e := close _ _ (rr y hy).1 (rr z hz).1 (congrArg Prod.fst he)
  let l := Int.gcdA (a x) (b x)*(a y-a z) + Int.gcdB (a x) (b x)*(b y-b z)
  have el : (g:ℤ)*(a y-a z) = a x*l := by
    unfold g l
    rw [Int.gcd_eq_gcd_ab]
    unfold freq at ey ez
    linear_combination Int.gcdB (a x) (b x) * (ez - ey)
  have el' : (g:ℝ)*((a y:ℝ)-a z) = (a x:ℝ)*l := by exact_mod_cast el
  have er : r y - r z = (l:ℝ) := by
    unfold r
    rw [← sub_div,← mul_sub,el',mul_div_cancel_left₀ _ ax.ne']
  rw [er] at e
  have hl : |l| < (1:ℤ) := by exact_mod_cast e
  have hz' : l = 0 := by have := abs_lt.mp hl; omega
  rw [hz',Int.cast_zero,mul_zero] at el'
  have ea := sub_eq_zero.mp ((mul_eq_zero.mp el').resolve_left gp.ne')
  have es := close _ _ (ss y hy).1 (ss z hz).1 (congrArg Prod.snd he)
  unfold s at es
  rw [ea,show 8 * (u*y-(a z:ℝ)+1/2) - 8 * (u*z-(a z:ℝ)+1/2) =
    (8*u)*(y-z) by ring,abs_mul,abs_of_nonneg (by linarith : 0 ≤ 8*u)] at es
  by_contra hne
  exact es.not_ge (one_le_mul_of_one_le_of_one_le (by linarith) (hs y hy z hz hne))

#print axioms mult_bound
end
end GN53.Full.Cond
