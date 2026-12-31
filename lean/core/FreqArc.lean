import FreqMoment
import Uniform
import CondHit
namespace GN53.Full.Freq
noncomputable section
open Finset
open MeasureTheory Project Torus
open scoped Classical

def arcI (u v x : ℝ) := u < Int.fract x ∧ Int.fract x ≤ v
def hit (u v : ℝ) (a : ℤ) (c x : ℝ) := ind (arcI u v (c+x*a))

variable {a b : ℤ} {u v : ℝ}
lemma hit_meas (u v : ℝ) (a : ℤ) (c : ℝ) : Measurable (hit u v a c) := by
  unfold hit ind arcI
  apply Measurable.ite _ measurable_const measurable_const
  have hm : Measurable (fun x : ℝ => Int.fract (c+x*a)) := by fun_prop
  exact (measurableSet_lt measurable_const hm).inter (measurableSet_le hm measurable_const)

lemma hit_bd (u v : ℝ) (a : ℤ) (c x : ℝ) : |hit u v a c x| ≤ 1 := by
  unfold hit ind; split <;> simp

lemma hit_mass (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < 1) (ha : a ≠ 0) (c : ℝ) :
    (∫ x, hit u v a c x ∂unit) = v-u := by
  let f := fun l => ind (arcI u v (c+l))
  have hf : Test f := by
    refine ⟨?_,?_,?_⟩
    · simpa [hit,f] using (show Measurable (fun x => hit u v 1 c x) from hit_meas u v 1 c)
    · intro x; simpa [hit,f] using hit_bd u v 1 c x
    · intro x n; simp [f,arcI,← add_assoc]
  have hi : Integrable (fun z : ℝ × ℝ => f (lin a 0 z)) (unit.prod unit) :=
    integr (hf.meas.comp (by unfold lin; fun_prop : Measurable (lin a 0))) (fun _ => hf.bound _)
  have h := uniform hf (show (a,(0:ℤ)) ≠ (0,0) by simp [ha])
  unfold square at h
  rw [integral_prod _ hi] at h
  have hm : (∫ l, f l ∂unit) = v-u := by
    simpa only [f,arcI,add_comm c] using (show
      (∫ l, ind (u < Int.fract (l+c) ∧ Int.fract (l+c) ≤ v) ∂unit) = v-u from Cond.arc_mass hu huv hv c)
  rw [hm] at h
  simpa [lin,f,hit] using h

lemma shift_exists (ha : a ≠ 0) (b : ℤ) (δ : ℝ) :
    ∃ t w : ℝ, δ < w ∧ w ≤ δ + (a.natAbs.gcd b.natAbs : ℝ)/a.natAbs ∧
      (∃ m : ℤ, t*a = m) ∧ ∃ n : ℤ, t*b = w+n := by
  let R := (a.natAbs.gcd b.natAbs : ℝ)/a.natAbs
  have pa := Int.natAbs_pos.mpr ha
  have pg := Nat.gcd_pos_of_pos_left b.natAbs pa
  have hr : 0 < R := by unfold R; positivity
  let k := ⌊δ / R⌋ + 1
  have hk : δ < (k:ℝ)*R := by
    rw [← div_lt_iff₀ hr]
    simp [k]
  have hk' : (k:ℝ)*R ≤ δ+R := by
    have h := (le_div_iff₀ hr).mp (Int.floor_le (δ/R))
    unfold k; push_cast; linarith
  have hsg : ∃ z : ℤ, (a:ℝ) = (z:ℝ)*a.natAbs := by
    rcases Int.natAbs_eq a with e|e
    · exact ⟨1,by simpa using (congrArg (fun n : ℤ => (n:ℝ)) e)⟩
    · exact ⟨-1,by simpa using (congrArg (fun n : ℤ => (n:ℝ)) e)⟩
  obtain ⟨z,hz⟩ := hsg
  have hg : (a.natAbs.gcd b.natAbs:ℝ) = (a:ℝ)*a.gcdA b + (b:ℝ)*a.gcdB b := by
    exact_mod_cast Int.gcd_eq_gcd_ab a b
  refine ⟨(k:ℝ)*a.gcdB b/a.natAbs, k*R,hk,hk',⟨k*a.gcdB b*z,?_⟩, -(k*z*a.gcdA b),?_⟩
  · push_cast; rw [hz]; field_simp
  · unfold R; push_cast; rw [hg,hz]; field_simp; ring
lemma saw {x w : ℝ} (hu : 0 ≤ u) (hv : v < 1) (hw : v-u < w) (hw' : 0 ≤ w) :
    ind (arcI u v x) ≤ w + Int.fract (v-(x+w)) - Int.fract (v-x) := by
  have he : ∀ y : ℝ, Int.fract (y-w) ≥ Int.fract y - w := by
    intro y
    have ht : (⌊y-w⌋:ℝ) ≤ ⌊y⌋ := by exact_mod_cast Int.floor_mono (sub_le_self y hw')
    unfold Int.fract
    linarith
  rw [← sub_sub]
  unfold ind
  split
  · rename_i h
    have h' : Int.fract (v-x) < w := by
      have hh : Int.fract (v-x) = v - Int.fract x := by
        have h1 := h.1
        have h2 := h.2
        rw [show v-x = (v-Int.fract x) - (⌊x⌋:ℝ) by unfold Int.fract; ring,
          Int.fract_sub_intCast,Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩]
      rw [hh]; linarith [h.1]
    have ht : ⌊v-x-w⌋ < ⌊v-x⌋ := by
      apply Int.floor_lt.mpr
      unfold Int.fract at h'; linarith
    have ht' : (⌊v-x-w⌋:ℝ) + 1 ≤ ⌊v-x⌋ := by exact_mod_cast ht
    unfold Int.fract; linarith
  · linarith [he (v-x)]


def auxF (u v : ℝ) (a b : ℤ) (c d x : ℝ) :=
  hit u v a c x * Int.fract (v-(d+x*b))

lemma joint (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < 1) (ha : a ≠ 0) (b : ℤ) (c d : ℝ) :
    (∫ x, hit u v a c x * hit u v b d x ∂unit) ≤
      (v-u + (a.natAbs.gcd b.natAbs:ℝ)/a.natAbs) * (v-u) := by
  obtain ⟨t,w,hw,hw',⟨m,hm⟩,n,hn⟩ := shift_exists ha b (v-u)
  let F := auxF u v a b c d
  have hper : Function.Periodic F 1 := by
    intro x
    simp only [F,auxF,hit,arcI,add_mul,one_mul,← add_assoc,Int.fract_add_intCast,
      ← sub_sub,Int.fract_sub_intCast]
  have hfm : Measurable F :=
    (hit_meas u v a c).mul (by fun_prop : Measurable fun x : ℝ => Int.fract (v-(d+x*b)))
  have hfb (x) : |F x| ≤ 1 := by
    unfold F auxF
    rw [abs_mul,abs_of_nonneg (Int.fract_nonneg (v-(d+x*b)))]
    exact (mul_le_mul (hit_bd u v a c x) (Int.fract_lt_one _).le (Int.fract_nonneg _) zero_le_one).trans (by norm_num)
  have h1 : Integrable F unit := integr hfm hfb
  have h2 : Integrable (fun x => F (x+t)) unit :=
    integr (hfm.comp (by fun_prop : Measurable fun x : ℝ => x+t)) (fun _ => hfb _)
  have h3 : Integrable (hit u v a c) unit := integr (hit_meas ..) (hit_bd u v a c)
  have h4 : Integrable (fun x => hit u v a c x * hit u v b d x) unit := by
    refine integr ((hit_meas ..).mul (hit_meas ..)) fun x => ?_
    rw [abs_mul]
    exact (mul_le_mul (hit_bd u v a c x) (hit_bd u v b d x) (abs_nonneg _) zero_le_one).trans (by norm_num)
  have he (x) : hit u v a c (x+t) = hit u v a c x := by
    simp only [hit,arcI,add_mul,hm,← add_assoc,Int.fract_add_intCast]
  have hb (x) : F (x+t) = hit u v a c x * Int.fract (v-(d+x*b+w)) := by
    unfold F auxF
    rw [he,add_mul,hn,← add_assoc,← add_assoc,← sub_sub,Int.fract_sub_intCast]
  have hle (x) : hit u v a c x * hit u v b d x ≤ w * hit u v a c x + F (x+t) - F x := by
    rw [hb]
    have hpos : 0 ≤ hit u v a c x := by unfold hit ind; split <;> norm_num
    have h := mul_le_mul_of_nonneg_left (saw (x := d+x*b) hu hv hw (by linarith)) hpos
    unfold hit at h
    unfold F auxF hit
    linarith only [h]
  have h5 : Integrable (fun x => w * hit u v a c x + F (x+t)) unit := (h3.const_mul w).add h2
  have h6 : Integrable (fun x => w * hit u v a c x + F (x+t) - F x) unit := h5.sub h1
  refine (integral_mono h4 h6 hle).trans ?_
  rw [integral_sub h5 h1,integral_add (h3.const_mul w) h2,
    integral_const_mul,hit_mass hu huv hv ha, translate F hper, add_sub_cancel_right]
  exact mul_le_mul_of_nonneg_right hw' (sub_nonneg.mpr huv)


theorem arc_pair (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < 1) :
    Pair unit (arcI u v) (v-u) := by
  intro a b ha hb c d
  let A := hit u v a c
  let B := hit u v b d
  let δ := v-u
  have hA : Integrable A unit := integr (hit_meas ..) (hit_bd u v a c)
  have hB : Integrable B unit := integr (hit_meas ..) (hit_bd u v b d)
  have hAB : Integrable (fun x => A x * B x) unit := by
    refine integr ((hit_meas ..).mul (hit_meas ..)) fun x => ?_
    rw [abs_mul]
    exact (mul_le_mul (hit_bd u v a c x) (hit_bd u v b d x) (abs_nonneg _) zero_le_one).trans (by norm_num)
  have ub : (∫ x, A x * B x ∂unit) ≤ (δ + kernel a.natAbs b.natAbs) * δ := by
    unfold kernel
    rcases le_total (a.natAbs:ℝ) (b.natAbs:ℝ) with h|h
    · rw [max_eq_right h,Nat.gcd_comm]
      simp_rw [mul_comm (A _) (B _)]
      exact joint hu huv hv hb a d c
    · rw [max_eq_left h]
      exact joint hu huv hv ha b c d
  have e : (fun x => term (arcI u v) δ a c x * term (arcI u v) δ b d x) =
      (fun x => A x*B x - δ*B x - A x*δ + δ*δ) := by
    funext x
    change (A x - δ)*(B x - δ) = _
    ring
  rw [e]
  have h1 : Integrable (fun x => A x*B x - δ*B x) unit := hAB.sub (hB.const_mul δ)
  have h2 : Integrable (fun x => A x*B x - δ*B x - A x*δ) unit := h1.sub (hA.mul_const δ)
  refine ⟨h2.add (integrable_const _),?_⟩
  rw [integral_add h2 (integrable_const _), integral_sub h1 (hA.mul_const δ),
    integral_sub hAB (hB.const_mul δ), integral_const_mul, integral_mul_const,
    show (∫ x, A x ∂unit) = δ from hit_mass hu huv hv ha c,
    show (∫ x, B x ∂unit) = δ from hit_mass hu huv hv hb d,
    integral_const,probReal_univ,one_smul]
  change _ ≤ δ * _
  linarith only [ub]

#print axioms arc_pair

end
end GN53.Full.Freq
