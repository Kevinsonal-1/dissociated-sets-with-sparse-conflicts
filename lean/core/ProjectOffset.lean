import ProjectIntegral
import Torus
namespace GN53.Full.Project
noncomputable section
open MeasureTheory Torus
open scoped Classical
set_option maxHeartbeats 2000000

lemma dot_uniform (a b : ℤ) (hn : (a,b) ≠ (0,0)) (f : ℝ → ℝ)
    (hm : Measurable f) (hb : ∀ z, |f z| ≤ 1) (hp : Function.Periodic f 1) :
    (∫ z, f (z.1*a+z.2*b) ∂square) = ∫ x, f x ∂Torus.unit := by
  obtain ⟨c,d,hcd⟩ : ∃ c d : ℝ, c*a+d*b = 1 := by
    by_cases h : a = 0
    · have h' : b ≠ 0 := fun e => hn (by simp [h,e])
      exact ⟨0,(b:ℝ)⁻¹,by simp [h']⟩
    exact ⟨(a:ℝ)⁻¹,0,by simp [h]⟩
  let g := fun z : ℝ × ℝ => f (z.1*a+z.2*b)
  have hg : Measurable g := hm.comp (by fun_prop : Measurable (fun z : ℝ × ℝ => z.1*a+z.2*b))
  have ha (u v : ℝ) : g (u+1,v) = g (u,v) := by
    change f ((u+1)*a+v*b) = f (u*a+v*b)
    rw [show (u+1)*a+v*b = u*a+v*b+(a:ℝ) by ring]
    simpa using (hp.zsmul a) (u*a+v*b)
  have he (u v : ℝ) : g (u,v+1) = g (u,v) := by
    change f (u*a+(v+1)*b) = f (u*a+v*b)
    rw [show u*a+(v+1)*b = u*a+v*b+(b:ℝ) by ring]
    simpa using (hp.zsmul b) (u*a+v*b)
  have h1 (l : ℝ) : (∫ z, f (l+(z.1*a+z.2*b)) ∂square) = ∫ z, g z ∂square := by
    refine Eq.trans ?_ (move g hg (fun _ => hb _) ha he (l*c) (l*d))
    apply integral_congr_ae
    filter_upwards with z
    unfold g
    congr 1
    linear_combination -l * hcd
  have hi : Integrable (fun z : ℝ × (ℝ × ℝ) => f (z.1+(z.2.1*a+z.2.2*b)))
      (Torus.unit.prod square) := integr (hm.comp (by fun_prop :
        Measurable (fun z : ℝ × (ℝ × ℝ) => z.1+(z.2.1*a+z.2.2*b)))) (fun _ => hb _)
  have sw : (∫ l, (∫ z, f (l+(z.1*a+z.2*b)) ∂square) ∂Torus.unit) =
      ∫ z, (∫ l, f (l+(z.1*a+z.2*b)) ∂Torus.unit) ∂square :=
    integral_integral_swap hi
  simp only [h1,translate f hp] at sw
  simpa [g] using sw

def near (η r : ℝ) := ind (∃ n : ℤ, |r+n| < η)

lemma near_period (η : ℝ) : Function.Periodic (near η) 1 := by
  intro r
  unfold near
  congr 1
  apply propext
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n+1,by push_cast; rwa [show r+((n:ℝ)+1) = r+1+n by ring]⟩
  · rintro ⟨n,h⟩
    exact ⟨n-1,by push_cast; rwa [show r+1+((n:ℝ)-1) = r+n by ring]⟩

lemma near_meas (η : ℝ) : Measurable (near η) := by
  unfold near ind
  refine Measurable.ite ?_ measurable_const measurable_const
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro n
  apply measurableSet_lt _ measurable_const
  fun_prop

lemma near_le (η r : ℝ) : |near η r| ≤ 1 := by unfold near ind; split <;> norm_num

lemma near_int {η : ℝ} (hη : 0 ≤ η) (hu : 2*η ≤ 1) :
    (∫ x, near η x ∂Torus.unit) ≤ 2*η := by
  have h := (near_period η).intervalIntegral_add_eq (-η) 0
  rw [intervalIntegral.integral_of_le (by linarith : -η ≤ -η+1),
      intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 0+1),zero_add] at h
  unfold Torus.unit
  rw [← h]
  let S := Set.Ioc (-η) (-η+1)
  let T := Set.Ioc (-η) η
  have hs : T ⊆ S := Set.Ioc_subset_Ioc_right (by linarith)
  have hi : Integrable (near η) (volume.restrict S) := integr (near_meas η) (near_le η)
  have hi' : Integrable (T.indicator (fun _ => (1:ℝ))) (volume.restrict S) :=
    (integrable_const _).indicator measurableSet_Ioc
  have ub : (∫ x in S, T.indicator (fun _ => (1:ℝ)) x) = 2*η := by
    rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_self_of_subset_left hs]
    simp [T,Real.volume_real_Ioc, max_eq_left (by linarith : 0 ≤ η + η)]
    linarith
  apply le_trans _ ub.le
  apply integral_mono_ae hi hi'
  filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet S)] with x hx
  obtain ⟨hx1,hx2⟩ := hx
  unfold near ind
  split
  · rename_i h
    obtain ⟨n,hn⟩ := h
    have a := (abs_lt.mp hn).1
    have b := (abs_lt.mp hn).2
    have n1 : (-1:ℤ) < n := by exact_mod_cast (show (-1:ℝ) < n by linarith)
    have n2 : n < (1:ℤ) := by exact_mod_cast (show (n:ℝ) < 1 by linarith)
    have e : n = 0 := by omega
    rw [e,Int.cast_zero,add_zero] at b
    rw [Set.indicator_of_mem (show x ∈ T from ⟨hx1,b.le⟩)]
  · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem risk_square {η : ℝ} (hη : 0 ≤ η) (hu : 2*η ≤ 1)
    (a b : ℤ) (hn : (a,b) ≠ (0,0)) : risk square η a b ≤ 2*η :=
  (dot_uniform a b hn (near η) (near_meas η) (near_le η) (near_period η)).le.trans
    (near_int hη hu)

theorem risk_eps (B F : ℕ) (a b : ℤ) (hn : (a,b) ≠ (0,0)) :
    risk square (eps B F) a b ≤ 2*eps B F := by
  apply risk_square (eps_pos B F).le _ a b hn
  have : (1:ℝ) ≤ (2*(B:ℝ)+1)^F := one_le_pow₀ (by simp)
  unfold eps
  field_simp
  linarith

#print axioms risk_eps

variable {B t F L : ℕ} {R P : Finset ℝ} (w : Marks B R)
    {N : ℝ → Finset ℝ} {q : ℝ}

theorem square_pools (hb : 1 ≤ B) (ht : 4 ≤ t) (hp : P.card ≤ (2*B+1)^F)
    (cut : L ≤ t) (hq : 0 ≤ q) (mass : ∀ i < t, 0 < (w.pool i).card)
    (hit : ∀ i < t, ∀ x ∈ w.pool i,
      (∫ z, ind (x ∈ w.hits t (eps B F) z i) ∂square) = width B t (eps B F) i)
    (k : ℕ → ℕ → ℝ → ℝ → ℝ)
    (nn : ∀ i j x y, 0 ≤ k i j x y)
    (corr : ∀ j < t, ∀ i, (i = j ∨ i < j ∧ j < L) →
      ∀ x ∈ w.pool i, ∀ y ∈ w.pool j,
      (∫ z, ind (x ∈ w.hits t (eps B F) z i) * ind (y ∈ w.hits t (eps B F) z j) ∂square) ≤
        width B t (eps B F) i * width B t (eps B F) j + k i j x y)
    (joint : ∀ i < t, ∀ x ∈ w.pool i, ∀ j < t, L ≤ j → i < j →
      (∫ z, ind (x ∈ w.hits t (eps B F) z i ∧
        overload N (w.hits t (eps B F)) (w.mean F t) t x j z) ∂square) ≤ width B t (eps B F) i*q)
    (small : budget (w.mean F t) (fun i => pairs (k i i) (w.pool i) (w.pool i))
      (costs w F t N k) L t q < 7/8) :
    Nonempty (Pools B t N R P) := by
  exact of_integrals w square hb ht hp cut hq mass (risk_eps B F) hit k nn corr joint small

#print axioms square_pools

end
end GN53.Full.Project
