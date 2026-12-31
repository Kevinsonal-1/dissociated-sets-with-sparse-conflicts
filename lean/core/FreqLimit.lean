import FreqCompare
namespace GN53.Full.Freq
noncomputable section
open Finset
/- Adapted from the local PeelBound and PeelFinal proofs. The comparison
is for the particular product cost, uniformly up to the chosen scale. -/
open Real Filter Asymptotics
open GN53.Full.Peel (loss weight roots tail count_small layers_small)
variable {ε R S : ℝ} {M k : ℕ}

theorem log_best_loss (hM : 0 < M) (he : 0 < ε) (hu : ε ≤ 1)
    (hR : 4096 ≤ ε^2 * R) (hr : 1 ≤ R) (hs : R < S)
    (hk : R * M ≤ S ^ (2^k : ℕ)) :
    log (best M) ≤ Peel.loss M k ε R S := by
  have hr' : 0 < R := by linarith
  let t := Peel.primes M R
  let A := t.filter fun p : ℕ => (p:ℝ) ≤ S
  have hp (p) (h : p ∈ t) := Nat.mem_primesLE.mp h
  have sub : A ⊆ Nat.primesLE ⌊S⌋₊ := fun p h => Nat.mem_primesLE.mpr
    ⟨Nat.le_floor (mem_filter.mp h).2,(hp p (mem_filter.mp h).1).2⟩
  have hc := card_le_card sub
  rw [Nat.primesLE_card_eq_primeCounting] at hc
  have hsmall : ∑ p ∈ A, weight ε R S p ≤ 32 * √(Nat.primeCounting ⌊S⌋₊ : ℝ) := by
    have h := roots A (fun p h => (hp p (mem_filter.mp h).1).2.pos)
    have hn := Real.sqrt_le_sqrt (show (A.card:ℝ) ≤ Nat.primeCounting ⌊S⌋₊ by exact_mod_cast hc)
    refine le_trans (sum_le_sum (g := fun p => 16 * rate p)
      (fun p ha => by rw [weight,ite_eq_left (mem_filter.mp ha).2])) ?_
    rw [← mul_sum]
    linarith
  have hlarge := tail he hr hs k le_rfl (t.filter fun p : ℕ => ¬(p:ℝ) ≤ S) (by
    intro p h
    obtain ⟨ha,hb⟩ := mem_filter.mp h
    exact ⟨(hp p ha).2,lt_of_not_ge hb,(Nat.le_floor_iff (by positivity)).mp (hp p ha).1 |>.trans hk⟩)
  refine (log_best_budget hM he hu hR hr' hs.le).trans ?_
  unfold Peel.loss Peel.budget
  rw [← sum_filter_add_sum_filter_not t (fun p : ℕ => (p:ℝ) ≤ S)]
  unfold A at hsmall
  linarith only [hsmall,hlarge]

theorem eventual_uniform {B : ℕ} (hb : 1 < B) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t : ℕ in atTop, ∀ M : ℕ, 0 < M → M ≤ B^t → log (best M) ≤ η * √(t:ℝ) := by
  have hb' : (1:ℝ) < B := by exact_mod_cast hb
  have hlog := Real.log_pos hb'
  let a := η / 4
  let d := a / log B
  let C := 4096 / d^2
  let D := exp (512 / (a*d)) * C
  have ha : 0 < a := by unfold a; positivity
  have hd : 0 < d := by unfold d; positivity
  have hc : 0 < C := by unfold C; positivity
  have hcd : C < D := lt_mul_of_one_lt_left hc (Real.one_lt_exp_iff.mpr (by positivity))
  have hD := hc.trans hcd
  have hu : Tendsto (fun t : ℕ => C*t) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  filter_upwards [count_small hD ha,layers_small ha,hu.eventually (eventually_ge_atTop (B:ℝ)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (d^2)),eventually_gt_atTop 0]
      with t hcount hk hbase ht ht'
  have htp : (0:ℝ) < t := by exact_mod_cast ht'
  have hrs := mul_lt_mul_of_pos_right hcd htp
  have hcr : 1 ≤ C * t := hb'.le.trans hbase
  have hds := hcr.trans hrs.le
  have hsq := Real.sq_sqrt htp.le
  have hrt := Real.sqrt_pos.mpr htp
  have h1 : d / √(t:ℝ) ≤ 1 := by
    rw [div_le_iff₀ hrt,one_mul]
    exact le_of_sq_le_sq (le_trans ht hsq.ge) hrt.le
  have h2 : 4096 ≤ (d / √(t:ℝ))^2 * (C*t) := by
    rw [div_pow,hsq]
    unfold C
    exact le_of_eq (by field_simp)
  have h3 : C * t * ((B^t:ℕ):ℝ) ≤ (D*t) ^ (2^(Nat.log 2 t + 1) : ℕ) := by
    rw [Nat.cast_pow]
    calc
      _ ≤ D*t * (D*t)^t := mul_le_mul hrs.le
          (pow_le_pow_left₀ (by positivity) (le_trans hbase hrs.le) _) (by positivity) (by positivity)
      _ = (D*t)^(t+1) := (pow_succ' _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hds (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) t)
  intro M hM hle
  have h := log_best_loss hM (div_pos hd hrt) h1 h2 hcr hrs
    ((mul_le_mul_of_nonneg_left (by exact_mod_cast hle : (M:ℝ) ≤ ((B^t:ℕ):ℝ)) (by positivity : 0 ≤ C*t)).trans h3)
  have first : d / √(t:ℝ) * log ((B^t:ℕ):ℝ) = a * √(t:ℝ) := by
    rw [Nat.cast_pow,Real.log_pow]
    unfold d
    field_simp [hlog.ne']
    nlinarith
  have last : 512 / (d / √(t:ℝ) * log (D*t/(C*t))) = a * √(t:ℝ) := by
    have e : D*t/(C*t) = exp (512 / (a*d)) := by
      unfold D
      rw [mul_assoc,mul_div_cancel_right₀ _ (by positivity)]
    rw [e,Real.log_exp]
    field_simp
  refine h.trans ?_
  have ha' := mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) (by exact_mod_cast hle : (M:ℝ) ≤ ((B^t:ℕ):ℝ)))
    (by positivity : 0 ≤ d / √(t:ℝ))
  rw [first] at ha'
  unfold Peel.loss
  rw [last,show η = 4*a by unfold a; ring]
  linarith only [hcount,hk,ha']

#print axioms eventual_uniform

theorem log_best :
    (fun M : ℕ => log (best M)) =o[atTop] (fun M : ℕ => √(log M)) := by
  apply Asymptotics.isLittleO_iff.mpr
  intro η hη
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (eventual_uniform (show 1 < (2:ℕ) by norm_num) (show 0 < η / 2 by positivity))
  filter_upwards [eventually_ge_atTop (2^N),eventually_ge_atTop 2] with M hm hm'
  have hM : 0 < M := by omega
  have hn : N ≤ Nat.log 2 M := (Nat.le_log_iff_pow_le (by norm_num) hM.ne').mpr hm
  have h := hN (Nat.log 2 M + 1) (by omega) M hM
    (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) M).le
  have h2 : (2:ℝ) ≤ M := by exact_mod_cast hm'
  have hlog := log_le_log (by norm_num) h2
  have hpow : (2:ℝ)^Nat.log 2 M ≤ M := by exact_mod_cast Nat.pow_log_le_self 2 hM.ne'
  have ht := log_le_log (by positivity) hpow
  rw [Real.log_pow] at ht
  have hsq : √((↑(Nat.log 2 M + 1 : ℕ)):ℝ) ≤ 2 * √(log M) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by linarith [Real.log_two_gt_d9])]
    push_cast
    nlinarith [Real.log_two_gt_d9,Nat.cast_nonneg (α := ℝ) (Nat.log 2 M)]
  rw [Real.norm_of_nonneg (log_nonneg (best_ge hM)),Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact h.trans ((mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ η/2)).trans_eq (by ring))

theorem log_best_pow {B : ℕ} (hb : 1 < B) :
    (fun t : ℕ => log (best (B^t))) =o[atTop] (fun t : ℕ => √(t:ℝ)) := by
  apply Asymptotics.isLittleO_iff.mpr
  intro η hη
  filter_upwards [eventual_uniform hb hη] with t ht
  have hB := pow_pos (by omega : 0 < B) t
  rw [Real.norm_of_nonneg (Real.log_nonneg (best_ge hB)),Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact ht _ hB le_rfl

#print axioms log_best
#print axioms log_best_pow

end
end GN53.Full.Freq
