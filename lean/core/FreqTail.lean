import FreqAbel
namespace GN53.Full.Freq
noncomputable section
open Finset
open Real Filter Asymptotics
open scoped Topology
variable {r n : ℕ} {s : Finset ℕ} {P : ℝ}

lemma tail_log {r : ℕ} (hr : 2 ≤ r) (hr' : 1 ≤ log r)
    (hs : ∀ p ∈ s, p.Prime ∧ r ≤ p) :
    ∑ p ∈ s, 1/((p:ℝ)*log p) ≤ 6 / log r := by
  let n := max r (s.sup id)
  have hn : r ≤ n := le_max_left _ _
  have h := abel (s := s) (w := fun p => 1/((p:ℝ)*(log p)^2)) (F := fun p => -(1/log p)) hn
    (fun p hp => ⟨(hs p hp).1,(hs p hp).2,(le_sup (f := id) hp).trans (le_max_right _ _)⟩)
    (fun i _ => by positivity) (by
      intro i j hi hij
      have hi' := hr.trans hi
      have := log_pos_nat hi'
      exact one_div_le_one_div_of_le (by positivity) (mul_le_mul (by exact_mod_cast hij)
        (pow_le_pow_left₀ this.le (log_le_log (by positivity) (by exact_mod_cast hij)) 2)
          (sq_nonneg _) (by positivity))) (by
      intro i hi
      push_cast
      have hi' := hr.trans hi
      have h1 := log_pos_nat hi'
      have h2 := log_le_log (show 0 < (i:ℝ) by positivity)
        (le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num))
      have h3 := h1.trans_le h2
      have h4 := (div_le_iff₀ (by positivity : (0:ℝ) < i+1)).mp (delta hi')
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right h4 h1.le, mul_le_mul_of_nonneg_left
        (show 0 ≤ (log ((i:ℝ)+1)-log i)^2 from sq_nonneg _) (by positivity : 0 ≤ (i:ℝ)+1)])
  have h1 := log_pos_nat hr
  have h2 := log_pos_nat (hr.trans hn)
  have ht : ((r:ℝ)+1)*(1/((r:ℝ)*log r^2)) ≤ 2/log r := by
    have hr2 : (2:ℝ) ≤ r := by exact_mod_cast hr
    field_simp
    nlinarith
  have e : ∑ p ∈ s, 1/((p:ℝ)*log p) = ∑ p ∈ s, log p * (1/((p:ℝ)*(log p)^2)) := by
    refine sum_congr rfl fun i hi => ?_
    have hi' := (hs i hi).1.two_le
    have := log_pos_nat hi'
    field_simp
  rw [e]
  refine h.trans ?_
  simp only [div_eq_mul_inv] at ht ⊢
  linarith only [ht,show 0 ≤ (log n)⁻¹ by positivity]

lemma far_tail (hP : 2 ≤ P) (hl : 1 ≤ log P)
    (hs : ∀ p ∈ s, p.Prime ∧ P^2 < (p:ℝ)) :
    ∑ p ∈ s, 1/((p:ℝ)*log (p/P)) ≤ 12/log P := by
  have hpos : 0 < P := by linarith
  have hc := Nat.le_ceil P
  have h2 : 2 ≤ ⌈P⌉₊ := by exact_mod_cast hP.trans hc
  have hlog := log_le_log hpos hc
  have h := tail_log (s := s) h2 (hl.trans hlog) (fun p hp => ⟨(hs p hp).1,
    Nat.ceil_le.mpr (by nlinarith [(hs p hp).2])⟩)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
  · rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    have pp := (hs p hp).1.pos
    have hh := log_le_log (by positivity) (hs p hp).2.le
    rw [log_pow] at hh
    push_cast at hh
    rw [log_div (by positivity) hpos.ne',← mul_div_assoc]
    have hpp : 0 < log (p:ℝ) := by linarith
    have hd : 0 < log (p:ℝ)-log P := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) p)]
  · rw [← mul_div_assoc,show (2:ℝ)*6=12 by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith) hlog
#print axioms far_tail

lemma mid_tail (hP : 2 ≤ P) (hl : 1 < log P)
    (hs : ∀ p ∈ s, p.Prime ∧ P * log P < (p:ℝ) ∧ (p:ℝ) ≤ P^2) :
    ∑ p ∈ s, 1/((p:ℝ)*log (p/P)) ≤ 7 / log (log P) := by
  have hpos : 0 < P := by linarith
  have hl' : 0 < log P := by linarith
  have hh := log_pos hl
  have hn : 2 ≤ ⌊P^2⌋₊ := Nat.le_floor (by push_cast; nlinarith)
  have h := sum_log_div (s := s) hn (fun p hp => ⟨(hs p hp).1,Nat.le_floor (hs p hp).2.2⟩)
  have hlog := log_le_log (show 0 < (⌊P^2⌋₊:ℝ) by positivity) (Nat.floor_le (sq_nonneg P))
  rw [log_pow] at hlog
  push_cast at hlog
  apply le_of_mul_le_mul_right _ (mul_pos hl' hh)
  rw [sum_mul]
  refine le_trans (sum_le_sum fun p hp => ?_) (h.trans ?_)
  · obtain ⟨hp,hm,_⟩ := hs p hp
    have hpp : (0:ℝ) < p := by exact_mod_cast hp.pos
    have hpl := log_le_log hpos ((lt_mul_of_one_lt_right hpos hl).trans hm).le
    have hlp := log_le_log hl' (show log P ≤ p/P by rw [le_div_iff₀ hpos,mul_comm]; exact hm.le)
    have hpp' := hh.trans_le hlp
    rw [div_mul_eq_mul_div,one_mul,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul hpl hlp hh.le (hl'.trans_le hpl).le)
      hpp.le) (le_of_eq (by ring))
  · rw [mul_comm (log P),← mul_assoc,div_mul_cancel₀ _ hh.ne']
    linarith

theorem tail_estimate (hP : 2 ≤ P) (hl : 1 < log P)
    (hs : ∀ p ∈ s, p.Prime ∧ P * log P < (p:ℝ)) :
    ∑ p ∈ s, 1/((p:ℝ)*log (p/P)) ≤ 7/log (log P) + 12/log P := by
  rw [← sum_filter_add_sum_filter_not s (fun p => (p:ℝ) ≤ P^2)]
  refine add_le_add (mid_tail hP hl ?_) (far_tail hP hl.le ?_)
  · intro p hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    exact ⟨(hs p ha).1,(hs p ha).2,hb⟩
  · intro p hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    exact ⟨(hs p ha).1,lt_of_not_ge hb⟩

theorem tail_limit (S : ℝ → Finset ℕ)
    (hs : ∀ᶠ P : ℝ in atTop, ∀ p ∈ S P, p.Prime ∧ P * log P < (p:ℝ)) :
    Tendsto (fun P => ∑ p ∈ S P, 1/((p:ℝ)*log (p/P))) atTop (𝓝 0) := by
  have hl := Real.tendsto_log_atTop
  have h := (tendsto_const_nhds (x := (7:ℝ))).div_atTop (hl.comp hl)
  have h' := (tendsto_const_nhds (x := (12:ℝ))).div_atTop hl
  have hut := h.add h'
  rw [zero_add] at hut
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hut ?_ ?_
  · filter_upwards [hs,eventually_ge_atTop 2,hl.eventually (eventually_gt_atTop 1)] with P hS hP hp
    refine sum_nonneg fun p hmem => ?_
    have hp' : 0 < P := by linarith
    have hlog := log_pos ((one_lt_div hp').mpr ((lt_mul_of_one_lt_right hp' hp).trans (hS p hmem).2))
    positivity
  · filter_upwards [hs,eventually_ge_atTop 2,hl.eventually (eventually_gt_atTop 1)] with P hS hP hp
    exact tail_estimate hP hp hS

#print axioms tail_limit

end
end GN53.Full.Freq
