import Arc
import Parallel
namespace GN53.Full.Torus
noncomputable section
open MeasureTheory Project Finset Parallel
set_option maxHeartbeats 2500000
lemma ratio_orbit {n m : ℤ} (hn : 0 < n) (hm : 0 < m) (k : ℕ) :
    ∃ u : ℝ, ∃ i j : ℤ, u*n = i ∧ u*m = (k:ℝ)/num n m + j := by
  obtain ⟨hq,_,hc,he⟩ := reduce_ratio hn hm
  let a := num n m
  let b := num m n
  have eg : (1:ℝ) = a * (Nat.gcdA a b:ℝ) + b * (Nat.gcdB a b:ℝ) := by
    have hh := Nat.gcd_eq_gcd_ab a b
    rw [show a.gcd b = 1 from hc] at hh
    exact_mod_cast hh
  have e : (a:ℝ)*m=b*n := by exact_mod_cast he
  have na : (a:ℝ) ≠ 0 := by unfold a; positivity
  have nn : (n:ℝ) ≠ 0 := by positivity
  refine ⟨(k:ℝ)*Nat.gcdB a b/n, (k:ℤ)*Nat.gcdB a b,-((k:ℤ)*Nat.gcdA a b),?_,?_⟩
  · push_cast
    field_simp
  · change _ = (k:ℝ)/a + _
    push_cast
    field_simp
    linear_combination (k:ℝ)*(Nat.gcdB a b:ℝ)*e - (k:ℝ)*n*eg

variable {f g : ℝ → ℝ} {δ ε : ℝ} {n m : ℤ}

theorem unequal (h : Test f) (h' : Test g) (hnn : ∀ z, 0 ≤ f z)
    (hmass : (∫ l, f l ∂unit) = δ)
    (hgrid : ∀ q : ℕ, 0 < q → ∀ r : ℝ, (∑ k ∈ range q, g (r+(k:ℝ)/q)) ≤ q*ε+1)
    (hn : 0 < n) (hm : 0 < m) (c d : ℝ) :
    (∫ l, wave f n c l * wave g m d l ∂unit) ≤ δ*ε + δ / num n m := by
  let q := num n m
  have hq : 0 < q := (reduce_ratio hn hm).1
  have hshift := ratio_orbit hn hm
  let Y (k : ℕ) (l : ℝ) := wave f n c l * g (d+l*m+(k:ℝ)/q)
  have eq (k : ℕ) :
      (∫ l, Y k l ∂unit) = ∫ l, wave f n c l * wave g m d l ∂unit := by
    obtain ⟨u,i,j,hi,hj⟩ := hshift k
    have step (l : ℝ) : Y k l = wave f n c (l+u) * wave g m d (l+u) := by
      unfold Y wave
      rw [add_mul,add_mul,hi,hj,← add_assoc,← add_assoc,← add_assoc,h.period,h'.period]
    simp only [step]
    exact translate _ ((h.wave_ok n c).prod (h'.wave_ok m d)).per u
  have yi (k : ℕ) : Integrable (Y k) unit := by
    have e : Y k = fun l => wave f n c l * wave g m (d+(k:ℝ)/q) l := by
      funext l
      unfold Y wave
      rw [add_right_comm d]
    rw [e]
    exact ((h.wave_ok n c).prod (h'.wave_ok _ _)).int
  have bound (l : ℝ) :
      (∑ k ∈ range q, Y k l) ≤ wave f n c l * (q*ε+1) := by
    unfold Y
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hgrid q hq _) (hnn _)
  have hb := integral_mono (integrable_finsetSum _ (fun k _ => yi k))
    ((h.wave_ok n c).int.mul_const (q*ε+1)) bound
  rw [integral_finsetSum _ (fun k _ => yi k),integral_mul_const,average h hn.ne' c,hmass] at hb
  simp only [eq,sum_const,card_range,nsmul_eq_mul] at hb
  change _ ≤ δ*ε + δ/(q:ℝ)
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  apply (mul_le_mul_iff_right₀ hp).mp
  refine hb.trans_eq ?_
  field_simp
#print axioms unequal
end
end GN53.Full.Torus
