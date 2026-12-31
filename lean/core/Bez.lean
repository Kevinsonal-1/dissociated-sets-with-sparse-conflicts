import Freq
namespace GN53.Full.Torus
set_option maxHeartbeats 1800000
theorem orbit {n m : ℤ} (hn : n ≠ 0) (h : m.natAbs ≤ n.natAbs) :
    ∃ q : ℕ, 0 < q ∧ Freq.kernel n.natAbs m.natAbs = 1 / (q:ℝ) ∧
    ∀ k : ℕ, ∃ u : ℝ, ∃ i j : ℤ, u*n = i ∧ u*m = (k:ℝ)/q + j := by
  let g := Int.gcd n m
  have dn : g ∣ n.natAbs := Nat.gcd_dvd_left _ _
  obtain ⟨q,hq⟩ := dn
  have hq0 : 0 < q := by
    by_contra! hc
    have : q = 0 := by omega
    simp [this,hn] at hq
  have nh : (n.natAbs:ℝ) ≠ 0 := by simp [hn]
  have gg : (n.natAbs:ℝ) = (g:ℝ)*q := by exact_mod_cast hq
  have z : (g:ℝ) / n.natAbs = 1 / (q:ℝ) := by
    have hq' : (q:ℝ) ≠ 0 := by positivity
    exact (div_eq_div_iff nh hq').mpr (by rw [one_mul,gg])
  refine ⟨q,hq0,?_,?_⟩
  · unfold Freq.kernel
    rw [max_eq_left (by exact_mod_cast h : (m.natAbs:ℝ) ≤ n.natAbs)]
    exact z
  intro k
  have sn : (n.sign:ℝ)*(n.natAbs:ℝ) = n := by
    have hh := congrArg (fun z : ℤ => (z:ℝ)) (Int.sign_mul_natAbs n)
    simpa only [Int.cast_mul,Int.cast_natCast] using hh
  have be : (g:ℝ) = n*(Int.gcdA n m:ℝ)+m*(Int.gcdB n m:ℝ) := by
    exact_mod_cast Int.gcd_eq_gcd_ab n m
  refine ⟨(k:ℝ)*Int.gcdB n m/n.natAbs, (k:ℤ)*Int.gcdB n m*n.sign,
    -((k:ℤ)*Int.gcdA n m*n.sign),?_,?_⟩
  · push_cast
    field_simp
    linear_combination - (k:ℝ) * (Int.gcdB n m:ℝ) * sn
  · push_cast
    rw [show (k:ℝ)/q = k*((g:ℝ)/n.natAbs) by rw [z];ring]
    field_simp
    linear_combination -(k:ℝ)*be + (k:ℝ)*(Int.gcdA n m:ℝ)*sn

#print axioms orbit
end GN53.Full.Torus
