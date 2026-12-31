import FreqGram
namespace GN53.Full.Freq
noncomputable section
open Finset

def primeK (p i j : ℕ) : ℝ := (1 / Real.sqrt p) ^ (Nat.dist i j)
def val (p a : ℕ) := a.factorization p
def strip (p a : ℕ) := ordCompl[p] a
def piece (p : ℕ) (s : Finset ℕ) (i : ℕ) :=
  (s.filter fun a => val p a = i).image (strip p)

variable {a b p i j : ℕ}
lemma gcd_strip (ha : a ≠ 0) (hb : b ≠ 0) (p : ℕ) :
    strip p (a.gcd b) = (strip p a).gcd (strip p b) := by
  unfold strip
  apply Nat.eq_of_factorization_eq
    (Nat.ordCompl_pos p (Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha)).ne').ne'
    (Nat.gcd_pos_of_pos_left _ (Nat.ordCompl_pos p ha)).ne'
  intro l
  rw [Nat.factorization_ordCompl, Nat.factorization_gcd ha hb,
    Nat.factorization_gcd (Nat.ordCompl_pos p ha).ne' (Nat.ordCompl_pos p hb).ne',
    Nat.factorization_ordCompl,Nat.factorization_ordCompl]
  by_cases e : l = p
  · subst l; simp
  · simp [Finsupp.erase_ne e]

lemma factor_real (p a : ℕ) :
    (a:ℝ) = (Real.sqrt p) ^ (val p a + val p a) * (strip p a : ℝ) := by
  rw [← two_mul, pow_mul, Real.sq_sqrt (by positivity)]
  exact_mod_cast (Nat.ordProj_mul_ordCompl_eq_self a p).symm

lemma sqrt_factor (p a : ℕ) :
    Real.sqrt a = (Real.sqrt p) ^ (val p a) * Real.sqrt (strip p a) := by
  conv_lhs => rw [factor_real p a,← two_mul,pow_mul',Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]

lemma split_ratio (ha : a ≠ 0) (hb : b ≠ 0) (hp : p.Prime) :
    (a.gcd b:ℝ) / Real.sqrt ((a:ℝ)*b) =
      primeK p (val p a) (val p b) *
      (((strip p a).gcd (strip p b):ℝ) / Real.sqrt ((strip p a:ℝ)*strip p b)) := by
  have he : val p (a.gcd b) = min (val p a) (val p b) := by
    simp [val,Nat.factorization_gcd ha hb]
  have hm : val p a + val p b =
      Nat.dist (val p a) (val p b) +
      (val p (a.gcd b) + val p (a.gcd b)) := by rw [he]; unfold Nat.dist; omega
  have hn : 0 < Real.sqrt (p:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    sqrt_factor p a, sqrt_factor p b, factor_real p (a.gcd b), gcd_strip ha hb,
    mul_mul_mul_comm ((Real.sqrt p) ^ val p a), ← pow_add, hm, pow_add _ (Nat.dist _ _) _, primeK,div_pow,one_pow]
  rw [mul_comm ((Real.sqrt p) ^ Nat.dist _ _),mul_assoc, mul_div_mul_left _ _
    (by positivity : (Real.sqrt p) ^ (val p (a.gcd b) + val p (a.gcd b)) ≠ 0)]
  ring

lemma inj_strip (s : Finset ℕ) (p i : ℕ) :
    Set.InjOn (strip p) ↑(s.filter fun a => val p a = i) := by
  intro a ha b hb he
  have e : a.factorization p = b.factorization p :=
    (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
  exact (Nat.ordProj_mul_ordCompl_eq_self a p).symm.trans
    ((congrArg₂ (· * ·) (congrArg (p ^ ·) e) he).trans (Nat.ordProj_mul_ordCompl_eq_self b p))
lemma piece_count (p : ℕ) (s : Finset ℕ) (i : ℕ) :
    (piece p s i).card = (s.filter fun a => val p a = i).card :=
  card_image_of_injOn (inj_strip s p i)

lemma split_energy {s : Finset ℕ} (hs : ∀ a ∈ s, 0 < a) (hp : p.Prime) :
    energy s s = ∑ i ∈ s.image (val p), ∑ j ∈ s.image (val p),
      primeK p i j * energy (piece p s i) (piece p s j) := by
  let I := s.image (val p)
  have hv : ∀ a ∈ s, val p a ∈ I := fun a ha => mem_image_of_mem _ ha
  unfold energy piece
  rw [← sum_fiberwise_of_maps_to hv]
  refine sum_congr rfl fun i _ => ?_
  simp only [sum_image (inj_strip s p _),mul_sum]
  rw [sum_comm (s := s.image (val p))]
  refine sum_congr rfl fun a ha => ?_
  rw [← sum_fiberwise_of_maps_to hv]
  refine sum_congr rfl fun j _ => sum_congr rfl fun b hb => ?_
  obtain ⟨ha,ea⟩ := mem_filter.mp ha
  obtain ⟨hb,eb⟩ := mem_filter.mp hb
  rw [split_ratio (hs a ha).ne' (hs b hb).ne' hp,ea,eb]

#print axioms split_energy

end
end GN53.Full.Freq
