import Freq
namespace GN53.Full.Freq
open Finset
noncomputable section

def coord (a d : ℕ) : ℝ :=
  if d ∣ a then Real.sqrt (Nat.totient d) / Real.sqrt a else 0

def energy (s t : Finset ℕ) : ℝ :=
  ∑ a ∈ s, ∑ b ∈ t, (a.gcd b : ℝ) / Real.sqrt ((a:ℝ)*b)

lemma gram {a b : ℕ} {T : Finset ℕ} (ha : 0 < a) (ht : a.divisors ⊆ T) :
    (a.gcd b : ℝ) / Real.sqrt ((a:ℝ)*b) = ∑ d ∈ T, coord a d * coord b d := by
  have hp := Nat.gcd_pos_of_pos_left b ha
  have sub : (a.gcd b).divisors ⊆ T := fun d hd =>
    ht (Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors hd) (Nat.gcd_dvd_left a b),ha.ne'⟩)
  have e : (a.gcd b : ℝ) = ∑ d ∈ (a.gcd b).divisors, (Nat.totient d : ℝ) := by
    exact_mod_cast (Nat.sum_totient (a.gcd b)).symm
  rw [e, sum_div,Real.sqrt_mul (by positivity)]
  refine Eq.trans (sum_congr rfl ?_) (sum_subset sub ?_)
  · intro d hd
    have h := Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors hd)
    simp only [coord,ite_eq_left h.1,ite_eq_left h.2, div_mul_div_comm,Real.mul_self_sqrt
      (Nat.cast_nonneg (Nat.totient d))]
  · intro d _ hd
    unfold coord
    split_ifs with h k
    · exact (hd (Nat.mem_divisors.mpr ⟨Nat.dvd_gcd h k,hp.ne'⟩)).elim
    all_goals simp

lemma energy_eq {s : Finset ℕ} (t T : Finset ℕ)
    (hp : ∀ a ∈ s, 0 < a) (ht : ∀ a ∈ s, a.divisors ⊆ T) :
    energy s t = ∑ d ∈ T, (∑ a ∈ s, coord a d) * (∑ b ∈ t, coord b d) := by
  unfold energy
  simp only [sum_mul]
  rw [sum_comm (s := T)]
  refine sum_congr rfl fun a ha => ?_
  simp only [mul_sum]
  rw [sum_comm (s := T)]
  exact sum_congr rfl fun b _ => gram (hp a ha) (ht a ha)

theorem cross {s t : Finset ℕ} (hs : ∀ a ∈ s, 0 < a) (ht : ∀ a ∈ t, 0 < a) :
    (energy s t)^2 ≤ energy s s * energy t t := by
  let T := (s ∪ t).biUnion Nat.divisors
  have h1 : ∀ a ∈ s, a.divisors ⊆ T :=
    fun a ha _ hd => mem_biUnion.mpr ⟨a,mem_union_left _ ha,hd⟩
  have h2 : ∀ a ∈ t, a.divisors ⊆ T :=
    fun a ha _ hd => mem_biUnion.mpr ⟨a,mem_union_right _ ha,hd⟩
  rw [energy_eq t T hs h1,energy_eq s T hs h1,energy_eq t T ht h2]
  simp only [← sq]
  exact sum_mul_sq_le_sq_mul_sq T (fun d => ∑ a ∈ s, coord a d) (fun d => ∑ a ∈ t, coord a d)

/-- Induction step after one prime has been stripped. The fibres need not
be disjoint after stripping. C is the common bound before normalization. -/
theorem layer_step {ι : Type*} {I : Finset ι} {S : ι → Finset ℕ}
    {K : ι → ι → ℝ} {x : ι → ℝ} {C L : ℝ}
    (hp : ∀ i ∈ I, ∀ a ∈ S i, 0 < a)
    (hk : ∀ i ∈ I, ∀ j ∈ I, 0 ≤ K i j)
    (hc : 0 ≤ C) (hx : ∀ i ∈ I, 0 ≤ x i)
    (hf : ∀ i ∈ I, energy (S i) (S i) ≤ C * (x i)^2)
    (hl : ∑ i ∈ I, ∑ j ∈ I, K i j * (x i * x j) ≤ L) :
    ∑ i ∈ I, ∑ j ∈ I, K i j * energy (S i) (S j) ≤ C * L := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl hc)
  simp only [mul_sum]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  rw [mul_left_comm C]
  apply mul_le_mul_of_nonneg_left _ (hk i hi j hj)
  have xi := hx i hi
  have xj := hx j hj
  have hnn : 0 ≤ energy (S j) (S j) := by
    unfold energy
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  apply le_of_sq_le_sq _ (by positivity)
  refine (cross (hp i hi) (hp j hj)).trans ?_
  refine (mul_le_mul (hf i hi) (hf j hj) hnn (by positivity)).trans ?_
  exact le_of_eq (by ring)

#print axioms layer_step
#print axioms cross
end
end GN53.Full.Freq
