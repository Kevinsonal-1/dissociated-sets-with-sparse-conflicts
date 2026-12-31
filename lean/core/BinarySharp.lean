import Words
namespace GN53.Full
open Finset
noncomputable section
set_option maxHeartbeats 1600000

lemma binary_pair {x y : ℝ} (hx : 2 ≤ x) (hy : 2 ≤ y)
    (hg : x ≠ y → 1 ≤ |x-y|) : Sep 1 {x,y} := by
  by_cases he : x = y
  · subst y
    simp only [insert_eq_of_mem (mem_singleton_self x)]
    intro c _ hn
    have hz : c x ≠ 0 := by simpa using hn
    have hc : (1:ℝ) ≤ |(c x:ℝ)| := by
      exact_mod_cast (show (1:ℤ) ≤ |c x| by have ht := abs_pos.mpr hz; omega)
    rw [sum_singleton,abs_mul]
    exact one_le_mul_of_one_le_of_one_le hc (by linarith [le_abs_self x])
  have h := hg he
  intro c hc hn
  have h0 : c x ≠ 0 ∨ c y ≠ 0 := by simpa using hn
  have cx : -1 ≤ c x ∧ c x ≤ 1 := by simpa using abs_le.mp (hc x (by simp))
  have cy : -1 ≤ c y ∧ c y ≤ 1 := by simpa using abs_le.mp (hc y (by simp))
  rw [sum_insert (by simp [he]),sum_singleton]
  by_contra! lt
  obtain ⟨hl,hr⟩ := abs_lt.mp lt
  generalize c x = i at cx h0 hl hr
  generalize c y = j at cy h0 hl hr
  obtain ⟨il,iu⟩ := cx
  obtain ⟨jl,ju⟩ := cy
  interval_cases i <;> interval_cases j <;> norm_num at h0 <;> norm_num at hl <;>
    norm_num at hr <;> rcases le_abs.mp h with h|h <;> linarith

theorem binary_exact :
    ∃ K d₀ : ℕ, 1 ≤ K ∧ ∀ d D : ℕ, d₀ ≤ d → K*2^d ≤ (d-1)*(D+1)+1 →
      ∀ m : ℕ, Threshold 1 d D m ↔ (d-1)*(D+1) < m := by
  obtain ⟨K,t,hK,h⟩ := fullReduction (B:=1) (by decide) 0
  refine ⟨K,max t 1,hK,?_⟩
  intro d D hd he m
  constructor
  · intro ht
    by_contra! le
    obtain ⟨Q,N,ins,card,bad⟩ := blocks (d-1) D
    have e : d-1+1 = d := by omega
    rw [e] at bad
    exact bad 1 (ht Q N ins (le.trans card.ge))
  · intro lt Q N ins hm
    have hw := lt.trans_le hm
    have hle : (d-1)*D ≤ Q.card := by rw [Nat.mul_add,Nat.mul_one] at hw; omega
    apply (h Q N D d ins ((le_max_left _ _).trans hd) (show K*2^d ≤ Q.card by omega)
      (by simpa using Nat.mul_le_mul_left (d^2) hle)).mpr
    obtain ⟨s,hs,hc,hf⟩ := greedy_free ins d Q Subset.rfl (Or.inr hw)
    obtain ⟨X,hX,band⟩ := ins.band
    refine ⟨s,hs,hc,hf,?_⟩
    intro x hx y hy
    exact binary_pair (hX.trans (band x (hs hx)).1) (hX.trans (band y (hs hy)).1)
      (ins.dist x (hs hx) y (hs hy))

theorem all_base_bounds {B : ℕ} (hb : 1 ≤ B) :
    ∃ K d₀ : ℕ, 1 ≤ K ∧ ∀ d D : ℕ, d₀ ≤ d →
      (∀ m, Threshold B d D m → (d-1)*(D+1) < m) ∧
      Threshold B d D (max (K*(B+1)^d) ((d-1)*D + D / d^2 + 1)) := by
  obtain ⟨K,t,hK,h⟩ := linear hb
  refine ⟨K,max t 1,hK,?_⟩
  intro d D hd
  have dp : 0 < d := by omega
  constructor
  · intro m ht
    by_contra! le
    obtain ⟨Q,N,ins,card,bad⟩ := blocks (d-1) D
    have e : d-1+1 = d := by omega
    rw [e] at bad
    exact bad B (ht Q N ins (le.trans card.ge))
  · intro Q N ins hm
    apply h Q N D d ins ((le_max_left _ _).trans hd) ((le_max_left _ _).trans hm)
    have hsize := (le_max_right _ _).trans hm
    have hq : D < (D/d^2+1)*d^2 :=
      (Nat.div_lt_iff_lt_mul (by positivity : 0 < d^2)).mp (Nat.lt_succ_self _)
    rw [Nat.mul_comm _ (d^2)] at hq
    unfold Room
    apply le_trans _ (Nat.mul_le_mul_left (d^2) hsize)
    rw [Nat.add_assoc,Nat.mul_add]
    exact Nat.add_le_add_left hq.le _

#print axioms binary_exact
#print axioms all_base_bounds
end
end GN53.Full
