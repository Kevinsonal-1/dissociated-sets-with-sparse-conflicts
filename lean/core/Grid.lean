import Cross
namespace GN53.Full.Torus
noncomputable section
open Finset Project
open scoped Classical
set_option maxHeartbeats 2000000

def mark (q : ℕ) (r : ℝ) (k : ℕ) : ℤ := k - q * ⌊r + (k:ℝ)/q⌋

lemma mark_inj {q : ℕ} (r : ℝ) : Set.InjOn (mark q r) (↑(range q)) := by
  intro k hk l hl he
  simp only [mem_coe,mem_range] at hk hl
  let a := ⌊r + (k:ℝ)/q⌋
  let b := ⌊r + (l:ℝ)/q⌋
  change (k:ℤ)-q*a = l-q*b at he
  rcases lt_trichotomy a b with h|h|h
  · nlinarith [show (a:ℤ)+1 ≤ b by omega]
  · rw [h] at he
    omega
  · nlinarith [show (b:ℤ)+1 ≤ a by omega]

theorem grid {q : ℕ} (hq : 0 < q) (r a b : ℝ) (hab : a ≤ b) :
    (∑ k ∈ range q, ind (a < Int.fract (r+(k:ℝ)/q) ∧ Int.fract (r+(k:ℝ)/q) ≤ b)) ≤
      (q:ℝ)*(b-a)+1 := by
  let S := (range q).filter fun k : ℕ => a < Int.fract (r+(k:ℝ)/q) ∧ Int.fract (r+(k:ℝ)/q) ≤ b
  let u := q*(a-r)
  let v := q*(b-r)
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have sub : S.image (mark q r) ⊆ Ioc ⌊u⌋ ⌊v⌋ := by
    intro z hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    obtain ⟨_,hl,hr⟩ := mem_filter.mp hk
    have e : (mark q r k:ℝ) = q*(Int.fract (r+(k:ℝ)/q)-r) := by
      unfold mark Int.fract
      push_cast
      field_simp
      ring
    rw [mem_Ioc,Int.floor_lt,Int.le_floor,e]
    exact ⟨mul_lt_mul_of_pos_left (sub_lt_sub_right hl _) hp,
      mul_le_mul_of_nonneg_left (sub_le_sub_right hr _) hp.le⟩
  have hc := card_le_card sub
  rw [card_image_of_injOn (show Set.InjOn (mark q r) ↑S from
    (mark_inj r).mono (show (↑S : Set ℕ) ⊆ ↑(range q) from fun _ h => (mem_filter.mp h).1))] at hc
  have huv : ⌊u⌋ ≤ ⌊v⌋ := Int.floor_mono (mul_le_mul_of_nonneg_left (sub_le_sub_right hab r) hp.le)
  have hcc : (S.card:ℤ) ≤ ⌊v⌋-⌊u⌋ := by
    rw [← Int.card_Ioc_of_le _ _ huv]
    exact_mod_cast hc
  have hcr : (S.card:ℝ) ≤ (⌊v⌋:ℝ)-⌊u⌋ := by exact_mod_cast hcc
  have eq : (∑ k ∈ range q, ind (a < Int.fract (r+(k:ℝ)/q) ∧ Int.fract (r+(k:ℝ)/q) ≤ b)) =
      (S.card:ℝ) := by
    have hs : (S.card:ℝ) = ∑ _k ∈ S, (1:ℝ) := by simp
    rw [hs]
    unfold S
    rw [sum_filter]
    apply sum_congr rfl
    intro k hk
    unfold ind
    split_ifs <;> rfl
  rw [eq]
  have uv : v-u=q*(b-a) := by unfold v u; ring
  linarith only [hcr,uv,Int.floor_le v,Int.lt_floor_add_one u]

#print axioms grid
end
end GN53.Full.Torus
