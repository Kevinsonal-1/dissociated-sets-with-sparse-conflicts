import BinarySharp
open Finset
namespace GN53.Full
noncomputable section
set_option maxHeartbeats 2000000

def GapAt (b : ℕ) (s : Finset ℝ) (k L : ℝ) : Prop :=
  ∀ u v : ℝ → ℕ, (∀ x ∈ s, u x < b ∧ v x < b) → (∃ x ∈ s, u x ≠ v x) →
    ∀ r : ℝ, L ≤ r → ∀ z : ℤ,
      k ≤ |(∑ x ∈ s, (u x:ℝ)*x) - (∑ x ∈ s, (v x:ℝ)*x) + z*r|

lemma rescale {s : Finset ℝ} {k L : ℝ} {b : ℕ} (hk : 0 < k) (h : WordGap b s L) :
    GapAt b (s.image (fun x => k*x)) k (k*L) := by
  intro u v hb ne r hr z
  let g := fun x : ℝ => k*x
  have inj : Function.Injective g := fun _ _ e => mul_left_cancel₀ hk.ne' e
  have H : ∀ y ∈ s, u (g y) < b ∧ v (g y) < b :=
    fun y hy => hb _ (mem_image_of_mem g hy)
  obtain ⟨x,hx,hn⟩ := ne
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  have H' := h (u ∘ g) (v ∘ g) H ⟨y,hy,hn⟩ (r/k)
    ((le_div_iff₀ hk).mpr (by rw [mul_comm];exact hr)) z
  have bound := mul_le_mul_of_nonneg_left H' hk.le
  rw [mul_one,show ∀ w : ℝ, k*|w| = |k*w| from fun w => by rw [abs_mul,abs_of_pos hk]] at bound
  have eq (a : ℝ → ℕ) : (∑ x ∈ s.image g, (a x : ℝ)*x) =
      k * ∑ x ∈ s, ((a ∘ g) x : ℝ)*x := by
    rw [sum_image inj.injOn,mul_sum]
    apply sum_congr rfl
    intro x _
    simp only [Function.comp_apply,g]
    ring
  change k ≤ |(∑ x ∈ s.image g, (u x:ℝ)*x) - (∑ x ∈ s.image g, (v x:ℝ)*x) + z*r|
  rw [eq,eq]
  convert bound using 2
  field_simp


theorem ternary_units :
    ∃ K d₀ : ℕ, 1 ≤ K ∧
    ∀ (Q : Finset ℝ) (N : ℝ → Finset ℝ) (D d : ℕ) (k X : ℝ),
    0 < k → 2*k ≤ X → (∀ x ∈ Q, X ≤ x ∧ x ≤ 2*X) →
    (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → k ≤ |x-y|) →
    (∀ x ∈ Q, (N x).card ≤ D+1) → (∀ x ∈ Q, N x ⊆ Q) →
    (∀ x ∈ Q, x ∈ N x) → (∀ x ∈ Q, ∀ y ∈ Q, x ∈ N y → y ∈ N x) →
    d₀ ≤ d → K*3^d ≤ Q.card → (d-1)*(D+1) < Q.card →
    ∃ s ⊆ Q, s.card = d ∧ Free N s ∧ GapAt 3 s k (4*d*X+k) := by
  obtain ⟨K,t,hK,h⟩ := ternary_words
  refine ⟨K,t,hK,?_⟩
  intro Q N D d k X hk hX band dist cap inside self sym hd hm hw
  let f := fun x : ℝ => x/k
  let g := fun x : ℝ => k*x
  let P := Q.image f
  let A := fun y => (N (g y)).image f
  have gf (x : ℝ) : g (f x) = x := mul_div_cancel₀ x hk.ne'
  have fg (x : ℝ) : f (g x) = x := by unfold f g; field_simp
  have fi : Function.Injective f := Function.LeftInverse.injective gf
  have gi : Function.Injective g := Function.LeftInverse.injective fg
  have pc : P.card = Q.card := card_image_of_injective Q fi
  have back : ∀ x ∈ P, g x ∈ Q := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    rwa [gf]
  have ax (x y : ℝ) : y ∈ A x ↔ g y ∈ N (g x) := by
    constructor
    · intro hh
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hh
      rwa [gf]
    · intro hh
      simpa only [fg] using mem_image_of_mem f hh
  have pb : ∀ x ∈ P, X/k ≤ x ∧ x ≤ 2*(X/k) := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    rw [← mul_div_assoc]
    exact ⟨div_le_div_of_nonneg_right (band z hz).1 hk.le,
      div_le_div_of_nonneg_right (band z hz).2 hk.le⟩
  have ins : Instance P A D := by
    constructor
    · exact ⟨X/k,(le_div_iff₀ hk).mpr hX,pb⟩
    · intro x hx y hy ne
      have w := dist _ (back x hx) _ (back y hy) (gi.ne ne)
      unfold g at w
      rw [← mul_sub,abs_mul,abs_of_pos hk] at w
      exact le_of_mul_le_mul_left (by simpa only [mul_one] using w : k*1 ≤ k*|x-y|) hk
    · exact fun x hx => card_image_le.trans (cap _ (back x hx))
    · exact fun x hx => image_mono f (inside _ (back x hx))
    · exact fun x hx => (ax _ _).mpr (self _ (back x hx))
    · exact fun x hx y hy e => (ax _ _).mpr (sym _ (back x hx) _ (back y hy) ((ax _ _).mp e))
  obtain ⟨s,hs,hc,hf,hg⟩ := h P A D d ins hd (by rwa [pc]) (by rwa [pc])
  refine ⟨s.image g,?_,(card_image_of_injective _ gi).trans hc,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact back _ (hs hy)
  · intro x hx y hy e
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact congrArg g (hf i hi j hj ((ax _ _).mpr e))
  · have w := rescale hk (hg (X/k) (div_nonneg (by linarith) hk.le) pb)
    rw [show k*(4*(d:ℝ)*(X/k)+1) = 4*d*X+k by field_simp] at w
    exact w
#print axioms ternary_units
end
end GN53.Full
