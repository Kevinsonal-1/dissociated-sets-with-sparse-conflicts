import Torus
namespace GN53.Full.Torus
noncomputable section
open MeasureTheory Project
set_option maxHeartbeats 1800000

def lin (a b : ℤ) (z : ℝ × ℝ) : ℝ := z.1*a + z.2*b
structure Test (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  bound : ∀ x, |f x| ≤ 1
  period : ∀ x, ∀ n : ℤ, f (x+n) = f x

variable {f g : ℝ → ℝ} {a b c d : ℤ}

lemma Test.inv (h : Test f) (a b : ℤ) (z : ℝ × ℝ) (m n : ℤ) :
    f (lin a b (z.1+m,z.2+n)) = f (lin a b z) := by
  rw [show lin a b (z.1+m,z.2+n) = lin a b z + ((m*a+n*b:ℤ):ℝ) by
    simp only [lin,Int.cast_add,Int.cast_mul]; ring, h.period]

lemma transport (F : ℝ × ℝ → ℝ) (hf : Measurable F) (hb : ∀ z, |F z| ≤ 1)
    (hp : ∀ z : ℝ × ℝ, ∀ m n : ℤ, F (z.1+m,z.2+n) = F z) (u v : ℝ) :
    (∫ z, F z ∂square) = ∫ z, (∫ l, F (z.1+u*l,z.2+v*l) ∂unit) ∂square := by
  have hi : Integrable (fun z : (ℝ × ℝ) × ℝ => F (z.1.1+u*z.2,z.1.2+v*z.2)) (square.prod unit) :=
    integr (hf.comp (show Measurable (fun z : (ℝ × ℝ) × ℝ =>
      (z.1.1+u*z.2,z.1.2+v*z.2)) by fun_prop)) (fun _ => hb _)
  have e (l : ℝ) : (∫ z, F (z.1+u*l,z.2+v*l) ∂square) = ∫ z, F z ∂square :=
    move F hf hb (fun x y => by simpa using hp (x,y) 1 0)
      (fun x y => by simpa using hp (x,y) 0 1) _ _
  rw [integral_integral_swap hi]
  simp [e]

lemma rotate (h : Test f) (a b : ℤ) (u v : ℝ) (e : u*a+v*b=1) (z : ℝ × ℝ) :
    (∫ l, f (lin a b (z.1+u*l,z.2+v*l)) ∂unit) = ∫ l, f l ∂unit := by
  have eq (l : ℝ) : lin a b (z.1+u*l,z.2+v*l) = l + lin a b z := by
    unfold lin
    linear_combination l*e
  simp only [eq]
  exact translate f (fun x => by simpa using h.period x 1) _

theorem uniform (h : Test f) (hn : (a,b) ≠ (0,0)) :
    (∫ z, f (lin a b z) ∂square) = ∫ l, f l ∂unit := by
  obtain ⟨u,v,e⟩ : ∃ u v : ℝ, u*a+v*b=1 := by
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun e => hn (by simp [ha,e])
      exact ⟨0,(b:ℝ)⁻¹, by simp [hb]⟩
    exact ⟨(a:ℝ)⁻¹,0, by simp [ha]⟩
  rw [transport (fun z => f (lin a b z)) (h.meas.comp (show Measurable (lin a b) by unfold lin; fun_prop))
    (fun _ => h.bound _) (h.inv a b) u v]
  simp only [rotate h a b u v e]
  simp

theorem independent (h : Test f) (k : Test g) (he : a*d-b*c ≠ 0) :
    (∫ z, f (lin a b z) * g (lin c d z) ∂square) =
      (∫ l, f l ∂unit) * ∫ l, g l ∂unit := by
  let D := (a:ℝ)*d-b*c
  have hD : D ≠ 0 := by unfold D; exact_mod_cast he
  let u := -((b:ℝ)/D)
  let v := (a:ℝ)/D
  have e : u*c+v*d=1 := by
    unfold u v
    field_simp
    unfold D
    ring
  have eq (z : ℝ × ℝ) (l : ℝ) : lin a b (z.1+u*l,z.2+v*l) = lin a b z := by
    unfold lin u v
    ring
  have hm : Measurable (fun z => f (lin a b z) * g (lin c d z)) :=
    (h.meas.comp (show Measurable (lin a b) by unfold lin; fun_prop)).mul
      (k.meas.comp (show Measurable (lin c d) by unfold lin; fun_prop))
  have hn : (a,b) ≠ (0,0) := by
    rintro hh
    simp only [Prod.mk.injEq] at hh
    simp [hh.1,hh.2] at he
  rw [transport _ hm (fun z => by
    rw [abs_mul]; exact (mul_le_mul (h.bound _) (k.bound _) (abs_nonneg _) zero_le_one).trans (by norm_num))
    (fun z m n => by rw [h.inv a b z m n,k.inv c d z m n]) u v]
  simp only [eq,integral_const_mul,rotate k c d u v e,integral_mul_const,uniform h hn]

#print axioms uniform
#print axioms independent
end
end GN53.Full.Torus
