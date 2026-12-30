import Gln.GaussianModel.QuaternionForms.Foundations.ValuedField
import Gln.GaussianModel.QuaternionForms.Rings.TensorPowers

noncomputable section
namespace QuaternionForms.Act
open GaussianFoundations.Laurent Set Function

variable {A A' B C : Type} [Ring A] [Ring A'] [Ring B] [Ring C] [MulSemiringAction 𝔖 A] [MulSemiringAction 𝔖 A'] [MulSemiringAction 𝔖 B]
  [MulSemiringAction 𝔖 C] {γ : Type*} [MulAction 𝔖 γ] {z : γ} {ρ ρ' ρ'' τ σ : Act A B} {a b : A} {f h : B} {g : 𝔖}

@[simp] theorem unit_mul_apply : ρ 1 * ρ a = ρ a := by rw [← map_mul, one_mul]
@[simp] theorem apply_mul_unit : ρ a * ρ 1 = ρ a := by rw [← map_mul, mul_one]

def pad (ρ : Act A B) (a : A) : B := ρ a + (1 - ρ 1)

@[simp] theorem pad_eq [ρ.Unital] : ρ.pad a = ρ a := by simp [pad]
@[simp] theorem pad_one : ρ.pad 1 = 1 := by simp [pad]
theorem pad_mul : ρ.pad (a * b) = ρ.pad a * ρ.pad b := by simp [pad, mul_add, add_mul, mul_sub, sub_mul]
@[simp] theorem pad_comp {τ : Act B C} : (τ.comp ρ).pad a = τ.pad (ρ.pad a) := by simp [pad]; abel
@[simp] theorem smul_pad : (g • ρ).pad (g • a) = g • ρ.pad a := by simp [pad, smul_apply, smul_sub]
theorem pad_apart (h : ρ ⫫ z) (k : a ⫫ z) : ρ.pad a ⫫ z := h.of₂ k fun g e f => by rw [← smul_pad, e, f]

macro_rules | `(tactic| apart_step) => `(tactic| with_reducible apply Act.pad_apart)

structure Maps (ρ τ : Act A B) (f : B) : Prop where
  left : τ 1 * f = f
  exists_frame : ∃ z : Frame, ∀ a, a ⫫ z → τ a * f = f * ρ a

namespace Maps

theorem of [Nominal γ] (z : γ) (l : τ 1 * f = f) (e : ∀ a, a ⫫ z → τ a * f = f * ρ a) : ρ.Maps τ f :=
  let ⟨w, k⟩ := QuaternionForms.exists_frame z; ⟨l, w, fun a p => e a (k.of_frame p)⟩

theorem right (m : ρ.Maps τ f) : f * ρ 1 = f := let ⟨_, e⟩ := m.exists_frame; (e 1 one_apart).symm.trans m.left

theorem apply (m : ρ.Maps τ f) (p : a ⫫ ρ) (q : a ⫫ τ) (r : a ⫫ f) : τ a * f = f * ρ a := by
  obtain ⟨z, e⟩ := m.exists_frame
  obtain ⟨g, k, l⟩ := (p.symm.prod (q.symm.prod r.symm)).exists_copy z
  simp only [Prod.smul_mk, Prod.mk.injEq] at k
  have := congrArg (g • ·) (e (g⁻¹ • a) (by simpa using l.symm.smul g⁻¹))
  simpa only [smul_mul', ← smul_apply_smul, k, smul_inv_smul] using this

theorem refl (ρ : Act A B) : ρ.Maps ρ (ρ 1) := .of () (by simp) (by simp)

theorem mul (n : τ.Maps σ h) (m : ρ.Maps τ f) : ρ.Maps σ (h * f) := by
  obtain ⟨z, e⟩ := m.exists_frame
  obtain ⟨w, k⟩ := n.exists_frame
  refine .of (z, w) (by rw [← mul_assoc, n.left]) fun a p => ?_
  rw [← mul_assoc, k a (apart_prod.1 p).2, mul_assoc, e a (apart_prod.1 p).1, mul_assoc]

theorem push (m : ρ.Maps τ f) (σ : Act B C) : (σ.comp ρ).Maps (σ.comp τ) (σ f) :=
  ⟨by simp [← map_mul, m.left], m.exists_frame.imp fun _ e a p => by simp [← map_mul, e a p]⟩

theorem pull (m : ρ.Maps τ f) (φ : A' →ᵣ A) : (ρ.comp φ.toAct).Maps (τ.comp φ.toAct) f :=
  ⟨by simp [m.left], m.exists_frame.imp fun _ e _ p => e _ (φ.apart p)⟩

end Maps

structure IsSummandQuotient (ρ ρ' ρ'' : Act A B) : Prop where
  add : ρ' 1 + ρ'' 1 = ρ 1
  sub : ρ'.Maps ρ (ρ' 1)
  quot : ρ.Maps ρ'' (ρ'' 1)

theorem IsSummandQuotient.push (d : ρ.IsSummandQuotient ρ' ρ'') (σ : Act B C) : (σ.comp ρ).IsSummandQuotient (σ.comp ρ') (σ.comp ρ'') :=
  ⟨by simp [← d.add], d.sub.push σ, d.quot.push σ⟩

theorem IsSummandQuotient.pull (d : ρ.IsSummandQuotient ρ' ρ'') (φ : A' →ᵣ A) : (ρ.comp φ.toAct).IsSummandQuotient (ρ'.comp φ.toAct) (ρ''.comp φ.toAct) :=
  ⟨by simp [d.add], by simpa using d.sub.pull φ, by simpa using d.quot.pull φ⟩

def gen {E : Type} [VField E] (ρ : Act A (𝒪 E)) : Act A E := (𝒪.incl E).toAct.comp ρ

@[simp] theorem gen_apply {E : Type} [VField E] (ρ : Act A (𝒪 E)) : ρ.gen a = ρ a := rfl
theorem Maps.gen {E : Type} [VField E] {ρ τ : Act A (𝒪 E)} {f} (m : ρ.Maps τ f) : ρ.gen.Maps τ.gen f := m.push _

end QuaternionForms.Act
