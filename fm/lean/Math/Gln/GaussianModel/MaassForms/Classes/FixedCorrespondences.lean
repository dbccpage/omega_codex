import Gln.GaussianModel.MaassForms.Curve.Defs
import Gln.GaussianModel.MaassForms.RichFields.Basic

noncomputable section
namespace Maass
open GaussianFoundations GaussianFoundations.Galois
open scoped RealInnerProductSpace

structure AnyCurve (k : Lin) [Tensor k] where
  {G : HaarGroup}
  {P : Type}
  [action : MulAction G P]
  [points : Points G P]
  [complete : Complete k]
  [rich : IsRich k]
  out : Curve k G P

attribute [instance] AnyCurve.action AnyCurve.points

abbrev Curve.any {k : Lin} [Tensor k] [Complete k] [IsRich k] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] (C : Curve k G P) :
    AnyCurve k := ⟨C⟩

set_option linter.dupNamespace false in
class Corr.Spaces where
  Corr {k : Lin} [Tensor k] : AnyCurve k → AnyCurve k → Type
  [normed {k : Lin} [Tensor k] (C C' : AnyCurve k) : NormedAddCommGroup (Corr C C')]
  [inner {k : Lin} [Tensor k] (C C' : AnyCurve k) : InnerProductSpace ℝ (Corr C C')]
  [complete {k : Lin} [Tensor k] (C C' : AnyCurve k) : CompleteSpace (Corr C C')]
  adj {k : Lin} [Tensor k] {C C' : AnyCurve k} : Corr C C' →ₗᵢ[ℝ] Corr C' C
  adj_adj {k : Lin} [Tensor k] {C C' : AnyCurve k} (γ : Corr C C') : adj (adj γ) = γ
  Nef {k : Lin} [Tensor k] {C C' : AnyCurve k} : ℝ → ℝ → Corr C C' → Prop
  nef_zero {k : Lin} [Tensor k] {C C' : AnyCurve k} {a b : ℝ} : 0 ≤ a → 0 ≤ b → Nef a b (0 : Corr C C')
  nef_add {k : Lin} [Tensor k] {C C' : AnyCurve k} {a b a' b' : ℝ} {γ γ' : Corr C C'} : Nef a b γ → Nef a' b' γ' → Nef (a + a') (b + b') (γ + γ')
  nef_smul {k : Lin} [Tensor k] {C C' : AnyCurve k} {a b t : ℝ} {γ : Corr C C'} : Nef a b γ → 0 ≤ t → Nef (t * a) (t * b) (t • γ)
  nef_adj {k : Lin} [Tensor k] {C C' : AnyCurve k} {a b : ℝ} {γ : Corr C C'} : Nef a b γ → Nef b a (adj γ)
  nef_bounds {k : Lin} [Tensor k] {C C' : AnyCurve k} {a b : ℝ} {γ : Corr C C'} : Nef a b γ → 0 ≤ a ∧ ‖γ‖ ^ 2 ≤ a * b
  isClosed_nef {k : Lin} [Tensor k] {C C' : AnyCurve k} : IsClosed {p : ℝ × ℝ × Corr C C' | Nef p.1 p.2.1 p.2.2}

variable {k : Lin} [Tensor k] {C C' C'' C₁ C₂ C₃ C₄ : AnyCurve k} {a b a' b' t : ℝ}

section
variable [Corr.Spaces]

def Corr (C C' : AnyCurve k) : Type := Corr.Spaces.Corr C C'

instance : NormedAddCommGroup (Corr C C') := Corr.Spaces.normed C C'
instance : InnerProductSpace ℝ (Corr C C') := Corr.Spaces.inner C C'
instance : CompleteSpace (Corr C C') := Corr.Spaces.complete C C'

namespace Corr

def adj : Corr C C' →ₗᵢ[ℝ] Corr C' C := Spaces.adj

@[inherit_doc] scoped notation:max γ:max "ᵀ" => adj γ

def Nef (a b : ℝ) (γ : Corr C C') : Prop := Spaces.Nef a b γ

variable {γ γ' : Corr C C'}

@[simp] theorem adj_adj (γ : Corr C C') : γᵀᵀ = γ := Spaces.adj_adj γ
theorem inner_adj (γ : Corr C C') (ρ : Corr C' C) : ⟪γᵀ, ρ⟫ = ⟪γ, ρᵀ⟫ := by rw [← adj.inner_map_map, adj_adj]
theorem isClosed_nef : IsClosed {p : ℝ × ℝ × Corr C C' | Nef p.1 p.2.1 p.2.2} := Spaces.isClosed_nef

namespace Nef
theorem zero : 0 ≤ a → 0 ≤ b → Nef a b (0 : Corr C C') := Spaces.nef_zero
theorem add : Nef a b γ → Nef a' b' γ' → Nef (a + a') (b + b') (γ + γ') := Spaces.nef_add
theorem smul : Nef a b γ → 0 ≤ t → Nef (t * a) (t * b) (t • γ) := Spaces.nef_smul
theorem adj : Nef a b γ → Nef b a γᵀ := Spaces.nef_adj
theorem left_nonneg (h : Nef a b γ) : 0 ≤ a := (Spaces.nef_bounds h).1
theorem right_nonneg (h : Nef a b γ) : 0 ≤ b := h.adj.left_nonneg
theorem sq_le (h : Nef a b γ) : ‖γ‖ ^ 2 ≤ a * b := (Spaces.nef_bounds h).2

theorem mono (h : Nef a b γ) (l : a ≤ a') (l' : b ≤ b') : Nef a' b' γ := by
  simpa using h.add (zero (sub_nonneg.2 l) (sub_nonneg.2 l'))

open Filter Topology in
theorem of_tendsto {I : Type*} {l : Filter I} [l.NeBot] {x y : I → ℝ} {ρ : I → Corr C C'} (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b))
    (hρ : Tendsto ρ l (𝓝 γ)) (h : ∀ᶠ i in l, Nef (x i) (y i) (ρ i)) : Nef a b γ :=
  isClosed_nef.mem_of_tendsto (hx.prodMk_nhds (hy.prodMk_nhds hρ)) h
end Nef

def IsTrue (γ : Corr C C') : Prop := ∃ a, Nef a a γ ∧ Nef a a (-γ)

namespace IsTrue
@[simp] theorem zero : IsTrue (0 : Corr C C') := ⟨0, by simpa using Nef.zero le_rfl le_rfl⟩
theorem neg : IsTrue γ → IsTrue (-γ) := fun ⟨a, h, h'⟩ => ⟨a, h', by simpa⟩
theorem add : IsTrue γ → IsTrue γ' → IsTrue (γ + γ') := fun ⟨_, h, h'⟩ ⟨_, k, k'⟩ => ⟨_, h.add k, by rw [neg_add]; exact h'.add k'⟩
theorem sub (h : IsTrue γ) (h' : IsTrue γ') : IsTrue (γ - γ') := sub_eq_add_neg γ γ' ▸ h.add h'.neg
theorem adj : IsTrue γ → IsTrue γᵀ := fun ⟨a, h, h'⟩ => ⟨a, h.adj, by simpa using h'.adj⟩

theorem smul (h : IsTrue γ) (t : ℝ) : IsTrue (t • γ) := by
  wlog p : 0 ≤ t generalizing t
  · simpa using (this (-t) (by linarith)).neg
  obtain ⟨a, h, h'⟩ := h
  exact ⟨_, h.smul p, by simpa using h'.smul p⟩
end IsTrue

def Effective (a b : ℝ) (γ : Corr C C') : Prop := ∀ ⦃a' b' γ'⦄, Nef a' b' γ' → 2 * ⟪γ, γ'⟫ ≤ a * b' + a' * b

theorem Effective.of_sq_le (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ‖γ‖ ^ 2 ≤ a * b) : Effective a b γ := fun a' b' γ' n => by
  have := n.left_nonneg; have := n.right_nonneg
  have m := mul_le_mul h n.sq_le (sq_nonneg _) (by positivity)
  have := abs_le_of_sq_le_sq' (a := 2 * (‖γ‖ * ‖γ'‖)) (b := a * b' + a' * b) (by nlinarith [sq_nonneg (a * b' - a' * b)]) (by positivity)
  linarith [this.2, real_inner_le_norm γ γ']

end Corr
end

open Corr in
class Correspondences extends Corr.Spaces where
  mul {k : Lin} [Tensor k] {C₁ C₂ C₃ : AnyCurve k} : Maass.Corr C₁ C₂ → Maass.Corr C₂ C₃ → Maass.Corr C₁ C₃
  mul_eq_zero {k : Lin} [Tensor k] {C₁ C₂ C₃ : AnyCurve k} {γ : Maass.Corr C₁ C₂} {ρ : Maass.Corr C₂ C₃} : ¬IsTrue γ → ¬IsTrue ρ → mul γ ρ = 0
  adj_mul {k : Lin} [Tensor k] {C₁ C₂ C₃ : AnyCurve k} (γ : Maass.Corr C₁ C₂) (ρ : Maass.Corr C₂ C₃) : (mul γ ρ)ᵀ = mul ρᵀ γᵀ
  add_mul {k : Lin} [Tensor k] {C₁ C₂ C₃ : AnyCurve k} {γ γ' : Maass.Corr C₁ C₂} (ρ : Maass.Corr C₂ C₃) : IsTrue γ → IsTrue γ' → mul (γ + γ') ρ = mul γ ρ + mul γ' ρ
  smul_mul {k : Lin} [Tensor k] {C₁ C₂ C₃ : AnyCurve k} {γ : Maass.Corr C₁ C₂} (t : ℝ) (ρ : Maass.Corr C₂ C₃) : IsTrue γ → mul (t • γ) ρ = t • mul γ ρ
  inner_mul {k : Lin} [Tensor k] {C₁ C₂ C₃ : AnyCurve k} {γ : Maass.Corr C₁ C₂} (ρ : Maass.Corr C₂ C₃) (η) : IsTrue γ → ⟪mul γ ρ, η⟫ = ⟪ρ, mul γᵀ η⟫
  mul_assoc {k : Lin} [Tensor k] {C₁ C₂ C₃ C₄ : AnyCurve k} {γ : Maass.Corr C₁ C₂} {ρ : Maass.Corr C₂ C₃} {η : Maass.Corr C₃ C₄} :
    IsTrue γ → IsTrue ρ ∨ IsTrue η → mul (mul γ ρ) η = mul γ (mul ρ η)
  nef_mul {k : Lin} [Tensor k] {C₁ C₂ C₃ : AnyCurve k} {γ : Maass.Corr C₁ C₂} {ρ : Maass.Corr C₂ C₃} {a b b' c : ℝ} : IsTrue γ →
    Maass.Corr.Nef a b γ → Maass.Corr.Nef b' c ρ → Maass.Corr.Nef ((b + b') * a - ‖γ‖ ^ 2) ((b + b') * c - ‖ρ‖ ^ 2) (mul γ ρ)
  inner_le {k : Lin} [Tensor k] {C₁ C₂ : AnyCurve k} {γ : Maass.Corr C₁ C₂} {D : Maass.Corr C₂ C₂} {a a' b : ℝ} : Maass.Corr.Nef 1 1 D →
    Maass.Corr.Nef 1 1 (-D) → ‖D‖ = 1 → IsTrue γ → Maass.Corr.Nef a' b γ → Effective a b γ → ⟪mul γ D, γ⟫ ≤ a * b

namespace Corr
variable [Correspondences]

instance : HMul (Corr C₁ C₂) (Corr C₂ C₃) (Corr C₁ C₃) := ⟨Correspondences.mul⟩

variable {γ γ' : Corr C₁ C₂} {ρ ρ' : Corr C₂ C₃} {η : Corr C₃ C₄}

@[simp] theorem adj_mul (γ : Corr C₁ C₂) (ρ : Corr C₂ C₃) : (γ * ρ)ᵀ = ρᵀ * γᵀ := Correspondences.adj_mul γ ρ

theorem mul_of_not (h : ¬IsTrue γ) (h' : ¬IsTrue ρ) : γ * ρ = 0 := Correspondences.mul_eq_zero h h'

namespace IsTrue

theorem inner_mul_left (h : IsTrue γ) (ρ : Corr C₂ C₃) (η) : ⟪γ * ρ, η⟫ = ⟪ρ, γᵀ * η⟫ := Correspondences.inner_mul ρ η h

theorem inner_mul_right (h : IsTrue ρ) (γ : Corr C₁ C₂) (η : Corr C₁ C₃) : ⟪γ * ρ, η⟫ = ⟪γ, η * ρᵀ⟫ := by
  rw [← Corr.adj.inner_map_map, adj_mul, h.adj.inner_mul_left, inner_adj]; simp

theorem mul_add (h : IsTrue γ) (ρ ρ' : Corr C₂ C₃) : γ * (ρ + ρ') = γ * ρ + γ * ρ' :=
  ext_inner_right ℝ fun _ => by simp only [inner_add_left, h.inner_mul_left]

theorem add_mul (h : IsTrue ρ) (γ γ' : Corr C₁ C₂) : (γ + γ') * ρ = γ * ρ + γ' * ρ :=
  ext_inner_right ℝ fun _ => by simp only [inner_add_left, h.inner_mul_right]

theorem mul_sub (h : IsTrue γ) (ρ ρ' : Corr C₂ C₃) : γ * (ρ - ρ') = γ * ρ - γ * ρ' :=
  ext_inner_right ℝ fun _ => by simp only [inner_sub_left, h.inner_mul_left]

theorem sub_mul (h : IsTrue ρ) (γ γ' : Corr C₁ C₂) : (γ - γ') * ρ = γ * ρ - γ' * ρ :=
  ext_inner_right ℝ fun _ => by simp only [inner_sub_left, h.inner_mul_right]

end IsTrue

theorem isTrue_smul (h : t ≠ 0) : IsTrue (t • γ) ↔ IsTrue γ := ⟨fun k => by simpa [h] using k.smul t⁻¹, fun k => k.smul t⟩

@[simp] protected theorem zero_mul (ρ : Corr C₂ C₃) : (0 : Corr C₁ C₂) * ρ = 0 := by
  have : ((0 : ℝ) • (0 : Corr C₁ C₂)) * ρ = _ := Correspondences.smul_mul 0 ρ .zero
  simpa using this

@[simp] protected theorem mul_zero (γ : Corr C₁ C₂) : γ * (0 : Corr C₂ C₃) = 0 := adj.injective (by simp)

@[simp] protected theorem smul_mul (t : ℝ) (γ : Corr C₁ C₂) (ρ : Corr C₂ C₃) : (t • γ) * ρ = t • (γ * ρ) := by
  by_cases z : t = 0; · simp [z]
  by_cases h : IsTrue γ; · exact Correspondences.smul_mul t ρ h
  by_cases h' : IsTrue ρ; · exact ext_inner_right ℝ fun _ => by simp only [inner_smul_left, h'.inner_mul_right]
  rw [mul_of_not h h', mul_of_not ((isTrue_smul z).not.2 h) h', smul_zero]

@[simp] protected theorem mul_smul (t : ℝ) (γ : Corr C₁ C₂) (ρ : Corr C₂ C₃) : γ * (t • ρ) = t • (γ * ρ) := adj.injective (by simp)
@[simp] protected theorem neg_mul (γ : Corr C₁ C₂) (ρ : Corr C₂ C₃) : -γ * ρ = -(γ * ρ) := by simpa using Corr.smul_mul (-1) γ ρ
@[simp] protected theorem mul_neg (γ : Corr C₁ C₂) (ρ : Corr C₂ C₃) : γ * -ρ = -(γ * ρ) := adj.injective (by simp)

theorem Nef.mul {c : ℝ} (h : Nef a b γ) (h' : Nef b' c ρ) (t : IsTrue γ ∨ IsTrue ρ) : Nef ((b + b') * a - ‖γ‖ ^ 2) ((b + b') * c - ‖ρ‖ ^ 2) (γ * ρ) := by
  obtain t | t := t
  · exact Correspondences.nef_mul t h h'
  · have : Nef _ _ (ρᵀ * γᵀ) := Correspondences.nef_mul t.adj h'.adj h.adj
    simpa [add_comm] using this.adj

namespace IsTrue

theorem add_mul' (h : IsTrue γ) (h' : IsTrue γ') (ρ : Corr C₂ C₃) : (γ + γ') * ρ = γ * ρ + γ' * ρ := Correspondences.add_mul ρ h h'

theorem mul_add' (h : IsTrue ρ) (h' : IsTrue ρ') (γ : Corr C₁ C₂) : γ * (ρ + ρ') = γ * ρ + γ * ρ' :=
  Corr.adj.injective (by simp [h.adj.add_mul' h'.adj])

theorem mul_nef (h : IsTrue γ) (n : Nef a b ρ) : IsTrue (γ * ρ) := by
  obtain ⟨c, p, m⟩ := id h
  exact ⟨max _ _, (p.mul n (.inl h)).mono le_sup_left le_sup_right, by simpa using (m.mul n (.inl h.neg)).mono le_sup_left le_sup_right⟩

theorem mul (h : IsTrue γ) : IsTrue ρ → IsTrue (γ * ρ) := fun ⟨_, n, _⟩ => h.mul_nef n

theorem mul_assoc (h : IsTrue γ) (h' : IsTrue ρ) (η : Corr C₃ C₄) : γ * ρ * η = γ * (ρ * η) := Correspondences.mul_assoc h (.inl h')
theorem mul_assoc₁₃ (h : IsTrue γ) (h' : IsTrue η) (ρ : Corr C₂ C₃) : γ * ρ * η = γ * (ρ * η) := Correspondences.mul_assoc h (.inr h')

theorem mul_assoc₂₃ (h : IsTrue ρ) (h' : IsTrue η) (γ : Corr C₁ C₂) : γ * ρ * η = γ * (ρ * η) :=
  Corr.adj.injective (by simp [h'.adj.mul_assoc h.adj])

def mulLeft (h : IsTrue γ) : Corr C₂ C₃ →L[ℝ] Corr C₁ C₃ :=
  .ofIsClosedGraph (g := ⟨⟨(γ * ·), h.mul_add⟩, by simp⟩) <| by
    convert isClosed_iInter fun η : Corr C₁ C₃ => isClosed_eq (f := fun p : Corr C₂ C₃ × Corr C₁ C₃ => ⟪p.2, η⟫) (g := fun p => ⟪p.1, γᵀ * η⟫)
      (by fun_prop) (by fun_prop)
    ext p; simp [← h.inner_mul_left, ext_iff_inner_right ℝ (x := p.2)]

@[simp] theorem mulLeft_apply (h : IsTrue γ) (ρ : Corr C₂ C₃) : h.mulLeft ρ = γ * ρ := rfl

def mulRight (h : IsTrue ρ) : Corr C₁ C₂ →L[ℝ] Corr C₁ C₃ := Corr.adj.toContinuousLinearMap ∘L h.adj.mulLeft ∘L Corr.adj.toContinuousLinearMap

@[simp] theorem mulRight_apply (h : IsTrue ρ) (γ : Corr C₁ C₂) : h.mulRight γ = γ * ρ := by simp [mulRight]

end IsTrue

end Corr
end Maass
