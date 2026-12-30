import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.BuildingVertices
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.ClassicalTheorems

noncomputable section

namespace SteinbergRankThree.Picard.Minors

open Half Vertex Function

variable [Datum] (ι : Type) {κ κ' : Type}

scoped instance (priority := high) : MulAction Γ Vertex := .compHom _ (unitMat.comp (Subgroup.subtype _))

theorem smul_vertex (γ : Γ) (v : Vertex) : γ • v = unitMat γ • v := rfl

@[ext] structure Pos where
  val : Vertex → ℝ
  out : ∃ z, val = (hat · z)

attribute [coe] Pos.val

instance : CoeFun Pos fun _ => Vertex → ℝ := ⟨Pos.val⟩

@[simps] def pos (z : Hs) : Pos := ⟨(hat · z), z, rfl⟩

instance : SMul Γ Pos := ⟨fun γ x => ⟨fun u => x (γ⁻¹ • u), by
  obtain ⟨z, e⟩ := x.out
  exact ⟨unitMat γ • z, funext fun u => by rw [e]; beta_reduce; rw [← hat_smul (unitMat γ), ← smul_vertex, smul_inv_smul]⟩⟩⟩

@[simp] theorem Pos.smul_val (γ : Γ) (x : Pos) (u) : (γ • x) u = x (γ⁻¹ • u) := rfl

instance : MulAction Γ Pos where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_smul]

abbrev Pt : Type := ι → Pos

abbrev Corner : Type := ι → Vertex

variable {ι}

def Corner.pt (v : Corner ι) : Pt ι := fun i => pos (v i).pt

def Corner.Sees (v : Corner ι) (z : Pt ι) : Prop := ∀ i, 0 < z i (v i)

def Together (v : κ' → Corner ι) (x : κ → Pt ι) : Prop := ∀ i, IsSimplex {u | (∃ j, v j i = u) ∨ ∃ k, x k i u ≠ 0}

inductive IsPiecewiseLinear : (Pt ι → ℝ) → Prop
  | protected one : IsPiecewiseLinear fun _ => 1
  | protected coord (i u) : IsPiecewiseLinear fun z => z i u
  | protected smul (c : ℚ) {f} : IsPiecewiseLinear f → IsPiecewiseLinear fun z => c * f z
  | protected add {f g} : IsPiecewiseLinear f → IsPiecewiseLinear g → IsPiecewiseLinear fun z => f z + g z
  | protected sup {f g} : IsPiecewiseLinear f → IsPiecewiseLinear g → IsPiecewiseLinear fun z => f z ⊔ g z

def Pos.log (x : Pos) (a : Fin 3 → ℚ_[ℓ]) : ℝ := ∑ᶠ u : Vertex, Real.logb ℓ ‖u.pt.form a‖ * x u

variable (ι) in
def affines : Submodule ℝ (Pt ι → ℝ) := .span ℝ {f | ∃ i a, a ≠ 0 ∧ f = fun z => (z i).log a}

def AffineOn (p : Pt ι → Prop) (f : Pt ι → ℝ) : Prop := ∃ a ∈ affines ι, ∀ x, p x → f x = a x

variable (ι) in
structure Mesh where
  hat : Pt ι → Pt ι → ℝ
  nonneg (x z) : 0 ≤ hat x z
  isPiecewiseLinear₂ (x) : IsPiecewiseLinear (hat x)
  smul (γ : ι → Γ) (x z) : hat (γ • x) (γ • z) = hat x z
  finite (v : Corner ι) : {x | ∃ z, v.Sees z ∧ hat x z ≠ 0}.Finite
  sum (z) : ∑ᶠ x, hat x z = 1
  coord (z i u) : ∑ᶠ x, hat x z * x i u = z i u
  fills (z) (c : Pt ι → ℚ) : 0 ≤ c → support c ⊆ support (hat · z) → ∑ᶠ x, c x = 1 → ∃ y, ∀ x, hat x y = c x

namespace Mesh

variable (M : Mesh ι)

def Linear (f : Pt ι → ℝ) : Prop := ∀ z, f z = ∑ᶠ x, M.hat x z * f x

def Spans (v : Corner ι) (x : κ → Pt ι) : Prop := ∃ z, v.Sees z ∧ ∀ k, M.hat (x k) z ≠ 0

inductive Relation (v : Corner ι) : ((κ → Pt ι) → ℝ) → Prop
  | apart {F} : (∀ x, M.Spans v x → F x = 0) → Relation v F
  | perm (F : (κ → Pt ι) → ℝ) (σ : Equiv.Perm κ) : Relation v fun x => F x - F (x ∘ σ)
  | affine [DecidableEq κ] {F : (κ → Pt ι) → ℝ} (k) : (∀ x, AffineOn (fun y => M.Spans v (update x k y)) fun y => F (update x k y)) → Relation v F

variable (κ) in
def null (v : Corner ι) : Submodule ℝ ((κ → Pt ι) → ℝ) := .span ℝ {F | M.Relation v F}

end Mesh

end SteinbergRankThree.Picard.Minors
