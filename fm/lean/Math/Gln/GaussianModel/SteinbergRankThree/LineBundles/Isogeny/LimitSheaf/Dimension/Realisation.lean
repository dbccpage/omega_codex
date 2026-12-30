import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.Dimension.Lemmas
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.MatrixAction
noncomputable section
namespace SteinbergRankThree.Isogeny
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Function
variable {K L L' : Lin} {R M N ι κ : Type} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

abbrev HasCompl (L : Lin) : Prop := ∀ (ι : Type) [Finite ι], ComplementedLattice (L.Sub ι)

variable (R M) in
class EmbedsInFiniteFree : Prop where
  out : ∃ (α : Type) (_ : Finite α) (f : M →ₗ[R] α → R), Injective f

theorem EmbedsInFiniteFree.of_injective [h : EmbedsInFiniteFree R N] (f : M →ₗ[R] N) (i : Injective f) : EmbedsInFiniteFree R M := let ⟨α, a, g, j⟩ := h; ⟨α, a, g ∘ₗ f, j.comp i⟩

instance : EmbedsInFiniteFree R R := ⟨Unit, inferInstance, .pi fun _ => .id, fun _ _ h => congrFun h ()⟩
instance [EmbedsInFiniteFree R M] (A : Submodule R M) : EmbedsInFiniteFree R A := .of_injective _ A.injective_subtype
instance : EmbedsInFiniteFree Rᵐᵒᵖ R := .of_injective (N := Rᵐᵒᵖ) ⟨⟨.op, fun _ _ => rfl⟩, fun _ _ => rfl⟩ MulOpposite.op_injective

instance EmbedsInFiniteFree.pi [Finite ι] {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [h : ∀ i, EmbedsInFiniteFree R (M i)] : EmbedsInFiniteFree R (∀ i, M i) := by
  choose α _ f j using fun i => (h i).out
  exact ⟨Σ i, α i, inferInstance, .pi fun p => .proj (φ := fun _ => R) p.2 ∘ₗ f p.1 ∘ₗ .proj p.1, fun _ _ e => funext fun i => j i (funext fun a => congrFun e ⟨i, a⟩)⟩

instance [Finite ι] [EmbedsInFiniteFree R M] : EmbedsInFiniteFree R (ι → M) := .pi

section
variable [Algebra ℂ R] [Module ℂ M] [IsScalarTower ℂ R M]

variable (R) in
def matLin [Fintype ι] (A : Matrix κ ι ℂ) : (ι → M) →ₗ[R] κ → M where
  toFun := matAct A
  map_add' := map_add _
  map_smul' r v := by ext; simp [Finset.smul_sum, smul_comm r]

@[simp] theorem matLin_apply [Fintype ι] (A : Matrix κ ι ℂ) (v : ι → M) : matLin R A v = matAct A v := rfl

variable [Ranked K] [HasDim R]

variable (K R M) in
structure Realisation where
  L : Lin
  [ranked : Ranked L]
  [complete : Complete L]
  [scalars : Scalars L]
  [hasCompl : HasCompl L]
  derived : Derived K L
  hom : Hom (.ofModule R M) L
  rk_hom {ι : Type} [Finite ι] (X : Submodule R (ι → M)) : rk (hom (ofModule X)) = realDim X / realDim (⊤ : Submodule R M)
  hom_map {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix κ ι ℂ) (X : Submodule R (ι → M)) : hom (ofModule (X.map (matLin R A))) = mapC A (hom (ofModule X))
  hom_comap {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix κ ι ℂ) (X : Submodule R (κ → M)) :
    hom (ofModule (X.comap (matLin R A))) = comapC A (hom (ofModule X))

variable (K R) in
def Realises : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module R M] [Module ℂ M] [IsScalarTower ℂ R M] [EmbedsInFiniteFree R M], 0 < realDim (⊤ : Submodule R M) → Nonempty (Realisation K R M)

instance (priority := 200) EmbedsInFiniteFree.finMod [h : EmbedsInFiniteFree R M] : FinMod R M := let ⟨_, _, f, i⟩ := h; ⟨.of_map f fun _ _ => (map_eq_zero_iff f i).1⟩

namespace Realisation
attribute [instance] ranked complete scalars
variable (ρ : Realisation K R M)

instance (ι : Type) [Finite ι] : ComplementedLattice (ρ.L.Sub ι) := ρ.hasCompl ι

def sub [Finite ι] (X : Submodule R (ι → M)) : ρ.L.Sub ι := ρ.hom (ofModule X)

theorem sub_mapC [Fintype ι] [Fintype κ] (A : Matrix κ ι ℂ) (X) : ρ.sub (Submodule.map (matLin R A) X) = mapC A (ρ.sub X) := ρ.hom_map A X
theorem sub_comapC [Fintype ι] [Fintype κ] (A : Matrix κ ι ℂ) (X) : ρ.sub (Submodule.comap (matLin R A) X) = comapC A (ρ.sub X) := ρ.hom_comap A X

variable [Finite ι] [Finite κ] (X Y : Submodule R (ι → M))

theorem rk_sub : rk (ρ.sub X) = realDim X / realDim (⊤ : Submodule R M) := ρ.rk_hom X
@[simp] theorem sub_top : ρ.sub (⊤ : Submodule R (ι → M)) = ⊤ := by simp [sub]
@[simp] theorem sub_bot : ρ.sub (⊥ : Submodule R (ι → M)) = ⊥ := by simp [sub]
@[simp] theorem sub_inf : ρ.sub (X ⊓ Y) = ρ.sub X ⊓ ρ.sub Y := by simp [sub]
@[simp] theorem sub_sup : ρ.sub (X ⊔ Y) = ρ.sub X ⊔ ρ.sub Y := by simp [sub]
@[gcongr] theorem sub_mono {X Y : Submodule R (ι → M)} (h : X ≤ Y) : ρ.sub X ≤ ρ.sub Y := ρ.hom.mono (ofModule.monotone h)
theorem sub_map (f : Mat ι κ) : ρ.sub (X.map (f.linearMap R)) = (ρ.sub X).map f := by simp [sub, ← map_ofModule]
theorem sub_comap (f : Mat κ ι) : ρ.sub (X.comap (f.linearMap R)) = (ρ.sub X).comap f := by simp [sub, ← comap_ofModule]

theorem sub_map_funLeft (e : κ → ι) : ρ.sub (X.map (LinearMap.funLeft R M e)) = (ρ.sub X).map (.pull e) := by
  rw [← sub_map]; congr 2; ext1; simp; rfl

theorem sub_comap_funLeft (e : ι → κ) : ρ.sub (X.comap (LinearMap.funLeft R M e)) = (ρ.sub X).comap (.pull e) := by
  rw [← sub_comap]; congr 2; ext1; simp; rfl

theorem sub_iInf (X : κ → Submodule R (ι → M)) : ρ.sub (⨅ k, X k) = inter fun k => ρ.sub (X k) := by
  simp only [sub, ← Hom.map_inter]; congr 1; ext; simp

theorem excess_sub_eq_div [FinMod R M] : exc (ρ.sub X) (ρ.sub Y) = excess X Y / realDim (⊤ : Submodule R M) := by
  rw [excess_eq_sup, sub_div, ← ρ.rk_sub, ← ρ.rk_sub, sub_sup, exc]

end Realisation
end
