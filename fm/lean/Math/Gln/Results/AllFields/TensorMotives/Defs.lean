import Gln.Results.Clauses.Motives.HomologicalMotives.ChowMain
import Gln.Results.AllFields.ProperCorrespondences.Defs

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory TensorProduct DirectSum Matrix ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Chow

attribute [local instance] Place.prime

def cupTotal (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{0}) : LinearMap.BilinMap ℚ_[ℓ] (Total ℓ X) (Total ℓ X) :=
  toModule ℚ_[ℓ] ℕ _ fun i => (toModule ℚ_[ℓ] ℕ _ fun j => ((adicCupProduct (i + j) rfl).compr₂ (lof ℚ_[ℓ] ℕ (H ℓ X) (i + j))).flip).flip

variable {k : CharactersWithLocalConditions.Fld} {E : Type} [Field E]

instance instCategoryVariety : Category.{0} (Variety k) where
  Hom X Y := {a : X.X ⟶ Y.X // a ≫ Y.f = X.f}
  id X := ⟨𝟙 X.X, Category.id_comp _⟩
  comp a b := ⟨a.1 ≫ b.1, by rw [Category.assoc, b.2, a.2]⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

namespace Variety

variable {W X Y : Variety k} (v : Place E)

variable (X) in
def Coh : Type := X.V v

instance instAddCommGroupCoh : AddCommGroup (X.Coh v) := inferInstanceAs (AddCommGroup (X.V v))

instance instModulePadicAlgClℓCoh : Module (PadicAlgCl v.ℓ) (X.Coh v) := inferInstanceAs (Module (PadicAlgCl v.ℓ) (X.V v))

def pull (a : Y ⟶ X) (v : Place E) : X.Coh v →ₗ[PadicAlgCl v.ℓ] Y.Coh v :=
  (pullTotal (X := X.bar) (Z := Y.bar) v.ℓ (UnitarySimilitudeShimura.bcMap (algebraMap k CharactersWithLocalConditions.Qb) a.1 a.2)).baseChange (PadicAlgCl v.ℓ)

variable (X)

def one : X.Coh v := X.incl v 0 (1 ⊗ₜ Chow.one v.ℓ X.bar)

def mul : X.Coh v →ₗ[PadicAlgCl v.ℓ] X.Coh v →ₗ[PadicAlgCl v.ℓ] X.Coh v := (cupTotal v.ℓ X.bar).baseChange (PadicAlgCl v.ℓ)

def integral : X.Coh v →ₗ[PadicAlgCl v.ℓ] PadicAlgCl v.ℓ := (AlgebraTensorModule.rid ℚ_[v.ℓ] _ _).toLinearMap ∘ₗ
  (Chow.integral (Z := X.bar) v.h X.d (Limits.pullback.snd X.f _) ∘ₗ DirectSum.component ℚ_[v.ℓ] ℕ (H v.ℓ X.bar) (2 * X.d)).baseChange (PadicAlgCl v.ℓ)

def degree (n : ℤ) : Submodule (PadicAlgCl v.ℓ) (X.Coh v) := (⨆ (i : ℕ) (_ : i = n), LinearMap.range (X.incl v i) : Submodule _ (X.V v))

theorem isAlgebraic_id : Family.IsAlgebraic (E := E) (X := X) (Y := X) 0 fun _ => .id := by
  have id : UnitarySimilitudeShimura.bcMap (algebraMap k CharactersWithLocalConditions.Qb) (𝟙 X.X) (Category.id_comp X.f) = 𝟙 X.bar := by
    apply Limits.pullback.hom_ext <;> simp [UnitarySimilitudeShimura.bcMap]
  obtain ⟨p, hp⟩ := Category.isAlgebraic_pull (E := E) Leaves.push (𝟙 X.X) (Category.id_comp _)
  exact ⟨p, fun v => ((congrArg (LinearMap.baseChange _) ((congrArg (pullTotal (X := X.bar) (Z := X.bar) v.ℓ) id).trans Category.pullTotal_id)).trans
    LinearMap.baseChange_id).symm.trans (hp v)⟩

variable (E) in
abbrev motive : Motive k E := ⟨X, fun _ => .id, 0, X.isAlgebraic_id, fun _ => rfl⟩

variable (W Y) in
structure Product where
  fst : W ⟶ X
  snd : W ⟶ Y
  isPullback : IsPullback fst.1 snd.1 X.f Y.f
  dim : W.d = X.d + Y.d

variable {X}

def Product.cross (Q : Product W X Y) (v : Place E) : X.Coh v →ₗ[PadicAlgCl v.ℓ] Y.Coh v →ₗ[PadicAlgCl v.ℓ] W.Coh v := (W.mul v).compl₁₂ (pull Q.fst v) (pull Q.snd v)

def IsUnion (a : X ⟶ W) (b : Y ⟶ W) : Prop := IsOpenImmersion a.1 ∧ IsOpenImmersion b.1 ∧ IsCompl (Set.range a.1) (Set.range b.1) ∧ X.d = W.d ∧ Y.d = W.d

end Variety

namespace Motive

variable (M : Motive k E) (v : Place E)

def π : M.X.Coh v →ₗ[PadicAlgCl v.ℓ] M.X.Coh v := M.p v

def ρ (g : Gal(CharactersWithLocalConditions.Qb/k)) : M.X.Coh v →ₗ[PadicAlgCl v.ℓ] M.X.Coh v := M.galois v g

def Hom.app {M N : Motive k E} (u : M.Hom N) (v : Place E) : M.X.Coh v →ₗ[PadicAlgCl v.ℓ] N.X.Coh v := u.1 v

abbrev twist (n : ℤ) : Motive k E := { M with m := M.m + n }

def IsPart (w : ℤ) {n : ℕ} (R : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin n) (PadicAlgCl v.ℓ)) : Prop :=
  ∃ ι : (Fin n → PadicAlgCl v.ℓ) →ₗ[PadicAlgCl v.ℓ] M.X.Coh v, Function.Injective ι ∧ ι.range = (M.X.degree v (w - 2 * M.m)).map (M.π v) ∧
    ∀ g x, ι ((R g).val *ᵥ x) = M.ρ v g (ι x)

end Motive

end MainClauses.ArithmeticGeometry.Chow

namespace MainClauses.ArithmeticGeometry.ProperChow

open Chow (Place Total cupTotal pullTotal)

attribute [local instance] Place.prime

variable {k : CharactersWithLocalConditions.Fld} {E : Type} [Field E] {X Y : Variety k} (v : Place E)

variable (X) in
def Variety.Coh : Type := PadicAlgCl v.ℓ ⊗[ℚ_[v.ℓ]] Total v.ℓ X.bar

instance instAddCommGroupCoh : AddCommGroup (X.Coh v) := inferInstanceAs (AddCommGroup (PadicAlgCl v.ℓ ⊗[ℚ_[v.ℓ]] Total v.ℓ X.bar))

instance instModulePadicAlgClℓCoh : Module (PadicAlgCl v.ℓ) (X.Coh v) := inferInstanceAs (Module (PadicAlgCl v.ℓ) (PadicAlgCl v.ℓ ⊗[ℚ_[v.ℓ]] Total v.ℓ X.bar))

variable (X) in
def Variety.ρ (g : Gal(CharactersWithLocalConditions.Qb/k)) : X.Coh v →ₗ[PadicAlgCl v.ℓ] X.Coh v := (X.galois v.ℓ g).baseChange (PadicAlgCl v.ℓ)

variable (X) in
def Variety.mul : X.Coh v →ₗ[PadicAlgCl v.ℓ] X.Coh v →ₗ[PadicAlgCl v.ℓ] X.Coh v := (cupTotal v.ℓ X.bar).baseChange (PadicAlgCl v.ℓ)

def Variety.pull {a : Y.X ⟶ X.X} (w : a ≫ X.f = Y.f) : X.Coh v →ₗ[PadicAlgCl v.ℓ] Y.Coh v :=
  (pullTotal (X := X.bar) (Z := Y.bar) v.ℓ (UnitarySimilitudeShimura.bcMap (algebraMap k CharactersWithLocalConditions.Qb) a w)).baseChange (PadicAlgCl v.ℓ)

def Roof.app {r : ℤ} (z : Roof X Y r) (v : Place E) : X.Coh v →ₗ[PadicAlgCl v.ℓ] Y.Coh v := (z.act v.h).baseChange (PadicAlgCl v.ℓ)

def Chart.pull (C : Chart X) (v : Place E) : X.Coh v →ₗ[PadicAlgCl v.ℓ] C.Y.Coh v := (C.up v.ℓ).baseChange (PadicAlgCl v.ℓ)

def Chart.push (C : Chart X) (v : Place E) : C.Y.Coh v →ₗ[PadicAlgCl v.ℓ] X.Coh v := (C.down v.h).baseChange (PadicAlgCl v.ℓ)

end MainClauses.ArithmeticGeometry.ProperChow
