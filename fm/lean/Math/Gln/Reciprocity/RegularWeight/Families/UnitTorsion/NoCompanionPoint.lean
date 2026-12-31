import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.LocalStatements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Statements
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.Statements
section

open scoped Matrix Classical
open PadicHodge Polynomial Filter

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace T
variable (p : ℕ) [Fact p.Prime]
def NoCompanionPointLimit : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p)) (f m : ℕ) (T : Finset (Γ p)) (π : Γ p → Qp p),
  PeriodModule.Big H E → EmbeddingRepresentatives H f T π → ∃ M₀ > 0, ∀ (IsB : Sg E → Prop) (χ : Fin m → Γ p → (OE E)ˣ) (α : Fin m → Qp p) (wt wt' w₁ : Γ p → Fin m → ℤ)
  (ρ' : Γ p → GL (Fin m) (OE E)), (∀ l, IsCrystallineCharacter H f (χ l) (α l) fun δ => wt δ l) →
  (∀ s t : Finset (Fin m), s.card = t.card → ∏ l ∈ s, α l = ∏ l ∈ t, α l → s = t) → (∀ a b, α a ≠ (p : Qp p) ^ f * α b) →
  (∀ h ∈ H, ∀ l, (p : OE E) ∣ ((χ l h : (OE E)ˣ) : OE E) - 1) → (∀ h ∈ H, (p : ℤ_[p]) ∣ chi h - 1) →
  (∀ δ σ, PeriodModule.Cmp δ σ → (IsB σ → StrictMono (wt δ)) ∧ (¬ IsB σ → StrictAnti (wt δ))) →
  PeriodModule.Rp H (fun h => (ρ' h).val) → (∀ δ, PhiModuleTheory.T.DBs (toL ρ') δ (wt' δ)) → (∀ δ δ', SameFixedFieldEmbedding H δ δ' → w₁ δ = w₁ δ') →
  ∃ Z : Finset ℤ, ∀ j ∉ Z, ∀ (n : ℤ) (M : ℕ) (w s : Γ p → Fin (m + m) → ℤ), M₀ ∣ M →
    (∀ δ δ', SameFixedFieldEmbedding H δ δ' → w δ = w δ' ∧ s δ = s δ') → (∀ δ l, w δ (Fin.castAdd m l) = w₁ δ l + n) →
    (∀ δ l l', w δ (Fin.castAdd m l) < w δ (Fin.natAdd m l') ∧ wt δ l < wt' δ l' - j) →
    LimPts H f T π m M (fun h => (PeriodModule.cyclotomicTwist₂ (-n) (fun h => Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (Matrix.diagonal fun l => ((χ l h : (OE E)ˣ) : OE E)) 0 0 (PeriodModule.cyclotomicTwist₂ j (fun h => (ρ' h).val) h))) h).map (OE E).val) w s
      (fun i => ∏ l : Fin m, if l.val < i then (((p : Qp p) ^ f) ^ n * α l) else 1) →
    ∀ δ σ, PeriodModule.Cmp δ σ → IsB σ → w₁ δ = wt δ
end T
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory

noncomputable section
namespace Classicality
namespace ShortFiveLemma

theorem short5 {M N L M' N' L' : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L] [AddCommGroup M']
    [AddCommGroup N'] [AddCommGroup L'] (f : M →+ N) (g : N →+ L) (f' : M' →+ N') (g' : N' →+ L') (a : M →+ M')
    (b : N →+ N') (c : L →+ L') (hf : Function.Injective f') (hg : Function.Surjective g) (he : Function.Exact f g)
    (he' : Function.Exact f' g') (h1 : ∀ x, b (f x) = f' (a x)) (h2 : ∀ y, c (g y) = g' (b y))
    (ha : Function.Bijective a) (hc : Function.Bijective c) : Function.Bijective b := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro y hy
    have : g y = 0 := hc.1 (by rw [h2, hy, map_zero, map_zero])
    obtain ⟨x, rfl⟩ := (he y).1 this
    have : a x = 0 := hf (by rw [← h1, hy, map_zero])
    rw [ha.1 (this.trans (map_zero a).symm), map_zero]
  · intro y'
    obtain ⟨z, hz⟩ := hc.2 (g' y')
    obtain ⟨y, rfl⟩ := hg z
    have : g' (y' - b y) = 0 := by rw [map_sub, ← h2, hz, sub_self]
    obtain ⟨x', hx'⟩ := (he' _).1 this
    obtain ⟨x, rfl⟩ := ha.2 x'
    exact ⟨y + f x, by rw [map_add, h1, hx', add_sub_cancel]⟩

section
variable {A R Γ : Type} [CommRing A] [CommRing R] [Group Γ] {F F' : ModuleCat.{0} A ⥤ Rep.{0} R Γ} (τ : F ⟶ F')

theorem natApply {M N : ModuleCat.{0} A} (f : M ⟶ N) (v) :
    (τ.app N).hom ((F.map f).hom v) = (F'.map f).hom ((τ.app M).hom v) := by
  have := congrArg (fun h => h.hom v) (τ.naturality f)
  exact this
end
end ShortFiveLemma
end Classicality

namespace Classicality
namespace ShortFiveLemma
section
variable {A R Γ : Type} [CommRing A] [CommRing R] [Group Γ] {F F' : ModuleCat.{0} A ⥤ Rep.{0} R Γ} (τ : F ⟶ F')

theorem step (ϖ : A) (hF : ExF F) (hF' : ExF F') (j : ℕ)
    (h1 : ∀ X : ModuleCat.{0} A, Finite X → (∀ v : X, ϖ • v = 0) → Function.Bijective (τ.app X).hom)
    (hj : ∀ X : ModuleCat.{0} A, Finite X → (∀ v : X, ϖ ^ j • v = 0) → Function.Bijective (τ.app X).hom)
    (Y : Type) [AddCommGroup Y] [Module A Y] (hY : Finite Y) (hv : ∀ v : Y, ϖ ^ (j + 1) • v = 0) :
    Function.Bijective (τ.app (ModuleCat.of A Y)).hom := by
  let S := LinearMap.range (ϖ • LinearMap.id : Y →ₗ[A] Y)
  have e := LinearMap.exact_subtype_mkQ S
  have hi : Function.Injective S.subtype := S.injective_subtype
  have hs : Function.Surjective S.mkQ := S.mkQ_surjective
  obtain ⟨i1, s1, e1⟩ := hF S Y (Y ⧸ S) S.subtype S.mkQ hY hi hs e
  obtain ⟨i2, s2, e2⟩ := hF' S Y (Y ⧸ S) S.subtype S.mkQ hY hi hs e
  have fS : Finite S := Subtype.finite
  have fQ : Finite (Y ⧸ S) := Finite.of_surjective _ hs
  have bS := hj (ModuleCat.of A S) fS (by
    rintro ⟨_, x, rfl⟩
    apply Subtype.ext
    show ϖ ^ j • ϖ • x = 0
    rw [smul_smul, ← pow_succ]; exact hv x)
  have bQ := h1 (ModuleCat.of A (Y ⧸ S)) fQ (by
    intro v
    obtain ⟨x, rfl⟩ := hs v
    show S.mkQ (ϖ • x) = 0
    exact (Submodule.Quotient.mk_eq_zero S).2 ⟨x, rfl⟩)
  exact short5 (fm F S.subtype).toAddMonoidHom (fm F S.mkQ).toAddMonoidHom (fm F' S.subtype).toAddMonoidHom
    (fm F' S.mkQ).toAddMonoidHom (τ.app (ModuleCat.of A S)).hom.toLinearMap.toAddMonoidHom
    (τ.app (ModuleCat.of A Y)).hom.toLinearMap.toAddMonoidHom (τ.app (ModuleCat.of A (Y ⧸ S))).hom.toLinearMap.toAddMonoidHom
    i2 s1 e1 e2 (fun x => natApply τ _ x) (fun y => natApply τ _ y) bS bQ

theorem holds : ∀ (A R Γ : Type) [CommRing A] [CommRing R] [Group Γ] (F F' : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (τ : F ⟶ F') (ϖ : A)
    (k : ℕ), ϖ ^ k = 0 → ExF F → ExF F' → (∀ X : ModuleCat.{0} A, Finite X → (∀ v : X, ϖ • v = 0) → Function.Bijective (τ.app X).hom) →
    ∀ X : ModuleCat.{0} A, Finite X → Function.Bijective (τ.app X).hom := by
  intro A R Γ _ _ _ F F' τ ϖ k hk hF hF' h1 X hX
  have key : ∀ j, ∀ X : ModuleCat.{0} A, Finite X → (∀ v : X, ϖ ^ j • v = 0) → Function.Bijective (τ.app X).hom := by
    intro j
    induction j with
    | zero =>
      intro X hX hv
      exact h1 X hX fun v => by rw [show v = 0 by simpa using hv v, smul_zero]
    | succ j ih =>
      intro X hX hv
      exact step τ ϖ hF hF' j h1 ih X hX hv
  exact key k X hX fun v => by rw [hk, zero_smul]
end
end ShortFiveLemma
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped TensorProduct

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace BaseChangeAction
section
variable {O A Γ : Type} [CommRing O] [CommRing A] [Algebra O A] [Group Γ] {R₀ : Type} [CommRing R₀] [Algebra O R₀]
  (F : ModuleCat.{0} O ⥤ Rep.{0} R₀ Γ) [F.Additive]

abbrev UnderlyingFunctorGroup (M : ModuleCat.{0} A) : Type := (F.obj ((underlyingModuleFunctor O).obj M)).V

def functorialScalarAction (M : ModuleCat.{0} A) : A →+* Module.End R₀ (UnderlyingFunctorGroup F M) where
  toFun a := (F.map ((underlyingModuleFunctor O).map (a • 𝟙 M))).hom.toLinearMap
  map_one' := by
    ext v
    show (F.map ((underlyingModuleFunctor O).map ((1 : A) • 𝟙 M))).hom v = v
    rw [one_smul, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]; rfl
  map_mul' a b := by
    ext v
    show (F.map ((underlyingModuleFunctor O).map ((a * b) • 𝟙 M))).hom v = (F.map ((underlyingModuleFunctor O).map (a • 𝟙 M))).hom ((F.map ((underlyingModuleFunctor O).map (b • 𝟙 M))).hom v)
    rw [show (a * b) • 𝟙 M = (b • 𝟙 M) ≫ (a • 𝟙 M) by simp [smul_smul], CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]; rfl
  map_zero' := by
    ext v
    show (F.map ((underlyingModuleFunctor O).map ((0 : A) • 𝟙 M))).hom v = 0
    rw [zero_smul, CategoryTheory.Functor.map_zero, CategoryTheory.Functor.map_zero]; rfl
  map_add' a b := by
    ext v
    show (F.map ((underlyingModuleFunctor O).map ((a + b) • 𝟙 M))).hom v = (F.map ((underlyingModuleFunctor O).map (a • 𝟙 M))).hom v + (F.map ((underlyingModuleFunctor O).map (b • 𝟙 M))).hom v
    rw [add_smul, CategoryTheory.Functor.map_add, CategoryTheory.Functor.map_add]; rfl

theorem functorialScalarAction_apply (M : ModuleCat.{0} A) (a : A) (v) : functorialScalarAction F M a v = (F.map ((underlyingModuleFunctor O).map (a • 𝟙 M))).hom v := rfl

theorem functorialScalarAction_naturality {M N : ModuleCat.{0} A} (f : M ⟶ N) (a : A) (v) :
    (F.map ((underlyingModuleFunctor O).map f)).hom (functorialScalarAction F M a v) = functorialScalarAction F N a ((F.map ((underlyingModuleFunctor O).map f)).hom v) := by
  rw [functorialScalarAction_apply, functorialScalarAction_apply]
  show (F.map ((underlyingModuleFunctor O).map (a • 𝟙 M)) ≫ F.map ((underlyingModuleFunctor O).map f)).hom v = (F.map ((underlyingModuleFunctor O).map f) ≫ F.map ((underlyingModuleFunctor O).map (a • 𝟙 N))).hom v
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  simp

theorem rho_functorialScalarAction (M : ModuleCat.{0} A) (a : A) (γ : Γ) (v) : (F.obj ((underlyingModuleFunctor O).obj M)).ρ γ (functorialScalarAction F M a v) = functorialScalarAction F M a ((F.obj ((underlyingModuleFunctor O).obj M)).ρ γ v) :=
  (Rep.hom_comm_apply (F.map ((underlyingModuleFunctor O).map (a • 𝟙 M))) γ v).symm
end
end BaseChangeAction
end Classicality

namespace Classicality
namespace BaseChangeAction
section
variable {O A Γ : Type} [CommRing O] [CommRing A] [Algebra O A] [Group Γ] {R₀ : Type} [CommRing R₀] [Algebra O R₀]
  (F : ModuleCat.{0} O ⥤ Rep.{0} R₀ Γ) [F.Additive]

abbrev endAlgebraCompHom (M : ModuleCat.{0} A) : Algebra O (Module.End R₀ (UnderlyingFunctorGroup F M)) := Algebra.compHom _ (algebraMap O R₀)

theorem isScalarTower_end (M : ModuleCat.{0} A) : letI := endAlgebraCompHom F M; IsScalarTower O R₀ (Module.End R₀ (UnderlyingFunctorGroup F M)) := by
  letI := endAlgebraCompHom F M
  exact ⟨fun o r x => by
    show (o • r) • x = algebraMap O R₀ o • (r • x)
    rw [Algebra.smul_def o r, mul_smul]⟩

def SmulHyp : Prop := ∀ (M : ModuleCat.{0} A) (o : O) v, functorialScalarAction F M (algebraMap O A o) v = algebraMap O R₀ o • v

def tensorScalarAction (hs : SmulHyp (A := A) F) (M : ModuleCat.{0} A) : TensorExtensionRing O A R₀ →+* Module.End R₀ (UnderlyingFunctorGroup F M) :=
  letI := endAlgebraCompHom F M
  haveI := isScalarTower_end F M
  (Algebra.TensorProduct.lift (Algebra.ofId R₀ (Module.End R₀ (UnderlyingFunctorGroup F M)))
    (⟨functorialScalarAction F M, fun o => LinearMap.ext fun v => (hs M o v).trans (Module.algebraMap_end_apply R₀ R₀ _ _ _).symm⟩ :
      A →ₐ[O] Module.End R₀ (UnderlyingFunctorGroup F M))
    fun r a => LinearMap.ext fun v => by
      show r • functorialScalarAction F M a v = functorialScalarAction F M a (r • v)
      rw [map_smul]).toRingHom

theorem tensorScalarAction_tmul (hs : SmulHyp (A := A) F) (M : ModuleCat.{0} A) (x : R₀) (a : A) (v) :
    tensorScalarAction F hs M (x ⊗ₜ a) v = x • functorialScalarAction F M a v := by
  unfold tensorScalarAction
  rfl

theorem tensorScalarAction_comm (hs : SmulHyp (A := A) F) {M N : ModuleCat.{0} A} (T : UnderlyingFunctorGroup F M →ₗ[R₀] UnderlyingFunctorGroup F N)
    (hT : ∀ a v, T (functorialScalarAction F M a v) = functorialScalarAction F N a (T v)) (r : R₀ ⊗[O] A) (v) :
    T (tensorScalarAction F hs M r v) = tensorScalarAction F hs N r (T v) := by
  induction r using TensorProduct.induction_on with
  | zero =>
    show T (tensorScalarAction F hs M (0 : TensorExtensionRing O A R₀) v) = tensorScalarAction F hs N (0 : TensorExtensionRing O A R₀) (T v)
    simp only [map_zero, LinearMap.zero_apply]
  | tmul x a => rw [tensorScalarAction_tmul, tensorScalarAction_tmul, map_smul, hT]
  | add r r' h h' =>
    have hM := congrArg (fun g => g v) (map_add (tensorScalarAction F hs M) r r')
    have hN := congrArg (fun g => g (T v)) (map_add (tensorScalarAction F hs N) r r')
    simp only [LinearMap.add_apply] at hM hN
    exact (congrArg T hM).trans ((map_add T _ _).trans ((congrArg₂ (· + ·) h h').trans hN.symm))
end
end BaseChangeAction
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped TensorProduct

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace BaseChangeFunctor
open BaseChangeAction
section
variable {O A Γ : Type} [CommRing O] [CommRing A] [Algebra O A] [Group Γ] {R₀ : Type} [CommRing R₀] [Algebra O R₀]
  (F : ModuleCat.{0} O ⥤ Rep.{0} R₀ Γ) [F.Additive] (hs : SmulHyp (A := A) F)

def TensorScalarModule (_h : SmulHyp (A := A) F) (M : ModuleCat.{0} A) : Type := UnderlyingFunctorGroup F M
instance (M : ModuleCat.{0} A) : AddCommGroup (TensorScalarModule F hs M) := inferInstanceAs (AddCommGroup (UnderlyingFunctorGroup F M))
instance (M : ModuleCat.{0} A) : Module (TensorExtensionRing O A R₀) (TensorScalarModule F hs M) := Module.compHom (UnderlyingFunctorGroup F M) (tensorScalarAction F hs M)

def tensorScalarRepresentation (M : ModuleCat.{0} A) : Representation (TensorExtensionRing O A R₀) Γ (TensorScalarModule F hs M) where
  toFun γ :=
    { toFun := (F.obj ((underlyingModuleFunctor O).obj M)).ρ γ
      map_add' := map_add _
      map_smul' := fun r v => tensorScalarAction_comm F hs ((F.obj ((underlyingModuleFunctor O).obj M)).ρ γ) (fun a w => (rho_functorialScalarAction F M a γ w)) r v }
  map_one' := LinearMap.ext fun v => LinearMap.congr_fun (map_one (F.obj ((underlyingModuleFunctor O).obj M)).ρ) v
  map_mul' x y := LinearMap.ext fun v => LinearMap.congr_fun (map_mul (F.obj ((underlyingModuleFunctor O).obj M)).ρ x y) v

def tensorScalarMap {M N : ModuleCat.{0} A} (f : M ⟶ N) : TensorScalarModule F hs M →ₗ[TensorExtensionRing O A R₀] TensorScalarModule F hs N where
  toFun := (F.map ((underlyingModuleFunctor O).map f)).hom
  map_add' := map_add _
  map_smul' := fun r v => tensorScalarAction_comm F hs (F.map ((underlyingModuleFunctor O).map f)).hom.toLinearMap (fun a w => functorialScalarAction_naturality F f a w) r v

def Fn : ModuleCat.{0} A ⥤ Rep.{0} (TensorExtensionRing O A R₀) Γ where
  obj M := Rep.of (X := TensorScalarModule F hs M) (tensorScalarRepresentation F hs M)
  map f := Rep.ofHom ⟨tensorScalarMap F hs f, fun γ => LinearMap.ext fun v => Rep.hom_comm_apply (F.map ((underlyingModuleFunctor O).map f)) γ v⟩
  map_id M := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v => by
    show (F.map ((underlyingModuleFunctor O).map (𝟙 M))).hom v = v
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]; rfl))
  map_comp f g := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v => by
    show (F.map ((underlyingModuleFunctor O).map (f ≫ g))).hom v = (F.map ((underlyingModuleFunctor O).map g)).hom ((F.map ((underlyingModuleFunctor O).map f)).hom v)
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]; rfl))

theorem Fn_map_apply {M N : ModuleCat.{0} A} (f : M ⟶ N) (v) : ((Fn F hs).map f).hom v = (F.map ((underlyingModuleFunctor O).map f)).hom v := rfl

instance : (Fn F hs).Additive := ⟨fun {M N f g} => by
  ext v
  show (F.map ((underlyingModuleFunctor O).map (f + g))).hom v = (F.map ((underlyingModuleFunctor O).map f)).hom v + (F.map ((underlyingModuleFunctor O).map g)).hom v
  rw [CategoryTheory.Functor.map_add, CategoryTheory.Functor.map_add]; rfl⟩
end
end BaseChangeFunctor
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped TensorProduct

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace BaseChangeLevel
open BaseChangeAction BaseChangeFunctor
section
variable {O A Γ : Type} [CommRing O] [CommRing A] [Algebra O A] [Group Γ]

theorem smulHyp_of_eq_algebraMap {R₀ : Type} [CommRing R₀] [Algebra O R₀] (F : ModuleCat.{0} O ⥤ Rep.{0} R₀ Γ) [F.Additive] (s : O →+* R₀)
    (hF : ∀ (M : Type) [AddCommGroup M] [Module O M] (o : O) v, fm F (o • LinearMap.id : M →ₗ[O] M) v = s o • v)
    (h : s = algebraMap O R₀) : SmulHyp (A := A) F := by
  intro M o v
  rw [functorialScalarAction_apply, ← h]
  letI : Module O M := Module.compHom M (algebraMap O A)
  have := hF M o v
  exact this

def restrictScalarsLinearMap₂ {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (φ : M →ₗ[A] N) :
    letI := Module.compHom M (algebraMap O A); letI := Module.compHom N (algebraMap O A); M →ₗ[O] N :=
  letI := Module.compHom M (algebraMap O A); letI := Module.compHom N (algebraMap O A)
  { toFun := φ, map_add' := φ.map_add, map_smul' := fun c v => φ.map_smul (algebraMap O A c) v }

theorem kill {N : Type} [AddCommGroup N] [Module A N] (J : Ideal O) (I : Ideal A) (hJ : J.map (algebraMap O A) ≤ I) (k : ℕ)
    (h : (I ^ k • ⊤ : Submodule A N) = ⊥) : letI := Module.compHom N (algebraMap O A); (J ^ k • ⊤ : Submodule O N) = ⊥ := by
  letI := Module.compHom N (algebraMap O A)
  rw [eq_bot_iff, Submodule.smul_le]
  intro r hr v _
  have h1 : algebraMap O A r ∈ I ^ k := by
    have := Ideal.mem_map_of_mem (algebraMap O A) hr
    rw [Ideal.map_pow] at this
    exact Ideal.pow_right_mono hJ k this
  have h2 : algebraMap O A r • v ∈ (I ^ k • ⊤ : Submodule A N) := Submodule.smul_mem_smul h1 trivial
  rw [h] at h2
  exact (Submodule.mem_bot O).2 ((Submodule.mem_bot A).1 h2)
end
end BaseChangeLevel
end Classicality

namespace Classicality
namespace BaseChangeLevel
open BaseChangeAction BaseChangeFunctor
section
variable {O A Γ : Type} [CommRing O] [CommRing A] [Algebra O A] [Group Γ] {U : Ultrafilter ℕ} {R₀ : ℕ → Type}
  [∀ n, CommRing (R₀ n)] [∀ n, Algebra O (R₀ n)]

theorem smulHyp_of_s_eq_algebraMap (𝒳₀ : PrimeToPFunctor O Γ U R₀) (h0 : ∀ n, 𝒳₀.s n = algebraMap O (R₀ n)) (n : ℕ) :
    haveI := 𝒳₀.add n; SmulHyp (A := A) (𝒳₀.F n) :=
  haveI := 𝒳₀.add n; smulHyp_of_eq_algebraMap (𝒳₀.F n) (𝒳₀.s n) (𝒳₀.smul n) (h0 n)

def levelBaseExtension (𝒳₀ : PrimeToPFunctor O Γ U R₀) (I : Ideal A) (h0 : ∀ n, 𝒳₀.s n = algebraMap O (R₀ n))
    (hI : 𝒳₀.I.map (algebraMap O A) ≤ I) : PrimeToPFunctor A Γ U fun n => TensorExtensionRing O A (R₀ n) where
  s n := TensorExtensionRing.inr O A (R₀ n)
  I := I
  κ := 𝒳₀.κ
  lim := 𝒳₀.lim
  F n := haveI := 𝒳₀.add n; Fn (𝒳₀.F n) (smulHyp_of_s_eq_algebraMap 𝒳₀ h0 n)
  add n := haveI := 𝒳₀.add n; inferInstance
  smul n M _ _ a v := by
    haveI := 𝒳₀.add n
    have h := tensorScalarAction_tmul (𝒳₀.F n) (smulHyp_of_s_eq_algebraMap 𝒳₀ h0 n) (ModuleCat.of A M) (1 : R₀ n) a v
    rw [one_smul] at h
    refine Eq.trans ?_ h.symm
    rfl
  exact n M N L _ _ _ _ _ _ φ ψ hN hk hi hs he := by
    haveI := 𝒳₀.add n
    letI : Module O M := Module.compHom M (algebraMap O A)
    letI : Module O N := Module.compHom N (algebraMap O A)
    letI : Module O L := Module.compHom L (algebraMap O A)
    exact 𝒳₀.exact n M N L (restrictScalarsLinearMap₂ φ) (restrictScalarsLinearMap₂ ψ) hN (kill 𝒳₀.I I hI (𝒳₀.κ n) hk) hi hs he

def identityComparisonMap (𝒳₀ : PrimeToPFunctor O Γ U R₀) (I : Ideal A) (h0 : ∀ n, 𝒳₀.s n = algebraMap O (R₀ n))
    (hI : 𝒳₀.I.map (algebraMap O A) ≤ I) (n : ℕ) (M : ModuleCat.{0} A) :
    (((levelBaseExtension 𝒳₀ I h0 hI).F n).obj M).V →+ ((underlyingModuleFunctor O ⋙ 𝒳₀.F n).obj M).V where
  toFun v := v
  map_zero' := rfl
  map_add' _ _ := rfl

theorem extIsExt (𝒳₀ : PrimeToPFunctor O Γ U R₀) (I : Ideal A) (h0 : ∀ n, 𝒳₀.s n = algebraMap O (R₀ n))
    (hI : 𝒳₀.I.map (algebraMap O A) ≤ I) : IsExt 𝒳₀ (levelBaseExtension 𝒳₀ I h0 hI) (identityComparisonMap 𝒳₀ I h0 hI) where
  s₀ := h0
  s₁ _ := rfl
  kap := rfl
  le := hI
  bij _ _ _ := Function.bijective_id
  act _ _ _ _ := rfl
  lin n M r v := by
    haveI := 𝒳₀.add n
    have h := tensorScalarAction_tmul (𝒳₀.F n) (smulHyp_of_s_eq_algebraMap 𝒳₀ h0 n) M r (1 : A) v
    rw [map_one] at h
    exact h
  nat _ _ _ _ _ := rfl

theorem holdsB : ∀ (O A Γ : Type) [CommRing O] [CommRing A] [Algebra O A] [Group Γ] (U : Ultrafilter ℕ) (R₀ : ℕ → Type)
    [∀ n, CommRing (R₀ n)] [∀ n, Algebra O (R₀ n)] (𝒳₀ : PrimeToPFunctor O Γ U R₀) (I : Ideal A), (∀ n, 𝒳₀.s n = algebraMap O (R₀ n)) →
    𝒳₀.I.map (algebraMap O A) ≤ I → ∃ (𝒳 : PrimeToPFunctor A Γ U fun n => TensorExtensionRing O A (R₀ n)) (e : _), 𝒳.I = I ∧ IsExt 𝒳₀ 𝒳 e ∧
      ∀ n X, Function.Bijective (e n X) :=
  fun O A Γ _ _ _ _ U R₀ _ _ 𝒳₀ I h0 hI =>
    ⟨levelBaseExtension 𝒳₀ I h0 hI, identityComparisonMap 𝒳₀ I h0 hI, rfl, extIsExt 𝒳₀ I h0 hI, fun _ _ => Function.bijective_id⟩
end
end BaseChangeLevel
end Classicality
end
end
section

open ChangeOfWeight Filter
open scoped Classical

noncomputable section
namespace Classicality
namespace KoszulKilling
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ}

def homKos {T T' : ComplexTower₂ R} (φ : T.Hom T') : ∀ θ : List (∀ n, R n), (T.kos θ).Hom (T'.kos θ)
  | [] => φ
  | c :: l => (homKos φ l).cone c

theorem shortExact_koszul (hLaw : T.TwLaw) {T₁ T₂ T₃ : ComplexTower₂ R} (f : T₁.Hom T₂) (g : T₂.Hom T₃) (hs : ComplexTower₂.Ses U f g) :
    ∀ θ, ComplexTower₂.Ses U (homKos f θ) (homKos g θ)
  | [] => hs
  | c :: l => (hLaw R U).2.2.2.2.2.1 _ _ _ _ _ c (shortExact_koszul hLaw f g hs l)

theorem bdd_kos (hLaw : T.TwLaw) {T : ComplexTower₂ R} (h : T.Bdd U) : ∀ θ, (T.kos θ).Bdd U
  | [] => h
  | c :: l => ((hLaw R U).2.2.2.2.1 _ c).1 (bdd_kos hLaw h l)

theorem onto_kos (hLaw : T.TwLaw) {T : ComplexTower₂ R} (h : T.Onto U) : ∀ θ, (T.kos θ).Onto U
  | [] => h
  | c :: l => ((hLaw R U).2.2.2.2.1 _ c).2.1 (onto_kos hLaw h l)

theorem kills_mul_left {T : ComplexTower₂ R} {j : ℕ} {b : ∀ n, R n} (h : T.KillsCohomology₂ U j b) (d : ∀ n, R n) : T.KillsCohomology₂ U j (d * b) := by
  intro i
  filter_upwards [h i] with n hn x
  rw [Pi.mul_apply, mul_smul, hn, smul_zero]

theorem koszul_kills_pow (hLaw : T.TwLaw) {T : ComplexTower₂ R} {c : ∀ n, R n} (h : ∀ j, T.KillsCohomology₂ U j c) :
    ∀ θ : List (∀ n, R n), ∀ j, (T.kos θ).KillsCohomology₂ U j (c ^ 2 ^ θ.length)
  | [] => by intro j; rw [List.length_nil, pow_zero, pow_one]; exact h j
  | d :: l => by
    have ih := koszul_kills_pow hLaw h l
    have hc := (hLaw R U).2.2.2.2.1 (T.kos l) d
    have e : c ^ 2 ^ (d :: l).length = c ^ 2 ^ l.length * c ^ 2 ^ l.length := by
      rw [List.length_cons, pow_succ, pow_mul, sq]
    intro j
    rw [e]
    cases j with
    | zero => exact kills_mul_left (hc.2.2.2.2.2.1 _ (ih 0)) _
    | succ j => exact hc.2.2.2.2.2.2.1 j _ _ (ih j) (ih (j + 1))

theorem tower_kil_pow_of_le {T : ComplexTower₂ R} {j : ℕ} {c : ∀ n, R n} {e e' : ℕ} (h : T.KillsCohomology₂ U j (c ^ e)) (he : e ≤ e') : T.KillsCohomology₂ U j (c ^ e') := by
  rw [← Nat.sub_add_cancel he, pow_add]
  exact kills_mul_left h _
end KoszulKilling
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

noncomputable section
namespace Classicality
namespace KoszulConeHom
section
variable {S : Type} [CommRing S]
theorem cone_comp {C C' C'' : NonnegCochainComplex S} {φ : NonnegCochainMap C C} {φ' : NonnegCochainMap C' C'} {φ'' : NonnegCochainMap C'' C''} (f : NonnegCochainMap C C')
    (g : NonnegCochainMap C' C'') (h : NonnegCochainMap C C'') (hf : ∀ j v, f.f j (φ.f j v) = φ'.f j (f.f j v))
    (hg : ∀ j v, g.f j (φ'.f j v) = φ''.f j (g.f j v)) (hh : ∀ j v, h.f j (φ.f j v) = φ''.f j (h.f j v))
    (e : ∀ j v, g.f j (f.f j v) = h.f j v) :
    ∀ j v, (NonnegCochainMap.coneMap g hg).f j ((NonnegCochainMap.coneMap f hf).f j v) = (NonnegCochainMap.coneMap h hh).f j v
  | 0, v => Prod.ext (e 0 v.1) rfl
  | j + 1, v => Prod.ext (e (j + 1) v.1) (e j v.2)
theorem cone_congr {C C' : NonnegCochainComplex S} {φ : NonnegCochainMap C C} {φ' : NonnegCochainMap C' C'} (f h : NonnegCochainMap C C')
    (hf : ∀ j v, f.f j (φ.f j v) = φ'.f j (f.f j v)) (hh : ∀ j v, h.f j (φ.f j v) = φ'.f j (h.f j v))
    (e : ∀ j v, f.f j v = h.f j v) : ∀ j v, (NonnegCochainMap.coneMap f hf).f j v = (NonnegCochainMap.coneMap h hh).f j v
  | 0, v => Prod.ext (e 0 v.1) rfl
  | j + 1, v => Prod.ext (e (j + 1) v.1) (e j v.2)
theorem cone_id {C : NonnegCochainComplex S} {φ : NonnegCochainMap C C} (f : NonnegCochainMap C C) (hf : ∀ j v, f.f j (φ.f j v) = φ.f j (f.f j v))
    (e : ∀ j v, f.f j v = v) : ∀ j v, (NonnegCochainMap.coneMap f hf).f j v = v
  | 0, v => Prod.ext (e 0 v.1) rfl
  | j + 1, v => Prod.ext (e (j + 1) v.1) (e j v.2)
end

variable {R : ℕ → Type} [∀ n, CommRing (R n)]
def kosMap {T T' : ComplexTower₂ R} {n i i' : ℕ} (f : NonnegCochainMap (T.X n i) (T'.X n i')) :
    ∀ θ : List (∀ n, R n), NonnegCochainMap ((T.kos θ).X n i) ((T'.kos θ).X n i')
  | [] => f
  | c :: l => NonnegCochainMap.coneMap (kosMap f l) fun j v => by simp [mulC]

theorem kos_comp {T T' T'' : ComplexTower₂ R} {n i i' i'' : ℕ} (f : NonnegCochainMap (T.X n i) (T'.X n i')) (g : NonnegCochainMap (T'.X n i') (T''.X n i''))
    (h : NonnegCochainMap (T.X n i) (T''.X n i'')) (e : ∀ j v, g.f j (f.f j v) = h.f j v) :
    ∀ θ j v, (kosMap g θ).f j ((kosMap f θ).f j v) = (kosMap h θ).f j v
  | [] => e
  | _ :: l => cone_comp _ _ _ _ _ _ (kos_comp f g h e l)
theorem kos_congr {T T' : ComplexTower₂ R} {n i i' : ℕ} (f h : NonnegCochainMap (T.X n i) (T'.X n i')) (e : ∀ j v, f.f j v = h.f j v) :
    ∀ θ j v, (kosMap f θ).f j v = (kosMap h θ).f j v
  | [] => e
  | _ :: l => cone_congr _ _ _ _ (kos_congr f h e l)
theorem kos_id {T : ComplexTower₂ R} {n i : ℕ} (f : NonnegCochainMap (T.X n i) (T.X n i)) (e : ∀ j v, f.f j v = v) :
    ∀ θ j v, (kosMap f θ).f j v = v
  | [] => e
  | _ :: l => cone_id _ _ (kos_id f e l)
theorem tr_kos (T : ComplexTower₂ R) (n : ℕ) {i i' : ℕ} (h : i ≤ i') :
    ∀ θ j v, ((T.kos θ).tr n h).f j v = (kosMap (T := T) (T' := T) (T.tr n h) θ).f j v
  | [] => fun _ _ => rfl
  | _ :: l => cone_congr _ _ (fun _ _ => by simp [mulC]) (fun _ _ => by simp [mulC]) (tr_kos T n h l)

def kosHom {T T' : ComplexTower₂ R} (φ : T.Hom T') (θ : List (∀ n, R n)) : (T.kos θ).Hom (T'.kos θ) where
  σ := φ.σ
  mono := φ.mono
  f n i := kosMap (φ.f n i) θ
  comm n i i' h j v := by
    rw [tr_kos, tr_kos, kos_comp _ _ ((φ.f n i).comp (T.tr n (φ.mono h))) (fun _ _ => rfl),
      kos_comp _ _ ((T'.tr n h).comp (φ.f n i')) (fun _ _ => rfl)]
    exact kos_congr _ _ (fun j v => φ.comm n h j v) θ j v
end KoszulConeHom
end Classicality
end
end
section

noncomputable section
namespace Classicality
namespace IdealTorsionFiniteness

def annihilatorModTorsion {T : Type} [CommRing T] (M : Type) [AddCommGroup M] [Module T M] (p : ℕ) : Ideal T where
  carrier := {t | ∀ x : M, ∃ e : ℕ, ((p : T) ^ e * t) • x = 0}
  add_mem' := by
    intro a b ha hb x
    obtain ⟨e1, h1⟩ := ha x
    obtain ⟨e2, h2⟩ := hb x
    refine ⟨e1 + e2, ?_⟩
    rw [mul_add, add_smul, pow_add,
      show (p:T)^e1 * (p:T)^e2 * a = (p:T)^e2 * ((p:T)^e1 * a) by ring, mul_smul, h1, smul_zero,
      show (p:T)^e1 * (p:T)^e2 * b = (p:T)^e1 * ((p:T)^e2 * b) by ring, mul_smul, h2, smul_zero, add_zero]
  zero_mem' := fun x => ⟨0, by simp⟩
  smul_mem' := by
    intro c a ha x
    obtain ⟨e, h⟩ := ha x
    refine ⟨e, ?_⟩
    rw [smul_eq_mul, show (p:T)^e * (c * a) = c * ((p:T)^e * a) by ring, mul_smul, h, smul_zero]

theorem fin_of_gen {A T : Type} [CommRing A] [CommRing T] (α : A →+* T) (I : Ideal T) {m : ℕ} (g : Fin m → T)
    (hg : ∀ t, ∃ c : Fin m → A, t - ∑ i, α (c i) * g i ∈ I) : ((Ideal.Quotient.mk I).comp α).Finite := by
  classical
  letI := ((Ideal.Quotient.mk I).comp α).toAlgebra
  refine ⟨⟨Finset.univ.image (fun i => Ideal.Quotient.mk I (g i)), ?_⟩⟩
  refine eq_top_iff.2 fun q _ => ?_
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨c, hc⟩ := hg t
  have ht : Ideal.Quotient.mk I t = ∑ i, c i • Ideal.Quotient.mk I (g i) := by
    rw [Ideal.Quotient.eq.2 hc, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_mul]
    rfl
  rw [ht]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))))

theorem pow_bound {A X : Type} [CommRing A] [AddCommGroup X] [Module A X] [IsNoetherian A X] (a : A) :
    ∃ e0 : ℕ, ∀ (v : X) (e : ℕ), a ^ e • v = 0 → a ^ e0 • v = 0 := by
  let f : ℕ →o Submodule A X := ⟨fun e => LinearMap.ker ((a ^ e) • LinearMap.id : X →ₗ[A] X), fun e e' hle v hv => by
    simp only [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply] at hv ⊢
    rw [← Nat.add_sub_cancel' hle, pow_add, mul_comm, mul_smul, hv, smul_zero]⟩
  obtain ⟨e0, he0⟩ := (monotone_stabilizes_iff_noetherian.mpr inferInstance) f
  refine ⟨e0, fun v e hv => ?_⟩
  rcases le_total e e0 with hle | hle
  · rw [← Nat.add_sub_cancel' hle, pow_add, mul_comm, mul_smul, hv, smul_zero]
  · have hm : v ∈ f e := by
      show v ∈ LinearMap.ker _
      simpa using hv
    rw [← he0 e hle] at hm
    have h2 : v ∈ LinearMap.ker ((a ^ e0) • LinearMap.id : X →ₗ[A] X) := hm
    simpa using h2

end IdealTorsionFiniteness
end Classicality
end
end
