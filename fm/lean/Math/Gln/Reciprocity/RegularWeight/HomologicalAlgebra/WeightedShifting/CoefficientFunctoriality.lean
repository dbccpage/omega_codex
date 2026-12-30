import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DegreeShifting.HeckeActionStatements
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Hermitian.SkewHermitianDimension
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.GeneralLinearFaces
section
open CategoryTheory
open ArithmeticGroupCohomology (Level Fn)
open AutomorphicCohomology (coefficientModule coefficientRepresentation)
noncomputable section
namespace WeightedShifting
namespace CoefficientModuleMaps
section gen
variable {S T 𝒢 Γ : Type} [CommRing S] [CommRing T] [Algebra S T] [Group 𝒢] [Group Γ] {K : Subgroup 𝒢}

theorem mem_triv {N : Type} [AddCommGroup N] [Module S N] {f : 𝒢 → N} :
    f ∈ (Level.triv S K).sub N ↔ ∀ k ∈ K, ∀ g, f (g * k) = f g := by
  constructor
  · intro h k hk g
    have := h ⟨k, hk⟩ g
    change f (g * k) = (1 : S) • f g at this
    rwa [one_smul] at this
  · intro h k g
    show f (g * k) = (1 : S) • f g
    rw [one_smul]; exact h k.1 k.2 g

theorem transl_lin {N₁ N₂ : Type} [AddCommGroup N₁] [Module S N₁] [AddCommGroup N₂] [Module S N₂]
    (ψ : N₁ →ₗ[S] N₂) (t : MonoidAlgebra S 𝒢) (f : 𝒢 → N₁) (g : 𝒢) :
    ArithmeticGroupCohomology.transl N₂ t (fun y => ψ (f y)) g = ψ (ArithmeticGroupCohomology.transl N₁ t f g) := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht]
  | single h c => simp [ArithmeticGroupCohomology.transl_single]

variable (a : (Level.triv S K).Act T) (ι : Γ →* 𝒢)
variable {N₁ N₂ N₃ : Type} [AddCommGroup N₁] [Module S N₁] [AddCommGroup N₂] [Module S N₂]
  [AddCommGroup N₃] [Module S N₃]

def postcompFn (ψ : N₁ →ₗ[S] N₂) (f : Fn a N₁) : Fn a N₂ :=
  ⟨fun g => ψ (f.val g), mem_triv.2 fun k hk g => by
    show ψ (f.val (g * k)) = ψ (f.val g)
    exact congrArg ψ ((mem_triv.1 f.2) k hk g)⟩

theorem postcompFn_val (ψ : N₁ →ₗ[S] N₂) (f : Fn a N₁) (g : 𝒢) : (postcompFn a ψ f).val g = ψ (f.val g) := rfl

def mapL (ψ : N₁ →ₗ[S] N₂) : Fn a N₁ →ₗ[T] Fn a N₂ where
  toFun := postcompFn a ψ
  map_add' f f' := ArithmeticGroupCohomology.Fn.ext fun g => map_add ψ (f.val g) (f'.val g)
  map_smul' t f := ArithmeticGroupCohomology.Fn.ext fun g => by
    show ψ (ArithmeticGroupCohomology.transl N₁ (a.op t) f.val g) = ArithmeticGroupCohomology.transl N₂ (a.op t) (fun y => ψ (f.val y)) g
    rw [transl_lin]

def coefficientMapHom {ρ₁ : Representation S Γ N₁} {ρ₂ : Representation S Γ N₂} (ψ : N₁ →ₗ[S] N₂)
    (hψ : ∀ γ x, ψ (ρ₁ γ x) = ρ₂ γ (ψ x)) : coefficientModule a ρ₁ ι ⟶ coefficientModule a ρ₂ ι :=
  Rep.ofHom (show (coefficientRepresentation a ρ₁ ι).IntertwiningMap (coefficientRepresentation a ρ₂ ι) from
    ⟨mapL a ψ, fun γ => LinearMap.ext fun _ => ArithmeticGroupCohomology.Fn.ext fun _ => hψ γ _⟩)

theorem coefficientMapHom_val {ρ₁ : Representation S Γ N₁} {ρ₂ : Representation S Γ N₂} (ψ : N₁ →ₗ[S] N₂)
    (hψ : ∀ γ x, ψ (ρ₁ γ x) = ρ₂ γ (ψ x)) (f : Fn a N₁) (g : 𝒢) :
    Fn.val (a := a) (N := N₂) ((coefficientMapHom a ι ψ hψ).hom f) g = ψ (f.val g) := rfl
end gen
end CoefficientModuleMaps
end WeightedShifting
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level Fn)
open AutomorphicCohomology (coefficientModule coefficientRepresentation)
noncomputable section
namespace WeightedShifting
namespace CoefficientModulePullback
open CoefficientModuleMaps
section pull
variable {S T 𝒢 𝔐 Γ N : Type} [CommRing S] [CommRing T] [Algebra S T] [Group 𝒢] [Group 𝔐] [Group Γ]
  [AddCommGroup N] [Module S N] {K : Subgroup 𝒢} (pr : 𝒢 →* 𝔐)

theorem transl_pull (x : MonoidAlgebra S 𝒢) (f : 𝔐 → N) (g : 𝒢) :
    ArithmeticGroupCohomology.transl N (MonoidAlgebra.mapDomain pr x) f (pr g) = ArithmeticGroupCohomology.transl N x (fun y => f (pr y)) g := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [MonoidAlgebra.mapDomain_zero]
  | add s t hs ht => simp [MonoidAlgebra.mapDomain_add, hs, ht]
  | single h c => simp [MonoidAlgebra.mapDomain_single, ArithmeticGroupCohomology.transl_single]

variable (aP : (Level.triv S K).Act T) (aM : (Level.triv S (K.map pr)).Act T)

def pullbackFn (f : Fn aM N) : Fn aP N :=
  ⟨fun g => f.val (pr g), mem_triv.2 fun k hk g => by
    show f.val (pr (g * k)) = f.val (pr g)
    rw [map_mul]
    exact (mem_triv.1 f.2) _ (Subgroup.mem_map_of_mem pr hk) _⟩

def pullbackFnLinear (hI : ∀ t, aM.op t - MonoidAlgebra.mapDomain pr (aP.op t) ∈ (Level.triv S (K.map pr)).ideal) :
    Fn aM N →ₗ[T] Fn aP N where
  toFun := pullbackFn pr aP aM
  map_add' _ _ := ArithmeticGroupCohomology.Fn.ext fun _ => rfl
  map_smul' t f := ArithmeticGroupCohomology.Fn.ext fun g => by
    show ArithmeticGroupCohomology.transl N (aM.op t) f.val (pr g) = ArithmeticGroupCohomology.transl N (aP.op t) (fun y => f.val (pr y)) g
    rw [show ArithmeticGroupCohomology.transl N (aM.op t) f.val = ArithmeticGroupCohomology.transl N (MonoidAlgebra.mapDomain pr (aP.op t)) f.val from
      ArithmeticGroupCohomology.Level.Act.congr N (hI t) f.2, transl_pull]

def coefficientPullbackHom (ρ : Representation S Γ N) (ιP : Γ →* 𝒢) (ιM : Γ →* 𝔐) (hc : ∀ γ, pr (ιP γ) = ιM γ)
    (hI : ∀ t, aM.op t - MonoidAlgebra.mapDomain pr (aP.op t) ∈ (Level.triv S (K.map pr)).ideal) :
    coefficientModule aM ρ ιM ⟶ coefficientModule aP ρ ιP :=
  Rep.ofHom (show (coefficientRepresentation aM ρ ιM).IntertwiningMap (coefficientRepresentation aP ρ ιP) from
    ⟨pullbackFnLinear pr aP aM hI, fun γ => LinearMap.ext fun f => ArithmeticGroupCohomology.Fn.ext fun g => by
      show ρ γ (f.val ((ιM γ)⁻¹ * pr g)) = ρ γ (f.val (pr ((ιP γ)⁻¹ * g)))
      rw [map_mul, map_inv, hc]⟩)

theorem coefficientPullbackHom_val (ρ : Representation S Γ N) (ιP : Γ →* 𝒢) (ιM : Γ →* 𝔐) (hc : ∀ γ, pr (ιP γ) = ιM γ)
    (hI : ∀ t, aM.op t - MonoidAlgebra.mapDomain pr (aP.op t) ∈ (Level.triv S (K.map pr)).ideal)
    (f : Fn aM N) (g : 𝒢) : Fn.val (a := aP) (N := N) ((coefficientPullbackHom pr aP aM ρ ιP ιM hc hI).hom f) g = f.val (pr g) := rfl

theorem coefficientPullbackHom_naturality {N₂ : Type} [AddCommGroup N₂] [Module S N₂] (ρ : Representation S Γ N)
    (ρ₂ : Representation S Γ N₂) (ψ : N →ₗ[S] N₂) (hψ : ∀ γ x, ψ (ρ γ x) = ρ₂ γ (ψ x)) (ιP : Γ →* 𝒢)
    (ιM : Γ →* 𝔐) (hc : ∀ γ, pr (ιP γ) = ιM γ)
    (hI : ∀ t, aM.op t - MonoidAlgebra.mapDomain pr (aP.op t) ∈ (Level.triv S (K.map pr)).ideal) :
    coefficientPullbackHom pr aP aM ρ ιP ιM hc hI ≫ coefficientMapHom aP ιP ψ hψ = coefficientMapHom aM ιM ψ hψ ≫ coefficientPullbackHom pr aP aM ρ₂ ιP ιM hc hI :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun _ => ArithmeticGroupCohomology.Fn.ext (a := aP) (N := N₂) fun _ => rfl))
end pull
end CoefficientModulePullback
end WeightedShifting
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level Fn)
open AutomorphicCohomology (coefficientModule coefficientRepresentation)
noncomputable section
namespace WeightedShifting
namespace CoefficientShortExact₂
open CoefficientModuleMaps
variable {S T 𝒢 Γ : Type} [CommRing S] [CommRing T] [Algebra S T] [Group 𝒢] [Group Γ] {K : Subgroup 𝒢}
  (a : (Level.triv S K).Act T) (ι : Γ →* 𝒢)
  {N₁ N₂ N₃ : Type} [AddCommGroup N₁] [Module S N₁] [AddCommGroup N₂] [Module S N₂] [AddCommGroup N₃] [Module S N₃]
  {ρ₁ : Representation S Γ N₁} {ρ₂ : Representation S Γ N₂} {ρ₃ : Representation S Γ N₃}

def coefficientShortComplex₂ (ψ₁ : N₁ →ₗ[S] N₂) (ψ₂ : N₂ →ₗ[S] N₃) (h₁ : ∀ γ x, ψ₁ (ρ₁ γ x) = ρ₂ γ (ψ₁ x))
    (h₂ : ∀ γ x, ψ₂ (ρ₂ γ x) = ρ₃ γ (ψ₂ x)) (hz : ∀ x, ψ₂ (ψ₁ x) = 0) : ShortComplex (Rep T Γ) :=
  ShortComplex.mk (coefficientMapHom a ι ψ₁ h₁) (coefficientMapHom a ι ψ₂ h₂)
    (Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun f =>
      ArithmeticGroupCohomology.Fn.ext (a := a) (N := N₃) fun g => hz (f.val g))))

theorem coefficientShortComplex₂_exact (ψ₁ : N₁ →ₗ[S] N₂) (ψ₂ : N₂ →ₗ[S] N₃) (h₁ : ∀ γ x, ψ₁ (ρ₁ γ x) = ρ₂ γ (ψ₁ x))
    (h₂ : ∀ γ x, ψ₂ (ρ₂ γ x) = ρ₃ γ (ψ₂ x)) (hz : ∀ x, ψ₂ (ψ₁ x) = 0) (hi : Function.Injective ψ₁)
    (hs : Function.Surjective ψ₂) (hx : ∀ x, ψ₂ x = 0 → ∃ y, ψ₁ y = x) :
    (coefficientShortComplex₂ a ι ψ₁ ψ₂ h₁ h₂ hz).ShortExact where
  exact := (forget₂ (Rep T Γ) (ModuleCat T)).reflects_exact_of_faithful _ <|
    (ShortComplex.moduleCat_exact_iff _).2 fun (x : Fn a N₂) hx0 => by
      have hx' : ∀ g, ψ₂ (x.val g) = 0 := fun g => congrArg (fun u : Fn a N₃ => u.val g) hx0
      refine ⟨(⟨fun g => Function.invFun ψ₁ (x.val g), mem_triv.2 fun k hk g =>
        congrArg (Function.invFun ψ₁) ((mem_triv.1 x.2) k hk g)⟩ : Fn a N₁), ?_⟩
      exact ArithmeticGroupCohomology.Fn.ext (a := a) (N := N₂) fun g => Function.invFun_eq (hx _ (hx' g))
  mono_f := (Rep.mono_iff_injective _).2 fun f f' h => ArithmeticGroupCohomology.Fn.ext fun g =>
    hi (congrArg (fun u : Fn a N₂ => u.val g) h)
  epi_g := (Rep.epi_iff_surjective _).2 fun (z : Fn a N₃) =>
    ⟨(⟨fun g => Function.surjInv hs (z.val g), mem_triv.2 fun k hk g =>
      congrArg (Function.surjInv hs) ((mem_triv.1 z.2) k hk g)⟩ : Fn a N₂),
      ArithmeticGroupCohomology.Fn.ext (a := a) (N := N₃) fun g => Function.surjInv_eq hs _⟩

def coefficientModuleIso (e : N₁ ≃ₗ[S] N₂) (he : ∀ γ x, e (ρ₁ γ x) = ρ₂ γ (e x)) : coefficientModule a ρ₁ ι ≅ coefficientModule a ρ₂ ι where
  hom := coefficientMapHom a ι e.toLinearMap he
  inv := coefficientMapHom a ι e.symm.toLinearMap fun γ x => by
    show e.symm (ρ₂ γ x) = ρ₁ γ (e.symm x)
    rw [LinearEquiv.symm_apply_eq, he, LinearEquiv.apply_symm_apply]
  hom_inv_id := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun f =>
    ArithmeticGroupCohomology.Fn.ext (a := a) (N := N₁) fun g => e.symm_apply_apply (f.val g)))
  inv_hom_id := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun f =>
    ArithmeticGroupCohomology.Fn.ext (a := a) (N := N₂) fun g => e.apply_symm_apply (f.val g)))

theorem coefficientModuleIso_hom (e : N₁ ≃ₗ[S] N₂) (he : ∀ γ x, e (ρ₁ γ x) = ρ₂ γ (e x)) :
    (coefficientModuleIso a ι e he).hom = coefficientMapHom a ι e.toLinearMap he := rfl

theorem bij_iso {A B : Rep T Γ} (I : A ≅ B) (n : ℕ) :
    Function.Bijective (groupCohomology.map (MonoidHom.id Γ) I.hom n).hom :=
  ((groupCohomology.functor T Γ n).mapIso I).toLinearEquiv.bijective

theorem bij_zero {A B : Rep T Γ} (f : A ⟶ B) (hA : Subsingleton A.V) (hB : Subsingleton B.V) (n : ℕ) :
    Function.Bijective (groupCohomology.map (MonoidHom.id Γ) f n).hom := by
  have zA : Limits.IsZero ((groupCohomology.functor T Γ n).obj A) :=
    Functor.map_isZero _ ((Rep.isZero_iff T Γ A).2 hA)
  have zB : Limits.IsZero ((groupCohomology.functor T Γ n).obj B) :=
    Functor.map_isZero _ ((Rep.isZero_iff T Γ B).2 hB)
  have sA : Subsingleton (groupCohomology A n) := ModuleCat.isZero_iff_subsingleton.1 zA
  have sB : Subsingleton (groupCohomology B n) := ModuleCat.isZero_iff_subsingleton.1 zB
  exact ⟨fun x y _ => sA.elim x y, fun y => ⟨0, sB.elim _ _⟩⟩
end CoefficientShortExact₂
end WeightedShifting
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level Fn)
open AutomorphicCohomology (coefficientModule coefficientRepresentation)
noncomputable section
namespace WeightedShifting
namespace InducedMapBijective
open CoefficientModuleMaps CoefficientModulePullback CoefficientShortExact₂ SubrepresentationDescent

set_option backward.isDefEq.respectTransparency false in
theorem bij_of_induces {T G : Type} [CommRing T] [Group G] {A B : Rep T G} (u : A ⟶ B) (n : ℕ)
    (e : groupCohomology A n ≃ₗ[T] groupCohomology B n)
    (h : ArithmeticGroupCohomology.Induces (MonoidHom.id G) A B u.hom.toLinearMap.toAddMonoidHom n e.toLinearMap.toAddMonoidHom) :
    Function.Bijective (groupCohomology.map (MonoidHom.id G) u n).hom := by
  have key : ∀ c, (groupCohomology.map (MonoidHom.id G) u n).hom c = e c := by
    intro c
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (groupCohomology.π A n)).1 inferInstance c
    obtain ⟨z', hz', he⟩ := h z
    have h1 := congrArg (fun f => f.hom z) (groupCohomology.π_map (f := MonoidHom.id G) (φ := u) n)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
    refine h1.trans (Eq.trans ?_ he.symm)
    refine congrArg (fun w => (groupCohomology.π B n).hom w) ?_
    apply (ModuleCat.mono_iff_injective (groupCohomology.iCocycles B n)).1 inferInstance
    have h2 := congrArg (fun f => f.hom z)
      (HomologicalComplex.cyclesMap_i (groupCohomology.cochainsMap (MonoidHom.id G) u) n)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
    refine h2.trans ?_
    funext γ
    exact (hz' γ).symm
  have : ⇑(groupCohomology.map (MonoidHom.id G) u n).hom = ⇑e := funext key
  rw [this]
  exact e.bijective
end InducedMapBijective
end WeightedShifting
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level Fn)
open AutomorphicCohomology (coefficientModule coefficientRepresentation)
noncomputable section
namespace WeightedShifting
namespace CoefficientQuotientPiece
open CoefficientModuleMaps CoefficientModulePullback CoefficientShortExact₂ SubrepresentationDescent InducedMapBijective

theorem via_quo {S Λ N : Type} [CommRing S] [CommRing Λ] [AddCommGroup N] [Module S N] (φ : Λ → S)
    (P₀ P₁ : Submodule S N) (hV : Via φ N) : Via φ (P₁ ⧸ P₀.comap P₁.subtype) := by
  refine ⟨fun x => ?_, fun a b x => ?_⟩
  · obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [← Submodule.Quotient.mk_smul]
    exact congrArg _ (Subtype.ext (hV.1 v))
  · obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine ⟨?_, ?_⟩
    · rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
        ← Submodule.Quotient.mk_add]
      exact congrArg _ (Subtype.ext (hV.2 a b v).1)
    · rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul]
      exact congrArg _ (Subtype.ext (hV.2 a b v).2)

theorem piece (hC : Cmp) {S T Λ ΓP ΓM 𝔊 𝔐 N : Type} [CommRing S] [CommRing T] [Algebra S T] [CommRing Λ]
    [Group ΓP] [Group ΓM] [Group 𝔊] [Group 𝔐] [AddCommGroup N] [Module S N] (ιP : ΓP →* 𝔊) (ιM : ΓM →* 𝔐)
    (π : ΓP →* ΓM) (pr : 𝔊 →* 𝔐) (K : Subgroup 𝔊) (p k R : ℕ) (y : ΓP → Fin R → Λ) (φ : Λ → S)
    (aP : (Level.triv S K).Act T) (aM : (Level.triv S (K.map pr)).Act T) (ρ : Representation S ΓP N)
    (P₀ P₁ : Submodule S N) (h₀ : ∀ γ, ∀ v ∈ P₀, ρ γ v ∈ P₀) (h₁ : ∀ γ, ∀ v ∈ P₁, ρ γ v ∈ P₁)
    (htr : ∀ γ, π γ = 1 → ∀ v ∈ P₁, ρ γ v - v ∈ P₀) (hp : p.Prime) (hk : (p : Λ) ^ k = 0) (hV : Via φ N)
    (hD : ParabolicLeviDatum ιP ιM π pr K p y)
    (hI : ∀ t, aM.op t - MonoidAlgebra.mapDomain pr (aP.op t) ∈ (Level.triv S (K.map pr)).ideal) (n : ℕ) :
    Function.Bijective (groupCohomology.map (A := coefficientModule aM (subquotientRep ρ P₀ P₁ h₀ h₁) (ιM.comp π)) (MonoidHom.id ΓP)
      (coefficientPullbackHom pr aP aM (subquotientRep ρ P₀ P₁ h₀ h₁) ιP (ιM.comp π) hD.cmp hI) n).hom := by
  have hπ := hD.surj.1
  set ρ' := descendedSubquotientRep ρ P₀ P₁ h₀ h₁ π htr hπ with hρ'
  have dc := descendedSubquotientRep_map ρ P₀ P₁ h₀ h₁ π htr hπ
  obtain ⟨u, hu, he⟩ := hC S T Λ ΓP ΓM 𝔊 𝔐 (P₁ ⧸ P₀.comap P₁.subtype) ιP ιM π pr K p k R y φ aP aM ρ' hp hk
    (via_quo φ P₀ P₁ hV) hD hI
  let j₁ : coefficientModule aM (subquotientRep ρ P₀ P₁ h₀ h₁) (ιM.comp π) ≅ Rep.res π (coefficientModule aM ρ' ιM) :=
    { hom := Rep.ofHom (show (coefficientRepresentation aM (subquotientRep ρ P₀ P₁ h₀ h₁) (ιM.comp π)).IntertwiningMap
          ((coefficientModule aM ρ' ιM).ρ.comp π) from
        ⟨LinearMap.id, fun γ => LinearMap.ext fun f => ArithmeticGroupCohomology.Fn.ext (a := aM) (N := P₁ ⧸ P₀.comap P₁.subtype)
          fun g => (LinearMap.congr_fun (dc γ) _).symm⟩)
      inv := Rep.ofHom (show Representation.IntertwiningMap ((coefficientModule aM ρ' ιM).ρ.comp π)
          (coefficientRepresentation aM (subquotientRep ρ P₀ P₁ h₀ h₁) (ιM.comp π)) from
        ⟨LinearMap.id, fun γ => LinearMap.ext fun f => ArithmeticGroupCohomology.Fn.ext (a := aM) (N := P₁ ⧸ P₀.comap P₁.subtype)
          fun g => LinearMap.congr_fun (dc γ) _⟩)
      hom_inv_id := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun _ => rfl))
      inv_hom_id := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun _ => rfl)) }
  let j₂ := coefficientModuleIso aP ιP (LinearEquiv.refl S (P₁ ⧸ P₀.comap P₁.subtype)) (ρ₁ := ρ'.comp π)
    (ρ₂ := subquotientRep ρ P₀ P₁ h₀ h₁) fun γ x => LinearMap.congr_fun (dc γ) x
  have hfac : coefficientPullbackHom pr aP aM (subquotientRep ρ P₀ P₁ h₀ h₁) ιP (ιM.comp π) hD.cmp hI = j₁.hom ≫ u ≫ j₂.hom :=
    Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun f =>
      ArithmeticGroupCohomology.Fn.ext (a := aP) (N := P₁ ⧸ P₀.comap P₁.subtype) fun g => (hu f g).symm))
  obtain ⟨e, hei⟩ := he n
  rw [hfac, groupCohomology.map_id_comp, groupCohomology.map_id_comp, ModuleCat.hom_comp, ModuleCat.hom_comp,
    LinearMap.coe_comp, LinearMap.coe_comp]
  exact ((bij_iso j₂ n).comp (bij_of_induces u n e hei)).comp (bij_iso j₁ n)
end CoefficientQuotientPiece
end WeightedShifting
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level Fn)
open AutomorphicCohomology (coefficientModule coefficientRepresentation)
noncomputable section
namespace WeightedShifting
namespace CoefficientFiltrationSteps
open GroupCohomologyFiveLemma CoefficientModuleMaps CoefficientModulePullback CoefficientShortExact₂ SubrepresentationDescent InducedMapBijective CoefficientQuotientPiece

set_option backward.isDefEq.respectTransparency false in
theorem induces_map {T G : Type} [CommRing T] [Group G] {A B : Rep T G} (u : A ⟶ B) (n : ℕ)
    (β : groupCohomology A n →+ groupCohomology B n)
    (hβ : ∀ x, β x = (groupCohomology.map (MonoidHom.id G) u n).hom x) :
    ArithmeticGroupCohomology.Induces (MonoidHom.id G) A B u.hom.toLinearMap.toAddMonoidHom n β := by
  intro z
  refine ⟨(groupCohomology.cocyclesMap (MonoidHom.id G) u n).hom z, fun γ => ?_, ?_⟩
  · have h2 := congrArg (fun f => f.hom z)
      (HomologicalComplex.cyclesMap_i (groupCohomology.cochainsMap (MonoidHom.id G) u) n)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
    exact congrFun h2 γ
  · rw [hβ]
    have h1 := congrArg (fun f => f.hom z) (groupCohomology.π_map (f := MonoidHom.id G) (φ := u) n)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
    exact h1

section steps
variable (hC : Cmp) {S T Λ ΓP ΓM 𝔊 𝔐 N : Type} [CommRing S] [CommRing T] [Algebra S T] [CommRing Λ]
    [Group ΓP] [Group ΓM] [Group 𝔊] [Group 𝔐] [AddCommGroup N] [Module S N] (ιP : ΓP →* 𝔊) (ιM : ΓM →* 𝔐)
    (π : ΓP →* ΓM) (pr : 𝔊 →* 𝔐) (K : Subgroup 𝔊) (p k R : ℕ) (y : ΓP → Fin R → Λ) (φ : Λ → S)
    (aP : (Level.triv S K).Act T) (aM : (Level.triv S (K.map pr)).Act T) (ρ : Representation S ΓP N)
    (Fl : ℕ → Submodule S N) (hst : ∀ i γ, ∀ v ∈ Fl i, ρ γ v ∈ Fl i)
    (hp : p.Prime) (hk : (p : Λ) ^ k = 0) (hV : Via φ N) (hD : ParabolicLeviDatum ιP ιM π pr K p y)
    (hI : ∀ t, aM.op t - MonoidAlgebra.mapDomain pr (aP.op t) ∈ (Level.triv S (K.map pr)).ideal)
include hC hp hk hV

theorem steps (h0 : Fl 0 = ⊥) (hmono : Monotone Fl)
    (htr : ∀ i γ, π γ = 1 → ∀ v ∈ Fl (i + 1), ρ γ v - v ∈ Fl i) (i n : ℕ) :
    Function.Bijective (groupCohomology.map (A := coefficientModule aM (restrictToStableSubmodule ρ (Fl i) (hst i)) (ιM.comp π))
      (MonoidHom.id ΓP) (coefficientPullbackHom pr aP aM (restrictToStableSubmodule ρ (Fl i) (hst i)) ιP (ιM.comp π) hD.cmp hI) n).hom := by
  induction i generalizing n with
  | zero =>
    have hs : Subsingleton (Fl 0) := by rw [h0]; infer_instance
    exact bij_zero _ ⟨fun f f' => ArithmeticGroupCohomology.Fn.ext (a := aM) (N := Fl 0) fun g => Subsingleton.elim _ _⟩
      ⟨fun f f' => ArithmeticGroupCohomology.Fn.ext (a := aP) (N := Fl 0) fun g => Subsingleton.elim _ _⟩ n
  | succ i ih =>
    let ψ₁ : Fl i →ₗ[S] Fl (i + 1) := Submodule.inclusion (hmono (Nat.le_succ i))
    let ψ₂ := (Fl i).comap (Fl (i + 1)).subtype |>.mkQ
    have e₁ : ∀ γ x, ψ₁ (restrictToStableSubmodule ρ (Fl i) (hst i) γ x) = restrictToStableSubmodule ρ (Fl (i + 1)) (hst (i + 1)) γ (ψ₁ x) :=
      fun γ x => Subtype.ext rfl
    have e₂ : ∀ γ x, ψ₂ (restrictToStableSubmodule ρ (Fl (i + 1)) (hst (i + 1)) γ x) =
        subquotientRep ρ (Fl i) (Fl (i + 1)) (hst i) (hst (i + 1)) γ (ψ₂ x) := fun γ x => rfl
    have hz : ∀ x, ψ₂ (ψ₁ x) = 0 := fun x => (Submodule.Quotient.mk_eq_zero _).2 x.2
    have hi : Function.Injective ψ₁ := Submodule.inclusion_injective _
    have hs : Function.Surjective ψ₂ := Submodule.mkQ_surjective _
    have hx : ∀ x, ψ₂ x = 0 → ∃ y, ψ₁ y = x := fun x h =>
      ⟨⟨x.1, (Submodule.Quotient.mk_eq_zero ((Fl i).comap (Fl (i + 1)).subtype)).1 h⟩, Subtype.ext rfl⟩
    let F : coefficientShortComplex₂ aM (ιM.comp π) ψ₁ ψ₂ e₁ e₂ hz ⟶ coefficientShortComplex₂ aP ιP ψ₁ ψ₂ e₁ e₂ hz :=
      { τ₁ := coefficientPullbackHom pr aP aM (restrictToStableSubmodule ρ (Fl i) (hst i)) ιP (ιM.comp π) hD.cmp hI
        τ₂ := coefficientPullbackHom pr aP aM (restrictToStableSubmodule ρ (Fl (i + 1)) (hst (i + 1))) ιP (ιM.comp π) hD.cmp hI
        τ₃ := coefficientPullbackHom pr aP aM (subquotientRep ρ (Fl i) (Fl (i + 1)) (hst i) (hst (i + 1))) ιP (ιM.comp π) hD.cmp hI
        comm₁₂ := (coefficientPullbackHom_naturality pr aP aM _ _ ψ₁ e₁ ιP (ιM.comp π) hD.cmp hI).symm
        comm₂₃ := (coefficientPullbackHom_naturality pr aP aM _ _ ψ₂ e₂ ιP (ιM.comp π) hD.cmp hI).symm }
    exact bij_mid (coefficientShortComplex₂_exact aM (ιM.comp π) ψ₁ ψ₂ e₁ e₂ hz hi hs hx)
      (coefficientShortComplex₂_exact aP ιP ψ₁ ψ₂ e₁ e₂ hz hi hs hx) F (fun m => ih m)
      (fun m => piece hC ιP ιM π pr K p k R y φ aP aM ρ (Fl i) (Fl (i + 1)) (hst i) (hst (i + 1)) (htr i)
        hp hk hV hD hI m) n
end steps
end CoefficientFiltrationSteps
end WeightedShifting
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level Fn)
open AutomorphicCohomology (coefficientModule coefficientRepresentation)
noncomputable section
namespace WeightedShifting
namespace CoefficientBijectiveSquare
open CoefficientShortExact₂

theorem bij_sq {T G : Type} [CommRing T] [Group G] {A B C D : Rep T G} (i : A ≅ C) (j : B ≅ D) (u : A ⟶ B)
    (v : C ⟶ D) (h : i.hom ≫ v = u ≫ j.hom)
    (hu : ∀ n, Function.Bijective (groupCohomology.map (MonoidHom.id G) u n).hom) (n : ℕ) :
    Function.Bijective (groupCohomology.map (MonoidHom.id G) v n).hom := by
  have h1 : groupCohomology.map (MonoidHom.id G) (i.hom ≫ v) n =
      groupCohomology.map (MonoidHom.id G) (u ≫ j.hom) n := by rw [h]
  rw [groupCohomology.map_id_comp, groupCohomology.map_id_comp] at h1
  have h2 : ⇑(groupCohomology.map (MonoidHom.id G) v n).hom ∘ ⇑(groupCohomology.map (MonoidHom.id G) i.hom n).hom =
      ⇑(groupCohomology.map (MonoidHom.id G) j.hom n).hom ∘ ⇑(groupCohomology.map (MonoidHom.id G) u n).hom := by
    rw [← LinearMap.coe_comp, ← LinearMap.coe_comp, ← ModuleCat.hom_comp, ← ModuleCat.hom_comp, h1]
  have hr := (bij_iso j n).comp (hu n)
  rw [← h2] at hr
  exact (Function.Bijective.of_comp_iff _ (bij_iso i n)).1 hr
end CoefficientBijectiveSquare
open CoefficientModuleMaps CoefficientModulePullback CoefficientShortExact₂ SubrepresentationDescent CoefficientFiltrationSteps CoefficientBijectiveSquare

theorem cmpV_of (hC : Cmp) : UnipotentCoefficientComparison := by
  intro S T Λ ΓP ΓM 𝔊 𝔐 N _ _ _ _ _ _ _ _ _ _ ιP ιM π pr K p k R s y φ aP aM ρ Fl hp hk hV hD hI h0 hs hmono hst htr
  let uN := coefficientPullbackHom pr aP aM ρ ιP (ιM.comp π) hD.cmp hI
  let e : Fl s ≃ₗ[S] N := LinearEquiv.ofTop (Fl s) hs
  have he : ∀ γ x, e (restrictToStableSubmodule ρ (Fl s) (hst s) γ x) = ρ γ (e x) := fun γ x => rfl
  have sq : (coefficientModuleIso aM (ιM.comp π) e he).hom ≫ uN =
      coefficientPullbackHom pr aP aM (restrictToStableSubmodule ρ (Fl s) (hst s)) ιP (ιM.comp π) hD.cmp hI ≫ (coefficientModuleIso aP ιP e he).hom :=
    (coefficientPullbackHom_naturality pr aP aM _ _ e.toLinearMap he ιP (ιM.comp π) hD.cmp hI).symm
  have hb : ∀ n, Function.Bijective
      (groupCohomology.map (A := coefficientModule aM ρ (ιM.comp π)) (MonoidHom.id ΓP) uN n).hom :=
    bij_sq (coefficientModuleIso aM (ιM.comp π) e he) (coefficientModuleIso aP ιP e he) _ uN sq
      (steps hC ιP ιM π pr K p k R y φ aP aM ρ Fl hst hp hk hV hD hI h0 hmono htr s)
  refine ⟨uN, fun f g => rfl, fun n => ⟨LinearEquiv.ofBijective _ (hb n), ?_⟩⟩
  exact induces_map uN n _ fun x => rfl
end WeightedShifting
end
end
