import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.FirstOrderPoints
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.IntegralEchelonForm
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.MonogenicCotangent
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
open UnitaryShimuraModels UnitaryShimuraModels.AbS NumberField
open scoped Classical TensorProduct
noncomputable section
variable [Rank]
namespace NearbyCycles.IsogenyKernelPoints
open IwahoriModel.LieDeterminantCokernel IwahoriModel.IwahoriLevelModel₂ IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel TrivSqZeroExt IsLocalRing
attribute [local instance] opMod opMod_central
def SquareZeroLiftsOfAugmentation {S R A : Type} [CommRing S] [CommRing R] [CommRing A] [Algebra S A] (ι : S →+* R) (ε : A →ₐ[S] S)
    (Mod : Type) [AddCommGroup Mod] [Module R Mod] : Type :=
  letI := sqZeroExtAlgebraAlong ι Mod; {u : A →ₐ[S] TrivSqZeroExt R Mod // ∀ a, (u a).fst = ι (ε a)}
def Unr {Ω : Type} [Field Ω] (𝒪 : ValuationSubring Ω) {S : Type} (A : Type) [CommRing S] [CommRing A] [Algebra S A]
    (ι : S →+* 𝒪) : Prop :=
  letI := sqZeroExtAlgebraAlong (𝒪.subtype.comp ι) Ω; ∀ u u' : A →ₐ[S] TrivSqZeroExt Ω Ω, (∀ a, (u a).fst = (u' a).fst) → u = u'
def SpecialFibreTangentDimLeOne {Ω : Type} [Field Ω] (𝒪 : ValuationSubring Ω) {S A : Type} [CommRing S] [CommRing A] [Algebra S A]
    (ι : S →+* 𝒪) (ε : A →ₐ[S] S) : Prop :=
  ∀ u : Fin 2 → SquareZeroLiftsOfAugmentation ι ε (ResidueField 𝒪), ∃ t : Fin 2 → ResidueField 𝒪, t ≠ 0 ∧ ∀ a, ∑ i, t i * ((u i).1 a).snd = 0
def IsP₀ {Ω : Type} [Field Ω] (𝒪 : ValuationSubring Ω) {S A : Type} [CommRing S] [CommRing A] [Algebra S A]
    (ι : S →+* 𝒪) (ε : A →ₐ[S] S) (P₀ : Finset (A →+* 𝒪)) : Prop := ∀ u, u ∈ P₀ ↔ u.comp (algebraMap S A) = ι ∧
  (∀ a, u a - ι (ε a) ∈ maximalIdeal 𝒪) ∧ u ≠ ι.comp ε.toRingHom
def AlgAt {Ω : Type} [Field Ω] (𝒪 : ValuationSubring Ω) {S A : Type} [CommRing S] [CommRing A] [Algebra S A]
    (ι : S →+* 𝒪) (ε : A →ₐ[S] S) : Prop := Unr 𝒪 A ι → SpecialFibreTangentDimLeOne 𝒪 ι ε →
  ∃ (P₀ : Finset (A →+* 𝒪)) (val : (A →+* 𝒪) → 𝒪), IsP₀ 𝒪 ι ε P₀ ∧
    (∀ u ∈ P₀, val u ≠ 0 ∧ ∀ I : Ideal 𝒪, (∀ a, u a - ι (ε a) ∈ I) ↔ val u ∈ I) ∧
    ∃ Φ : ∀ (Mod : Type) [AddCommGroup Mod] [Module 𝒪 Mod], SquareZeroLiftsOfAugmentation ι ε Mod ≃ SpecPts (polyWithZeroRoot (P₀.val.map val)) Mod,
      ∀ (Mod Mod' : Type) [AddCommGroup Mod] [Module 𝒪 Mod] [AddCommGroup Mod'] [Module 𝒪 Mod'] (h : Mod →ₗ[𝒪] Mod')
        (u : SquareZeroLiftsOfAugmentation ι ε Mod) (u' : SquareZeroLiftsOfAugmentation ι ε Mod'), (∀ a, u'.1 a = TrivSqZeroExt.map h (u.1 a)) →
        Φ Mod' u' = SpecPts.map _ Mod h (Φ Mod u)
def AlgK : Prop := ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (𝒪 : ValuationSubring Ω) (S A : Type) [CommRing S] [CommRing A]
  [Algebra S A] [Module.Finite S A] [Module.Free S A] (ι : S →+* 𝒪) (ε : A →ₐ[S] S), AlgAt 𝒪 ι ε
def AlgO : Prop := ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (𝒪 : ValuationSubring Ω) (A : Type) [CommRing A]
  [Algebra 𝒪 A] [Module.Finite 𝒪 A] [Module.Free 𝒪 A] (ε : A →ₐ[𝒪] 𝒪), AlgAt 𝒪 (RingHom.id 𝒪) ε
def LocalFactorAtAugmentation : Prop := ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (𝒪 : ValuationSubring Ω) (A : Type) [CommRing A]
  [Algebra 𝒪 A] [Module.Finite 𝒪 A] [Module.Free 𝒪 A] (ε : A →ₐ[𝒪] 𝒪), ∃ e : A, IsIdempotentElem e ∧ ε e = 1 ∧
    Module.Free 𝒪 (A ⧸ Ideal.span {1 - e}) ∧ ∃ n : ℕ, ((maximalIdeal 𝒪).comap ε.toRingHom) ^ n ≤
      (maximalIdeal 𝒪).map (algebraMap 𝒪 A) ⊔ Ideal.span {1 - e}
def CotangentSpaceGenerator : Prop := ∀ (Ω : Type) [Field Ω] (𝒪 : ValuationSubring Ω) (A : Type) [CommRing A]
  [Algebra 𝒪 A] [Module.Finite 𝒪 A] (ε : A →ₐ[𝒪] 𝒪), SpecialFibreTangentDimLeOne 𝒪 (RingHom.id 𝒪) ε → ∃ x : A, ε x = 0 ∧
    (maximalIdeal 𝒪).comap ε.toRingHom ≤ Ideal.span {x} ⊔ (maximalIdeal 𝒪).map (algebraMap 𝒪 A) ⊔
      ((maximalIdeal 𝒪).comap ε.toRingHom) ^ 2
def IsRepr {R : Type} [CommRing R] {g : ℕ} (X : AbS R g) (Sp : ∀ (T : Type) [CommRing T] [Algebra R T], X.P T → Prop)
    (A : Type) [CommRing A] [Algebra R A] (x₀ : X.P A) : Prop := ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.P T),
  (Sp T x ↔ ∃ h : A →ₐ[R] T, P.map X h x₀ = x) ∧ ∀ h h' : A →ₐ[R] T, P.map X h x₀ = P.map X h' x₀ → h = h'
def RetOrd : Prop := ∀ (R : Type) [CommRing R] [IsLocalRing R] (g : ℕ) (X : AbS R g)
  (Sp : ∀ (T : Type) [CommRing T] [Algebra R T], X.P T → Prop) (n : ℕ) (e : Hom X X), Ord X Sp n →
  (∀ (T : Type) [CommRing T] [Algebra R T] (x : X.P T), Sp T x → Sp T (Hom.app e _ x) ∧
    Hom.app e _ (Hom.app e _ x) = Hom.app e _ x) → ∃ m, Ord X (fun T _ _ x => Sp T x ∧ Hom.app e _ x = x) m
section
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} (l : Loc D w)
def IsMatrixUnitsModPower (j : ℕ) (E : Fin D.N → Fin D.N → D.O) : Prop := ∀ i i' a b,
  Valued.v (((l.ρ (E i i')).unop - Matrix.single i i' (1 : Kw w)) a b) ≤ WithZero.exp (-j : ℤ)
def Big (w : FinitePlace₂ k) {R : Type} [CommRing R] {X Y : AbS R D.g} (φ : Hom X Y) (j : ℕ) : Prop := ∃ (ψ : Hom Y X) (n : ℕ), 0 < n ∧
  Hom.comp ψ φ = n • Hom.id X ∧ WithZero.exp (-j : ℤ) ≤ Valued.v (n : Kw w)
def G1 {R : Type} [CommRing R] {X Y : AbS R D.g} (i : D.O →+* End X) (φ : Hom X Y) (j : ℕ) (e : D.O)
    (T : Type) [CommRing T] [Algebra R T] (x : X.P T) : Prop := KernelPrimaryTorsion l i φ j T x ∧ orderActionOnPoints i e x = x
end
def MorAct : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (w : FinitePlace₂ k) (l : Loc D w) (j : ℕ)
  (E : Fin D.N → Fin D.N → D.O) (R : Type) [CommRing R] (X Y : AbS R D.g) (i : D.O →+* End X) (i' : D.O →+* End Y)
  (φ : Hom X Y), IsMatrixUnitsModPower l j E → IsOrderLinearHom i i' φ → ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.P T), KernelPrimaryTorsion l i φ j T x →
  (∀ b, KernelPrimaryTorsion l i φ j T (orderActionOnPoints i b x)) ∧
  (∀ a a' m m', orderActionOnPoints i (E a a') (orderActionOnPoints i (E m m') x) = if m' = a then orderActionOnPoints i (E m a') x else 0) ∧
  ∑ a, orderActionOnPoints i (E a a) x = x
def FirstOrderPlusKernelIff : Prop := ∀ (c : Ctx) (B : c.B) (p p' : c.P) (M : c.M B p) (M' : c.M B p') (φ : Hom M.u.X M'.u.X) (j : ℕ),
  Big (D := c.D) c.w φ j → ∀ (Mod : Type) [AddCommGroup Mod] [Module c.𝒪 Mod], letI := sqZeroExtAlgebraAlong B.inc Mod
  ∀ x : M.u.X.P (TrivSqZeroExt c.𝒪 Mod), P.map M.u.X (Ideal.Quotient.mkₐ B.O (IZ c.𝒪 Mod)) x = 0 →
    ((Hom.app φ _ x = 0 ∧ Hom.app (End.h (M.u.i c.D.a)) _ x = P.map M.u.X (σZ B.inc Mod (B.inc (B.s₀ (c.D.τ c.D.a)))) x) ↔
      KernelPrimaryTorsion c.l M.u.i φ j _ x)
def NatG : Prop := MorAct → FirstOrderPlusKernelIff → ∀ (c : Ctx) (ν : c.Ω → ℝ) (B : c.B) (p p' : c.P) (M : c.M B p) (M' : c.M B p') (φ : Hom M.u.X M'.u.X) (j : ℕ)
  (E : Fin c.D.N → Fin c.D.N → c.D.O) (A : Type) [CommRing A] [Algebra B.O A] (x₀ : M.u.X.P A) (ε : A →ₐ[B.O] B.O),
  IsOrderLinearHom M.u.i M'.u.i φ → Big (D := c.D) c.w φ j → IsMatrixUnitsModPower c.l j E → IsRepr M.u.X (G1 c.l M.u.i φ j (E 0 0)) A x₀ → P.map M.u.X ε x₀ = 0 →
  ∃ Ψ : ∀ (Mod : Type) [AddCommGroup Mod] [Module c.𝒪 Mod],
      FirstOrderKernelPoints B.inc Mod φ (M.u.i c.D.a) (B.s₀ (c.D.τ c.D.a)) ≃ (Fin c.D.N → SquareZeroLiftsOfAugmentation B.inc ε Mod),
    ∀ (Mod Mod' : Type) [AddCommGroup Mod] [Module c.𝒪 Mod] [AddCommGroup Mod'] [Module c.𝒪 Mod'] (h : Mod →ₗ[c.𝒪] Mod')
      (a : FirstOrderKernelPoints B.inc Mod φ (M.u.i c.D.a) (B.s₀ (c.D.τ c.D.a))) (a' : FirstOrderKernelPoints B.inc Mod' φ (M.u.i c.D.a) (B.s₀ (c.D.τ c.D.a))),
      (letI := sqZeroExtAlgebraAlong B.inc Mod; letI := sqZeroExtAlgebraAlong B.inc Mod'; a'.1 = P.map M.u.X (mapZ B.inc Mod h) a.1) →
      ∀ i z, (Ψ Mod' a' i).1 z = TrivSqZeroExt.map h ((Ψ Mod a i).1 z)
def TanG : Prop := MorAct → FirstOrderPlusKernelIff → ∀ (c : Ctx) (ν : c.Ω → ℝ) (B : c.B) (p p' : c.P) (M : c.M B p) (M' : c.M B p') (φ : Hom M.u.X M'.u.X) (j : ℕ)
  (E : Fin c.D.N → Fin c.D.N → c.D.O) (A : Type) [CommRing A] [Algebra B.O A] (x₀ : M.u.X.P A) (ε : A →ₐ[B.O] B.O),
  IsOrderLinearHom M.u.i M'.u.i φ → Big (D := c.D) c.w φ j → IsMatrixUnitsModPower c.l j E → IsRepr M.u.X (G1 c.l M.u.i φ j (E 0 0)) A x₀ → P.map M.u.X ε x₀ = 0 →
  SpecialFibreTangentDimLeOne c.𝒪 B.inc ε
def UnrG : Prop := ∀ (c : Ctx) (ν : c.Ω → ℝ) (B : c.B) (p p' : c.P) (M : c.M B p) (M' : c.M B p') (φ : Hom M.u.X M'.u.X) (j : ℕ)
  (E : Fin c.D.N → Fin c.D.N → c.D.O) (A : Type) [CommRing A] [Algebra B.O A] (x₀ : M.u.X.P A) (ε : A →ₐ[B.O] B.O),
  IsOrderLinearHom M.u.i M'.u.i φ → Big (D := c.D) c.w φ j → IsMatrixUnitsModPower c.l j E → IsRepr M.u.X (G1 c.l M.u.i φ j (E 0 0)) A x₀ → P.map M.u.X ε x₀ = 0 →
  Unr c.𝒪 A B.inc
def PtsG : Prop := ∀ (c : Ctx) (ν : c.Ω → ℝ) (B : c.B) (p p' : c.P) (M : c.M B p) (M' : c.M B p') (φ : Hom M.u.X M'.u.X) (j : ℕ)
  (E : Fin c.D.N → Fin c.D.N → c.D.O) (A : Type) [CommRing A] [Algebra B.O A] (x₀ : M.u.X.P A) (ε : A →ₐ[B.O] B.O),
  IsOrderLinearHom M.u.i M'.u.i φ → Big (D := c.D) c.w φ j → IsMatrixUnitsModPower c.l j E → IsRepr M.u.X (G1 c.l M.u.i φ j (E 0 0)) A x₀ → P.map M.u.X ε x₀ = 0 →
  ∀ (F : Finset (Fin c.D.N → Kw c.w)) (P₀ : Finset (A →+* c.𝒪)), IsNormalisedRealValuation c ν → IsP₀ c.𝒪 B.inc ε P₀ →
  (∀ y ∈ F, ∀ z, IsIntegralExtensionPoint c M (c.l.col y) z → Hom.app φ _ z = 0) → (∀ y ∈ F, ∀ y' ∈ F, IntV (y - y') → y = y') →
  (∀ y, (∀ z, IsIntegralExtensionPoint c M (c.l.col y) z → Hom.app φ _ z = 0) → ∃ y' ∈ F, IntV (y - y')) →
  ∃ u : (Fin c.D.N → Kw c.w) → (A →+* c.𝒪), Set.BijOn u (F.filter fun y => 0 < zv c ν M (c.l.col y) : Finset _) P₀ ∧
    ∀ y ∈ F, 0 < zv c ν M (c.l.col y) →
      zv c ν M (c.l.col y) = sSup {r : ℝ | 0 ≤ r ∧ ∀ a, u y a - B.inc (ε a) ∈ Iν c ν r}
def ValuationEqSupIdealLevels : Prop := ∀ (c : Ctx) (ν : c.Ω → ℝ) (v : c.𝒪), IsNormalisedRealValuation c ν → v ≠ 0 → sSup {r : ℝ | 0 ≤ r ∧ v ∈ Iν c ν r} = ν v
def KernelSpecialisationAssembly : Prop := OrdCalc → AlgK → RetOrd → MorAct → FirstOrderPlusKernelIff → NatG → TanG → UnrG → PtsG → ValuationEqSupIdealLevels → KerSpecPts
end NearbyCycles.IsogenyKernelPoints
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
open UnitaryShimuraModels UnitaryShimuraModels.AbS NumberField
open scoped Classical TensorProduct
noncomputable section
variable [Rank]
namespace NearbyCycles.IsogenyKernelPoints
open IwahoriModel.LieDeterminantCokernel IwahoriModel.IwahoriLevelModel₂ IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel TrivSqZeroExt IsLocalRing
attribute [local instance] opMod opMod_central

namespace SpecialisationTensorMap
section
variable {S R A : Type} [CommRing S] [CommRing R] [CommRing A] [Algebra S R] [Algebra S A]

theorem tensorProduct_ringHom_ext {T : Type} [Semiring T] (p q : R ⊗[S] A →+* T) (h1 : ∀ o, p (o ⊗ₜ 1) = q (o ⊗ₜ 1))
    (h2 : ∀ a, p (1 ⊗ₜ a) = q (1 ⊗ₜ a)) : p = q := by
  refine RingHom.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul o a =>
    have e : o ⊗ₜ[S] a = (o ⊗ₜ[S] (1 : A)) * ((1 : R) ⊗ₜ[S] a) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [e, map_mul, map_mul, h1, h2]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

def fw {T : Type} [CommRing T] (f : R →+* T) (g : A →+* T)
    (hg : ∀ s, g (algebraMap S A s) = f (algebraMap S R s)) : R ⊗[S] A →+* T :=
  letI : Algebra S T := (f.comp (algebraMap S R)).toAlgebra
  (Algebra.TensorProduct.lift (⟨f, fun _ => rfl⟩ : R →ₐ[S] T) (⟨g, hg⟩ : A →ₐ[S] T)
    (fun _ _ => Commute.all _ _)).toRingHom

theorem fw_apply_tmul {T : Type} [CommRing T] (f : R →+* T) (g : A →+* T)
    (hg : ∀ s, g (algebraMap S A s) = f (algebraMap S R s)) (o : R) (a : A) :
    fw f g hg (o ⊗ₜ a) = f o * g a := by
  simp [fw]

theorem tensor_lift_algebraMap {T : Type} [CommRing T] (f : R →+* T) (g : A →+* T)
    (hg : ∀ s, g (algebraMap S A s) = f (algebraMap S R s)) (o : R) :
    fw f g hg (algebraMap R (R ⊗[S] A) o) = f o := by
  rw [Algebra.TensorProduct.algebraMap_apply, fw_apply_tmul]; simp

theorem fw_one_tmul {T : Type} [CommRing T] (f : R →+* T) (g : A →+* T)
    (hg : ∀ s, g (algebraMap S A s) = f (algebraMap S R s)) (a : A) :
    fw f g hg (1 ⊗ₜ a) = g a := by
  rw [fw_apply_tmul]; simp

theorem one_tmul_alg (s : S) : (1 : R) ⊗ₜ[S] algebraMap S A s = algebraMap S R s ⊗ₜ[S] (1 : A) := by
  rw [← Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply']

theorem sub_mem_iff {T : Type} [CommRing T] (u v : R ⊗[S] A →+* T) (I : Ideal T)
    (h1 : ∀ o, u (o ⊗ₜ 1) = v (o ⊗ₜ 1)) :
    (∀ x, u x - v x ∈ I) ↔ ∀ a, u (1 ⊗ₜ a) - v (1 ⊗ₜ a) ∈ I := by
  refine ⟨fun h a => h _, fun h x => ?_⟩
  have : (Ideal.Quotient.mk I).comp u = (Ideal.Quotient.mk I).comp v :=
    tensorProduct_ringHom_ext _ _ (fun o => by simp [h1]) (fun a => by simpa [Ideal.Quotient.eq] using h a)
  rw [← Ideal.Quotient.eq]; exact RingHom.congr_fun this x
end
end SpecialisationTensorMap
end NearbyCycles.IsogenyKernelPoints
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
open UnitaryShimuraModels UnitaryShimuraModels.AbS NumberField
open scoped Classical TensorProduct
noncomputable section
variable [Rank]
namespace NearbyCycles.IsogenyKernelPoints
open IwahoriModel.LieDeterminantCokernel IwahoriModel.IwahoriLevelModel₂ IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel TrivSqZeroExt IsLocalRing
attribute [local instance] opMod opMod_central

namespace BaseChangeHomRestriction
open SpecialisationTensorMap
set_option maxHeartbeats 800000
section
variable {Ω : Type} [Field Ω] (𝒪 : ValuationSubring Ω) {S A : Type} [CommRing S] [CommRing A] [Algebra S A]
  [Algebra S 𝒪] (ε : A →ₐ[S] S)

theorem eps_hg (s : S) : ((algebraMap S 𝒪).comp ε.toRingHom) (algebraMap S A s) =
    (RingHom.id 𝒪) (algebraMap S 𝒪 s) := by
  show algebraMap S 𝒪 (ε (algebraMap S A s)) = _; rw [ε.commutes]; rfl

def eps : 𝒪 ⊗[S] A →ₐ[𝒪] 𝒪 :=
  ⟨fw (RingHom.id 𝒪) ((algebraMap S 𝒪).comp ε.toRingHom) (eps_hg 𝒪 ε), fun o =>
    tensor_lift_algebraMap (RingHom.id 𝒪) ((algebraMap S 𝒪).comp ε.toRingHom) (eps_hg 𝒪 ε) o⟩

theorem eps_tmul (o : 𝒪) (a : A) : eps 𝒪 ε (o ⊗ₜ a) = o * algebraMap S 𝒪 (ε a) :=
  fw_apply_tmul (RingHom.id 𝒪) ((algebraMap S 𝒪).comp ε.toRingHom) (eps_hg 𝒪 ε) o a

def rs {T : Type} [Semiring T] (u : 𝒪 ⊗[S] A →+* T) : A →+* T :=
  u.comp (Algebra.TensorProduct.includeRight : A →ₐ[S] 𝒪 ⊗[S] A).toRingHom

theorem restrict_right_apply_eq_one_tmul {T : Type} [Semiring T] (u : 𝒪 ⊗[S] A →+* T) (a : A) : rs 𝒪 u a = u (1 ⊗ₜ a) := rfl

variable (Mod : Type) [AddCommGroup Mod] [Module 𝒪 Mod]

theorem fst_tensor_lift_eq_augmentation (g : A →+* TrivSqZeroExt 𝒪 Mod) (hg : ∀ s, g (algebraMap S A s) = inlHom 𝒪 Mod (algebraMap S 𝒪 s))
    (h2 : ∀ a, (g a).fst = algebraMap S 𝒪 (ε a)) (x : 𝒪 ⊗[S] A) :
    (fw (inlHom 𝒪 Mod) g hg x).fst = eps 𝒪 ε x := by
  have : (fstHom 𝒪 𝒪 Mod).toRingHom.comp (fw (inlHom 𝒪 Mod) g hg) = (eps 𝒪 ε).toRingHom :=
    tensorProduct_ringHom_ext _ _ (fun o => by simp [fw_apply_tmul, eps_tmul]) (fun a => by simp [fw_apply_tmul, eps_tmul, h2 a])
  exact RingHom.congr_fun this x

theorem fst_restrict_right_eq_algebraMap (u : 𝒪 ⊗[S] A →+* TrivSqZeroExt 𝒪 Mod) (h : ∀ x, (u x).fst = eps 𝒪 ε x) (a : A) :
    (rs 𝒪 u a).fst = algebraMap S 𝒪 (ε a) := by
  rw [restrict_right_apply_eq_one_tmul, h, eps_tmul, one_mul]

theorem rs_algebraMap {T : Type} [CommRing T] (f : 𝒪 →+* T) (u : 𝒪 ⊗[S] A →+* T)
    (hu : ∀ o, u (algebraMap 𝒪 (𝒪 ⊗[S] A) o) = f o) (s : S) :
    rs 𝒪 u (algebraMap S A s) = f (algebraMap S 𝒪 s) := by
  rw [restrict_right_apply_eq_one_tmul, one_tmul_alg]
  have := hu (algebraMap S 𝒪 s)
  rw [Algebra.TensorProduct.algebraMap_apply] at this
  exact this

theorem tensor_lift_restrict_right {T : Type} [CommRing T] (f : 𝒪 →+* T) (u : 𝒪 ⊗[S] A →+* T)
    (hu : ∀ o, u (algebraMap 𝒪 (𝒪 ⊗[S] A) o) = f o) :
    fw f (rs 𝒪 u) (rs_algebraMap 𝒪 f u hu) = u :=
  tensorProduct_ringHom_ext _ _ (fun o => by rw [fw_apply_tmul, map_one, mul_one, ← hu]; rfl) (fun a => by rw [fw_one_tmul]; rfl)

theorem rs_fw_eq_self {T : Type} [CommRing T] (f : 𝒪 →+* T) (g : A →+* T)
    (hg : ∀ s, g (algebraMap S A s) = f (algebraMap S 𝒪 s)) : rs 𝒪 (fw f g hg) = g :=
  RingHom.ext fun a => fw_one_tmul _ _ _ a

end
end BaseChangeHomRestriction
end NearbyCycles.IsogenyKernelPoints
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
open IsLocalRing
noncomputable section
namespace NearbyCycles.ArtinianIdempotentFreeQuotient

theorem quot_artinian {𝒪 A : Type} [CommRing 𝒪] [IsLocalRing 𝒪] [CommRing A] [Algebra 𝒪 A] [Module.Finite 𝒪 A] :
    IsArtinianRing (A ⧸ (maximalIdeal 𝒪).map (algebraMap 𝒪 A)) := by
  let _ : Field (𝒪 ⧸ maximalIdeal 𝒪) := Ideal.Quotient.field _
  have : Module.Finite 𝒪 (A ⧸ (maximalIdeal 𝒪).map (algebraMap 𝒪 A)) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ 𝒪 _).toLinearMap (Ideal.Quotient.mkₐ_surjective 𝒪 _)
  have : IsScalarTower 𝒪 (𝒪 ⧸ maximalIdeal 𝒪) (A ⧸ (maximalIdeal 𝒪).map (algebraMap 𝒪 A)) := inferInstance
  have : Module.Finite (𝒪 ⧸ maximalIdeal 𝒪) (A ⧸ (maximalIdeal 𝒪).map (algebraMap 𝒪 A)) :=
    Module.Finite.of_restrictScalars_finite 𝒪 _ _
  exact IsArtinianRing.of_finite (𝒪 ⧸ maximalIdeal 𝒪) _

theorem stable_pow {B : Type} [CommRing B] [IsArtinianRing B] (J : Ideal B) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ f : B, IsIdempotentElem f ∧ J ^ n = Ideal.span {f} := by
  let g : ℕ →o (Ideal B)ᵒᵈ := ⟨fun n => OrderDual.toDual (J ^ n), fun a b h => Ideal.pow_le_pow_right h⟩
  obtain ⟨n₀, hn₀⟩ := IsArtinian.monotone_stabilizes g
  have h2 : J ^ (n₀ + 1) = J ^ (n₀ + 1) * J ^ (n₀ + 1) := by
    rw [← pow_add]
    have a := hn₀ (n₀ + 1) (by omega)
    have b := hn₀ (n₀ + 1 + (n₀ + 1)) (by omega)
    exact (a.symm.trans b : _)
  have hid : IsIdempotentElem (J ^ (n₀ + 1)) := h2.symm
  obtain ⟨f, hf, hJ⟩ := (Ideal.isIdempotentElem_iff_of_fg _ (IsNoetherian.noetherian _)).1 hid
  exact ⟨n₀ + 1, by omega, f, hf, hJ⟩

theorem free_quot {𝒪 A : Type} [CommRing 𝒪] [IsLocalRing 𝒪] [CommRing A] [Algebra 𝒪 A] [Module.Finite 𝒪 A]
    [Module.Free 𝒪 A] (e : A) (he : IsIdempotentElem e) : Module.Free 𝒪 (A ⧸ Ideal.span {1 - e}) := by
  set J : Ideal A := Ideal.span {1 - e}
  have hJ : J ≤ LinearMap.ker (LinearMap.mulLeft A e) := by
    intro y hy
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    simp only [LinearMap.mem_ker, LinearMap.mulLeft_apply]
    have : e * e = e := he
    linear_combination (-a) * this
  let s : (A ⧸ J) →ₗ[𝒪] A := (Submodule.liftQ J (LinearMap.mulLeft A e) hJ).restrictScalars 𝒪
  let i : A →ₗ[𝒪] (A ⧸ J) := (Ideal.Quotient.mkₐ 𝒪 J).toLinearMap
  have hsi : i ∘ₗ s = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk J (e * x) = Ideal.Quotient.mk J x
    rw [Ideal.Quotient.eq]
    exact Ideal.mem_span_singleton'.2 ⟨-x, by ring⟩
  have : Module.Projective 𝒪 (A ⧸ J) := Module.Projective.of_split s i hsi
  have : Module.Finite 𝒪 (A ⧸ J) := Module.Finite.of_surjective i (Ideal.Quotient.mkₐ_surjective 𝒪 J)
  exact Module.free_of_flat_of_isLocalRing

end NearbyCycles.ArtinianIdempotentFreeQuotient

variable [Rank]
namespace NearbyCycles.IsogenyKernelPoints
open UnitaryShimuraModels UnitaryShimuraModels.AbS NumberField
open IwahoriModel.LieDeterminantCokernel IwahoriModel.IwahoriLevelModel₂ IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel TrivSqZeroExt IsLocalRing
attribute [local instance] opMod opMod_central

theorem locP_holds₂ : LocalFactorAtAugmentation := by
  intro Ω _ _ 𝒪 A _ _ _ _ ε
  set I : Ideal A := (maximalIdeal 𝒪).map (algebraMap 𝒪 A) with hI
  set M : Ideal A := (maximalIdeal 𝒪).comap ε.toRingHom with hM
  have : IsArtinianRing (A ⧸ I) := NearbyCycles.ArtinianIdempotentFreeQuotient.quot_artinian
  obtain ⟨n, hn, f, hf, hMn⟩ := NearbyCycles.ArtinianIdempotentFreeQuotient.stable_pow (M.map (Ideal.Quotient.mk I))
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (1 - f)
  have hidem : IsIdempotentElem (1 - f) := hf.one_sub
  have ha2 : a * a - a ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, ha, hidem.eq, sub_self]
  obtain ⟨e, he, hea⟩ := lift_idem_val 𝒪 a ha2
  have hIM : I ≤ M := Ideal.map_le_iff_le_comap.2 fun x hx => by
    simp only [hM, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
    exact hx
  have hker : RingHom.ker (Ideal.Quotient.mk I) = I := Ideal.mk_ker
  have hfM : f ∈ M.map (Ideal.Quotient.mk I) :=
    Ideal.pow_le_self (by omega) (hMn ▸ Ideal.subset_span (Set.mem_singleton f))
  have h1a : 1 - a ∈ M := by
    have : 1 - a ∈ (M.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) := by
      rw [Ideal.mem_comap, map_sub, map_one, ha, sub_sub_cancel]; exact hfM
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, hker, sup_eq_left.2 hIM] at this
    exact this
  have h1e : 1 - e ∈ M := by
    have : 1 - e = (1 - a) - (e - a) := by ring
    rw [this]; exact M.sub_mem h1a (hIM hea)
  have hmke : Ideal.Quotient.mk I (1 - e) = f := by
    have : Ideal.Quotient.mk I e = Ideal.Quotient.mk I a := Ideal.Quotient.eq.2 hea
    rw [map_sub, map_one, this, ha, sub_sub_cancel]
  refine ⟨e, he, ?_, NearbyCycles.ArtinianIdempotentFreeQuotient.free_quot e he, n, ?_⟩
  · have hε : ε e * ε e = ε e := by rw [← map_mul, he.eq]
    have hmem : 1 - ε e ∈ maximalIdeal 𝒪 := by
      have := h1e
      simp only [hM, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_one] at this
      exact this
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 hε with h | h
    · rw [h, sub_zero] at hmem
      exact absurd hmem (fun h' => (maximalIdeal.isMaximal 𝒪).ne_top ((Ideal.eq_top_iff_one _).2 h'))
    · exact h
  · intro x hx
    have hx' : Ideal.Quotient.mk I x ∈ Ideal.span {f} := by
      rw [← hMn, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hx
    have : x ∈ ((Ideal.span {1 - e}).map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) := by
      rw [Ideal.mem_comap, Ideal.map_span, Set.image_singleton, hmke]; exact hx'
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, hker, sup_comm] at this
    exact this

end NearbyCycles.IsogenyKernelPoints
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
open UnitaryShimuraModels UnitaryShimuraModels.AbS NumberField
open scoped Classical TensorProduct
noncomputable section
variable [Rank]
open IwahoriModel.LieDeterminantCokernel IwahoriModel.IwahoriLevelModel₂ IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel TrivSqZeroExt IsLocalRing
attribute [local instance] opMod opMod_central
namespace NearbyCycles.IsogenyKernelPoints.DerivationSquareZeroHom

theorem der_one {O A Mod : Type} [CommRing O] [CommRing A] [Algebra O A] (ε : A →ₐ[O] O)
    [AddCommGroup Mod] [Module O Mod] (d : A →ₗ[O] Mod)
    (hd : ∀ a b, d (a * b) = ε a • d b + ε b • d a) : d 1 = 0 := by
  have := hd 1 1
  simp only [mul_one, map_one, one_smul] at this
  have h2 : d 1 + d 1 = d 1 + 0 := by rw [add_zero]; exact this.symm
  exact add_left_cancel h2

def ringOfDer {O A Mod : Type} [CommRing O] [CommRing A] [Algebra O A] (ε : A →ₐ[O] O)
    [AddCommGroup Mod] [Module O Mod] (d : A →ₗ[O] Mod)
    (hd : ∀ a b, d (a * b) = ε a • d b + ε b • d a) : A →+* TrivSqZeroExt O Mod where
  toFun a := TrivSqZeroExt.inl (ε a) + TrivSqZeroExt.inr (d a)
  map_one' := by
    ext
    · simp
    · simp [der_one ε d hd]
  map_mul' a b := by
    ext
    · simp
    · simp [hd, op_smul_eq_smul]
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

def homOfDer {O A Mod : Type} [CommRing O] [CommRing A] [Algebra O A] (ε : A →ₐ[O] O)
    [AddCommGroup Mod] [Module O Mod] (d : A →ₗ[O] Mod)
    (hd : ∀ a b, d (a * b) = ε a • d b + ε b • d a) : NearbyCycles.IsogenyKernelPoints.SquareZeroLiftsOfAugmentation (RingHom.id O) ε Mod := by
  letI := sqZeroExtAlgebraAlong (RingHom.id O) Mod
  refine ⟨AlgHom.mk (ringOfDer ε d hd) ?_, fun a => by simp [ringOfDer]⟩
  intro r
  have : d (algebraMap O A r) = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, der_one ε d hd, smul_zero]
  ext
  · simp [ringOfDer, RingHom.algebraMap_toAlgebra]
  · simp [ringOfDer, RingHom.algebraMap_toAlgebra, this]

theorem homOfDer_snd {O A Mod : Type} [CommRing O] [CommRing A] [Algebra O A] (ε : A →ₐ[O] O)
    [AddCommGroup Mod] [Module O Mod] (d : A →ₗ[O] Mod)
    (hd : ∀ a b, d (a * b) = ε a • d b + ε b • d a) (a : A) :
    ((homOfDer ε d hd).1 a).snd = d a := by
  simp [homOfDer, ringOfDer]

end NearbyCycles.IsogenyKernelPoints.DerivationSquareZeroHom
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
open UnitaryShimuraModels UnitaryShimuraModels.AbS NumberField
open scoped Classical TensorProduct
noncomputable section
variable [Rank]
open IwahoriModel.LieDeterminantCokernel IwahoriModel.IwahoriLevelModel₂ IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel TrivSqZeroExt IsLocalRing
attribute [local instance] opMod opMod_central
namespace NearbyCycles.IsogenyKernelPoints.DerivationOfIdeals
open NearbyCycles.IsogenyKernelPoints.DerivationSquareZeroHom
variable {O A : Type} [CommRing O] [IsLocalRing O] [CommRing A] [Algebra O A] (ε : A →ₐ[O] O)

def idealM : Ideal A := (maximalIdeal O).comap ε.toRingHom
def idealN : Ideal A := (maximalIdeal O).map (algebraMap O A) ⊔ idealM ε ^ 2

theorem alg_mem (r : O) (hr : r ∈ maximalIdeal O) : algebraMap O A r ∈ idealN ε :=
  Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hr)

theorem sub_mem_idealM (a : A) : a - algebraMap O A (ε a) ∈ idealM ε := by
  show ε (a - algebraMap O A (ε a)) ∈ maximalIdeal O
  simp

theorem alg_eps_mem (m : A) (hm : m ∈ idealM ε) : algebraMap O A (ε m) ∈ idealN ε := alg_mem ε _ hm

def liftK : ResidueField O →+* A ⧸ idealN ε :=
  Ideal.Quotient.lift (maximalIdeal O) ((Ideal.Quotient.mk (idealN ε)).comp (algebraMap O A))
    (fun r hr => Ideal.Quotient.eq_zero_iff_mem.mpr (alg_mem ε r hr))

abbrev residueFieldAlgebraSquareQuotient : Algebra (ResidueField O) (A ⧸ idealN ε) := (liftK ε).toAlgebra

theorem mk_alg_mul (r : O) (y : A) : letI := residueFieldAlgebraSquareQuotient ε;
    Ideal.Quotient.mk (idealN ε) (algebraMap O A r * y) = residue O r • Ideal.Quotient.mk (idealN ε) y := by
  letI := residueFieldAlgebraSquareQuotient ε
  rw [Algebra.smul_def, map_mul]
  rfl

theorem smul_res (r : O) (c : ResidueField O) : r • c = residue O r * c := by
  rw [Algebra.smul_def, ResidueField.algebraMap_eq]

def derOf (g : letI := residueFieldAlgebraSquareQuotient ε; (A ⧸ idealN ε) →ₗ[ResidueField O] ResidueField O) : A →ₗ[O] ResidueField O := by
  letI := residueFieldAlgebraSquareQuotient ε
  exact { toFun := fun a => g (Ideal.Quotient.mk (idealN ε) (a - algebraMap O A (ε a)))
          map_add' := fun a b => by
            rw [show a + b - algebraMap O A (ε (a + b)) = (a - algebraMap O A (ε a)) + (b - algebraMap O A (ε b)) by
              simp only [map_add]; ring, map_add, map_add]
          map_smul' := fun r a => by
            rw [show r • a - algebraMap O A (ε (r • a)) = algebraMap O A r * (a - algebraMap O A (ε a)) by
              simp only [map_mul, Algebra.smul_def, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]; ring, mk_alg_mul, map_smul,
              RingHom.id_apply, smul_res, smul_eq_mul] }

theorem derOf_apply (g : letI := residueFieldAlgebraSquareQuotient ε; (A ⧸ idealN ε) →ₗ[ResidueField O] ResidueField O) (a : A) :
    derOf ε g a = g (Ideal.Quotient.mk (idealN ε) (a - algebraMap O A (ε a))) := rfl

theorem derOf_mem (g : letI := residueFieldAlgebraSquareQuotient ε; (A ⧸ idealN ε) →ₗ[ResidueField O] ResidueField O) (m : A) (hm : m ∈ idealM ε) :
    derOf ε g m = g (Ideal.Quotient.mk (idealN ε) m) := by
  rw [derOf_apply, map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr (alg_eps_mem ε m hm), sub_zero]

theorem derOf_der (g : letI := residueFieldAlgebraSquareQuotient ε; (A ⧸ idealN ε) →ₗ[ResidueField O] ResidueField O) (a b : A) :
    derOf ε g (a * b) = ε a • derOf ε g b + ε b • derOf ε g a := by
  letI := residueFieldAlgebraSquareQuotient ε
  have hsq : (a - algebraMap O A (ε a)) * (b - algebraMap O A (ε b)) ∈ idealN ε :=
    Ideal.mem_sup_right (by rw [pow_two]; exact Ideal.mul_mem_mul (sub_mem_idealM ε a) (sub_mem_idealM ε b))
  have he : a * b - algebraMap O A (ε (a * b)) = (a - algebraMap O A (ε a)) * (b - algebraMap O A (ε b)) +
      (algebraMap O A (ε a) * (b - algebraMap O A (ε b)) + algebraMap O A (ε b) * (a - algebraMap O A (ε a))) := by
    simp only [map_mul]; ring
  rw [derOf_apply, derOf_apply, derOf_apply, he, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hsq, zero_add,
    map_add, mk_alg_mul, mk_alg_mul, map_add, map_smul, map_smul, smul_res, smul_res, smul_eq_mul, smul_eq_mul]

end NearbyCycles.IsogenyKernelPoints.DerivationOfIdeals
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
open UnitaryShimuraModels UnitaryShimuraModels.AbS NumberField
open scoped Classical TensorProduct
noncomputable section
variable [Rank]
open IwahoriModel.LieDeterminantCokernel IwahoriModel.IwahoriLevelModel₂ IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel TrivSqZeroExt IsLocalRing
attribute [local instance] opMod opMod_central
namespace NearbyCycles.IsogenyKernelPoints.CotangentGenerators
open NearbyCycles.IsogenyKernelPoints.DerivationSquareZeroHom NearbyCycles.IsogenyKernelPoints.DerivationOfIdeals

theorem not_indep {O A : Type} [CommRing O] [IsLocalRing O] [CommRing A] [Algebra O A] (ε : A →ₐ[O] O)
    (H : ∀ u : Fin 2 → NearbyCycles.IsogenyKernelPoints.SquareZeroLiftsOfAugmentation (RingHom.id O) ε (ResidueField O), ∃ t : Fin 2 → ResidueField O,
      t ≠ 0 ∧ ∀ a, ∑ i, t i * ((u i).1 a).snd = 0)
    (m1 m2 : A) (h1 : m1 ∈ idealM ε) (h2 : m2 ∈ idealM ε) : letI := residueFieldAlgebraSquareQuotient ε;
    ¬ LinearIndependent (ResidueField O) ![Ideal.Quotient.mk (idealN ε) m1, Ideal.Quotient.mk (idealN ε) m2] := by
  letI := residueFieldAlgebraSquareQuotient ε
  intro hli
  set v := ![Ideal.Quotient.mk (idealN ε) m1, Ideal.Quotient.mk (idealN ε) m2] with hv
  have ex : ∀ i : Fin 2, ∃ g : (A ⧸ idealN ε) →ₗ[ResidueField O] ResidueField O,
      ∀ j, g (v j) = if j = i then 1 else 0 := by
    intro i
    obtain ⟨g, hg⟩ := LinearMap.exists_extend ((Module.Basis.span hli).coord i)
    refine ⟨g, fun j => ?_⟩
    have hj : v j = (Submodule.span (ResidueField O) (Set.range v)).subtype ((Module.Basis.span hli) j) := by
      rw [Module.Basis.span_apply]; rfl
    rw [hj, ← LinearMap.comp_apply, hg, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  choose g hg using ex
  obtain ⟨t, ht0, hs⟩ := H (fun i => homOfDer ε (derOf ε (g i)) (derOf_der ε (g i)))
  apply ht0
  have hm : ∀ j, Ideal.Quotient.mk (idealN ε) (![m1, m2] j) = v j := by
    intro j; fin_cases j <;> rfl
  have hmem : ∀ j, ![m1, m2] j ∈ idealM ε := by
    intro j; fin_cases j
    · exact h1
    · exact h2
  funext j
  have := hs (![m1, m2] j)
  simp only [homOfDer_snd, derOf_mem ε _ _ (hmem j), hm, hg, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  simpa using this

theorem idealN_le {O A : Type} [CommRing O] [IsLocalRing O] [CommRing A] [Algebra O A] (ε : A →ₐ[O] O) (I : Ideal A) :
    idealN ε ≤ I ⊔ (maximalIdeal O).map (algebraMap O A) ⊔ ((maximalIdeal O).comap ε.toRingHom) ^ 2 :=
  sup_le (le_sup_right.trans le_sup_left) le_sup_right

theorem comap_maximalIdeal_le_span_sup_map_sup_sq {O A : Type} [CommRing O] [IsLocalRing O] [CommRing A] [Algebra O A] (ε : A →ₐ[O] O)
    (H : ∀ u : Fin 2 → NearbyCycles.IsogenyKernelPoints.SquareZeroLiftsOfAugmentation (RingHom.id O) ε (ResidueField O), ∃ t : Fin 2 → ResidueField O,
      t ≠ 0 ∧ ∀ a, ∑ i, t i * ((u i).1 a).snd = 0) : ∃ x : A, ε x = 0 ∧
    (maximalIdeal O).comap ε.toRingHom ≤ Ideal.span {x} ⊔ (maximalIdeal O).map (algebraMap O A) ⊔
      ((maximalIdeal O).comap ε.toRingHom) ^ 2 := by
  letI := residueFieldAlgebraSquareQuotient ε
  by_cases h0 : ∀ m ∈ idealM ε, Ideal.Quotient.mk (idealN ε) m = 0
  · exact ⟨0, map_zero ε, fun m hm => idealN_le ε _ (Ideal.Quotient.eq_zero_iff_mem.mp (h0 m hm))⟩
  push Not at h0
  obtain ⟨x', hx', hne⟩ := h0
  refine ⟨x' - algebraMap O A (ε x'), by simp, fun m hm => ?_⟩
  have hd := not_indep ε H m x' hm hx'
  rw [LinearIndependent.pair_iff] at hd
  push Not at hd
  obtain ⟨s, t, hst, hnz⟩ := hd
  have hs : s ≠ 0 := by
    intro hs
    rw [hs, zero_smul, zero_add] at hst
    exact hne ((smul_eq_zero.mp hst).resolve_left (hnz hs))
  obtain ⟨r, hr⟩ := IsLocalRing.residue_surjective (-(s⁻¹ * t))
  have heq : Ideal.Quotient.mk (idealN ε) m = -(s⁻¹ * t) • Ideal.Quotient.mk (idealN ε) x' := by
    have h2 := congrArg (s⁻¹ • ·) hst
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hs, one_smul, smul_zero] at h2
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left h2
  have hmr : m - algebraMap O A r * x' ∈ idealN ε := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, mk_alg_mul, hr, heq, sub_self]
  have hsum : m = algebraMap O A r * (x' - algebraMap O A (ε x')) +
      (algebraMap O A r * algebraMap O A (ε x') + (m - algebraMap O A r * x')) := by ring
  rw [hsum]
  refine Ideal.add_mem _ ?_ (Ideal.add_mem _ ?_ (idealN_le ε _ hmr))
  · exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
  · exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hx')))

end NearbyCycles.IsogenyKernelPoints.CotangentGenerators

namespace NearbyCycles.IsogenyKernelPoints

theorem cotP_holds : CotangentSpaceGenerator := by
  intro Ω _ 𝒪 A _ _ _ ε hT
  exact NearbyCycles.IsogenyKernelPoints.CotangentGenerators.comap_maximalIdeal_le_span_sup_map_sup_sq ε hT

end NearbyCycles.IsogenyKernelPoints
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
open UnitaryShimuraModels UnitaryShimuraModels.AbS NumberField
open scoped Classical TensorProduct
noncomputable section
variable [Rank]
namespace NearbyCycles.IsogenyKernelPoints
open IwahoriModel.LieDeterminantCokernel IwahoriModel.IwahoriLevelModel₂ IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel TrivSqZeroExt IsLocalRing
attribute [local instance] opMod opMod_central

theorem valP_holds : ValuationEqSupIdealLevels := by
  intro c ν v hν hv
  have hv' : (v : c.Ω) ≠ 0 := fun h => hv (Subtype.ext h)
  have h0 : 0 ≤ ν v := (hν.int _ hv').2 v.2
  have hs : {r : ℝ | 0 ≤ r ∧ v ∈ Iν c ν r} = Set.Icc 0 (ν v) := by
    ext r
    simp only [Set.mem_setOf_eq, Set.mem_Icc, IwahoriModel.ZeroSectionBaseChange.mem_Iν hν, hv', false_or]
  rw [hs, csSup_Icc h0]

end NearbyCycles.IsogenyKernelPoints
end
end
