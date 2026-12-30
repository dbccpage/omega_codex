import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.LevelFixedVector
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.DoubleCosetComposition
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.IwahoriEigenvectors
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryDescent.LocalData
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.PlacesOverPrime
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.ConjugatePlace
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.Statement
import Gln.Functoriality.SmallRank.PadicGroups.SupercuspidalCongruences.PadicWeight
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.JacquetModule
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.ClassScalarProduct
import Gln.Functoriality.SmallRank.LFunctions.LandauLemma.ConjugateParameter
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TorsionLimits.ApproximateTraceRelations
import Gln.Functoriality.SmallRank.GroupTheory.Adequacy.TruncatedExpLog
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalOperators.SphericalVectors
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.Decomposition
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.InertHeckeOperators
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
section
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.LocalIwahoriHeckeOperator
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} (ρ : Rp (GLv (Fin N) w))
def IwahoriHeckeOperator (a : Fin N → ℤ) : Module.End ℂ ρ.Y :=
  if h : (UnitaryTraceComparison.dc (AutomorphicRepresentationsGL.Iw w N) (SymplecticTransfer.tμ N w a)).Finite then ∑ c ∈ h.toFinset, ρ.π c.out else 0
variable {ρ}
theorem iwahoriHeckeOperator_apply (im : NonPolarizableAndCovers.IwahoriOperatorsMultiply) (a : Fin N → ℤ) (y : ρ.Y) : IwahoriHeckeOperator ρ a y = hk ρ (AutomorphicRepresentationsGL.Iw w N) (SymplecticTransfer.tμ N w a) y := by
  have fin := (im E w N).1 (SymplecticTransfer.tμ N w a)
  rw [IwahoriHeckeOperator, dif_pos fin, hk, finsum_mem_eq_finite_toFinset_sum _ fin, LinearMap.sum_apply]
def repAddMonoidEnd (ρ : Rp (GLv (Fin N) w)) : GLv (Fin N) w →* AddMonoid.End ρ.Y where
  toFun g := (ρ.π g).toAddMonoidHom
  map_one' := AddMonoidHom.ext fun x => by simp; rfl
  map_mul' g h := AddMonoidHom.ext fun x => by simp [Module.End.mul_apply]; rfl
theorem iwahoriHeckeOperator_mem_fixed (im : NonPolarizableAndCovers.IwahoriOperatorsMultiply) (a : Fin N → ℤ) {y : ρ.Y} (hy : y ∈ fx ρ (AutomorphicRepresentationsGL.Iw w N)) : IwahoriHeckeOperator ρ a y ∈ fx ρ (AutomorphicRepresentationsGL.Iw w N) := by
  have hy' : ∀ k ∈ AutomorphicRepresentationsGL.Iw w N, ρ.π k y = y := fun k hk => (Representation.mem_invariants _ _).1 hy ⟨k, hk⟩
  refine (Representation.mem_invariants _ _).2 fun k => ?_
  rw [iwahoriHeckeOperator_apply im]
  exact NonPolarizableAndCovers.IwahoriDoubleCosetComposition.sum_fixed (repAddMonoidEnd ρ) ((im E w N).1 _) hy' k.2
theorem iwahoriHeckeOperator_comm (im : NonPolarizableAndCovers.IwahoriOperatorsMultiply) {a b : Fin N → ℤ} (ha : Antitone a) (hb : Antitone b) {y : ρ.Y}
    (hy : y ∈ fx ρ (AutomorphicRepresentationsGL.Iw w N)) : IwahoriHeckeOperator ρ a (IwahoriHeckeOperator ρ b y) = IwahoriHeckeOperator ρ b (IwahoriHeckeOperator ρ a y) := by
  have hy' : ∀ k ∈ AutomorphicRepresentationsGL.Iw w N, ρ.π k y = y := fun k hk => (Representation.mem_invariants _ _).1 hy ⟨k, hk⟩
  have e1 := (im E w N).2 ρ.Y (repAddMonoidEnd ρ) y hy' a b ha hb
  have e2 := (im E w N).2 ρ.Y (repAddMonoidEnd ρ) y hy' b a hb ha
  change hk ρ (AutomorphicRepresentationsGL.Iw w N) (SymplecticTransfer.tμ N w a) (hk ρ (AutomorphicRepresentationsGL.Iw w N) (SymplecticTransfer.tμ N w b) y) = hk ρ (AutomorphicRepresentationsGL.Iw w N) (SymplecticTransfer.tμ N w (a + b)) y at e1
  change hk ρ (AutomorphicRepresentationsGL.Iw w N) (SymplecticTransfer.tμ N w b) (hk ρ (AutomorphicRepresentationsGL.Iw w N) (SymplecticTransfer.tμ N w a) y) = hk ρ (AutomorphicRepresentationsGL.Iw w N) (SymplecticTransfer.tμ N w (b + a)) y at e2
  rw [iwahoriHeckeOperator_apply im, iwahoriHeckeOperator_apply im, iwahoriHeckeOperator_apply im, iwahoriHeckeOperator_apply im, e1, e2, add_comm]
end EichlerShimuraIwahori.LocalIwahoriHeckeOperator
end
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange UnitaryTraceFormula UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.UnitaryOrbitalIntegral UnitaryTraceFormula.SmallMatrixCongruences EichlerShimuraIwahori.StableCommutingOperators EichlerShimuraIwahori.LocalIwahoriHeckeOperator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.GlobalHeckeUOperator
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (q : HermitianMatrixFrame (A0 E n))
def HeckeUOperatorAt (w : Pl E) (M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)))) (j : Fin (n + 2)) : Module.End ℂ M.Y :=
  ∑ x ∈ NonPolarizableAndCovers.JIw q w (NonPolarizableAndCovers.fundamentalCoweight (n + 1) j), M.π x
def TrOp {w : Pl E} (ρ : Rp (GLv (Fin (n + 1)) w)) {X : Type} (lam : X → ℂ) : X ⊕ Fin (n + 2) → Module.End ℂ ρ.Y
  | .inl x => lam x • 1
  | .inr j => IwahoriHeckeOperator ρ (NonPolarizableAndCovers.fundamentalCoweight (n + 1) j)
def VFix {w : Pl E} (ρ : Rp (GLv (Fin (n + 1)) w)) : Submodule ℂ (Module.End ℂ ρ.Y) where
  carrier := {A | ∀ u, A u ∈ fx ρ (AutomorphicRepresentationsGL.Iw w (n + 1))}
  add_mem' ha hb u := Submodule.add_mem _ (ha u) (hb u)
  zero_mem' u := by simp
  smul_mem' c _ ha u := Submodule.smul_mem _ c (ha u)
theorem heckeOperator_mem_iwahoriFixed (im : NonPolarizableAndCovers.IwahoriOperatorsMultiply) {w : Pl E} {ρ : Rp (GLv (Fin (n + 1)) w)} {X : Type} (lam : X → ℂ) (i : X ⊕ Fin (n + 2))
    {u : ρ.Y} (hu : u ∈ fx ρ (AutomorphicRepresentationsGL.Iw w (n + 1))) : TrOp ρ lam i u ∈ fx ρ (AutomorphicRepresentationsGL.Iw w (n + 1)) := by
  cases i with
  | inl x => exact Submodule.smul_mem _ _ (by simpa using hu)
  | inr j => exact iwahoriHeckeOperator_mem_fixed im _ hu
theorem tr_comm (im : NonPolarizableAndCovers.IwahoriOperatorsMultiply) {w : Pl E} {ρ : Rp (GLv (Fin (n + 1)) w)} {X : Type} (lam : X → ℂ) (i i' : X ⊕ Fin (n + 2))
    {u : ρ.Y} (hu : u ∈ fx ρ (AutomorphicRepresentationsGL.Iw w (n + 1))) : TrOp ρ lam i (TrOp ρ lam i' u) = TrOp ρ lam i' (TrOp ρ lam i u) := by
  cases i with
  | inl x => cases i' with
    | inl x' => simp [TrOp, smul_smul, mul_comm]
    | inr j => simp [TrOp]
  | inr j => cases i' with
    | inl x' => simp [TrOp]
    | inr j' => exact iwahoriHeckeOperator_comm im (NonPolarizableAndCovers.HeckeMultiplicativity.antitone_fundamentalCoweight _ _) (NonPolarizableAndCovers.HeckeMultiplicativity.antitone_fundamentalCoweight _ _) hu
theorem stabC_trOp_iwahori_fixed (im : NonPolarizableAndCovers.IwahoriOperatorsMultiply) {w : Pl E} (ρ : Rp (GLv (Fin (n + 1)) w)) {X : Type} (lam : X → ℂ) :
    IsStableCommutingOn (TrOp ρ lam) (fx ρ (AutomorphicRepresentationsGL.Iw w (n + 1))) :=
  ⟨fun i _ hu => heckeOperator_mem_iwahoriFixed im lam i hu, fun i i' _ hu => tr_comm im lam i i' hu⟩
end EichlerShimuraIwahori.GlobalHeckeUOperator
end
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange UnitaryTraceFormula UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.UnitaryOrbitalIntegral UnitaryTraceFormula.SmallMatrixCongruences EichlerShimuraIwahori.StableCommutingOperators EichlerShimuraIwahori.LocalIwahoriHeckeOperator EichlerShimuraIwahori.GlobalHeckeUOperator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.HeckePolynomialNilpotency
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (q : HermitianMatrixFrame (A0 E n))
set_option maxHeartbeats 800000 in
theorem heckePolynomial_pow_apply_eq_zero (im : NonPolarizableAndCovers.IwahoriOperatorsMultiply) {w : Pl E} (hw : cP w ≠ w) {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)))} {N : Submodule ℂ M.Y}
    (hN : IsIrreducibleSubrepresentation M N) {ρ : Rp (GLv (Fin (n + 1)) w)} (ho : LocA.OccursAlong (jG q hw) M N ρ) (ad : SymplecticTransfer.Admis ρ.π)
    [FiniteDimensional ℂ (fx ρ (AutomorphicRepresentationsGL.Iw w (n + 1)))] {d : ℕ} (hd : Module.finrank ℂ (fx ρ (AutomorphicRepresentationsGL.Iw w (n + 1))) ≤ d)
    {z : M.Y} (zN : z ∈ N) (hz : ∀ k ∈ AutomorphicRepresentationsGL.Iw w (n + 1), M.π (jG q hw k) z = z)
    {X : Type} (B : X → Module.End ℂ M.Y) (hB : ∀ x a v, B x (M.π (jG q hw a) v) = M.π (jG q hw a) (B x v))
    (lam : X → ℂ) (hBz : ∀ x, B x z = lam x • z) :
    ∃ (V : Submodule ℂ M.Y) (h : IsStableCommutingOn (Sum.elim B (HeckeUOperatorAt q w M)) V) (zV : z ∈ V), ∀ P : MvPolynomial (X ⊕ Fin (n + 2)) ℂ,
      (∀ s : Fin (n + 2) → ℂ, (∃ u ∈ fx ρ (AutomorphicRepresentationsGL.Iw w (n + 1)), u ≠ 0 ∧
        ∀ j : Fin (n + 2), hk ρ (AutomorphicRepresentationsGL.Iw w (n + 1)) (SymplecticTransfer.tμ (n + 1) w (NonPolarizableAndCovers.fundamentalCoweight (n + 1) j)) u = s j • u) →
        MvPolynomial.eval (Sum.elim lam s) P = 0) → ((opVal h P) ^ d) ⟨z, zV⟩ = 0 := by
  obtain ⟨Λ, L⟩ := UnitaryDescentAscent.lift (M := M) (i := jG q hw) ⟨ho.2.1, LocalHarmonicAnalysis.schur_adm ad ho.2.1⟩
  set Fx := fx ρ (AutomorphicRepresentationsGL.Iw w (n + 1))
  have zup := NonPolarizableAndCovers.IwahoriOperatorSums.up_of (spl q hw) hN ho zN
  have zfx : z ∈ UnitaryDescentAscent.up M (jG q hw) Fx := (L.fx zup).2 hz
  let ev : Module.End ℂ ρ.Y →ₗ[ℂ] M.Y :=
    { toFun := fun A => Λ A z
      map_add' := fun A B => by simp
      map_smul' := fun c A => by simp }
  let T := Sum.elim B (HeckeUOperatorAt q w M)
  have upA : ∀ A ∈ VFix ρ, Λ A z ∈ UnitaryDescentAscent.up M (jG q hw) Fx := fun A hA => L.maps (D := ⊤) (fun u _ => hA u) z zup
  have opW : ∀ j, ∀ y ∈ UnitaryDescentAscent.up M (jG q hw) Fx, HeckeUOperatorAt q w M j y = Λ (IwahoriHeckeOperator ρ (NonPolarizableAndCovers.fundamentalCoweight (n + 1) j)) y := fun j =>
    UnitaryDescentAscent.up_ext (f := HeckeUOperatorAt q w M j) (g := Λ (IwahoriHeckeOperator ρ (NonPolarizableAndCovers.fundamentalCoweight (n + 1) j))) fun J hJ u hu => by
      rw [HeckeUOperatorAt, LinearMap.sum_apply, NonPolarizableAndCovers.IwahoriOperatorSums.iwahoriOp_intertwiner q hw ((im E w (n + 1)).1 _) hJ hu, L.app J hJ, iwahoriHeckeOperator_apply im]
  have opS : ∀ A ∈ VFix ρ, ∀ i, T i (Λ A z) = Λ (TrOp ρ lam i * A) z := fun A hA i => by
    cases i with
    | inl x =>
      show B x (Λ A z) = Λ (lam x • 1 * A) z
      rw [L.comm (hB x) A z zup, hBz, map_smul, smul_mul_assoc, one_mul, map_smul, LinearMap.smul_apply]
    | inr j =>
      show HeckeUOperatorAt q w M j (Λ A z) = Λ (IwahoriHeckeOperator ρ (NonPolarizableAndCovers.fundamentalCoweight (n + 1) j) * A) z
      rw [opW j _ (upA A hA), L.mul, Module.End.mul_apply]
  have trV : ∀ A ∈ VFix ρ, ∀ i, TrOp ρ lam i * A ∈ VFix ρ := fun A hA i u => heckeOperator_mem_iwahoriFixed im lam i (hA u)
  have hρ := stabC_trOp_iwahori_fixed im ρ lam
  obtain ⟨hst, key⟩ := gen_sub hρ T ev (VFix ρ) (fun A => Iff.rfl) opS
  have e0 : Λ (UnitaryDescentAscent.ext Fx 1) z = z := (L.congr (A := UnitaryDescentAscent.ext Fx 1) (B := 1) (fun u hu => by
    simpa using UnitaryDescentAscent.ext_val (1 : Module.End ℂ Fx) ⟨u, hu⟩) z zfx).trans (L.one z zup)
  have A0 : UnitaryDescentAscent.ext Fx 1 ∈ VFix ρ := fun u => UnitaryDescentAscent.ext_mem 1 u
  have zV : z ∈ (VFix ρ).map ev := ⟨_, A0, e0⟩
  refine ⟨_, hst, zV, fun P hP => ?_⟩
  have nil : (opVal hρ P) ^ d = 0 := by
    have := EichlerShimuraIwahori.CommonEigenvectorNilpotency.nil_of_eig (fun j : Fin (n + 2) => restrictToStable hρ (.inr j))
      (fun a b => restrictToStable_comm hρ _ ⟨_, rfl⟩ _ ⟨_, rfl⟩) (opVal hρ P) (fun j => by
        show opVal hρ P * restrictToStable hρ (.inr j) = restrictToStable hρ (.inr j) * opVal hρ P
        rw [← opVal_X, ← opVal_mul, ← opVal_mul, mul_comm]) (fun v v0 hv => by
        choose c hc using hv
        have all : ∀ i, restrictToStable hρ i v = Sum.elim lam c i • v := fun i => by
          cases i with
          | inl x => exact Subtype.ext (by simp [restrictToStable_apply, TrOp])
          | inr j => exact hc j
        rw [opVal_eig hρ v _ all, hP c ⟨v.1, v.2, fun e => v0 (Subtype.ext e), fun j => by
          rw [← iwahoriHeckeOperator_apply im]; exact congrArg Subtype.val (hc j)⟩, zero_smul])
    exact pow_eq_zero_of_le hd this
  have ez : (⟨z, zV⟩ : (VFix ρ).map ev) = ⟨ev (UnitaryDescentAscent.ext Fx 1), Submodule.mem_map_of_mem A0⟩ := Subtype.ext e0.symm
  rw [← opVal_pow, ez]
  apply Subtype.ext
  rw [key _ _ A0, opVal_pow, nil]
  simp
end EichlerShimuraIwahori.HeckePolynomialNilpotency
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula UnitaryTraceFormula.MatrixAlgebraLatticeDatum OrbitalEulerProduct UnitaryTraceFormula.UnitaryOrbitalIntegral UnitaryBaseChange.CocompactLatticeForms UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.SmallMatrixCongruences NonPolarizableAndCovers.IwahoriTestVector NonPolarizableAndCovers.LevelFixedVector
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori
def IwahoriFixedDimensionBound₂ : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] (w : Pl E) (N : ℕ) (ρ : Rp (GLv (Fin N) w)), ρ.Good →
  FiniteDimensional ℂ (fx ρ (AutomorphicRepresentationsGL.Iw w N)) ∧ Module.finrank ℂ (fx ρ (AutomorphicRepresentationsGL.Iw w N)) ≤ N.factorial
end EichlerShimuraIwahori
namespace EichlerShimuraIwahori.IwahoriLevelVector
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (q : HermitianMatrixFrame (A0 E n))
def IwahoriLevelSet (S : Finset (Pl E)) (w : Pl E) (p m : ℕ) : Set (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1))) :=
  {g | g ∈ NonPolarizableAndCovers.IwahoriPrincipalLevel₂ q S {w} m ∧ ∀ u ∈ ovP E p, pG q u g = 1}
set_option maxHeartbeats 1000000 in
theorem exists_iwahori_eigenvector_sum_eq_smul (h0 : LocalInputs₃) (hl : HeckePreservesSpherical) (lr : LocalTraceProperties) (im : NonPolarizableAndCovers.IwahoriOperatorsMultiply) (S T : Finset (Pl E)) (Sc : ∀ w ∈ S, cP w ∈ S)
    (TS : ∀ w ∈ T, w ∈ S ∧ cP w ≠ w ∧ cP w ∉ T) (M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)))) Y (α : Pl E → Fin (n + 1) → ℂ)
    (hM : IsSmoothAdmissibleUnitarisable M) (hY : IsIrreducibleSubrepresentation M Y) (sY : IsSphericalAtInertPlaces q M Y) (off : ∀ w ∉ S, cP w ≠ w → ∃ ρ, IsSplitLocalComponent q M Y w ρ ∧ ρ.Sph)
    (hT : ∀ w ∈ T, ∃ ρ, IsSplitLocalComponent q M Y w ρ ∧ NonPolarizableAndCovers.HasIwahoriEigenvector ρ (α w)) :
    ∃ y ∈ Y, y ≠ 0 ∧ (∃ m₀, ∀ m ≥ m₀, ∀ g ∈ NonPolarizableAndCovers.IwahoriPrincipalLevel₂ q S T m, M.π g y = y) ∧
      ∀ w ∈ T, ∀ a, Antitone a → ∑ x ∈ NonPolarizableAndCovers.JIw q w a, M.π x y = NonPolarizableAndCovers.refinementEigenvalue w (α w) a • y := by
  have os : LocalOrbitalIntegralBasics := h0.2.2.1
  obtain ⟨y, yY, y0, hy⟩ := glob q os hM hY sY S Sc off
  obtain ⟨z, zY, z0, zS, zT⟩ := exists_iwahori_eigenvector q os hl lr im hY TS hT yY y0 hy
  obtain ⟨m₀, hm⟩ := exists_congruence_level_fixing_vector q os hM z S
  refine ⟨z, zY, z0, ⟨m₀, fun m hm' g hg => ?_⟩, fun w hw a ha => (zT w hw (TS w hw).2.1).2 a ha⟩
  obtain ⟨⟨gU, gT⟩, gS⟩ := hg
  have gT' : ∀ w ∈ T, pG q w g ∈ AutomorphicRepresentationsGL.Iw w (n + 1) := fun w hw => Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 gT w) hw
  have gS' : ∀ u ∈ S, cP u ≠ u → u ∉ T → cP u ∉ T → pG q u g ∈ PrincipalCongruenceSubgroup₆ u (n + 1) m := fun u hu a b c =>
    Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 gS u) hu) ⟨a, b, c⟩
  let P : ∀ v : Pl E, GLv (Fin (n + 1)) v → Prop := fun v a =>
    if v ∈ T then a ∈ AutomorphicRepresentationsGL.Iw v (n + 1) else if cP v = v then True else a ∈ PrincipalCongruenceSubgroup₆ v (n + 1) m
  have P1 : ∀ v, P v 1 := fun v => by
    dsimp only [P]; split_ifs
    · exact one_mem _
    · exact one_mem _
  refine peel q S P P1 (fun v hv g hg hP => ?_) (fun g hg h => zS g (.inl ⟨hg, fun v hv => h v (Finset.mem_coe.1 hv)⟩))
    (S.filter fun v => cP v ∉ T) (Finset.filter_subset _ _) g gU (fun v hv h1 h2 => ?_) (fun v hv => ?_)
  · by_cases vT : v ∈ T
    · have cv := (TS v vT).2.1
      have hP' : pG q v g ∈ AutomorphicRepresentationsGL.Iw v (n + 1) := by simpa [P, vT] using hP
      exact ⟨jG q cv (pG q v g), jG_mem_U1 q cv ((mem_U1 q).1 hg v), (spl q cv).pj _, fun x a b => pG_jG_eq_one_of_ne q cv a b _,
        (zT v vT cv).1 _ hP'⟩
    · by_cases c : cP v = v
      · exact inert q S zS c hg
      · have hP' : pG q v g ∈ PrincipalCongruenceSubgroup₆ v (n + 1) m := by simpa [P, vT, c] using hP
        exact ⟨jG q c (pG q v g), jG_mem_U1 q c ((mem_U1 q).1 hg v), (spl q c).pj _, fun x a b => pG_jG_eq_one_of_ne q c a b _,
          hm v hv c m hm' _ hP'⟩
  · exfalso
    have cT : cP v ∈ T := by
      by_contra h
      exact h1 (Finset.mem_filter.2 ⟨hv, h⟩)
    exact h2 (Finset.mem_filter.2 ⟨Sc v hv, (TS _ cT).2.2⟩)
  · obtain ⟨vS, vc⟩ := Finset.mem_filter.1 hv
    dsimp only [P]
    split_ifs with a b
    · exact gT' v a
    · exact gS' v vS b a vc
set_option maxHeartbeats 1000000 in
theorem sphericalHecke_sum_eq_smul (os : LocalOrbitalIntegralBasics) (hl : HeckePreservesSpherical) (lr : LocalTraceProperties) {S : Finset (Pl E)} {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)))} {Y} (hY : IsIrreducibleSubrepresentation M Y)
    {y} (yY : y ∈ Y) (hy : ∀ x : Ix (n + 1) S, ∀ k ∈ Kw x.1.1 (n + 1), M.π (jG q x.1.2.2 k) y = y)
    {lam : Pl E → Multiset ℂ} (off : ∀ w ∉ (S : Set (Pl E)), cP w ≠ w → ∃ ρ, IsSplitLocalComponent q M Y w ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = lam w)
    (x : Ix (n + 1) S) :
    (lam x.1.1).card = n + 1 ∧ ∑ g ∈ HeckeCosetImages q S x, M.π g y = ev x.1.1 (n + 1) x.2 (lam x.1.1) • y := by
  obtain ⟨ρ, h1, h2, h3⟩ := off _ x.1.2.1 x.1.2.2
  obtain ⟨ad, -, -, -, -, -, -, h⟩ := lr os hl E (n + 1) x.1.1 n.succ_pos ρ h1.1
  obtain ⟨c, -, -, -, h, -⟩ := h h2
  have fin := (hl os E x.1.1 (n + 1) (tk x.1.1 (n + 1) x.2)).1
  have := eig (spl q x.1.2.2) hY ((localComponent_iff_occurs q _).1 h1) ad fin (fun u hu => h u hu x.2 (Nat.lt_succ_iff.1 x.2.2)) yY
    fun k hk => hy x k hk
  refine ⟨h3 ▸ c, ?_⟩
  rw [← h3, ← this, HeckeCosetImages, dif_pos fin, Finset.sum_image fun a _ b _ e => Quotient.out_injective (by
    simpa only [(spl q x.1.2.2).pj] using congrArg (pG q x.1.1) e)]
  rfl
end EichlerShimuraIwahori.IwahoriLevelVector
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphyLiftingStatement (Ql Ol)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula UnitaryTraceFormula.MatrixAlgebraLatticeDatum OrbitalEulerProduct UnitaryTraceFormula.UnitaryOrbitalIntegral UnitaryBaseChange.CocompactLatticeForms UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.SmallMatrixCongruences EichlerShimuraIwahori.StableCommutingOperators EichlerShimuraIwahori.LocalIwahoriHeckeOperator EichlerShimuraIwahori.GlobalHeckeUOperator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.HeckeEigensystemMembers
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (q : HermitianMatrixFrame (A0 E n))
def SphericalAndIwahoriHeckeCosets (S : Finset (Pl E)) (w : Pl E) : Ix (n + 1) S ⊕ Fin (n + 2) → Finset (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)))
  | .inl x => HeckeCosetImages q S x
  | .inr j => NonPolarizableAndCovers.JIw q w (NonPolarizableAndCovers.fundamentalCoweight (n + 1) j)
def IsIwahoriEigensystem (M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)))) (S : Finset (Pl E)) (Xt : Submodule ℂ M.Y → Prop) (w : Pl E)
    (b : Submodule ℂ M.Y × (Pl E → Multiset ℂ) × (Fin (n + 1) → ℂ)) (s : Ix (n + 1) S ⊕ Fin (n + 2) → ℂ) : Prop :=
  IsIrreducibleSubrepresentation M b.1 ∧ IsSphericalAtInertPlaces q M b.1 ∧ Xt b.1 ∧
    (∀ v ∉ (S : Set (Pl E)), cP v ≠ v → ∃ ρ, IsSplitLocalComponent q M b.1 v ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = b.2.1 v) ∧
    (∀ x : Ix (n + 1) S, (b.2.1 x.1.1).card = n + 1 ∧ s (.inl x) = ev x.1.1 (n + 1) x.2 (b.2.1 x.1.1)) ∧
    (∃ ρ, IsSplitLocalComponent q M b.1 w ρ ∧ NonPolarizableAndCovers.HasIwahoriEigenvector ρ b.2.2) ∧ ∀ j : Fin (n + 2), s (.inr j) = NonPolarizableAndCovers.refinementEigenvalue w b.2.2 (NonPolarizableAndCovers.fundamentalCoweight (n + 1) j)
theorem heckeSum_apply_automorphicForm {l : AlgebraicWeight₂ (A0 E n)} {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)))} {i} (af : IsAlgebraicAutomorphicForms M l i)
    (J : Finset (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)))) (v : M.Y) : TT J (i v) = i (∑ g ∈ J, M.π g v) := by
  ext x z
  simp only [TT, LinearMap.coe_mk, AddHom.coe_mk, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun g _ => by rw [af.2.2]
set_option maxHeartbeats 1600000 in
theorem mem_genS_iwahoriEigensystem (os : LocalOrbitalIntegralBasics) (hl : HeckePreservesSpherical) (lr : LocalTraceProperties) (im : NonPolarizableAndCovers.IwahoriOperatorsMultiply) (il : NonPolarizableAndCovers.IwahoriRefinements) (idim : IwahoriFixedDimensionBound₂) {l : AlgebraicWeight₂ (A0 E n)}
    {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)))} {i} (af : IsAlgebraicAutomorphicForms M l i) (hM : IsSmoothAdmissibleUnitarisable M) {S : Finset (Pl E)} (Sc : ∀ v ∈ S, cP v ∈ S)
    {w : Pl E} (hw : cP w ≠ w) (wS : w ∈ S) {p' : ℕ} [Fact p'.Prime] (ι : Ql p' ≃+* ℂ)
    (τ' : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)) →* Matrix (∀ i, Fin (l.d i)) (∀ i, Fin (l.d i)) ℂ) (e' : τ'.comp rationalUnitaryInclusion = l.ρ)
    {N : Submodule ℂ M.Y} (hN : IsIrreducibleSubrepresentation M N) {z : M.Y} (zN : z ∈ N) (z0 : z ≠ 0)
    (hzx : ∀ v (hv : v ∉ S) (hc : cP v ≠ v), ∀ k ∈ Kw v (n + 1), M.π (jG q hc k) z = z)
    (hzw : ∀ k ∈ AutomorphicRepresentationsGL.Iw w (n + 1), M.π (jG q hw k) z = z) (sY : IsSphericalAtInertPlaces q M N) {Xt : Submodule ℂ M.Y → Prop} (xt : Xt N) :
    i z ∈ EichlerShimuraIwahori.GeneralizedEigenspaceCore.GeneralizedEigenvectorsOnSystems ι rationalUnitaryInclusion τ' (SphericalAndIwahoriHeckeCosets q S w) (IsIwahoriEigensystem q M S Xt w) (n + 1).factorial := by
  have : ∀ v, ∃ s, v ∉ (S : Set (Pl E)) → cP v ≠ v → ∃ ρ, IsSplitLocalComponent q M N v ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = s := fun v => by
    by_cases h : v ∉ S ∧ cP v ≠ v
    · obtain ⟨ρ, a, u, u0, b⟩ := exists_local_eigenvector q h.2 hM hN zN z0 (Kw v (n + 1)) (fun _ => 1) fun k hk => by
        rw [hzx v h.1 h.2 k hk, one_smul]
      exact ⟨_, fun _ _ => ⟨ρ, a, ⟨u, u0, by simpa using b⟩, rfl⟩⟩
    · exact ⟨0, fun a b => (h ⟨a, b⟩).elim⟩
  choose lam off using this
  have hkS := EichlerShimuraIwahori.IwahoriLevelVector.sphericalHecke_sum_eq_smul q os hl lr hN zN (fun x k hk => hzx _ x.1.2.1 x.1.2.2 k hk) off
  obtain ⟨ρ, hρ, -, -, -⟩ := exists_local_eigenvector q hw hM hN zN z0 (AutomorphicRepresentationsGL.Iw w (n + 1)) (fun _ => 1) fun k hk => by rw [hzw k hk, one_smul]
  have ho := (localComponent_iff_occurs q hw).1 hρ
  have ad := (lr os hl E (n + 1) w n.succ_pos ρ hρ.1).1
  obtain ⟨fdI, fdr⟩ := idim E w (n + 1) ρ hρ.1
  let B : Ix (n + 1) S → Module.End ℂ M.Y := fun x => ∑ g ∈ HeckeCosetImages q S x, M.π g
  have hB : ∀ x a v, B x (M.π (jG q hw a) v) = M.π (jG q hw a) (B x v) := fun x a v => by
    simp only [B, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [← Module.End.mul_apply, ← map_mul, ← (spl q hw).comm a g (pG_eq_one_of_mem_JJ q Sc x g hg w wS), map_mul,
      Module.End.mul_apply]
  let lamv : Ix (n + 1) S → ℂ := fun x => ev x.1.1 (n + 1) x.2 (lam x.1.1)
  obtain ⟨Vz, hst, zV, nil⟩ := EichlerShimuraIwahori.HeckePolynomialNilpotency.heckePolynomial_pow_apply_eq_zero q im hw hN ho ad fdr zN hzw B hB lamv fun x => by
    simpa only [B, LinearMap.sum_apply] using (hkS x).2
  have hφ : ∀ k v, TT (SphericalAndIwahoriHeckeCosets q S w k) (i v) = i (Sum.elim B (HeckeUOperatorAt q w M) k v) := by
    rintro (x | j) v
    · simpa only [SphericalAndIwahoriHeckeCosets, Sum.elim_inl, B, LinearMap.sum_apply] using heckeSum_apply_automorphicForm af _ v
    · simpa only [SphericalAndIwahoriHeckeCosets, Sum.elim_inr, HeckeUOperatorAt, LinearMap.sum_apply] using heckeSum_apply_automorphicForm af _ v
  have : FiniteDimensional ℂ (fx ρ (AutomorphicRepresentationsGL.Iw w (n + 1))) := fdI
  let Rj : Fin (n + 2) → Module.End ℂ (fx ρ (AutomorphicRepresentationsGL.Iw w (n + 1))) := fun j =>
    (IwahoriHeckeOperator ρ (NonPolarizableAndCovers.fundamentalCoweight (n + 1) j)).restrict fun u hu => iwahoriHeckeOperator_mem_fixed im _ hu
  let ES : Set (Fin (n + 2) → ℂ) := {s | ∃ u ∈ fx ρ (AutomorphicRepresentationsGL.Iw w (n + 1)), u ≠ 0 ∧ ∀ j : Fin (n + 2),
    hk ρ (AutomorphicRepresentationsGL.Iw w (n + 1)) (SymplecticTransfer.tμ (n + 1) w (NonPolarizableAndCovers.fundamentalCoweight (n + 1) j)) u = s j • u}
  have ESf : ES.Finite := (Set.Finite.pi (t := fun j => {μ | (Rj j).HasEigenvalue μ})
    fun j => Module.End.finite_hasEigenvalue _).subset fun s ⟨u, hu, u0, hs⟩ => Set.mem_univ_pi.2 fun j =>
      Module.End.hasEigenvalue_of_hasEigenvector (x := ⟨u, hu⟩) ⟨Module.End.mem_eigenspace_iff.2
        (Subtype.ext (by simp [Rj, LinearMap.restrict_apply, iwahoriHeckeOperator_apply im, hs j])), fun e => u0 (congrArg Subtype.val e)⟩
  have hα : ∀ s ∈ ES, ∃ α, NonPolarizableAndCovers.HasIwahoriEigenvector ρ α ∧ ∀ j : Fin (n + 2), s j = NonPolarizableAndCovers.refinementEigenvalue w α (NonPolarizableAndCovers.fundamentalCoweight (n + 1) j) := by
    rintro s ⟨u, hu, u0, hs⟩
    obtain ⟨α, h1, h2⟩ := (il E w (n + 1) ρ n.succ_pos hρ.1).2.1 u hu u0
      (fun k => if h : k < n + 2 then s ⟨k, h⟩ else 0) fun k hk => by
        rw [dif_pos (Nat.lt_succ_of_le hk)]; exact hs ⟨k, _⟩
    exact ⟨α, h1, fun j => by simpa [dif_pos j.2] using h2 j (Nat.lt_succ_iff.1 j.2)⟩
  let αs : (Fin (n + 2) → ℂ) → Fin (n + 1) → ℂ := fun s => if h : s ∈ ES then (hα s h).choose else 0
  let Sys : Finset ((Submodule ℂ M.Y × (Pl E → Multiset ℂ) × (Fin (n + 1) → ℂ)) × (Ix (n + 1) S ⊕ Fin (n + 2) → ℂ)) :=
    ESf.toFinset.image fun s => ((N, lam, αs s), Sum.elim lamv s)
  obtain ⟨f, f0, fN, hf⟩ := ho.2.2
  have finj := AutomorphicRepresentationsGL.Loc.inj_of ho.2.1 f0 (fun g y e => by rw [hf, e, map_zero])
  refine ⟨Vz.map i, isStableCommutingOn_map (T' := fun k => TT (SphericalAndIwahoriHeckeCosets q S w k)) i hφ hst, Submodule.mem_map_of_mem zV, Sys,
    fun x hx => ?_, fun Q hQ => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
    have hs' := ESf.mem_toFinset.1 hs
    have as : αs s = (hα s hs').choose := dif_pos hs'
    obtain ⟨h1, h2⟩ := (hα s hs').choose_spec
    refine ⟨⟨hN, sY, xt, off, fun x => ⟨(hkS x).1, rfl⟩, ⟨ρ, hρ, by rw [as]; exact h1⟩, fun j => by rw [as]; exact h2 j⟩, ?_⟩
    rintro (x | j)
    · refine ⟨i z, by rw [e']; exact (af.2.1 _).1 ⟨z, rfl⟩, fun e => z0 (af.1 (e.trans (map_zero i).symm)), ?_⟩
      rw [hφ]
      show i (B x z) = lamv x • i z
      rw [show B x z = lamv x • z by simpa only [B, LinearMap.sum_apply] using (hkS x).2, map_smul]
    · obtain ⟨u, hu, u0, hsu⟩ := hs'
      refine ⟨i (f u), by rw [e']; exact (af.2.1 _).1 ⟨_, rfl⟩,
        fun e => u0 (finj ((af.1 (e.trans (map_zero i).symm)).trans (map_zero f).symm)), ?_⟩
      rw [hφ]
      show i (HeckeUOperatorAt q w M j (f u)) = s j • i (f u)
      rw [HeckeUOperatorAt, LinearMap.sum_apply, NonPolarizableAndCovers.IwahoriOperatorSums.iwahoriOp_intertwiner q hw ((im E w (n + 1)).1 _) hf hu, hsu j, map_smul, map_smul]
  · have e := nil (complexCoeffPolynomial ι Q) fun s hs => hQ ((N, lam, αs s), Sum.elim lamv s)
      (Finset.mem_image.2 ⟨s, ESf.mem_toFinset.2 hs, rfl⟩)
    rw [← opVal_pow] at e ⊢
    apply Subtype.ext
    rw [opVal_map i hφ hst _ z zV, e]
    simp
end EichlerShimuraIwahori.HeckeEigensystemMembers
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphyLiftingStatement (Ql Ol)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula UnitaryTraceFormula.MatrixAlgebraLatticeDatum OrbitalEulerProduct UnitaryTraceFormula.UnitaryOrbitalIntegral UnitaryBaseChange.CocompactLatticeForms UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.SmallMatrixCongruences EichlerShimuraIwahori.HeckeEigensystemMembers
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.IwahoriEigensystemDecomposition
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (q : HermitianMatrixFrame (A0 E n))
set_option maxHeartbeats 1000000 in
theorem iwahori_eigensystem_decomposition (os : LocalOrbitalIntegralBasics) (hl : HeckePreservesSpherical) (lr : LocalTraceProperties) (im : NonPolarizableAndCovers.IwahoriOperatorsMultiply) (il : NonPolarizableAndCovers.IwahoriRefinements) (idim : IwahoriFixedDimensionBound₂) {l : AlgebraicWeight₂ (A0 E n)}
    {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)))} {i} (af : IsAlgebraicAutomorphicForms M l i) (hM : IsSmoothAdmissibleUnitarisable M) {S : Finset (Pl E)} (Sc : ∀ v ∈ S, cP v ∈ S)
    {w : Pl E} (hw : cP w ≠ w) (wS : w ∈ S) {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)
    (τ' : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)) →* Matrix (∀ i, Fin (l.d i)) (∀ i, Fin (l.d i)) ℂ) (e' : τ'.comp rationalUnitaryInclusion = l.ρ)
    (U₀ : Set (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1))))
    (hUx : ∀ v (hv : v ∉ S) (hc : cP v ≠ v), ∀ k ∈ Kw v (n + 1), jG q hc k ∈ U₀)
    (hUw : ∀ k ∈ AutomorphicRepresentationsGL.Iw w (n + 1), jG q hw k ∈ U₀) (hUs : ∀ g, FixesSphericalVector q g → g ∈ U₀)
    (U : Subgroup (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)))) (cg : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ) (h1 : ∀ g ∈ U₀, g ∈ U ∧ cg g = 1)
    (Xt : Submodule ℂ M.Y → Prop)
    (hX : ∀ N : Submodule ℂ M.Y, IsIrreducibleSubrepresentation M N → ∀ z ∈ N, z ≠ 0 → (∀ u ∈ U, M.π u z = cg u • z) → Xt N)
    (y : M.Y) (hr : ∀ u ∈ U, ∀ g, i y (g * u) = cg u • i y g) :
    i y ∈ Submodule.span ℂ (EichlerShimuraIwahori.GeneralizedEigenspaceCore.GeneralizedEigenvectorsOnSystems ι rationalUnitaryInclusion τ' (SphericalAndIwahoriHeckeCosets q S w) (IsIwahoriEigensystem q M S Xt w) (n + 1).factorial) := by
  let D : Submodule ℂ M.Y :=
    { carrier := {z | ∀ u ∈ U, M.π u z = cg u • z}
      add_mem' := fun {a b} ha hb k hk => by rw [map_add, ha k hk, hb k hk, smul_add]
      zero_mem' := fun k hk => by simp
      smul_mem' := fun c a ha k hk => by rw [map_smul, ha k hk, smul_comm] }
  have yD := (UnitaryDescentAscent.ss Sf.locallyProfinite_finAdelicUnitary hM).span_fn (Y := ⊤) (D := D) (fun _ _ _ => trivial)
    (fun f a z hz u hu => by rw [← a, hz u hu, map_smul])
    ⟨Submodule.mem_top (x := y), fun u hu => af.1 (funext fun g => by rw [af.2.2, hr u hu, map_smul]; rfl)⟩
  refine Submodule.mem_comap.1 ((iSup_le (a := Submodule.comap i _) fun N z hz => ?_) yD)
  by_cases z0 : z = 0
  · rw [z0]; exact zero_mem _
  have hN := N.2.1
  have zD : ∀ u ∈ U, M.π u z = cg u • z := hz.2
  have fz : ∀ g ∈ U₀, M.π g z = z := fun g hg => by rw [zD g (h1 g hg).1, (h1 g hg).2, one_smul]
  exact Submodule.subset_span (mem_genS_iwahoriEigensystem q os hl lr im il idim af hM Sc hw wS ι τ' e' hN hz.1 z0
    (fun v hv hc k hk => fz _ (hUx v hv hc k hk)) (fun k hk => fz _ (hUw k hk))
    ⟨z, hz.1, z0, fun g hg => fz g (hUs g hg)⟩ (hX N.1 hN z hz.1 z0 zD))
end EichlerShimuraIwahori.IwahoriEigensystemDecomposition
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphyLiftingStatement (Ql Ol)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula UnitaryTraceFormula.MatrixAlgebraLatticeDatum OrbitalEulerProduct UnitaryTraceFormula.UnitaryOrbitalIntegral UnitaryBaseChange.CocompactLatticeForms UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.SmallMatrixCongruences EichlerShimuraIwahori.HeckeEigensystemMembers
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.IwahoriLevelCharacterExistence
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (q : HermitianMatrixFrame (A0 E n))
set_option maxHeartbeats 1000000 in
theorem levI (os : LocalOrbitalIntegralBasics) (hl : HeckePreservesSpherical) (lr : LocalTraceProperties) (car : SupercuspidalForcingCharacters) (im : NonPolarizableAndCovers.IwahoriOperatorsMultiply) (il : NonPolarizableAndCovers.IwahoriRefinements) (idim : IwahoriFixedDimensionBound₂)
    (SA : SoftAt (A0 E n)) (hs : ∀ i a, (A0 E n).sg i a = 1)
    (hinj : ∀ (u : Pl E) (b : UnitarySubgroupOfUnits (StandardMatrixAlgebra E (n + 1))), pG q u (rationalUnitaryInclusion b) = 1 → b = 1) {l : AlgebraicWeight₂ (A0 E n)}
    {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)))} {i} (af : IsAlgebraicAutomorphicForms M l i) (hM : IsSmoothAdmissibleUnitarisable M) {S : Finset (Pl E)} (Sc : ∀ v ∈ S, cP v ∈ S)
    {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (hp : ∀ u ∈ ovP E p, cP u ≠ u ∧ u ∈ S) {w₀ w : Pl E} (h0 : w₀ ∈ ovP E p)
    (hw' : cP w ≠ w) (wS : w ∈ S) (wp : w ∉ ovP E p)
    (τ' : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)) →* Matrix (∀ i, Fin (l.d i)) (∀ i, Fin (l.d i)) ℂ) (e' : τ'.comp rationalUnitaryInclusion = l.ρ) (m₀ : ℕ)
    (W : Subgroup (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)))) (oW : IsOpen (W : Set (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)))))
    (uW : EichlerShimuraIwahori.IwahoriLevelVector.IwahoriLevelSet q S w p m₀ ⊆ W) (k₀ : ℕ) :
    ∃ (U : Subgroup (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)))) (k : ℕ) (χ : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)) → ZMod (p ^ k)), U ≤ W ∧
      k₀ ≤ k ∧ (∀ γ g, g⁻¹ * rationalUnitaryInclusion γ * g ∈ U → γ = 1) ∧ (∀ u ∈ U, ∀ v ∈ U, χ (u * v) = χ u + χ v) ∧
      ∀ ψ : AddChar (ZMod (p ^ k)) ℂ, ψ ≠ 1 → ∀ Φ : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)) → (∀ i, Fin (l.d i)) → ℂ, (∀ γ g, Φ (rationalUnitaryInclusion γ * g) = l.ρ γ *ᵥ Φ g) →
        (∀ u ∈ U, ∀ g, Φ (g * u) = ψ (χ u) • Φ g) →
          Φ ∈ Submodule.span ℂ (EichlerShimuraIwahori.GeneralizedEigenspaceCore.GeneralizedEigenvectorsOnSystems ι rationalUnitaryInclusion τ' (SphericalAndIwahoriHeckeCosets q S w) (IsIwahoriEigensystem q M S (fun N => ∃ ρ, IsSplitLocalComponent q M N w₀ ρ ∧ AutomorphicRepresentationsGL.SC ρ) w) (n + 1).factorial) := by
  have pp : p.Prime := Fact.out
  have hw : cP w₀ ≠ w₀ := (hp w₀ h0).1
  have TS : ∀ x ∈ ({w} : Finset (Pl E)), x ∈ S ∧ cP x ≠ x := fun x hx => by
    rw [Finset.mem_singleton.1 hx]; exact ⟨wS, hw'⟩
  have cwp : cP w ∉ ovP E p := fun h => wp ((UnitarySimilitudeShimura.E.nat_mem_cPl w p).1 h)
  have sp := spl q hw
  obtain ⟨m, hm⟩ := kmJ q os hw W oW
  obtain ⟨V, k, χ, kk, VK, oV, oχ, tf, sc⟩ := car os E w₀ (n + 1) p (max k₀ m) n.succ_pos pp h0
  obtain ⟨c, hc⟩ : ∃ c : GLv (Fin (n + 1)) w₀ → ZMod (p ^ k), ∀ a : V, c a = (χ a).toAdd :=
    ⟨fun a => if h : a ∈ V then (χ ⟨a, h⟩).toAdd else 0, fun a => dif_pos a.2⟩
  have c1 : c 1 = 0 := (hc 1).trans (congrArg _ (map_one χ))
  have cm' : ∀ a ∈ V, ∀ b ∈ V, c (a * b) = c a + c b := fun a ha b hb => by
    have := hc (⟨a, ha⟩ * ⟨b, hb⟩)
    rwa [map_mul, toAdd_mul, ← hc, ← hc] at this
  have US1 : ∀ g ∈ EichlerShimuraIwahori.IwahoriLevelVector.IwahoriLevelSet q S w p m₀, pG q w₀ g = 1 := fun g hg => hg.2 w₀ h0
  refine ⟨W ⊓ U1 q ⊓ V.comap (pG q w₀), k, fun g => c (pG q w₀ g), fun g hg => hg.1.1, (le_max_left _ _).trans kk,
    fun γ g h => free q SA hs hinj tf γ g h.1.2 h.2, fun u hu v hv => ?_, fun ψ h1 Φ hl' hr => ?_⟩
  · have a : pG q w₀ u ∈ V := hu.2
    have b : pG q w₀ v ∈ V := hv.2
    beta_reduce
    rw [map_mul]
    exact cm' _ a _ b
  beta_reduce at hr
  obtain ⟨y, rfl⟩ := (af.2.1 Φ).2 ⟨hl', W ⊓ U1 q ⊓ V.comap (pG q w₀) ⊓ (χ.ker.map V.subtype).comap (pG q w₀),
    (((oW.inter (U1_open q SA)).inter (oV.preimage sp.cp))).inter (oχ.preimage sp.cp), fun u hu g => by
      obtain ⟨a, ha, e⟩ := hu.2
      have : c (pG q w₀ u) = 0 := by
        rw [← e]; exact (hc a).trans (congrArg _ ha)
      rw [hr u hu.1, this, ψ.map_zero_eq_one, one_smul]⟩
  refine EichlerShimuraIwahori.IwahoriEigensystemDecomposition.iwahori_eigensystem_decomposition q os hl lr im il idim af hM Sc hw' wS ι τ' e' (EichlerShimuraIwahori.IwahoriLevelVector.IwahoriLevelSet q S w p m₀)
    (fun v hv hc k hk => ⟨NonPolarizableAndCovers.IwahoriLevelComparison.mem_levI_of_mem_US q TS m₀ (jG_mem_US q Sc hv hc hk), fun u hu => pG_jG_eq_one_of_mem q Sc hv hc k u (hp u hu).2⟩)
    (fun k hk => ⟨NonPolarizableAndCovers.IwahoriLevelComparison.jG_mem_levI_of_mem_Iw q (fun x hx => by rw [Finset.mem_singleton.1 hx]; simpa using hw') m₀
      (Finset.mem_singleton_self w) hw' hk, fun u hu => pG_jG_eq_one_of_ne q hw' (fun e => wp (e ▸ hu)) (fun e => cwp (e ▸ hu)) k⟩)
    (fun g hg => ⟨NonPolarizableAndCovers.IwahoriLevelComparison.mem_levI_of_mem_US q TS m₀ (.inr hg), fun u hu => sph_one q hg (hp u hu).1⟩)
    (W ⊓ U1 q ⊓ V.comap (pG q w₀)) (fun g => ψ (c (pG q w₀ g))) (fun g hg => ⟨⟨⟨uW hg, hg.1.1.1⟩, ?_⟩, ?_⟩) _
    (fun N hN z zN z0 hz => ?_) y hr
  · show pG q w₀ g ∈ V
    rw [US1 g hg]; exact one_mem _
  · rw [US1 g hg, c1, ψ.map_zero_eq_one]
  · obtain ⟨ρ, a, v, v0, b⟩ := exists_local_eigenvector q hw hM hN zN z0 V (fun a => ψ (c a)) fun a ha => by
      rw [hz _ ⟨hm _ (le_max_right k₀ m) a (VK ha), show pG q w₀ (jG q hw a) ∈ V by rwa [sp.pj]⟩, sp.pj]
    exact ⟨ρ, a, sc ψ.toMonoidHom.toHomUnits (fun e => h1 (by
      ext z
      simpa using congrArg Units.val (DFunLike.congr_fun e (Multiplicative.ofAdd z)))) ρ a.1 ⟨v, v0, fun u => by
        rw [b u u.2, hc]; rfl⟩⟩
end EichlerShimuraIwahori.IwahoriLevelCharacterExistence
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphyLiftingStatement (Ql Ol)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula UnitaryTraceFormula.MatrixAlgebraLatticeDatum OrbitalEulerProduct UnitaryTraceFormula.UnitaryOrbitalIntegral UnitaryBaseChange.CocompactLatticeForms UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.SmallMatrixCongruences EichlerShimuraIwahori.HeckeEigensystemMembers
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.RefinedLevelExistence
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (q : HermitianMatrixFrame (A0 E n))
set_option maxHeartbeats 2000000 in
theorem levR (os : LocalOrbitalIntegralBasics) (hl : HeckePreservesSpherical) (lr : LocalTraceProperties) (car : SupercuspidalForcingCharacters) (lc : ConjugatePlaceComponent) (im : NonPolarizableAndCovers.IwahoriOperatorsMultiply) (il : NonPolarizableAndCovers.IwahoriRefinements) (idim : IwahoriFixedDimensionBound₂)
    (SA : SoftAt (A0 E n)) (hs : ∀ i a, (A0 E n).sg i a = 1)
    (hinj : ∀ (u : Pl E) (b : UnitarySubgroupOfUnits (StandardMatrixAlgebra E (n + 1))), pG q u (rationalUnitaryInclusion b) = 1 → b = 1) {l : AlgebraicWeight₂ (A0 E n)}
    {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)))} {i} (af : IsAlgebraicAutomorphicForms M l i) (hM : IsSmoothAdmissibleUnitarisable M) {S : Finset (Pl E)} (Sc : ∀ v ∈ S, cP v ∈ S)
    {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (hp : ∀ u ∈ ovP E p, cP u ≠ u ∧ u ∈ S) {w : Pl E}
    (hw' : cP w ≠ w) (wS : w ∈ S) (wp : w ∉ ovP E p) (R : Finset (Pl E)) (hR1 : ∀ u ∈ R, u ∈ ovP E p)
    (hR2 : ∀ u ∈ ovP E p, u ∈ R ∨ cP u ∈ R) (hR3 : ∀ u ∈ R, cP u ∉ R) {u₁ : Pl E} (u1R : u₁ ∈ R)
    (τ' : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)) →* Matrix (∀ i, Fin (l.d i)) (∀ i, Fin (l.d i)) ℂ) (e' : τ'.comp rationalUnitaryInclusion = l.ρ) (m₀ : ℕ)
    (W : Subgroup (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)))) (oW : IsOpen (W : Set (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)))))
    (uW : EichlerShimuraIwahori.IwahoriLevelVector.IwahoriLevelSet q S w p m₀ ⊆ W) (k₀ : ℕ) :
    ∃ (U : Subgroup (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)))) (k : ℕ) (χ : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)) → ZMod (p ^ k)), U ≤ W ∧
      k₀ ≤ k ∧ (∀ γ g, g⁻¹ * rationalUnitaryInclusion γ * g ∈ U → γ = 1) ∧ (∀ u ∈ U, ∀ v ∈ U, χ (u * v) = χ u + χ v) ∧
      ∀ ψ : AddChar (ZMod (p ^ k)) ℂ, ψ ≠ 1 → ∀ Φ : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)) → (∀ i, Fin (l.d i)) → ℂ,
        (∀ γ g, Φ (rationalUnitaryInclusion γ * g) = l.ρ γ *ᵥ Φ g) → (∀ u ∈ U, ∀ g, Φ (g * u) = ψ (χ u) • Φ g) →
          Φ ∈ Submodule.span ℂ (EichlerShimuraIwahori.GeneralizedEigenspaceCore.GeneralizedEigenvectorsOnSystems ι rationalUnitaryInclusion τ' (SphericalAndIwahoriHeckeCosets q S w)
            (IsIwahoriEigensystem q M S (fun N => ∀ v ∈ ovP E p, ∃ ρ, IsSplitLocalComponent q M N v ρ ∧ AutomorphicRepresentationsGL.SC ρ) w) (n + 1).factorial) := by
  have pp : p.Prime := Fact.out
  have spR : ∀ u : R, cP u.1 ≠ u.1 := fun u => (hp _ (hR1 _ u.2)).1
  have TS : ∀ x ∈ ({w} : Finset (Pl E)), x ∈ S ∧ cP x ≠ x := fun x hx => by
    rw [Finset.mem_singleton.1 hx]; exact ⟨wS, hw'⟩
  have cwp : cP w ∉ ovP E p := fun h => wp ((UnitarySimilitudeShimura.E.nat_mem_cPl w p).1 h)
  choose m hm using fun u : R => kmJ q os (spR u) W oW
  choose V kv χv kk VK oV oχ tf sc using fun u : R => car os E u.1 (n + 1) p (max k₀ (m u)) n.succ_pos pp (hR1 _ u.2)
  have Rne : (R.attach).Nonempty := ⟨⟨u₁, u1R⟩, Finset.mem_attach _ _⟩
  let k : ℕ := R.attach.inf' Rne kv
  have kle : ∀ u : R, k ≤ kv u := fun u => Finset.inf'_le _ (Finset.mem_attach _ u)
  have k0 : k₀ ≤ k := Finset.le_inf' _ _ fun u _ => le_trans (le_max_left _ _) (kk u)
  let cst : ∀ u : R, ZMod (p ^ kv u) →+* ZMod (p ^ k) := fun u => ZMod.castHom (pow_dvd_pow p (kle u)) _
  have hc0 : ∀ u : R, ∃ c : GLv (Fin (n + 1)) u.1 → ZMod (p ^ kv u), ∀ a : V u, c a = (χv u a).toAdd := fun u =>
    ⟨fun a => if h : a ∈ V u then (χv u ⟨a, h⟩).toAdd else 0, fun a => dif_pos a.2⟩
  choose c hc using hc0
  have c1 : ∀ u, c u 1 = 0 := fun u => (hc u 1).trans (congrArg _ (map_one (χv u)))
  have cm' : ∀ u, ∀ a ∈ V u, ∀ b ∈ V u, c u (a * b) = c u a + c u b := fun u a ha b hb => by
    have := hc u (⟨a, ha⟩ * ⟨b, hb⟩)
    rwa [map_mul, toAdd_mul, ← hc, ← hc] at this
  let U : Subgroup (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1))) := W ⊓ U1 q ⊓ ⨅ u : R, (V u).comap (pG q u.1)
  let χ : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)) → ZMod (p ^ k) := fun g => ∑ u : R, cst u (c u (pG q u.1 g))
  have mU : ∀ g, g ∈ U ↔ g ∈ W ⊓ U1 q ∧ ∀ u : R, pG q u.1 g ∈ V u := fun g => by
    simp only [U, Subgroup.mem_inf, Subgroup.mem_iInf, Subgroup.mem_comap]
  have χj : ∀ (u : R) (a : GLv (Fin (n + 1)) u.1), χ (jG q (spR u) a) = cst u (c u a) := fun u a => by
    refine (Finset.sum_eq_single u (fun u' _ hu' => ?_) (fun h => (h (Finset.mem_univ _)).elim)).trans ?_
    · rw [pG_jG_eq_one_of_ne q (spR u) (fun e => hu' (Subtype.ext e)) (fun e => hR3 _ u.2 (e ▸ u'.2)), c1, map_zero]
    · rw [(spl q (spR u)).pj]
  have jU : ∀ (u : R), ∀ a ∈ V u, jG q (spR u) a ∈ U := fun u a ha => (mU _).2 ⟨hm u _ (le_max_right _ _) a (VK u ha),
    fun u' => by
      by_cases e : u' = u
      · subst e; rw [(spl q (spR u')).pj]; exact ha
      · rw [pG_jG_eq_one_of_ne q (spR u) (fun e' => e (Subtype.ext e')) (fun e' => hR3 _ u.2 (e' ▸ u'.2))]; exact one_mem _⟩
  refine ⟨U, k, χ, fun g hg => ((mU g).1 hg).1.1, k0,
    fun γ g h => free q SA hs hinj (tf ⟨u₁, u1R⟩) γ g ((mU _).1 h).1.2 (((mU _).1 h).2 ⟨u₁, u1R⟩),
    fun a ha b hb => ?_, fun ψ h1 Φ hl' hr => ?_⟩
  · simp only [χ, map_mul, ← Finset.sum_add_distrib, ← map_add]
    exact Finset.sum_congr rfl fun u _ => by rw [cm' u _ (((mU _).1 ha).2 u) _ (((mU _).1 hb).2 u)]
  let K : Subgroup (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1))) := U ⊓ ⨅ u : R, ((χv u).ker.map (V u).subtype).comap (pG q u.1)
  have oK : IsOpen (K : Set (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)))) := by
    have e1 : (K : Set (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)))) = (W : Set _) ∩ (U1 q : Set _) ∩ (⋂ u : R, pG q u.1 ⁻¹' (V u : Set _)) ∩
        ⋂ u : R, pG q u.1 ⁻¹' ((χv u).ker.map (V u).subtype : Set _) := by
      ext g; simp [K, U, Subgroup.mem_iInf]
    rw [e1]
    exact ((oW.inter (U1_open q SA)).inter (isOpen_iInter_of_finite fun u => (oV u).preimage (spl q (spR u)).cp)).inter
      (isOpen_iInter_of_finite fun u => (oχ u).preimage (spl q (spR u)).cp)
  obtain ⟨y, rfl⟩ := (af.2.1 Φ).2 ⟨hl', K, oK, fun g hg x => by
    have h0 : χ g = 0 := Finset.sum_eq_zero fun u _ => by
      obtain ⟨a, ha, e⟩ := Subgroup.mem_iInf.1 hg.2 u
      rw [← e]
      show cst u (c u a) = 0
      rw [hc u a, MonoidHom.mem_ker.1 ha, toAdd_one, map_zero]
    rw [hr g hg.1 x, h0, ψ.map_zero_eq_one, one_smul]⟩
  refine EichlerShimuraIwahori.IwahoriEigensystemDecomposition.iwahori_eigensystem_decomposition q os hl lr im il idim af hM Sc hw' wS ι τ' e' (EichlerShimuraIwahori.IwahoriLevelVector.IwahoriLevelSet q S w p m₀)
    (fun v hv hc k hk => ⟨NonPolarizableAndCovers.IwahoriLevelComparison.mem_levI_of_mem_US q TS m₀ (jG_mem_US q Sc hv hc hk), fun u hu => pG_jG_eq_one_of_mem q Sc hv hc k u (hp u hu).2⟩)
    (fun k hk => ⟨NonPolarizableAndCovers.IwahoriLevelComparison.jG_mem_levI_of_mem_Iw q (fun x hx => by rw [Finset.mem_singleton.1 hx]; simpa using hw') m₀
      (Finset.mem_singleton_self w) hw' hk, fun u hu => pG_jG_eq_one_of_ne q hw' (fun e => wp (e ▸ hu)) (fun e => cwp (e ▸ hu)) k⟩)
    (fun g hg => ⟨NonPolarizableAndCovers.IwahoriLevelComparison.mem_levI_of_mem_US q TS m₀ (.inr hg), fun u hu => sph_one q hg (hp u hu).1⟩)
    U (fun g => ψ (χ g)) (fun g hg => ?_) _ (fun N hN z zN z0 hz => ?_) y hr
  · have g1 : ∀ u : R, pG q u.1 g = 1 := fun u => hg.2 u.1 (hR1 _ u.2)
    refine ⟨(mU g).2 ⟨⟨uW hg, hg.1.1.1⟩, fun u => by rw [g1 u]; exact one_mem _⟩, ?_⟩
    have h0 : χ g = 0 := Finset.sum_eq_zero fun u _ => by rw [g1 u, c1, map_zero]
    show ψ (χ g) = 1
    rw [h0, ψ.map_zero_eq_one]
  · have scR : ∀ u : R, ∃ ρ, IsSplitLocalComponent q M N u.1 ρ ∧ AutomorphicRepresentationsGL.SC ρ := fun u => by
      obtain ⟨ρ, a, v, v0, b⟩ := exists_local_eigenvector q (spR u) hM hN zN z0 (V u) (fun a => ψ (cst u (c u a))) fun a ha => by
        rw [hz _ (jU u a ha)]
        show ψ (χ (jG q (spR u) a)) • z = _
        rw [χj]
      refine ⟨ρ, a, sc u (ψ.compAddMonoidHom (cst u).toAddMonoidHom).toMonoidHom.toHomUnits (fun e => h1 ?_) ρ a.1
        ⟨v, v0, fun x => ?_⟩⟩
      · ext z
        obtain ⟨x, rfl⟩ := ZMod.ringHom_surjective (cst u) z
        simpa using congrArg Units.val (DFunLike.congr_fun e (Multiplicative.ofAdd x))
      · rw [b x x.2, hc]; rfl
    intro v hv
    rcases hR2 v hv with h | h
    · exact scR ⟨v, h⟩
    · obtain ⟨ρ, a, s⟩ := scR ⟨cP v, h⟩
      obtain ⟨ρ', a', b', -⟩ := lc E (n + 1) (StandardMatrixAlgebra E (n + 1)) (A0 E n) q n.succ_pos M N (cP v) ρ (spR ⟨_, h⟩) a
      have key : ∀ x, x = v → ∀ ρ₁ : Rp (GLv (Fin (n + 1)) x), IsSplitLocalComponent q M N x ρ₁ → AutomorphicRepresentationsGL.SC ρ₁ →
          ∃ ρ, IsSplitLocalComponent q M N v ρ ∧ AutomorphicRepresentationsGL.SC ρ := by
        rintro x rfl ρ₁ h₁ h₂; exact ⟨ρ₁, h₁, h₂⟩
      exact key _ (conjPlace_conjPlace_eq_self v) ρ' a' (b' s)
end EichlerShimuraIwahori.RefinedLevelExistence
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open NonPolarizableAndCovers (HasIwahoriEigenvector refinementEigenvalue fundamentalCoweight)
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori
def FsI2 : Prop := AllL fun k _ _ p _ ι => ∀ n (l l' : AlgebraicWeight₂ (A0 k n)) (D : DefiniteUnitaryForms₂ l) (D' : DefiniteUnitaryForms₂ l') Y (S : Finset (Pl k)) lam w₀ w ρ α,
  UnitaryLift.Unr k → (∀ u ∈ ovP k p, cP u ≠ u ∧ u ∈ S) → w₀ ∈ ovP k p → (∀ u ∈ S, cP u ∈ S) → w ∈ S → w ∉ ovP k p → cP w ≠ w →
  IsIrreducibleSubrepresentation D.M Y → IsSphericalAtInertPlaces D.q D.M Y → D.Off Y S lam → IsSplitLocalComponent D.q D.M Y w ρ → HasIwahoriEigenvector ρ α →
  ∃ (a : Ix (n + 1) S → Ol p) (u : ℕ → Ol p), IsEv ι lam a ∧ (∀ j ≤ n + 1, ι (u j) = refinementEigenvalue w α (fundamentalCoweight (n + 1) j)) ∧
    ∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (Y' : J → Submodule ℂ D'.M.Y) (lam' : J → Pl k → Multiset ℂ)
      (b : J → Ix (n + 1) S → Ol p) (α' : J → Fin (n + 1) → ℂ) (u' : J → ℕ → Ol p),
      (∀ j, IsIrreducibleSubrepresentation D'.M (Y' j) ∧ IsSphericalAtInertPlaces D'.q D'.M (Y' j) ∧ (∀ v ∈ ovP k p, ∃ ρ, IsSplitLocalComponent D'.q D'.M (Y' j) v ρ ∧ AutomorphicRepresentationsGL.SC ρ) ∧
        D'.Off (Y' j) S (lam' j) ∧ IsEv ι (lam' j) (b j) ∧ (∃ ρ', IsSplitLocalComponent D'.q D'.M (Y' j) w ρ' ∧ HasIwahoriEigenvector ρ' (α' j)) ∧
        ∀ i ≤ n + 1, ι (u' j i) = refinementEigenvalue w (α' j) (fundamentalCoweight (n + 1) i)) ∧
      ∀ Q : MvPolynomial (Ix (n + 1) S ⊕ Fin (n + 2)) (Ol p),
        (∀ j, MvPolynomial.eval (Sum.elim (b j) fun i : Fin (n + 2) => u' j i) Q = 0) →
        (p : Ol p) ^ m ∣ MvPolynomial.eval (Sum.elim a fun i : Fin (n + 2) => u i) Q
def FiniteSlopeIwahoriRefinedOfInputs : Prop := LocalInputs₃ → HeckePreservesSpherical → LocalTraceProperties → UnitarySpectralExpansion → SupercuspidalForcingCharacters → ConjugatePlaceComponent → NonPolarizableAndCovers.IwahoriOperatorsMultiply → NonPolarizableAndCovers.IwahoriRefinements → IwahoriFixedDimensionBound₂ → FsI2
end EichlerShimuraIwahori
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphyLiftingStatement (Ql Ol)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula UnitaryTraceFormula.MatrixAlgebraLatticeDatum OrbitalEulerProduct UnitaryTraceFormula.UnitaryOrbitalIntegral UnitaryBaseChange.CocompactLatticeForms UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.SmallMatrixCongruences EichlerShimuraIwahori.HeckeEigensystemMembers
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.FiniteSlopeIwahoriFamily
set_option maxHeartbeats 1600000 in
theorem finiteSlopeIwahoriRefinedOfInputs_holds : FiniteSlopeIwahoriRefinedOfInputs := by
  intro h0 hl lr _ car lc im il idim k _ _ p _ ι n l l' D D' Y S lam w₀ w ρ α _ hp hw₀ Sc wS wp cw hY sY off hρ hα
  have os := h0.2.2.1
  have SA : SoftAt (A0 k n) := h0.2.2.2.2.1 k (StandardMatrixAlgebra k (n + 1)) (n + 1) (A0 k n) n.succ_pos
  have hs : ∀ i a, (A0 k n).sg i a = 1 := fun _ _ => rfl
  have qq : D.q.e = D'.q.e := D.qe.trans D'.qe.symm
  unfold IsSphericalAtInertPlaces at sY
  unfold DefiniteUnitaryForms₂.Off IsSplitLocalComponent at off
  unfold IsSplitLocalComponent at hρ
  rw [qq] at sY off hρ
  set q := D'.q
  have cwp : cP w ∉ ovP k p := fun h => wp ((UnitarySimilitudeShimura.E.nat_mem_cPl w p).1 h)
  have ovc : ∀ u ∈ ovP k p, cP u ∈ ovP k p := fun u h => (UnitarySimilitudeShimura.E.nat_mem_cPl u p).2 h
  let R : Finset (Pl k) := S.filter fun u => u ∈ ovP k p ∧ WellOrderingRel u (cP u)
  have hR1 : ∀ u ∈ R, u ∈ ovP k p := fun u h => (Finset.mem_filter.1 h).2.1
  have hR2 : ∀ u ∈ ovP k p, u ∈ R ∨ cP u ∈ R := fun u hu => by
    rcases trichotomous_of WellOrderingRel u (cP u) with h | h | h
    · exact .inl (Finset.mem_filter.2 ⟨(hp u hu).2, hu, h⟩)
    · exact ((hp u hu).1 h.symm).elim
    · exact .inr (Finset.mem_filter.2 ⟨Sc _ (hp u hu).2, ovc u hu, by rwa [conjPlace_conjPlace_eq_self]⟩)
  have hR3 : ∀ u ∈ R, cP u ∉ R := fun u h h' => by
    have a := (Finset.mem_filter.1 h).2.2
    have b := (Finset.mem_filter.1 h').2.2
    rw [conjPlace_conjPlace_eq_self] at b
    exact asymm a b
  obtain ⟨u₁, u1R⟩ : ∃ u₁, u₁ ∈ R := (hR2 w₀ hw₀).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  have TS : ∀ x ∈ ({w} : Finset (Pl k)), x ∈ S ∧ cP x ≠ x ∧ cP x ∉ ({w} : Finset (Pl k)) := fun x hx => by
    rw [Finset.mem_singleton.1 hx]; exact ⟨wS, cw, by simpa using cw⟩
  obtain ⟨y, yY, y0, ⟨m₀, hm⟩, hU⟩ := EichlerShimuraIwahori.IwahoriLevelVector.exists_iwahori_eigenvector_sum_eq_smul q h0 hl lr im S {w} Sc TS D.M Y (fun _ => α) D.tr.1 hY sY
    (fun v a b => (off v a b).imp fun ρ h => ⟨h.1, h.2.1⟩)
    (fun v hv => by rw [Finset.mem_singleton.1 hv]; exact ⟨ρ, hρ, hα⟩)
  have TS' : ∀ x ∈ ({w} : Finset (Pl k)), x ∈ S ∧ cP x ≠ x := fun x hx => ⟨(TS x hx).1, (TS x hx).2.1⟩
  have hk := EichlerShimuraIwahori.IwahoriLevelVector.sphericalHecke_sum_eq_smul q os hl lr hY yY
    (fun x a ha => hm m₀ le_rfl _ (NonPolarizableAndCovers.IwahoriLevelComparison.mem_levI_of_mem_US q TS' m₀ (jG_mem_US q Sc x.1.2.1 x.1.2.2 ha))) off
  obtain ⟨τ, t1, t2, t3⟩ := tau ι l q D'.qe
  obtain ⟨τ', s1, s2, s3⟩ := tau ι l' q D'.qe
  have hc := (lat (A0 k n) n.succ_pos hs).cpt
  have fo := (D.af.2.1 _).1 ⟨y, rfl⟩
  have F0 : D.i y ≠ 0 := fun e => y0 (D.af.1 (e.trans (map_zero _).symm))
  have e' : τ'.comp rationalUnitaryInclusion = l'.ρ := MonoidHom.ext s1
  have : Nonempty (∀ i, Fin (l'.d i)) := ⟨fun i => Classical.choice (by
    obtain ⟨v, v0, -⟩ := (l'.hw i).2.2
    exact ⟨(Function.ne_iff.1 v0).choose⟩)⟩
  let t : Ix (n + 1) S ⊕ Fin (n + 2) → ℂ :=
    Sum.elim (fun x => ev x.1.1 (n + 1) x.2 (lam x.1.1)) fun j => NonPolarizableAndCovers.refinementEigenvalue w α (NonPolarizableAndCovers.fundamentalCoweight (n + 1) j)
  have triv : ∀ i, ∀ g ∈ SphericalAndIwahoriHeckeCosets q S w i, ∀ u ∈ ovP k p, pG q u g = 1 := by
    rintro (x | j) g hg u hu
    · exact pG_eq_one_of_mem_JJ q Sc x g hg u (hp u hu).2
    · exact NonPolarizableAndCovers.IwahoriTestVector.iwahoriReps_component_eq_one q hg (fun e => wp (e ▸ hu)) fun e => cwp (e ▸ hu)
  have ht : ∀ i, TT (SphericalAndIwahoriHeckeCosets q S w i) (D.i y) = t i • D.i y := by
    rintro (x | j)
    · rw [show SphericalAndIwahoriHeckeCosets q S w (.inl x) = HeckeCosetImages q S x from rfl, heckeSum_apply_automorphicForm D.af, (hk x).2, map_smul]; rfl
    · rw [show SphericalAndIwahoriHeckeCosets q S w (.inr j) = NonPolarizableAndCovers.JIw q w (NonPolarizableAndCovers.fundamentalCoweight (n + 1) j) from rfl, heckeSum_apply_automorphicForm D.af,
        hU w (Finset.mem_singleton_self w) _ (NonPolarizableAndCovers.HeckeMultiplicativity.antitone_fundamentalCoweight _ _), map_smul]; rfl
  obtain ⟨αc, a1, a2⟩ := EichlerShimuraIwahori.GeneralizedEigenspaceCore.coreG (ι := ι) hc t3 s3 (F := D.i y) (fun γ g => by rw [t1]; exact fo.1 γ g) F0
    (LocalHarmonicAnalysis.stab D.M.π y) (D.tr.1.1 y) (fun u hu g => by rw [← D.af.2.2, show D.M.π u y = y from hu])
    (EichlerShimuraIwahori.IwahoriLevelVector.IwahoriLevelSet q S w p m₀) (fun g hg => ⟨hm m₀ le_rfl g hg.1, t2 g hg.2, s2 g hg.2⟩) (SphericalAndIwahoriHeckeCosets q S w)
    (fun i g hg => ⟨t2 g (triv i g hg), s2 g (triv i g hg)⟩) t ht (IsIwahoriEigensystem q D'.M S (fun N => ∀ v ∈ ovP k p, ∃ ρ, IsSplitLocalComponent q D'.M N v ρ ∧ AutomorphicRepresentationsGL.SC ρ) w) (n + 1).factorial
    (Nat.factorial_pos _) (fun W oW uW k₀ => by
      simp only [e', s1]
      exact EichlerShimuraIwahori.RefinedLevelExistence.levR q os hl lr car lc im il idim SA hs (rat_inj q D'.qe) D'.af D'.tr.1 Sc ι hp cw wS wp R hR1 hR2
        hR3 u1R τ' e' m₀ W oW uW k₀)
  have eu : ∀ (c : Ix (n + 1) S ⊕ Fin (n + 2) → Ol p),
      (Sum.elim (fun x => c (.inl x)) fun i : Fin (n + 2) => (fun j : ℕ => if h : j < n + 2 then c (.inr ⟨j, h⟩) else 0) i) = c :=
    fun c => funext fun i => by
      cases i with
      | inl x => rfl
      | inr j => simp [dif_pos j.2]
  refine ⟨fun x => αc (.inl x), fun j => if h : j < n + 2 then αc (.inr ⟨j, h⟩) else 0,
    fun x => ⟨(hk x).1, a1 (.inl x)⟩, fun j hj => by simp only [dif_pos (Nat.lt_succ_of_le hj)]; exact a1 (.inr _), fun m => ?_⟩
  obtain ⟨J, _, Z, b, b1, b2⟩ := a2 m
  refine ⟨J, inferInstance, fun j => (Z j).1, fun j => (Z j).2.1, fun j x => b j (.inl x), fun j => (Z j).2.2,
    fun j i => if h : i < n + 2 then b j (.inr ⟨i, h⟩) else 0, fun j => ?_, fun Q hQ => ?_⟩
  · obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := b1 j
    exact ⟨p1, p2, p3, p4, p5, p6, fun i hi => by simp only [dif_pos (Nat.lt_succ_of_le hi)]; exact p7 ⟨i, _⟩⟩
  · have := b2 Q fun j => by rw [← eu (b j)]; exact hQ j
    rwa [← eu αc] at this
end EichlerShimuraIwahori.FiniteSlopeIwahoriFamily
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphyLiftingStatement (Ql Ol)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula UnitaryTraceFormula.MatrixAlgebraLatticeDatum OrbitalEulerProduct UnitaryTraceFormula.UnitaryOrbitalIntegral UnitaryBaseChange.CocompactLatticeForms UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.SmallMatrixCongruences EichlerShimuraIwahori.HeckeEigensystemMembers
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori
set_option maxHeartbeats 1600000 in
theorem fSI : IwahoriFixedDimensionBound₂ → IwahoriCongruenceImplication₂ := by
  intro idim h0 hl lr _ car im il k _ _ p _ ι n l l' D D' Y S lam w₀ w ρ α _ hp hw₀ Sc wS wp cw hY sY off hρ hα
  have os := h0.2.2.1
  have SA : SoftAt (A0 k n) := h0.2.2.2.2.1 k (StandardMatrixAlgebra k (n + 1)) (n + 1) (A0 k n) n.succ_pos
  have hs : ∀ i a, (A0 k n).sg i a = 1 := fun _ _ => rfl
  have qq : D.q.e = D'.q.e := D.qe.trans D'.qe.symm
  unfold IsSphericalAtInertPlaces at sY
  unfold DefiniteUnitaryForms₂.Off IsSplitLocalComponent at off
  unfold IsSplitLocalComponent at hρ
  rw [qq] at sY off hρ
  set q := D'.q
  have cwp : cP w ∉ ovP k p := fun h => wp ((UnitarySimilitudeShimura.E.nat_mem_cPl w p).1 h)
  have TS : ∀ x ∈ ({w} : Finset (Pl k)), x ∈ S ∧ cP x ≠ x ∧ cP x ∉ ({w} : Finset (Pl k)) := fun x hx => by
    rw [Finset.mem_singleton.1 hx]; exact ⟨wS, cw, by simpa using cw⟩
  obtain ⟨y, yY, y0, ⟨m₀, hm⟩, hU⟩ := EichlerShimuraIwahori.IwahoriLevelVector.exists_iwahori_eigenvector_sum_eq_smul q h0 hl lr im S {w} Sc TS D.M Y (fun _ => α) D.tr.1 hY sY
    (fun v a b => (off v a b).imp fun ρ h => ⟨h.1, h.2.1⟩)
    (fun v hv => by rw [Finset.mem_singleton.1 hv]; exact ⟨ρ, hρ, hα⟩)
  have TS' : ∀ x ∈ ({w} : Finset (Pl k)), x ∈ S ∧ cP x ≠ x := fun x hx => ⟨(TS x hx).1, (TS x hx).2.1⟩
  have hk := EichlerShimuraIwahori.IwahoriLevelVector.sphericalHecke_sum_eq_smul q os hl lr hY yY
    (fun x a ha => hm m₀ le_rfl _ (NonPolarizableAndCovers.IwahoriLevelComparison.mem_levI_of_mem_US q TS' m₀ (jG_mem_US q Sc x.1.2.1 x.1.2.2 ha))) off
  obtain ⟨τ, t1, t2, t3⟩ := tau ι l q D'.qe
  obtain ⟨τ', s1, s2, s3⟩ := tau ι l' q D'.qe
  have hc := (lat (A0 k n) n.succ_pos hs).cpt
  have fo := (D.af.2.1 _).1 ⟨y, rfl⟩
  have F0 : D.i y ≠ 0 := fun e => y0 (D.af.1 (e.trans (map_zero _).symm))
  have e' : τ'.comp rationalUnitaryInclusion = l'.ρ := MonoidHom.ext s1
  have : Nonempty (∀ i, Fin (l'.d i)) := ⟨fun i => Classical.choice (by
    obtain ⟨v, v0, -⟩ := (l'.hw i).2.2
    exact ⟨(Function.ne_iff.1 v0).choose⟩)⟩
  let t : Ix (n + 1) S ⊕ Fin (n + 2) → ℂ :=
    Sum.elim (fun x => ev x.1.1 (n + 1) x.2 (lam x.1.1)) fun j => NonPolarizableAndCovers.refinementEigenvalue w α (NonPolarizableAndCovers.fundamentalCoweight (n + 1) j)
  have triv : ∀ i, ∀ g ∈ SphericalAndIwahoriHeckeCosets q S w i, ∀ u ∈ ovP k p, pG q u g = 1 := by
    rintro (x | j) g hg u hu
    · exact pG_eq_one_of_mem_JJ q Sc x g hg u (hp u hu).2
    · exact NonPolarizableAndCovers.IwahoriTestVector.iwahoriReps_component_eq_one q hg (fun e => wp (e ▸ hu)) fun e => cwp (e ▸ hu)
  have ht : ∀ i, TT (SphericalAndIwahoriHeckeCosets q S w i) (D.i y) = t i • D.i y := by
    rintro (x | j)
    · rw [show SphericalAndIwahoriHeckeCosets q S w (.inl x) = HeckeCosetImages q S x from rfl, heckeSum_apply_automorphicForm D.af, (hk x).2, map_smul]; rfl
    · rw [show SphericalAndIwahoriHeckeCosets q S w (.inr j) = NonPolarizableAndCovers.JIw q w (NonPolarizableAndCovers.fundamentalCoweight (n + 1) j) from rfl, heckeSum_apply_automorphicForm D.af,
        hU w (Finset.mem_singleton_self w) _ (NonPolarizableAndCovers.HeckeMultiplicativity.antitone_fundamentalCoweight _ _), map_smul]; rfl
  obtain ⟨αc, a1, a2⟩ := EichlerShimuraIwahori.GeneralizedEigenspaceCore.coreG (ι := ι) hc t3 s3 (F := D.i y) (fun γ g => by rw [t1]; exact fo.1 γ g) F0
    (LocalHarmonicAnalysis.stab D.M.π y) (D.tr.1.1 y) (fun u hu g => by rw [← D.af.2.2, show D.M.π u y = y from hu])
    (EichlerShimuraIwahori.IwahoriLevelVector.IwahoriLevelSet q S w p m₀) (fun g hg => ⟨hm m₀ le_rfl g hg.1, t2 g hg.2, s2 g hg.2⟩) (SphericalAndIwahoriHeckeCosets q S w)
    (fun i g hg => ⟨t2 g (triv i g hg), s2 g (triv i g hg)⟩) t ht (IsIwahoriEigensystem q D'.M S (fun N => ∃ ρ, IsSplitLocalComponent q D'.M N w₀ ρ ∧ AutomorphicRepresentationsGL.SC ρ) w) (n + 1).factorial
    (Nat.factorial_pos _) (fun W oW uW k₀ => by
      simp only [e', s1]
      exact EichlerShimuraIwahori.IwahoriLevelCharacterExistence.levI q os hl lr car im il idim SA hs (rat_inj q D'.qe) D'.af D'.tr.1 Sc ι hp hw₀ cw wS wp τ' e'
        m₀ W oW uW k₀)
  have eu : ∀ (c : Ix (n + 1) S ⊕ Fin (n + 2) → Ol p),
      (Sum.elim (fun x => c (.inl x)) fun i : Fin (n + 2) => (fun j : ℕ => if h : j < n + 2 then c (.inr ⟨j, h⟩) else 0) i) = c :=
    fun c => funext fun i => by
      cases i with
      | inl x => rfl
      | inr j => simp [dif_pos j.2]
  refine ⟨fun x => αc (.inl x), fun j => if h : j < n + 2 then αc (.inr ⟨j, h⟩) else 0,
    fun x => ⟨(hk x).1, a1 (.inl x)⟩, fun j hj => by simp only [dif_pos (Nat.lt_succ_of_le hj)]; exact a1 (.inr _), fun m => ?_⟩
  obtain ⟨J, _, Z, b, b1, b2⟩ := a2 m
  refine ⟨J, inferInstance, fun j => (Z j).1, fun j => (Z j).2.1, fun j x => b j (.inl x), fun j => (Z j).2.2,
    fun j i => if h : i < n + 2 then b j (.inr ⟨i, h⟩) else 0, fun j => ?_, fun Q hQ => ?_⟩
  · obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := b1 j
    exact ⟨p1, p2, p3, p4, p5, p6, fun i hi => by simp only [dif_pos (Nat.lt_succ_of_le hi)]; exact p7 ⟨i, _⟩⟩
  · have := b2 Q fun j => by rw [← eu (b j)]; exact hQ j
    rwa [← eu αc] at this
theorem finiteSlopeIwahoriRefinedOfInputs_holds₂ : FiniteSlopeIwahoriRefinedOfInputs := EichlerShimuraIwahori.FiniteSlopeIwahoriFamily.finiteSlopeIwahoriRefinedOfInputs_holds
end EichlerShimuraIwahori
end
end
section
open scoped Matrix Classical NumberField
open AutomorphicComparison (Rp GLv)
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.RefinementMultisetUniqueness
open EichlerShimuraIwahori.IwahoriOperatorsJacquetModule EichlerShimuraIwahori.CuspidalSupportIwahoriEigenvector
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {w : IsDedekindDomain.HeightOneSpectrum (𝓞 E)} {N : ℕ}

theorem fix_of {ρ : Rp (GLv (Fin N) w)} {y : ρ.Y} (h : y ∈ UnitaryBaseChange.fx ρ (AutomorphicRepresentationsGL.Iw w N)) : ∀ k ∈ AutomorphicRepresentationsGL.Iw w N, ρ.π k y = y :=
  fun k hk => h ⟨k, hk⟩

theorem cuspidalSupport_of_hasIwahoriEigenvector {ρ : Rp (GLv (Fin N) w)} (g : ρ.Good) {α : Fin N → ℂ} (h : NonPolarizableAndCovers.HasIwahoriEigenvector ρ α) :
    ∃ ξ : Fin N → BaseChangeAndInduction.Chr (WeilDeligneTheory.ptV E w), LocalHarmonicAnalysis.LinkedSegments.supp (LocalHarmonicAnalysis.LinkedSegments.cl (x := WeilDeligneTheory.ptV E w) ρ) =
      Finset.univ.val.map (fun i => BaseChangeAndInduction.ch (ξ i)) ∧ ∀ i, (ξ i (SymplecticTransfer.unif w) : ℂ) = α i := by
  obtain ⟨hα, y, y0, hy, hev⟩ := h
  exact supp_ev ρ g hα y y0 (fix_of hy) fun j _ => hev _ (antitone_fundamentalCoweight₂ N j)

theorem refinementMultiset_eq_of_characters_eq {x : WeilDeligneTheory.Pt} {ϖ : x.Kˣ} {ξ ξ' : Fin N → BaseChangeAndInduction.Chr x} {α α' : Fin N → ℂ}
    (e : Finset.univ.val.map (fun i => BaseChangeAndInduction.ch (ξ i)) = Finset.univ.val.map (fun i => BaseChangeAndInduction.ch (ξ' i)))
    (h : ∀ i, (ξ i ϖ : ℂ) = α i) (h' : ∀ i, (ξ' i ϖ : ℂ) = α' i) : EichlerShimuraIwahori.ms α = EichlerShimuraIwahori.ms α' := by
  have e1 : (Finset.univ.val.map ξ).map BaseChangeAndInduction.ch = (Finset.univ.val.map ξ').map BaseChangeAndInduction.ch := by
    simpa only [Multiset.map_map, Function.comp_def] using e
  have e2 := congrArg (Multiset.map fun χ : BaseChangeAndInduction.Chr x => (χ ϖ : ℂ)) (Multiset.map_injective BaseChangeAndInduction.charClass_injective e1)
  simp only [Multiset.map_map, Function.comp_def, h, h'] at e2
  exact e2

theorem uniq {ρ : Rp (GLv (Fin N) w)} (g : ρ.Good) {α α' : Fin N → ℂ} (h : NonPolarizableAndCovers.HasIwahoriEigenvector ρ α) (h' : NonPolarizableAndCovers.HasIwahoriEigenvector ρ α') :
    EichlerShimuraIwahori.ms α' = EichlerShimuraIwahori.ms α := by
  obtain ⟨ξ, s, v⟩ := cuspidalSupport_of_hasIwahoriEigenvector g h
  obtain ⟨ξ', s', v'⟩ := cuspidalSupport_of_hasIwahoriEigenvector g h'
  exact refinementMultiset_eq_of_characters_eq (s'.symm.trans s) v' v

end EichlerShimuraIwahori.RefinementMultisetUniqueness
end
end
section
open scoped Matrix Classical NumberField
open AutomorphicComparison (Rp GLv)
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.RefinementConjugateUnitarity
open EichlerShimuraIwahori.IwahoriOperatorsJacquetModule EichlerShimuraIwahori.CuspidalSupportIwahoriEigenvector EichlerShimuraIwahori.RefinementMultisetUniqueness
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {w : IsDedekindDomain.HeightOneSpectrum (𝓞 E)} {N : ℕ}

theorem isDual_conj_of_isUnitarizableSmooth {ρ : Rp (GLv (Fin N) w)} (g : ρ.Good) (u : LocalHarmonicAnalysis.IsUnitarizableSmooth ρ.π) : AutomorphicRepresentationsGL.IsDual ρ (AutomorphicRepresentationsGL.Ex.cj ρ) :=
  let ⟨B, pd, _, iv⟩ := u
  ⟨(B.comp (AutomorphicRepresentationsGL.Ex.ofC _)).flip, fun z => let ⟨y, hy⟩ := @exists_ne _ g.2.1 0
    by
      have := pd y hy
      rw [show B y y = 0 from LinearMap.congr_fun (LinearMap.congr_fun z y) y] at this
      simp at this, fun h a b => iv h b a⟩

theorem supp_eq_map_of_dual {x : WeilDeligneTheory.Pt} {φ φ' : LocalHarmonicAnalysis.LinkedSegments.Cl x} (h : 0 < LocalHarmonicAnalysis.LinkedSegments.dm φ) (k : LocalHarmonicAnalysis.ClassTwistDual.IsDualClass₂ φ φ') :
    LocalHarmonicAnalysis.LinkedSegments.supp φ' = (LocalHarmonicAnalysis.LinkedSegments.supp φ).map LocalHarmonicAnalysis.ClassTwistDual.mirrorClass := by
  obtain ⟨M, c, q⟩ := LocalHarmonicAnalysis.LinkedSegments.cs h
  rw [q.sq.supp_eq_of_subquotient_supercuspidal c, (LocalHarmonicAnalysis.ClassTwistDual.EmbedsInProduct.du (LocalHarmonicAnalysis.ClassTwistDual.forall2_DU_map_thc c) k q).sq.supp_eq_of_subquotient_supercuspidal (LocalHarmonicAnalysis.ClassTwistDual.AllCuspidalClasses.th c), Multiset.map_coe]

theorem sum_halfSumPositiveRoots_mul_eq_ofReal (a : Fin N → ℤ) :
    ∑ i, AutomorphicRepresentationsGL.rhoB N i * ((a i : ℤ) : ℂ) = ((∑ i : Fin N, (((N : ℝ) - 1) / 2 - ((i : ℕ) : ℝ)) * (a i : ℝ) : ℝ) : ℂ) := by
  push_cast; simp [AutomorphicRepresentationsGL.rhoB]

theorem uev_conj_eq_conj_uev (α : Fin N → ℂ) (a : Fin N → ℤ) :
    NonPolarizableAndCovers.refinementEigenvalue w (fun i => starRingEnd ℂ (α i)) a = starRingEnd ℂ (NonPolarizableAndCovers.refinementEigenvalue w α a) := by
  rw [NonPolarizableAndCovers.refinementEigenvalue, NonPolarizableAndCovers.refinementEigenvalue, sum_halfSumPositiveRoots_mul_eq_ofReal, map_mul, map_prod, ← Complex.ofReal_cpow (SymplecticTransfer.residueCard_pos₃ w).le, Complex.conj_ofReal]
  simp [map_zpow₀]

theorem hk_cj_toC (ρ : Rp (GLv (Fin N) w)) (J : Subgroup (GLv (Fin N) w)) (t : GLv (Fin N) w) (y : ρ.Y) :
    UnitaryBaseChange.hk (AutomorphicRepresentationsGL.Ex.cj ρ) J t (AutomorphicRepresentationsGL.Ex.toC ρ.Y y) = AutomorphicRepresentationsGL.Ex.toC ρ.Y (UnitaryBaseChange.hk ρ J t y) := rfl

theorem unit {ρ : Rp (GLv (Fin N) w)} (hN : 0 < N) (g : ρ.Good) {α : Fin N → ℂ} (h : NonPolarizableAndCovers.HasIwahoriEigenvector ρ α)
    (u : LocalHarmonicAnalysis.IsUnitarizableSmooth ρ.π) : (EichlerShimuraIwahori.ms α).map (starRingEnd ℂ) = (EichlerShimuraIwahori.ms α).map (·⁻¹) := by
  obtain ⟨ξ, s, v⟩ := cuspidalSupport_of_hasIwahoriEigenvector g h
  obtain ⟨hα, y, y0, hy, hev⟩ := h
  have g' : (AutomorphicRepresentationsGL.Ex.cj ρ).Good := (AutomorphicRepresentationsGL.Ex.isComplexConjugateRep_conj ρ).good g
  have hc : ∀ i, (fun i => starRingEnd ℂ (α i)) i ≠ 0 := fun i => (map_ne_zero _).2 (hα i)
  obtain ⟨ξ', s', v'⟩ := supp_ev (α := fun i => starRingEnd ℂ (α i)) (AutomorphicRepresentationsGL.Ex.cj ρ) g' hc (AutomorphicRepresentationsGL.Ex.toC ρ.Y y) y0
    (fun k hk => congrArg (AutomorphicRepresentationsGL.Ex.toC ρ.Y) (fix_of hy k hk))
    (fun j _ => (hk_cj_toC ρ _ _ y).trans (by rw [hev _ (antitone_fundamentalCoweight₂ N j), map_smulₛₗ, uev_conj_eq_conj_uev]; rfl))
  have d := LocalHarmonicAnalysis.ClassTwistDual.isDualClass_of_isDual (x := WeilDeligneTheory.ptV E w) g g' (isDual_conj_of_isUnitarizableSmooth g u)
  have h0 : 0 < LocalHarmonicAnalysis.LinkedSegments.dm (LocalHarmonicAnalysis.LinkedSegments.cl (x := WeilDeligneTheory.ptV E w) ρ) := by
    have := LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card (x := WeilDeligneTheory.ptV E w) g; simp only [Fintype.card_fin] at this; omega
  have e := supp_eq_map_of_dual h0 d
  rw [s, s', Multiset.map_map] at e
  simp only [Function.comp_def, BaseChangeAndInduction.classDual_character] at e
  have := refinementMultiset_eq_of_characters_eq (ϖ := SymplecticTransfer.unif w) e v' (α' := fun i => (α i)⁻¹) (fun i => (Units.val_inv_eq_inv_val (ξ i (SymplecticTransfer.unif w))).trans (congrArg Inv.inv (v i)))
  simpa [EichlerShimuraIwahori.ms, Multiset.map_map, Function.comp_def] using this

end EichlerShimuraIwahori.RefinementConjugateUnitarity
end
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement MvPolynomial Filter Topology
noncomputable section
namespace EichlerShimuraIwahori.AdicLimitRelations
variable {l : ℕ} [Fact l.Prime] {N : ℕ}

theorem norm_l_lt : ‖(l : Ql l)‖ < 1 := by
  have e : (l : Ql l) = ((l : ℚ_[l]) : Ql l) := by simp
  rw [e, PadicAlgCl.norm_extends, Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt)

theorem eq_zero_of_le {x : Ol l} (h : ∀ m : ℕ, ‖(x : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ m) : x = 0 := by
  have hlt : ‖(l : Ql l)‖ < 1 := norm_l_lt
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hlt
  have h0 : ‖(x : Ql l)‖ ≤ 0 := ge_of_tendsto' t h
  have : (x : Ql l) = 0 := norm_le_zero_iff.1 h0
  exact Subtype.ext this

theorem relAll {k : Fld} (r : Rep N (Ol l)) (a : ℕ → Ol l) (hr : IsRep (Gal k) r)
    (Mem : Rep N (Ol l) → (ℕ → Ol l) → Prop)
    (h : ∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (ρ : J → Rep N (Ol l)) (b : J → ℕ → Ol l) (D : Set G),
      D ⊆ Gal k ∧ (Gal k : Set G) ⊆ closure D ∧ (∀ j, IsRep (Gal k) (ρ j) ∧ Mem (ρ j) (b j)) ∧
      ∀ Q : MvPolynomial (D ⊕ ℕ) (Ol l), (∀ j, eval (Sum.elim (fun g : D => (ρ j g).val.trace) (b j)) Q = 0) →
        (l : Ol l) ^ m ∣ eval (Sum.elim (fun g : D => (r g).val.trace) a) Q)
    (Q : MvPolynomial (Gal k ⊕ ℕ) (Ol l))
    (hQ : ∀ ρ b, IsRep (Gal k) ρ → Mem ρ b → eval (Sum.elim (fun g : Gal k => (ρ g).val.trace) b) Q = 0) :
    eval (Sum.elim (fun g : Gal k => (r g).val.trace) a) Q = 0 := by
  refine eq_zero_of_le fun m => ?_
  obtain ⟨J, _, ρ, b, D, hD, hcl, hρ, h'⟩ := h m
  obtain ⟨ε, ε0, hε⟩ := EichlerShimuraIwahori.TraceRelationDenseExtension.approximate_trace_relation_extra_variables hD hcl (fun j => (hρ j).1) hr h'
  exact hε Q fun j => by
    have := hQ _ _ (hρ j).1 (hρ j).2
    erw [this]; simpa using ε0

end EichlerShimuraIwahori.AdicLimitRelations
end
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement MvPolynomial
noncomputable section
namespace EichlerShimuraIwahori.NilpotentOfTraceZero
variable {l : ℕ} [Fact l.Prime] {N : ℕ}

theorem hom_one {H : Subgroup G} {ρ : Rep N (Ol l)} (h : IsHom H ρ) : ρ 1 = 1 := by
  have e := h 1 H.one_mem 1 H.one_mem
  rw [one_mul] at e
  exact (mul_eq_left.1 e.symm)

theorem hom_pow {H : Subgroup G} {ρ : Rep N (Ol l)} (h : IsHom H ρ) {g : G} (hg : g ∈ H) :
    ∀ i : ℕ, ρ (g ^ i) = ρ g ^ i
  | 0 => by simp [hom_one h]
  | i + 1 => by rw [pow_succ, h _ (H.pow_mem hg i) _ hg, hom_pow h hg i, pow_succ]

def trPoly {H : Subgroup G} (g : H) (P : Polynomial (MvPolynomial ℕ (Ol l))) : MvPolynomial (H ⊕ ℕ) (Ol l) :=
  P.sum fun i c => rename Sum.inr c * X (Sum.inl (g ^ i))

theorem eval_trPoly_eq_trace_aeval {H : Subgroup G} {ρ : Rep N (Ol l)} (h : IsHom H ρ) (b : ℕ → Ol l) (g : H)
    (P : Polynomial (MvPolynomial ℕ (Ol l))) :
    eval (Sum.elim (fun x : H => (ρ x).val.trace) b) (trPoly g P) =
      (Polynomial.aeval (ρ g).val (P.map (eval b))).trace := by
  simp only [trPoly, Polynomial.sum_def, map_sum, map_mul, eval_rename, eval_X, Sum.elim_comp_inr, Sum.elim_inl]
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RingHom.comp_apply, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.trace_smul,
    smul_eq_mul, SubgroupClass.coe_pow, hom_pow h g.2, Units.val_pow_eq_pow_val]

theorem trace_eq_zero {A : Matrix (Fin N) (Fin N) (Ol l)} (h : IsNilpotent A) : A.trace = 0 :=
  isNilpotent_iff_eq_zero.1 (Matrix.isNilpotent_trace_of_isNilpotent h)

theorem nilpTr {A : Matrix (Fin N) (Fin N) (Ol l)} (h : ∀ k : ℕ, 0 < k → (A ^ k).trace = 0) : IsNilpotent A := by
  let f := (algebraMap (Ol l) (Ql l)).mapMatrix (m := Fin N)
  have hf : Function.Injective f := fun x y e => by
    ext i j
    have := congrFun (congrFun e i) j
    exact this
  obtain ⟨n, hn⟩ := AutomorphyLifting.Q.CartanCriterionCasimir.nilp_of_trace_pow (f A) fun k hk => by
    rw [← map_pow]
    change ((A ^ k).map (algebraMap (Ol l) (Ql l))).trace = 0
    change ∑ i, algebraMap (Ol l) (Ql l) ((A ^ k) i i) = 0
    rw [← map_sum]
    change algebraMap (Ol l) (Ql l) (A ^ k).trace = 0
    rw [h k hk, map_zero]
  exact ⟨n, hf (by rw [map_pow, hn, map_zero])⟩

end EichlerShimuraIwahori.NilpotentOfTraceZero
end
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement MvPolynomial
noncomputable section
namespace EichlerShimuraIwahori.AdicLimitPolynomial

theorem limP : EichlerShimuraIwahori.TracePolynomialIdentityLimit := by
  intro l _ N k _ r a hr Mem h
  have c1 := EichlerShimuraIwahori.AdicLimitRelations.relAll r a hr Mem h
  refine ⟨c1, fun g hg F hF => EichlerShimuraIwahori.NilpotentOfTraceZero.nilpTr fun n hn => ?_⟩
  have e : ∀ (x : Rep N (Ol l)) (bx : ℕ → Ol l), IsRep (Gal k) x →
      (Polynomial.aeval (x g).val (F.map (eval bx)) ^ n).trace =
        eval (Sum.elim (fun y : Gal k => (x y).val.trace) bx) (EichlerShimuraIwahori.NilpotentOfTraceZero.trPoly ⟨g, hg⟩ (F ^ n)) := by
    intro x bx hx
    rw [EichlerShimuraIwahori.NilpotentOfTraceZero.eval_trPoly_eq_trace_aeval hx.1, Polynomial.map_pow, map_pow]
  rw [e r a hr]
  refine c1 _ fun ρ b hρ hm => ?_
  rw [← e ρ b hρ]
  obtain ⟨q, hq⟩ := hF ρ b hρ hm
  refine EichlerShimuraIwahori.NilpotentOfTraceZero.trace_eq_zero ⟨q, ?_⟩
  rw [← pow_mul, mul_comm, pow_mul, hq, zero_pow hn.ne']

end EichlerShimuraIwahori.AdicLimitPolynomial
end
end
section
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open NonPolarizableAndCovers (HasIwahoriEigenvector refinementEigenvalue fundamentalCoweight)
open scoped Classical
noncomputable section
namespace EichlerShimuraIwahori.IwahoriEigenvalueRecursion

theorem hasIwahoriEigenvector_of_iso {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} {ρ ρ' : Rp (GLv (Fin N) w)}
    (e : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') {α : Fin N → ℂ} (hα : HasIwahoriEigenvector ρ α) : HasIwahoriEigenvector ρ' α := by
  obtain ⟨e, he⟩ := e
  obtain ⟨α0, y, y0, ym, hy⟩ := hα
  have fix : ∀ k ∈ AutomorphicRepresentationsGL.Iw w N, ρ.π k y = y := fun k hk => ym ⟨k, hk⟩
  have fix' : ∀ k ∈ AutomorphicRepresentationsGL.Iw w N, ρ'.π k (e y) = e y := fun k hk => (he k y).symm.trans (congrArg e (fix k hk))
  refine ⟨α0, e y, e.map_ne_zero_iff.2 y0, fun k => fix' k.1 k.2, fun a ha => ?_⟩
  have hf := UnitaryBaseChange.InertHeckeOperators.doubleCoset_cosets_finite SimpleTraceFormula.Iw.I_open SimpleTraceFormula.Iw.I_cpt (SymplecticTransfer.tμ N w a)
  have R := UnitaryTraceFormula.LocalRepresentationTraces.isReps_doubleCoset_out _ _ hf
  rw [UnitaryTraceFormula.LocalRepresentationTraces.heckeOperator_eq_sum_reps ρ' _ _ hf R fix', Finset.sum_congr rfl fun x _ => (he x y).symm, ← map_sum,
    ← UnitaryTraceFormula.LocalRepresentationTraces.heckeOperator_eq_sum_reps ρ _ _ hf R fix, hy a ha, map_smul]

theorem fundamentalCoweight_succ_of_lt (N i : ℕ) (hi : i < N) (j : Fin N) :
    fundamentalCoweight N (i + 1) j = fundamentalCoweight N i j + if j = ⟨i, hi⟩ then 1 else 0 := by
  simp only [fundamentalCoweight, Fin.ext_iff]
  split_ifs <;> omega

theorem uEigenvalue_succ_mul_residueCard_pow {E : Type} [Field E] [NumberField E] (w : Pl E) {N : ℕ} (α : Fin N → ℂ) (hα : ∀ i, α i ≠ 0)
    (i : ℕ) (hi : i < N) :
    refinementEigenvalue w α (fundamentalCoweight N (i + 1)) * (SymplecticTransfer.qv w : ℂ) ^ i =
      (SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * α ⟨i, hi⟩ * refinementEigenvalue w α (fundamentalCoweight N i) := by
  have hq : (SymplecticTransfer.qv w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SymplecticTransfer.residueCard_ne_zero₄ w)
  have hs : (∑ j, AutomorphicRepresentationsGL.rhoB N j * ((fundamentalCoweight N (i + 1) j : ℤ) : ℂ)) =
      (∑ j, AutomorphicRepresentationsGL.rhoB N j * ((fundamentalCoweight N i j : ℤ) : ℂ)) + AutomorphicRepresentationsGL.rhoB N ⟨i, hi⟩ := by
    have t : (∑ j : Fin N, if j = ⟨i, hi⟩ then AutomorphicRepresentationsGL.rhoB N j else 0) = AutomorphicRepresentationsGL.rhoB N ⟨i, hi⟩ := by simp
    rw [Finset.sum_congr rfl fun j _ => by rw [fundamentalCoweight_succ_of_lt N i hi j], ← t, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [mul_add]
  have hp : (∏ j, α j ^ fundamentalCoweight N (i + 1) j) = (∏ j, α j ^ fundamentalCoweight N i j) * α ⟨i, hi⟩ := by
    have t : (∏ j : Fin N, if j = ⟨i, hi⟩ then α j else 1) = α ⟨i, hi⟩ := by simp
    rw [← t, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [fundamentalCoweight_succ_of_lt N i hi j, zpow_add₀ (hα j)]
    split_ifs <;> simp
  have key : (SymplecticTransfer.qv w : ℂ) ^ AutomorphicRepresentationsGL.rhoB N ⟨i, hi⟩ * (SymplecticTransfer.qv w : ℂ) ^ i = (SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) := by
    rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hq]
    simp [AutomorphicRepresentationsGL.rhoB]
  unfold refinementEigenvalue
  rw [hs, hp, Complex.cpow_add _ _ hq]
  linear_combination ((SymplecticTransfer.qv w : ℂ) ^ (∑ j, AutomorphicRepresentationsGL.rhoB N j * ((fundamentalCoweight N i j : ℤ) : ℂ)) * (∏ j, α j ^ fundamentalCoweight N i j) *
    α ⟨i, hi⟩) * key

end EichlerShimuraIwahori.IwahoriEigenvalueRecursion
end
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open Polynomial
open AdelicSymplecticBasics (Pl Fv)
open NonPolarizableAndCovers (HasIwahoriEigenvector refinementEigenvalue fundamentalCoweight)
noncomputable section
namespace EichlerShimuraIwahori.IwahoriPolynomialFrobeniusNilpotent
variable {p : ℕ} [Fact p.Prime] {N : ℕ}

def iwahoriHeckePolynomial (R : Type) [CommRing R] (N q : ℕ) : Polynomial (MvPolynomial ℕ R) :=
  ∏ i ∈ Finset.range N, (C (MvPolynomial.X i) * X - C ((q : MvPolynomial ℕ R) ^ i * MvPolynomial.X (i + 1)))

theorem map_iwahoriHeckePolynomial {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (q : ℕ) (u : ℕ → R) :
    ((iwahoriHeckePolynomial R N q).map (MvPolynomial.eval u)).map f =
      ∏ i ∈ Finset.range N, (C (f (u i)) * X - C ((q : S) ^ i * f (u (i + 1)))) := by
  simp [iwahoriHeckePolynomial, Polynomial.map_prod]

theorem prod_eq {k : Fld} [NumberField k] (w : Pl k) (α : Fin N → ℂ) (hα : ∀ i, α i ≠ 0)
    (U : ℕ → ℂ) (hU : ∀ i ≤ N, U i = refinementEigenvalue w α (fundamentalCoweight N i)) :
    ∏ i ∈ Finset.range N, (C (U i) * X - C ((Ideal.absNorm w.asIdeal : ℂ) ^ i * U (i + 1))) =
      C (∏ i : Fin N, U i) * UnitaryTraceFormula.NormalizedHeckePolynomial N w (EichlerShimuraIwahori.ms α) := by
  have hq : (SymplecticTransfer.qv w : ℂ) = (Ideal.absNorm w.asIdeal : ℂ) := by simp [SymplecticTransfer.qv]
  rw [Finset.prod_range (fun i => C (U i) * X - C ((Ideal.absNorm w.asIdeal : ℂ) ^ i * U (i + 1)))]
  have hH : UnitaryTraceFormula.NormalizedHeckePolynomial N w (EichlerShimuraIwahori.ms α) = ∏ i : Fin N, (X - C ((SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * α i)) := by
    unfold UnitaryTraceFormula.NormalizedHeckePolynomial EichlerShimuraIwahori.ms; rw [Multiset.map_map]; rfl
  rw [hH, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have e := EichlerShimuraIwahori.IwahoriEigenvalueRecursion.uEigenvalue_succ_mul_residueCard_pow w α hα i i.2
  rw [← hU _ i.2, ← hU _ i.2.le, hq] at e
  rw [mul_sub, ← C_mul, show (Ideal.absNorm w.asIdeal : ℂ) ^ (i : ℕ) * U (i + 1) =
    U i * ((Ideal.absNorm w.asIdeal : ℂ) ^ (((N : ℂ) - 1) / 2) * α i) by linear_combination e, hq]

theorem aeval_map (A : Matrix (Fin N) (Fin N) (Ol p)) (P : Polynomial (Ol p)) :
    (algebraMap (Ol p) (Ql p)).mapMatrix (aeval A P) =
      aeval ((algebraMap (Ol p) (Ql p)).mapMatrix A) (P.map (algebraMap (Ol p) (Ql p))) := by
  rw [Polynomial.aeval_map_algebraMap]
  exact (Polynomial.aeval_algHom_apply (AlgHom.mapMatrix (Algebra.ofId (Ol p) (Ql p))) A P).symm

theorem nilp_map (A : Matrix (Fin N) (Fin N) (Ol p)) :
    IsNilpotent ((algebraMap (Ol p) (Ql p)).mapMatrix A) ↔ IsNilpotent A := by
  have hf : Function.Injective ((algebraMap (Ol p) (Ql p)).mapMatrix (m := Fin N)) := fun x y e => by
    ext i j
    exact congrFun (congrFun e i) j
  refine ⟨fun ⟨n, hn⟩ => ⟨n, hf (by rw [map_pow, hn, map_zero])⟩, fun h => h.map _⟩

theorem nilp_smul {c : Ql p} (hc : c ≠ 0) (M : Matrix (Fin N) (Fin N) (Ql p)) :
    IsNilpotent (c • M) ↔ IsNilpotent M := by
  refine ⟨fun ⟨n, hn⟩ => ⟨n, ?_⟩, fun ⟨n, hn⟩ => ⟨n, by rw [_root_.smul_pow, hn, smul_zero]⟩⟩
  rw [_root_.smul_pow] at hn
  exact (smul_eq_zero.1 hn).resolve_left (pow_ne_zero _ hc)

theorem uEigenvalue_ne_zero₂ {k : Fld} [NumberField k] (w : Pl k) (α : Fin N → ℂ) (hα : ∀ i, α i ≠ 0) (a : Fin N → ℤ) :
    refinementEigenvalue w α a ≠ 0 :=
  mul_ne_zero (by rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (SymplecticTransfer.residueCard_ne_zero₄ w))]; exact Complex.exp_ne_zero _)
    (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hα i))

theorem nilp_frob (ι : Ql p ≃+* ℂ) {k : Fld} [NumberField k] (w : Pl k) (α : Fin N → ℂ) (hα : ∀ i, α i ≠ 0)
    (u : ℕ → Ol p) (hu : ∀ i ≤ N, ι (u i) = refinementEigenvalue w α (fundamentalCoweight N i)) (A : Matrix (Fin N) (Fin N) (Ol p)) :
    IsNilpotent (aeval ((algebraMap (Ol p) (Ql p)).mapMatrix A) ((UnitaryTraceFormula.NormalizedHeckePolynomial N w (EichlerShimuraIwahori.ms α)).map ι.symm.toRingHom)) ↔
      IsNilpotent (aeval A ((iwahoriHeckePolynomial (Ol p) N (Ideal.absNorm w.asIdeal)).map (MvPolynomial.eval u))) := by
  set c : ℂ := ∏ i : Fin N, ι (u i)
  have c0 : ι.symm c ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ ι.symm.injective]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by rw [hu _ i.2.le]; exact uEigenvalue_ne_zero₂ w α hα _
  have hP : ((iwahoriHeckePolynomial (Ol p) N (Ideal.absNorm w.asIdeal)).map (MvPolynomial.eval u)).map (algebraMap (Ol p) (Ql p)) =
      C (ι.symm c) * (UnitaryTraceFormula.NormalizedHeckePolynomial N w (EichlerShimuraIwahori.ms α)).map ι.symm.toRingHom := by
    refine Polynomial.map_injective ι.toRingHom ι.injective ?_
    have hid : ι.toRingHom.comp ι.symm.toRingHom = RingHom.id ℂ := by ext; simp
    rw [Polynomial.map_map, map_iwahoriHeckePolynomial, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map, hid,
      Polynomial.map_id, show ι.toRingHom (ι.symm c) = c by simp]
    exact prod_eq w α hα (fun i => ι (u i)) hu
  rw [← nilp_map, aeval_map, hP, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    nilp_smul c0]

end EichlerShimuraIwahori.IwahoriPolynomialFrobeniusNilpotent
end
end
