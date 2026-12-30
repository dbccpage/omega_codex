import Gln.Reciprocity.RegularWeight.Families.ClassicalModules.FibreVanishing
import Gln.Reciprocity.RegularWeight.LinearAlgebra.LUDecomposition.Integrality
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Defs
import Gln.Reciprocity.RegularWeight.Families.Classicality.StrictMapsAndIsogenies
import Gln.Reciprocity.RegularWeight.Families.CoefficientRings.SemilinearMaps
import Gln.Reciprocity.RegularWeight.Families.CoefficientBaseChange.LimitCohomologyAdditive
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.Devissage
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.CoefficientBaseChange
import Gln.Reciprocity.RegularWeight.Families.Classicality.ChangeOfCoefficients
import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.Statement
import Gln.Reciprocity.RegularWeight.Families.CoefficientBaseChange.FinitenessNakayama
import Gln.Reciprocity.RegularWeight.Families.CoefficientBaseChange.TransportLemmas
import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.VariableIdeals
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CohomologyVanishing.IntegersDiscreteValuation
import Gln.Reciprocity.RegularWeight.Statements.ChangeOfWeight.PatchedFunctorExistence
import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GeneralLinearStatements
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.LocalFamily
import Gln.Reciprocity.RegularWeight.Families.MonomialModules.RegularSequenceOfPoint
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.RegularSequences
import Gln.Reciprocity.RegularWeight.PadicGroups.Iwahori.LocalDatum
section

noncomputable section

open Matrix ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.LoFn ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LoCm

namespace NonPolarizableAndCovers.GenericUnitriangularPolynomial

section gen
variable {m : ℕ} {J : Type} [Fintype J] [DecidableEq J] (w : J → Fin m → ℕ) {K : Type} [CommRing K]

def genericUnitriangular (j : J) : Matrix (Fin m) (Fin m) (MvPolynomial (J × _root_.ChangeOfWeight.UnipotentCoordinates.PositiveRoot m) K) :=
  UnitriangularOfCoords fun q => _root_.MvPolynomial.X (j, q)

def genPoly (a : (∀ j, _root_.ChangeOfWeight.MinorMonomialLattice.Mono (w j)) → K) : MvPolynomial (J × _root_.ChangeOfWeight.UnipotentCoordinates.PositiveRoot m) K :=
  ∑ C : (∀ j, _root_.ChangeOfWeight.MinorMonomialLattice.Mono (w j)), _root_.MvPolynomial.C (a C) * ∏ j, _root_.ChangeOfWeight.MinorMonomialLattice.minorMonomial (w j) (C j) (_root_.NonPolarizableAndCovers.GenericUnitriangularPolynomial.genericUnitriangular (K := K) j)

theorem mapMatrix_unitriangularOfCoords {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (y : _root_.ChangeOfWeight.UnipotentCoordinates.PositiveRoot m → R) :
    f.mapMatrix (UnitriangularOfCoords y) = UnitriangularOfCoords (fun q => f (y q)) := by
  ext i j
  simp only [RingHom.mapMatrix_apply, map_apply, UnitriangularOfCoords, of_apply]
  split_ifs <;> simp

theorem ringHom_genPoly {R : Type} [CommRing R] (f : MvPolynomial (J × _root_.ChangeOfWeight.UnipotentCoordinates.PositiveRoot m) K →+* R) (a : (∀ j, _root_.ChangeOfWeight.MinorMonomialLattice.Mono (w j)) → K) :
    f (genPoly w a) = ∑ C, f (_root_.MvPolynomial.C (a C)) *
      ∏ j, _root_.ChangeOfWeight.MinorMonomialLattice.minorMonomial (w j) (C j) (UnitriangularOfCoords fun q => f (_root_.MvPolynomial.X (j, q))) := by
  simp only [genPoly, _root_.map_sum, map_mul, map_prod, ← minorMonomial_mapMatrix₂, _root_.NonPolarizableAndCovers.GenericUnitriangularPolynomial.genericUnitriangular, _root_.NonPolarizableAndCovers.GenericUnitriangularPolynomial.mapMatrix_unitriangularOfCoords]

theorem eval_genPoly (a : (∀ j, _root_.ChangeOfWeight.MinorMonomialLattice.Mono (w j)) → K) (y : J × _root_.ChangeOfWeight.UnipotentCoordinates.PositiveRoot m → K) :
    MvPolynomial.eval y (genPoly w a) = ∑ C, a C * ∏ j, _root_.ChangeOfWeight.MinorMonomialLattice.minorMonomial (w j) (C j) (UnitriangularOfCoords fun q => y (j, q)) := by
  rw [ringHom_genPoly]; simp

theorem map_genPoly₂ {K' : Type} [CommRing K'] (f : K →+* K') (a : (∀ j, _root_.ChangeOfWeight.MinorMonomialLattice.Mono (w j)) → K) :
    _root_.MvPolynomial.map f (genPoly w a) = genPoly w (fun C => f (a C)) := by
  rw [ringHom_genPoly]; simp [genPoly, _root_.NonPolarizableAndCovers.GenericUnitriangularPolynomial.genericUnitriangular]

theorem genPoly_sum_mul {ι : Type} (t : Finset ι) (c : ι → K) (β : ι → (∀ j, _root_.ChangeOfWeight.MinorMonomialLattice.Mono (w j)) → K) :
    genPoly w (fun C => ∑ i ∈ t, c i * β i C) = ∑ i ∈ t, c i • genPoly w (β i) := by
  simp only [genPoly, Finset.smul_sum, MvPolynomial.smul_eq_C_mul, _root_.map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine _root_.Finset.sum_congr _root_.rfl fun C _ => _root_.Finset.sum_congr _root_.rfl fun i _ => ?_
  ring

theorem apply_cast_mono {β : Type*} (G : ∀ a : Fin m → ℕ, _root_.ChangeOfWeight.MinorMonomialLattice.Mono a → β) {a a' : Fin m → ℕ} (h : a = a') (c : _root_.ChangeOfWeight.MinorMonomialLattice.Mono a) :
    G a' (cast (congrArg _root_.ChangeOfWeight.MinorMonomialLattice.Mono h) c) = G a c := by
  subst h; rfl

theorem castM2 {β : Type*} (G : ∀ a : Fin m → ℕ, _root_.ChangeOfWeight.MinorMonomialLattice.Mono a → _root_.ChangeOfWeight.MinorMonomialLattice.Mono a → β) {a a' : Fin m → ℕ} (h : a = a')
    (c d : _root_.ChangeOfWeight.MinorMonomialLattice.Mono a) : G a' (cast (congrArg _root_.ChangeOfWeight.MinorMonomialLattice.Mono h) c) (cast (congrArg _root_.ChangeOfWeight.MinorMonomialLattice.Mono h) d) = G a c d := by
  subst h; rfl

variable {J' : Type} [Fintype J'] [DecidableEq J'] (w' : J' → Fin m → ℕ) (eJ : J ≃ J')
  (weightMult_transport_eq : ∀ j, w' (eJ j) = w j)

def monoEq : (∀ j, _root_.ChangeOfWeight.MinorMonomialLattice.Mono (w j)) ≃ (∀ j', _root_.ChangeOfWeight.MinorMonomialLattice.Mono (w' j')) :=
  (Equiv.piCongrRight fun j => Equiv.cast (congrArg _root_.ChangeOfWeight.MinorMonomialLattice.Mono (weightMult_transport_eq j).symm)).trans
    (Equiv.piCongrLeft (fun j' => _root_.ChangeOfWeight.MinorMonomialLattice.Mono (w' j')) eJ)

theorem monoEq_apply (C : ∀ j, _root_.ChangeOfWeight.MinorMonomialLattice.Mono (w j)) (j : J) :
    monoEq w w' eJ weightMult_transport_eq C (eJ j) = cast (congrArg _root_.ChangeOfWeight.MinorMonomialLattice.Mono (weightMult_transport_eq j).symm) (C j) := by
  simp [monoEq, Equiv.piCongrLeft_apply_apply]

theorem rename_genPoly (a : (∀ j, _root_.ChangeOfWeight.MinorMonomialLattice.Mono (w j)) → K) :
    MvPolynomial.rename (_root_.Prod.map eJ _root_.id) (genPoly w a) = genPoly w' (fun C' => a ((monoEq w w' eJ weightMult_transport_eq).symm C')) := by
  have h1 := ringHom_genPoly w (MvPolynomial.rename (R := K) (_root_.Prod.map eJ _root_.id)).toRingHom a
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_C, MvPolynomial.rename_X,
    Prod.map_apply, id_eq] at h1
  rw [h1, genPoly, ← (monoEq w w' eJ weightMult_transport_eq).sum_comp]
  refine _root_.Finset.sum_congr _root_.rfl fun C _ => ?_
  simp only [Equiv.symm_apply_apply]
  congr 1
  rw [← eJ.prod_comp]
  refine _root_.Finset.prod_congr _root_.rfl fun j _ => ?_
  rw [monoEq_apply]
  exact (apply_cast_mono (fun a c => _root_.ChangeOfWeight.MinorMonomialLattice.minorMonomial a c (_root_.NonPolarizableAndCovers.GenericUnitriangularPolynomial.genericUnitriangular (K := K) (eJ j))) (weightMult_transport_eq j).symm (C j)).symm

end gen
end NonPolarizableAndCovers.GenericUnitriangularPolynomial

open Matrix ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.LoFn ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LoCm ChangeOfWeight.ClassicalSpaceComparison NonPolarizableAndCovers.GenericUnitriangularPolynomial

namespace NonPolarizableAndCovers.GenericUnitriangularPolynomial

variable {F : Type} [Field F] {O : Subring F} {L : _root_.ChangeOfWeight.LocalDataAtP O}

def ptVals {s : ℕ} {S : Finset L.Emb} (p : _root_.ChangeOfWeight.UnipotentCoordinates.Pt L s S) : S × _root_.ChangeOfWeight.UnipotentCoordinates.PositiveRoot L.m → F :=
  fun q => ((pointMatrixIntegral p q.1 q.2.1.1 q.2.1.2 : O) : F)

theorem monoF_ptVals {s : ℕ} {S : Finset L.Emb} (p : _root_.ChangeOfWeight.UnipotentCoordinates.Pt L s S) (e : S) (a : Fin L.m → ℕ) (c : _root_.ChangeOfWeight.MinorMonomialLattice.Mono a) :
    _root_.ChangeOfWeight.MinorMonomialLattice.minorMonomial a c (UnitriangularOfCoords fun q => ptVals p (e, q)) = ((_root_.ChangeOfWeight.MinorMonomialLattice.minorMonomial a c (pointMatrixIntegral p e) : O) : F) := by
  have hu : _root_.ChangeOfWeight.IwahoriLUDecomposition.IsUni (O.subtype.mapMatrix (pointMatrixIntegral p e)) := uni_map' _ (pointMatrixIntegral_uni p e)
  have h := of_uni hu
  rw [coe_minorMonomial, omap, ← h]
  rfl

theorem eval_ptVals_genPoly (lam : L.Emb → Fin L.m → ℤ) {s : ℕ} {S : Finset L.Emb}
    (a : (∀ e : S, _root_.ChangeOfWeight.MinorMonomialLattice.Mono (wMult (lam e))) → F) (p : _root_.ChangeOfWeight.UnipotentCoordinates.Pt L s S) :
    MvPolynomial.eval (ptVals p) (genPoly (fun e : S => wMult (lam e)) a) =
      ∑ C, a C * ((clFn lam s S C p : O) : F) := by
  rw [eval_genPoly]
  refine _root_.Finset.sum_congr _root_.rfl fun C _ => ?_
  congr 1
  simp only [clFn]
  rw [coe_prod']
  exact _root_.Finset.prod_congr _root_.rfl fun e _ => monoF_ptVals p e _ _

def baseCoset (s : ℕ) : _root_.ChangeOfWeight.UnipotentCoordinates.Cos L s := _root_.Quotient.mk _ ⟨1, _root_.ChangeOfWeight.LowerUpperIntegrality.uni_one⟩

def genericUnitriangularProduct {S : Finset L.Emb} (s : ℕ) (R : Matrix (Fin L.m) (Fin L.m) F) (π : F) (e : S) :
    Matrix (Fin L.m) (Fin L.m) (MvPolynomial (S × _root_.ChangeOfWeight.UnipotentCoordinates.PositiveRoot L.m) F) :=
  (_root_.MvPolynomial.C : F →+* MvPolynomial (S × _root_.ChangeOfWeight.UnipotentCoordinates.PositiveRoot L.m) F).mapMatrix R *
    ScaledUnipotentMatrix (_root_.MvPolynomial.C π) s (fun q => _root_.MvPolynomial.X (e, q))

theorem eval_mapMatrix_gmat {S : Finset L.Emb} (s : ℕ) (R : Matrix (Fin L.m) (Fin L.m) F) (π : F) (e : S)
    (z : S × _root_.ChangeOfWeight.UnipotentCoordinates.PositiveRoot L.m → F) :
    (MvPolynomial.eval z).mapMatrix (genericUnitriangularProduct s R π e) = R * ScaledUnipotentMatrix π s (fun q => z (e, q)) := by
  rw [genericUnitriangularProduct, map_mul, mapMatrix_Umat]
  congr 1
  · ext i j; simp
  · simp

variable [CharZero F]

theorem genPoly_eq_zero (lam : L.Emb → Fin L.m → ℤ) {s : ℕ} {S : Finset L.Emb} (hτ : ∀ e, L.τ e L.ϖp ≠ 0)
    (a : (∀ e : S, _root_.ChangeOfWeight.MinorMonomialLattice.Mono (wMult (lam e))) → F) (h : ∀ p : _root_.ChangeOfWeight.UnipotentCoordinates.Pt L s S, ∑ C, a C * ((clFn lam s S C p : O) : F) = 0) :
    genPoly (fun e : S => wMult (lam e)) a = 0 := by
  have hinf : Infinite O := _root_.ChangeOfWeight.ClassicalSpaceComparison.infinite_integers_of_charZero (F := F) (O := O)
  have hinfF : Infinite F := _root_.Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  let R : S → Matrix (Fin L.m) (Fin L.m) F := fun e => omap O L.m ((L.τ e).mapMatrix (baseCoset (L := L) s).rep)
  let π : S → F := fun e => ((L.τ e L.ϖp : O) : F)
  have hRu : ∀ e, _root_.ChangeOfWeight.IwahoriLUDecomposition.IsUni (R e) := fun e => uni_map' _ (uni_map' _ (baseCoset s).rep_uni)
  have hπ : ∀ e, π e ≠ 0 := fun e h' => hτ e (_root_.Subtype.ext h')
  let σ : S × _root_.ChangeOfWeight.UnipotentCoordinates.PositiveRoot L.m → MvPolynomial (S × _root_.ChangeOfWeight.UnipotentCoordinates.PositiveRoot L.m) F := fun q =>
    genericUnitriangularProduct s (R q.1) (π q.1) q.1 q.2.1.1 q.2.1.2
  let Q := MvPolynomial.bind₁ σ (genPoly (fun e : S => wMult (lam e)) a)
  have hQ : ∀ z, MvPolynomial.eval z Q =
      ∑ C, a C * ∏ e : S, _root_.ChangeOfWeight.MinorMonomialLattice.minorMonomial (wMult (lam e)) (C e) (R e * ScaledUnipotentMatrix (π e) s (fun q => z (e, q))) := by
    intro z
    have h1 := ringHom_genPoly (fun e : S => wMult (lam e))
      ((MvPolynomial.eval z).comp (MvPolynomial.bind₁ σ).toRingHom) a
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.bind₁_C_right, MvPolynomial.eval_C, MvPolynomial.bind₁_X_right] at h1
    rw [h1]
    refine _root_.Finset.sum_congr _root_.rfl fun C _ => ?_
    congr 1
    refine _root_.Finset.prod_congr _root_.rfl fun e _ => ?_
    have hm := eval_mapMatrix_gmat s (R e) (π e) e z
    have hu : _root_.ChangeOfWeight.IwahoriLUDecomposition.IsUni (R e * ScaledUnipotentMatrix (π e) s (fun q => z (e, q))) := _root_.ChangeOfWeight.LowerUpperIntegrality.uni_mul (hRu e) (isUni_umat _ _ _)
    congr 1
    rw [← of_uni hu, ← hm]
    rfl
  have hQ0 : Q = 0 := by
    refine MvPolynomial.funext_set (s := fun _ => (O : Set F)) (fun _ => Set.infinite_coe_iff.mp hinf) ?_
    intro x hx
    rw [Set.mem_univ_pi] at hx
    let x' : S × _root_.ChangeOfWeight.UnipotentCoordinates.PositiveRoot L.m → O := fun q => ⟨x q, hx q⟩
    rw [hQ, _root_.map_zero, ← h (baseCoset s, fun e q => x' (e, q))]
    refine _root_.Finset.sum_congr _root_.rfl fun C _ => ?_
    congr 1
    simp only [clFn]
    rw [coe_prod']
    refine _root_.Finset.prod_congr _root_.rfl fun e _ => ?_
    rw [coe_minorMonomial]
    simp only [pointMatrixIntegral]
    rw [map_mul, omap, mapMatrix_Umat]
    rfl
  refine MvPolynomial.funext fun y => ?_
  let z : S × _root_.ChangeOfWeight.UnipotentCoordinates.PositiveRoot L.m → F := fun q =>
    ((R q.1)⁻¹ * UnitriangularOfCoords fun q' => y (q.1, q')) q.2.1.1 q.2.1.2 / π q.1 ^ (s * ((q.2.1.2 : ℕ) - q.2.1.1))
  have key : ∀ e, R e * ScaledUnipotentMatrix (π e) s (fun q => z (e, q)) = UnitriangularOfCoords fun q => y (e, q) := by
    intro e
    rw [show (fun q => z (e, q)) = fun q : _root_.ChangeOfWeight.UnipotentCoordinates.PositiveRoot L.m =>
        ((R e)⁻¹ * UnitriangularOfCoords fun q' => y (e, q')) q.1.1 q.1.2 / π e ^ (s * ((q.1.2 : ℕ) - q.1.1)) from _root_.rfl,
      exists_umat_eq_unitriangular (hπ e) s (_root_.ChangeOfWeight.LowerUpperIntegrality.uni_mul (_root_.ChangeOfWeight.LowerUpperIntegrality.uni_inv (hRu e)) (isUni_unitriangularOfCoords _)), ← Matrix.mul_assoc,
      uni_mul_inv (hRu e), Matrix.one_mul]
  have h2 := hQ z
  rw [hQ0, _root_.map_zero] at h2
  rw [_root_.map_zero, eval_genPoly, h2]
  refine _root_.Finset.sum_congr _root_.rfl fun C _ => ?_
  simp only [key]

end NonPolarizableAndCovers.GenericUnitriangularPolynomial


end
end
section

noncomputable section

open Matrix ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.LoFn ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LoCm ChangeOfWeight.ClassicalSpaceComparison NonPolarizableAndCovers.GenericUnitriangularPolynomial NonPolarizableAndCovers.GenericUnitriangularPolynomial

namespace NonPolarizableAndCovers.LocalDatumIwahoriGenerators

section tr
variable {F F' : Type} [Field F] [Field F'] {O : Subring F} {O' : Subring F'} (L : LocalDataAtP O)
  {Op' : Type} [CommRing Op'] (ϖp' : Op') {Emb' : Type} [Fintype Emb'] [DecidableEq Emb'] (τ' : Emb' → Op' →+* O')

abbrev mkLoc : LocalDataAtP O' := { m := L.m, Op := Op', ϖp := ϖp', Emb := Emb', τ := τ' }

variable {L} (eE : L.Emb ≃ Emb')

def eUniv : (Finset.univ : Finset L.Emb) ≃ (Finset.univ : Finset Emb') where
  toFun e := ⟨eE e.1, Finset.mem_univ _⟩
  invFun e' := ⟨eE.symm e'.1, Finset.mem_univ _⟩
  left_inv e := by simp
  right_inv e' := by simp

variable (lam : L.Emb → Fin L.m → ℤ) (lam' : Emb' → Fin L.m → ℤ) (hlam' : ∀ e i, lam' (eE e) i = lam e i)
include hlam'

theorem weightMult_transport_eq (e : (Finset.univ : Finset L.Emb)) :
    (fun e' : (Finset.univ : Finset Emb') => wMult (lam' e')) (eUniv eE e) =
      (fun e : (Finset.univ : Finset L.Emb) => wMult (lam e)) e := by
  simp only [eUniv, Equiv.coe_fn_mk]
  congr 1
  funext i
  exact hlam' _ _

def phiMono : (∀ e : (Finset.univ : Finset L.Emb), Mono (wMult (lam e))) ≃
    (∀ e' : (Finset.univ : Finset Emb'), Mono (wMult (lam' e'))) :=
  monoEq _ _ (eUniv eE) (weightMult_transport_eq eE lam lam' hlam')

theorem transfer [CharZero F] {s : ℕ} (hτ : ∀ e, L.τ e L.ϖp ≠ 0) (ι : F →+* F')
    (a : (∀ e : (Finset.univ : Finset L.Emb), Mono (wMult (lam e))) → F)
    (h : ∀ p : Pt L s Finset.univ, ∑ C, a C * ((clFn lam s Finset.univ C p : O) : F) = 0)
    (p' : Pt (mkLoc L ϖp' τ') s Finset.univ) :
    ∑ C, ι (a C) * ((clFn (L := mkLoc L ϖp' τ') lam' s Finset.univ (phiMono eE lam lam' hlam' C) p' : O') : F') = 0 := by
  have h0 := genPoly_eq_zero lam hτ a h
  have h1 := congrArg (fun P => MvPolynomial.rename (Prod.map (eUniv eE) id) (MvPolynomial.map ι P)) h0
  simp only [map_zero] at h1
  rw [map_genPoly₂, rename_genPoly _ (fun e' : (Finset.univ : Finset Emb') => wMult (lam' e')) _
    (weightMult_transport_eq eE lam lam' hlam')] at h1
  have h2 := congrArg (MvPolynomial.eval (ptVals p')) h1
  rw [map_zero] at h2
  have h3 := eval_ptVals_genPoly (L := mkLoc L ϖp' τ') lam' (fun C' => ι (a ((phiMono eE lam lam' hlam').symm C'))) p'
  have h4 := h3.symm.trans h2
  rw [← (phiMono eE lam lam' hlam').sum_comp] at h4
  simpa only [Equiv.symm_apply_apply] using h4

end tr
end NonPolarizableAndCovers.LocalDatumIwahoriGenerators

open Matrix ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.LoFn ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LoCm

namespace NonPolarizableAndCovers.LocalDatumIwahoriGenerators

def monomialConjRatio {m : ℕ} {K : Type} [Field K] (a : Fin m → ℕ) (c : Mono a) (δ : Fin m → K) : K :=
  ∏ k : Fin m, ∏ r : Fin (a k), (∏ x, δ (sortedEnum (c k r) x)) / ∏ x, δ (lastColumns k.isLt x)

theorem monomialConjRatio_map {m : ℕ} {K K' : Type} [Field K] [Field K'] (f : K →+* K') (a : Fin m → ℕ) (c : Mono a)
    (δ : Fin m → K) : f (monomialConjRatio a c δ) = monomialConjRatio a c (fun i => f (δ i)) := by
  simp only [monomialConjRatio, map_prod, map_div₀]

theorem monoF_diagonal_conj {m : ℕ} {K : Type} [Field K] (a : Fin m → ℕ) (c : Mono a) {δ : Fin m → K}
    (h0 : ∀ i, δ i ≠ 0) {n n' : Matrix (Fin m) (Fin m) K} (h : diagonal δ * n = n' * diagonal δ) :
    minorMonomial a c n' = monomialConjRatio a c δ * minorMonomial a c n := by
  simp only [minorMonomial, monomialConjRatio, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun r _ => ?_
  have e := dltI_of_diagonal_conj k.isLt (c k r) h
  have hne : (∏ x, δ (lastColumns k.isLt x)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun x _ => h0 _
  rw [div_mul_eq_mul_div, eq_div_iff hne, mul_comm, e]

variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O}

section
variable (hJ : ∀ y, IsUnit (L.ϖp * y + 1)) (hϖ : L.ϖp ∈ nonZeroDivisors L.Op)
    [IsLocalRing O] (hτ : ∀ e, L.τ e L.ϖp ≠ 0) (hτu : ∀ e, ¬ IsUnit (L.τ e L.ϖp))
include hJ hϖ hτ hτu

theorem iwahori_act_clFn_expansion (lam : L.Emb → Fin L.m → ℤ) (hlam : ∀ e, Antitone (lam e)) {s : ℕ} {S : Finset L.Emb}
    {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriSet₂) (v : S → Oˣ) (hv : ∀ e, (v e : O) = L.τ e γ.det)
    (c : ∀ e : S, Mono (wMult (lam e))) :
    algebraicWeightAction lam s S γ (clFn lam s S c) = ∑ C : (∀ e : S, Mono (wMult (lam e))),
      ((∏ e, ((v e ^ wDet (lam e) : Oˣ) : O)) *
        ∏ e, ∏ k, ∏ r, sortedMinor₂ (c e k r) (C e k r) ((L.τ e).mapMatrix γ)) • clFn lam s S C := by
  funext p
  rw [Finset.sum_apply]
  simp only [algebraicWeightAction, LinearMap.coe_mk, AddHom.coe_mk, actF, wtFac_top, clFn, Pi.smul_apply, smul_eq_mul]
  have hk : ((algebraicWeightChar lam S (lowerDiagonalUnits γ p) : Oˣ) : O) =
      ∏ e : S, ((∏ i, (lowerDiagonalUnits γ p (e, i)) ^ lam e i.rev : Oˣ) : O) := by
    show ((∏ q, lowerDiagonalUnits γ p q ^ lam q.1 q.2.rev : Oˣ) : O) = _
    rw [Fintype.prod_prod_type, Units.coe_prod]
  rw [hk, ← Finset.prod_mul_distrib,
    Finset.prod_congr rfl fun e _ => weight_mul_minorMonomial_ptAct_eq_sum hJ hϖ hτ hτu lam hγ e (hlam e) (v e) (hv e) p (c e),
    Finset.prod_mul_distrib, Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [Finset.prod_mul_distrib]; ring

theorem tor_pt (lam : L.Emb → Fin L.m → ℤ) {s : ℕ} {S : Finset L.Emb} {d : Fin L.m → L.Op} {k : ℕ}
    (hd : ∀ i j : Fin L.m, i ≤ j → d j ∣ d i) (hk : ∀ i, d i ∣ L.ϖp ^ k) (U : S × Fin L.m → Oˣ)
    (hU : ∀ q : S × Fin L.m, ∃ n : ℕ,
      ((L.τ q.1 (d q.2) : O) : F) = ((U q : O) : F) * ((L.τ q.1 L.ϖp : O) : F) ^ n)
    (c : ∀ e : S, Mono (wMult (lam e))) (p : Pt L s S) :
    ((algebraicWeightAction lam s S (diagonal d) (clFn lam s S c) p : O) : F) =
      (∏ q, ((U q : O) : F) ^ lam q.1 q.2.rev) *
        (∏ e : S, monomialConjRatio (wMult (lam e)) (c e) (fun i => ((L.τ e (d i) : O) : F))) *
          ((clFn lam s S c p : O) : F) := by
  have hmem : diagonal d ∈ L.IwahoriTorusMonoid := Submonoid.subset_closure (Or.inr ⟨d, k, hd, hk, rfl⟩)
  have hϖF : ∀ e : S, ((L.τ e L.ϖp : O) : F) ≠ 0 := fun e h0 => hτ e (Subtype.ext h0)
  have h0 : ∀ (e : S) i, ((L.τ e (d i) : O) : F) ≠ 0 := by
    intro e i
    obtain ⟨n, hn⟩ := hU (e, i)
    rw [hn]
    exact mul_ne_zero (fun h1 => (U (e, i)).ne_zero (Subtype.ext h1)) (pow_ne_zero _ (hϖF e))
  have hW : lowerDiagonalUnits (diagonal d) p = U := by
    funext q
    simp only [lowerDiagonalUnits]
    rw [(ptAct_tor hJ hϖ hτ hτu hd hk p q.1).2.1, embeddedMatrix_diagonal]
    obtain ⟨n, hn⟩ := hU q
    have he : (omap O L.m (diagonal fun i => L.τ q.1 (d i))) q.2 q.2 = ((L.τ q.1 (d q.2) : O) : F) := by
      simp [omap]
    rw [he, hn, upart_eq (hϖF q.1) (hτu q.1)]
  have key : ∀ e : S, diagonal (fun i => ((L.τ e (d i) : O) : F)) * omap O L.m (pointMatrixIntegral p e) =
      omap O L.m (pointMatrixIntegral (ptAct (diagonal d) p) e) * diagonal (fun i => ((L.τ e (d i) : O) : F)) := by
    intro e
    have h1 := ((monoid_action_lower_cocycle hJ hϖ hτ hτu (S := S)).2.2 (diagonal d) hmem p e).1
    rw [(ptAct_tor hJ hϖ hτ hτu hd hk p e).2.1, embeddedMatrix_diagonal, pointMatrix_eq_omap_pointMatrixIntegral, pointMatrix_eq_omap_pointMatrixIntegral] at h1
    have hD : omap O L.m (diagonal fun i => L.τ e (d i)) = diagonal (fun i => ((L.τ e (d i) : O) : F)) := by
      ext i j; simp [omap, diagonal_apply]; split_ifs <;> simp
    rw [hD] at h1
    exact h1
  simp only [algebraicWeightAction, LinearMap.coe_mk, AddHom.coe_mk, actF, wtFac_top, hW, clFn]
  rw [coe_mul', coe_algebraicWeightChar, coe_prod', coe_prod', mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [coe_minorMonomial, coe_minorMonomial, monoF_diagonal_conj _ _ (h0 e) (key e)]

end
end NonPolarizableAndCovers.LocalDatumIwahoriGenerators

open Matrix ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.LoFn ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LoCm NonPolarizableAndCovers.GenericUnitriangularPolynomial NonPolarizableAndCovers.LocalDatumIwahoriGenerators NonPolarizableAndCovers.LocalDatumIwahoriGenerators

namespace NonPolarizableAndCovers.LocalDatumIwahoriGenerators

variable {F F' : Type} [Field F] [Field F'] {O : Subring F} {O' : Subring F'} [IsLocalRing O] [IsLocalRing O']
  {L : LocalDataAtP O} {Op' : Type} [CommRing Op'] {ϖp' : Op'} {Emb' : Type} [Fintype Emb'] [DecidableEq Emb']
  {τ' : Emb' → Op' →+* O'}
  (hJ : ∀ y, IsUnit (L.ϖp * y + 1)) (hϖ : L.ϖp ∈ nonZeroDivisors L.Op) (hτ : ∀ e, L.τ e L.ϖp ≠ 0)
  (hτu : ∀ e, ¬ IsUnit (L.τ e L.ϖp))
  (hJ' : ∀ y, IsUnit (ϖp' * y + 1)) (hϖ' : ϖp' ∈ nonZeroDivisors Op') (hτ' : ∀ e, τ' e ϖp' ≠ 0)
  (hτu' : ∀ e, ¬ IsUnit (τ' e ϖp'))
  (ι : F →+* F') (ι₀ : O →+* O') (hι : ∀ x, ((ι₀ x : O') : F') = ι x)
  (eE : L.Emb ≃ Emb') (o : L.Op ≃+* Op') (hoϖ : o L.ϖp = ϖp') (hτo : ∀ e x, τ' (eE e) (o x) = ι₀ (L.τ e x))
  (lam : L.Emb → Fin L.m → ℤ) (lam' : Emb' → Fin L.m → ℤ) (hlam' : ∀ e i, lam' (eE e) i = lam e i)
  (hlam : ∀ e, Antitone (lam e)) (hlam2 : ∀ e, Antitone (lam' e))

include hJ hϖ hτ hτu hJ' hϖ' hτ' hτu' hι hoϖ hτo hlam hlam2 in
theorem iwahori_generator_act_clFn {s : ℕ} {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriSet₂) (γ' : (mkLoc L ϖp' τ').IntegralMatrix₂)
    (hM : γ' = o.toRingHom.mapMatrix γ) (C : ∀ e : (Finset.univ : Finset L.Emb), Mono (wMult (lam e))) :
    ∃ α : (∀ e : (Finset.univ : Finset L.Emb), Mono (wMult (lam e))) → F,
      (∀ p : Pt L s Finset.univ, ((algebraicWeightAction lam s Finset.univ γ (clFn lam s Finset.univ C) p : O) : F) =
        ∑ D, α D * ((clFn lam s Finset.univ D p : O) : F)) ∧
      (∀ p' : Pt (mkLoc L ϖp' τ') s Finset.univ,
        ((algebraicWeightAction (L := mkLoc L ϖp' τ') lam' s Finset.univ γ'
          (clFn (L := mkLoc L ϖp' τ') lam' s Finset.univ (phiMono eE lam lam' hlam' C)) p' : O') : F') =
        ∑ D, ι (α D) * ((clFn (L := mkLoc L ϖp' τ') lam' s Finset.univ (phiMono eE lam lam' hlam' D) p' : O') : F')) := by
  have hu : ∀ e : (Finset.univ : Finset L.Emb), IsUnit (L.τ e γ.det) := fun e => hγ.1.map _
  let v : ↥(Finset.univ : Finset L.Emb) → Oˣ := fun e => (hu e).unit
  have hv : ∀ e, (v e : O) = L.τ e γ.det := fun e => (hu e).unit_spec
  let coef : (∀ e : (Finset.univ : Finset L.Emb), Mono (wMult (lam e))) → O := fun D =>
    (∏ e, ((v e ^ wDet (lam e) : Oˣ) : O)) * ∏ e, ∏ k, ∏ r, sortedMinor₂ (C e k r) (D e k r) ((L.τ e).mapMatrix γ)
  refine ⟨fun D => (coef D : F), fun p => ?_, fun p' => ?_⟩
  · rw [iwahori_act_clFn_expansion hJ hϖ hτ hτu lam hlam hγ v hv C, Finset.sum_apply, coe_sum']
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, coe_mul']
  have hMτ : ∀ e : (Finset.univ : Finset L.Emb), (τ' (eUniv eE e)).mapMatrix γ' =
      ι₀.mapMatrix ((L.τ e).mapMatrix γ) := by
    intro e; rw [hM]; refine Matrix.ext fun i j => ?_
    simp only [RingHom.mapMatrix_apply, map_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    exact hτo _ _
  have hdet : γ'.det = o γ.det := by rw [hM, ← RingHom.map_det]; rfl
  have hIw : γ' ∈ (mkLoc L ϖp' τ').IwahoriSet₂ := by
    refine ⟨by rw [hdet]; exact hγ.1.map _, fun i j hij => ?_⟩
    rw [hM]
    simp only [RingHom.mapMatrix_apply, map_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    have := hγ.2 i j hij
    rw [Ideal.mem_span_singleton] at this ⊢
    rw [← hoϖ]; exact map_dvd o this
  let v' : ↥(Finset.univ : Finset Emb') → O'ˣ := fun e' => Units.map ι₀.toMonoidHom (v ((eUniv eE).symm e'))
  have hv' : ∀ e', (v' e' : O') = τ' e' γ'.det := by
    intro e'
    obtain ⟨e, rfl⟩ := (eUniv eE).surjective e'
    simp only [v', Units.coe_map, Equiv.symm_apply_apply]
    rw [hv, hdet]
    exact (hτo _ _).symm
  rw [iwahori_act_clFn_expansion hJ' hϖ' hτ' hτu' lam' hlam2 hIw v' hv' (phiMono eE lam lam' hlam' C), Finset.sum_apply, coe_sum',
    ← (phiMono eE lam lam' hlam').sum_comp]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, coe_mul']
  congr 1
  rw [← hι]
  congr 1
  simp only [coef, map_mul, map_prod]
  rw [← (eUniv eE).prod_comp, ← (eUniv eE).prod_comp]
  congr 1
  · refine Finset.prod_congr rfl fun e _ => ?_
    have h1 : v' (eUniv eE e) = Units.map ι₀.toMonoidHom (v e) := by simp [v']
    have h2 : wDet (lam' (eUniv eE e)) = wDet (lam e) := by
      congr 1; funext i; exact hlam' _ _
    rw [h1, h2, ← map_zpow, Units.coe_map]; rfl
  · refine Finset.prod_congr rfl fun e _ => ?_
    have hC := monoEq_apply (fun e : ↥(Finset.univ : Finset L.Emb) => wMult (lam e)) (fun e' : (Finset.univ : Finset Emb') => wMult (lam' e'))
      (eUniv eE) (weightMult_transport_eq eE lam lam' hlam') C e
    have hD := monoEq_apply (fun e : ↥(Finset.univ : Finset L.Emb) => wMult (lam e)) (fun e' : (Finset.univ : Finset Emb') => wMult (lam' e'))
      (eUniv eE) (weightMult_transport_eq eE lam lam' hlam') D e
    have hc := castM2 (fun a c d => ∏ k, ∏ r : Fin (a k), sortedMinor₂ (c k r) (d k r) ((τ' (eUniv eE e)).mapMatrix γ'))
      (weightMult_transport_eq eE lam lam' hlam' e).symm (C e) (D e)
    simp only at hc
    erw [phiMono, hC, hD, hc, hMτ]
    simp only [cmin_mapMatrix, map_prod]

end NonPolarizableAndCovers.LocalDatumIwahoriGenerators


end
end
section

noncomputable section

open Matrix ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.LoFn ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LoCm NonPolarizableAndCovers.GenericUnitriangularPolynomial NonPolarizableAndCovers.LocalDatumIwahoriGenerators NonPolarizableAndCovers.LocalDatumIwahoriGenerators

namespace NonPolarizableAndCovers.TorusActionLinearity

variable {F F' : Type} [Field F] [Field F'] {O : Subring F} {O' : Subring F'} [IsLocalRing O] [IsLocalRing O']
  {L : LocalDataAtP O} {Op' : Type} [CommRing Op'] {ϖp' : Op'} {Emb' : Type} [Fintype Emb'] [DecidableEq Emb']
  {τ' : Emb' → Op' →+* O'}
  (hJ : ∀ y, IsUnit (L.ϖp * y + 1)) (hϖ : L.ϖp ∈ nonZeroDivisors L.Op) (hτ : ∀ e, L.τ e L.ϖp ≠ 0)
  (hτu : ∀ e, ¬ IsUnit (L.τ e L.ϖp))
  (hJ' : ∀ y, IsUnit (ϖp' * y + 1)) (hϖ' : ϖp' ∈ nonZeroDivisors Op') (hτ' : ∀ e, τ' e ϖp' ≠ 0)
  (hτu' : ∀ e, ¬ IsUnit (τ' e ϖp'))
  (ι : F →+* F') (ι₀ : O →+* O') (hι : ∀ x, ((ι₀ x : O') : F') = ι x)
  (eE : L.Emb ≃ Emb') (o : L.Op ≃+* Op') (hoϖ : o L.ϖp = ϖp') (hτo : ∀ e x, τ' (eE e) (o x) = ι₀ (L.τ e x))
  (lam : L.Emb → Fin L.m → ℤ) (lam' : Emb' → Fin L.m → ℤ) (hlam' : ∀ e i, lam' (eE e) i = lam e i)

include hJ hϖ hτ hτu hJ' hϖ' hτ' hτu' hι hoϖ hτo in
theorem gen_tor {s : ℕ} (hU : LowUp L s Finset.univ) {d : Fin L.m → L.Op} {k : ℕ}
    (hd : ∀ i j : Fin L.m, i ≤ j → d j ∣ d i) (hk : ∀ i, d i ∣ L.ϖp ^ k) (γ' : (mkLoc L ϖp' τ').IntegralMatrix₂)
    (hM : γ' = o.toRingHom.mapMatrix (diagonal d)) (C : ∀ e : (Finset.univ : Finset L.Emb), Mono (wMult (lam e))) :
    ∃ α : (∀ e : (Finset.univ : Finset L.Emb), Mono (wMult (lam e))) → F,
      (∀ p : Pt L s Finset.univ, ((algebraicWeightAction lam s Finset.univ (diagonal d) (clFn lam s Finset.univ C) p : O) : F) =
        ∑ D, α D * ((clFn lam s Finset.univ D p : O) : F)) ∧
      (∀ p' : Pt (mkLoc L ϖp' τ') s Finset.univ,
        ((algebraicWeightAction (L := mkLoc L ϖp' τ') lam' s Finset.univ γ'
          (clFn (L := mkLoc L ϖp' τ') lam' s Finset.univ (phiMono eE lam lam' hlam' C)) p' : O') : F') =
        ∑ D, ι (α D) * ((clFn (L := mkLoc L ϖp' τ') lam' s Finset.univ (phiMono eE lam lam' hlam' D) p' : O') : F')) := by
  let p0 : Pt L s Finset.univ := (NonPolarizableAndCovers.GenericUnitriangularPolynomial.baseCoset s, fun _ _ => 0)
  have hmem : diagonal d ∈ L.IwahoriTorusMonoid := Submonoid.subset_closure (Or.inr ⟨d, k, hd, hk, rfl⟩)
  have hUF : ∀ q : ↥(Finset.univ : Finset L.Emb) × Fin L.m,
      UpForm (L.τ q.1 L.ϖp) (((L.τ q.1 (d q.2)) : O) : F) := by
    intro q
    have h := hU _ hmem p0 q.1 q.2
    rw [(ptAct_tor hJ hϖ hτ hτu hd hk p0 q.1).2.1, embeddedMatrix_diagonal] at h
    simpa [omap] using h
  choose U n hUn using hUF
  let K : F := (∏ q, ((U q : O) : F) ^ lam q.1 q.2.rev) *
    ∏ e : ↥(Finset.univ : Finset L.Emb), monomialConjRatio (wMult (lam e)) (C e) (fun i => ((L.τ e (d i) : O) : F))
  refine ⟨fun D => if D = C then K else 0, fun p => ?_, fun p' => ?_⟩
  · rw [tor_pt hJ hϖ hτ hτu lam hd hk U (fun q => ⟨n q, hUn q⟩) C p]
    simp [K, Finset.sum_ite_eq']
  have hM' : γ' = diagonal (fun i => o (d i)) := by
    rw [hM, RingHom.mapMatrix_apply, diagonal_map (map_zero _)]; rfl
  have hd' : ∀ i j : Fin L.m, i ≤ j → o (d j) ∣ o (d i) := fun i j h => map_dvd o (hd i j h)
  have hk' : ∀ i, o (d i) ∣ ϖp' ^ k := fun i => by rw [← hoϖ, ← map_pow]; exact map_dvd o (hk i)
  let U' : ↥(Finset.univ : Finset Emb') × Fin L.m → O'ˣ :=
    fun q => Units.map ι₀.toMonoidHom (U ((eUniv eE).symm q.1, q.2))
  have hτe : ∀ (e : ↥(Finset.univ : Finset L.Emb)) x, τ' ↑(eUniv eE e) (o x) = ι₀ (L.τ e x) :=
    fun e x => hτo _ _
  have hU' : ∀ q : ↥(Finset.univ : Finset Emb') × Fin L.m, ∃ n : ℕ,
      ((τ' q.1 (o (d q.2)) : O') : F') = ((U' q : O') : F') * ((τ' q.1 ϖp' : O') : F') ^ n := by
    rintro ⟨e', i⟩
    obtain ⟨e, rfl⟩ := (eUniv eE).surjective e'
    refine ⟨n (e, i), ?_⟩
    simp only [U', Units.coe_map, Equiv.symm_apply_apply]
    rw [hτe, ← hoϖ, hτe, hι, hι, hUn (e, i), map_mul, map_pow, ← hι]
    rfl
  rw [hM', tor_pt hJ' hϖ' hτ' hτu' lam' hd' hk' U' hU' (phiMono eE lam lam' hlam' C) p']
  dsimp only
  rw [Finset.sum_eq_single C (fun D _ hD => by simp only [if_neg hD, map_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ C) h), if_pos rfl]
  congr 1
  simp only [K, map_mul, map_prod]
  congr 1
  · rw [← ((eUniv eE).prodCongr (Equiv.refl (Fin L.m))).prod_comp]
    refine Finset.prod_congr rfl fun q _ => ?_
    obtain ⟨e, i⟩ := q
    show ((U' (eUniv eE e, i) : O') : F') ^ lam' ↑(eUniv eE e) i.rev = _
    have h2 : lam' ↑(eUniv eE e) i.rev = lam e i.rev := hlam' _ _
    simp only [U', Units.coe_map, Equiv.symm_apply_apply]
    rw [map_zpow₀, ← hι, h2]
    rfl
  · rw [← (eUniv eE).prod_comp]
    refine Finset.prod_congr rfl fun e _ => ?_
    have hC := monoEq_apply (fun e : ↥(Finset.univ : Finset L.Emb) => wMult (lam e))
      (fun e' : (Finset.univ : Finset Emb') => wMult (lam' e')) (eUniv eE) (weightMult_transport_eq eE lam lam' hlam') C e
    have hc := apply_cast_mono (fun a c => monomialConjRatio a c (fun i => ((τ' ↑(eUniv eE e) (o (d i)) : O') : F')))
      (weightMult_transport_eq eE lam lam' hlam' e).symm (C e)
    simp only at hc
    erw [phiMono, hC, hc, monomialConjRatio_map]
    congr 1
    funext i
    rw [hτe, hι]

end NonPolarizableAndCovers.TorusActionLinearity

open Matrix ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.LoFn ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LoCm NonPolarizableAndCovers.GenericUnitriangularPolynomial NonPolarizableAndCovers.LocalDatumIwahoriGenerators

namespace NonPolarizableAndCovers.TorusActionLinearity

theorem act_lin {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} (lam : L.Emb → Fin L.m → ℤ) {s : ℕ}
    {S : Finset L.Emb} (γ : L.IntegralMatrix₂) (f : PointFunctionSpace L s S O) {β : Type} (t : Finset β) (α : β → F)
    (g : β → PointFunctionSpace L s S O) (h : ∀ p, ((f p : O) : F) = ∑ i ∈ t, α i * ((g i p : O) : F)) (p : Pt L s S) :
    ((algebraicWeightAction lam s S γ f p : O) : F) = ∑ i ∈ t, α i * ((algebraicWeightAction lam s S γ (g i) p : O) : F) := by
  simp only [algebraicWeightAction, LinearMap.coe_mk, AddHom.coe_mk, actF]
  rw [coe_mul', h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coe_mul']; ring

variable {F F' : Type} [Field F] [Field F'] {O : Subring F} {O' : Subring F'} [IsLocalRing O] [IsLocalRing O']
  {L : LocalDataAtP O} {Op' : Type} [CommRing Op'] {ϖp' : Op'} {Emb' : Type} [Fintype Emb'] [DecidableEq Emb']
  {τ' : Emb' → Op' →+* O'}
  (hJ : ∀ y, IsUnit (L.ϖp * y + 1)) (hϖ : L.ϖp ∈ nonZeroDivisors L.Op) (hτ : ∀ e, L.τ e L.ϖp ≠ 0)
  (hτu : ∀ e, ¬ IsUnit (L.τ e L.ϖp))
  (hJ' : ∀ y, IsUnit (ϖp' * y + 1)) (hϖ' : ϖp' ∈ nonZeroDivisors Op') (hτ' : ∀ e, τ' e ϖp' ≠ 0)
  (hτu' : ∀ e, ¬ IsUnit (τ' e ϖp'))
  (ι : F →+* F') (ι₀ : O →+* O') (hι : ∀ x, ((ι₀ x : O') : F') = ι x)
  (eE : L.Emb ≃ Emb') (o : L.Op ≃+* Op') (hoϖ : o L.ϖp = ϖp') (hτo : ∀ e x, τ' (eE e) (o x) = ι₀ (L.τ e x))
  (lam : L.Emb → Fin L.m → ℤ) (lam' : Emb' → Fin L.m → ℤ) (hlam' : ∀ e i, lam' (eE e) i = lam e i)
  (hlam : ∀ e, Antitone (lam e)) (hlam2 : ∀ e, Antitone (lam' e))

include hJ hϖ hτ hτu hJ' hϖ' hτ' hτu' hι hoϖ hτo hlam hlam2 in
theorem good_all {s : ℕ} (hU : LowUp L s Finset.univ) (hU' : LowUp (mkLoc L ϖp' τ') s Finset.univ)
    (θ : L.IwahoriTorusMonoid →* (mkLoc L ϖp' τ').IwahoriTorusMonoid)
    (hθ : ∀ γ : L.IwahoriTorusMonoid, ((θ γ : (mkLoc L ϖp' τ').IntegralMatrix₂)) = o.toRingHom.mapMatrix (γ : L.IntegralMatrix₂))
    (γ : L.IntegralMatrix₂) (hγ : γ ∈ L.IwahoriTorusMonoid) (C : ∀ e : (Finset.univ : Finset L.Emb), Mono (wMult (lam e))) :
    ∃ α : (∀ e : (Finset.univ : Finset L.Emb), Mono (wMult (lam e))) → F,
      (∀ p : Pt L s Finset.univ, ((algebraicWeightAction lam s Finset.univ γ (clFn lam s Finset.univ C) p : O) : F) =
        ∑ D, α D * ((clFn lam s Finset.univ D p : O) : F)) ∧
      (∀ p' : Pt (mkLoc L ϖp' τ') s Finset.univ,
        ((algebraicWeightAction (L := mkLoc L ϖp' τ') lam' s Finset.univ (θ ⟨γ, hγ⟩ : (mkLoc L ϖp' τ').IntegralMatrix₂)
          (clFn (L := mkLoc L ϖp' τ') lam' s Finset.univ (phiMono eE lam lam' hlam' C)) p' : O') : F') =
        ∑ D, ι (α D) * ((clFn (L := mkLoc L ϖp' τ') lam' s Finset.univ (phiMono eE lam lam' hlam' D) p' : O') : F')) := by
  have hA := actF_one_and_actF_mul hJ hϖ hτ hτu (A := O) ⊤ (algebraicWeightCharTop lam Finset.univ) hU (top_lowerDiagonalUnitsMem s Finset.univ)
  have hA' := actF_one_and_actF_mul (L := mkLoc L ϖp' τ') hJ' hϖ' hτ' hτu' (A := O') ⊤ (algebraicWeightCharTop lam' Finset.univ) hU'
    (top_lowerDiagonalUnitsMem s Finset.univ)
  induction hγ using Submonoid.closure_induction generalizing C with
  | mem x hx =>
    rcases hx with hx | ⟨d, k, hd, hk, rfl⟩
    · exact NonPolarizableAndCovers.LocalDatumIwahoriGenerators.iwahori_generator_act_clFn hJ hϖ hτ hτu hJ' hϖ' hτ' hτu' ι ι₀ hι eE o hoϖ hτo lam lam' hlam' hlam hlam2
        hx _ (hθ _) C
    · exact NonPolarizableAndCovers.TorusActionLinearity.gen_tor hJ hϖ hτ hτu hJ' hϖ' hτ' hτu' ι ι₀ hι eE o hoϖ hτo lam lam' hlam' hU hd hk _
        (hθ _) C
  | one =>
    refine ⟨fun D => if D = C then 1 else 0, fun p => ?_, fun p' => ?_⟩
    · have e1 : algebraicWeightAction lam s Finset.univ 1 (clFn lam s Finset.univ C) = clFn lam s Finset.univ C := hA.1 _
      rw [e1]
      simp [Finset.sum_ite_eq']
    · have h1 : (θ ⟨1, L.IwahoriTorusMonoid.one_mem⟩ : (mkLoc L ϖp' τ').IntegralMatrix₂) = 1 := by
        rw [show (⟨1, L.IwahoriTorusMonoid.one_mem⟩ : L.IwahoriTorusMonoid) = 1 from rfl, map_one]; rfl
      rw [h1]
      have e1 : algebraicWeightAction (L := mkLoc L ϖp' τ') lam' s Finset.univ 1
          (clFn (L := mkLoc L ϖp' τ') lam' s Finset.univ (phiMono eE lam lam' hlam' C)) =
          clFn (L := mkLoc L ϖp' τ') lam' s Finset.univ (phiMono eE lam lam' hlam' C) := hA'.1 _
      rw [e1]
      simp [apply_ite ι, Finset.sum_ite_eq']
  | mul x y hx hy ihx ihy =>
    obtain ⟨α, h1, h1'⟩ := ihx C
    choose β hβ hβ' using ihy
    refine ⟨fun E => ∑ D, α D * β D E, fun p => ?_, fun p' => ?_⟩
    · have e1 : algebraicWeightAction lam s Finset.univ (x * y) (clFn lam s Finset.univ C) =
          algebraicWeightAction lam s Finset.univ y (algebraicWeightAction lam s Finset.univ x (clFn lam s Finset.univ C)) := (hA.2 x hx y hy _).symm
      rw [e1, act_lin lam y _ Finset.univ α _ h1 p]
      simp only [hβ, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun D _ => ?_
      ring
    · have hxy : (θ ⟨x * y, L.IwahoriTorusMonoid.mul_mem hx hy⟩ : (mkLoc L ϖp' τ').IntegralMatrix₂) =
          (θ ⟨x, hx⟩ : (mkLoc L ϖp' τ').IntegralMatrix₂) * (θ ⟨y, hy⟩ : (mkLoc L ϖp' τ').IntegralMatrix₂) := by
        rw [show (⟨x * y, L.IwahoriTorusMonoid.mul_mem hx hy⟩ : L.IwahoriTorusMonoid) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl, map_mul]; rfl
      rw [hxy]
      have e1 : algebraicWeightAction (L := mkLoc L ϖp' τ') lam' s Finset.univ
          ((θ ⟨x, hx⟩ : (mkLoc L ϖp' τ').IntegralMatrix₂) * (θ ⟨y, hy⟩ : (mkLoc L ϖp' τ').IntegralMatrix₂))
          (clFn (L := mkLoc L ϖp' τ') lam' s Finset.univ (phiMono eE lam lam' hlam' C)) =
          algebraicWeightAction (L := mkLoc L ϖp' τ') lam' s Finset.univ (θ ⟨y, hy⟩ : (mkLoc L ϖp' τ').IntegralMatrix₂)
            (algebraicWeightAction (L := mkLoc L ϖp' τ') lam' s Finset.univ (θ ⟨x, hx⟩ : (mkLoc L ϖp' τ').IntegralMatrix₂)
              (clFn (L := mkLoc L ϖp' τ') lam' s Finset.univ (phiMono eE lam lam' hlam' C))) :=
        (hA'.2 _ (θ ⟨x, hx⟩).2 _ (θ ⟨y, hy⟩).2 _).symm
      rw [e1]
      rw [act_lin (L := mkLoc L ϖp' τ') lam' _ _ Finset.univ (fun D => ι (α D)) _ h1' p']
      simp only [hβ', Finset.mul_sum, Finset.sum_mul, map_sum, map_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun D _ => ?_
      ring

end NonPolarizableAndCovers.TorusActionLinearity


end
end
section

noncomputable section

open Matrix ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.LoFn ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LoCm NonPolarizableAndCovers.GenericUnitriangularPolynomial NonPolarizableAndCovers.GenericUnitriangularPolynomial NonPolarizableAndCovers.LocalDatumIwahoriGenerators

namespace NonPolarizableAndCovers.ClassicalFunctionSpan

theorem poly_ind {F F' : Type} [Field F] [Field F'] (ι : F →+* F') {σ σ' : Type} (f : σ → σ')
    (hf : Function.Injective f) {r : ℕ} (P : Fin r → MvPolynomial σ F) (hP : LinearIndependent F P) :
    LinearIndependent F' (fun i => MvPolynomial.rename f (_root_.MvPolynomial.map ι (P i))) := by
  letI : Algebra F F' := ι.toAlgebra
  have h1 := Module.Flat.linearIndependent_one_tmul (S := F') hP
  have h2 := h1.map' (MvPolynomial.algebraTensorAlgEquiv F F').toLinearEquiv.toLinearMap
    (_root_.LinearEquiv.ker _)
  have h3 := h2.map' (MvPolynomial.rename (R := F') f).toLinearMap
    (LinearMap.ker_eq_bot.mpr (MvPolynomial.rename_injective f hf))
  have e : (fun i => MvPolynomial.rename f (_root_.MvPolynomial.map ι (P i))) =
      ⇑(MvPolynomial.rename (R := F') f).toLinearMap ∘
        ⇑(MvPolynomial.algebraTensorAlgEquiv F F').toLinearEquiv.toLinearMap ∘ fun x => (1 : F') ⊗ₜ[F] P x := by
    funext i
    simp only [Function.comp_apply, AlgEquiv.toLinearEquiv_toLinearMap, AlgEquiv.toLinearMap_apply,
      MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul, AlgHom.toLinearMap_apply]
    rfl
  rw [e]
  exact h3

variable {F F' : Type} [Field F] [Field F'] [CharZero F] {O : Subring F} {O' : Subring F'}
  {L : _root_.ChangeOfWeight.LocalDataAtP O} {Op' : Type} [CommRing Op'] {ϖp' : Op'} {Emb' : Type} [Fintype Emb'] [DecidableEq Emb']
  {τ' : Emb' → Op' →+* O'}
  (ι : F →+* F') (ι₀ : O →+* O') (hι : ∀ x, ((ι₀ x : O') : F') = ι x)
  (eE : L.Emb ≃ Emb') (lam : L.Emb → Fin L.m → ℤ) (lam' : Emb' → Fin L.m → ℤ)
  (hlam' : ∀ e i, lam' (eE e) i = lam e i) (s : ℕ) {r : ℕ}

def transportedClassicalFn (β : Fin r → (∀ e : (_root_.Finset.univ : Finset L.Emb), _root_.ChangeOfWeight.MinorMonomialLattice.Mono (wMult (lam e))) → O) (i : Fin r) :
    classicalSpace (L := mkLoc L ϖp' τ') lam' s Finset.univ :=
  ⟨∑ C, ι₀ (β i C) • clFn (L := mkLoc L ϖp' τ') lam' s _root_.Finset.univ (phiMono eE lam lam' hlam' C),
    _root_.Submodule.sum_mem _ fun C _ => _root_.Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _root_.rfl⟩)⟩

include hι in
theorem transportedClassicalFn_apply (β : Fin r → (∀ e : (_root_.Finset.univ : Finset L.Emb), _root_.ChangeOfWeight.MinorMonomialLattice.Mono (wMult (lam e))) → O) (i : Fin r)
    (p' : _root_.ChangeOfWeight.UnipotentCoordinates.Pt (mkLoc L ϖp' τ') s _root_.Finset.univ) :
    (((transportedClassicalFn (ϖp' := ϖp') (τ' := τ') ι₀ eE lam lam' hlam' s β i : _root_.ChangeOfWeight.UnipotentCoordinates.Pt (mkLoc L ϖp' τ') s _root_.Finset.univ → O') p' : O') : F') =
      ∑ C, ι (β i C) * ((clFn (L := mkLoc L ϖp' τ') lam' s _root_.Finset.univ (phiMono eE lam lam' hlam' C) p' : O') : F') := by
  simp only [transportedClassicalFn, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [_root_.ChangeOfWeight.LoCm.coe_sum']
  refine _root_.Finset.sum_congr _root_.rfl fun C _ => ?_
  rw [_root_.ChangeOfWeight.LoCm.coe_mul', hι]

include hι in
theorem linearIndependent_transportedClassicalFn [IsFractionRing O F] (hτ' : ∀ e, τ' e ϖp' ≠ 0)
    (b : Module.Basis (Fin r) O (classicalSpace lam s (_root_.Finset.univ : Finset L.Emb)))
    (β : Fin r → (∀ e : (_root_.Finset.univ : Finset L.Emb), _root_.ChangeOfWeight.MinorMonomialLattice.Mono (wMult (lam e))) → O)
    (hβ : ∀ i, ∑ C, β i C • clFn lam s _root_.Finset.univ C = (b i : _root_.ChangeOfWeight.UnipotentCoordinates.Pt L s _root_.Finset.univ → O)) :
    LinearIndependent O' (transportedClassicalFn (ϖp' := ϖp') (τ' := τ') ι₀ eE lam lam' hlam' s β) := by
  haveI : CharZero F' := ⟨fun a b h => Nat.cast_injective (ι.injective (by rw [map_natCast, map_natCast]; exact h))⟩
  let φ1 : classicalSpace lam s (_root_.Finset.univ : Finset L.Emb) →ₗ[O] (_root_.ChangeOfWeight.UnipotentCoordinates.Pt L s _root_.Finset.univ → F) :=
    (LinearMap.compLeft (Algebra.linearMap O F) (_root_.ChangeOfWeight.UnipotentCoordinates.Pt L s _root_.Finset.univ)) ∘ₗ (classicalSpace lam s _root_.Finset.univ).subtype
  have hφ1 : Function.Injective φ1 := by
    intro x y hxy
    apply _root_.Subtype.ext; funext p; apply _root_.Subtype.ext; exact congrFun hxy p
  have hb1 := b.linearIndependent.map' φ1 (LinearMap.ker_eq_bot.mpr hφ1)
  have hb2 := (LinearIndependent.iff_fractionRing O F).mp hb1
  let g : MvPolynomial (↥(_root_.Finset.univ : Finset L.Emb) × _root_.ChangeOfWeight.UnipotentCoordinates.PositiveRoot L.m) F →ₗ[F] (_root_.ChangeOfWeight.UnipotentCoordinates.Pt L s _root_.Finset.univ → F) :=
    _root_.LinearMap.pi fun p => (MvPolynomial.aeval (ptVals p)).toLinearMap
  have hg : ∀ i, g (genPoly (fun e : ↥(_root_.Finset.univ : Finset L.Emb) => wMult (lam e)) (fun C => (β i C : F))) =
      φ1 (b i) := by
    intro i; funext p
    simp only [g, LinearMap.pi_apply, AlgHom.toLinearMap_apply]
    change MvPolynomial.eval (ptVals p) _ = _
    rw [eval_ptVals_genPoly]
    show _ = (((b i : _root_.ChangeOfWeight.UnipotentCoordinates.Pt L s _root_.Finset.univ → O) p : O) : F)
    rw [← hβ i, Finset.sum_apply, _root_.ChangeOfWeight.LoCm.coe_sum']
    refine _root_.Finset.sum_congr _root_.rfl fun C _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, _root_.ChangeOfWeight.LoCm.coe_mul']
  have hP : LinearIndependent F
      (fun i => genPoly (fun e : ↥(_root_.Finset.univ : Finset L.Emb) => wMult (lam e)) (fun C => (β i C : F))) := by
    refine _root_.LinearIndependent.of_comp g ?_
    have e : g ∘ (fun i => genPoly (fun e : ↥(_root_.Finset.univ : Finset L.Emb) => wMult (lam e)) (fun C => (β i C : F))) =
      φ1 ∘ b := funext hg
    rw [e]; exact hb2
  have hV := poly_ind ι (_root_.Prod.map (eUniv eE) _root_.id)
    (_root_.Function.Injective.prodMap (eUniv eE).injective Function.injective_id) _ hP
  have hV' : ∀ j, MvPolynomial.rename (_root_.Prod.map (eUniv eE) _root_.id) (_root_.MvPolynomial.map ι
      (genPoly (fun e : ↥(_root_.Finset.univ : Finset L.Emb) => wMult (lam e)) (fun C => (β j C : F)))) =
      genPoly (fun e' : ↥(_root_.Finset.univ : Finset Emb') => wMult (lam' e'))
        (fun C' => ι (β j ((phiMono eE lam lam' hlam').symm C'))) := by
    intro j
    rw [map_genPoly₂, rename_genPoly _ (fun e' : ↥(_root_.Finset.univ : Finset Emb') => wMult (lam' e')) _ (weightMult_transport_eq eE lam lam' hlam')]
    rfl
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have hpt : ∀ p' : _root_.ChangeOfWeight.UnipotentCoordinates.Pt (mkLoc L ϖp' τ') s _root_.Finset.univ, ∑ C, (∑ j, (a j : F') * ι (β j C)) *
      ((clFn (L := mkLoc L ϖp' τ') lam' s _root_.Finset.univ (phiMono eE lam lam' hlam' C) p' : O') : F') = 0 := by
    intro p'
    have h1 := congrArg (fun f : classicalSpace (L := mkLoc L ϖp' τ') lam' s _root_.Finset.univ =>
      (((f : _root_.ChangeOfWeight.UnipotentCoordinates.Pt (mkLoc L ϖp' τ') s _root_.Finset.univ → O') p' : O') : F')) ha
    simp only [Submodule.coe_sum, _root_.Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ZeroMemClass.coe_zero, Pi.zero_apply] at h1
    rw [_root_.ChangeOfWeight.LoCm.coe_sum'] at h1
    simp only [_root_.ChangeOfWeight.LoCm.coe_mul', transportedClassicalFn_apply ι ι₀ hι] at h1
    rw [← h1]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine _root_.Finset.sum_congr _root_.rfl fun j _ => _root_.Finset.sum_congr _root_.rfl fun C _ => ?_
    ring
  have hA := genPoly_eq_zero (L := mkLoc L ϖp' τ') lam' hτ'
    (fun C' => ∑ j ∈ _root_.Finset.univ, (a j : F') * (fun j C' => ι (β j ((phiMono eE lam lam' hlam').symm C'))) j C')
    (fun p' => by
      rw [← (phiMono eE lam lam' hlam').sum_comp]
      simpa only [Equiv.symm_apply_apply] using hpt p')
  rw [genPoly_sum_mul] at hA
  simp only [← hV'] at hA
  have := Fintype.linearIndependent_iff.mp hV (fun j => (a j : F')) hA i
  exact_mod_cast this

end NonPolarizableAndCovers.ClassicalFunctionSpan

open Matrix ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.LoFn ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LoCm NonPolarizableAndCovers.GenericUnitriangularPolynomial NonPolarizableAndCovers.LocalDatumIwahoriGenerators NonPolarizableAndCovers.ClassicalFunctionSpan

namespace NonPolarizableAndCovers.ClassicalFunctionSpan

variable {F F' : Type} [Field F] [Field F'] [CharZero F] {O : Subring F} {O' : Subring F'}
  {L : _root_.ChangeOfWeight.LocalDataAtP O} {Op' : Type} [CommRing Op'] {ϖp' : Op'} {Emb' : Type} [Fintype Emb'] [DecidableEq Emb']
  {τ' : Emb' → Op' →+* O'}
  (ι : F →+* F') (ι₀ : O →+* O') (hι : ∀ x, ((ι₀ x : O') : F') = ι x)
  (eE : L.Emb ≃ Emb') (lam : L.Emb → Fin L.m → ℤ) (lam' : Emb' → Fin L.m → ℤ)
  (hlam' : ∀ e i, lam' (eE e) i = lam e i) (s : ℕ) {r : ℕ}

include hι in
theorem clFn_span (hτ : ∀ e, L.τ e L.ϖp ≠ 0)
    (b : Module.Basis (Fin r) O (classicalSpace lam s (_root_.Finset.univ : Finset L.Emb)))
    (β : Fin r → (∀ e : (_root_.Finset.univ : Finset L.Emb), _root_.ChangeOfWeight.MinorMonomialLattice.Mono (wMult (lam e))) → O)
    (hβ : ∀ i, ∑ C, β i C • clFn lam s _root_.Finset.univ C = (b i : _root_.ChangeOfWeight.UnipotentCoordinates.Pt L s _root_.Finset.univ → O))
    (C : ∀ e : (_root_.Finset.univ : Finset L.Emb), _root_.ChangeOfWeight.MinorMonomialLattice.Mono (wMult (lam e))) :
    clFn (L := mkLoc L ϖp' τ') lam' s _root_.Finset.univ (phiMono eE lam lam' hlam' C) =
      ∑ i, ι₀ (b.repr ⟨clFn lam s _root_.Finset.univ C, Submodule.subset_span ⟨C, _root_.rfl⟩⟩ i) •
        (transportedClassicalFn (ϖp' := ϖp') (τ' := τ') ι₀ eE lam lam' hlam' s β i : _root_.ChangeOfWeight.UnipotentCoordinates.Pt (mkLoc L ϖp' τ') s _root_.Finset.univ → O') := by
  set cc := b.repr ⟨clFn lam s _root_.Finset.univ C, Submodule.subset_span ⟨C, _root_.rfl⟩⟩ with hcc
  have hs := b.sum_repr ⟨clFn lam s _root_.Finset.univ C, Submodule.subset_span ⟨C, _root_.rfl⟩⟩
  have hfun : ∀ p, ((clFn lam s _root_.Finset.univ C p : O) : F) =
      ∑ i, (cc i : F) * ∑ D, (β i D : F) * ((clFn lam s _root_.Finset.univ D p : O) : F) := by
    intro p
    have h1 := congrArg (fun f : classicalSpace lam s (_root_.Finset.univ : Finset L.Emb) =>
      (((f : _root_.ChangeOfWeight.UnipotentCoordinates.Pt L s _root_.Finset.univ → O) p : O) : F)) hs
    simp only [Submodule.coe_sum, _root_.Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
    rw [← h1, _root_.ChangeOfWeight.LoCm.coe_sum']
    refine _root_.Finset.sum_congr _root_.rfl fun i _ => ?_
    rw [_root_.ChangeOfWeight.LoCm.coe_mul', ← hβ i, Finset.sum_apply, _root_.ChangeOfWeight.LoCm.coe_sum']
    congr 1
  have hrel : ∀ p, ∑ D, ((if D = C then 1 else 0) - ∑ i, (cc i : F) * (β i D : F)) *
      ((clFn lam s _root_.Finset.univ D p : O) : F) = 0 := by
    intro p
    simp only [_root_.sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rw [hfun p, sub_eq_zero]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine _root_.Finset.sum_congr _root_.rfl fun D _ => _root_.Finset.sum_congr _root_.rfl fun i _ => ?_
    ring
  funext p'
  apply _root_.Subtype.ext
  have ht := _root_.NonPolarizableAndCovers.LocalDatumIwahoriGenerators.transfer ϖp' τ' eE lam lam' hlam' hτ ι _ hrel p'
  simp only [map_sub, _root_.map_sum, map_mul, _root_.sub_mul, Finset.sum_sub_distrib, apply_ite ι, map_one, _root_.map_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at ht
  rw [sub_eq_zero] at ht
  rw [ht, Finset.sum_apply, _root_.ChangeOfWeight.LoCm.coe_sum']
  simp only [Pi.smul_apply, smul_eq_mul, _root_.ChangeOfWeight.LoCm.coe_mul', hι, transportedClassicalFn_apply ι ι₀ hι, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine _root_.Finset.sum_congr _root_.rfl fun D _ => _root_.Finset.sum_congr _root_.rfl fun i _ => ?_
  ring

include hι in
theorem span_transportedClassicalFn (hτ : ∀ e, L.τ e L.ϖp ≠ 0)
    (b : Module.Basis (Fin r) O (classicalSpace lam s (_root_.Finset.univ : Finset L.Emb)))
    (β : Fin r → (∀ e : (_root_.Finset.univ : Finset L.Emb), _root_.ChangeOfWeight.MinorMonomialLattice.Mono (wMult (lam e))) → O)
    (hβ : ∀ i, ∑ C, β i C • clFn lam s _root_.Finset.univ C = (b i : _root_.ChangeOfWeight.UnipotentCoordinates.Pt L s _root_.Finset.univ → O)) :
    ⊤ ≤ _root_.Submodule.span O' (_root_.Set.range (transportedClassicalFn (ϖp' := ϖp') (τ' := τ') ι₀ eE lam lam' hlam' s β)) := by
  rintro ⟨f, hf⟩ -
  obtain ⟨γc, hγc⟩ := (Submodule.mem_span_range_iff_exists_fun O').1 hf
  let cc : (∀ e : (_root_.Finset.univ : Finset L.Emb), _root_.ChangeOfWeight.MinorMonomialLattice.Mono (wMult (lam e))) → Fin r → O := fun C =>
    b.repr ⟨clFn lam s _root_.Finset.univ C, Submodule.subset_span ⟨C, _root_.rfl⟩⟩
  have hx : (⟨f, hf⟩ : classicalSpace (L := mkLoc L ϖp' τ') lam' s _root_.Finset.univ) =
      ∑ i, (∑ C, γc (phiMono eE lam lam' hlam' C) * ι₀ (cc C i)) • transportedClassicalFn (ϖp' := ϖp') (τ' := τ') ι₀ eE lam lam' hlam' s β i := by
    apply _root_.Subtype.ext
    simp only [Submodule.coe_sum, _root_.Submodule.coe_smul]
    rw [← hγc, ← (phiMono eE lam lam' hlam').sum_comp]
    simp only [clFn_span ι ι₀ hι eE lam lam' hlam' s hτ b β hβ, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
  rw [hx]
  exact _root_.Submodule.sum_mem _ fun i _ => _root_.Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, _root_.rfl⟩)

end NonPolarizableAndCovers.ClassicalFunctionSpan


end
end
section

open ChangeOfWeight Classicality CategoryTheory MvPolynomial
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace ModuleTransportFunctors
section
variable {A Γ 𝒢 𝒢' σ σ' : Type} [CommRing A] [Group Γ] [Group 𝒢] [Group 𝒢'] {R : Type} [CommRing R]
  (P : HeckeMonoidDatum Γ 𝒢 σ) (P' : HeckeMonoidDatum Γ 𝒢' σ') (θ : P.Δ →* P'.Δ)

def restrictFiniteModule (N : FiniteCoefficientModule A P'.Δ) : FiniteCoefficientModule A P.Δ where
  X := N.X
  fin := N.fin
  act := N.act.comp θ

variable {P P' θ} (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (g : 𝒢 ≃* 𝒢') (N : FiniteCoefficientModule A P'.Δ)
  (hK : ∀ x, g x ∈ P'.K ↔ x ∈ P.K) (hθ : ∀ δ, (θ δ : 𝒢') = g δ)

def trF : IndS P F (restrictFiniteModule P P' θ N) →+ IndS P' F N where
  toFun f := ⟨fun x => f.1 (g.symm x), fun k hk x => by
    have hk' : g.symm k ∈ P.K := (hK _).1 (by simpa using hk)
    have e : θ ⟨g.symm k, P.le _ hk'⟩ = ⟨k, P'.le k hk⟩ := Subtype.ext (by rw [hθ]; simp)
    have := f.2 (g.symm k) hk' (g.symm x)
    show fm F (N.act ⟨k, _⟩) (f.1 (g.symm (x * k))) = f.1 (g.symm x)
    rw [map_mul, ← e]; exact this⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def trG : IndS P' F N →+ IndS P F (restrictFiniteModule P P' θ N) where
  toFun f := ⟨fun x => f.1 (g x), fun k hk x => by
    have hk' : g k ∈ P'.K := (hK _).2 hk
    have e : θ ⟨k, P.le _ hk⟩ = ⟨g k, P'.le _ hk'⟩ := Subtype.ext (by rw [hθ])
    have := f.2 (g k) hk' (g x)
    show fm F (N.act (θ ⟨k, _⟩)) (f.1 (g (x * k))) = f.1 (g x)
    rw [map_mul, e]; exact this⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem transportInv_transport (f) : trG F g N hK hθ (trF F g N hK hθ f) = f := Subtype.ext (funext fun x => by
  show f.1 (g.symm (g x)) = f.1 x; rw [MulEquiv.symm_apply_apply])
theorem transport_transportInv (f) : trF F g N hK hθ (trG F g N hK hθ f) = f := Subtype.ext (funext fun x => by
  show f.1 (g (g.symm x)) = f.1 x; rw [MulEquiv.apply_symm_apply])
theorem transport_smul (r : R) (f) : trF F g N hK hθ (r • f) = r • trF F g N hK hθ f := rfl
theorem transportInv_smul (r : R) (f) : trG F g N hK hθ (r • f) = r • trG F g N hK hθ f := rfl

theorem cosetRep_unique₂ {𝒢₀ σ₀ : Type} [Group 𝒢₀] (Q : HeckeMonoidDatum Γ 𝒢₀ σ₀) (b : σ₀) (w k : 𝒢₀) (hk : k ∈ Q.K)
    (hw : w⁻¹ * (k * Q.t b) ∈ Q.K) {z₁ z₂ : Q.Δ} (h₁ : z₁ ∈ Q.rep b) (h₂ : z₂ ∈ Q.rep b) (e₁ : (z₁ : 𝒢₀)⁻¹ * w ∈ Q.K)
    (e₂ : (z₂ : 𝒢₀)⁻¹ * w ∈ Q.K) : z₁ = z₂ :=
  (Q.uniq b k hk).unique
    ⟨h₁, by rw [show (z₁ : 𝒢₀)⁻¹ * (k * Q.t b) = ((z₁ : 𝒢₀)⁻¹ * w) * (w⁻¹ * (k * Q.t b)) by group]; exact mul_mem e₁ hw⟩
    ⟨h₂, by rw [show (z₂ : 𝒢₀)⁻¹ * (k * Q.t b) = ((z₂ : 𝒢₀)⁻¹ * w) * (w⁻¹ * (k * Q.t b)) by group]; exact mul_mem e₂ hw⟩

theorem exRep (hK : ∀ x, g x ∈ P'.K ↔ x ∈ P.K) (c : σ → σ') (ht : ∀ a, (P'.t (c a) : 𝒢') = g (P.t a)) (a : σ) (y : P.Δ) (hy : y ∈ P.rep a) :
    ∃ z ∈ P'.rep (c a), (z : 𝒢')⁻¹ * g y ∈ P'.K := by
  obtain ⟨k₁, h₁, k₂, h₂, e⟩ := P.dc a y hy
  obtain ⟨z, ⟨hz, hz'⟩, -⟩ := P'.uniq (c a) (g k₁) ((hK k₁).2 h₁)
  refine ⟨z, hz, ?_⟩
  have : (z : 𝒢')⁻¹ * g y = (z : 𝒢')⁻¹ * (g k₁ * P'.t (c a)) * g k₂ := by rw [e, map_mul, map_mul, ht]; group
  rw [this]; exact mul_mem hz' ((hK k₂).2 h₂)

theorem transport_indU (c : σ → σ') (ht : ∀ a, (P'.t (c a) : 𝒢') = g (P.t a)) (a : σ) (f : IndS P F (restrictFiniteModule P P' θ N)) :
    trF F g N hK hθ (indU P F (restrictFiniteModule P P' θ N) a f) = indU P' F N (c a) (trF F g N hK hθ f) :=
  Subtype.ext (funext fun x => by
    show ∑ y ∈ P.rep a, fm F (N.act (θ y)) (f.1 (g.symm x * y)) = ∑ z ∈ P'.rep (c a), fm F (N.act z) (f.1 (g.symm (x * z)))
    choose! s hs using fun y hy => exRep g hK c ht a y hy
    refine Finset.sum_bij (fun y _ => s y) (fun y hy => (hs y hy).1) ?_ ?_ ?_
    · intro y₁ h₁ y₂ h₂ e
      obtain ⟨k₁, hk₁, k₂, hk₂, e₁⟩ := P.dc a y₁ h₁
      refine cosetRep_unique₂ P a (y₁ : 𝒢) k₁ hk₁ ?_ h₁ h₂ (by rw [inv_mul_cancel]; exact one_mem _) ?_
      · rw [e₁, show (k₁ * P.t a * k₂ : 𝒢)⁻¹ * (k₁ * P.t a) = k₂⁻¹ by group]; exact inv_mem hk₂
      · refine (hK _).1 ?_
        have := mul_mem (inv_mem (hs y₂ h₂).2) (hs y₁ h₁).2
        rw [e, show ((s y₂ : 𝒢')⁻¹ * g y₂)⁻¹ * ((s y₂ : 𝒢')⁻¹ * g y₁) = g ((y₂ : 𝒢)⁻¹ * y₁) by
          rw [map_mul, map_inv]; group] at this
        exact this
    · intro z hz
      obtain ⟨k₁, hk₁, k₂, hk₂, e⟩ := P'.dc (c a) z hz
      obtain ⟨y, ⟨hy, hy'⟩, -⟩ := P.uniq a (g.symm k₁) ((hK _).1 (by simpa using hk₁))
      have hw : (g y)⁻¹ * (k₁ * P'.t (c a)) ∈ P'.K := by
        rw [show (g y)⁻¹ * (k₁ * P'.t (c a)) = g ((y : 𝒢)⁻¹ * (g.symm k₁ * P.t a)) by
          rw [map_mul, map_inv, map_mul, ht, MulEquiv.apply_symm_apply]]
        exact (hK _).2 hy'
      refine ⟨y, hy, cosetRep_unique₂ P' (c a) (g y) k₁ hk₁ hw (hs y hy).1 hz (hs y hy).2 ?_⟩
      rw [show (z : 𝒢')⁻¹ * g y = ((z : 𝒢')⁻¹ * (k₁ * P'.t (c a))) * ((g y)⁻¹ * (k₁ * P'.t (c a)))⁻¹ by group]
      refine mul_mem ?_ (inv_mem hw)
      rw [e, show (k₁ * P'.t (c a) * k₂ : 𝒢')⁻¹ * (k₁ * P'.t (c a)) = k₂⁻¹ by group]; exact inv_mem hk₂
    · intro y hy
      have h : ((θ y : 𝒢'))⁻¹ * (s y) ∈ P'.K := by
        rw [hθ]; simpa using inv_mem (hs y hy).2
      have := induced_act_eq_of_coset P' F N (trF F g N hK hθ f) x (θ y) (s y) h
      refine Eq.trans ?_ this.symm
      show _ = fm F (N.act (θ y)) (f.1 (g.symm (x * (θ y : 𝒢'))))
      rw [map_mul, hθ, MulEquiv.symm_apply_apply])

theorem transport_indA (c : σ → σ') (ht : ∀ a, (P'.t (c a) : 𝒢') = g (P.t a)) (p : MvPolynomial σ R) (f : IndS P F (restrictFiniteModule P P' θ N)) :
    trF F g N hK hθ (indA P F (restrictFiniteModule P P' θ N) p f) = indA P' F N (rename c p) (trF F g N hK hθ f) := by
  induction p using MvPolynomial.induction_on generalizing f with
  | C r =>
    rw [rename_C, show (C r : MvPolynomial σ R) = algebraMap R _ r from rfl,
      show (C r : MvPolynomial σ' R) = algebraMap R _ r from rfl, AlgHom.commutes, AlgHom.commutes,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply]
    rfl
  | add p q hp hq =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hp, hq]
  | mul_X p a hp =>
    rw [map_mul, map_mul, rename_X, map_mul, Module.End.mul_apply, Module.End.mul_apply, indA_X, indA_X, hp,
      transport_indU F g N hK hθ c ht]

theorem transportInv_indA (c : σ → σ') (ht : ∀ a, (P'.t (c a) : 𝒢') = g (P.t a)) (p : MvPolynomial σ R) (f : IndS P' F N) :
    trG F g N hK hθ (indA P' F N (rename c p) f) = indA P F (restrictFiniteModule P P' θ N) p (trG F g N hK hθ f) := by
  conv_lhs => rw [← transport_transportInv F g N hK hθ f, ← transport_indA F g N hK hθ c ht]
  exact transportInv_transport F g N hK hθ _

theorem transport_indG (hι : ∀ γ, P'.ι γ = g (P.ι γ)) (γ : Γ) (f : IndS P F (restrictFiniteModule P P' θ N)) :
    trF F g N hK hθ (inducedLeftTranslation P F (restrictFiniteModule P P' θ N) γ f) = inducedLeftTranslation P' F N γ (trF F g N hK hθ f) :=
  Subtype.ext (funext fun x => by
    show (F.obj (ModuleCat.of A N.X)).ρ γ (f.1 (P.ι γ⁻¹ * g.symm x)) =
      (F.obj (ModuleCat.of A N.X)).ρ γ (f.1 (g.symm (P'.ι γ⁻¹ * x)))
    rw [map_mul, hι, MulEquiv.symm_apply_apply])

theorem transportInv_indG (hι : ∀ γ, P'.ι γ = g (P.ι γ)) (γ : Γ) (f : IndS P' F N) :
    trG F g N hK hθ (inducedLeftTranslation P' F N γ f) = inducedLeftTranslation P F (restrictFiniteModule P P' θ N) γ (trG F g N hK hθ f) := by
  conv_lhs => rw [← transport_transportInv F g N hK hθ f, ← transport_indG F g N hK hθ hι]
  exact transportInv_transport F g N hK hθ _

theorem transport_indMap {N₁ N₂ : FiniteCoefficientModule A P'.Δ} (φ : FiniteCoefficientModule.Hom N₁ N₂) (φr : FiniteCoefficientModule.Hom (restrictFiniteModule P P' θ N₁) (restrictFiniteModule P P' θ N₂))
    (h : φr.1 = φ.1) (f : IndS P F (restrictFiniteModule P P' θ N₁)) :
    trF F g N₂ hK hθ ((indMap P F φr).hom f) = (indMap P' F φ).hom (trF F g N₁ hK hθ f) :=
  Subtype.ext (funext fun x => by
    show fm F φr.1 (f.1 (g.symm x)) = fm F φ.1 (f.1 (g.symm x))
    rw [h]; rfl)

end
end ModuleTransportFunctors
end NonPolarizableAndCovers
end
end
section

open ChangeOfWeight Classicality Filter

noncomputable section
namespace NonPolarizableAndCovers
namespace TowerMapFunctoriality
section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}

theorem hmap_comp_apply (𝔇 : PatchedFunctor A Δ Tp U) (n : ℕ) {a b c : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (g : FiniteCoefficientModule.Hom b c)
    (j : ℕ) (ha : (𝔇.I ^ 𝔇.κ n • ⊤ : Submodule A a.X) = ⊥) (hb : (𝔇.I ^ 𝔇.κ n • ⊤ : Submodule A b.X) = ⊥)
    (hc : (𝔇.I ^ 𝔇.κ n • ⊤ : Submodule A c.X) = ⊥) (v : (𝔇.D n a).H j) :
    (𝔇.map n g).hmap j ((𝔇.map n f).hmap j v) = (𝔇.map n (g.comp f)).hmap j v := by
  induction v using Submodule.Quotient.induction_on with
  | H w => exact congrArg Submodule.Quotient.mk (Subtype.ext (𝔇.map_comp n f g j w.1 ha hb hc).symm)

theorem ultraproductMap_comp_apply (𝔇 : PatchedFunctor A Δ Tp U) {a b c : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (g : FiniteCoefficientModule.Hom b c)
    (j : ℕ) (v : UPr U 𝔇.H (fun n => (𝔇.D n a).H j)) :
    Pk.plainUltraproductMap 𝔇 g j (Pk.plainUltraproductMap 𝔇 f j v) = Pk.plainUltraproductMap 𝔇 (g.comp f) j v := by
  induction v using Submodule.Quotient.induction_on with
  | H x =>
    refine (Submodule.Quotient.eq _).2 ?_
    show ∀ᶠ n in (U : Filter ℕ), _
    filter_upwards [Classicality.ConeCohomologyFunctoriality.killEv 𝔇 a, Classicality.ConeCohomologyFunctoriality.killEv 𝔇 b, Classicality.ConeCohomologyFunctoriality.killEv 𝔇 c] with n ha hb hc
    exact sub_eq_zero.2 (hmap_comp_apply 𝔇 n f g j ha hb hc (x n))

end

section
variable {A Γ 𝒢 Δ Tp Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [Monoid Δ] [One Tp] [MulAction Γ Y]
  {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] {𝒳 : PrimeToPFunctor A Γ U R} {P : HeckeMonoidDatum Γ 𝒢 Tp} {𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y}
  {e : P.Δ ≃* Δ} {𝔇 : PatchedFunctor A Δ Tp U} {φ : ∀ n, MvPolynomial Tp (R n) ≃+* 𝔇.H n}
  {ε : ∀ n (a : FiniteCoefficientModule A Δ) j, (cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a))).X j ≃+ (𝔇.D n a).X j}

theorem baseS_hmap_bijective (hP : IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε) (n : ℕ) (a : FiniteCoefficientModule A Δ) (j : ℕ) :
    Function.Bijective ((Classicality.LevelNaturality.patchedSemilinearComparison hP n a).hmap j) :=
  Classicality.SemilinearComplexMap.SMap.semilinear_cohomologyMap_bijective _ (fun j => (ε n a j).bijective) j

def phiD (hP : IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε) (M : ProfiniteCoefficientModule A Δ) (j i : ℕ) :
    (𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).UltraproductCohomology₂ U j i →ₛₗ[(RingEquiv.piCongrRight φ).toRingHom]
      UPr U 𝔇.H (fun n => (𝔇.D n (M.q i)).H j) :=
  Classicality.SemilinearUltraproductMap.upS (X := fun n => Classicality.ComplexCohomology ((𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).X n i) j) U φ
    (fun n => (Classicality.LevelNaturality.patchedSemilinearComparison hP n (M.q i)).hmap j)

theorem depthMap_bijective (hP : IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε) (M : ProfiniteCoefficientModule A Δ) (j i : ℕ) :
    Function.Bijective (phiD hP M j i) :=
  Classicality.SemilinearUltraproductMap.semilinearUltraproductMap_bijective (X := fun n => Classicality.ComplexCohomology ((𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).X n i) j) U φ
    (fun n => (Classicality.LevelNaturality.patchedSemilinearComparison hP n (M.q i)).hmap j) fun n => baseS_hmap_bijective hP n (M.q i) j

theorem levelNat (hP : IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε) (M : ProfiniteCoefficientModule A Δ) (n : ℕ) {i i' : ℕ} (h : i ≤ i') (j : ℕ)
    (v : Classicality.ComplexCohomology ((𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).X n i') j) :
    (Classicality.LevelNaturality.patchedSemilinearComparison hP n (M.q i)).hmap j (Classicality.hm ((𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).tr n h) j v) =
      (𝔇.map n (quotientTransition M h)).hmap j ((Classicality.LevelNaturality.patchedSemilinearComparison hP n (M.q i')).hmap j v) :=
  Classicality.SemilinearComplexMap.SMap.semilinear_cohomologyMap_naturality _ _ _ _ (Classicality.LevelNaturality.baseNat hP M n h) j v

theorem depthMap_naturality (hP : IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε) (M : ProfiniteCoefficientModule A Δ) (j : ℕ) {i i' : ℕ} (h : i ≤ i')
    (x : (𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).UltraproductCohomology₂ U j i') :
    phiD hP M j i (Classicality.upH U (fun n => (𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).tr n h) j x) =
      Pk.plainUltraproductMap 𝔇 (quotientTransition M h) j (phiD hP M j i' x) :=
  Classicality.SemilinearUltraproductMap.semilinearUltraproductMap_naturality (X := fun n => Classicality.ComplexCohomology ((𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).X n i') j)
    (Y := fun n => Classicality.ComplexCohomology ((𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).X n i) j) U φ
    (fun n => (Classicality.LevelNaturality.patchedSemilinearComparison hP n (M.q i')).hmap j) (fun n => (Classicality.LevelNaturality.patchedSemilinearComparison hP n (M.q i)).hmap j)
    (fun n => Classicality.hm ((𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).tr n h) j)
    (fun n => (𝔇.map n (quotientTransition M h)).hmap j) (fun n v => levelNat hP M n h j v) x

end
end TowerMapFunctoriality
end NonPolarizableAndCovers
end
end
section

open ChangeOfWeight Classicality Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace SeriesActionBaseChange
open LimitCohomologyAdditive LevelwiseBaseChange CoefficientChangeSpanning
section
variable {Γ 𝒢 σ B G : Type} [Group Γ] [Group 𝒢] [CommRing B] [Group G] (P : HeckeMonoidDatum Γ 𝒢 σ)
def productMonoidDatum (G : Type) [Group G] : HeckeMonoidDatum Γ (𝒢 × G) Empty where
  ι := 1
  K := ⊥
  Δ := P.Δ.prod ⊤
  le k hk := by rw [Subgroup.mem_bot.1 hk]; exact one_mem _
  t a := a.elim
  rep a := a.elim
  dc a := a.elim
  uniq a := a.elim
  comm a := a.elim
variable {P}
structure CommutingGroupAction (G : Type) [Group G] (M : ProfiniteCoefficientModule B P.Δ) : Type where
  μ : G →* Module.End B M.X
  commuteAct : ∀ g δ, Commute (μ g) (M.act δ)
  fil : ∀ g i, ∀ v ∈ M.F i, μ g v ∈ M.F i
def productMonoidModule {M : ProfiniteCoefficientModule B P.Δ} (μ : CommutingGroupAction G M) : ProfiniteCoefficientModule B (productMonoidDatum P G).Δ where
  X := M.X
  act := { toFun := fun δ => μ.μ δ.1.2 * M.act ⟨δ.1.1, δ.2.1⟩
           map_one' := by
            show μ.μ 1 * M.act 1 = 1
            simp
           map_mul' := fun δ δ' => by
            show μ.μ (δ.1.2 * δ'.1.2) * M.act (⟨δ.1.1, δ.2.1⟩ * ⟨δ'.1.1, δ'.2.1⟩) = _
            rw [map_mul, map_mul]
            exact (μ.commuteAct _ _).mul_mul_mul_comm _ _ }
  F := M.F
  anti := M.anti
  stab i δ v hv := μ.fil _ i _ (M.stab i _ v hv)
  fin := M.fin
theorem act_eq_productMonoidModule_act {M : ProfiniteCoefficientModule B P.Δ} (μ : CommutingGroupAction G M) (i : ℕ) (δ : P.Δ) : (M.q i).act δ = ((productMonoidModule μ).q i).act ⟨(δ.1, 1), δ.2, trivial⟩ :=
  Submodule.linearMap_qext _ (LinearMap.ext fun v => congrArg Submodule.Quotient.mk
    (LinearMap.congr_fun (map_one μ.μ) (M.act δ v)).symm)
theorem eq_productMonoidModule_act_group {M : ProfiniteCoefficientModule B P.Δ} (μ : CommutingGroupAction G M) (i : ℕ) (g : G) (t : (M.q i).X →ₗ[B] (M.q i).X)
    (ht : ∀ v, t (Submodule.Quotient.mk v) = Submodule.Quotient.mk (μ.μ g v)) : t = ((productMonoidModule μ).q i).act ⟨(1, g), one_mem _, trivial⟩ :=
  Submodule.linearMap_qext _ (LinearMap.ext fun v => (ht v).trans (congrArg Submodule.Quotient.mk
    (congrArg (μ.μ g) (LinearMap.congr_fun (map_one M.act) v).symm)))
end
section
variable {A A' Γ 𝒢 σ Y : Type} [CommRing A] [CommRing A'] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ}
  {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)] {𝒳 : PrimeToPFunctor A Γ U R} {𝒳' : PrimeToPFunctor A' Γ U R'}
  {ρ : ∀ n, R n →+* R' n} {P : HeckeMonoidDatum Γ 𝒢 σ} {f : A →+* A'} {N : ProfiniteCoefficientModule A P.Δ} {M : ProfiniteCoefficientModule A' P.Δ} {ν : CommutingGroupAction A'ˣ N} {μ : CommutingGroupAction A'ˣ M}
theorem lvD (L : LevelwiseSemilinearMaps 𝒳 𝒳' ρ (productMonoidDatum P A'ˣ) (productMonoidModule ν) (productMonoidModule μ)) (n i : ℕ) (δ : P.Δ) :
    (∀ v : DepthQuotientValues 𝒳 P N n i, L.φ n i (fm (𝒳.F n) ((N.q i).act δ) v) = fm (𝒳'.F n) ((M.q i).act δ) (L.φ n i v)) ∧
    ∀ v : DepthQuotientValues 𝒳' P M n i, L.ψ n i (fm (𝒳'.F n) ((M.q i).act δ) v) = fm (𝒳.F n) ((N.q i).act δ) (L.ψ n i v) := by
  rw [act_eq_productMonoidModule_act ν, act_eq_productMonoidModule_act μ]
  exact ⟨L.φδ n i ⟨(δ.1, 1), δ.2, trivial⟩, L.ψδ n i ⟨(δ.1, 1), δ.2, trivial⟩⟩
def lvP (L : LevelwiseSemilinearMaps 𝒳 𝒳' ρ (productMonoidDatum P A'ˣ) (productMonoidModule ν) (productMonoidModule μ)) : LevelwiseSemilinearMaps 𝒳 𝒳' ρ P N M where
  φ := L.φ
  ψ := L.ψ
  φρ := L.φρ
  ψρ := L.ψρ
  φs := L.φs
  ψs := L.ψs
  φδ n i δ := (lvD L n i δ).1
  ψδ n i δ := (lvD L n i δ).2
  tr := L.tr
  inv := L.inv
theorem levelMap_unit_smul (L : LevelwiseSemilinearMaps 𝒳 𝒳' ρ (productMonoidDatum P A'ˣ) (productMonoidModule ν) (productMonoidModule μ)) (u : A'ˣ) (hμ : ∀ v, μ.μ u v = (u : A') • v) (h : ProfiniteCoefficientModule.Hom N N)
    (hh : ∀ v, h.1 v = ν.μ u v) (n i : ℕ) (hk : N.F i ≤ (N.F i).comap h.1) (v) :
    (lvP L).φ n i (fm (𝒳.F n) (finiteQuotientMap h hk).1 v) = 𝒳'.s n u • (lvP L).φ n i v := by
  have e1 := eq_productMonoidModule_act_group ν i u (finiteQuotientMap h hk).1 fun v => congrArg Submodule.Quotient.mk (hh v)
  have e2 := eq_productMonoidModule_act_group μ i u ((u : A') • LinearMap.id) fun v => congrArg Submodule.Quotient.mk (hμ v).symm
  rw [e1, ← 𝒳'.smul n (M.q i).X, e2]
  exact L.φδ n i ⟨(1, u), one_mem _, trivial⟩ v
theorem cochainValue_scalar_smul (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) {n : ℕ} {a : FiniteCoefficientModule A' P.Δ} {j : ℕ} (c : A') (w : (cyC 𝒜 ℬ (indRep P (𝒳'.F n) a)).X j) (y g) :
    cochainValue 𝒳' P 𝒜 ℬ (𝒳'.al σ c n • w) y g = 𝒳'.s n c • cochainValue 𝒳' P 𝒜 ℬ w y g := by
  have key : ∀ t : IndS P (𝒳'.F n) a, indA P (𝒳'.F n) a (MvPolynomial.C (𝒳'.s n c)) t = 𝒳'.s n c • t := by
    intro t
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Module.algebraMap_end_apply]
  exact congrArg (fun t : IndS P (𝒳'.F n) a => t.1 g) (key _)
theorem l_unit (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (L : LevelwiseSemilinearMaps 𝒳 𝒳' ρ (productMonoidDatum P A'ˣ) (productMonoidModule ν) (productMonoidModule μ)) (u : A'ˣ) (hμ : ∀ v, μ.μ u v = (u : A') • v)
    (h : ProfiniteCoefficientModule.Hom N N) (hh : ∀ v, h.1 v = ν.μ u v) (j : ℕ) (x : LimitCohomology 𝒳 𝒜 ℬ N j) :
    UltraproductTowerIso.limitCohomologyEquiv (TowerIsoLift.evIsoOf 𝒜 ℬ (lvP L)) j (hmL 𝒳 𝒜 ℬ h j x) = 𝒳'.al σ u • UltraproductTowerIso.limitCohomologyEquiv (TowerIsoLift.evIsoOf 𝒜 ℬ (lvP L)) j x := by
  refine Subtype.ext (funext fun i => ?_)
  have hk : N.F i ≤ (N.F i).comap h.1 := fun v hv => Submodule.mem_comap.2 (by
    have := ν.fil u i v hv
    rwa [← hh] at this)
  show UltraproductTowerIso.upA (R := fun n => MvPolynomial σ (R n)) (R' := fun n => MvPolynomial σ (R' n)) U (fun n => UltraproductTowerIso.eF (TowerIsoLift.evIsoOf 𝒜 ℬ (lvP L)) n i j) ((hmL 𝒳 𝒜 ℬ h j x).1 i) =
    𝒳'.al σ u • UltraproductTowerIso.upA (R := fun n => MvPolynomial σ (R n)) (R' := fun n => MvPolynomial σ (R' n)) U (fun n => UltraproductTowerIso.eF (TowerIsoLift.evIsoOf 𝒜 ℬ (lvP L)) n i j) (x.1 i)
  rw [limitCohomologyMap_val 𝒳 𝒜 ℬ h j x i i hk]
  induction x.1 i using Submodule.Quotient.induction_on with
  | H v =>
    refine (congrArg Submodule.Quotient.mk (funext fun n => ?_)).trans (Submodule.Quotient.mk_smul _ _ _)
    show UltraproductTowerIso.eF (TowerIsoLift.evIsoOf 𝒜 ℬ (lvP L)) n i j (hm (cmp 𝒳 P 𝒜 ℬ n (finiteQuotientMap h hk)) j (v n)) =
      𝒳'.al σ u n • UltraproductTowerIso.eF (TowerIsoLift.evIsoOf 𝒜 ℬ (lvP L)) n i j (v n)
    induction v n using Submodule.Quotient.induction_on with
    | H w =>
      refine (congrArg Submodule.Quotient.mk (Subtype.ext ?_)).trans (Submodule.Quotient.mk_smul _ _ _)
      refine val_ext 𝒳' P 𝒜 ℬ _ _ fun y g => Eq.trans ?_ (cochainValue_scalar_smul 𝒜 ℬ _ _ y g).symm
      show (lvP L).φ n i (cochainValue 𝒳 P 𝒜 ℬ ((cmp 𝒳 P 𝒜 ℬ n (finiteQuotientMap h hk)).f j w.1) y g) = 𝒳'.s n u • (lvP L).φ n i (cochainValue 𝒳 P 𝒜 ℬ w.1 y g)
      exact (congrArg ((lvP L).φ n i) (cmp_val 𝒳 P 𝒜 ℬ n (finiteQuotientMap h hk) j w.1 y g)).trans (levelMap_unit_smul L u hμ h hh n i hk _)
def mulH (f : A →+* A') (M : ProfiniteCoefficientModule A' P.Δ) (u : A') : ProfiniteCoefficientModule.Hom (profiniteRestrictScalars f M) (profiniteRestrictScalars f M) :=
  ⟨{ toFun := fun v : M.X => u • v, map_add' := fun v w : M.X => smul_add u v w, map_smul' := fun a (v : M.X) => smul_comm u (f a) v },
    fun δ (v : M.X) => ((M.act δ).map_smul u v).symm, fun i => ⟨i, fun v hv => (M.F i).smul_mem u hv⟩⟩
def unitsAction (M : ProfiniteCoefficientModule A' P.Δ) : CommutingGroupAction A'ˣ M where
  μ := (algebraMap A' (Module.End A' M.X)).toMonoidHom.comp (Units.coeHom A')
  commuteAct g δ := Algebra.commutes (g : A') (M.act δ)
  fil g i v hv := (M.F i).smul_mem (g : A') hv
def unitsActionRestrict (f : A →+* A') (M : ProfiniteCoefficientModule A' P.Δ) : CommutingGroupAction A'ˣ (profiniteRestrictScalars f M) where
  μ := { toFun := fun u => (mulH f M u).1, map_one' := LinearMap.ext fun v : M.X => one_smul A' v
         map_mul' := fun u w => LinearMap.ext fun v : M.X => mul_smul (u : A') (w : A') v }
  commuteAct g δ := LinearMap.ext fun v => (mulH f M g).2.1 δ v
  fil g i v hv := (M.F i).smul_mem (g : A') hv
theorem l_all [IsLocalRing A'] (hL : T.TwLaw) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (L : LevelwiseSemilinearMaps 𝒳 𝒳' ρ (productMonoidDatum P A'ˣ) (productMonoidModule (unitsActionRestrict f M)) (productMonoidModule (unitsAction M))) (j : ℕ) :
    ∃ ε : LimitCohomology 𝒳 𝒜 ℬ (profiniteRestrictScalars f M) j ≃+ LimitCohomology 𝒳' 𝒜 ℬ M j, (∀ b x, ε (b • x) = piMvPolynomialMap σ ρ b • ε x) ∧
      ∀ u x, ε (hmL 𝒳 𝒜 ℬ (mulH f M u) j x) = 𝒳'.al σ u • ε x := by
  refine ⟨UltraproductTowerIso.limitCohomologyEquiv (TowerIsoLift.evIsoOf 𝒜 ℬ (lvP L)) j, UltraproductTowerIso.lEq_s _ j, fun u x => ?_⟩
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self u with ⟨u, rfl⟩ | ⟨w, hw⟩
  · exact l_unit 𝒜 ℬ L u (fun _ => rfl) _ (fun _ => rfl) j x
  · have h1 := l_unit 𝒜 ℬ L w (fun _ => rfl) (mulH f M w) (fun _ => rfl) j x
    have h2 := limitCohomologyMap_add 𝒳 𝒜 ℬ (mulH f M u) (mulH f M w) (mulH f M 1) (fun v : M.X => by
      show (1 : A') • v = u • v + (w : A') • v
      rw [← add_smul, hw, add_sub_cancel]) j x
    rw [limitCohomologyMap_id 𝒳 𝒜 ℬ hL _ (fun v : M.X => one_smul A' v)] at h2
    have h3 := congrArg (UltraproductTowerIso.limitCohomologyEquiv (TowerIsoLift.evIsoOf 𝒜 ℬ (lvP L)) j) h2
    rw [map_add, h1, hw, map_sub, map_one, sub_smul, one_smul] at h3
    rw [add_sub_left_comm, left_eq_add, sub_eq_zero] at h3
    exact h3
end
section
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ} {ℋ : Type} [Group ℋ]
  {𝒬 : GlobalLevelData Λ m ℋ} {O O' A A' : Type} [CommRing O] [CommRing O'] [CommRing A] [CommRing A'] [Algebra O A] [Algebra O' A'] {J : Ideal A}
  {J' : Ideal A'} {Γ Z : Type} [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] {η : Fin q → A} {η' : Fin q → A'}
theorem bcS [IsLocalRing A'] (hL : T.TwLaw) (hB : BaseChangeLevelwiseMaps) (Pk : CochainPackage 𝒬 J Γ Z η (cStd O q m)) (Pk' : CochainPackage 𝒬 J' Γ Z η' (cStd O' q m))
    (f : A →+* A') (hη : ∀ i, f (η i) = η' i) (hJ : J ≤ J'.comap f) {ρ} (hρ : 𝒬.IsCoeffBaseChange J J' f ρ) {𝒢 σ Y : Type} [Group 𝒢] [MulAction Γ Y]
    (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (M : ProfiniteCoefficientModule A' P.Δ) (hN : IsTopologicallyNilpotentOn J' M) (j : ℕ) :
    ∃ ε : LimitCohomology Pk.𝒟 𝒜 ℬ (profiniteRestrictScalars f M) j ≃+ LimitCohomology Pk'.𝒟 𝒜 ℬ M j, (∀ b x, ε (b • x) = piMvPolynomialMap σ ρ b • ε x) ∧
      ∀ u x, ε (hmL Pk.𝒟 𝒜 ℬ (mulH f M u) j x) = Pk'.𝒟.al σ u • ε x := by
  obtain ⟨Q, hQ⟩ := recast (η' := η) (c' := cStd ℤ q m) Pk rfl (p_std η)
  obtain ⟨Q', hQ'⟩ := recast (η' := f.toIntAlgHom ∘ η) (c' := cStd ℤ q m) Pk' (funext hη) (p_std η')
  have K := hB ℤ A Γ F ℋ Z l q m q U Λ 𝒬 J η _ Q A' J' f.toIntAlgHom Q' hJ ρ hρ _ _ (productMonoidDatum P A'ˣ) (productMonoidModule (unitsActionRestrict f M)) (productMonoidModule (unitsAction M))
    (AddEquiv.refl _) hN (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => Iff.rfl
  rw [hQ, hQ'] at K
  exact l_all hL 𝒜 ℬ K.some j
theorem mapP_scalar {f : A →+* A'} {ρ : ∀ n, 𝒬.WeylInvariantLevelRing J n →+* 𝒬.WeylInvariantLevelRing J' n} (h : 𝒬.IsCoeffBaseChange J J' f ρ) (Pk : CochainPackage 𝒬 J Γ Z η (cStd O q m))
    (Pk' : CochainPackage 𝒬 J' Γ Z η' (cStd O' q m)) (σ : Type) (a : A) : piMvPolynomialMap σ ρ (Pk.𝒟.al σ a) = Pk'.𝒟.al σ (f a) := funext fun n => by
  show MvPolynomial.map (ρ n) (MvPolynomial.C (Pk.𝒟.s n a)) = MvPolynomial.C (Pk'.𝒟.s n (f a))
  rw [MvPolynomial.map_C, bc_s h n _ (cochainPackage_val_s Pk n) _ (cochainPackage_val_s Pk' n)]
end
end SeriesActionBaseChange
end NonPolarizableAndCovers
end
end
section

open ChangeOfWeight Classicality Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace FinitenessCoefficientExtension
open LimitCohomologyAdditive FiniteUpToPowersNakayama MatrixPresentationFibre SeriesActionBaseChange LevelwiseBaseChange CoefficientChangeSpanning
theorem isFiniteAway_baseChange {A A₁ T T₁ N N₁ : Type} [CommRing A] [CommRing A₁] [CommRing T] [CommRing T₁] [AddCommGroup N] [Module T N]
    [AddCommGroup N₁] [Module T₁ N₁] (α : A →+* T) (β : A₁ →+* T₁) (f : A →+* A₁) (ρ : T →+* T₁) (h : ∀ a, ρ (α a) = β (f a))
    (Ψ : N →+ N₁) (hΨ : ∀ (b : T) x, Ψ (b • x) = ρ b • Ψ x) {d : ℕ} (e : Fin d → A₁) (hs : ∀ y, ∃ x : Fin d → N, y = ∑ k, β (e k) • Ψ (x k))
    (p : ℕ) (hN : IsFiniteAway α p N) : IsFiniteAway β p N₁ := by
  obtain ⟨r, y, hy⟩ := hN
  refine ⟨r, fun i => Ψ (y i), fun w => ?_⟩
  obtain ⟨x, rfl⟩ := hs w
  choose c a ha using fun k => hy (x k)
  refine ⟨∑ k, c k, fun i => ∑ k, e k * ((p : A₁) ^ (∑ j ∈ Finset.univ.erase k, c j) * f (a k i)), ?_⟩
  simp only [Finset.smul_sum, map_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 := congrArg Ψ (ha k)
  rw [hΨ, map_pow, map_natCast, map_sum] at h1
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k), pow_add, smul_comm, mul_smul, h1]
  simp only [Finset.smul_sum, hΨ, h, map_mul, map_pow, map_natCast, mul_smul]
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ} {ℋ : Type} [Group ℋ]
  {𝒬 : GlobalLevelData Λ m ℋ} {O O₁ O' A B A₁ A' : Type} [CommRing O] [CommRing O₁] [CommRing O'] [CommRing A] [CommRing B] [CommRing A₁] [CommRing A']
  [Algebra O A] [Algebra O₁ A₁] [Algebra O' A'] {J : Ideal A} {JB : Ideal B} {J₁ : Ideal A₁} {J' : Ideal A'}
  {Γ Z : Type} [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] {η : Fin q → A} {η₁ : Fin q → A₁} {η' : Fin q → A'}
  {𝒢 σ Y K : Type} [Group 𝒢] [MulAction Γ Y] [Field K] {P : HeckeMonoidDatum Γ 𝒢 σ} {r d : ℕ}
theorem exists_extension_good_point [IsLocalRing A₁] (hL : T.TwLaw) (hB : BaseChangeLevelwiseMaps) (Pk : CochainPackage 𝒬 J Γ Z η (cStd O q m)) (Pk₁ : CochainPackage 𝒬 J₁ Γ Z η₁ (cStd O₁ q m))
    (π : A →+* B) (hπ : Function.Surjective π) (φ : B →+* A₁) (hη : ∀ i, φ (π (η i)) = η₁ i) (hJ : J ≤ J₁.comap (φ.comp π))
    (hJB : JB ≤ J₁.comap φ) {ρ} (hρ : 𝒬.IsCoeffBaseChange J J₁ (φ.comp π) ρ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (a : P.Δ → Matrix (Fin r) (Fin r) A)
    {V : ProfiniteCoefficientModule A P.Δ} {ε} (hV : IsAdicMatrixModule JB a π V ε) {V₁ : ProfiniteCoefficientModule A₁ P.Δ} {ε₁} (hV₁ : IsAdicMatrixModule J₁ (fun δ => (a δ).map (φ.comp π)) (RingHom.id _) V₁ ε₁)
    (e : Fin d → A₁) (p : Fin d → A₁ →+ B) (p1 : ∀ k b x, p k (φ b * x) = b * p k x) (p2 : ∀ x, x = ∑ k, e k * φ (p k x))
    (p3 : ∀ j k, p j (e k) = if j = k then 1 else 0) (p4 : ∀ i, ∃ N, ∀ k, ∀ x ∈ J₁ ^ N, p k x ∈ JB ^ i)
    (ζ : (∀ n, MvPolynomial σ (𝒬.WeylInvariantLevelRing J n)) →+* K) (κ : A₁ →+* K) (hκ : ∀ x, ζ (Pk.𝒟.al σ x) = κ (φ (π x))) (p₀ : ℕ)
    (h : Good Pk.𝒟 𝒜 ℬ p₀ (RingHom.ker ζ) V) : ∃ ζ₁ : (∀ n, MvPolynomial σ (𝒬.WeylInvariantLevelRing J₁ n)) →+* K, ζ₁.comp (piMvPolynomialMap σ ρ) = ζ ∧
      ζ₁.comp (Pk₁.𝒟.al σ) = κ ∧ Good Pk₁.𝒟 𝒜 ℬ p₀ (RingHom.ker ζ₁) V₁ := by
  have hR : IsAdicMatrixModule J₁ a (φ.comp π) (profiniteRestrictScalars (φ.comp π) V₁) ε₁ := ⟨fun x => hV₁.smul (φ (π x)), hV₁.act, hV₁.fil⟩
  obtain ⟨ι, hι⟩ := homOf hV hR φ.toAddMonoidHom (fun x y => map_mul φ _ _) fun i => ⟨i, fun y hy => by
    have := Ideal.mem_map_of_mem φ hy
    rw [Ideal.map_pow] at this
    exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 hJB) i this⟩
  choose s hs using fun k => homOf hR hV (p k) (fun x y => p1 k _ _) fun i => (p4 i).imp fun N hN => hN k
  have hι' : ∀ v k, ε₁ (ι.1 v) k = φ (ε v k) := hι
  choose E E1 E2 using fun j => bcS hL hB Pk Pk₁ (φ.comp π) hη hJ hρ P 𝒜 ℬ V₁ (nilOf hV₁ J₁ le_rfl) j
  have hal := mapP_scalar hρ Pk Pk₁ σ
  have hm : ∀ u (v : V₁.X) k, ε₁ ((mulH (φ.comp π) V₁ u).1 v) k = u * ε₁ v k := fun u v k => hV₁.smul u v k
  have hfin : ∀ j, IsFiniteAway (Pk₁.𝒟.al σ) p₀ (LimitCohomology Pk₁.𝒟 𝒜 ℬ V₁ j) := fun j => by
    refine isFiniteAway_baseChange _ _ (φ.comp π) (piMvPolynomialMap σ ρ) hal ((E j).toAddMonoidHom.comp (hmL Pk.𝒟 𝒜 ℬ ι j).toAddMonoidHom)
      (fun b x => (congrArg (E j) ((hmL Pk.𝒟 𝒜 ℬ ι j).map_smul b x)).trans (E1 j b _)) e (fun y => ?_) p₀ (h.1 j)
    obtain ⟨w, rfl⟩ := (E j).surjective y
    refine ⟨fun k => hmL Pk.𝒟 𝒜 ℬ (s k) j w, ?_⟩
    have h1 := limitCohomologyMap_sum Pk.𝒟 𝒜 ℬ Finset.univ (fun k => profiniteModuleHomComp (s k) (profiniteModuleHomComp ι (mulH (φ.comp π) V₁ (e k)))) (mulH (φ.comp π) V₁ 1)
      (fun v => ε₁.injective (funext fun i => by
        refine Eq.trans ?_ (congrFun (map_sum ε₁ _ _) i).symm
        refine ((hm 1 v i).trans (one_mul _)).trans (Eq.trans ?_ (Finset.sum_apply i Finset.univ fun x => ε₁ ((profiniteModuleHomComp (s x) (profiniteModuleHomComp ι (mulH (φ.comp π) V₁ (e x)))).1 v)).symm)
        exact (p2 _).trans (Finset.sum_congr rfl fun k _ => ((hm (e k) (ι.1 ((s k).1 v)) i).trans
          (congrArg (e k * ·) ((hι' _ i).trans (congrArg φ (hs k v i))))).symm))) j w
    rw [limitCohomologyMap_id Pk.𝒟 𝒜 ℬ hL _ (fun v : V₁.X => one_smul A₁ v)] at h1
    refine (congrArg (E j) h1).trans ((map_sum (E j) _ _).trans (Finset.sum_congr rfl fun k _ => ?_))
    rw [limitCohomologyMap_comp Pk.𝒟 𝒜 ℬ (s k) (profiniteModuleHomComp ι (mulH (φ.comp π) V₁ (e k))) _ (fun _ => rfl),
      limitCohomologyMap_comp Pk.𝒟 𝒜 ℬ ι (mulH (φ.comp π) V₁ (e k)) _ (fun _ => rfl), E2]
    rfl
  obtain ⟨j, hj⟩ := h.2
  unfold ZeroAt at hj
  push Not at hj
  obtain ⟨x, hx⟩ := hj
  have hsp : Spn (φ.comp π) e := fun y => by
    choose u hu using fun k => hπ (p k y)
    exact ⟨u, (p2 y).trans (Finset.sum_congr rfl fun k _ => by rw [RingHom.comp_apply, hu])⟩
  obtain ⟨ζ₁, z1, z2, z3⟩ := ptS (piMvPolynomialMap σ ρ) (Pk₁.𝒟.al σ) κ ζ e
    (spanning_mapP σ ρ (fun n k => Pk₁.𝒟.s n (e k)) fun n => spn_baseChange_of_spn hJ hρ hsp n _ (cochainPackage_val_s Pk₁ n)) (fun u => by
      obtain ⟨b, rfl⟩ := hsp u
      exact ⟨fun k => Pk.𝒟.al σ (b k), by simp only [map_sum, map_mul, hal], by simp only [map_sum, map_mul, hκ, RingHom.comp_apply]⟩)
    (E j (hmL Pk.𝒟 𝒜 ℬ ι j x)) fun b hb i => by
      by_contra hn
      refine hx (b i) hn ?_
      have h1 : ∑ k, hmL Pk.𝒟 𝒜 ℬ (mulH (φ.comp π) V₁ (e k)) j (hmL Pk.𝒟 𝒜 ℬ ι j (b k • x)) = 0 := (E j).injective (by
        rw [map_zero, ← hb, map_sum, Finset.sum_smul]
        exact Finset.sum_congr rfl fun k _ => by rw [E2, map_smul, E1, mul_smul])
      have h2 := congrArg (hmL Pk.𝒟 𝒜 ℬ (s i) j) h1
      rw [map_zero, map_sum] at h2
      have h3 : ∀ k y, hmL Pk.𝒟 𝒜 ℬ (s i) j (hmL Pk.𝒟 𝒜 ℬ (mulH (φ.comp π) V₁ (e k)) j (hmL Pk.𝒟 𝒜 ℬ ι j y)) =
          if i = k then y else 0 := fun k y => by
        rw [← limitCohomologyMap_comp Pk.𝒟 𝒜 ℬ ι _ (profiniteModuleHomComp ι _) (fun _ => rfl), ← limitCohomologyMap_comp Pk.𝒟 𝒜 ℬ _ (s i) (profiniteModuleHomComp _ (s i)) (fun _ => rfl)]
        have h4 : ∀ v t, ε ((profiniteModuleHomComp (profiniteModuleHomComp ι (mulH (φ.comp π) V₁ (e k))) (s i)).1 v) t = ε v t * if i = k then 1 else 0 := fun v t =>
          (hs i _ t).trans ((congrArg (p i) ((hm _ _ t).trans (by rw [hι', mul_comm]))).trans (by rw [p1, p3]))
        split_ifs with hik
        · exact limitCohomologyMap_id Pk.𝒟 𝒜 ℬ hL _ (fun v => ε.injective (funext fun t => by rw [h4, if_pos hik, mul_one])) j y
        · exact limitCohomologyMap_zero Pk.𝒟 𝒜 ℬ _ (fun v => ε.injective (funext fun t => by rw [h4, if_neg hik, mul_zero, map_zero]; rfl)) j y
      simpa only [h3, Finset.sum_ite_eq, Finset.mem_univ, if_true] using h2
  exact ⟨ζ₁, z1, z2, hfin, j, z3⟩
theorem core [IsLocalRing A₁] [IsNoetherianRing A₁] [IsLocalRing A'] (hL : T.TwLaw) (hB : BaseChangeLevelwiseMaps) (hO : T.TwOf) (hLes : T.TowerLongExactSequence)
    (Pk : CochainPackage 𝒬 J Γ Z η (cStd O q m)) (Pk₁ : CochainPackage 𝒬 J₁ Γ Z η₁ (cStd O₁ q m)) (Pk' : CochainPackage 𝒬 J' Γ Z η' (cStd O' q m))
    (π : A →+* B) (hπ : Function.Surjective π) (φ : B →+* A₁) (g : A₁ →+* A') (hg : Function.Surjective g) (f : A →+* A')
    (hf : g.comp (φ.comp π) = f) (hη : ∀ i, φ (π (η i)) = η₁ i) (hη' : ∀ i, g (η₁ i) = η' i) (hJ : J ≤ J₁.comap (φ.comp π))
    (hJB : JB ≤ J₁.comap φ) (hJ' : J' = J₁.map g) (hI : Pk₁.𝒟.I = J₁) {ρ} (hρ : 𝒬.IsCoeffBaseChange J J' f ρ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)
    {D : ℕ} (hD : Pk₁.𝒟.HasBoundedCohomology P 𝒜 ℬ D) (hfin : ∀ i, Finite (A₁ ⧸ J₁ ^ i)) (a : P.Δ →* Matrix (Fin r) (Fin r) A)
    {V : ProfiniteCoefficientModule A P.Δ} {ε} (hV : IsAdicMatrixModule JB a π V ε) {V' : ProfiniteCoefficientModule A' P.Δ} {ε'} (hV' : IsAdicMatrixModule J' (fun δ => (a δ).map f) (RingHom.id _) V' ε')
    (e : Fin d → A₁) (p : Fin d → A₁ →+ B) (p1 : ∀ k b x, p k (φ b * x) = b * p k x) (p2 : ∀ x, x = ∑ k, e k * φ (p k x))
    (p3 : ∀ j k, p j (e k) = if j = k then 1 else 0) (p4 : ∀ i, ∃ N, ∀ k, ∀ x ∈ J₁ ^ N, p k x ∈ JB ^ i) (ls : List A₁)
    (hreg : ∀ l₁ x l₂, ls = l₁ ++ x :: l₂ → ∀ y, x * y ∈ Ideal.ofList l₁ → y ∈ Ideal.ofList l₁) (hls : Ideal.ofList ls = RingHom.ker g)
    (ζ : (∀ n, MvPolynomial σ (𝒬.WeylInvariantLevelRing J n)) →+* K) (κ : A' →+* K) (hκ : ∀ x, ζ (Pk.𝒟.al σ x) = κ (f x)) (p₀ : ℕ) (hp : (p₀ : K) ≠ 0)
    (h : Good Pk.𝒟 𝒜 ℬ p₀ (RingHom.ker ζ) V) : ∃ ζ' : (∀ n, MvPolynomial σ (𝒬.WeylInvariantLevelRing J' n)) →+* K, ζ'.comp (piMvPolynomialMap σ ρ) = ζ ∧
      ζ'.comp (Pk'.𝒟.al σ) = κ ∧ ∃ j, ¬ ZeroAt (RingHom.ker ζ') (LimitCohomology Pk'.𝒟 𝒜 ℬ V' j) := by
  subst hf
  let a₁ : P.Δ →* Matrix (Fin r) (Fin r) A₁ := ((φ.comp π).mapMatrix : Matrix (Fin r) (Fin r) A →+* _).toMonoidHom.comp a
  obtain ⟨V₁, ε₁, hV₁⟩ := matEx J₁ a₁ (RingHom.id _) hfin
  have hρ₁ := CoeffRingBaseChange.isCoeffBaseChange_rhoM 𝒬 (φ.comp π) hJ
  have hJ₂ : J₁ ≤ J'.comap g := by rw [hJ']; exact Ideal.le_comap_map
  have hρ₂ := CoeffRingBaseChange.isCoeffBaseChange_rhoM 𝒬 g hJ₂
  obtain ⟨ζ₁, z1, z2, z3⟩ := exists_extension_good_point hL hB Pk Pk₁ π hπ φ hη hJ hJB hρ₁ 𝒜 ℬ a hV hV₁ e p p1 p2 p3 p4 ζ (κ.comp g) hκ p₀ h
  have := RingHom.ker_isPrime ζ₁
  have hN : IsAdicMatrixModule (Pk₁.𝒟.I.map g) a₁ g (profiniteRestrictScalars g V') ε' := by
    rw [hI, ← hJ']; exact ⟨fun x => hV'.smul (g x), hV'.act, hV'.fil⟩
  obtain ⟨-, j, hj⟩ := fib Pk₁.𝒟 𝒜 ℬ hO hLes hL hD a₁ (by rw [hI]; exact hfin) p₀ (RingHom.ker ζ₁)
    (by rw [RingHom.mem_ker, map_natCast]; exact hp) (M := V₁) (ε := ε₁) (by rw [hI]; exact hV₁) z3 ls hreg (fun x hx => by
      have h1 : g x = 0 := hls.le (Ideal.subset_span hx)
      exact (RingHom.congr_fun z2 x).trans (by rw [RingHom.comp_apply, h1, map_zero])) A' g (profiniteRestrictScalars g V') ε' hg hls.symm hN
  obtain ⟨E, E1, -⟩ := bcS hL hB Pk₁ Pk' g hη' hJ₂ hρ₂ P 𝒜 ℬ V' (nilOf hV' J' le_rfl) j
  have hsp : Spn g fun _ : Fin 1 => 1 := fun y => by
    obtain ⟨x, rfl⟩ := hg y
    exact ⟨fun _ => x, by simp⟩
  have hs := spanning_mapP σ _ (fun n k => Pk'.𝒟.s n 1) fun n => spn_baseChange_of_spn hJ₂ hρ₂ hsp n _ (cochainPackage_val_s Pk' n)
  obtain ⟨ζ', y1, y2⟩ := ptSurj_holds _ _ _ _ K (piMvPolynomialMap σ _) E ζ₁ (fun y => by
    obtain ⟨x, hx⟩ := hs y
    refine ⟨x 0, ?_⟩
    rw [hx, Fin.sum_univ_one]
    exact (funext fun n => by simp)) E1 hj
  refine ⟨ζ', ?_, RingHom.ext fun u => ?_, j, y2⟩
  · rw [← z1, ← y1, ← isCoeffBaseChange_unique (isCoeffBaseChange_comp hρ₁ hρ₂) hρ]
    exact RingHom.ext fun b => congrArg ζ' (funext fun n => (MvPolynomial.map_map _ _ _).symm)
  · obtain ⟨u, rfl⟩ := hg u
    rw [RingHom.comp_apply, ← mapP_scalar hρ₂ Pk₁ Pk']
    exact (RingHom.congr_fun y1 _).trans (RingHom.congr_fun z2 u)
end FinitenessCoefficientExtension
end NonPolarizableAndCovers
end
end
section

open MvPowerSeries IsLocalRing NonPolarizableAndCovers.PowerSeriesCoefficientwiseMap

noncomputable section
namespace NonPolarizableAndCovers
namespace PowerSeriesCoordinateIdeal

theorem memMax {σ R : Type} [CommRing R] [IsLocalRing R] [IsLocalRing (MvPowerSeries σ R)] (x : MvPowerSeries σ R) :
    x ∈ maximalIdeal (MvPowerSeries σ R) ↔ constantCoeff x ∈ maximalIdeal R := by
  simp only [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff]

section
variable {σ O O' : Type} [DecidableEq σ] [CommRing O] [CommRing O'] {i : O →+* O'} {d : ℕ} {e : Fin d → O'}
  {q : Fin d → O' →+ O} (hq : ∀ k o x, q k (i o * x) = o * q k x) (hs : ∀ x, x = ∑ k, i (q k x) * e k)

def coordinatewiseIdeal (r : Ideal (MvPowerSeries σ O)) : Ideal (MvPowerSeries σ O') where
  carrier := {x | ∀ j, coefficientwiseMap₂ (q j) x ∈ r}
  add_mem' hx hy j := by rw [map_add]; exact r.add_mem (hx j) (hy j)
  zero_mem' j := by rw [map_zero]; exact r.zero_mem
  smul_mem' a x hx j := by
    rw [smul_eq_mul, PowerSeriesRingHom.pmul hq hs]
    exact r.sum_mem fun k _ => r.sum_mem fun k' _ => by
      exact r.mul_mem_right _ (r.mul_mem_left _ (hx k'))

include hq hs in
theorem pcoef_mem (r : Ideal (MvPowerSeries σ O)) (x : MvPowerSeries σ O') (hx : x ∈ Ideal.map (map i) r) (j : Fin d) :
    coefficientwiseMap₂ (q j) x ∈ r := by
  have hle : Ideal.map (map i) r ≤ coordinatewiseIdeal hq hs r := Ideal.map_le_iff_le_comap.2 fun b hb k => by
    show coefficientwiseMap₂ (q k) (map i b) ∈ r
    rw [← mul_one (map i b), coefficientwiseMap_map_mul i (q k) (hq k)]
    exact r.mul_mem_right _ hb
  exact hle hx j
end

section
variable {h : ℕ} {O O' : Type} [CommRing O] [CommRing O'] [IsLocalRing O'] [IsLocalRing (MvPowerSeries (Fin h) O')]

omit [IsLocalRing O'] [IsLocalRing (MvPowerSeries (Fin h) O')] in
theorem subConst (y : MvPowerSeries (Fin h) O') :
    y - C (constantCoeff y) ∈ Ideal.ofList ((List.finRange h).map (X (R := O'))) := by
  rw [Classicality.VariablesWeaklyRegular.memI0, Classicality.VariableIdealRegularity.mem_pIdeal]
  intro m hm
  obtain rfl : m = 0 := Finsupp.ext fun j => hm j (List.mem_finRange j)
  simp

theorem radLe (i : O →+* O') (r : Ideal (MvPowerSeries (Fin h) O)) (hX : ∀ j, X j ∈ r)
    (hC : ∀ a ∈ maximalIdeal O', ∃ (n : ℕ) (b : O), C b ∈ r ∧ i b ∣ a ^ n) :
    maximalIdeal (MvPowerSeries (Fin h) O') ≤ (Ideal.map (map i) r).radical := by
  intro x hx
  have ha := (memMax x).1 hx
  have h2 : Ideal.ofList ((List.finRange h).map (X (R := O'))) ≤ Ideal.map (map i) r := Ideal.span_le.2 fun y hy => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
    have := Ideal.mem_map_of_mem (map i) (hX j)
    rwa [map_X] at this
  obtain ⟨n, b, hb, c, hc⟩ := hC _ ha
  have h3 : C (constantCoeff x) ∈ (Ideal.map (map i) r).radical := ⟨n, by
    rw [← map_pow, hc, map_mul]
    have := Ideal.mem_map_of_mem (map i) hb
    rw [map_C] at this
    exact Ideal.mul_mem_right _ _ this⟩
  rw [← sub_add_cancel x (C (constantCoeff x))]
  exact add_mem (Ideal.le_radical (h2 (subConst x))) h3

omit [IsLocalRing O'] in
theorem powLe [IsNoetherianRing (MvPowerSeries (Fin h) O')] (i : O →+* O') (r : Ideal (MvPowerSeries (Fin h) O))
    (hr : maximalIdeal (MvPowerSeries (Fin h) O') ≤ (Ideal.map (map i) r).radical) (n : ℕ) :
    ∃ N, maximalIdeal (MvPowerSeries (Fin h) O') ^ N ≤ Ideal.map (map i) (r ^ n) := by
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hr (IsNoetherian.noetherian _)
  refine ⟨k * n, ?_⟩
  rw [pow_mul, Ideal.map_pow]
  exact Ideal.pow_right_mono hk n
end

end PowerSeriesCoordinateIdeal
end NonPolarizableAndCovers
end
end
section

open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open Classicality.ScalarExtensionStatements (coeffIntegersInclusion)
open IsLocalRing

noncomputable section
namespace NonPolarizableAndCovers
namespace IntegerRingExtensionBasis
variable {l : ℕ} [Fact l.Prime]

theorem exBasis (E E' : Cf l) (hE : E ≤ E') [IsDiscreteValuationRing (OE E)] (fd' : FiniteDimensional ℚ_[l] E') :
    ∃ (d : ℕ) (b : Fin d → OE E') (q : Fin d → OE E' →+ OE E), (∀ k o x, q k (coeffIntegersInclusion hE o * x) = o * q k x) ∧
      (∀ x, x = ∑ k, coeffIntegersInclusion hE (q k x) * b k) ∧ ∀ j k, q j (b k) = if j = k then 1 else 0 := by
  let : Algebra (OE E) (OE E') := (coeffIntegersInclusion hE).toAlgebra
  let : Algebra ℤ_[l] (OE E') := (IntegralDuality.IntegersFiniteOverPadicInt.padicIntToIntegers₅ E').toAlgebra
  let : Algebra ℤ_[l] (OE E) := (IntegralDuality.IntegersFiniteOverPadicInt.padicIntToIntegers₅ E).toAlgebra
  have : IsScalarTower ℤ_[l] (OE E) (OE E') := IsScalarTower.of_algebraMap_eq fun z => Subtype.ext rfl
  have : Module.Finite ℤ_[l] (OE E') := IntegralDuality.IntegersFiniteOverPadicInt.module_finite_padicInt E' fd'
  have : Module.Finite (OE E) (OE E') := Module.Finite.of_restrictScalars_finite ℤ_[l] (OE E) (OE E')
  have : Module.IsTorsionFree (OE E) (OE E') := Module.isTorsionFree_iff_algebraMap_injective.2 fun a b hab =>
    Subtype.ext (congrArg Subtype.val hab :)
  obtain ⟨d, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := OE E) (M := OE E')
  refine ⟨d, b, fun k => (b.coord k).toAddMonoidHom, fun k o x => ?_, fun x => ?_, fun j k => ?_⟩
  · show b.coord k (o • x) = _
    rw [map_smul, smul_eq_mul]
    rfl
  · exact (b.sum_repr x).symm.trans (Finset.sum_congr rfl fun k _ => rfl)
  · show b.coord j (b k) = _
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl

theorem incUnit {E E' : Cf l} (hE : E ≤ E') (o : OE E) : IsUnit (coeffIntegersInclusion hE o) ↔ IsUnit o := by
  rw [LocalLiftingRing.unit_iff, LocalLiftingRing.unit_iff]
  rfl

theorem incMax {E E' : Cf l} (hE : E ≤ E') [IsLocalRing (OE E)] [IsLocalRing (OE E')] (o : OE E) :
    coeffIntegersInclusion hE o ∈ maximalIdeal (OE E') ↔ o ∈ maximalIdeal (OE E) := by
  rw [mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff, incUnit]

theorem powDvd {E E' : Cf l} (hE : E ≤ E') [IsDiscreteValuationRing (OE E')] {ϖ : OE E} {ϖ' : OE E'}
    (h : Irreducible ϖ) (h' : Irreducible ϖ') (a : OE E') (ha : a ∈ maximalIdeal (OE E')) : ∃ n : ℕ, coeffIntegersInclusion hE ϖ ∣ a ^ n := by
  have h0 : coeffIntegersInclusion hE ϖ ≠ 0 := fun h0 => h.ne_zero (Subring.inclusion_injective _ (h0.trans (map_zero _).symm))
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h0 h'
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ').1 h', Ideal.mem_span_singleton] at ha
  obtain ⟨c, rfl⟩ := ha
  refine ⟨n, ⟨(↑u⁻¹ : OE E') * c ^ n, ?_⟩⟩
  rw [hu, mul_pow, mul_comm (u : OE E'), mul_assoc, ← mul_assoc (u : OE E'), Units.mul_inv, one_mul]

end IntegerRingExtensionBasis
end NonPolarizableAndCovers
end
end
section

open ChangeOfWeight Classicality Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa GLq localComponentGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
def LimitIsTowerLimit : Prop := ∀ (A Γ 𝒢 Δ Tp Y : Type) [CommRing A] [Group Γ] [Group 𝒢] [Monoid Δ] [One Tp] [MulAction Γ Y]
  (U : Ultrafilter ℕ) (R : ℕ → Type) [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 Tp) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)
  (e : P.Δ ≃* Δ) (𝔇 : PatchedFunctor A Δ Tp U) φ ε (M : ProfiniteCoefficientModule A Δ) (j : ℕ), IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε →
  ∃ E : (𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).L U j ≃+ Pk.PlainCohomologyLimit 𝔇 M j,
    ∀ (c : ∀ n, MvPolynomial Tp (R n)) x, E (c • x) = RingEquiv.piCongrRight φ c • E x
def TransportAlongGroupIso : Prop := ∀ (A Γ 𝒢 𝒢' σ σ' Y : Type) [CommRing A] [Group Γ] [Group 𝒢] [Group 𝒢'] [MulAction Γ Y]
  (U : Ultrafilter ℕ) (R : ℕ → Type) [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (P' : HeckeMonoidDatum Γ 𝒢' σ') (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)
  (g : 𝒢 ≃* 𝒢') (c : σ → σ') (θ : P.Δ →* P'.Δ) (M : ProfiniteCoefficientModule A P'.Δ) (j : ℕ),
  (∀ x, g x ∈ P'.K ↔ x ∈ P.K) → (∀ γ, P'.ι γ = g (P.ι γ)) → (∀ δ, (θ δ : 𝒢') = g δ) → (∀ a, (P'.t (c a) : 𝒢') = g (P.t a)) →
  ∃ E : (𝒳.cy P 𝒜 ℬ (resP θ M)).L U j ≃+ (𝒳.cy P' 𝒜 ℬ M).L U j,
    ∀ (b : ∀ n, MvPolynomial σ (R n)) x, E (b • x) = (fun n => MvPolynomial.rename c (b n) : ∀ n, MvPolynomial σ' (R n)) • E x
def ClassicalSpaceCommutesBaseChange : Prop := ∀ (F F' : Type) [Field F] [CharZero F] [Field F'] (O : Subring F) (O' : Subring F') [IsLocalRing O] [IsLocalRing O']
  (LB : LocalDataAtP O) (LB' : LocalDataAtP O') (s : ℕ) (ϖ : O) (ϖ' : O') (hL : LocalHypotheses₂ LB s ϖ) (hL' : LocalHypotheses₂ LB' s ϖ') (ι : F →+* F') (ι₀ : O →+* O')
  (hm : LB'.m = LB.m) (eE : LB.Emb ≃ LB'.Emb) (o : LB.Op ≃+* LB'.Op) (θ : LB.IwahoriTorusMonoid →* LB'.IwahoriTorusMonoid)
  (lam : LB.Emb → Fin LB.m → ℤ) (hlam : ∀ e, Antitone (lam e)) (lam' : LB'.Emb → Fin LB'.m → ℤ) (hlam' : ∀ e, Antitone (lam' e)),
  IsFractionRing O F → (∀ x, (ι₀ x : F') = ι x) → o LB.ϖp = LB'.ϖp → (∀ e x, LB'.τ (eE e) (o x) = ι₀ (LB.τ e x)) →
  (∀ γ i j, (θ γ : LB'.IntegralMatrix₂) i j = o ((γ : LB.IntegralMatrix₂) (Fin.cast hm i) (Fin.cast hm j))) →
  (∀ e (i : Fin LB'.m), lam' (eE e) i = lam e (Fin.cast hm i)) →
  ∃ (r : ℕ) (b : Module.Basis (Fin r) O (LoCm.classicalSpace lam s Finset.univ)) (b' : Module.Basis (Fin r) O' (LoCm.classicalSpace lam' s Finset.univ)),
    ∀ γ, LinearMap.toMatrix b' b' (hL'.act lam' hlam' Finset.univ (θ γ)) = (LinearMap.toMatrix b b (hL.act lam hlam Finset.univ γ)).map ι₀
def PowerSeriesFreeExtension : Prop := ∀ (l : ℕ) [Fact l.Prime] (E E' : Cf l) (hE : E ≤ E') [IsDiscreteValuationRing (OE E)] [IsDiscreteValuationRing (OE E')]
  (h : ℕ) [IsLocalRing (PS E h)] [IsLocalRing (PS E' h)] [IsLocalRing (PS E' 0)] (ϖ : OE E) (ϖ' : OE E') (f : PS E h →+* PS E' 0),
  FiniteDimensional ℚ_[l] E' → CoefficientRingConditions l (OE E) E ϖ → CoefficientRingConditions l (OE E') E' ϖ' →
  (∀ o, f (MvPowerSeries.C o) = MvPowerSeries.C (ScalarExtensionStatements.coeffIntegersInclusion hE o)) →
  let φ : PS E h →+* PS E' h := MvPowerSeries.map (ScalarExtensionStatements.coeffIntegersInclusion hE)
  IsNoetherianRing (PS E' h) ∧ (∀ i, Finite (PS E' h ⧸ maximalIdeal (PS E' h) ^ i)) ∧ (∀ i, Finite (PS E' 0 ⧸ maximalIdeal (PS E' 0) ^ i)) ∧
  (∀ x, φ x ∈ maximalIdeal _ ↔ x ∈ maximalIdeal _) ∧ (MvPowerSeries.C ϖ' : PS E' h) ∈ maximalIdeal _ ∧ ((l : ℕ) : PS E' h) ∈ maximalIdeal _ ∧
  ∃ (d : ℕ) (e : Fin d → OE E') (p : Fin d → PS E' h →+ PS E h) (g : PS E' h →+* PS E' 0) (ls : List (PS E' h)),
    (∀ k b x, p k (φ b * x) = b * p k x) ∧ (∀ x, x = ∑ k, MvPowerSeries.C (e k) * φ (p k x)) ∧
    (∀ j k, p j (MvPowerSeries.C (e k)) = if j = k then 1 else 0) ∧
    (∀ i, ∃ N, ∀ k, ∀ x ∈ maximalIdeal (PS E' h) ^ N, p k x ∈ maximalIdeal (PS E h) ^ i) ∧
    g.comp φ = f ∧ (∀ o, g (MvPowerSeries.C o) = MvPowerSeries.C o) ∧ Function.Surjective g ∧
    RingTheory.Sequence.IsWeaklyRegular (PS E' h) ls ∧ Ideal.ofList ls = RingHom.ker g
end NonPolarizableAndCovers
end
end
section

noncomputable section

open Matrix ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.LoFn ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LoCm NonPolarizableAndCovers.GenericUnitriangularPolynomial NonPolarizableAndCovers.LocalDatumIwahoriGenerators NonPolarizableAndCovers.TorusActionLinearity
  NonPolarizableAndCovers.ClassicalFunctionSpan NonPolarizableAndCovers.ClassicalFunctionSpan

namespace NonPolarizableAndCovers.ClassicalSpaceBaseChange

variable {F F' : Type} [Field F] [Field F'] [CharZero F] {O : Subring F} {O' : Subring F'} [IsLocalRing O]
  [IsLocalRing O'] {L : LocalDataAtP O} {Op' : Type} [CommRing Op'] {ϖp' : Op'} {Emb' : Type} [Fintype Emb']
  [DecidableEq Emb'] {τ' : Emb' → Op' →+* O'}
  (hJ : ∀ y, IsUnit (L.ϖp * y + 1)) (hϖ : L.ϖp ∈ nonZeroDivisors L.Op) (hτ : ∀ e, L.τ e L.ϖp ≠ 0)
  (hτu : ∀ e, ¬ IsUnit (L.τ e L.ϖp))
  (hJ' : ∀ y, IsUnit (ϖp' * y + 1)) (hϖ' : ϖp' ∈ nonZeroDivisors Op') (hτ' : ∀ e, τ' e ϖp' ≠ 0)
  (hτu' : ∀ e, ¬ IsUnit (τ' e ϖp'))
  (ι : F →+* F') (ι₀ : O →+* O') (hι : ∀ x, ((ι₀ x : O') : F') = ι x)
  (eE : L.Emb ≃ Emb') (o : L.Op ≃+* Op') (hoϖ : o L.ϖp = ϖp') (hτo : ∀ e x, τ' (eE e) (o x) = ι₀ (L.τ e x))
  (lam : L.Emb → Fin L.m → ℤ) (lam' : Emb' → Fin L.m → ℤ) (hlam' : ∀ e i, lam' (eE e) i = lam e i)
  (hlam : ∀ e, Antitone (lam e)) (hlam2 : ∀ e, Antitone (lam' e))

include hJ hϖ hτ hτu hJ' hϖ' hτ' hτu' hι hoϖ hτo hlam hlam2 in
theorem act_eq {s r : ℕ} (hU : LowUp L s Finset.univ) (hU' : LowUp (mkLoc L ϖp' τ') s Finset.univ)
    (θ : L.IwahoriTorusMonoid →* (mkLoc L ϖp' τ').IwahoriTorusMonoid)
    (hθ : ∀ γ : L.IwahoriTorusMonoid, ((θ γ : (mkLoc L ϖp' τ').IntegralMatrix₂)) = o.toRingHom.mapMatrix (γ : L.IntegralMatrix₂))
    (b : Module.Basis (Fin r) O (classicalSpace lam s (Finset.univ : Finset L.Emb)))
    (β : Fin r → (∀ e : (Finset.univ : Finset L.Emb), Mono (wMult (lam e))) → O)
    (hβ : ∀ i, ∑ C, β i C • clFn lam s Finset.univ C = (b i : Pt L s Finset.univ → O))
    (γ : L.IwahoriTorusMonoid) (j : Fin r) (Mc : Fin r → O)
    (hMc : algebraicWeightAction lam s Finset.univ γ (b j : Pt L s Finset.univ → O) = ∑ i, Mc i • (b i : Pt L s Finset.univ → O)) :
    algebraicWeightAction (L := mkLoc L ϖp' τ') lam' s Finset.univ (θ γ : (mkLoc L ϖp' τ').IntegralMatrix₂)
      (transportedClassicalFn (ϖp' := ϖp') (τ' := τ') ι₀ eE lam lam' hlam' s β j : Pt (mkLoc L ϖp' τ') s Finset.univ → O') =
      ∑ i, ι₀ (Mc i) • (transportedClassicalFn (ϖp' := ϖp') (τ' := τ') ι₀ eE lam lam' hlam' s β i : Pt (mkLoc L ϖp' τ') s Finset.univ → O') := by
  have hg := fun C => good_all hJ hϖ hτ hτu hJ' hϖ' hτ' hτu' ι ι₀ hι eE o hoϖ hτo lam lam' hlam' hlam hlam2
    hU hU' θ hθ γ.1 γ.2 C
  choose α hα hα' using hg
  have hbj : ∀ i p, (((b i : Pt L s Finset.univ → O) p : O) : F) =
      ∑ D, (β i D : F) * ((clFn lam s Finset.univ D p : O) : F) := by
    intro i p
    rw [← hβ i, Finset.sum_apply, coe_sum']
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, coe_mul']
  have hrel : ∀ p, ∑ D, ((∑ C, (β j C : F) * α C D) - ∑ i, (Mc i : F) * (β i D : F)) *
      ((clFn lam s Finset.univ D p : O) : F) = 0 := by
    intro p
    have h1 := act_lin lam (γ : L.IntegralMatrix₂) _ Finset.univ (fun C => (β j C : F)) _ (hbj j) p
    have h2 := congrArg (fun f : Pt L s Finset.univ → O => ((f p : O) : F)) hMc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
    rw [coe_sum'] at h2
    simp only [coe_mul', hbj] at h2
    have L1 : ∑ D, (∑ C, (β j C : F) * α C D) * ((clFn lam s Finset.univ D p : O) : F) =
        ((algebraicWeightAction lam s Finset.univ γ (b j : Pt L s Finset.univ → O) p : O) : F) := by
      rw [h1]
      simp only [hα, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have L2 : ∑ D, (∑ i, (Mc i : F) * (β i D : F)) * ((clFn lam s Finset.univ D p : O) : F) =
        ((algebraicWeightAction lam s Finset.univ γ (b j : Pt L s Finset.univ → O) p : O) : F) := by
      rw [h2]
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [L1, L2, sub_self]
  funext p'
  apply Subtype.ext
  have ht := transfer ϖp' τ' eE lam lam' hlam' hτ ι _ hrel p'
  have h3 := act_lin (L := mkLoc L ϖp' τ') lam' (θ γ : (mkLoc L ϖp' τ').IntegralMatrix₂) _ Finset.univ
    (fun C => ι (β j C)) _ (transportedClassicalFn_apply ι ι₀ hι eE lam lam' hlam' s β j) p'
  simp only [hα'] at h3
  rw [h3, Finset.sum_apply, coe_sum']
  simp only [Pi.smul_apply, smul_eq_mul, coe_mul', hι, transportedClassicalFn_apply ι ι₀ hι eE lam lam' hlam' s β]
  have L1 : ∑ C, ι (β j C) * ∑ D, ι (α C D) *
      ((clFn (L := mkLoc L ϖp' τ') lam' s Finset.univ (phiMono eE lam lam' hlam' D) p' : O') : F') =
      ∑ D, (∑ C, ι (β j C) * ι (α C D)) *
        ((clFn (L := mkLoc L ϖp' τ') lam' s Finset.univ (phiMono eE lam lam' hlam' D) p' : O') : F') := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have L2 : ∑ i, ι (Mc i) * ∑ D, ι (β i D) *
      ((clFn (L := mkLoc L ϖp' τ') lam' s Finset.univ (phiMono eE lam lam' hlam' D) p' : O') : F') =
      ∑ D, (∑ i, ι (Mc i) * ι (β i D)) *
        ((clFn (L := mkLoc L ϖp' τ') lam' s Finset.univ (phiMono eE lam lam' hlam' D) p' : O') : F') := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [L1, L2]
  have ht' : ∑ D, (∑ C, ι (β j C) * ι (α C D)) *
        ((clFn (L := mkLoc L ϖp' τ') lam' s Finset.univ (phiMono eE lam lam' hlam' D) p' : O') : F') -
      ∑ D, (∑ i, ι (Mc i) * ι (β i D)) *
        ((clFn (L := mkLoc L ϖp' τ') lam' s Finset.univ (phiMono eE lam lam' hlam' D) p' : O') : F') = 0 := by
    rw [← ht, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun D _ => ?_
    simp only [map_sub, map_sum, map_mul]
    ring
  exact sub_eq_zero.mp ht'

end NonPolarizableAndCovers.ClassicalSpaceBaseChange

open Matrix ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.LoFn ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LoCm NonPolarizableAndCovers.GenericUnitriangularPolynomial NonPolarizableAndCovers.LocalDatumIwahoriGenerators
  NonPolarizableAndCovers.ClassicalFunctionSpan NonPolarizableAndCovers.ClassicalFunctionSpan NonPolarizableAndCovers.ClassicalSpaceBaseChange

namespace NonPolarizableAndCovers.ClassicalSpaceBaseChange

theorem main {F F' : Type} [Field F] [Field F'] [CharZero F] {O : Subring F} {O' : Subring F'} [IsLocalRing O]
    [IsLocalRing O'] {L : LocalDataAtP O} {Op' : Type} [CommRing Op'] {ϖp' : Op'} {Emb' : Type} [Fintype Emb']
    [DecidableEq Emb'] {τ' : Emb' → Op' →+* O'} {s : ℕ} {ϖ : O} {ϖ' : O'} (hL : LocalHypotheses₂ L s ϖ)
    (hL' : LocalHypotheses₂ (mkLoc L ϖp' τ') s ϖ') (ι : F →+* F') (ι₀ : O →+* O') [IsFractionRing O F]
    (hι : ∀ x, ((ι₀ x : O') : F') = ι x) (eE : L.Emb ≃ Emb') (o : L.Op ≃+* Op') (hoϖ : o L.ϖp = ϖp')
    (hτo : ∀ e x, τ' (eE e) (o x) = ι₀ (L.τ e x)) (θ : L.IwahoriTorusMonoid →* (mkLoc L ϖp' τ').IwahoriTorusMonoid)
    (hθ : ∀ γ : L.IwahoriTorusMonoid, ((θ γ : (mkLoc L ϖp' τ').IntegralMatrix₂)) = o.toRingHom.mapMatrix (γ : L.IntegralMatrix₂))
    (lam : L.Emb → Fin L.m → ℤ) (hlam : ∀ e, Antitone (lam e)) (lam' : Emb' → Fin L.m → ℤ)
    (hlam2 : ∀ e, Antitone (lam' e)) (hlam' : ∀ e i, lam' (eE e) i = lam e i) :
    ∃ (r : ℕ) (b : Module.Basis (Fin r) O (classicalSpace lam s Finset.univ))
      (b' : Module.Basis (Fin r) O' (classicalSpace (L := mkLoc L ϖp' τ') lam' s Finset.univ)),
      ∀ γ, LinearMap.toMatrix b' b' (hL'.act lam' hlam2 Finset.univ (θ γ)) =
        (LinearMap.toMatrix b b (hL.act lam hlam Finset.univ γ)).map ι₀ := by
  haveI : IsPrincipalIdealRing O := hL.pid
  haveI : Module.Finite O (classicalSpace lam s (Finset.univ : Finset L.Emb)) :=
    Module.Finite.iff_fg.mpr (classicalSpace_fg lam s Finset.univ)
  let b := Module.finBasis O (classicalSpace lam s (Finset.univ : Finset L.Emb))
  have hβ0 : ∀ i, ∃ β : (∀ e : (Finset.univ : Finset L.Emb), Mono (wMult (lam e))) → O,
      ∑ C, β C • clFn lam s Finset.univ C = (b i : Pt L s Finset.univ → O) :=
    fun i => (Submodule.mem_span_range_iff_exists_fun O).1 (b i).2
  choose β hβ using hβ0
  have hy := hL.hyp
  have hy' := hL'.hyp
  let b' := Module.Basis.mk (linearIndependent_transportedClassicalFn ι ι₀ hι eE lam lam' hlam' s hy'.hτ b β hβ)
    (span_transportedClassicalFn ι ι₀ hι eE lam lam' hlam' s hy.hτ b β hβ)
  refine ⟨_, b, b', fun γ => ?_⟩
  ext i j
  rw [LinearMap.toMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply]
  have hMc := act_eq hy.hJ hy.hϖ hy.hτ hy.hτu hy'.hJ hy'.hϖ hy'.hτ hy'.hτu ι ι₀ hι eE o hoϖ hτo lam lam' hlam'
    hlam hlam2 (hL.low Finset.univ) (hL'.low Finset.univ) θ hθ b β hβ γ j
    (fun i => b.repr (hL.act lam hlam Finset.univ γ (b j)) i) (by
      have h := congrArg Subtype.val (b.sum_repr (hL.act lam hlam Finset.univ γ (b j)))
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h
      exact h.symm)
  have key : hL'.act lam' hlam2 Finset.univ (θ γ) (b' j) =
      ∑ i, ι₀ (b.repr (hL.act lam hlam Finset.univ γ (b j)) i) • b' i := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul, b', Module.Basis.mk_apply]
    exact hMc
  rw [key, b'.repr_sum_self]

end NonPolarizableAndCovers.ClassicalSpaceBaseChange

open ChangeOfWeight

namespace NonPolarizableAndCovers

theorem classicalSpaceCommutesBaseChange_holds : NonPolarizableAndCovers.ClassicalSpaceCommutesBaseChange := by
  intro F F' _ _ _ O O' _ _ LB LB' s ϖ ϖ' hL hL' ι ι₀ hm eE o θ lam hlam lam' hlam' hfr hι hoϖ hτo hθ hlamE
  cases LB' with
  | mk m' Op' ϖp' Emb' τ' =>
    dsimp only at hm
    subst hm
    haveI := hfr
    refine NonPolarizableAndCovers.ClassicalSpaceBaseChange.main hL hL' ι ι₀ hι eE o hoϖ hτo θ (fun γ => ?_) lam hlam lam' hlam'
      (fun e i => by simpa using hlamE e i)
    ext i j
    simpa using hθ γ i j

end NonPolarizableAndCovers

end
end
section

open ChangeOfWeight Classicality Filter

noncomputable section
namespace NonPolarizableAndCovers
namespace LimitTowerIsomorphism
section
variable {A Γ 𝒢 Δ Tp Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [Monoid Δ] [One Tp] [MulAction Γ Y]
  {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] {𝒳 : PrimeToPFunctor A Γ U R} {P : HeckeMonoidDatum Γ 𝒢 Tp} {𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y}
  {e : P.Δ ≃* Δ} {𝔇 : PatchedFunctor A Δ Tp U} {φ : ∀ n, MvPolynomial Tp (R n) ≃+* 𝔇.H n}
  {ε : ∀ n (a : FiniteCoefficientModule A Δ) j, (cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a))).X j ≃+ (𝔇.D n a).X j}
  (hP : IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε) (M : ProfiniteCoefficientModule A Δ) (j : ℕ)

def depthAddEquiv (i : ℕ) : (𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).UltraproductCohomology₂ U j i ≃+ UPr U 𝔇.H (fun n => (𝔇.D n (M.q i)).H j) :=
  AddEquiv.ofBijective (TowerMapFunctoriality.phiD hP M j i).toAddMonoidHom (TowerMapFunctoriality.depthMap_bijective hP M j i)

theorem depthAddEquiv_apply (i : ℕ) (x) : depthAddEquiv hP M j i x = TowerMapFunctoriality.phiD hP M j i x := rfl

def yAt (y : Pk.PlainCohomologyLimit 𝔇 M j) (i : ℕ) : UPr U 𝔇.H (fun n => (𝔇.D n (M.q i)).H j) := y.1 (ConeLimitIsoProof.Fo M i)

theorem gMem (y : Pk.PlainCohomologyLimit 𝔇 M j) (i i' : ℕ) (h : i ≤ i') :
    upH U (fun n => (𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).tr n h) j
      ((depthAddEquiv hP M j i').symm (yAt M j y i')) = (depthAddEquiv hP M j i).symm (yAt M j y i) := by
  apply (depthAddEquiv hP M j i).injective
  rw [AddEquiv.apply_symm_apply, depthAddEquiv_apply, TowerMapFunctoriality.depthMap_naturality, ← depthAddEquiv_apply, AddEquiv.apply_symm_apply]
  exact y.2 (ConeLimitIsoProof.Fo M i') (ConeLimitIsoProof.Fo M i) (M.anti h)

def gMap : Pk.PlainCohomologyLimit 𝔇 M j →+ (𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).L U j where
  toFun y := (⟨fun i => (depthAddEquiv hP M j i).symm (yAt M j y i), fun i i' h => gMem hP M j y i i' h⟩ :
    (𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).LimitCohomologySubmodule U j)
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)

theorem gMap_inj : Function.Injective (gMap hP M j) := by
  intro y y' hy
  have h0 : ∀ i, yAt M j y i = yAt M j y' i := fun i => by
    have : (depthAddEquiv hP M j i).symm (yAt M j y i) = (depthAddEquiv hP M j i).symm (yAt M j y' i) :=
      congrArg (fun x : (𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).L U j => x.1 i) hy
    exact (depthAddEquiv hP M j i).symm.injective this
  apply Subtype.ext
  funext W
  obtain ⟨i, hi⟩ := W.2.1
  exact (y.2 (ConeLimitIsoProof.Fo M i) W hi).symm.trans ((congrArg (Pk.plainUltraproductMap 𝔇 (Pk.qHom M (by exact hi : ConeLimitIsoProof.Fo M i ≤ W)) j)
    (h0 i)).trans (y'.2 (ConeLimitIsoProof.Fo M i) W hi))

def xAt (x : (𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).L U j) (i : ℕ) :
    (𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).UltraproductCohomology₂ U j i := x.1 i

def phW (k : ℕ) (v : (𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).UltraproductCohomology₂ U j k) :
    UPr U 𝔇.H (fun n => (𝔇.D n (Pk.finiteQuotientModule M (ConeLimitIsoProof.Fo M k))).H j) :=
  TowerMapFunctoriality.phiD hP M j k v

theorem plainUltraproductMap_transition (x : (𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).L U j) {i k : ℕ} (h : i ≤ k) :
    Pk.plainUltraproductMap 𝔇 (Pk.qHom M (ConeLimitIsoProof.Fo_antitone h)) j (phW hP M j k (xAt M j x k)) = phW hP M j i (xAt M j x i) :=
  (TowerMapFunctoriality.depthMap_naturality hP M j h (xAt M j x k)).symm.trans (congrArg _ (x.2 i k h))

theorem down (x : (𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).L U j) {k k' : ℕ} (h : k ≤ k')
    {W : Pk.OpenStableSubmodule M} (hk : ConeLimitIsoProof.Fo M k ≤ W) (hk' : ConeLimitIsoProof.Fo M k' ≤ W) :
    Pk.plainUltraproductMap 𝔇 (Pk.qHom M hk) j (phW hP M j k (xAt M j x k)) =
      Pk.plainUltraproductMap 𝔇 (Pk.qHom M hk') j (phW hP M j k' (xAt M j x k')) := by
  rw [← plainUltraproductMap_transition hP M j x h, TowerMapFunctoriality.ultraproductMap_comp_apply, ConeLimitIsoProof.qHom_comp]

theorem indep (x : (𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).L U j) {k k' : ℕ}
    {W : Pk.OpenStableSubmodule M} (hk : ConeLimitIsoProof.Fo M k ≤ W) (hk' : ConeLimitIsoProof.Fo M k' ≤ W) :
    Pk.plainUltraproductMap 𝔇 (Pk.qHom M hk) j (phW hP M j k (xAt M j x k)) =
      Pk.plainUltraproductMap 𝔇 (Pk.qHom M hk') j (phW hP M j k' (xAt M j x k')) :=
  have hm : ConeLimitIsoProof.Fo M (max k k') ≤ W := le_trans (ConeLimitIsoProof.Fo_antitone (le_max_left k k')) hk
  (down hP M j x (le_max_left k k') hk hm).trans (down hP M j x (le_max_right k k') hk' hm).symm

def zAt (x : (𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).L U j) (W : Pk.OpenStableSubmodule M) :
    UPr U 𝔇.H (fun n => (𝔇.D n (Pk.finiteQuotientModule M W)).H j) :=
  Pk.plainUltraproductMap 𝔇 (Pk.qHom M (ConeLimitIsoProof.hW W)) j (phW hP M j (ConeLimitIsoProof.filtrationIndex W) (xAt M j x (ConeLimitIsoProof.filtrationIndex W)))

theorem zMem (x : (𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).L U j) (W W' : Pk.OpenStableSubmodule M) (h : W ≤ W') :
    Pk.plainUltraproductMap 𝔇 (Pk.qHom M h) j (zAt hP M j x W) = zAt hP M j x W' := by
  unfold zAt
  rw [TowerMapFunctoriality.ultraproductMap_comp_apply, ConeLimitIsoProof.qHom_comp]
  exact indep hP M j x _ _

def yOf (x : (𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).L U j) : Pk.PlainCohomologyLimit 𝔇 M j :=
  ⟨zAt hP M j x, zMem hP M j x⟩

theorem gMap_yOf (x : (𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).L U j) : gMap hP M j (yOf hP M j x) = x := by
  apply Subtype.ext
  funext i
  show (depthAddEquiv hP M j i).symm (yAt M j (yOf hP M j x) i) = xAt M j x i
  rw [AddEquiv.symm_apply_eq, depthAddEquiv_apply]
  exact (indep hP M j x (ConeLimitIsoProof.hW (ConeLimitIsoProof.Fo M i)) (ConeLimitIsoProof.Fo_antitone (le_refl i))).trans (plainUltraproductMap_transition hP M j x (le_refl i))

theorem gMap_semi (c : ∀ n, MvPolynomial Tp (R n)) (y : Pk.PlainCohomologyLimit 𝔇 M j) :
    gMap hP M j (RingEquiv.piCongrRight φ c • y) = c • gMap hP M j y := by
  apply Subtype.ext
  funext i
  show (depthAddEquiv hP M j i).symm (RingEquiv.piCongrRight φ c • yAt M j y i) = c • (depthAddEquiv hP M j i).symm (yAt M j y i)
  rw [AddEquiv.symm_apply_eq, depthAddEquiv_apply, map_smulₛₗ, ← depthAddEquiv_apply, AddEquiv.apply_symm_apply]
  rfl

end
end LimitTowerIsomorphism

theorem limitIsTowerLimit_holds : LimitIsTowerLimit := by
  intro A Γ 𝒢 Δ Tp Y _ _ _ _ _ _ U R _ 𝒳 P 𝒜 ℬ e 𝔇 φ ε M j hP
  let G := AddEquiv.ofBijective (LimitTowerIsomorphism.gMap hP M j)
    ⟨LimitTowerIsomorphism.gMap_inj hP M j, fun x => ⟨LimitTowerIsomorphism.yOf hP M j x, LimitTowerIsomorphism.gMap_yOf hP M j x⟩⟩
  refine ⟨G.symm, fun c x => ?_⟩
  rw [AddEquiv.symm_apply_eq]
  show c • x = LimitTowerIsomorphism.gMap hP M j (RingEquiv.piCongrRight φ c • G.symm x)
  rw [LimitTowerIsomorphism.gMap_semi]
  exact congrArg (c • ·) (G.apply_symm_apply x).symm
end NonPolarizableAndCovers
end
end
section

open MvPowerSeries IsLocalRing NonPolarizableAndCovers.PowerSeriesCoefficientwiseMap
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open Classicality.ScalarExtensionStatements (coeffIntegersInclusion)
open PolarisedDeformation (PS)

noncomputable section
namespace NonPolarizableAndCovers
namespace PowerSeriesZeroVariables

theorem finZero {R : Type} [CommRing R] (y : MvPowerSeries (Fin 0) R) : y = C (constantCoeff y) := by
  ext n
  obtain rfl : n = 0 := Subsingleton.elim _ _
  simp

end PowerSeriesZeroVariables

theorem powerSeriesFreeExtension_holds : PowerSeriesFreeExtension := by
  intro l _ E E' hE _ _ h _ _ _ ϖ ϖ' f fd' hO hO' hf φ
  have noeth : IsNoetherianRing (PS E' h) := (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd' (Fin h)).noeth
  obtain ⟨d, e, q, hq, hs, hδ⟩ := IntegerRingExtensionBasis.exBasis E E' hE fd'
  have hf' : ∀ o, f (C o) = (C : OE E' →+* PS E' 0) (coeffIntegersInclusion hE o) := hf
  let g : PS E' h →+* PS E' 0 := PowerSeriesRingHom.gRing hf' hq hs
  have hgC : ∀ o, g (C o) = C o := PowerSeriesRingHom.coefficientExtension_C hf' hs
  let g0 : PS E' h →+* OE E' := constantCoeff.comp g
  have hg0C : ∀ o, g0 (C o) = o := fun o => by simp [g0, hgC]
  have hϖ' : (C ϖ' : PS E' h) ∈ maximalIdeal _ := by
    rw [PowerSeriesCoordinateIdeal.memMax, constantCoeff_C]; exact hO'.irr.not_isUnit
  have hX : ∀ j, (X j : PS E' h) ∈ maximalIdeal _ := fun j => by
    rw [PowerSeriesCoordinateIdeal.memMax, constantCoeff_X]; exact zero_mem _
  have ha : ∀ j, ϖ' ∣ g0 (X j) := fun j => by
    have hm : g0 (X j) ∈ maximalIdeal (OE E') := by
      by_contra hn
      rw [mem_maximalIdeal, mem_nonunits_iff, not_not] at hn
      obtain ⟨u, hu⟩ := hn
      have h1 : IsUnit (1 - X j * C (↑u⁻¹ : OE E') : PS E' h) := by
        rw [isUnit_iff_constantCoeff]; simp
      have h2 := h1.map g0
      rw [map_sub, map_one, map_mul, hg0C, ← hu, Units.mul_inv, sub_self] at h2
      exact not_isUnit_zero h2
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ').1 hO'.irr, Ideal.mem_span_singleton] at hm
    exact hm
  have hker : RingHom.ker g0 = RingHom.ker g := by
    ext x
    simp only [RingHom.mem_ker, g0, RingHom.comp_apply]
    constructor
    · intro hx; rw [PowerSeriesZeroVariables.finZero (g x), hx, map_zero]
    · intro hx; rw [hx, map_zero]
  have hreg := Classicality.PowerSeriesRegularSequence.isWeaklyRegular_variableSubPointList (O := OE E') (h := h) (fun c hc => (mul_eq_zero.1 hc).resolve_left hO'.irr.ne_zero)
    hϖ' hX _ ha
  refine ⟨noeth, fun i => PolarisedDeformation.ca2.fin_pow fd' (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd' (Fin h)) i,
    fun i => PolarisedDeformation.ca2.fin_pow fd' (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd' (Fin 0)) i, fun x => ?_, hϖ', ?_, d, e, fun k => coefficientwiseMap₂ (q k), g,
    Classicality.PowerSeriesRegularSequence.variableSubPointList fun j => g0 (X j), fun k b x => coefficientwiseMap_map_mul (coeffIntegersInclusion hE) (q k) (hq k) b x, eq_sum_coefficientwiseMap (coeffIntegersInclusion hE) e q hs,
    fun j k => ?_, fun i => ?_, RingHom.ext fun b => PowerSeriesRingHom.coefficientExtension_map hf' hq hs b, hgC, fun y => ⟨C (constantCoeff y), by
      rw [hgC]; exact (PowerSeriesZeroVariables.finZero y).symm⟩, ?_, ?_⟩
  · show map (coeffIntegersInclusion hE) x ∈ _ ↔ _
    rw [PowerSeriesCoordinateIdeal.memMax, PowerSeriesCoordinateIdeal.memMax, constantCoeff_map]
    exact IntegerRingExtensionBasis.incMax hE _
  · rw [PowerSeriesCoordinateIdeal.memMax, map_natCast]; exact hO'.pm
  · show coefficientwiseMap₂ (q j) (C (e k)) = _
    rw [coeffwiseMap_C, hδ]
    split_ifs <;> simp
  · have hr := PowerSeriesCoordinateIdeal.radLe (coeffIntegersInclusion hE) (maximalIdeal (PS E h)) (fun j => by
      rw [PowerSeriesCoordinateIdeal.memMax, constantCoeff_X]; exact zero_mem _) (fun a ha' => by
      obtain ⟨n, hn⟩ := IntegerRingExtensionBasis.powDvd hE hO.irr hO'.irr a ha'
      exact ⟨n, ϖ, by rw [PowerSeriesCoordinateIdeal.memMax, constantCoeff_C]; exact hO.irr.not_isUnit, hn⟩)
    obtain ⟨N, hN⟩ := PowerSeriesCoordinateIdeal.powLe (coeffIntegersInclusion hE) (maximalIdeal (PS E h)) hr i
    exact ⟨N, fun k x hx => PowerSeriesCoordinateIdeal.pcoef_mem hq hs _ x (hN hx) k⟩
  · have h1 := IsLocalRing.isWeaklyRegular_of_perm_of_subset_maximalIdeal hreg List.perm_append_comm (by
      intro r hr
      rcases List.mem_append.1 hr with h' | h'
      · rw [List.mem_singleton.1 h']; exact hϖ'
      · have h'' : r ∈ (List.finRange h).map fun i => (X i : PS E' h) - C (g0 (X i)) := h'
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 h''
        exact sub_mem (hX j) (by
          rw [PowerSeriesCoordinateIdeal.memMax, constantCoeff_C, (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ').1 hO'.irr]
          exact Ideal.mem_span_singleton.2 (ha j)))
    exact ((RingTheory.Sequence.isWeaklyRegular_append_iff _ _ _).1 h1).1
  · rw [← hker, Classicality.PowerSeriesRegularSequence.ker_eq_ofList_variableSubPointList hϖ' g0 hg0C ha]
end NonPolarizableAndCovers
end
end
section

open ChangeOfWeight Classicality Filter CategoryTheory MvPolynomial
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace LevelTransportIsomorphism
open CoeffBaseChangeDefs InducedCochainAdditiveMaps ModuleTransportFunctors
section
variable {A Γ 𝒢 𝒢' σ σ' Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [Group 𝒢'] [MulAction Γ Y] {U : Ultrafilter ℕ}
  {R : ℕ → Type} [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) {P : HeckeMonoidDatum Γ 𝒢 σ} {P' : HeckeMonoidDatum Γ 𝒢' σ'} (g : 𝒢 ≃* 𝒢')
  (c : σ → σ') {θ : P.Δ →* P'.Δ} (M : ProfiniteCoefficientModule A P'.Δ)
  (hK : ∀ x, g x ∈ P'.K ↔ x ∈ P.K) (hθ : ∀ δ, (θ δ : 𝒢') = g δ)

def inducedTransport (n i : ℕ) : (indRep P (𝒳.F n) ((resP θ M).q i)).V →+ (indRep P' (𝒳.F n) (M.q i)).V :=
  trF (𝒳.F n) g (M.q i) hK hθ
def inducedTransportInv₂ (n i : ℕ) : (indRep P' (𝒳.F n) (M.q i)).V →+ (indRep P (𝒳.F n) ((resP θ M).q i)).V :=
  trG (𝒳.F n) g (M.q i) hK hθ

theorem inducedTransport_equivariant (hι : ∀ γ, P'.ι γ = g (P.ι γ)) (n i : ℕ) (γ : Γ) (v) : inducedTransport 𝒳 g M hK hθ n i ((indRep P (𝒳.F n) ((resP θ M).q i)).ρ γ v) =
    (indRep P' (𝒳.F n) (M.q i)).ρ γ (inducedTransport 𝒳 g M hK hθ n i v) :=
  transport_indG (𝒳.F n) g (M.q i) hK hθ hι γ v
theorem inducedTransportInv_equivariant (hι : ∀ γ, P'.ι γ = g (P.ι γ)) (n i : ℕ) (γ : Γ) (v) : inducedTransportInv₂ 𝒳 g M hK hθ n i ((indRep P' (𝒳.F n) (M.q i)).ρ γ v) =
    (indRep P (𝒳.F n) ((resP θ M).q i)).ρ γ (inducedTransportInv₂ 𝒳 g M hK hθ n i v) :=
  transportInv_indG (𝒳.F n) g (M.q i) hK hθ hι γ v
theorem inducedTransport_smul (ht : ∀ a, (P'.t (c a) : 𝒢') = g (P.t a)) (n i : ℕ) (p : MvPolynomial σ (R n)) (v : (indRep P (𝒳.F n) ((resP θ M).q i)).V) :
    inducedTransport 𝒳 g M hK hθ n i (p • v) = rename c p • inducedTransport 𝒳 g M hK hθ n i v :=
  transport_indA (𝒳.F n) g (M.q i) hK hθ c ht p v
theorem inducedTransportInv_smul (ht : ∀ a, (P'.t (c a) : 𝒢') = g (P.t a)) (n i : ℕ) (p : MvPolynomial σ (R n)) (v : (indRep P' (𝒳.F n) (M.q i)).V) :
    inducedTransportInv₂ 𝒳 g M hK hθ n i (rename c p • v) = p • inducedTransportInv₂ 𝒳 g M hK hθ n i v :=
  transportInv_indA (𝒳.F n) g (M.q i) hK hθ c ht p v

def evIso (hι : ∀ γ, P'.ι γ = g (P.ι γ)) (ht : ∀ a, (P'.t (c a) : 𝒢') = g (P.t a)) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) : EvIso U (fun n => (rename c : MvPolynomial σ (R n) →ₐ[R n] MvPolynomial σ' (R n)).toRingHom)
    (𝒳.cy P 𝒜 ℬ (resP θ M)) (𝒳.cy P' 𝒜 ℬ M) where
  F n i j := cochainAddHom (inducedTransport 𝒳 g M hK hθ n i) (inducedTransport_equivariant 𝒳 g M hK hθ hι n i) 𝒜.fr ℬ.fr j
  G n i j := cochainAddHom (inducedTransportInv₂ 𝒳 g M hK hθ n i) (inducedTransportInv_equivariant 𝒳 g M hK hθ hι n i) 𝒜.fr ℬ.fr j
  dF n i j v := dA _ _ 𝒜.fr ℬ.fr j v
  dG n i j v := dA _ _ 𝒜.fr ℬ.fr j v
  sF n i j p v := Subtype.ext (funext fun y => inducedTransport_smul 𝒳 g c M hK hθ ht n i p (v.1 y))
  sG n i j p v := Subtype.ext (funext fun y => inducedTransportInv_smul 𝒳 g c M hK hθ ht n i p (v.1 y))
  inv i := Filter.Eventually.of_forall fun n j =>
    ⟨fun v => Subtype.ext (funext fun y => transportInv_transport (𝒳.F n) g (M.q i) hK hθ (v.1 y)),
      fun v => Subtype.ext (funext fun y => transport_transportInv (𝒳.F n) g (M.q i) hK hθ (v.1 y))⟩
  tF i i' h := Filter.Eventually.of_forall fun n j v => Subtype.ext (funext fun y => by
    show inducedTransport 𝒳 g M hK hθ n i (if 𝒜.fr.mem (Set.range y) then (indMap P (𝒳.F n) (quotientTransition (resP θ M) h)).hom (v.1 y) else 0) =
      if 𝒜.fr.mem (Set.range y) then (indMap P' (𝒳.F n) (quotientTransition M h)).hom (inducedTransport 𝒳 g M hK hθ n i' (v.1 y)) else 0
    split_ifs
    · exact transport_indMap (𝒳.F n) g hK hθ (quotientTransition M h) (quotientTransition (resP θ M) h) rfl (v.1 y)
    · exact map_zero _)
end
end LevelTransportIsomorphism

theorem transportAlongGroupIso_holds : NonPolarizableAndCovers.TransportAlongGroupIso := by
  intro A Γ 𝒢 𝒢' σ σ' Y _ _ _ _ _ U R _ 𝒳 P P' 𝒜 ℬ g c θ M j hK hι hθ ht
  exact ⟨UltraproductTowerIso.limitCohomologyEquiv (LevelTransportIsomorphism.evIso 𝒳 g c M hK hθ hι ht 𝒜 ℬ) j,
    fun b x => UltraproductTowerIso.lEq_s (LevelTransportIsomorphism.evIso 𝒳 g c M hK hθ hι ht 𝒜 ℬ) j b x⟩
end NonPolarizableAndCovers
end
end
section

open ChangeOfWeight Classicality Filter
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace OperatorRenamingFiniteness
open LimitCohomologyAdditive FiniteUpToPowersNakayama MatrixPresentationFibre
def IsFiniteAwayMonoid {A S : Type} [CommRing A] [CommRing S] (α : A →+* S) (p : ℕ) (N : Type) [AddCommMonoid N] [Module S N] : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (y : ι → N), ∀ x : N, ∃ (c : ℕ) (a : ι → A), (p : S) ^ c • x = ∑ k, α (a k) • y k
theorem isFiniteAwayMonoid_of_localization {A S N K : Type} [CommRing A] [CommRing S] [AddCommMonoid N] [Module S N] (α : A →+* S) (p : ℕ) [AddCommGroup K]
    [Module (Localization.Away (p : S)) K] (e : K ≃ₗ[Localization.Away (p : S)] LocalizedModule (Submonoid.powers (p : S)) N)
    (h : IsFiniteAfterInvertingP ((algebraMap S (Localization.Away (p : S))).comp α) p K) : IsFiniteAwayMonoid α p N := by
  obtain ⟨s, hs⟩ := h
  let f := LocalizedModule.mkLinearMap (Submonoid.powers (p : S)) N
  have h1 : ∀ y : K, ∃ (n : N) (k : ℕ), (p : S) ^ k • e y = f n := fun y => by
    obtain ⟨⟨n, t, k, rfl⟩, h⟩ := IsLocalizedModule.surj (Submonoid.powers (p : S)) f (e y)
    exact ⟨n, k, h⟩
  choose n k hn using h1
  refine ⟨s, inferInstance, fun y => n y, fun x => ?_⟩
  obtain ⟨c, a, ha⟩ := hs (e.symm (f x))
  have h2 := congrArg e ha
  rw [map_smul, e.apply_symm_apply, map_sum, ← map_natCast (algebraMap S (Localization.Away (p : S))), ← map_pow, algebraMap_smul] at h2
  have h3 : f ((p : S) ^ (∑ y ∈ s, k y) • (p : S) ^ c • x) =
      f (∑ y ∈ s, α ((p : A) ^ (∑ w ∈ s.erase y, k w) * a y) • n y) := by
    rw [map_smul, map_smul, h2, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [map_smul, map_smul, RingHom.comp_apply, algebraMap_smul, ← hn, ← Finset.sum_erase_add _ _ hy, map_mul, map_pow, map_natCast]
    simp only [smul_smul]
    congr 1
    ring
  obtain ⟨⟨_, t, rfl⟩, ht⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers (p : S)) h3
  refine ⟨t + (∑ y ∈ s, k y + c), fun y => (p : A) ^ t * ((p : A) ^ (∑ w ∈ s.erase y, k w) * a y), ?_⟩
  rw [pow_add, pow_add, mul_smul, mul_smul]
  refine Eq.trans ht ?_
  rw [← Finset.sum_coe_sort, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_mul _ ((p : A) ^ t), map_pow, map_natCast, mul_smul]
  rfl
theorem isFiniteAway_of_semilinear_equiv {A S S' N N' : Type} [CommRing A] [CommRing S] [CommRing S'] [AddCommGroup N] [Module S N] [AddCommMonoid N'] [Module S' N']
    (α : A →+* S) (α' : A →+* S') (ψ : S →+* S') (hα : ∀ a, ψ (α a) = α' a) (E : N ≃+ N') (hE : ∀ (c : S) x, E (c • x) = ψ c • E x) (p : ℕ)
    (h : IsFiniteAwayMonoid α' p N') : IsFiniteAway α p N := by
  obtain ⟨ι, _, y, hy⟩ := h
  refine isFiniteAway_of_fintype (fun k => E.symm (y k)) fun x => ?_
  obtain ⟨c, a, ha⟩ := hy (E x)
  exact ⟨c, a, E.injective (by simp only [hE, map_pow, map_natCast, ha, map_sum, hα, E.apply_symm_apply])⟩
variable {A Γ 𝒢 Δ Tp Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [Monoid Δ] [One Tp] [MulAction Γ Y] {U : Ultrafilter ℕ}
  {R : ℕ → Type} [∀ n, CommRing (R n)] {𝒳 : PrimeToPFunctor A Γ U R} {P : HeckeMonoidDatum Γ 𝒢 Tp} {𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y} {e : P.Δ ≃* Δ} {𝔇 : PatchedFunctor A Δ Tp U}
  {φ : ∀ n, MvPolynomial Tp (R n) ≃+* 𝔇.H n}
def toTr (𝔇 : PatchedFunctor A Δ Tp U) (φ : ∀ n, MvPolynomial Tp (R n) ≃+* 𝔇.H n) (p : ℕ) : (∀ n, MvPolynomial Tp (R n)) →+* 𝔇.Tr p :=
  (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p)).comp (RingEquiv.piCongrRight φ).toRingHom
theorem piCongrRight_scalar {ε} (hP : IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε) (a : A) : RingEquiv.piCongrRight φ (𝒳.al Tp a) = RingHom.pi (fun n => 𝔇.s n) a :=
  funext fun n => (hP.s n a).symm
theorem toTr_scalar {ε} (hP : IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε) (p : ℕ) (a : A) : toTr 𝔇 φ p (𝒳.al Tp a) = 𝔇.alg p a :=
  congrArg (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p)) (piCongrRight_scalar hP a)
theorem van_iff (hK : LimitIsTowerLimit) {ε} (hP : IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε) (p : ℕ) (𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)) (h : IsAnchoredToPlainComplexes 𝔇 p 𝒦) (M : ProfiniteCoefficientModule A Δ)
    {K : Type} [Field K] (z : 𝔇.Tr p →+* K) [(RingHom.ker z).IsPrime] : 𝒦.Van (RingHom.ker z) M ↔
      ∀ j, ZeroAt (RingHom.ker (z.comp (toTr 𝔇 φ p))) (LimitCohomology 𝒳 𝒜 ℬ (resP e.toMonoidHom M) j) := by
  unfold DeltaFunctor.Van
  refine forall_congr' fun j => ?_
  rw [LocalVanishingOccurrence.localLength_eq_zero_iff_zeroAt, LocalVanishingOccurrence.zeroAt_equiv _ (h M j).some]
  refine (LocalVanishingOccurrence.locZero (N := Pk.PlainCohomologyLimit 𝔇 M j) _ _).trans ?_
  rw [← RingHom.comap_ker, toTr, ← Ideal.comap_comap]
  obtain ⟨E, hE⟩ := hK A Γ 𝒢 Δ Tp Y U R 𝒳 P 𝒜 ℬ e 𝔇 φ ε M j hP
  exact (LocalVanishingOccurrence.zeroAt_semi _ _ E hE).symm
theorem fin_of (hK : LimitIsTowerLimit) {ε} (hP : IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε) (p : ℕ) (𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)) (h : IsAnchoredToPlainComplexes 𝔇 p 𝒦) (M : ProfiniteCoefficientModule A Δ)
    (j : ℕ) (hf : IsFiniteAfterInvertingP (𝔇.alg p) p (𝒦.K j M)) : IsFiniteAway (𝒳.al Tp) p (LimitCohomology 𝒳 𝒜 ℬ (resP e.toMonoidHom M) j) := by
  obtain ⟨E, hE⟩ := hK A Γ 𝒢 Δ Tp Y U R 𝒳 P 𝒜 ℬ e 𝔇 φ ε M j hP
  exact isFiniteAway_of_semilinear_equiv _ (RingHom.pi fun n => 𝔇.s n) (RingEquiv.piCongrRight φ).toRingHom (piCongrRight_scalar hP) E hE p
    (isFiniteAwayMonoid_of_localization (N := Pk.PlainCohomologyLimit 𝔇 M j) _ p (h M j).some hf)
theorem liftTr {K : Type} [Field K] (p : ℕ) (hp : (p : K) ≠ 0) (ζ : (∀ n, MvPolynomial Tp (R n)) →+* K) :
    ∃ z : 𝔇.Tr p →+* K, z.comp (toTr 𝔇 φ p) = ζ := by
  have hu : IsUnit (ζ.comp (RingEquiv.piCongrRight φ).symm.toRingHom ((p : ℕ) : ∀ n, 𝔇.H n)) := by
    rw [map_natCast]; exact hp.isUnit
  refine ⟨IsLocalization.Away.lift ((p : ℕ) : ∀ n, 𝔇.H n) hu, RingHom.ext fun b => ?_⟩
  exact (IsLocalization.Away.lift_eq _ hu _).trans (congrArg ζ ((RingEquiv.piCongrRight φ).symm_apply_apply b))
theorem extTr {K : Type} [CommRing K] (p : ℕ) (z z' : 𝔇.Tr p →+* K) (h : ∀ b, z (toTr 𝔇 φ p b) = z' (toTr 𝔇 φ p b)) : z = z' :=
  IsLocalization.ringHom_ext (Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)) (RingHom.ext fun b => by
    obtain ⟨b, rfl⟩ := (RingEquiv.piCongrRight φ).surjective b
    exact h b)
def renameOperators {σ σ' : Type} (c : σ → σ') : (∀ n, MvPolynomial σ (R n)) →+* ∀ n, MvPolynomial σ' (R n) :=
  RingHom.pi fun n => (MvPolynomial.rename c : MvPolynomial σ (R n) →ₐ[R n] _).toRingHom.comp (Pi.evalRingHom _ n)
theorem renameOperators_surj {σ σ' : Type} (c : σ ≃ σ') : Function.Surjective (renameOperators (R := R) c) := fun y => by
  choose x hx using fun n => MvPolynomial.rename_surjective (R := R n) c c.surjective (y n)
  exact ⟨x, funext hx⟩
end OperatorRenamingFiniteness
end NonPolarizableAndCovers
end
end
section

open ChangeOfWeight Classicality Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa GLq localComponentGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace CoefficientExtensionTower
open LimitCohomologyAdditive FiniteUpToPowersNakayama MatrixPresentationFibre SeriesActionBaseChange FinitenessCoefficientExtension OperatorRenamingFiniteness
section
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l}
theorem c0_inj {O : Type} [CommRing O] {h : ℕ} : Function.Injective (MvPowerSeries.C : O →+* MvPowerSeries (Fin h) O) :=
  fun a b h => by simpa using congrArg MvPowerSeries.constantCoeff h
def kap (E' : Cf l) : PS E' 0 →+* Ql l := (OE E').subtype.comp MvPowerSeries.constantCoeff
theorem kap_C (o : OE E') : kap E' (MvPowerSeries.C o) = o := by simp [kap]
theorem map_max {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] (g : A →+* B) (hg : Function.Surjective g) :
    maximalIdeal B = (maximalIdeal A).map g := (IsLocalRing.map_maximalIdeal_of_surjective g hg).symm
theorem tower (hL : T.TwLaw) (hBc : LevelwiseBaseChange.BaseChangeLevelwiseMaps) (hO : T.TwOf) (hLes : T.TowerLongExactSequence) (hBr : T.BrF) (hG : T.GeneralLinearCohomologyBounds) (hR : PowerSeriesFreeExtension)
    [IsDiscreteValuationRing (OE E)] [IsDiscreteValuationRing (OE E')] {L : Fld} [NumberField L] [IsCMField L] {m q : ℕ} {U : Ultrafilter ℕ}
    {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ m (GLa L m)} {J : LvJ L m} {ix} {S : Finset (AdelicSymplecticBasics.Pl L)} {hA hB : ℕ} [IsLocalRing (PS E hA)]
    [IsLocalRing (PS E' 0)] {η : Fin q → PS E hA} {η' : Fin q → PS E' 0}
    (Pk : CochainPackage 𝒬 (maximalIdeal (PS E hA)) (GLq L m) (AdelicGLBiSet L m) η (cStd (OE E) q m))
    (Pk' : CochainPackage 𝒬 (maximalIdeal (PS E' 0)) (GLq L m) (AdelicGLBiSet L m) η' (cStd (OE E') q m)) {𝒢 σ : Type} [Group 𝒢] (P : HeckeMonoidDatum (GLq L m) 𝒢 σ)
    (jp : GLa L m →* 𝒢) (f : PS E hA →+* PS E' 0) (π : PS E hA →+* PS E hB) (ϖ : OE E) (ϖ' : OE E') (fd : FiniteDimensional ℚ_[l] E')
    (hE : E ≤ E') (hπ : Function.Surjective π) (hπC : ∀ o, π (MvPowerSeries.C o) = MvPowerSeries.C o) (hker : RingHom.ker π ≤ RingHom.ker f)
    (hfC : ∀ o, f (MvPowerSeries.C o) = MvPowerSeries.C (ScalarExtensionStatements.coeffIntegersInclusion hE o)) (hη : ∀ a, η' a = f (η a))
    (hη' : ∀ a, η' a ∈ maximalIdeal (PS E' 0)) (ok : CoefficientRingConditions l (OE E) E ϖ) (ok' : CoefficientRingConditions l (OE E') E' ϖ') (hm : 0 < m) (hJ : IsHyperspecialOutsideLevel l J S)
    (hgl : GeneralLinearGlobalData 𝒬 J ix) (hat : GeneralLinearAtP l jp J P)
    (hpk : ∀ (A : Type) [CommRing A] [Algebra (OE E') A] (I : Ideal A) (η : Fin q → A), (∀ a, η a ∈ I) → algebraMap _ A ϖ' ∈ I →
      HasPackages Λ (OE E') I η) {ρ} (hρ : 𝒬.IsCoeffBaseChange (maximalIdeal (PS E hA)) (maximalIdeal (PS E' 0)) f ρ) {r : ℕ}
    (a : P.Δ →* Matrix (Fin r) (Fin r) (PS E hA)) {V : ProfiniteCoefficientModule (PS E hA) P.Δ} {ε} (hV : IsAdicMatrixModule ((maximalIdeal _).map π) a π V ε)
    {V' : ProfiniteCoefficientModule (PS E' 0) P.Δ} {ε'} (hV' : IsAdicMatrixModule (maximalIdeal _) (fun δ => (a δ).map f) (RingHom.id _) V' ε')
    (ζ : (∀ n, MvPolynomial σ (𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n)) →+* Ql l) (hκ : ∀ x, ζ (Pk.𝒟.al σ x) = kap E' (f x))
    (h : Good (Y := GLLines L m) Pk.𝒟 IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp l (RingHom.ker ζ) V) :
    ∃ ζ' : (∀ n, MvPolynomial σ (𝒬.WeylInvariantLevelRing (maximalIdeal (PS E' 0)) n)) →+* Ql l, ζ'.comp (piMvPolynomialMap σ ρ) = ζ ∧
      ζ'.comp (Pk'.𝒟.al σ) = kap E' ∧ ∃ j, ¬ ZeroAt (RingHom.ker ζ') (LimitCohomology (Y := GLLines L m) Pk'.𝒟 IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp V' j) := by
  have i1 : IsLocalRing (PS E hB) := inferInstance
  have i2 : IsLocalRing (PS E' hB) := inferInstance
  let f₀ : PS E hB →+* PS E' 0 := π.liftOfSurjective hπ ⟨f, hker⟩
  have hf₀ : ∀ x, f₀ (π x) = f x := fun x => RingHom.liftOfSurjective_comp_apply _ _ _ x
  obtain ⟨r1, r2, -, r4, r5, r6, d, e, p, g, ls, p1, p2, p3, p4, g1, g2, g3, g4, g5⟩ :=
    hR l E E' hE hB ϖ ϖ' f₀ fd ok ok' fun o => by rw [← hπC, hf₀, hfC]
  set φ : PS E hB →+* PS E' hB := MvPowerSeries.map (ScalarExtensionStatements.coeffIntegersInclusion hE) with hφ
  have hgφ : ∀ x, g (φ (π x)) = f x := fun x => (RingHom.congr_fun g1 _).trans (hf₀ x)
  have hη₁ : ∀ a, φ (π (η a)) ∈ maximalIdeal (PS E' hB) := fun a => by
    by_contra hn
    have := (notMem_maximalIdeal.1 hn).map g
    rw [hgφ, ← hη] at this
    exact hη' a this
  have := StandardPointLift.comm_G L m
  obtain ⟨Pk₁⟩ := (hpk (PS E' hB) (maximalIdeal _) (fun a => φ (π (η a))) hη₁ r5).2 m _ (GLq L m) (AdelicGLBiSet L m) 𝒬 _ hm (StandardPointLift.tame_G 𝒬)
    (CoefficientChangeSpanning.eqv_std (OE E') q m)
  have hD := (hBr _ _ _ _ _ U _ Pk₁.𝒟 P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp).1 _
    (hG L m l q q U Λ 𝒬 J S ix _ _ 𝒢 σ _ _ _ Pk₁ P jp hm hgl hJ hat hη₁ r6).1
  have hmB := map_max π hπ
  rw [← hmB] at hV
  exact core hL hBc hO hLes Pk Pk₁ Pk' π hπ φ g g3 f (RingHom.ext hgφ) (fun _ => rfl) (fun i => (hgφ _).trans (hη i).symm)
    (fun x hx => (r4 _).2 (hmB ▸ Ideal.mem_map_of_mem π hx)) (fun x hx => (r4 x).2 hx) (map_max g g3) (Pk₁.hD.I.trans (Pk₁.hE.I.trans Pk₁.hC.I)) hρ _ _ hD r2 a hV hV'
    (fun k => MvPowerSeries.C (e k)) p p1 p2 p3 p4 ls (fun l₁ x l₂ hl => PhiModuleTheory.WeaklyRegularArtinRees.isWeaklyRegular_append_mem_of_mul_mem l₁ x (by
      rw [hl, ← List.singleton_append, ← List.append_assoc] at g4
      exact ((RingTheory.Sequence.isWeaklyRegular_append_iff _ _ _).1 g4).1)) g5 ζ (kap E') hκ l
    (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero) h
end
end CoefficientExtensionTower
end NonPolarizableAndCovers
end
end
