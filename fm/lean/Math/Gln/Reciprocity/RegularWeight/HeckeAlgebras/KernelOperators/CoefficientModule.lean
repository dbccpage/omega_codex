import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.CentralCharacter
import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.Statement
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.ConjugatePlaces
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.KernelOperators.InducedModule
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.UnipotentElements
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.GroupActions
import Gln.Reciprocity.RegularWeight.PadicGroups.Parahorics.TaylorWilesParahoric
section

open ChangeOfWeight Filter NumberField IsLocalRing CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NearbyCycles
namespace QuotientModuleTorsion
open Classicality Classicality.InteriorCohomologyKernel

section tr
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} (D : ClassicalWeightData F) (i : ℕ)
abbrev CoefficientQuotientModule : Type := ResX (algebraMap (OE E) (PS E 2)) (D.M'.q i)
def mkA (x : D.V.X) : (aO D i).X := Submodule.Quotient.mk x
def mkM (v : D.M'.X) : CoefficientQuotientModule D i := Submodule.Quotient.mk v
def phi : (aO D i).X ≃ₗ[OE E] (Fin D.d → CoefficientQuotientModule D i) :=
  { (Submodule.quotientPi (fun _ : Fin D.d => D.M'.F i)).toAddEquiv with
    map_smul' := fun c x => (Submodule.quotientPi (fun _ : Fin D.d => D.M'.F i)).map_smul (algebraMap (OE E) (PS E 2) c) x }
theorem phi_mk (x : D.V.X) : phi D i (mkA D i x) = fun a => mkM D i (x a) := rfl
theorem coefficient_mk_surjective : Function.Surjective (mkA D i) := Submodule.Quotient.mk_surjective _
theorem aO_act_mkA (δ : F.Pt.Δ) (x : D.V.X) : (aO D i).act δ (mkA D i x) = mkA D i (D.V.act δ x) := rfl
theorem V_act (δ : F.Pt.Δ) (x : D.V.X) (a : Fin D.d) :
    D.V.act δ x a = ∑ j, algebraMap (OE E) (PS E 2) (D.W₀ δ a j) • D.M'.act δ (x j) := by
  exact LinearMap.sum_apply (R := PS E 2) (M := Fin D.d → D.M'.X) Finset.univ
    (fun j => ((algebraMap (OE E) (PS E 2)).mapMatrix (D.W₀ δ)) a j • (D.M'.act δ ∘ₗ LinearMap.proj j)) x
theorem smul_quotientModule_mk (c : OE E) (v : D.M'.X) : c • mkM D i v = mkM D i (algebraMap (OE E) (PS E 2) c • v) := rfl
theorem quotientModule_mk_sum (f : Fin D.d → D.M'.X) : mkM D i (∑ j, f j) = ∑ j, mkM D i (f j) :=
  map_sum (Submodule.mkQ (D.M'.F i)) f Finset.univ
end tr

section tr2
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} (D : ClassicalWeightData F) (i : ℕ) {J : AutomorphicCohomology.LocalLevelFamily L} (hK : ∀ k : unitaryProductLevel₂ J, F.Gl.jU k.1 ∈ F.Pt.K)
def jD : unitaryProductLevel₂ J →* F.Pt.Δ where
  toFun k := ⟨F.Gl.jU k.1, F.Pt.le _ (hK k)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
def coefficientQuotientRep : Representation (OE E) (unitaryProductLevel₂ J) (CoefficientQuotientModule D i) := (restrictScalarsModule₃ (algebraMap (OE E) (PS E 2)) (D.M'.q i)).act.comp (jD hK)
def coefficientMatrixHom : unitaryProductLevel₂ J →* Matrix (Fin D.d) (Fin D.d) (OE E) := D.W₀.comp (jD hK)
def transportedRep (κ : Representation (OE E) (unitaryProductLevel₂ J) (aO D i).X) : Representation (OE E) (unitaryProductLevel₂ J) (Fin D.d → CoefficientQuotientModule D i) where
  toFun u := (phi D i).toLinearMap ∘ₗ κ u ∘ₗ (phi D i).symm.toLinearMap
  map_one' := LinearMap.ext fun y => by simp
  map_mul' a b := LinearMap.ext fun y => by simp [Module.End.mul_apply]
theorem transportedRep_apply (κ : Representation (OE E) (unitaryProductLevel₂ J) (aO D i).X) (u y) : transportedRep D i κ u y = phi D i (κ u ((phi D i).symm y)) := rfl
end tr2

section tr3
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} (D : ClassicalWeightData F) (i : ℕ) {J : AutomorphicCohomology.LocalLevelFamily L} (hK : ∀ k : unitaryProductLevel₂ J, F.Gl.jU k.1 ∈ F.Pt.K)
theorem coefficientQuotientRep_mk (u : unitaryProductLevel₂ J) (v : D.M'.X) : coefficientQuotientRep D i hK u (mkM D i v) = mkM D i (D.M'.act (jD hK u) v) := rfl
theorem transportedRep_eq_matrix (κ : Representation (OE E) (unitaryProductLevel₂ J) (aO D i).X) (hκ : ∀ k, κ k = (aO D i).act (jD hK k)) (u : unitaryProductLevel₂ J)
    (y : Fin D.d → CoefficientQuotientModule D i) : transportedRep D i κ u y = AutomorphicCohomology.matrixActionEnd (coefficientMatrixHom D hK u) fun a => coefficientQuotientRep D i hK u (y a) := by
  obtain ⟨z, rfl⟩ := (phi D i).surjective y
  obtain ⟨x, rfl⟩ := coefficient_mk_surjective D i z
  have h1 : (phi D i).symm (phi D i (mkA D i x)) = mkA D i x := (phi D i).symm_apply_apply _
  have h2 : κ u (mkA D i x) = mkA D i (D.V.act (jD hK u) x) := (LinearMap.congr_fun (hκ u) (mkA D i x)).trans (aO_act_mkA D i _ x)
  have h4 : transportedRep D i κ u (phi D i (mkA D i x)) = fun a => mkM D i (D.V.act (jD hK u) x a) :=
    ((transportedRep_apply D i κ u _).trans (congrArg (fun v => phi D i (κ u v)) h1)).trans ((congrArg (phi D i) h2).trans (phi_mk D i _))
  refine h4.trans (funext fun a => ?_)
  have h3 : AutomorphicCohomology.matrixActionEnd (coefficientMatrixHom D hK u) (fun b => coefficientQuotientRep D i hK u (phi D i (mkA D i x) b)) a =
      ∑ j, coefficientMatrixHom D hK u a j • mkM D i (D.M'.act (jD hK u) (x j)) := rfl
  refine Eq.trans ?_ h3.symm
  refine (congrArg (mkM D i) (V_act D _ x a)).trans ((quotientModule_mk_sum D i _).trans (Finset.sum_congr rfl fun j _ => (smul_quotientModule_mk D i _ _).symm))
end tr3

section tr5
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} (Z : TwistedFamilyData F) (D : ClassicalWeightData F) (n i : ℕ) {J : AutomorphicCohomology.LocalLevelFamily L}
theorem algebraMap_eq_algebraMap_C_mk (F : UnitaryHeckeFrame l E L q U) (n : ℕ) (c : OE E) : algebraMap (OE E) (F.𝒬t.R F.I n) c =
    algebraMap (F.𝒬t.T F.I n) (F.𝒬t.R F.I n) (MvPolynomial.C (Ideal.Quotient.mk _ c)) := by
  rw [RingHom.algebraMap_toAlgebra]; rfl
theorem indRep_C_smul (r : F.𝒬t.R F.I n) (f : IndS F.Pt (Z.Pkt.𝒞.F n) (aO D i)) :
    ((MvPolynomial.C r : MvPolynomial (IxU Rank.r) (F.𝒬t.R F.I n)) • (show (indRep F.Pt (Z.Pkt.𝒞.F n) (aO D i)).V from f)) =
      (r • f : IndS F.Pt (Z.Pkt.𝒞.F n) (aO D i)) :=
  LinearMap.congr_fun ((indA F.Pt (Z.Pkt.𝒞.F n) (aO D i)).commutes r) f
def evT {𝓜 : Rep.{0} (PolynomialHeckeRing F n) (UUq L)} (e : 𝓜.V ≃+ IndS F.Pt (Z.Pkt.𝒞.F n) (aO D i))
    (ev : (indRep F.Pt (Z.Pkt.𝒞.F n) (aO D i)).V →+ (UUa L → (aO D i).X)) : 𝓜.V →+ (UUa L → Fin D.d → CoefficientQuotientModule D i) :=
  (AddMonoidHom.compLeft (phi D i).toAddEquiv.toAddMonoidHom (UUa L)).comp (ev.comp e.toAddMonoidHom)
theorem transportedEval_apply {𝓜 : Rep.{0} (PolynomialHeckeRing F n) (UUq L)} (e : 𝓜.V ≃+ IndS F.Pt (Z.Pkt.𝒞.F n) (aO D i))
    (ev : (indRep F.Pt (Z.Pkt.𝒞.F n) (aO D i)).V →+ (UUa L → (aO D i).X)) (x g) : evT Z D n i e ev x g = phi D i (ev (e x) g) := rfl
theorem inducedModel_transportedRep {𝓜 : Rep.{0} (PolynomialHeckeRing F n) (UUq L)} (K : Option ℕ → EndValuedKernel D i) (e : 𝓜.V ≃+ IndS F.Pt (Z.Pkt.𝒞.F n) (aO D i))
    (hM : IsKernelLevelModule Z D n i K 𝓜 e) (κ : Representation (OE E) (unitaryProductLevel₂ J) (aO D i).X)
    (ev : (indRep F.Pt (Z.Pkt.𝒞.F n) (aO D i)).V →+ (UUa L → (aO D i).X))
    (hI : AutomorphicCohomology.IsInducedFunctionModule (rationalToAdelicUnitary₂ L) (unitaryProductLevel₂ J) κ (indRep F.Pt (Z.Pkt.𝒞.F n) (aO D i)) ev) :
    AutomorphicCohomology.IsInducedFunctionModule (rationalToAdelicUnitary₂ L) (unitaryProductLevel₂ J) (transportedRep D i κ) 𝓜 (evT Z D n i e ev) where
  inj x y h := e.injective (hI.inj (funext fun g => (phi D i).injective (congrFun h g)))
  rng f := by
    constructor
    · rintro ⟨x, rfl⟩ k g
      have := (hI.rng (ev (e x))).1 ⟨e x, rfl⟩ k g
      simp only [transportedEval_apply, transportedRep_apply, this, LinearEquiv.symm_apply_apply]
    · intro hf
      obtain ⟨y, hy⟩ := (hI.rng fun g => (phi D i).symm (f g)).2 fun k g => by
        rw [hf k g, transportedRep_apply, LinearEquiv.symm_apply_apply]
      let y' : IndS F.Pt (Z.Pkt.𝒞.F n) (aO D i) := y
      refine ⟨e.symm y', funext fun g => ?_⟩
      exact (transportedEval_apply Z D n i e ev _ g).trans ((congrArg (fun v => phi D i (ev v g)) (e.apply_symm_apply y')).trans
        ((congrArg (phi D i) (congrFun hy g)).trans ((phi D i).apply_symm_apply (f g))))
  act γ x g := by
    exact (transportedEval_apply Z D n i e ev _ g).trans ((congrArg (fun v => phi D i (ev v g)) (hM.rho γ x)).trans
      (congrArg (phi D i) (hI.act γ (e x) g)))
  sca c x := by
    let ex : (indRep F.Pt (Z.Pkt.𝒞.F n) (aO D i)).V := e x
    have h1 : e (algebraMap (OE E) (PolynomialHeckeRing F n) c • x) =
        algebraMap (F.𝒬t.T F.I n) (F.𝒬t.R F.I n) (MvPolynomial.C (Ideal.Quotient.mk _ c)) • e x := hM.con _ x
    have h2 : (algebraMap (OE E) (MvPolynomial (IxU Rank.r) (F.𝒬t.R F.I n)) c • ex : (indRep F.Pt (Z.Pkt.𝒞.F n) (aO D i)).V) =
        (algebraMap (F.𝒬t.T F.I n) (F.𝒬t.R F.I n) (MvPolynomial.C (Ideal.Quotient.mk _ c)) • e x : IndS F.Pt (Z.Pkt.𝒞.F n) (aO D i)) := by
      exact (indRep_C_smul Z D n i (algebraMap (OE E) (F.𝒬t.R F.I n) c) (e x)).trans (congrArg (· • e x) (algebraMap_eq_algebraMap_C_mk F n c))
    refine funext fun g => ?_
    exact (transportedEval_apply Z D n i e ev _ g).trans ((congrArg (fun v => phi D i (ev v g)) (h1.trans h2.symm)).trans
      ((congrArg (fun v => phi D i (v g)) (hI.sca c ex)).trans ((phi D i).map_smul c _)))
end tr5

section tr6
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} (D : ClassicalWeightData F) {J : AutomorphicCohomology.LocalLevelFamily L} (hK : ∀ k : unitaryProductLevel₂ J, F.Gl.jU k.1 ∈ F.Pt.K)
theorem coefficientModule_wZ_map [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 2)] [Algebra (OE E) (Ol l)] {μ} (hF : F.Ok) (hD : D.Ok μ)
    (htoQ : ∀ o : OE E, AutomorphicCohomology.toQ (p := l) o = o) (u : unitaryProductLevel₂ J) :
    (coefficientMatrixHom D hK u).map (AutomorphicCohomology.toQ (p := l)) = D.LocalWeightRep (unitaryLocalComponent (F.pv F.v₀) u.1) := by
  have hIw : ∀ y ∈ F.Pt.K, y ∈ F.Lc.SemilocalIwahoriSubgroup (2 * Rank.r) := fun y hy => hF.kt.1 ▸ hy
  have hv : D.inV (unitaryLocalComponent (F.pv F.v₀) u.1) F.v₀ = ((jD hK u : F.Pt.Δ) : F.Lc.G (2 * Rank.r)) F.v₀ := by
    apply Units.ext
    show (D.inV (unitaryLocalComponent (F.pv F.v₀) u.1) F.v₀).val = (F.Gl.jU u.1 F.v₀).val
    rw [F.Gl.hjU]
    ext a b
    rw [Matrix.map_apply, ← (hD.inv (unitaryLocalComponent (F.pv F.v₀) u.1)).1 a b, RingEquiv.symm_apply_apply]
  have h := hD.rel (jD hK u) (unitaryLocalComponent (F.pv F.v₀) u.1) (fun _ _ => 0) (fun _ _ _ _ => le_rfl) _ (hIw _ (hK u)) 1 (one_mem _)
    (by rw [Classicality.ZeroExponentActsAsOneProof.tor_zero, mul_one, mul_one]; rfl) hv
  rw [h]
  simp only [mul_zero, Finset.sum_const_zero, zpow_zero, Finset.prod_const_one, one_smul]
  ext a b
  simp [coefficientMatrixHom, htoQ]
end tr6

section tr7
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} (D : ClassicalWeightData F) (i : ℕ) {J : AutomorphicCohomology.LocalLevelFamily L} (hK : ∀ k : unitaryProductLevel₂ J, F.Gl.jU k.1 ∈ F.Pt.K)
theorem coefficientQuotientRep_eq_one (u : unitaryProductLevel₂ J) (h : D.M'.act (jD hK u) = 1) : coefficientQuotientRep D i hK u = 1 := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective (D.M'.F i) (show D.M'.X ⧸ D.M'.F i from y)
  exact (coefficientQuotientRep_mk D i hK u v).trans (congrArg (mkM D i) (LinearMap.congr_fun h v))
theorem coefficientQuotientRep_eq_one_of_components [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 2)] {μ} (hF : F.Ok) (hD : D.Ok μ) {S₀ : Finset (Pl L)}
    (hS₀ : (S₀ : Set (Pl L)) = UnitaryTraceFormula.ovP L l) (u : unitaryProductLevel₂ J)
    (hu : ∀ w ∈ S₀, w ≠ F.pv F.v₀ → w ≠ cP (F.pv F.v₀) → unitaryLocalComponent w u.1 = 1) : coefficientQuotientRep D i hK u = 1 := by
  refine coefficientQuotientRep_eq_one D i hK u (hD.triv _ fun w hw => ?_)
  have h1 : unitaryLocalComponent (F.pv w) u.1 = 1 := hu _ (by rw [← Finset.mem_coe, hS₀, hF.loc.mem]; exact ⟨w, Or.inl rfl⟩)
    (fun h => hw (hF.loc.inj h)) (fun h => hF.loc.sep F.v₀ w h.symm)
  apply Units.ext
  show (F.Gl.jU u.1 w).val = 1
  rw [F.Gl.hjU, h1]
  ext a b
  simp [Matrix.one_apply]
theorem exists_pow_smul_coefficientQuotientModule_eq_zero [IsLocalRing (OE E)] [IsLocalRing (PS E 2)] (hloc : IsLocalHom (algebraMap (OE E) (PS E 2)))
    (hl : ((l : ℕ) : OE E) ∈ maximalIdeal (OE E)) (hN : IsTopologicallyNilpotentOn (maximalIdeal (PS E 2)) D.M') :
    ∃ k, ∀ y : CoefficientQuotientModule D i, ((l : ℕ) : OE E) ^ k • y = 0 := by
  obtain ⟨k, hk⟩ := hN i
  refine ⟨k, fun y => ?_⟩
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective (D.M'.F i) (show D.M'.X ⧸ D.M'.F i from y)
  refine (smul_quotientModule_mk D i _ v).trans ((Submodule.Quotient.mk_eq_zero _).2 (hk (Submodule.smul_mem_smul ?_ Submodule.mem_top)))
  rw [map_pow]
  exact Ideal.pow_mem_pow (map_nonunit (algebraMap (OE E) (PS E 2)) _ hl) k
end tr7

end QuotientModuleTorsion
end NearbyCycles
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NearbyCycles
namespace LocalCharacterDepth
open Classicality Classicality.InteriorCohomologyKernel

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} (D : ClassicalWeightData F)
theorem component_place_eq_one [IsDiscreteValuationRing (OE E)] (w : F.Lc.V) (h : UUa L) (hw : F.Gl.jU h w = 1) : unitaryLocalComponent (F.pv w) h = 1 := by
  have e := F.Gl.hjU h w
  rw [hw] at e
  apply Units.ext
  ext a b
  have := congrArg (fun m : Matrix _ _ _ => F.κ w (m a b)) e
  simp only [Units.val_one, Matrix.map_apply, RingEquiv.apply_symm_apply] at this
  rw [← this, Units.val_one, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp
theorem isLocal_section_comp_inclusion [IsDiscreteValuationRing (OE E)] (hF : F.Ok) (hinv : IsIn F D.inV) (sp : F.Lc.G (2 * Rank.r) →* UUa L)
    (hsp : ∀ y, F.Gl.jU (sp y) = y ∧ ∀ w ∉ UnitaryTraceFormula.ovP L l, unitaryLocalComponent w (sp y) = 1) : IwahoriModel.VH.IsLocalUnitaryEmbedding (F.pv F.v₀) (sp.comp D.inV) where
  self g := by
    apply Units.ext
    ext a b
    have e := F.Gl.hjU (sp (D.inV g)) F.v₀
    rw [(hsp _).1] at e
    have := congrArg (fun m : Matrix _ _ _ => F.κ F.v₀ (m a b)) e
    simp only [Matrix.map_apply, RingEquiv.apply_symm_apply] at this
    rw [MonoidHom.comp_apply, ← this, (hinv g).1 a b]
  other g u h1 h2 := by
    rw [MonoidHom.comp_apply]
    by_cases hu : u ∈ UnitaryTraceFormula.ovP L l
    · obtain ⟨w, rfl | rfl⟩ := (hF.loc.mem u).1 hu
      · have hw : w ≠ F.v₀ := fun h => h1 (congrArg F.pv h)
        exact component_place_eq_one w (sp (D.inV g)) ((congrFun (hsp (D.inV g)).1 w).trans ((hinv g).2 w hw))
      · have hw : w ≠ F.v₀ := fun h => h2 (congrArg (fun v => cP (F.pv v)) h)
        exact AutomorphicCohomology.ComponentCommutation.comp_one (component_place_eq_one w (sp (D.inV g)) ((congrFun (hsp (D.inV g)).1 w).trans ((hinv g).2 w hw)))
    · exact (hsp _).2 u hu
end

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} (Z : TwistedFamilyData F) (D : ClassicalWeightData F) (n i : ℕ)
theorem ker_ex (hKL : T.KerLaw) (K : EndValuedKernel D i) (hH : IsCommutingHeckeKernel F.Pt (D.V.q i) K) :
    ∃ β, IsKer F.Pt (Z.Pkt.𝒞.F n) (aO D i) (kO D i K) β := by
  have := Z.Pkt.𝒞.add n
  exact (hKL _ _ _ _ _ F.Pt (Z.Pkt.𝒞.F n) (aO D i)).1 _ (RestrictedKernelMap.isHk_kernelRestrictScalars F.Pt (algebraMap (OE E) (PS E 2)) (D.V.q i) hH)
theorem transportedEval_variable_smul {𝓜 : Rep.{0} (PolynomialHeckeRing F n) (UUq L)} (K : Option ℕ → EndValuedKernel D i) (e : 𝓜.V ≃+ IndS F.Pt (Z.Pkt.𝒞.F n) (aO D i))
    (hM : IsKernelLevelModule Z D n i K 𝓜 e) (sp : F.Lc.G (2 * Rank.r) →* UUa L)
    (ev : (indRep F.Pt (Z.Pkt.𝒞.F n) (aO D i)).V →+ (UUa L → (aO D i).X))
    (hker : ∀ Zk β, IsKer F.Pt (Z.Pkt.𝒞.F n) (aO D i) Zk β → ∀ x g, ev (β.hom x) g = Zk.sum fun y φ => φ (ev x (g * sp y)))
    (x : Option ℕ) (β) (hβ : IsKer F.Pt (Z.Pkt.𝒞.F n) (aO D i) (kO D i (K x)) β) (y : 𝓜.V) (g : UUa L) :
    QuotientModuleTorsion.evT Z D n i e ev (PolynomialHeckeRing.x F n x • y) g =
      QuotientModuleTorsion.phi D i ((kO D i (K x)).sum fun h φ => φ (ev (e y) (g * sp h))) := by
  have h1 : e (PolynomialHeckeRing.x F n x • y) = β.hom (e y) := Subtype.ext ((hM.var x y).trans (hβ (e y)).symm)
  exact (QuotientModuleTorsion.transportedEval_apply Z D n i e ev _ g).trans (congrArg (QuotientModuleTorsion.phi D i) ((congrFun (congrArg ev h1) g).trans (hker _ β hβ (e y) g)))
end

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U}
theorem deep_v [IsDiscreteValuationRing (OE E)] (hF : F.Ok) (v : F.Lc.V) (j : ℕ) : ∃ m, ∀ h : UUa L,
    unitaryLocalComponent (F.pv v) h ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ (F.pv v) (2 * Rank.r) m → ∀ a b,
      ((F.Gl.jU h v).val - 1) a b * (((F.Lc.ϖ v)⁻¹ ^ j : (F.Lc.K v)ˣ) : F.Lc.K v) ∈ F.Lc.Ov v := by
  set t := ‖F.κ v (F.Lc.ϖ v : F.Lc.K v)‖ with ht_def
  have ht : 0 < t := norm_pos_iff.2 (fun h => (F.Lc.ϖ v).ne_zero ((map_eq_zero_iff _ (F.κ v).injective).1 h))
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (pow_pos ht j) (inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ (F.pv v)))
  refine ⟨m, fun h hh a b => ?_⟩
  rw [hF.loc.int, ← ArithmeticGroupCohomology.HeightProductBounds.norm_le_one_iff]
  have hc := ((WeightedShifting.LeviSectionEntries.mem_principalCongruence_iff_cong _).1 hh).1 a b
  have e : F.κ v (((F.Gl.jU h v).val - 1) a b * (((F.Lc.ϖ v)⁻¹ ^ j : (F.Lc.K v)ˣ) : F.Lc.K v)) =
      (((unitaryLocalComponent (F.pv v) h).val - 1) a b) * (F.κ v (F.Lc.ϖ v : F.Lc.K v))⁻¹ ^ j := by
    rw [map_mul, F.Gl.hjU, Matrix.sub_apply, Matrix.sub_apply, map_sub, Matrix.map_apply, RingEquiv.apply_symm_apply,
      Units.val_pow_eq_pow_val, map_pow, Units.val_inv_eq_inv_val, map_inv₀, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [e, norm_mul, norm_pow, norm_inv, ← ht_def]
  calc ‖((unitaryLocalComponent (F.pv v) h).val - 1) a b‖ * t⁻¹ ^ j ≤ t ^ j * t⁻¹ ^ j :=
        mul_le_mul_of_nonneg_right (hc.trans hm.le) (pow_nonneg (inv_nonneg.2 ht.le) _)
    _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ ht.ne', one_pow]
end

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} (D : ClassicalWeightData F) (i : ℕ)
theorem cont_kap [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 2)] {μ} (hF : F.Ok) (hD : D.Ok μ) {S₀ : Finset (Pl L)}
    (hS₀ : (S₀ : Set (Pl L)) = UnitaryTraceFormula.ovP L l) {J : AutomorphicCohomology.LocalLevelFamily L} (hK : ∀ k : unitaryProductLevel₂ J, F.Gl.jU k.1 ∈ F.Pt.K) :
    ∃ m, ∀ u : unitaryProductLevel₂ J, (∀ w ∈ S₀, w ≠ F.pv F.v₀ → w ≠ cP (F.pv F.v₀) → unitaryLocalComponent w u.1 ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m) →
      QuotientModuleTorsion.coefficientQuotientRep D i hK u = 1 := by
  obtain ⟨j, hj⟩ := hD.cont i
  choose mv hmv using fun v => deep_v hF v j
  refine ⟨Finset.univ.sup mv, fun u hu => ?_⟩
  have hdeep : LocalDataAtPrime.Deep {w | w ≠ F.v₀} j ((QuotientModuleTorsion.jD hK u : F.Pt.Δ) : F.Lc.G (2 * Rank.r)) := fun v hv a b =>
    hmv v u.1 (WeightedShifting.UnipotentEntryCongruence.principalCongruence_le_of_level_le _ _ (Finset.le_sup (Finset.mem_univ v))
      (hu _ (by rw [← Finset.mem_coe, hS₀, hF.loc.mem]; exact ⟨v, Or.inl rfl⟩) (fun h => hv (hF.loc.inj h))
        (fun h => hF.loc.sep F.v₀ v h.symm))) a b
  have hiw : ((QuotientModuleTorsion.jD hK u : F.Pt.Δ) : F.Lc.G (2 * Rank.r)) ∈ F.Lc.SemilocalIwahoriSubgroup (2 * Rank.r) := hF.kt.1 ▸ hK u
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (D.M'.F i) (show D.M'.X ⧸ D.M'.F i from y)
  exact (QuotientModuleTorsion.coefficientQuotientRep_mk D i hK u x).trans ((Submodule.Quotient.eq _).2 (hj _ hdeep hiw x))
end

end LocalCharacterDepth
end NearbyCycles
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NearbyCycles
namespace InducedGlobalDatumOperators
open Classicality Classicality.InteriorCohomologyKernel NearbyCycles.QuotientModuleTorsion

def DepthAndOperatorConditions : Prop := T.KerLaw → T.LevelIsInducedModule → T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ (S₀ : Finset (Pl L)) (sp : F.Lc.G (2 * Rank.r) →* UUa L)
  (Jn : AutomorphicCohomology.LocalLevelFamily L) (n i : ℕ) μ (D : ClassicalWeightData F) (c c' : Ql l) (z : Option ℕ → MonoidAlgebra ℚ (LocalGeneralLinearGroup₂ F)) (K : Option ℕ → EndValuedKernel D i)
  (𝓜 : Rep.{0} (PolynomialHeckeRing F n) (UUq L)) (e : 𝓜.V ≃+ IndS F.Pt (Z.Pkt.𝒞.F n) (aO D i)) [Algebra (OE E) (Ol l)]
  (κ : Representation (OE E) (unitaryProductLevel₂ Jn) (aO D i).X) (ev : (indRep F.Pt (Z.Pkt.𝒞.F n) (aO D i)).V →+ (UUa L → (aO D i).X))
  (hK : ∀ k : unitaryProductLevel₂ Jn, F.Gl.jU k.1 ∈ F.Pt.K), (S₀ : Set (Pl L)) = UnitaryTraceFormula.ovP L l →
  (∀ y, F.Gl.jU (sp y) = y ∧ ∀ w ∉ UnitaryTraceFormula.ovP L l, unitaryLocalComponent w (sp y) = 1) → (∀ w, (∀ j, w ≠ F.Λ.w n j) → Jn w = F.Jt w) →
  (∀ j, Jn (F.Λ.w n j) = NormFunctor.IwahoriPowerSubgroup (F.Λ.w n j) (2 * Rank.r) (l ^ n)) →
  (∀ o : OE E, AutomorphicCohomology.toQ (p := l) o = o) → D.Ok μ → IsKernelLevelModule Z D n i K 𝓜 e → (∀ x, IsKernelOfTensorOperator D (coeffDiscriminantScalar c c' x) (z x) i (K x)) →
  (∀ x, IsCommutingHeckeKernel F.Pt (D.V.q i) (K x)) → (F.I ^ F.Λ.κ n • ⊤ : Submodule (OE E) (aO D i).X) = ⊥ →
  AutomorphicCohomology.IsInducedFunctionModule (rationalToAdelicUnitary₂ L) (unitaryProductLevel₂ Jn) κ (indRep F.Pt (Z.Pkt.𝒞.F n) (aO D i)) ev →
  (∀ (k : unitaryProductLevel₂ Jn) (hk : F.Gl.jU k.1 ∈ F.Pt.Δ), κ k = (aO D i).act ⟨_, hk⟩) →
  (∀ j, AutomorphicCohomology.KerOp (Λ := OE E) (indRep F.Pt (Z.Pkt.𝒞.F n) (aO D i)) ev (MvPolynomial.C (F.𝒬t.op F.I n j))
    ((F.𝒬t.X n j).map fun x => Finsupp.single ((sp (F.Gl.jU x.1))⁻¹ * x.1) 1).sum) →
  (∀ Zk β, IsKer F.Pt (Z.Pkt.𝒞.F n) (aO D i) Zk β → ∀ x g, ev (β.hom x) g = Zk.sum fun y φ => φ (ev x (g * sp y))) →
  (∃ m, ∀ u : unitaryProductLevel₂ Jn, (∀ w ∈ S₀, w ≠ F.pv F.v₀ → w ≠ cP (F.pv F.v₀) → unitaryLocalComponent w u.1 ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m) → coefficientQuotientRep D i hK u = 1) ∧
  (∀ y : UnitaryTraceFormula.Ix (2 * Rank.r) (F.PlacesWithAuxiliary n), AutomorphicCohomology.OpV (Λ := OE E) D.LocalWeightRep 𝓜 (evT Z D n i e ev) y.1.1
    (ArithmeticGroupCohomology.dbl (Ql l) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup y.1.1 (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk y.1.1 (2 * Rank.r) y.2)) (PolynomialHeckeRing.c F n (F.iU n y))) ∧
  (∀ x, AutomorphicCohomology.OpV (Λ := OE E) D.LocalWeightRep 𝓜 (evT Z D n i e ev) (F.pv F.v₀) (scQ (coeffDiscriminantScalar c c' x) (z x)) (PolynomialHeckeRing.x F n x)) ∧
  ∀ a a' (x : 𝓜.V), F.twistedPlaceIndex n a = F.twistedPlaceIndex n a' → PolynomialHeckeRing.c F n (MvPolynomial.X a - MvPolynomial.X a') • x = 0

theorem neat_of_le₂ {Γ 𝒢 : Type} [Group Γ] [Group 𝒢] (ι : Γ →* 𝒢) {K K' : Subgroup 𝒢} (h : K' ≤ K) (hn : ArithmeticGroupCohomology.IsTorsionFreeLevel ι K) :
    ArithmeticGroupCohomology.IsTorsionFreeLevel ι K' := fun g γ hg hf => hn g γ (h hg) hf

theorem prodUU_le_prodUU {L : Fld} [NumberField L] [IsCMField L] [Rank] {J J' : AutomorphicCohomology.LocalLevelFamily L} (h : ∀ w, J' w ≤ J w) :
    unitaryProductLevel₂ J' ≤ unitaryProductLevel₂ J := iInf_mono fun w => Subgroup.comap_mono (h w)

theorem isLocalHom_algebraMap_powerSeries {l : ℕ} [Fact l.Prime] (E : Cf l) : IsLocalHom (algebraMap (OE E) (PS E 2)) :=
  ⟨fun a h => by
    have := h.map (MvPowerSeries.constantCoeff (σ := Fin 2) (R := OE E))
    simpa [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply', MvPowerSeries.constantCoeff_C] using this⟩

theorem kernelModuleIsInducedOfKernelLaw_of (hR : DepthAndOperatorConditions) : KernelModuleIsInducedOfKernelLaw := by
  intro hKL hI _ l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢
  obtain ⟨S₀, hS₀, hSh⟩ := hF.lev.shp
  have hl : ((l : ℕ) : OE E) ∈ F.I := by
    rw [UnitaryHeckeFrame.I, ← hF.coefficientConditions.irr.maximalIdeal_eq]; exact hF.coefficientConditions.pm
  obtain ⟨sp, hsp, hn⟩ := hI L l q 1 U F.Λ F.S S₀ F.Jt F.𝒬t F.twistedPlaceIndex (OE E) (OE E) (F.Lc.G (2 * Rank.r)) (IxU Rank.r) F.I
    (fun _ => F.ϖ) Z.ct Z.Pkt F.Pt F.Gl.jU (by have := hF.two; omega) hF.unr hF.unitaryGlobal hS₀ hSh hF.conditionAtPlace (fun _ => Ideal.mem_span_singleton_self _) hl
  choose Jn hJt hJone hJsh hJa using hn
  have hoff : ∀ n i, F.Λ.w n i ∉ S₀ := fun n i h => (hF.unitaryGlobal.off n i).1 (hSh.sub h)
  have hle : ∀ n w, Jn n w ≤ F.Jt w := by
    intro n w
    by_cases h : ∃ i, w = F.Λ.w n i
    · obtain ⟨i, rfl⟩ := h
      rw [hJone n i, hSh.off _ (hF.unitaryGlobal.off n i).1]
      exact WeightedShifting.ParahoricBlockLemmas.iwahoriPowerSubgroup_le₃ _
    · push Not at h; rw [hJt n w h]
  refine ⟨S₀, Jn, hS₀, fun n => ⟨hJsh n _ fun w => ?_, fun w hw => hJt n w fun i h => hoff n i (h ▸ hw), ?_⟩, ?_⟩
  · simp only [UnitaryHeckeFrame.PlacesWithAuxiliary, WeightedShifting.addTaylorWilesPlaces, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ((h | ⟨a, rfl⟩) | ⟨a, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a, Or.inl rfl⟩
      · exact Or.inr ⟨a, Or.inr rfl⟩
    · rintro (h | ⟨a, rfl | rfl⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨a, rfl⟩)
      · exact Or.inr ⟨a, rfl⟩
  · refine neat_of_le₂ _ (prodUU_le_prodUU fun w => ?_) h𝒢.nea
    by_cases h : w = F.pv F.v₀
    · subst h; simp
    · simp only [Function.update_of_ne h]; exact hle n w
  · intro μ D n i c c' z K 𝓜 e _ htoQ hD hM hKz hHk htor
    obtain ⟨κ, ev, hIM, hκ, hKk, hop, hker⟩ := hJa n (aO D i) htor
    obtain ⟨hcont, hheck, hkz, hix⟩ := hR hKL hI l E L q U F Z hF hZ hB 𝒢 h𝒢 S₀ sp (Jn n) n i μ D c c' z K 𝓜 e κ ev hKk hS₀ hsp
      (hJt n) (hJone n) htoQ hD hM hKz hHk htor hIM hκ hop hker
    have hloc : IsLocalHom (algebraMap (OE E) (PS E 2)) := isLocalHom_algebraMap_powerSeries E
    have hpm : ((l : ℕ) : OE E) ∈ maximalIdeal (OE E) := hF.coefficientConditions.pm
    have hnil : IsTopologicallyNilpotentOn (maximalIdeal (PS E 2)) D.M' := hD.nil
    obtain ⟨k, hk⟩ := exists_pow_smul_coefficientQuotientModule_eq_zero D i hloc hpm hnil
    exact ⟨CoefficientQuotientModule D i, inferInstance, inferInstance, k, coefficientMatrixHom D hKk, coefficientQuotientRep D i hKk, transportedRep D i κ, evT Z D n i e ev, D.M'.fin i, hk,
      fun u => coefficientModule_wZ_map D hKk hF hD htoQ u, fun u hu => coefficientQuotientRep_eq_one_of_components D i hKk hF hD hS₀ u hu, hcont,
      fun u y => transportedRep_eq_matrix D i hKk κ (fun k => hκ k _) u y, inducedModel_transportedRep Z D n i K e hM κ ev hIM, hheck, hkz, hix⟩

def SphericalOperatorCondition : Prop := T.KerLaw → T.LevelIsInducedModule → T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ (S₀ : Finset (Pl L)) (sp : F.Lc.G (2 * Rank.r) →* UUa L)
  (Jn : AutomorphicCohomology.LocalLevelFamily L) (n i : ℕ) μ (D : ClassicalWeightData F) (c c' : Ql l) (z : Option ℕ → MonoidAlgebra ℚ (LocalGeneralLinearGroup₂ F)) (K : Option ℕ → EndValuedKernel D i)
  (𝓜 : Rep.{0} (PolynomialHeckeRing F n) (UUq L)) (e : 𝓜.V ≃+ IndS F.Pt (Z.Pkt.𝒞.F n) (aO D i)) [Algebra (OE E) (Ol l)]
  (κ : Representation (OE E) (unitaryProductLevel₂ Jn) (aO D i).X) (ev : (indRep F.Pt (Z.Pkt.𝒞.F n) (aO D i)).V →+ (UUa L → (aO D i).X))
  (hK : ∀ k : unitaryProductLevel₂ Jn, F.Gl.jU k.1 ∈ F.Pt.K), (S₀ : Set (Pl L)) = UnitaryTraceFormula.ovP L l →
  (∀ y, F.Gl.jU (sp y) = y ∧ ∀ w ∉ UnitaryTraceFormula.ovP L l, unitaryLocalComponent w (sp y) = 1) → (∀ w, (∀ j, w ≠ F.Λ.w n j) → Jn w = F.Jt w) →
  (∀ j, Jn (F.Λ.w n j) = NormFunctor.IwahoriPowerSubgroup (F.Λ.w n j) (2 * Rank.r) (l ^ n)) →
  (∀ o : OE E, AutomorphicCohomology.toQ (p := l) o = o) → D.Ok μ → IsKernelLevelModule Z D n i K 𝓜 e → (∀ x, IsKernelOfTensorOperator D (coeffDiscriminantScalar c c' x) (z x) i (K x)) →
  (∀ x, IsCommutingHeckeKernel F.Pt (D.V.q i) (K x)) → (F.I ^ F.Λ.κ n • ⊤ : Submodule (OE E) (aO D i).X) = ⊥ →
  AutomorphicCohomology.IsInducedFunctionModule (rationalToAdelicUnitary₂ L) (unitaryProductLevel₂ Jn) κ (indRep F.Pt (Z.Pkt.𝒞.F n) (aO D i)) ev →
  (∀ (k : unitaryProductLevel₂ Jn) (hk : F.Gl.jU k.1 ∈ F.Pt.Δ), κ k = (aO D i).act ⟨_, hk⟩) →
  (∀ j, AutomorphicCohomology.KerOp (Λ := OE E) (indRep F.Pt (Z.Pkt.𝒞.F n) (aO D i)) ev (MvPolynomial.C (F.𝒬t.op F.I n j))
    ((F.𝒬t.X n j).map fun x => Finsupp.single ((sp (F.Gl.jU x.1))⁻¹ * x.1) 1).sum) →
  (∀ Zk β, IsKer F.Pt (Z.Pkt.𝒞.F n) (aO D i) Zk β → ∀ x g, ev (β.hom x) g = Zk.sum fun y φ => φ (ev x (g * sp y))) →
  ∀ y : UnitaryTraceFormula.Ix (2 * Rank.r) (F.PlacesWithAuxiliary n), AutomorphicCohomology.OpV (Λ := OE E) D.LocalWeightRep 𝓜 (evT Z D n i e ev) y.1.1
    (ArithmeticGroupCohomology.dbl (Ql l) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup y.1.1 (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk y.1.1 (2 * Rank.r) y.2)) (PolynomialHeckeRing.c F n (F.iU n y))

def KernelOperatorCondition : Prop := T.KerLaw → T.LevelIsInducedModule → T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ (S₀ : Finset (Pl L)) (sp : F.Lc.G (2 * Rank.r) →* UUa L)
  (Jn : AutomorphicCohomology.LocalLevelFamily L) (n i : ℕ) μ (D : ClassicalWeightData F) (c c' : Ql l) (z : Option ℕ → MonoidAlgebra ℚ (LocalGeneralLinearGroup₂ F)) (K : Option ℕ → EndValuedKernel D i)
  (𝓜 : Rep.{0} (PolynomialHeckeRing F n) (UUq L)) (e : 𝓜.V ≃+ IndS F.Pt (Z.Pkt.𝒞.F n) (aO D i)) [Algebra (OE E) (Ol l)]
  (κ : Representation (OE E) (unitaryProductLevel₂ Jn) (aO D i).X) (ev : (indRep F.Pt (Z.Pkt.𝒞.F n) (aO D i)).V →+ (UUa L → (aO D i).X))
  (hK : ∀ k : unitaryProductLevel₂ Jn, F.Gl.jU k.1 ∈ F.Pt.K), (S₀ : Set (Pl L)) = UnitaryTraceFormula.ovP L l →
  (∀ y, F.Gl.jU (sp y) = y ∧ ∀ w ∉ UnitaryTraceFormula.ovP L l, unitaryLocalComponent w (sp y) = 1) → (∀ w, (∀ j, w ≠ F.Λ.w n j) → Jn w = F.Jt w) →
  (∀ j, Jn (F.Λ.w n j) = NormFunctor.IwahoriPowerSubgroup (F.Λ.w n j) (2 * Rank.r) (l ^ n)) →
  (∀ o : OE E, AutomorphicCohomology.toQ (p := l) o = o) → D.Ok μ → IsKernelLevelModule Z D n i K 𝓜 e → (∀ x, IsKernelOfTensorOperator D (coeffDiscriminantScalar c c' x) (z x) i (K x)) →
  (∀ x, IsCommutingHeckeKernel F.Pt (D.V.q i) (K x)) → (F.I ^ F.Λ.κ n • ⊤ : Submodule (OE E) (aO D i).X) = ⊥ →
  AutomorphicCohomology.IsInducedFunctionModule (rationalToAdelicUnitary₂ L) (unitaryProductLevel₂ Jn) κ (indRep F.Pt (Z.Pkt.𝒞.F n) (aO D i)) ev →
  (∀ (k : unitaryProductLevel₂ Jn) (hk : F.Gl.jU k.1 ∈ F.Pt.Δ), κ k = (aO D i).act ⟨_, hk⟩) →
  (∀ j, AutomorphicCohomology.KerOp (Λ := OE E) (indRep F.Pt (Z.Pkt.𝒞.F n) (aO D i)) ev (MvPolynomial.C (F.𝒬t.op F.I n j))
    ((F.𝒬t.X n j).map fun x => Finsupp.single ((sp (F.Gl.jU x.1))⁻¹ * x.1) 1).sum) →
  (∀ Zk β, IsKer F.Pt (Z.Pkt.𝒞.F n) (aO D i) Zk β → ∀ x g, ev (β.hom x) g = Zk.sum fun y φ => φ (ev x (g * sp y))) →
  ∀ x, AutomorphicCohomology.OpV (Λ := OE E) D.LocalWeightRep 𝓜 (evT Z D n i e ev) (F.pv F.v₀) (scQ (coeffDiscriminantScalar c c' x) (z x)) (PolynomialHeckeRing.x F n x)

def SameIndexOperatorsAgree : Prop := T.KerLaw → T.LevelIsInducedModule → T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ (S₀ : Finset (Pl L)) (sp : F.Lc.G (2 * Rank.r) →* UUa L)
  (Jn : AutomorphicCohomology.LocalLevelFamily L) (n i : ℕ) μ (D : ClassicalWeightData F) (c c' : Ql l) (z : Option ℕ → MonoidAlgebra ℚ (LocalGeneralLinearGroup₂ F)) (K : Option ℕ → EndValuedKernel D i)
  (𝓜 : Rep.{0} (PolynomialHeckeRing F n) (UUq L)) (e : 𝓜.V ≃+ IndS F.Pt (Z.Pkt.𝒞.F n) (aO D i)) [Algebra (OE E) (Ol l)]
  (κ : Representation (OE E) (unitaryProductLevel₂ Jn) (aO D i).X) (ev : (indRep F.Pt (Z.Pkt.𝒞.F n) (aO D i)).V →+ (UUa L → (aO D i).X))
  (hK : ∀ k : unitaryProductLevel₂ Jn, F.Gl.jU k.1 ∈ F.Pt.K), (S₀ : Set (Pl L)) = UnitaryTraceFormula.ovP L l →
  (∀ y, F.Gl.jU (sp y) = y ∧ ∀ w ∉ UnitaryTraceFormula.ovP L l, unitaryLocalComponent w (sp y) = 1) → (∀ w, (∀ j, w ≠ F.Λ.w n j) → Jn w = F.Jt w) →
  (∀ j, Jn (F.Λ.w n j) = NormFunctor.IwahoriPowerSubgroup (F.Λ.w n j) (2 * Rank.r) (l ^ n)) →
  (∀ o : OE E, AutomorphicCohomology.toQ (p := l) o = o) → D.Ok μ → IsKernelLevelModule Z D n i K 𝓜 e → (∀ x, IsKernelOfTensorOperator D (coeffDiscriminantScalar c c' x) (z x) i (K x)) →
  (∀ x, IsCommutingHeckeKernel F.Pt (D.V.q i) (K x)) → (F.I ^ F.Λ.κ n • ⊤ : Submodule (OE E) (aO D i).X) = ⊥ →
  AutomorphicCohomology.IsInducedFunctionModule (rationalToAdelicUnitary₂ L) (unitaryProductLevel₂ Jn) κ (indRep F.Pt (Z.Pkt.𝒞.F n) (aO D i)) ev →
  (∀ (k : unitaryProductLevel₂ Jn) (hk : F.Gl.jU k.1 ∈ F.Pt.Δ), κ k = (aO D i).act ⟨_, hk⟩) →
  (∀ j, AutomorphicCohomology.KerOp (Λ := OE E) (indRep F.Pt (Z.Pkt.𝒞.F n) (aO D i)) ev (MvPolynomial.C (F.𝒬t.op F.I n j))
    ((F.𝒬t.X n j).map fun x => Finsupp.single ((sp (F.Gl.jU x.1))⁻¹ * x.1) 1).sum) →
  (∀ Zk β, IsKer F.Pt (Z.Pkt.𝒞.F n) (aO D i) Zk β → ∀ x g, ev (β.hom x) g = Zk.sum fun y φ => φ (ev x (g * sp y))) →
  ∀ a a' (x : 𝓜.V), F.twistedPlaceIndex n a = F.twistedPlaceIndex n a' → PolynomialHeckeRing.c F n (MvPolynomial.X a - MvPolynomial.X a') • x = 0

theorem depthAndOperatorConditions_of (hB : SphericalOperatorCondition) (hC : KernelOperatorCondition) (hD : SameIndexOperatorsAgree) : DepthAndOperatorConditions := by
  intro hKL hI _ l _ E L _ _ q U _ _ F Z hF hZ hBd 𝒢 h𝒢 S₀ sp Jn n i μ D c c' z K 𝓜 e _ κ ev hK hS₀ hsp hJt hJone htoQ hDk hM hKz hHk htor
    hIM hκ hop hker
  exact ⟨LocalCharacterDepth.cont_kap D i hF hDk hS₀ hK,
    hB hKL hI l E L q U F Z hF hZ hBd 𝒢 h𝒢 S₀ sp Jn n i μ D c c' z K 𝓜 e κ ev hK hS₀ hsp hJt hJone htoQ hDk hM hKz hHk htor hIM hκ hop hker,
    hC hKL hI l E L q U F Z hF hZ hBd 𝒢 h𝒢 S₀ sp Jn n i μ D c c' z K 𝓜 e κ ev hK hS₀ hsp hJt hJone htoQ hDk hM hKz hHk htor hIM hκ hop hker,
    hD hKL hI l E L q U F Z hF hZ hBd 𝒢 h𝒢 S₀ sp Jn n i μ D c c' z K 𝓜 e κ ev hK hS₀ hsp hJt hJone htoQ hDk hM hKz hHk htor hIM hκ hop hker⟩

theorem kernelModuleIsInducedOfKernelLaw_of3 (hB : SphericalOperatorCondition) (hC : KernelOperatorCondition) (hD : SameIndexOperatorsAgree) : KernelModuleIsInducedOfKernelLaw := kernelModuleIsInducedOfKernelLaw_of (depthAndOperatorConditions_of hB hC hD)

end InducedGlobalDatumOperators
end NearbyCycles
end
end
