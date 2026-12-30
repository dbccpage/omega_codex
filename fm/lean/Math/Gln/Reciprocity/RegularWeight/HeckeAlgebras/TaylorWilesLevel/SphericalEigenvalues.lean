import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.SphericalHeckeOperators
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalOperators.SphericalVectors
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.FreeModule
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.TaylorWilesPlaces
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.BlockPath
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.LevelCochains.FunctionSpaces
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.LocalFactor
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.AbstractAutomorphicData
import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.FiniteDomains
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.GoodPlaces
section

open scoped Matrix NumberField
open IsDedekindDomain
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (cl supp)

noncomputable section
namespace FramedDeformation.SphericalHeckeEigenvalues
open TameTaylorWilesSystems TameTaylorWilesSystems.ParahoricBlocks IwahoriCharacters IntegralUnitriangular₂ DoubleCosetRepresentatives₅ UnitarySimilitudeShimura.HeckePolynomialTransfer UnitaryFormTowers

def SphericalEigenvalueFormula : Prop := ∀ (x : Pt) (a : ℕ) (ρ : Rp (GLv (Fin a) x.v)) (ϖ : (Fv x.v)ˣ), ρ.Good → _root_.TameTaylorWilesSystems.Unif ϖ → 0 < a →
  Iso ρ.π (Kx x.v a) 1 ≠ ⊥ → ∃ z : Fin a → ℂ,
    supp (_root_.LocalHarmonicAnalysis.LinkedSegments.cl (x := x) ρ) = _root_.Finset.univ.val.map (fun i => BaseChangeAndInduction.ch (BaseChangeAndInduction.nu x (z i))) ∧
    ∀ k ≤ a, ∀ y ∈ Iso ρ.π (Kx x.v a) 1, hkR ρ.π (Kx x.v a) (Kx x.v a) 1 (diagonalPowerOnSet ϖ (firstS a k)) y =
      ((Ideal.absNorm x.v.asIdeal : ℂ) ^ (((k * (a - k) : ℕ) : ℂ) / 2) *
        ∑ S ∈ Finset.powersetCard k _root_.Finset.univ, ∏ i ∈ S, (BaseChangeAndInduction.nu x (z i) ϖ : ℂ)) • y

theorem sphericalEigenvalueFormula_holds : SphericalEigenvalueFormula := by
  intro x a ρ ϖ hg hϖ ha hne
  obtain ⟨y0, hy0, y00⟩ := (Submodule.ne_bot_iff _).1 hne
  have s : ρ.Sph := ⟨y0, y00, fun k hk => by
    have := (mem_Iso ρ.π).1 hy0 k (by rw [_root_.TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃]; exact hk)
    simpa using this⟩
  obtain ⟨z0, s', z, hsub, -⟩ := ParahoricBlocks.exists_hecke hg s
  have hα : HeckeM ρ fun i => (_root_.SymplecticTransfer.qv x.v : ℂ) ^ (- z i) := ⟨s, z, hsub, fun _ => rfl⟩
  refine ⟨z, ?_, fun k hk y hy => ?_⟩
  · rw [BaseChangeAndInduction.CuspFormLocalComponents₂.supp_borel hg hsub, Multiset.map_map]; rfl
  · rw [ParahoricBlocks.sph_j ParahoricHeckeTheory.finIdx hα hϖ hk hy, UnitaryTraceFormula.LocalRepresentationTraces.delta (w := x.v) hk]
    have e2 : (_root_.SymplecticTransfer.qv x.v : ℂ) = (Ideal.absNorm x.v.asIdeal : ℂ) := by simp [_root_.SymplecticTransfer.qv]
    rw [e2]
    congr 2
    refine Finset.sum_congr rfl fun S _ => _root_.Finset.prod_congr rfl fun i _ => ?_
    simp [ParahoricBlocks.nu_unif hϖ, e2]
end FramedDeformation.SphericalHeckeEigenvalues
end
end
section

namespace FramedDeformation.DefiniteUnitaryForms

theorem sphericalHeckeAction_holds : FramedDeformation.DefiniteUnitaryForms.T.SphericalHeckeAction := by
  intro x a k ρ ϖ hg hϖ ha hk hne
  obtain ⟨z, h1, h2⟩ := FramedDeformation.SphericalHeckeEigenvalues.sphericalEigenvalueFormula_holds x a ρ ϖ hg hϖ ha hne
  refine ⟨z, h1, fun y hy => ?_⟩
  rw [h2 k hk y hy]
  congr 3
  rw [Nat.cast_mul, Nat.cast_sub hk]

end FramedDeformation.DefiniteUnitaryForms
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.TWPlacesApart

theorem same_symm {k : Fld} {P P' : Ideal Zb} (h : Same k P P') : Same k P' P := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨g⁻¹, (Gal k).inv_mem hg, by rw [smul_smul, inv_mul_cancel, one_smul]⟩

theorem same_trans {k : Fld} {P P' P'' : Ideal Zb} (h : Same k P P') (h' : Same k P' P'') : Same k P P'' := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨g', hg', rfl⟩ := h'
  exact ⟨g' * g, (Gal k).mul_mem hg' hg, by rw [smul_smul]⟩

theorem same_mono {k k' : Fld} (hk : Gal k' ≤ Gal k) {P P' : Ideal Zb} (h : Same k' P P') : Same k P P' := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨g, hk hg, rfl⟩

theorem loc_conj {F L : Fld} (hLF : Gal L ≤ Gal F) {P : Ideal Zb} (h : AutomorphyLiftingStatement.loc F P ≤ Gal L) {g : G}
    (hg : g ∈ Gal L) : AutomorphyLiftingStatement.loc F (g • P) ≤ Gal L := by
  intro x hx
  have hx1 : x • g • P = g • P := hx.1
  have hx2 : x ∈ Gal F := hx.2
  have hgF : g⁻¹ * x * g ∈ Dec P := by
    show (g⁻¹ * x * g) • P = P
    rw [mul_smul, mul_smul, hx1, inv_smul_smul]
  have hm : g⁻¹ * x * g ∈ Gal L :=
    h ⟨hgF, (Gal F).mul_mem ((Gal F).mul_mem ((Gal F).inv_mem (hLF hg)) hx2) (hLF hg)⟩
  have e : x = g * (g⁻¹ * x * g) * g⁻¹ := by group
  rw [e]
  exact (Gal L).mul_mem ((Gal L).mul_mem hg hm) ((Gal L).inv_mem hg)

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} {D : GlobalLiftingData l E m} [NumberField D.L] {q : ℕ} {Q : TaylorWilesPrimes q}
  {n : ℕ} (hD : D.Ok) (hQ : Q.Ok l n D.F D.L D.T)
include hQ

theorem liesOver_wQ (i : Fin q) : TameTaylorWilesSystems.Ov (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) Q i) (Q.P i) := by
  have := hQ.max i
  exact Classical.epsilon_spec (p := fun w : TameTaylorWilesSystems.Pl D.L => TameTaylorWilesSystems.Ov w (Q.P i))
    ⟨CharactersWithLocalConditions.placeUnderMaximalIdeal₃ D.L (Q.P i), hQ.max i, rfl⟩

theorem exists_conj_taylorWilesPrime_of_liesOver {i : Fin q} {P : Ideal Zb} (hP : TameTaylorWilesSystems.Ov (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) Q i) P) :
    ∃ g ∈ Gal D.L, P = g • Q.P i :=
  TameTaylorWilesSystems.TaylorWilesLevels.same_of_over (liesOver_wQ hQ i) hP

include hD
theorem goodPlace_wQ (i : Fin q) : TameTaylorWilesSystems.Gd D.F D.T (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) Q i) := by
  have hLF : Gal D.L ≤ Gal D.F := CharactersWithLocalConditions.Gal_anti hD.cm.le
  intro P hP
  obtain ⟨g, hg, rfl⟩ := exists_conj_taylorWilesPrime_of_liesOver hQ hP
  refine ⟨fun P' hP' hs => hQ.out i P' hP' ?_, loc_conj hLF (le_trans (hQ.split i) inf_le_left) hg⟩
  exact same_trans hs (same_symm (same_mono hLF ⟨g, hg, rfl⟩))

theorem apart_taylorWilesPlace_of_ne {i j : Fin q} (hij : i ≠ j) :
    TameTaylorWilesSystems.Apart D.F (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) Q i) (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) Q j) := by
  have hLF : Gal D.L ≤ Gal D.F := CharactersWithLocalConditions.Gal_anti hD.cm.le
  intro P P' hP hP' hs
  obtain ⟨g, hg, rfl⟩ := exists_conj_taylorWilesPrime_of_liesOver hQ hP
  obtain ⟨g', hg', rfl⟩ := exists_conj_taylorWilesPrime_of_liesOver hQ hP'
  exact hij (hQ.inj i j (same_trans (same_mono hLF ⟨g, hg, rfl⟩)
    (same_trans hs (same_symm (same_mono hLF ⟨g', hg', rfl⟩)))))

theorem apart_of {w : TameTaylorWilesSystems.Pl D.L} {j : Fin q} (hw : ∀ P, TameTaylorWilesSystems.Ov w P → ¬ Same D.F P (Q.P j)) :
    TameTaylorWilesSystems.Apart D.F w (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) Q j) := by
  have hLF : Gal D.L ≤ Gal D.F := CharactersWithLocalConditions.Gal_anti hD.cm.le
  intro P P' hP hP' hs
  obtain ⟨g', hg', rfl⟩ := exists_conj_taylorWilesPrime_of_liesOver hQ hP'
  exact hw P hP (same_trans hs (same_symm (same_mono hLF ⟨g', hg', rfl⟩)))
end
end FramedDeformation.TWPlacesApart
end
end
section

open scoped Matrix Classical NumberField TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter IsDedekindDomain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section

namespace FramedDeformation.TWLevelCoefficients
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.TameSemisimpleStatements
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {iw : Prop}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}
  (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) (n : ℕ)

def cfF (f : 𝒜.Γ → 𝒜.ι₀ → OE E) : 𝒜.Γ → 𝒜.ι₀ → Ql l := fun x j => algebraMap (OE E) (Ql l) (f x j)

theorem tr_apply {w : TameTaylorWilesSystems.Pl D.L} (A : Type) [CommRing A] (g : TameTaylorWilesSystems.Gv w m) (f : 𝒜.Γ → 𝒜.ι₀ → A) (x : 𝒜.Γ) :
    𝒜.Fc.tr w A 𝒜.ι₀ g f x = f (x * 𝒜.Fc.i w g) := rfl

theorem baseChangeMap_baseChange_eq (T : Module.End (OE E) (TaylorWilesIntegralForms 𝒜 Q n)) (Φ : Module.End (Ql l) (𝒜.Γ → 𝒜.ι₀ → Ql l))
    (h : ∀ v : TaylorWilesIntegralForms 𝒜 Q n, cfF 𝒜 (T v : 𝒜.Γ → 𝒜.ι₀ → OE E) = Φ (cfF 𝒜 v)) (w : Ql l ⊗[OE E] TaylorWilesIntegralForms 𝒜 Q n) :
    kap 𝒜 Q n (T.baseChange (Ql l) w) = Φ (kap 𝒜 Q n w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul c v =>
    simp only [LinearMap.baseChange_tmul, kap, LinearMap.liftBaseChange_tmul, map_smul]
    congr 1
    exact h v
  | add x y hx hy => simp only [map_add, hx, hy]

theorem coeffExtension_mem_forms {v : 𝒜.Γ → 𝒜.ι₀ → OE E} (hv : v ∈ M1 𝒜 Q (l ^ n)) :
    cfF 𝒜 v ∈ TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ (KlQ 𝒜 Q (l ^ n)) fun g => (𝒜.τ g).map ((↑) : OE E → Ql l) := by
  refine ⟨fun δ hδ x => ?_, fun u hu x => ?_⟩
  · funext j; simp [cfF, hv.1 δ hδ x]
  · funext j
    have e : algebraMap (OE E) (Ql l) ((𝒜.τ u *ᵥ v (x * u)) j) = algebraMap (OE E) (Ql l) (v x j) := by
      rw [hv.2 u hu x]
    rw [RingHom.map_mulVec] at e
    exact e

theorem kap_mem (w : Ql l ⊗[OE E] TaylorWilesIntegralForms 𝒜 Q n) :
    kap 𝒜 Q n w ∈ TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ (KlQ 𝒜 Q (l ^ n)) fun g => (𝒜.τ g).map ((↑) : OE E → Ql l) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul c v =>
    simp only [kap, LinearMap.liftBaseChange_tmul]
    exact Submodule.smul_mem _ c (coeffExtension_mem_forms 𝒜 Q n v.2)
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

theorem mem_twLevel {M : ℕ} {u : 𝒜.Γ} : u ∈ KlQ 𝒜 Q M ↔
    u ∈ 𝒜.U ∧ ∀ i, 𝒜.Fc.p (taylorWilesPlace Q i) u ∈ NormFunctor.IwahoriPowerSubgroup (taylorWilesPlace (D := D) Q i) m M := by
  simp [KlQ, Subgroup.mem_inf, Subgroup.mem_iInf, Subgroup.mem_comap]

theorem tau_i {w : TameTaylorWilesSystems.Pl D.L} (hw : TameTaylorWilesSystems.Gd D.F D.T w) (k : TameTaylorWilesSystems.Gv w m) : 𝒜.τ (𝒜.Fc.i w k) = 1 := by
  have := 𝒜.A.inv w hw 1 k
  rw [one_mul] at this
  rw [this, 𝒜.A.rep.1]

end FramedDeformation.TWLevelCoefficients
end
end
section

open scoped Matrix Classical NumberField TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter IsDedekindDomain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section

namespace FramedDeformation.TWLevelStability
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.TameSemisimpleStatements
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {iw : Prop}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}
  (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) (n : ℕ)

theorem i_p_wQ_mem_KlQ (hy : HeckeModuleLevelHypotheses 𝒜 Q n) (z : Fin q) {M : ℕ} :
    ∀ u ∈ KlQ 𝒜 Q M, 𝒜.Fc.i (taylorWilesPlace Q z) (𝒜.Fc.p (taylorWilesPlace Q z) u) ∈ KlQ 𝒜 Q M := by
  intro u hu
  have gd := fun j => FramedDeformation.TWPlacesApart.goodPlace_wQ hy.1 hy.2.2.2.2.2.1 (Q := Q) j
  rw [FramedDeformation.TWLevelCoefficients.mem_twLevel] at hu ⊢
  refine ⟨𝒜.Fc.iU _ (gd z) _ (𝒜.Fc.pU _ (gd z) u hu.1), fun j => ?_⟩
  by_cases hj : z = j
  · subst hj; rw [𝒜.Fc.pi _ (gd z)]; exact hu.2 z
  · rw [𝒜.Fc.po _ _ (gd z) (gd j) (FramedDeformation.TWPlacesApart.apart_taylorWilesPlace_of_ne hy.1 hy.2.2.2.2.2.1 hj)]; exact one_mem _

theorem hS_of (hy : HeckeModuleLevelHypotheses 𝒜 Q n) {w : TameTaylorWilesSystems.Pl D.L} (hw : TameTaylorWilesSystems.Gd D.F D.T w)
    (hA : ∀ j, TameTaylorWilesSystems.Apart D.F w (taylorWilesPlace (D := D) Q j)) {M : ℕ} :
    ∀ k ∈ TameTaylorWilesSystems.Kx w m, 𝒜.Fc.i w k ∈ KlQ 𝒜 Q M := by
  intro k hk
  rw [FramedDeformation.TWLevelCoefficients.mem_twLevel]
  refine ⟨𝒜.Fc.iU w hw k hk, fun j => ?_⟩
  rw [𝒜.Fc.po _ _ hw (FramedDeformation.TWPlacesApart.goodPlace_wQ hy.1 hy.2.2.2.2.2.1 j) (hA j)]; exact one_mem _

omit [NumberField D.L] in
theorem gd_plc₂ (i : I₀ D) : TameTaylorWilesSystems.Gd D.F D.T (frobeniusPlace i) := by
  obtain ⟨P, hg, -, -⟩ := Classical.choose_spec i.2
  exact hg.1

theorem apart_plc_wQ (hy : HeckeModuleLevelHypotheses 𝒜 Q n) (i : PlacesAwayFromTaylorWiles D Q) (j : Fin q) : TameTaylorWilesSystems.Apart D.F (frobeniusPlace i.1) (taylorWilesPlace (D := D) Q j) :=
  FramedDeformation.TWPlacesApart.apart_of hy.1 hy.2.2.2.2.2.1 (i.2 j)

theorem exists_extension_heckeOp_preserving_pieces {w : TameTaylorWilesSystems.Pl D.L} (hw : TameTaylorWilesSystems.Gd D.F D.T w)
    (hK : ∀ u ∈ KlQ 𝒜 Q (l ^ n), 𝒜.Fc.i w (𝒜.Fc.p w u) ∈ KlQ 𝒜 Q (l ^ n)) (h : TameTaylorWilesSystems.Gv w m) :
    ∃ Φ : Module.End (Ql l) (𝒜.Γ → 𝒜.ι₀ → Ql l), (∀ x, ∀ f ∈ 𝒜.A.V x, Φ f ∈ 𝒜.A.V x) ∧
      ∀ v : TaylorWilesIntegralForms 𝒜 Q n, FramedDeformation.TWLevelCoefficients.cfF 𝒜 (TameTaylorWilesSystems.hk (KlQ 𝒜 Q (l ^ n)) (KlQ 𝒜 Q (l ^ n)) 𝒜.τ (𝒜.Fc.i w h) v) =
        Φ (FramedDeformation.TWLevelCoefficients.cfF 𝒜 v) := by
  obtain ⟨s, hs⟩ := FramedDeformation.HeckeOperatorComparison.hecke_eq_sum_translate (A := OE E) (ι := 𝒜.ι₀) 𝒜.Fc (τ := 𝒜.τ) (Δ := 𝒜.Δ) hw
    (𝒜.A.inv w hw) hK h
  refine ⟨∑ c ∈ s, 𝒜.Fc.tr w (Ql l) 𝒜.ι₀ (𝒜.Fc.p w (c.out : KlQ 𝒜 Q (l ^ n)) * h), ?_, ?_⟩
  · intro x f hf
    rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun c _ => 𝒜.A.stab x w hw _ f hf
  · intro v
    rw [hs v v.2, LinearMap.sum_apply]
    funext x j
    simp only [FramedDeformation.TWLevelCoefficients.cfF, Finset.sum_apply, map_sum]
    rfl

theorem exists_extension_generator_preserving_pieces (hy : HeckeModuleLevelHypotheses 𝒜 Q n) (s : PlacesAwayFromTaylorWiles D Q ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m)) :
    ∃ Φ : Module.End (Ql l) (𝒜.Γ → 𝒜.ι₀ → Ql l), (∀ x, ∀ f ∈ 𝒜.A.V x, Φ f ∈ 𝒜.A.V x) ∧
      ∀ v : TaylorWilesIntegralForms 𝒜 Q n, FramedDeformation.TWLevelCoefficients.cfF 𝒜 (opG 𝒜 Q n s v) = Φ (FramedDeformation.TWLevelCoefficients.cfF 𝒜 v) := by
  have gd := fun j => FramedDeformation.TWPlacesApart.goodPlace_wQ hy.1 hy.2.2.2.2.2.1 (Q := Q) j
  rcases s with i | z | z
  · exact exists_extension_heckeOp_preserving_pieces 𝒜 Q n (gd_plc₂ i.1) (fun u hu => hS_of 𝒜 Q n hy (gd_plc₂ i.1) (apart_plc_wQ 𝒜 Q n hy i) _
      (𝒜.Fc.pU _ (gd_plc₂ i.1) u ((FramedDeformation.TWLevelCoefficients.mem_twLevel 𝒜 Q).1 hu).1)) _
  · exact ⟨𝒜.Fc.tr (taylorWilesPlace Q z.1) (Ql l) 𝒜.ι₀ (NormFunctor.diagonalUnitAt (FramedDeformation.AuxiliaryLevelStatements.uQ (D := D) Q z.1) z.2),
      fun x f hf => 𝒜.A.stab x _ (gd z.1) _ f hf, fun v => rfl⟩
  · exact exists_extension_heckeOp_preserving_pieces 𝒜 Q n (gd z.1) (i_p_wQ_mem_KlQ 𝒜 Q n hy z.1) _

theorem gen_mem (hy : HeckeModuleLevelHypotheses 𝒜 Q n) (act : DefiniteSystemTruncation.THk E (PlacesAwayFromTaylorWiles D Q) q m →ₐ[OE E] Module.End (OE E) (TaylorWilesIntegralForms 𝒜 Q n))
    (hr : Real 𝒜 Q n act) (s : PlacesAwayFromTaylorWiles D Q ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m)) (x : 𝒜.A.X) :
    ∀ w ∈ ConstituentAtLevel 𝒜 Q n x, (act (MvPolynomial.X s)).baseChange (Ql l) w ∈ ConstituentAtLevel 𝒜 Q n x := by
  intro w hw
  obtain ⟨Φ, hΦ, hc⟩ := exists_extension_generator_preserving_pieces 𝒜 Q n hy s
  show kap 𝒜 Q n _ ∈ 𝒜.A.V x
  rw [FramedDeformation.TWLevelCoefficients.baseChangeMap_baseChange_eq 𝒜 Q n _ Φ (fun v => by rw [hr s v]; exact hc v)]
  exact hΦ x _ hw

theorem stab (hy : HeckeModuleLevelHypotheses 𝒜 Q n) (act : DefiniteSystemTruncation.THk E (PlacesAwayFromTaylorWiles D Q) q m →ₐ[OE E] Module.End (OE E) (TaylorWilesIntegralForms 𝒜 Q n))
    (hr : Real 𝒜 Q n act) (p : DefiniteSystemTruncation.THk E (PlacesAwayFromTaylorWiles D Q) q m) (x : 𝒜.A.X) :
    ∀ w ∈ ConstituentAtLevel 𝒜 Q n x, (act p).baseChange (Ql l) w ∈ ConstituentAtLevel 𝒜 Q n x := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    intro w hw
    have e : act (MvPolynomial.C a) = algebraMap (OE E) (Module.End (OE E) (TaylorWilesIntegralForms 𝒜 Q n)) a := by
      rw [← MvPolynomial.algebraMap_eq]; exact act.commutes a
    rw [e, Module.algebraMap_end_eq_smul_id, LinearMap.baseChange_smul, LinearMap.baseChange_id,
      LinearMap.smul_apply, LinearMap.id_apply]
    exact Submodule.smul_of_tower_mem _ a hw
  | add p r hp hr' =>
    intro w hw
    rw [map_add, LinearMap.baseChange_add, LinearMap.add_apply]
    exact add_mem (hp w hw) (hr' w hw)
  | mul_X p s hp =>
    intro w hw
    rw [map_mul, LinearMap.baseChange_mul, Module.End.mul_apply]
    exact hp _ (gen_mem 𝒜 Q n hy act hr s x w hw)

end FramedDeformation.TWLevelStability
end
end
section

open scoped Matrix Classical NumberField TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter IsDedekindDomain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section

namespace FramedDeformation.TWLevelUnramifiedTrace
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.TameSemisimpleStatements
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {iw : Prop}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}
  (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) (n : ℕ)

theorem coeffExtension_hecke_eq_sphericalHeckeOp (hy : HeckeModuleLevelHypotheses 𝒜 Q n) {w : TameTaylorWilesSystems.Pl D.L} (hw : TameTaylorWilesSystems.Gd D.F D.T w)
    (hS : ∀ k ∈ TameTaylorWilesSystems.Kx w m, 𝒜.Fc.i w k ∈ KlQ 𝒜 Q (l ^ n)) (h : TameTaylorWilesSystems.Gv w m) (v : TaylorWilesIntegralForms 𝒜 Q n) :
    FramedDeformation.TWLevelCoefficients.cfF 𝒜 (TameTaylorWilesSystems.hk (KlQ 𝒜 Q (l ^ n)) (KlQ 𝒜 Q (l ^ n)) 𝒜.τ (𝒜.Fc.i w h) v) =
      TameTaylorWilesSystems.hkR (𝒜.Fc.tr w (Ql l) 𝒜.ι₀) (TameTaylorWilesSystems.Kx w m) (TameTaylorWilesSystems.Kx w m) 1 h (FramedDeformation.TWLevelCoefficients.cfF 𝒜 v) := by
  have hfin := (TameTaylorWilesSystems.finIdx _ w m (fun _ => 0) (fun _ => 0) h).1
  rw [FramedDeformation.HeckeOperatorComparison.hk_local_eq_hkR 𝒜.Fc (K := KlQ 𝒜 Q (l ^ n)) hw inf_le_left hS h hfin (𝒜.A.inv w hw) (FramedDeformation.TWLevelCoefficients.tau_i 𝒜 hw) v.2]
  have := Fintype.ofFinite (TameTaylorWilesSystems.Kx w m ⧸ TameTaylorWilesSystems.cap (TameTaylorWilesSystems.Kx w m) (TameTaylorWilesSystems.Kx w m) h)
  rw [TameTaylorWilesSystems.hkR, TameTaylorWilesSystems.hkR, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, LinearMap.sum_apply,
    LinearMap.sum_apply]
  funext x j
  simp only [FramedDeformation.TWLevelCoefficients.cfF, Finset.sum_apply, map_sum, Pi.one_apply, one_smul]
  rfl

theorem mem_iso {w : TameTaylorWilesSystems.Pl D.L} {f : 𝒜.Γ → 𝒜.ι₀ → Ql l}
    (h : ∀ k ∈ TameTaylorWilesSystems.Kx w m, 𝒜.Fc.tr w (Ql l) 𝒜.ι₀ k f = f) :
    f ∈ TameTaylorWilesSystems.Iso (𝒜.Fc.tr w (Ql l) 𝒜.ι₀) (TameTaylorWilesSystems.Kx w m) 1 := by
  simp only [TameTaylorWilesSystems.Iso, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, Pi.one_apply, one_smul,
    Module.End.one_apply]
  intro k hk
  rw [h k hk, sub_self]

theorem kap_iso (hy : HeckeModuleLevelHypotheses 𝒜 Q n) {w : TameTaylorWilesSystems.Pl D.L} (hw : TameTaylorWilesSystems.Gd D.F D.T w)
    (hS : ∀ k ∈ TameTaylorWilesSystems.Kx w m, 𝒜.Fc.i w k ∈ KlQ 𝒜 Q (l ^ n)) (v : Ql l ⊗[OE E] TaylorWilesIntegralForms 𝒜 Q n) :
    kap 𝒜 Q n v ∈ TameTaylorWilesSystems.Iso (𝒜.Fc.tr w (Ql l) 𝒜.ι₀) (TameTaylorWilesSystems.Kx w m) 1 := by
  refine mem_iso 𝒜 (FramedDeformation.HeckeOperatorComparison.iso_of 𝒜.Fc hS (fun k => ?_) (FramedDeformation.TWLevelCoefficients.kap_mem 𝒜 Q n v))
  show (𝒜.τ (𝒜.Fc.i w k)).map _ = 1
  rw [FramedDeformation.TWLevelCoefficients.tau_i 𝒜 hw k]
  exact Matrix.map_one _ rfl rfl

end FramedDeformation.TWLevelUnramifiedTrace

namespace FramedDeformation.TWLevelUnramifiedTrace
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.TameSemisimpleStatements
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {iw : Prop}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}
  (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) (n : ℕ)

theorem trX (hy : HeckeModuleLevelHypotheses 𝒜 Q n) (hinj : Function.Injective (kap 𝒜 Q n))
    (act : DefiniteSystemTruncation.THk E (PlacesAwayFromTaylorWiles D Q) q m →ₐ[OE E] Module.End (OE E) (TaylorWilesIntegralForms 𝒜 Q n)) (hr : Real 𝒜 Q n act)
    (i : PlacesAwayFromTaylorWiles D Q) (x : 𝒜.A.X) (w : Ql l ⊗[OE E] TaylorWilesIntegralForms 𝒜 Q n) (hw : w ∈ ConstituentAtLevel 𝒜 Q n x) :
    (act (MvPolynomial.X (Sum.inl i))).baseChange (Ql l) w = (gen (𝒜.A.r x) (frb i.1)⁻¹).val.trace • w := by
  have hwg := FramedDeformation.TWLevelStability.gd_plc₂ i.1
  have hS := FramedDeformation.TWLevelStability.hS_of 𝒜 Q n hy hwg (FramedDeformation.TWLevelStability.apart_plc_wQ 𝒜 Q n hy i) (M := l ^ n)
  have e1 := FramedDeformation.TWLevelCoefficients.baseChangeMap_baseChange_eq 𝒜 Q n (act (MvPolynomial.X (Sum.inl i)))
    (TameTaylorWilesSystems.hkR (𝒜.Fc.tr (frobeniusPlace i.1) (Ql l) 𝒜.ι₀) (TameTaylorWilesSystems.Kx (frobeniusPlace i.1) m) (TameTaylorWilesSystems.Kx (frobeniusPlace i.1) m) 1
      (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace i.1)) (TameTaylorWilesSystems.firstS m 1)))
    (fun v => by rw [hr (Sum.inl i) v]; exact coeffExtension_hecke_eq_sphericalHeckeOp 𝒜 Q n hy hwg hS _ v) w
  have hiso := kap_iso 𝒜 Q n hy hwg hS w
  by_cases h0 : kap 𝒜 Q n w = 0
  · have : w = 0 := hinj (h0.trans (map_zero _).symm)
    subst this; simp
  have hne : 𝒜.A.V x ⊓ TameTaylorWilesSystems.Iso (𝒜.Fc.tr (frobeniusPlace i.1) (Ql l) 𝒜.ι₀) (TameTaylorWilesSystems.Kx (frobeniusPlace i.1) m) 1 ≠ ⊥ :=
    (Submodule.ne_bot_iff _).2 ⟨kap 𝒜 Q n w, ⟨hw, hiso⟩, h0⟩
  obtain ⟨P, -, hov, hfrob⟩ := Classical.choose_spec i.1.2
  have e2 := (𝒜.A.sph x (frobeniusPlace i.1) P hwg hov hne).2 (uf 𝒜 (frobeniusPlace i.1)) (frb i.1)
    (Classical.choose_spec (𝒜.uni (frobeniusPlace i.1))) hfrob (kap 𝒜 Q n w) ⟨hw, hiso⟩
  apply hinj
  rw [e1, e2, map_smul]

theorem unr (hy : HeckeModuleLevelHypotheses 𝒜 Q n) (hinj : Function.Injective (kap 𝒜 Q n)) (x : 𝒜.A.X) (hx : ConstituentAtLevel 𝒜 Q n x ≠ ⊥)
    (P : Ideal Zb) (hP : P.IsMaximal) (ho : GreenbergWilesCohomology.Out D.F D.T P) (hQ' : ∀ i, ¬ Same D.F (Q.P i) P) :
    Unram D.L P (𝒜.A.r x) := by
  by_cases hs : loc D.F P ≤ Gal D.L
  swap
  · exact 𝒜.A.inert x P hP ho hs
  have hLF : Gal D.L ≤ Gal D.F := CharactersWithLocalConditions.Gal_anti hy.1.cm.le
  have hov : TameTaylorWilesSystems.Ov (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ D.L P) P := ⟨hP, rfl⟩
  have hwg : TameTaylorWilesSystems.Gd D.F D.T (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ D.L P) := by
    intro P' hP'
    obtain ⟨g, hg, rfl⟩ := TameTaylorWilesSystems.TaylorWilesLevels.same_of_over hov hP'
    exact ⟨fun P'' hP'' hs' => ho P'' hP'' (FramedDeformation.TWPlacesApart.same_trans hs'
      (FramedDeformation.TWPlacesApart.same_symm (FramedDeformation.TWPlacesApart.same_mono hLF ⟨g, hg, rfl⟩))), FramedDeformation.TWPlacesApart.loc_conj hLF hs hg⟩
  have hA : ∀ j, TameTaylorWilesSystems.Apart D.F (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ D.L P) (taylorWilesPlace (D := D) Q j) := fun j =>
    FramedDeformation.TWPlacesApart.apart_of hy.1 hy.2.2.2.2.2.1 fun P₁ hP₁ hs₁ => by
      obtain ⟨g, hg, rfl⟩ := TameTaylorWilesSystems.TaylorWilesLevels.same_of_over hov hP₁
      exact hQ' j (FramedDeformation.TWPlacesApart.same_symm (FramedDeformation.TWPlacesApart.same_trans (FramedDeformation.TWPlacesApart.same_mono hLF ⟨g, hg, rfl⟩) hs₁))
  have hS := FramedDeformation.TWLevelStability.hS_of 𝒜 Q n hy hwg hA (M := l ^ n)
  obtain ⟨w0, hw0, hne0⟩ := (Submodule.ne_bot_iff _).1 hx
  have hk0 : kap 𝒜 Q n w0 ≠ 0 := fun h0 => hne0 (hinj (h0.trans (map_zero _).symm))
  exact (𝒜.A.sph x _ P hwg hov ((Submodule.ne_bot_iff _).2
    ⟨kap 𝒜 Q n w0, ⟨hw0, kap_iso 𝒜 Q n hy hwg hS w0⟩, hk0⟩)).1

end FramedDeformation.TWLevelUnramifiedTrace
end
end
section

open scoped Matrix Classical NumberField TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter IsDedekindDomain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section

theorem FramedDeformation.TameSemisimpleStatements.stab_holds : FramedDeformation.TameSemisimpleStatements.T.Stab := by
  intro l _ E m D _ C iw ι wt R' q Q n 𝒜 hy act hr p x w hw
  exact FramedDeformation.TWLevelStability.stab 𝒜 Q n hy act hr p x w hw

theorem FramedDeformation.TameSemisimpleStatements.trX_holds (hK : FramedDeformation.TameSemisimpleStatements.T.Kap) : FramedDeformation.TameSemisimpleStatements.T.TrX := by
  intro l _ E m D _ C iw ι wt R' q Q n 𝒜 hy act hr i x w hw
  exact FramedDeformation.TWLevelUnramifiedTrace.trX 𝒜 Q n hy (hK l E m D C iw ι wt R' q Q n 𝒜 hy).1 act hr i x w hw

theorem FramedDeformation.TameSemisimpleStatements.unr_holds (hK : FramedDeformation.TameSemisimpleStatements.T.Kap) : FramedDeformation.TameSemisimpleStatements.T.Unr := by
  intro l _ E m D _ C iw ι wt R' q Q n 𝒜 hy x hx P hP ho hQ
  exact FramedDeformation.TWLevelUnramifiedTrace.unr 𝒜 Q n hy (hK l E m D C iw ι wt R' q Q n 𝒜 hy).1 x hx P hP ho hQ

end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.TWPlacesGoodApart

theorem same_symm {k : Fld} {P P' : Ideal Zb} (h : Same k P P') : Same k P' P := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨g⁻¹, (Gal k).inv_mem hg, by rw [smul_smul, inv_mul_cancel, one_smul]⟩

theorem same_trans {k : Fld} {P P' P'' : Ideal Zb} (h : Same k P P') (h' : Same k P' P'') : Same k P P'' := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨g', hg', rfl⟩ := h'
  exact ⟨g' * g, (Gal k).mul_mem hg' hg, by rw [smul_smul]⟩

theorem same_mono {k k' : Fld} (hk : Gal k' ≤ Gal k) {P P' : Ideal Zb} (h : Same k' P P') : Same k P P' := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨g, hk hg, rfl⟩

theorem loc_conj {F L : Fld} (hLF : Gal L ≤ Gal F) {P : Ideal Zb} (h : AutomorphyLiftingStatement.loc F P ≤ Gal L) {g : G}
    (hg : g ∈ Gal L) :
    AutomorphyLiftingStatement.loc F (g • P) ≤ Gal L := by
  intro x hx
  have hx1 : x • g • P = g • P := hx.1
  have hx2 : x ∈ Gal F := hx.2
  have hgF : g⁻¹ * x * g ∈ Dec P := by
    show (g⁻¹ * x * g) • P = P
    rw [mul_smul, mul_smul, hx1, inv_smul_smul]
  have hm : g⁻¹ * x * g ∈ Gal L :=
    h ⟨hgF, (Gal F).mul_mem ((Gal F).mul_mem ((Gal F).inv_mem (hLF hg)) hx2) (hLF hg)⟩
  have e : x = g * (g⁻¹ * x * g) * g⁻¹ := by group
  rw [e]
  exact (Gal L).mul_mem ((Gal L).mul_mem hg hm) ((Gal L).inv_mem hg)

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} {D : GlobalLiftingData l E m} [NumberField D.L] {q : ℕ} {Q : TaylorWilesPrimes q}
  {n : ℕ} (hD : D.Ok) (hQ : Q.Ok l n D.F D.L D.T)
include hQ

theorem liesOver_wQ (i : Fin q) : TameTaylorWilesSystems.Ov (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) Q i) (Q.P i) := by
  have := hQ.max i
  exact Classical.epsilon_spec (p := fun w : TameTaylorWilesSystems.Pl D.L => TameTaylorWilesSystems.Ov w (Q.P i))
    ⟨CharactersWithLocalConditions.placeUnderMaximalIdeal₃ D.L (Q.P i), hQ.max i, rfl⟩

theorem conj_taylorWilesPrime_of_liesOver {i : Fin q} {P : Ideal Zb} (hP : TameTaylorWilesSystems.Ov (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) Q i) P) :
    ∃ g ∈ Gal D.L, P = g • Q.P i :=
  TameTaylorWilesSystems.TaylorWilesLevels.same_of_over (liesOver_wQ hQ i) hP

include hD
theorem goodPlace_wQ (i : Fin q) : TameTaylorWilesSystems.Gd D.F D.T (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) Q i) := by
  have hLF : Gal D.L ≤ Gal D.F := CharactersWithLocalConditions.Gal_anti hD.cm.le
  intro P hP
  obtain ⟨g, hg, rfl⟩ := conj_taylorWilesPrime_of_liesOver hQ hP
  refine ⟨fun P' hP' hs => hQ.out i P' hP' ?_, loc_conj hLF (le_trans (hQ.split i) inf_le_left) hg⟩
  exact same_trans hs (same_symm (same_mono hLF ⟨g, hg, rfl⟩))

theorem taylorWilesPlaces_apart {i j : Fin q} (hij : i ≠ j) :
    TameTaylorWilesSystems.Apart D.F (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) Q i) (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) Q j) := by
  have hLF : Gal D.L ≤ Gal D.F := CharactersWithLocalConditions.Gal_anti hD.cm.le
  intro P P' hP hP' hs
  obtain ⟨g, hg, rfl⟩ := conj_taylorWilesPrime_of_liesOver hQ hP
  obtain ⟨g', hg', rfl⟩ := conj_taylorWilesPrime_of_liesOver hQ hP'
  exact hij (hQ.inj i j (same_trans (same_mono hLF ⟨g, hg, rfl⟩)
    (same_trans hs (same_symm (same_mono hLF ⟨g', hg', rfl⟩)))))
end
end FramedDeformation.TWPlacesGoodApart

end
end
section

open scoped Matrix Classical NumberField TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter IsDedekindDomain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.TWLevelLocalCompatibility
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.TameSemisimpleStatements
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {iw : Prop}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}

def TaylorWilesPlaces₃ (D : GlobalLiftingData l E m) [NumberField D.L] {q : ℕ} (Q : TaylorWilesPrimes q) : Finset (TameTaylorWilesSystems.Pl D.L) :=
  Finset.univ.image (taylorWilesPlace (D := D) Q)

theorem taylorWilesLevel_eq_iInf (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) (M : ℕ) :
    KlQ 𝒜 Q M = 𝒜.U ⊓ ⨅ w ∈ TaylorWilesPlaces₃ D Q, (NormFunctor.IwahoriPowerSubgroup w m M).comap (𝒜.Fc.p w) := by
  ext g
  simp only [KlQ, TaylorWilesPlaces₃, Subgroup.mem_inf, Subgroup.mem_iInf, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hU, h⟩
    refine ⟨hU, ?_⟩
    rintro w ⟨i, rfl⟩
    exact h i
  · rintro ⟨hU, h⟩
    exact ⟨hU, fun i => h _ ⟨i, rfl⟩⟩

theorem openLevel_iwahoriPower_eq_taylorWilesForms (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) (n : ℕ) :
    𝒜.Fc.CharacterIsotypicForms 𝒜.Δ (fun g => (𝒜.τ g).map ((↑) : OE E → Ql l)) (TaylorWilesPlaces₃ D Q) (fun w => NormFunctor.IwahoriPowerSubgroup w m (l ^ n))
      (fun _ _ => 1) = TaylorWilesRationalForms 𝒜 Q n := by
  simp only [TameTaylorWilesSystems.Fac.CharacterIsotypicForms, TameTaylorWilesSystems.Fac.levelAtPlaces, Finset.prod_const_one, one_smul]
  rw [← taylorWilesLevel_eq_iInf]
  rfl

theorem exp_neg_one_lt : WithZero.exp (-((1 : ℕ) : ℤ)) < 1 := by
  rw [Nat.cast_one, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  norm_num

theorem admissible_iwahoriPower_taylorWilesPlaces (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) (n : ℕ) (hy : HeckeModuleLevelHypotheses 𝒜 Q n) :
    TameTaylorWilesSystems.IsAdmissibleOpenLevel D.F D.T (TaylorWilesPlaces₃ D Q) (fun w => NormFunctor.IwahoriPowerSubgroup w m (l ^ n))
      (fun (w : TameTaylorWilesSystems.Pl D.L) (_ : TameTaylorWilesSystems.Gv w m) => (1 : Ql l)) := by
  refine ⟨fun w hw => ?_, fun w hw w' hw' hne => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
    refine ⟨FramedDeformation.TWPlacesGoodApart.goodPlace_wQ hy.1 hy.2.2.2.2.2.1 i, le_trans NormFunctor.HeckeFixedSubmoduleBasics.iwahoriPowerSubgroup_le_iwahori₂ NormFunctor.HeckeFixedSubmoduleBasics.iwahori_le_maximalCompact₃, rfl,
      fun _ _ _ _ => (mul_one 1).symm, 1, ?_, fun _ _ => rfl⟩
    refine (Subgroup.closure_le _).2 fun g hg => NormFunctor.HeckeFixedSubmoduleBasics.mem_iwahoriPowerSubgroup_of_congr_one fun a b => lt_of_le_of_lt (hg.2 a b) ?_
    exact exp_neg_one_lt
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hw'
    exact FramedDeformation.TWPlacesGoodApart.taylorWilesPlaces_apart hy.1 hy.2.2.2.2.2.1 (fun h => hne (h ▸ rfl))

theorem top_of (hKap : FramedDeformation.TameSemisimpleStatements.T.Kap) : FramedDeformation.TameSemisimpleStatements.T.Top := by
  intro l _ E m D _ C iw ι wt R' q Q n 𝒜 hy
  obtain ⟨hinj, hran⟩ := hKap l E m D C iw ι wt R' q Q n 𝒜 hy
  apply eq_top_iff.2
  rw [← Submodule.map_le_map_iff_of_injective hinj, Submodule.map_top, hran, Submodule.map_iSup]
  have h := 𝒜.A.spanJ _ _ _ (admissible_iwahoriPower_taylorWilesPlaces 𝒜 Q n hy)
  rw [openLevel_iwahoriPower_eq_taylorWilesForms] at h
  refine le_trans h (iSup_le fun x => le_trans ?_ (le_iSup _ x))
  rw [FramedDeformation.TameSemisimpleStatements.ConstituentAtLevel, Submodule.map_comap_eq, hran]
  exact le_of_eq (inf_comm _ _)

theorem localConditionAtEll_of_kap (hKap : FramedDeformation.TameSemisimpleStatements.T.Kap) : FramedDeformation.TameSemisimpleStatements.T.LocalConditionAtEll := by
  intro l _ E m D _ C iw ι wt R' q Q n 𝒜 hy x hirr hne P hP hl
  obtain ⟨hinj, hran⟩ := hKap l E m D C iw ι wt R' q Q n 𝒜 hy
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hne
  have hgd := fun i => FramedDeformation.TWPlacesGoodApart.goodPlace_wQ hy.1 hy.2.2.2.2.2.1 i
  refine 𝒜.cnd x (TaylorWilesPlaces₃ D Q) (fun w => NormFunctor.IwahoriPowerSubgroup w m (l ^ n)) ?_ hirr ?_ P hP hl
  · intro w hw
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
    exact hgd i
  · show 𝒜.A.V x ⊓ TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ (𝒜.U ⊓ ⨅ w ∈ TaylorWilesPlaces₃ D Q, (NormFunctor.IwahoriPowerSubgroup w m (l ^ n)).comap (𝒜.Fc.p w))
      (fun g => (𝒜.τ g).map ((↑) : OE E → Ql l)) ≠ ⊥
    rw [← taylorWilesLevel_eq_iInf]
    have hr : kap 𝒜 Q n v ∈ LinearMap.range (kap 𝒜 Q n) := ⟨v, rfl⟩
    rw [hran] at hr
    refine (Submodule.ne_bot_iff _).2 ⟨kap 𝒜 Q n v, Submodule.mem_inf.2 ⟨Submodule.mem_comap.1 hv, hr⟩, ?_⟩
    intro h0
    exact hv0 (hinj (by rw [h0, map_zero]))

end FramedDeformation.TWLevelLocalCompatibility
end
end
section

theorem FramedDeformation.TameSemisimpleStatements.localConditionAtEll_holds (hKap : FramedDeformation.TameSemisimpleStatements.T.Kap) : FramedDeformation.TameSemisimpleStatements.T.LocalConditionAtEll := FramedDeformation.TWLevelLocalCompatibility.localConditionAtEll_of_kap hKap

theorem FramedDeformation.TameSemisimpleStatements.top_holds (hKap : FramedDeformation.TameSemisimpleStatements.T.Kap) : FramedDeformation.TameSemisimpleStatements.T.Top := FramedDeformation.TWLevelLocalCompatibility.top_of hKap

end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.TWPlacesDistinct

theorem same_symm {k : Fld} {P P' : Ideal Zb} (h : Same k P P') : Same k P' P := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨g⁻¹, (Gal k).inv_mem hg, by rw [smul_smul, inv_mul_cancel, one_smul]⟩

theorem same_trans {k : Fld} {P P' P'' : Ideal Zb} (h : Same k P P') (h' : Same k P' P'') : Same k P P'' := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨g', hg', rfl⟩ := h'
  exact ⟨g' * g, (Gal k).mul_mem hg' hg, by rw [smul_smul]⟩

theorem same_mono {k k' : Fld} (hk : Gal k' ≤ Gal k) {P P' : Ideal Zb} (h : Same k' P P') : Same k P P' := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨g, hk hg, rfl⟩

theorem loc_conj {F L : Fld} (hLF : Gal L ≤ Gal F) {P : Ideal Zb} (h : AutomorphyLiftingStatement.loc F P ≤ Gal L) {g : G}
    (hg : g ∈ Gal L) :
    AutomorphyLiftingStatement.loc F (g • P) ≤ Gal L := by
  intro x hx
  have hx1 : x • g • P = g • P := hx.1
  have hx2 : x ∈ Gal F := hx.2
  have hgF : g⁻¹ * x * g ∈ Dec P := by
    show (g⁻¹ * x * g) • P = P
    rw [mul_smul, mul_smul, hx1, inv_smul_smul]
  have hm : g⁻¹ * x * g ∈ Gal L :=
    h ⟨hgF, (Gal F).mul_mem ((Gal F).mul_mem ((Gal F).inv_mem (hLF hg)) hx2) (hLF hg)⟩
  have e : x = g * (g⁻¹ * x * g) * g⁻¹ := by group
  rw [e]
  exact (Gal L).mul_mem ((Gal L).mul_mem hg hm) ((Gal L).inv_mem hg)

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} {D : GlobalLiftingData l E m} [NumberField D.L] {q : ℕ} {Q : TaylorWilesPrimes q}
  {n : ℕ} (hD : D.Ok) (hQ : Q.Ok l n D.F D.L D.T)
include hQ

theorem liesOver_wQ (i : Fin q) : TameTaylorWilesSystems.Ov (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) Q i) (Q.P i) := by
  have := hQ.max i
  exact Classical.epsilon_spec (p := fun w : TameTaylorWilesSystems.Pl D.L => TameTaylorWilesSystems.Ov w (Q.P i))
    ⟨CharactersWithLocalConditions.placeUnderMaximalIdeal₃ D.L (Q.P i), hQ.max i, rfl⟩

theorem gal_conj_prime_of_liesOver_place {i : Fin q} {P : Ideal Zb} (hP : TameTaylorWilesSystems.Ov (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) Q i) P) :
    ∃ g ∈ Gal D.L, P = g • Q.P i :=
  TameTaylorWilesSystems.TaylorWilesLevels.same_of_over (liesOver_wQ hQ i) hP

include hD
theorem goodPlace_wQ (i : Fin q) : TameTaylorWilesSystems.Gd D.F D.T (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) Q i) := by
  have hLF : Gal D.L ≤ Gal D.F := CharactersWithLocalConditions.Gal_anti hD.cm.le
  intro P hP
  obtain ⟨g, hg, rfl⟩ := gal_conj_prime_of_liesOver_place hQ hP
  refine ⟨fun P' hP' hs => hQ.out i P' hP' ?_, loc_conj hLF (le_trans (hQ.split i) inf_le_left) hg⟩
  exact same_trans hs (same_symm (same_mono hLF ⟨g, hg, rfl⟩))

theorem apart_taylorWilesPlaces_of_ne {i j : Fin q} (hij : i ≠ j) :
    TameTaylorWilesSystems.Apart D.F (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) Q i) (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) Q j) := by
  have hLF : Gal D.L ≤ Gal D.F := CharactersWithLocalConditions.Gal_anti hD.cm.le
  intro P P' hP hP' hs
  obtain ⟨g, hg, rfl⟩ := gal_conj_prime_of_liesOver_place hQ hP
  obtain ⟨g', hg', rfl⟩ := gal_conj_prime_of_liesOver_place hQ hP'
  exact hij (hQ.inj i j (same_trans (same_mono hLF ⟨g, hg, rfl⟩)
    (same_trans hs (same_symm (same_mono hLF ⟨g', hg', rfl⟩)))))
end

end FramedDeformation.TWPlacesDistinct
end
end
section

open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField IsDedekindDomain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

noncomputable section
namespace FramedDeformation.TWLevelLocalFactors
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.LocalFactorTranslation
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {iw : Prop}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}

theorem mem_twLevel {𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'} {q : ℕ} {Q : TaylorWilesPrimes q} {M : ℕ} {u : 𝒜.Γ} :
    u ∈ KlQ 𝒜 Q M ↔ u ∈ 𝒜.U ∧ ∀ i, 𝒜.Fc.p (taylorWilesPlace Q i) u ∈ NormFunctor.IwahoriPowerSubgroup (taylorWilesPlace (D := D) Q i) m M := by
  simp [KlQ, Subgroup.mem_inf, Subgroup.mem_iInf, Subgroup.mem_comap]

theorem good_at_plc (x : I₀ D) : Good D (frobeniusPlace x) := by
  obtain ⟨P, h, -⟩ := Classical.choose_spec x.2
  exact h

theorem goodPlace_plc (x : I₀ D) : TameTaylorWilesSystems.Gd D.F D.T (frobeniusPlace x) := (good_at_plc x).1

theorem repK {𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'} {q : ℕ} {Q : TaylorWilesPrimes q} {M : ℕ} {A : Type} [CommRing A]
    {τ : 𝒜.Γ → Matrix 𝒜.ι₀ 𝒜.ι₀ A} (hr : TameTaylorWilesSystems.RepOn 𝒜.U τ) : TameTaylorWilesSystems.RepOn (KlQ 𝒜 Q M) τ :=
  ⟨hr.1, fun a ha b hb => hr.2 a (mem_twLevel.1 ha).1 b (mem_twLevel.1 hb).1⟩

section lev
variable {q : ℕ} {Q : TaylorWilesPrimes q} {n : ℕ} (hD : D.Ok) (hQ : Q.Ok l n D.F D.L D.T)
include hD hQ

theorem apart_heckePlace_taylorWilesPlace (x : PlacesAwayFromTaylorWiles D Q) (j : Fin q) : TameTaylorWilesSystems.Apart D.F (frobeniusPlace x.1) (taylorWilesPlace (D := D) Q j) := by
  have hLF : Gal D.L ≤ Gal D.F := CharactersWithLocalConditions.Gal_anti hD.cm.le
  intro P P' hP hP' hs
  obtain ⟨g', hg', rfl⟩ := FramedDeformation.TWPlacesDistinct.gal_conj_prime_of_liesOver_place hQ hP'
  exact x.2 j P hP (FramedDeformation.TWPlacesDistinct.same_trans hs (FramedDeformation.TWPlacesDistinct.same_symm (FramedDeformation.TWPlacesDistinct.same_mono hLF ⟨g', hg', rfl⟩)))

theorem localLevelFactor_heckePlace (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') (M : ℕ) (x : PlacesAwayFromTaylorWiles D Q) :
    LocalLevelFactor (𝒜.Fc.i (frobeniusPlace x.1)) (𝒜.Fc.p (frobeniusPlace x.1)) (KlQ 𝒜 Q M) (TameTaylorWilesSystems.Kx (frobeniusPlace x.1) m) where
  pi := 𝒜.Fc.pi _ (goodPlace_plc x.1)
  cm := 𝒜.Fc.cm _ (goodPlace_plc x.1)
  iK k hk := mem_twLevel.2 ⟨𝒜.Fc.iU _ (goodPlace_plc x.1) k hk, fun j => by
    rw [𝒜.Fc.po _ _ (goodPlace_plc x.1) (FramedDeformation.TWPlacesDistinct.goodPlace_wQ hD hQ j) (apart_heckePlace_taylorWilesPlace hD hQ x j) k]
    exact Subgroup.one_mem _⟩
  pK u hu := 𝒜.Fc.pU _ (goodPlace_plc x.1) u (mem_twLevel.1 hu).1

theorem localLevelFactor_taylorWilesPlace (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') (M : ℕ) (j : Fin q) :
    LocalLevelFactor (𝒜.Fc.i (taylorWilesPlace Q j)) (𝒜.Fc.p (taylorWilesPlace Q j)) (KlQ 𝒜 Q M) (NormFunctor.IwahoriPowerSubgroup (taylorWilesPlace (D := D) Q j) m M) where
  pi := 𝒜.Fc.pi _ (FramedDeformation.TWPlacesDistinct.goodPlace_wQ hD hQ j)
  cm := 𝒜.Fc.cm _ (FramedDeformation.TWPlacesDistinct.goodPlace_wQ hD hQ j)
  iK k hk := mem_twLevel.2 ⟨𝒜.Fc.iU _ (FramedDeformation.TWPlacesDistinct.goodPlace_wQ hD hQ j) k (FramedDeformation.IwahoriPowerDiagonalHecke.iwahoriPowerSubgroup_le_maximalCompact₂ hk), fun j' => by
    by_cases e : j = j'
    · subst e; rw [𝒜.Fc.pi _ (FramedDeformation.TWPlacesDistinct.goodPlace_wQ hD hQ j)]; exact hk
    · rw [𝒜.Fc.po _ _ (FramedDeformation.TWPlacesDistinct.goodPlace_wQ hD hQ j) (FramedDeformation.TWPlacesDistinct.goodPlace_wQ hD hQ j') (FramedDeformation.TWPlacesDistinct.apart_taylorWilesPlaces_of_ne hD hQ e) k]
      exact Subgroup.one_mem _⟩
  pK u hu := (mem_twLevel.1 hu).2 j
end lev

end FramedDeformation.TWLevelLocalFactors
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField IsDedekindDomain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

noncomputable section
namespace FramedDeformation.TWHeckeOperatorsApart
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.LocalFactorTranslation FramedDeformation.TWLevelLocalFactors
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {iw : Prop}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}

section forms
variable {q : ℕ} {Q : TaylorWilesPrimes q} {n : ℕ} (hD : D.Ok) (hQ : Q.Ok l n D.F D.L D.T) (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') (M : ℕ)
  {A : Type} [CommRing A] {τ : 𝒜.Γ → Matrix 𝒜.ι₀ 𝒜.ι₀ A} (hr : TameTaylorWilesSystems.RepOn 𝒜.U τ)
  (hi : ∀ w, TameTaylorWilesSystems.Gd D.F D.T w → ∀ g h, τ (g * 𝒜.Fc.i w h) = τ g)
  {f : 𝒜.Γ → 𝒜.ι₀ → A} (hf : f ∈ TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ (KlQ 𝒜 Q M) τ)
include hD hQ hr hi hf

theorem x_eq (x : PlacesAwayFromTaylorWiles D Q) (d : TameTaylorWilesSystems.Gv (frobeniusPlace x.1) m) :
    TameTaylorWilesSystems.hk (KlQ 𝒜 Q M) (KlQ 𝒜 Q M) τ (𝒜.Fc.i (frobeniusPlace x.1) d) f =
      TameTaylorWilesSystems.hkR (𝒜.Fc.tr (frobeniusPlace x.1) A 𝒜.ι₀) (TameTaylorWilesSystems.Kx (frobeniusPlace x.1) m) (TameTaylorWilesSystems.Kx (frobeniusPlace x.1) m) 1 d f := by
  haveI := (TameTaylorWilesSystems.finIdx _ (frobeniusPlace x.1) m (fun _ => 0) (fun _ => 0) d).1
  exact FramedDeformation.LocalFactorHecke.hk_eq (localLevelFactor_heckePlace hD hQ 𝒜 M x) (repK hr) (hi _ (goodPlace_plc x.1)) hf d

theorem x_pres (x : PlacesAwayFromTaylorWiles D Q) (d : TameTaylorWilesSystems.Gv (frobeniusPlace x.1) m) :
    TameTaylorWilesSystems.hkR (𝒜.Fc.tr (frobeniusPlace x.1) A 𝒜.ι₀) (TameTaylorWilesSystems.Kx (frobeniusPlace x.1) m) (TameTaylorWilesSystems.Kx (frobeniusPlace x.1) m) 1 d f ∈
      TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ (KlQ 𝒜 Q M) τ := by
  haveI := (TameTaylorWilesSystems.finIdx _ (frobeniusPlace x.1) m (fun _ => 0) (fun _ => 0) d).1
  exact FramedDeformation.LocalFactorHecke.localHeckeOp_mem_forms (localLevelFactor_heckePlace hD hQ 𝒜 M x) (repK hr) (hi _ (goodPlace_plc x.1)) hf d

theorem q_eq (j : Fin q) (d : TameTaylorWilesSystems.Gv (taylorWilesPlace (D := D) Q j) m) :
    TameTaylorWilesSystems.hk (KlQ 𝒜 Q M) (KlQ 𝒜 Q M) τ (𝒜.Fc.i (taylorWilesPlace Q j) d) f =
      TameTaylorWilesSystems.hkR (𝒜.Fc.tr (taylorWilesPlace Q j) A 𝒜.ι₀) (NormFunctor.IwahoriPowerSubgroup (taylorWilesPlace (D := D) Q j) m M) (NormFunctor.IwahoriPowerSubgroup (taylorWilesPlace (D := D) Q j) m M) 1 d f := by
  haveI := FramedDeformation.IwahoriPowerDiagonalHecke.finite_iwahoriPowerSubgroup_quotient_cap (M := M) d
  exact FramedDeformation.LocalFactorHecke.hk_eq (localLevelFactor_taylorWilesPlace hD hQ 𝒜 M j) (repK hr) (hi _ (FramedDeformation.TWPlacesDistinct.goodPlace_wQ hD hQ j)) hf d

theorem q_pres (j : Fin q) (d : TameTaylorWilesSystems.Gv (taylorWilesPlace (D := D) Q j) m) :
    TameTaylorWilesSystems.hkR (𝒜.Fc.tr (taylorWilesPlace Q j) A 𝒜.ι₀) (NormFunctor.IwahoriPowerSubgroup (taylorWilesPlace (D := D) Q j) m M) (NormFunctor.IwahoriPowerSubgroup (taylorWilesPlace (D := D) Q j) m M) 1 d f ∈
      TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ (KlQ 𝒜 Q M) τ := by
  haveI := FramedDeformation.IwahoriPowerDiagonalHecke.finite_iwahoriPowerSubgroup_quotient_cap (M := M) d
  exact FramedDeformation.LocalFactorHecke.localHeckeOp_mem_forms (localLevelFactor_taylorWilesPlace hD hQ 𝒜 M j) (repK hr) (hi _ (FramedDeformation.TWPlacesDistinct.goodPlace_wQ hD hQ j)) hf d

theorem d_pres (j : Fin q) {h : TameTaylorWilesSystems.Gv (taylorWilesPlace (D := D) Q j) m} (hh : h ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ (taylorWilesPlace (D := D) Q j) m) :
    𝒜.Fc.tr (taylorWilesPlace Q j) A 𝒜.ι₀ h f ∈ TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ (KlQ 𝒜 Q M) τ :=
  tr_pres (localLevelFactor_taylorWilesPlace hD hQ 𝒜 M j) (repK hr) (hi _ (FramedDeformation.TWPlacesDistinct.goodPlace_wQ hD hQ j)) hf fun k hk => by
    simpa using NormFunctor.HeckeFixedSubmoduleBasics.conj_mem_iwahoriPowerSubgroup_of_mem_iwahori (M := M) ((TameTaylorWilesSystems.IwahoriSubgroup₃ _ m).inv_mem hh) hk

theorem q_fix (j : Fin q) : f ∈ NormFunctor.fixedVectors₂ (𝒜.Fc.tr (taylorWilesPlace Q j) A 𝒜.ι₀) (NormFunctor.IwahoriPowerSubgroup (taylorWilesPlace (D := D) Q j) m M) :=
  (iso_fix _ _).1 (form_mem_isotypic_localLevel (localLevelFactor_taylorWilesPlace hD hQ 𝒜 M j) (repK hr) (hi _ (FramedDeformation.TWPlacesDistinct.goodPlace_wQ hD hQ j)) hf)

theorem x_iso (x : PlacesAwayFromTaylorWiles D Q) : f ∈ TameTaylorWilesSystems.Iso (𝒜.Fc.tr (frobeniusPlace x.1) A 𝒜.ι₀) (TameTaylorWilesSystems.Kx (frobeniusPlace x.1) m) 1 :=
  form_mem_isotypic_localLevel (localLevelFactor_heckePlace hD hQ 𝒜 M x) (repK hr) (hi _ (goodPlace_plc x.1)) hf
end forms

section comm
variable (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') (A : Type) [CommRing A] {w w' : TameTaylorWilesSystems.Pl D.L} (hw : TameTaylorWilesSystems.Gd D.F D.T w)
  (hw' : TameTaylorWilesSystems.Gd D.F D.T w') (hap : TameTaylorWilesSystems.Apart D.F w w')
include hw hw' hap

theorem heckeOp_mul_translate_comm (K2 : Subgroup (TameTaylorWilesSystems.Gv w' m)) (d' : TameTaylorWilesSystems.Gv w' m) (x : TameTaylorWilesSystems.Gv w m) :
    TameTaylorWilesSystems.hkR (𝒜.Fc.tr w' A 𝒜.ι₀) K2 K2 1 d' * 𝒜.Fc.tr w A 𝒜.ι₀ x =
      𝒜.Fc.tr w A 𝒜.ι₀ x * TameTaylorWilesSystems.hkR (𝒜.Fc.tr w' A 𝒜.ι₀) K2 K2 1 d' :=
  TameTaylorWilesSystems.CommonEigenvectors.doubleCoset_hecke_comm_of_comm (𝒜.Fc.tr w' A 𝒜.ι₀) K2 K2 1 d' (𝒜.Fc.tr w A 𝒜.ι₀ x) fun y =>
    (TameTaylorWilesSystems.CommonEigenvectors.tr_comm 𝒜.Fc A 𝒜.ι₀ hw hw' hap x y).symm

theorem hkR_tr_mul_comm (K1 : Subgroup (TameTaylorWilesSystems.Gv w m)) (K2 : Subgroup (TameTaylorWilesSystems.Gv w' m)) (d : TameTaylorWilesSystems.Gv w m) (d' : TameTaylorWilesSystems.Gv w' m) :
    TameTaylorWilesSystems.hkR (𝒜.Fc.tr w A 𝒜.ι₀) K1 K1 1 d * TameTaylorWilesSystems.hkR (𝒜.Fc.tr w' A 𝒜.ι₀) K2 K2 1 d' =
      TameTaylorWilesSystems.hkR (𝒜.Fc.tr w' A 𝒜.ι₀) K2 K2 1 d' * TameTaylorWilesSystems.hkR (𝒜.Fc.tr w A 𝒜.ι₀) K1 K1 1 d :=
  TameTaylorWilesSystems.CommonEigenvectors.doubleCoset_hecke_comm_of_comm (𝒜.Fc.tr w A 𝒜.ι₀) K1 K1 1 d _ fun x => (heckeOp_mul_translate_comm 𝒜 A hw hw' hap K2 d' x).symm

theorem tr_tr_ap (x : TameTaylorWilesSystems.Gv w m) (y : TameTaylorWilesSystems.Gv w' m) :
    𝒜.Fc.tr w A 𝒜.ι₀ x * 𝒜.Fc.tr w' A 𝒜.ι₀ y = 𝒜.Fc.tr w' A 𝒜.ι₀ y * 𝒜.Fc.tr w A 𝒜.ι₀ x :=
  TameTaylorWilesSystems.CommonEigenvectors.tr_comm 𝒜.Fc A 𝒜.ι₀ hw hw' hap x y
end comm
end FramedDeformation.TWHeckeOperatorsApart
end
end
section

open scoped Matrix Classical NumberField TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField IsDedekindDomain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

noncomputable section
namespace FramedDeformation.TWHeckeSamePlaceComm
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.TameSemisimpleStatements FramedDeformation.LocalFactorTranslation FramedDeformation.TWLevelLocalFactors FramedDeformation.TWHeckeOperatorsApart
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {iw : Prop}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}

abbrev weightMatrixPadicClosure (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') : 𝒜.Γ → Matrix 𝒜.ι₀ 𝒜.ι₀ (Ql l) := fun g => (𝒜.τ g).map ((↑) : OE E → Ql l)

theorem repOn_weightMatrixPadicClosure (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') : TameTaylorWilesSystems.RepOn 𝒜.U (weightMatrixPadicClosure 𝒜) := by
  refine ⟨?_, fun a ha b hb => ?_⟩
  · show (𝒜.τ 1).map _ = 1
    rw [𝒜.A.rep.1]; simp
  · show (𝒜.τ (a * b)).map _ = (𝒜.τ a).map _ * (𝒜.τ b).map _
    rw [𝒜.A.rep.2 a ha b hb]
    exact Matrix.map_mul (f := (OE E).subtype)

theorem weightMatrixPadicClosure_mul_local (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') : ∀ w, TameTaylorWilesSystems.Gd D.F D.T w → ∀ g h, weightMatrixPadicClosure 𝒜 (g * 𝒜.Fc.i w h) = weightMatrixPadicClosure 𝒜 g :=
  fun w hw g h => by show (𝒜.τ _).map _ = (𝒜.τ g).map _; rw [𝒜.A.inv w hw g h]

theorem pushforward_mem_forms_padicClosure (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {U : Subgroup 𝒜.Γ} {f : 𝒜.Γ → 𝒜.ι₀ → OE E} (hf : f ∈ TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ U 𝒜.τ) :
    TameTaylorWilesSystems.pf ((OE E).subtype) f ∈ TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ U (weightMatrixPadicClosure 𝒜) := by
  refine ⟨fun δ hδ x => ?_, fun u hu x => ?_⟩
  · funext i; simp [TameTaylorWilesSystems.pf, hf.1 δ hδ x]
  · have e := hf.2 u hu x
    funext i
    show ((𝒜.τ u).map (OE E).subtype *ᵥ ((OE E).subtype ∘ f (x * u))) i = (OE E).subtype (f x i)
    rw [← RingHom.map_mulVec, e]

theorem coeffMap_eq_pushforward_subtype (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) (n : ℕ) (f : TaylorWilesIntegralForms 𝒜 Q n) :
    cf 𝒜 Q n f = TameTaylorWilesSystems.pf ((OE E).subtype) (f : 𝒜.Γ → 𝒜.ι₀ → OE E) := rfl

theorem baseChangeMap_mem_forms (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) (n : ℕ) (t : Ql l ⊗[OE E] TaylorWilesIntegralForms 𝒜 Q n) :
    kap 𝒜 Q n t ∈ TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ (KlQ 𝒜 Q (l ^ n)) (weightMatrixPadicClosure 𝒜) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul c f =>
    rw [kap, LinearMap.liftBaseChange_tmul, coeffMap_eq_pushforward_subtype]
    exact Submodule.smul_mem _ c (pushforward_mem_forms_padicClosure 𝒜 f.2)
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

abbrev frobIndexHeckeOp (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') (k : I₀ D) : Module.End (Ql l) (𝒜.Γ → 𝒜.ι₀ → Ql l) :=
  TameTaylorWilesSystems.hkR (𝒜.Fc.tr (frobeniusPlace k) (Ql l) 𝒜.ι₀) (TameTaylorWilesSystems.Kx (frobeniusPlace k) m) (TameTaylorWilesSystems.Kx (frobeniusPlace k) m) 1
    (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace k)) (TameTaylorWilesSystems.firstS m 1))

theorem isUniformizer_chosenUniformizer (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') (w : TameTaylorWilesSystems.Pl D.L) : TameTaylorWilesSystems.Unif (uf 𝒜 w) :=
  Classical.choose_spec (𝒜.uni w)

section eigX
variable {q : ℕ} {Q : TaylorWilesPrimes q} {n : ℕ} (hD : D.Ok) (hQ : Q.Ok l n D.F D.L D.T) (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R')
include hD hQ

theorem eigX (k : PlacesAwayFromTaylorWiles D Q) (x : 𝒜.A.X) {z : 𝒜.Γ → 𝒜.ι₀ → Ql l} (hz : z ∈ 𝒜.A.V x)
    (hzF : z ∈ TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ (KlQ 𝒜 Q (l ^ n)) (weightMatrixPadicClosure 𝒜)) :
    frobIndexHeckeOp 𝒜 k.1 z = (gen (𝒜.A.r x) (frb k.1)⁻¹).val.trace • z := by
  obtain ⟨P, hgood, hov, hfr⟩ := Classical.choose_spec k.1.2
  have hzI : z ∈ 𝒜.A.V x ⊓ TameTaylorWilesSystems.Iso (𝒜.Fc.tr (frobeniusPlace k.1) (Ql l) 𝒜.ι₀) (TameTaylorWilesSystems.Kx (frobeniusPlace k.1) m) 1 :=
    ⟨hz, x_iso hD hQ 𝒜 (l ^ n) (repOn_weightMatrixPadicClosure 𝒜) (weightMatrixPadicClosure_mul_local 𝒜) hzF k⟩
  by_cases h0 : z = 0
  · subst h0; simp
  have hne : 𝒜.A.V x ⊓ TameTaylorWilesSystems.Iso (𝒜.Fc.tr (frobeniusPlace k.1) (Ql l) 𝒜.ι₀) (TameTaylorWilesSystems.Kx (frobeniusPlace k.1) m) 1 ≠ ⊥ := fun h =>
    h0 ((Submodule.mem_bot (Ql l)).1 (h ▸ hzI))
  exact (𝒜.A.sph x (frobeniusPlace k.1) P hgood.1 hov hne).2 (uf 𝒜 (frobeniusPlace k.1)) (frb k.1) (isUniformizer_chosenUniformizer 𝒜 _) hfr z hzI

theorem comm_y (i j : PlacesAwayFromTaylorWiles D Q) (x : 𝒜.A.X) {y : 𝒜.Γ → 𝒜.ι₀ → Ql l} (hy : y ∈ 𝒜.A.V x)
    (hyF : y ∈ TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ (KlQ 𝒜 Q (l ^ n)) (weightMatrixPadicClosure 𝒜)) :
    frobIndexHeckeOp 𝒜 i.1 (frobIndexHeckeOp 𝒜 j.1 y) = frobIndexHeckeOp 𝒜 j.1 (frobIndexHeckeOp 𝒜 i.1 y) := by
  haveI := (TameTaylorWilesSystems.finIdx _ (frobeniusPlace j.1) m (fun _ => 0) (fun _ => 0) (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace j.1)) (TameTaylorWilesSystems.firstS m 1))).1
  have h1 : frobIndexHeckeOp 𝒜 j.1 y ∈ 𝒜.A.V x :=
    TameTaylorWilesSystems.HeckeOperatorCongruence.heckeOp_mem_invariantSubmodule _ 1 _ (𝒜.A.V x) (fun h g hg => 𝒜.A.stab x _ (goodPlace_plc j.1) h g hg) hy
  have h2 := x_pres hD hQ 𝒜 (l ^ n) (repOn_weightMatrixPadicClosure 𝒜) (weightMatrixPadicClosure_mul_local 𝒜) hyF j (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace j.1)) (TameTaylorWilesSystems.firstS m 1))
  rw [eigX hD hQ 𝒜 i x h1 h2, eigX hD hQ 𝒜 i x hy hyF, map_smul]
end eigX

theorem x_comm (hTop : T.Top) {𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'} {q : ℕ} {Q : TaylorWilesPrimes q} {n : ℕ} (hy : HeckeModuleLevelHypotheses 𝒜 Q n)
    (i j : PlacesAwayFromTaylorWiles D Q) {f : 𝒜.Γ → 𝒜.ι₀ → OE E} (hf : f ∈ M1 𝒜 Q (l ^ n)) :
    opX 𝒜 Q n i (opX 𝒜 Q n j f) = opX 𝒜 Q n j (opX 𝒜 Q n i f) := by
  have hD := hy.1
  have hQ := hy.2.2.2.2.2.1
  have e : ∀ (k : PlacesAwayFromTaylorWiles D Q) {g : 𝒜.Γ → 𝒜.ι₀ → OE E}, g ∈ M1 𝒜 Q (l ^ n) → opX 𝒜 Q n k g =
      TameTaylorWilesSystems.hkR (𝒜.Fc.tr (frobeniusPlace k.1) (OE E) 𝒜.ι₀) (TameTaylorWilesSystems.Kx (frobeniusPlace k.1) m) (TameTaylorWilesSystems.Kx (frobeniusPlace k.1) m) 1
        (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace k.1)) (TameTaylorWilesSystems.firstS m 1)) g :=
    fun k g hg => x_eq hD hQ 𝒜 (l ^ n) 𝒜.A.rep 𝒜.A.inv hg k _
  have p : ∀ (k : PlacesAwayFromTaylorWiles D Q) {g : 𝒜.Γ → 𝒜.ι₀ → OE E}, g ∈ M1 𝒜 Q (l ^ n) →
      TameTaylorWilesSystems.hkR (𝒜.Fc.tr (frobeniusPlace k.1) (OE E) 𝒜.ι₀) (TameTaylorWilesSystems.Kx (frobeniusPlace k.1) m) (TameTaylorWilesSystems.Kx (frobeniusPlace k.1) m) 1
        (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace k.1)) (TameTaylorWilesSystems.firstS m 1)) g ∈ M1 𝒜 Q (l ^ n) :=
    fun k g hg => x_pres hD hQ 𝒜 (l ^ n) 𝒜.A.rep 𝒜.A.inv hg k _
  rw [e j hf, e i hf, e i (p j hf), e j (p i hf)]
  apply TameTaylorWilesSystems.IntegralEigenvalues₂.mapCoeff_injective₂ (φ := (OE E).subtype) Subtype.val_injective
  haveI := (TameTaylorWilesSystems.finIdx _ (frobeniusPlace j.1) m (fun _ => 0) (fun _ => 0) (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace j.1)) (TameTaylorWilesSystems.firstS m 1))).1
  haveI := (TameTaylorWilesSystems.finIdx _ (frobeniusPlace i.1) m (fun _ => 0) (fun _ => 0) (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace i.1)) (TameTaylorWilesSystems.firstS m 1))).1
  rw [TameTaylorWilesSystems.HeckeOperatorCongruence.mapCoeff_heckeOperator_character, TameTaylorWilesSystems.HeckeOperatorCongruence.mapCoeff_heckeOperator_character, TameTaylorWilesSystems.HeckeOperatorCongruence.mapCoeff_heckeOperator_character, TameTaylorWilesSystems.HeckeOperatorCongruence.mapCoeff_heckeOperator_character]
  have e1 : ∀ (v : TameTaylorWilesSystems.Pl D.L), (fun h => (OE E).subtype ((1 : TameTaylorWilesSystems.Gv v m → OE E) h)) = 1 := fun v => by
    funext h; simp
  rw [e1, e1]
  have hk : TameTaylorWilesSystems.pf ((OE E).subtype) f = kap 𝒜 Q n ((1 : Ql l) ⊗ₜ[OE E] (⟨f, hf⟩ : TaylorWilesIntegralForms 𝒜 Q n)) := by
    rw [kap, LinearMap.liftBaseChange_tmul, one_smul, coeffMap_eq_pushforward_subtype]
  rw [hk]
  have hmem : (1 : Ql l) ⊗ₜ[OE E] (⟨f, hf⟩ : TaylorWilesIntegralForms 𝒜 Q n) ∈ ⨆ x, ConstituentAtLevel 𝒜 Q n x := by
    rw [hTop l E m D C iw ι wt R' q Q n 𝒜 hy]; trivial
  refine Submodule.iSup_induction _ (motive := fun t =>
    frobIndexHeckeOp 𝒜 i.1 (frobIndexHeckeOp 𝒜 j.1 (kap 𝒜 Q n t)) = frobIndexHeckeOp 𝒜 j.1 (frobIndexHeckeOp 𝒜 i.1 (kap 𝒜 Q n t))) hmem ?_ ?_ ?_
  · intro x t ht
    exact comm_y hD hQ 𝒜 i j x (Submodule.mem_comap.1 ht) (baseChangeMap_mem_forms 𝒜 Q n t)
  · simp
  · intro a b ha hb
    simp only [map_add, ha, hb]

end FramedDeformation.TWHeckeSamePlaceComm
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField IsDedekindDomain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

noncomputable section
namespace FramedDeformation.TWLocalHeckeOperators
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.TameSemisimpleStatements FramedDeformation.LocalFactorTranslation FramedDeformation.TWLevelLocalFactors FramedDeformation.TWHeckeOperatorsApart FramedDeformation.TWHeckeSamePlaceComm
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {iw : Prop}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}

theorem apart_symm {w w' : TameTaylorWilesSystems.Pl D.L} (h : TameTaylorWilesSystems.Apart D.F w w') : TameTaylorWilesSystems.Apart D.F w' w :=
  fun P P' hP hP' hs => h P' P hP' hP (FramedDeformation.TWPlacesDistinct.same_symm hs)

abbrev localSphericalHeckeOp (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} {Q : TaylorWilesPrimes q} (k : PlacesAwayFromTaylorWiles D Q) : Module.End (OE E) (𝒜.Γ → 𝒜.ι₀ → OE E) :=
  TameTaylorWilesSystems.hkR (𝒜.Fc.tr (frobeniusPlace k.1) (OE E) 𝒜.ι₀) (TameTaylorWilesSystems.Kx (frobeniusPlace k.1) m) (TameTaylorWilesSystems.Kx (frobeniusPlace k.1) m) 1
    (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace k.1)) (TameTaylorWilesSystems.firstS m 1))

abbrev localIwahoriHeckeOp (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) (n : ℕ) (z : Fin q × Fin m) :
    Module.End (OE E) (𝒜.Γ → 𝒜.ι₀ → OE E) :=
  TameTaylorWilesSystems.hkR (𝒜.Fc.tr (taylorWilesPlace Q z.1) (OE E) 𝒜.ι₀) (NormFunctor.IwahoriPowerSubgroup (taylorWilesPlace (D := D) Q z.1) m (l ^ n))
    (NormFunctor.IwahoriPowerSubgroup (taylorWilesPlace (D := D) Q z.1) m (l ^ n)) 1 (TameTaylorWilesSystems.diagonalPowerOnSet (pQ (D := D) Q z.1) (TameTaylorWilesSystems.firstS m (z.2.val + 1)))

section main
variable {q : ℕ} {Q : TaylorWilesPrimes q} {n : ℕ} {𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'} (hy : HeckeModuleLevelHypotheses 𝒜 Q n)
include hy

theorem globalData_ok : D.Ok := hy.1
theorem taylorWilesDatum_ok : Q.Ok l n D.F D.L D.T := hy.2.2.2.2.2.1

theorem opX_eq_localSphericalHeckeOp (k : PlacesAwayFromTaylorWiles D Q) {f : 𝒜.Γ → 𝒜.ι₀ → OE E} (hf : f ∈ M1 𝒜 Q (l ^ n)) : opX 𝒜 Q n k f = localSphericalHeckeOp 𝒜 k f :=
  x_eq (globalData_ok hy) (taylorWilesDatum_ok hy) 𝒜 (l ^ n) 𝒜.A.rep 𝒜.A.inv hf k _

theorem localSphericalHeckeOp_mem (k : PlacesAwayFromTaylorWiles D Q) {f : 𝒜.Γ → 𝒜.ι₀ → OE E} (hf : f ∈ M1 𝒜 Q (l ^ n)) : localSphericalHeckeOp 𝒜 k f ∈ M1 𝒜 Q (l ^ n) :=
  x_pres (globalData_ok hy) (taylorWilesDatum_ok hy) 𝒜 (l ^ n) 𝒜.A.rep 𝒜.A.inv hf k _

theorem opU_eq_localIwahoriHeckeOp (z : Fin q × Fin m) {f : 𝒜.Γ → 𝒜.ι₀ → OE E} (hf : f ∈ M1 𝒜 Q (l ^ n)) :
    opU 𝒜 Q n z f = localIwahoriHeckeOp 𝒜 Q n z f :=
  q_eq (globalData_ok hy) (taylorWilesDatum_ok hy) 𝒜 (l ^ n) 𝒜.A.rep 𝒜.A.inv hf z.1 _

theorem localIwahoriHeckeOp_mem (z : Fin q × Fin m) {f : 𝒜.Γ → 𝒜.ι₀ → OE E} (hf : f ∈ M1 𝒜 Q (l ^ n)) :
    localIwahoriHeckeOp 𝒜 Q n z f ∈ M1 𝒜 Q (l ^ n) :=
  q_pres (globalData_ok hy) (taylorWilesDatum_ok hy) 𝒜 (l ^ n) 𝒜.A.rep 𝒜.A.inv hf z.1 _

theorem mem_fixed_iwahoriPower_of_mem_forms (j : Fin q) {f : 𝒜.Γ → 𝒜.ι₀ → OE E} (hf : f ∈ M1 𝒜 Q (l ^ n)) :
    f ∈ NormFunctor.fixedVectors₂ (𝒜.Fc.tr (taylorWilesPlace Q j) (OE E) 𝒜.ι₀) (NormFunctor.IwahoriPowerSubgroup (taylorWilesPlace (D := D) Q j) m (l ^ n)) :=
  q_fix (globalData_ok hy) (taylorWilesDatum_ok hy) 𝒜 (l ^ n) 𝒜.A.rep 𝒜.A.inv hf j

variable (hTw : FramedDeformation.LevelCoinductionStatements.T.TwEx)
include hTw

theorem taylorWiles_place_level (j : Fin q) : NormFunctor.TaylorWilesLocalData₂ (l ^ n) (pQ (D := D) Q j) (uQ (D := D) Q j) :=
  hTw l E m D C iw ι wt R' q Q n 𝒜 hy.1 hy.2.2.2.2.2.1 hy.2.2.2.2.2.2 j

theorem memOpD (z : Fin q × Fin m) {f : 𝒜.Γ → 𝒜.ι₀ → OE E} (hf : f ∈ M1 𝒜 Q (l ^ n)) :
    opD 𝒜 Q n z f ∈ M1 𝒜 Q (l ^ n) := by
  have hh : NormFunctor.diagonalUnitAt (uQ (D := D) Q z.1) z.2 ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ (taylorWilesPlace (D := D) Q z.1) m := by
    show TameTaylorWilesSystems.uniformiserDiagonal₂ _ (FramedDeformation.IwahoriPowerDiagonalHecke.indicatorExponent₂ {z.2}) ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ _ m
    exact NormFunctor.HeckeCompositionNormalizer.diagonal_unit_zpow_mem_iwahori (taylorWiles_place_level hy hTw z.1).unit _
  exact d_pres (globalData_ok hy) (taylorWilesDatum_ok hy) 𝒜 (l ^ n) 𝒜.A.rep 𝒜.A.inv hf z.1 hh
end main
end FramedDeformation.TWLocalHeckeOperators
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField IsDedekindDomain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

noncomputable section
namespace FramedDeformation.TWHeckeCommutation
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.TameSemisimpleStatements FramedDeformation.LocalFactorTranslation FramedDeformation.TWLevelLocalFactors FramedDeformation.TWHeckeOperatorsApart FramedDeformation.TWHeckeSamePlaceComm FramedDeformation.TWLocalHeckeOperators
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {iw : Prop}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}
variable {q : ℕ} {Q : TaylorWilesPrimes q} {n : ℕ} {𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'} (hy : HeckeModuleLevelHypotheses 𝒜 Q n) (hTw : FramedDeformation.LevelCoinductionStatements.T.TwEx)
  {f : 𝒜.Γ → 𝒜.ι₀ → OE E} (hf : f ∈ M1 𝒜 Q (l ^ n))
include hy hTw hf

theorem cXU (k : PlacesAwayFromTaylorWiles D Q) (z : Fin q × Fin m) : opX 𝒜 Q n k (opU 𝒜 Q n z f) = opU 𝒜 Q n z (opX 𝒜 Q n k f) := by
  rw [opU_eq_localIwahoriHeckeOp hy z hf, opX_eq_localSphericalHeckeOp hy k hf, opX_eq_localSphericalHeckeOp hy k (localIwahoriHeckeOp_mem hy z hf), opU_eq_localIwahoriHeckeOp hy z (localSphericalHeckeOp_mem hy k hf)]
  exact LinearMap.congr_fun (hkR_tr_mul_comm 𝒜 (OE E) (goodPlace_plc k.1) (FramedDeformation.TWPlacesDistinct.goodPlace_wQ (globalData_ok hy) (taylorWilesDatum_ok hy) z.1)
    (apart_heckePlace_taylorWilesPlace (globalData_ok hy) (taylorWilesDatum_ok hy) k z.1) _ _ _ _) f

theorem cUU (z z' : Fin q × Fin m) : opU 𝒜 Q n z (opU 𝒜 Q n z' f) = opU 𝒜 Q n z' (opU 𝒜 Q n z f) := by
  rw [opU_eq_localIwahoriHeckeOp hy z' hf, opU_eq_localIwahoriHeckeOp hy z hf, opU_eq_localIwahoriHeckeOp hy z (localIwahoriHeckeOp_mem hy z' hf), opU_eq_localIwahoriHeckeOp hy z' (localIwahoriHeckeOp_mem hy z hf)]
  obtain ⟨j, a⟩ := z
  obtain ⟨j', b⟩ := z'
  by_cases e : j = j'
  · subst e
    show TameTaylorWilesSystems.hkR _ _ _ 1 _ (TameTaylorWilesSystems.hkR _ _ _ 1 _ f) = TameTaylorWilesSystems.hkR _ _ _ 1 _ (TameTaylorWilesSystems.hkR _ _ _ 1 _ f)
    simp only [heckeOp_trivial_char_eq_doubleCosetOp]
    exact FramedDeformation.IwahoriPowerDiagonalHecke.u_comm _ (taylorWiles_place_level hy hTw j).unif (a.val + 1) (b.val + 1) (mem_fixed_iwahoriPower_of_mem_forms hy j hf)
  · exact LinearMap.congr_fun (hkR_tr_mul_comm 𝒜 (OE E) (FramedDeformation.TWPlacesDistinct.goodPlace_wQ (globalData_ok hy) (taylorWilesDatum_ok hy) j)
      (FramedDeformation.TWPlacesDistinct.goodPlace_wQ (globalData_ok hy) (taylorWilesDatum_ok hy) j') (FramedDeformation.TWPlacesDistinct.apart_taylorWilesPlaces_of_ne (globalData_ok hy) (taylorWilesDatum_ok hy) e) _ _ _ _) f

theorem cXD (k : PlacesAwayFromTaylorWiles D Q) (z : Fin q × Fin m) : opX 𝒜 Q n k (opD 𝒜 Q n z f) = opD 𝒜 Q n z (opX 𝒜 Q n k f) := by
  rw [opX_eq_localSphericalHeckeOp hy k hf, opX_eq_localSphericalHeckeOp hy k (memOpD hy hTw z hf)]
  exact LinearMap.congr_fun (heckeOp_mul_translate_comm 𝒜 (OE E) (FramedDeformation.TWPlacesDistinct.goodPlace_wQ (globalData_ok hy) (taylorWilesDatum_ok hy) z.1) (goodPlace_plc k.1)
    (apart_symm (apart_heckePlace_taylorWilesPlace (globalData_ok hy) (taylorWilesDatum_ok hy) k z.1)) _ _ _) f

theorem cDU (z z' : Fin q × Fin m) : opD 𝒜 Q n z (opU 𝒜 Q n z' f) = opU 𝒜 Q n z' (opD 𝒜 Q n z f) := by
  rw [opU_eq_localIwahoriHeckeOp hy z' hf, opU_eq_localIwahoriHeckeOp hy z' (memOpD hy hTw z hf)]
  obtain ⟨j, a⟩ := z
  obtain ⟨j', b⟩ := z'
  by_cases e : j = j'
  · subst e
    show 𝒜.Fc.tr _ _ _ _ (TameTaylorWilesSystems.hkR _ _ _ 1 _ f) = TameTaylorWilesSystems.hkR _ _ _ 1 _ (𝒜.Fc.tr _ _ _ _ f)
    simp only [heckeOp_trivial_char_eq_doubleCosetOp]
    exact FramedDeformation.IwahoriPowerDiagonalHecke.d_comm _ (taylorWiles_place_level hy hTw j).unit a _ _ (mem_fixed_iwahoriPower_of_mem_forms hy j hf)
  · exact (LinearMap.congr_fun (heckeOp_mul_translate_comm 𝒜 (OE E) (FramedDeformation.TWPlacesDistinct.goodPlace_wQ (globalData_ok hy) (taylorWilesDatum_ok hy) j)
      (FramedDeformation.TWPlacesDistinct.goodPlace_wQ (globalData_ok hy) (taylorWilesDatum_ok hy) j') (FramedDeformation.TWPlacesDistinct.apart_taylorWilesPlaces_of_ne (globalData_ok hy) (taylorWilesDatum_ok hy) e) _ _ _) f).symm

omit hf in
theorem cDD (z z' : Fin q × Fin m) (g : 𝒜.Γ → 𝒜.ι₀ → OE E) :
    opD 𝒜 Q n z (opD 𝒜 Q n z' g) = opD 𝒜 Q n z' (opD 𝒜 Q n z g) := by
  obtain ⟨j, a⟩ := z
  obtain ⟨j', b⟩ := z'
  by_cases e : j = j'
  · subst e
    simp only [opD]
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
    congr 2
    exact FramedDeformation.IwahoriPowerDiagonalHecke.diagonalPower_mul_comm _ _ _ _
  · exact LinearMap.congr_fun (tr_tr_ap 𝒜 (OE E) (FramedDeformation.TWPlacesDistinct.goodPlace_wQ (globalData_ok hy) (taylorWilesDatum_ok hy) j)
      (FramedDeformation.TWPlacesDistinct.goodPlace_wQ (globalData_ok hy) (taylorWilesDatum_ok hy) j') (FramedDeformation.TWPlacesDistinct.apart_taylorWilesPlaces_of_ne (globalData_ok hy) (taylorWilesDatum_ok hy) e) _ _) g
end FramedDeformation.TWHeckeCommutation
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField IsDedekindDomain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

noncomputable section
namespace FramedDeformation.TWHeckeAlgebra
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.TameSemisimpleStatements FramedDeformation.TWLocalHeckeOperators FramedDeformation.TWHeckeCommutation FramedDeformation.TWHeckeSamePlaceComm

section alg
variable (R : Type) {A J : Type} [CommRing R] [Ring A] [Algebra R A] (g : J → A)

abbrev sAlg : Subalgebra R A := Algebra.adjoin R (Set.range g)

theorem sAlg_comm (h : ∀ i j, g i * g j = g j * g i) : ∀ a b : sAlg R g, a * b = b * a := by
  have := CompatibilityTheory.Algebra.isMulCommutative_adjoin R (s := Set.range g) (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact h i j)
  exact fun a b => this.is_comm.comm a b

abbrev generatedSubalgebraCommRing (h : ∀ i j, g i * g j = g j * g i) : CommRing (sAlg R g) :=
  { (sAlg R g).toRing with mul_comm := sAlg_comm R g h }

def sGen (j : J) : sAlg R g := ⟨g j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
end alg

variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {iw : Prop}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}
variable {q : ℕ} {Q : TaylorWilesPrimes q} {n : ℕ} {𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'} (hy : HeckeModuleLevelHypotheses 𝒜 Q n) (hTop : T.Top)
  (hTw : FramedDeformation.LevelCoinductionStatements.T.TwEx)
include hy hTop hTw

theorem pres (s : PlacesAwayFromTaylorWiles D Q ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m)) {f : 𝒜.Γ → 𝒜.ι₀ → OE E}
    (hf : f ∈ M1 𝒜 Q (l ^ n)) : opG 𝒜 Q n s f ∈ M1 𝒜 Q (l ^ n) := by
  rcases s with k | z | z
  · show opX 𝒜 Q n k f ∈ _
    rw [opX_eq_localSphericalHeckeOp hy k hf]; exact localSphericalHeckeOp_mem hy k hf
  · exact memOpD hy hTw z hf
  · show opU 𝒜 Q n z f ∈ _
    rw [opU_eq_localIwahoriHeckeOp hy z hf]; exact localIwahoriHeckeOp_mem hy z hf

theorem comm (s t : PlacesAwayFromTaylorWiles D Q ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m)) {f : 𝒜.Γ → 𝒜.ι₀ → OE E}
    (hf : f ∈ M1 𝒜 Q (l ^ n)) : opG 𝒜 Q n s (opG 𝒜 Q n t f) = opG 𝒜 Q n t (opG 𝒜 Q n s f) := by
  rcases s with k | z | z <;> rcases t with k' | z' | z'
  · exact x_comm hTop hy k k' hf
  · exact cXD hy hTw hf k z'
  · exact cXU hy hTw hf k z'
  · exact (cXD hy hTw hf k' z).symm
  · exact cDD hy hTw z z' f
  · exact cDU hy hTw hf z z'
  · exact (cXU hy hTw hf k' z).symm
  · exact (cDU hy hTw hf z' z).symm
  · exact cUU hy hTw hf z z'

def genOp (s : PlacesAwayFromTaylorWiles D Q ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m)) : Module.End (OE E) (TaylorWilesIntegralForms 𝒜 Q n) :=
  (opG 𝒜 Q n s).restrict fun _ hf => pres hy hTop hTw s hf

theorem genOp_comm (s t : PlacesAwayFromTaylorWiles D Q ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m)) :
    genOp hy hTop hTw s * genOp hy hTop hTw t = genOp hy hTop hTw t * genOp hy hTop hTw s :=
  LinearMap.ext fun v => Subtype.ext (comm hy hTop hTw s t v.2)
end FramedDeformation.TWHeckeAlgebra

open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.TameSemisimpleStatements FramedDeformation.TWHeckeAlgebra in
theorem FramedDeformation.TameSemisimpleStatements.opsEx_holds (hTop : FramedDeformation.TameSemisimpleStatements.T.Top) (hTw : FramedDeformation.LevelCoinductionStatements.T.TwEx) : FramedDeformation.TameSemisimpleStatements.T.OpsEx := by
  intro l _ E m D _ C iw ι wt R' q Q n 𝒜 hy
  let _ := generatedSubalgebraCommRing (OE E) (genOp hy hTop hTw) (genOp_comm hy hTop hTw)
  refine ⟨(sAlg (OE E) (genOp hy hTop hTw)).val.comp (MvPolynomial.aeval (sGen (OE E) (genOp hy hTop hTw))),
    fun s v => ?_⟩
  simp [sGen]
  rfl

end
end
section

open scoped Matrix Classical NumberField TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter IsDedekindDomain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.IwahoriHeckeEigenvalues
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.TameSemisimpleStatements FramedDeformation.IwahoriDiagonalHecke FramedDeformation.IwahoriDiagonalCharacter FramedDeformation.IwahoriIsotypicMain

theorem heckeOp_one_apply_of_fixed {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {m : ℕ}
    {A N : Type} [CommRing A] [AddCommGroup N] [Module A N] (ρ : Representation A (TameTaylorWilesSystems.Gv v m) N)
    (K : Subgroup (TameTaylorWilesSystems.Gv v m)) {f : N} (h : ∀ k ∈ K, ρ k f = f) : TameTaylorWilesSystems.hkR ρ K K 1 1 f = f := by
  have : Subsingleton (K ⧸ TameTaylorWilesSystems.cap K K 1) := ⟨fun a b => Quotient.inductionOn₂' a b fun x y =>
    QuotientGroup.eq.2 (FramedDeformation.HeckeTermComparison.mem_cap_iff_inv_mul_mul_mem.2 (by simpa using (x⁻¹ * y).2))⟩
  let _ : Unique (K ⧸ TameTaylorWilesSystems.cap K K 1) := { default := QuotientGroup.mk 1, uniq := fun _ => Subsingleton.elim _ _ }
  rw [TameTaylorWilesSystems.hkR, finsum_unique]
  simp only [LinearMap.smul_apply, Pi.one_apply, one_smul, mul_one]
  exact h _ (default : K ⧸ TameTaylorWilesSystems.cap K K 1).out.2

theorem diagonalPowerOnSet_first_zero {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {m : ℕ} (ϖ : (TameTaylorWilesSystems.Fv v)ˣ) :
    TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m 0) = 1 := Units.ext (by simp [TameTaylorWilesSystems.diagonalPowerOnSet, TameTaylorWilesSystems.uniformiserDiagonal₂, TameTaylorWilesSystems.firstS])

variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {iw : Prop}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}
  (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) (n : ℕ)

theorem cf_iwahoriPowerSubgroup (hy : HeckeModuleLevelHypotheses 𝒜 Q n) (i : Fin q) (d : TameTaylorWilesSystems.Gv (taylorWilesPlace (D := D) Q i) m) (v : TaylorWilesIntegralForms 𝒜 Q n) :
    FramedDeformation.TWLevelCoefficients.cfF 𝒜 (TameTaylorWilesSystems.hk (KlQ 𝒜 Q (l ^ n)) (KlQ 𝒜 Q (l ^ n)) 𝒜.τ (𝒜.Fc.i (taylorWilesPlace Q i) d) v) =
      TameTaylorWilesSystems.hkR (𝒜.Fc.tr (taylorWilesPlace Q i) (Ql l) 𝒜.ι₀) (NormFunctor.IwahoriPowerSubgroup (taylorWilesPlace (D := D) Q i) m (l ^ n))
        (NormFunctor.IwahoriPowerSubgroup (taylorWilesPlace (D := D) Q i) m (l ^ n)) 1 d (FramedDeformation.TWLevelCoefficients.cfF 𝒜 v) := by
  rw [FramedDeformation.TWHeckeOperatorsApart.q_eq hy.1 hy.2.2.2.2.2.1 𝒜 (l ^ n) 𝒜.A.rep 𝒜.A.inv v.2 i d]
  have := FramedDeformation.IwahoriPowerDiagonalHecke.finite_iwahoriPowerSubgroup_quotient_cap (M := l ^ n) d
  have := Fintype.ofFinite (NormFunctor.IwahoriPowerSubgroup (taylorWilesPlace (D := D) Q i) m (l ^ n) ⧸
    TameTaylorWilesSystems.cap (NormFunctor.IwahoriPowerSubgroup (taylorWilesPlace (D := D) Q i) m (l ^ n)) (NormFunctor.IwahoriPowerSubgroup (taylorWilesPlace (D := D) Q i) m (l ^ n)) d)
  rw [TameTaylorWilesSystems.hkR, TameTaylorWilesSystems.hkR, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, LinearMap.sum_apply,
    LinearMap.sum_apply]
  funext x j
  simp only [FramedDeformation.TWLevelCoefficients.cfF, Finset.sum_apply, map_sum, Pi.one_apply, one_smul]
  rfl

variable {𝒜 Q n}
section eig
variable (hy : HeckeModuleLevelHypotheses 𝒜 Q n) {act : DefiniteSystemTruncation.THk E (PlacesAwayFromTaylorWiles D Q) q m →ₐ[OE E] Module.End (OE E) (TaylorWilesIntegralForms 𝒜 Q n)}
  (hr : Real 𝒜 Q n act) {lam : DefiniteSystemTruncation.THk E (PlacesAwayFromTaylorWiles D Q) q m →ₐ[OE E] Ql l} {w : Ql l ⊗[OE E] TaylorWilesIntegralForms 𝒜 Q n}
  (heig : ∀ p, (act p).baseChange (Ql l) w = lam p • w)
include hr heig

theorem eig_d (i : Fin q) (s : Fin m) :
    𝒜.Fc.tr (taylorWilesPlace Q i) (Ql l) 𝒜.ι₀ (NormFunctor.diagonalUnitAt (uQ (D := D) Q i) s) (kap 𝒜 Q n w) =
      lam (DefiniteSystemTruncation.dI (i, s)) • kap 𝒜 Q n w := by
  have h := congrArg (kap 𝒜 Q n) (heig (DefiniteSystemTruncation.dI (i, s)))
  rw [FramedDeformation.TWLevelCoefficients.baseChangeMap_baseChange_eq 𝒜 Q n _ (𝒜.Fc.tr (taylorWilesPlace Q i) (Ql l) 𝒜.ι₀ (NormFunctor.diagonalUnitAt (uQ (D := D) Q i) s)) (fun v => by
    rw [show (DefiniteSystemTruncation.dI (i, s) : DefiniteSystemTruncation.THk E (PlacesAwayFromTaylorWiles D Q) q m) = MvPolynomial.X (Sum.inr (Sum.inl (i, s))) from rfl, hr]
    rfl) w, map_smul] at h
  exact h

include hy in
theorem eig_u (i : Fin q) (k : Fin m) :
    TameTaylorWilesSystems.hkR (𝒜.Fc.tr (taylorWilesPlace Q i) (Ql l) 𝒜.ι₀) (NormFunctor.IwahoriPowerSubgroup (taylorWilesPlace (D := D) Q i) m (l ^ n))
        (NormFunctor.IwahoriPowerSubgroup (taylorWilesPlace (D := D) Q i) m (l ^ n)) 1 (TameTaylorWilesSystems.diagonalPowerOnSet (pQ (D := D) Q i) (TameTaylorWilesSystems.firstS m (k.val + 1)))
        (kap 𝒜 Q n w) = lam (DefiniteSystemTruncation.uI (i, k)) • kap 𝒜 Q n w := by
  have h := congrArg (kap 𝒜 Q n) (heig (DefiniteSystemTruncation.uI (i, k)))
  rw [FramedDeformation.TWLevelCoefficients.baseChangeMap_baseChange_eq 𝒜 Q n _ (TameTaylorWilesSystems.hkR (𝒜.Fc.tr (taylorWilesPlace Q i) (Ql l) 𝒜.ι₀) (NormFunctor.IwahoriPowerSubgroup (taylorWilesPlace (D := D) Q i) m (l ^ n))
        (NormFunctor.IwahoriPowerSubgroup (taylorWilesPlace (D := D) Q i) m (l ^ n)) 1 (TameTaylorWilesSystems.diagonalPowerOnSet (pQ (D := D) Q i) (TameTaylorWilesSystems.firstS m (k.val + 1))))
      (fun v => by
    rw [show (DefiniteSystemTruncation.uI (i, k) : DefiniteSystemTruncation.THk E (PlacesAwayFromTaylorWiles D Q) q m) = MvPolynomial.X (Sum.inr (Sum.inr (i, k))) from rfl, hr]
    exact cf_iwahoriPowerSubgroup 𝒜 Q n hy i _ v) w, map_smul] at h
  exact h
end eig

end FramedDeformation.IwahoriHeckeEigenvalues
end
end
section

open scoped Matrix Classical NumberField TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter IsDedekindDomain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

theorem FramedDeformation.IwahoriEigenformStatements.iwEig_holds : FramedDeformation.IwahoriEigenformStatements.T.IwahoriEigenformExists := by
  intro l _ E m D _ C iw ι wt R' q Q n 𝒜 hy act hr x lam i w _ hw0 heig
  have hK := FramedDeformation.TameSemisimpleStatements.kap_holds l E m D C iw ι wt R' q Q n 𝒜 hy
  have tw := FramedDeformation.LevelCoinductionStatements.twEx_holds l E m D C iw ι wt R' q Q n 𝒜 hy.1 hy.2.2.2.2.2.1 hy.2.2.2.2.2.2 i
  have hf0 : FramedDeformation.TameSemisimpleStatements.kap 𝒜 Q n w ≠ 0 := fun h => hw0 (hK.1 (h.trans (map_zero _).symm))
  have hfix := (NormFunctor.HeckeFixedSubmoduleBasics.mem_fixedVectors_iff₂ _).1 (FramedDeformation.TWHeckeOperatorsApart.q_fix hy.1 hy.2.2.2.2.2.1 𝒜 (l ^ n) (FramedDeformation.TWHeckeSamePlaceComm.repOn_weightMatrixPadicClosure 𝒜)
    (FramedDeformation.TWHeckeSamePlaceComm.weightMatrixPadicClosure_mul_local 𝒜) (FramedDeformation.TWHeckeSamePlaceComm.baseChangeMap_mem_forms 𝒜 Q n w) i)
  have hd := FramedDeformation.IwahoriHeckeEigenvalues.eig_d hr heig i
  have hχ := FramedDeformation.IwahoriDiagonalCharacter.chi_tame tw _ hf0 hfix _ hd
  have hχM := fun j (y : TameTaylorWilesSystems.Fv (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) Q i)) (hy : Valued.v y = 1) =>
    FramedDeformation.IwahoriDiagonalCharacter.chi_M tw _ hf0 hfix _ hd j hy
  have hiso := FramedDeformation.IwahoriIsotypicMain.iso_main tw _ hf0 hfix _ hd
  refine ⟨FramedDeformation.IwahoriDiagonalCharacter.chi tw fun s => lam (DefiniteSystemTruncation.dI (i, s)), hχ, fun s => FramedDeformation.IwahoriDiagonalCharacter.chi_u tw _ hf0 hfix _ hd s,
    hf0, hiso, fun j hj => ?_⟩
  have := FramedDeformation.IwahoriPowerDiagonalHecke.finite_iwahoriPowerSubgroup_quotient_cap (M := l ^ n)
    (TameTaylorWilesSystems.uniformiserDiagonal₂ (FramedDeformation.AuxiliaryLevelStatements.pQ (D := D) Q i) (fun k : Fin m => if k ∈ TameTaylorWilesSystems.firstS m j then (1 : ℤ) else 0))
  have key := FramedDeformation.IwahoriDiagonalHecke.doubleCoset_iwahori_eq_iwahoriPowerSubgroup (M := l ^ n) (FramedDeformation.AuxiliaryLevelStatements.pQ (D := D) Q i)
    (fun k : Fin m => if k ∈ TameTaylorWilesSystems.firstS m j then (1 : ℤ) else 0) _ _ hχ hχM hiso
  refine key.trans ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · have e : TameTaylorWilesSystems.uniformiserDiagonal₂ (FramedDeformation.AuxiliaryLevelStatements.pQ (D := D) Q i) (fun k : Fin m => if k ∈ TameTaylorWilesSystems.firstS m 0 then (1 : ℤ) else 0) = 1 :=
      FramedDeformation.IwahoriHeckeEigenvalues.diagonalPowerOnSet_first_zero _
    rw [e, FramedDeformation.IwahoriHeckeEigenvalues.heckeOp_one_apply_of_fixed _ _ fun k hk => hfix k hk]
    simp [FramedDeformation.IwahoriEigenformStatements.uS]
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hk : k < m := by omega
    have e : FramedDeformation.IwahoriEigenformStatements.uS lam i (k + 1) = lam (DefiniteSystemTruncation.uI (i, ⟨k, hk⟩)) := by
      unfold FramedDeformation.IwahoriEigenformStatements.uS; rw [dif_pos ⟨by omega, hj⟩]; rfl
    rw [e]
    exact FramedDeformation.IwahoriHeckeEigenvalues.eig_u hy hr heig i ⟨k, hk⟩

end
