import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriFaces.CellFiltration
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.ScaledMultisetPolynomials
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.NormValuationInequality
import Gln.Reciprocity.RegularWeight.PadicGroups.Parahorics.BlockIwasawa
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.Decomposition
import Gln.Functoriality.SmallRank.PadicGroups.TemperedGL2.LocalField
import Gln.Reciprocity.RegularWeight.Algebra.CommutativeRings.UniversalResultant
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.GlobalIwasawa
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Statements
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.LocalHeckeOperators
import Gln.Reciprocity.RegularWeight.Assembly.LocalGlobalCompatibility.SiegelSatakeData
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriFaces.IwahoriOperators
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL prodGL IsLev)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace UnitaryCusps.Face
namespace UnipotentConjugateLevel
open AutomorphicCohomology AutomorphicCohomology.UnipotentRadicalStructureProof AutomorphicCohomology.BlockMatrixDecomposition AutomorphicCohomology.UnipotentCoordinateConjugation WeightedShifting.UnipotentCoordinateStatements
variable {F : Fld} [NumberField F]
variable {a b : ℕ}
theorem conj_cong (w : Pl F) (G : GL (Fin (a + b)) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (Z : Matrix (Fin a) (Fin b) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) {d : ℝ} (e : ℕ)
    (hd : 0 < d) (hG : ∀ i j, ‖AutomorphicRepresentationsGL.ev w (G.val i j)‖ ≤ d⁻¹) (hG' : ∀ i j, ‖AutomorphicRepresentationsGL.ev w ((G⁻¹).val i j)‖ ≤ d⁻¹)
    (hZ : ∀ i j, ‖AutomorphicRepresentationsGL.ev w (Z i j)‖ ≤ d * d * (SymplecticTransfer.qv w)⁻¹ ^ e) :
    localComponentGL w (G⁻¹ * nG Z * G) ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin (a + b)) e := by
  have hs : (0 : ℝ) ≤ (SymplecticTransfer.qv w)⁻¹ ^ e := by unfold SymplecticTransfer.qv; positivity
  have hZ' : ∀ i j, ‖AutomorphicRepresentationsGL.ev w ((-Z) i j)‖ ≤ d * d * (SymplecticTransfer.qv w)⁻¹ ^ e := fun i j => by
    rw [Matrix.neg_apply, map_neg, norm_neg]; exact hZ i j
  have hinv : (G⁻¹ * nG Z * G)⁻¹ = G⁻¹ * nG (-Z) * G := by rw [nG_neg_eq_inv]; group
  refine SymplecticTransfer.mem_principalCongruenceSubgroupGL.2 ⟨fun i j => ?_, fun i j => ?_⟩
  · have := AutomorphicCohomology.ConjugateLevelMembership.key_in w G Z hd hG hG' hs hZ i j
    simpa only [map_mul, Units.val_mul] using this
  · have := AutomorphicCohomology.ConjugateLevelMembership.key_in w G (-Z) hd hG hG' hs hZ' i j
    rw [← map_inv, hinv]
    simpa only [map_mul, Units.val_mul] using this
theorem conj_mem (p : ℕ) [Fact p.Prime] (S : Finset (Pl F)) (J : ∀ w : Pl F, Subgroup (GL (Fin (a + b)) (Fv F w)))
    (e : Pl F → ℕ) (nJ : ℕ) (hJ : ∀ w ∉ S, SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin (a + b)) (e w) ≤ J w ∧ ‖(nJ : Fv F w)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ e w)
    (G : GL (Fin (a + b)) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) {ng : ℕ} (hng0 : ng ≠ 0)
    (hng : ∀ w ∉ S, ∀ i j, ‖(ng : Fv F w) * AutomorphicRepresentationsGL.ev w (G.val i j)‖ ≤ 1 ∧ ‖(ng : Fv F w) * AutomorphicRepresentationsGL.ev w ((G⁻¹).val i j)‖ ≤ 1)
    (Z : Matrix (Fin a) (Fin b) (AutomorphicRepresentationsGL.FiniteAdeles₄ F))
    (hZ : ∀ w ∉ S, ∀ i j, ‖AutomorphicRepresentationsGL.ev w (Z i j)‖ ≤ ‖(ng : Fv F w)‖ * ‖(ng : Fv F w)‖ * ‖(nJ : Fv F w)‖) :
    G⁻¹ * nG Z * G ∈ (levelTopAtS p (a + b) S J).K := by
  simp only [levelTopAtS, ArithmeticGroupCohomology.Level.triv, prodGL, Subgroup.mem_iInf, Subgroup.mem_comap]
  intro w
  by_cases hw : w ∈ S
  · simp [hw]
  simp only [hw, if_false]
  have hd : 0 < ‖(ng : Fv F w)‖ := AutomorphicCohomology.DenominatorNormBounds.natNorm_pos w hng0
  have hG : ∀ i j, ‖AutomorphicRepresentationsGL.ev w (G.val i j)‖ ≤ ‖(ng : Fv F w)‖⁻¹ := fun i j =>
    AutomorphicCohomology.UnipotentEntryBounds.inv_bd hd (by rw [← norm_mul]; exact (hng w hw i j).1)
  have hG' : ∀ i j, ‖AutomorphicRepresentationsGL.ev w ((G⁻¹).val i j)‖ ≤ ‖(ng : Fv F w)‖⁻¹ := fun i j =>
    AutomorphicCohomology.UnipotentEntryBounds.inv_bd hd (by rw [← norm_mul]; exact (hng w hw i j).2)
  refine (hJ w hw).1 (conj_cong w G Z (e w) hd hG hG' fun i j => (hZ w hw i j).trans ?_)
  exact mul_le_mul_of_nonneg_left (hJ w hw).2 (by positivity)
end UnipotentConjugateLevel
end UnitaryCusps.Face
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL prodGL IsLev)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace UnitaryCusps.Face
namespace UnipotentConjugateLevel
open AutomorphicCohomology AutomorphicCohomology.UnipotentRadicalStructureProof AutomorphicCohomology.BlockMatrixDecomposition AutomorphicCohomology.UnipotentCoordinateConjugation WeightedShifting WeightedShifting.UnipotentCoordinateStatements WeightedShifting.UnipotentCoordinateKernel WeightedShifting.SmallMatrixSubgroup WeightedShifting.DenominatorPowerMembership
variable {F : Fld} [NumberField F]
variable {a b : ℕ} {S : Finset (Pl F)} {m : Pl F → ℕ} {σ : Finset ℕ}
abbrev ConjugatedParabolicLevel (p : ℕ) [Fact p.Prime] (a b : ℕ) (S : Finset (Pl F)) (J : ∀ w : Pl F, Subgroup (GL (Fin (a + b)) (Fv F w)))
    (g : GLa F (a + b)) : Subgroup (AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a) :=
  cellLevel₂ (AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a).subtype (levelTopAtS p (a + b) S J).K g
theorem conj_mem_conjugatedParabolicLevel (p : ℕ) [Fact p.Prime] (J : ∀ w : Pl F, Subgroup (GL (Fin (a + b)) (Fv F w))) (g : GLa F (a + b))
    (h x : AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a) (hx : (h.1 * g)⁻¹ * x.1 * (h.1 * g) ∈ (levelTopAtS p (a + b) S J).K) :
    h⁻¹ * x * h ∈ ConjugatedParabolicLevel p a b S J g := by
  show g⁻¹ * (h⁻¹ * x * h).1 * g⁻¹⁻¹ ∈ (levelTopAtS p (a + b) S J).K
  have e : g⁻¹ * (h⁻¹ * x * h).1 * g⁻¹⁻¹ = (h.1 * g)⁻¹ * x.1 * (h.1 * g) := by
    rw [inv_inv]; simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
  rw [e]; exact hx
theorem stab_memJ (p : ℕ) [Fact p.Prime] {ιP : ↥(faceCongruenceSubgroup a b S m σ) →* AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a}
    (hι : ∀ γ, (ιP γ).1 = rationalToAdelicGL₅ F (a + b) γ.1) (J : ∀ w : Pl F, Subgroup (GL (Fin (a + b)) (Fv F w)))
    (e : Pl F → ℕ) (nJ : ℕ) (hJ : ∀ w ∉ S, SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin (a + b)) (e w) ≤ J w ∧ ‖(nJ : Fv F w)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ e w)
    (g : GLa F (a + b)) (h : AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a) {ng : ℕ} (hng0 : ng ≠ 0)
    (hng : ∀ w ∉ S, ∀ i j, ‖(ng : Fv F w) * AutomorphicRepresentationsGL.ev w ((h.1 * g).val i j)‖ ≤ 1 ∧
      ‖(ng : Fv F w) * AutomorphicRepresentationsGL.ev w (((h.1 * g)⁻¹).val i j)‖ ≤ 1)
    (γ : ↥(faceCongruenceSubgroup a b S m σ)) (Y : Matrix (Fin a) (Fin b) F) (hγ : γ.1 = nG Y)
    (hY : ∀ w ∉ S, ∀ i j, ‖AutomorphicRepresentationsGL.ev w (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (Y i j))‖ ≤ ‖(ng : Fv F w)‖ * ‖(ng : Fv F w)‖ * ‖(nJ : Fv F w)‖) :
    γ ∈ ArithmeticGroupCohomology.stabAt ιP (ConjugatedParabolicLevel p a b S J g) h := by
  have hι' : (ιP γ).1 = nG (Y.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))) := by rw [hι γ, hγ]; exact map_unipotentBlock _ Y
  simp only [ArithmeticGroupCohomology.stabAt, Subgroup.mem_comap, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
  refine conj_mem_conjugatedParabolicLevel p J g h _ ?_
  rw [hι']
  exact UnipotentConjugateLevel.conj_mem p S J e nJ hJ _ hng0 hng _ fun w hw i j => hY w hw i j
theorem exists_unipotent_lattice_basis [IsCMField F] (p : ℕ) [Fact p.Prime] {k : ℕ} (hp : UnitaryTraceFormula.ovP F p ⊆ S)
    {ιP : ↥(faceCongruenceSubgroup a b S m σ) →* AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a}
    {π : ↥(faceCongruenceSubgroup a b S m σ) →* ↥(cong a S m) × ↥(cong b S m ⊓ AutomorphicCohomology.standardParabolic F b σ)}
    (hι : ∀ γ, (ιP γ).1 = rationalToAdelicGL₅ F (a + b) γ.1) (hπ : IsBlk π)
    (c : Matrix (Fin a) (Fin b) F → Fin (a * b * Module.finrank ℚ F) → ZMod (p ^ k))
    (hyadd : ∀ g h : ↥(faceCongruenceSubgroup a b S m σ), c (UpperRightBlock₇ (g * h)) = c (UpperRightBlock₇ g) + c (UpperRightBlock₇ h))
    (hL : ∀ (L : AddSubgroup (Matrix (Fin a) (Fin b) F)) (s : ℕ), s.Coprime p → (∀ X ∈ L, InIntegralDivisibleLattice p m X) →
      (∀ X, InIntegralDivisibleLattice p m X → s • X ∈ L) →
      ∃ (e : (Fin (a * b * Module.finrank ℚ F) → ℤ) ≃+ L)
        (B : Module.Basis (Fin (a * b * Module.finrank ℚ F)) (ZMod (p ^ k)) (Fin (a * b * Module.finrank ℚ F) → ZMod (p ^ k))),
        ∀ i, B i = c (e (Pi.single i 1)))
    (J : ∀ w : Pl F, Subgroup (GL (Fin (a + b)) (Fv F w))) (hJl : IsLev J) (g : GLa F (a + b))
    (h : AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a) :
    HasLatticeOfIndexPrimeTo p (ZMod (p ^ k)) (π.ker ⊓ ArithmeticGroupCohomology.stabAt ιP (ConjugatedParabolicLevel p a b S J g) h) (fun γ => c (UpperRightBlock₇ γ)) := by
  obtain ⟨e, nJ, hnJ0, hnJc, hJ⟩ := UnipotentConjugateLevel.lev_den p (a + b) S hp J hJl
  obtain ⟨s₁, hs₁0, hs₁c, -, hs₁⟩ := WeightedShifting.PrimeToPPart.unipotentCoordinateA_holds F p S hp m 0
  obtain ⟨ng, hng0, hngc, hng⟩ := den_prod p WeightedShifting.PrimeToPPart.unipotentCoordinateA_holds hp
    (fun ijb : Fin (a + b) × Fin (a + b) × Bool =>
      if ijb.2.2 then (h.1 * g).val ijb.1 ijb.2.1 else ((h.1 * g)⁻¹).val ijb.1 ijb.2.1)
  have hs : ∀ w ∈ S, w ∉ UnitaryTraceFormula.ovP F p → ‖((s₁ * ng * ng * nJ : ℕ) : Fv F w)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ m w := fun w hw hwp => by
    have e1 : ((s₁ * ng * ng * nJ : ℕ) : Fv F w) = (s₁ : Fv F w) * ((ng * ng * nJ : ℕ) : Fv F w) := by push_cast; ring
    rw [e1, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (AutomorphicCohomology.DenominatorNormBounds.natNorm_le w _)).trans (hs₁ w hw hwp)
  have hsc : (s₁ * ng * ng * nJ).Coprime p :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left hs₁c hngc) hngc) hnJc
  have hg : ∀ w ∉ S, ∀ i j, ‖(ng : Fv F w) * AutomorphicRepresentationsGL.ev w ((h.1 * g).val i j)‖ ≤ 1 ∧
      ‖(ng : Fv F w) * AutomorphicRepresentationsGL.ev w (((h.1 * g)⁻¹).val i j)‖ ≤ 1 := fun w hw i j =>
    ⟨by simpa using hng w hw (i, j, true), by simpa using hng w hw (i, j, false)⟩
  have hN₀ : N0 hπ p ⊓ ArithmeticGroupCohomology.stabAt ιP (ConjugatedParabolicLevel p a b S J g) h ≤ π.ker ⊓ ArithmeticGroupCohomology.stabAt ιP (ConjugatedParabolicLevel p a b S J g) h :=
    inf_le_inf_right _ fun γ hγ => hγ.1
  refine WeightedShifting.ParabolicLattice.hasLatticeOfIndexPrimeTo_of_pow_mem hπ p c hyadd hL _ _ inf_le_left hN₀ (s₁ * ng * ng * nJ) hsc (fun γ hγ => hγ.1.2)
    (fun X hX => ?_) (fun γ hγ => ?_)
  · obtain ⟨h0, hb'⟩ := mk_N0 (σ := σ) hπ p hs hX
    refine ⟨_, ⟨h0, ?_⟩, hb'⟩
    refine stab_memJ p hι J e nJ hJ g h hng0 hg _ ((s₁ * ng * ng * nJ) • X) rfl fun w hw i j => ?_
    rw [norm_smul_ent]
    have hX1 : ‖AutomorphicRepresentationsGL.ev w (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (X i j))‖ ≤ 1 := by simpa using (hX i j).1 w
    have hs1 : ‖(s₁ : Fv F w)‖ ≤ 1 := AutomorphicCohomology.DenominatorNormBounds.natNorm_le w s₁
    calc ‖((s₁ * ng * ng * nJ : ℕ) : Fv F w)‖ * ‖AutomorphicRepresentationsGL.ev w (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (X i j))‖
          ≤ ‖((s₁ * ng * ng * nJ : ℕ) : Fv F w)‖ * 1 := mul_le_mul_of_nonneg_left hX1 (norm_nonneg _)
      _ = ‖(s₁ : Fv F w)‖ * (‖(ng : Fv F w)‖ * ‖(ng : Fv F w)‖ * ‖(nJ : Fv F w)‖) := by
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, norm_mul, norm_mul, norm_mul]; ring
      _ ≤ ‖(ng : Fv F w)‖ * ‖(ng : Fv F w)‖ * ‖(nJ : Fv F w)‖ :=
          mul_le_of_le_one_left (by positivity) hs1
  · obtain ⟨e', he', hpow⟩ := pow_in hπ p WeightedShifting.PrimeToPPart.unipotentCoordinateA_holds hp γ hγ.1
    exact ⟨e', he', hpow, Subgroup.pow_mem _ hγ.2 e'⟩
end UnipotentConjugateLevel
end UnitaryCusps.Face
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL prodGL IsLev)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace UnitaryCusps.Face
namespace UnipotentConjugateLevel
open AutomorphicCohomology AutomorphicCohomology.UnipotentRadicalStructureProof AutomorphicCohomology.BlockMatrixDecomposition AutomorphicCohomology.UnipotentCoordinateConjugation WeightedShifting WeightedShifting.UnipotentCoordinateStatements WeightedShifting.UnipotentCoordinateKernel WeightedShifting.SmallMatrixSubgroup WeightedShifting.DenominatorPowerMembership
variable {F : Fld} [NumberField F]
variable {a b : ℕ} {S : Finset (Pl F)} {m : Pl F → ℕ} {σ : Finset ℕ}
theorem denseJ [IsCMField F] (p : ℕ) [Fact p.Prime] (hp : UnitaryTraceFormula.ovP F p ⊆ S)
    (pj : AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a →* GLa F a × GLa F b)
    {ιP : ↥(faceCongruenceSubgroup a b S m σ) →* AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a}
    {π : ↥(faceCongruenceSubgroup a b S m σ) →* ↥(cong a S m) × ↥(cong b S m ⊓ AutomorphicCohomology.standardParabolic F b σ)}
    (hpj : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection a b pj) (hι : ∀ γ, (ιP γ).1 = rationalToAdelicGL₅ F (a + b) γ.1) (hπ : IsBlk π)
    (J : ∀ w : Pl F, Subgroup (GL (Fin (a + b)) (Fv F w))) (hJl : IsLev J) (g : GLa F (a + b))
    (h : AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a) (x : AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a) (hx : x ∈ pj.ker) :
    ∃ γ ∈ π.ker, h⁻¹ * ((ιP γ)⁻¹ * x) * h ∈ ConjugatedParabolicLevel p a b S J g := by
  have hpe := AutomorphicCohomology.UnipotentCoordinateConjugation.p_eq pj hpj
  subst hpe
  obtain ⟨Y, hx1⟩ : ∃ Y, x.1 = nG Y := ⟨_, eq_unipotentBlock_of_leviProjection_eq_one x (MonoidHom.mem_ker.1 hx)⟩
  obtain ⟨e, nJ, hnJ0, hnJc, hJ⟩ := UnipotentConjugateLevel.lev_den p (a + b) S hp J hJl
  obtain ⟨ng, hng0, hngc, hng⟩ := den_prod p WeightedShifting.PrimeToPPart.unipotentCoordinateA_holds hp
    (fun ijb : Fin (a + b) × Fin (a + b) × Bool =>
      if ijb.2.2 then (h.1 * g).val ijb.1 ijb.2.1 else ((h.1 * g)⁻¹).val ijb.1 ijb.2.1)
  have hg : ∀ w ∉ S, ∀ i j, ‖(ng : Fv F w) * AutomorphicRepresentationsGL.ev w ((h.1 * g).val i j)‖ ≤ 1 ∧
      ‖(ng : Fv F w) * AutomorphicRepresentationsGL.ev w (((h.1 * g)⁻¹).val i j)‖ ≤ 1 := fun w hw i j =>
    ⟨by simpa using hng w hw (i, j, true), by simpa using hng w hw (i, j, false)⟩
  obtain ⟨n₁, hn₁, hs⟩ := AutomorphicCohomology.DenominatorNormBounds.small S m
  have hC : n₁ * (ng * ng * nJ) ≠ 0 := mul_ne_zero hn₁ (mul_ne_zero (mul_ne_zero hng0 hng0) hnJ0)
  choose q hq using fun i j => (AutomorphicCohomology.UnipotentLevelBoundsProof.unipotentLevelBounds_holds F).2.1 (n₁ * (ng * ng * nJ)) (WeightedShifting.IntegralityOffFiniteSet.zeroAtPlaces S (Y i j)) hC
  let B : Matrix (Fin a) (Fin b) F := Matrix.of q
  have hBc : nG B ∈ cong (a + b) S m := by
    simp only [cong, Subgroup.mem_iInf, Subgroup.mem_comap, MonoidHom.comp_apply]
    intro w hw
    have e : rationalToAdelicGL₅ F (a + b) (nG B) = nG (B.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))) := map_unipotentBlock _ B
    rw [e]
    refine WeightedShifting.IntegralityOffFiniteSet.cmpGL_nG_mem_km w (m w) _ fun i j => ?_
    have h1 := hq i j w
    rw [map_sub, WeightedShifting.IntegralityOffFiniteSet.eval_zeroAtPlaces_of_mem hw, zero_sub, norm_neg] at h1
    refine h1.trans ?_
    rw [map_natCast, Nat.cast_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (AutomorphicCohomology.DenominatorNormBounds.natNorm_le w _)).trans (hs w hw)
  let γ : ↥(faceCongruenceSubgroup a b S m σ) := ⟨nG B, hBc, (unipotentElementOfMatrix (σ := σ) B).2⟩
  have hγ : γ ∈ π.ker := by
    rw [MonoidHom.mem_ker]
    have hp1 := leviProjection_unipotentBlock (WeightedShifting.BlockProjectionSurjective.inc a b S m σ γ) B rfl
    refine Prod.ext (Subtype.ext (Units.ext ?_)) (Subtype.ext (Units.ext ?_))
    · rw [(hπ γ).1]; exact congrArg (fun z => z.1.val) hp1
    · rw [(hπ γ).2]; exact congrArg (fun z => z.2.val) hp1
  refine ⟨γ, hγ, conj_mem_conjugatedParabolicLevel p J g h _ ?_⟩
  have hι' : (ιP γ).1 = nG (B.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))) := by rw [hι γ]; exact map_unipotentBlock _ B
  have key2 : ((ιP γ)⁻¹ * x).1 = nG (-(B.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))) + Y) := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, hι', hx1, ← nG_neg_eq_inv, ← unipotentBlock_add]
  rw [key2]
  refine UnipotentConjugateLevel.conj_mem p S J e nJ hJ _ hng0 hg _ fun w hw i j => ?_
  have h1 := hq i j w
  have e1 : AutomorphicRepresentationsGL.ev w ((-(B.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))) + Y) i j) =
      AutomorphicRepresentationsGL.ev w (WeightedShifting.IntegralityOffFiniteSet.zeroAtPlaces S (Y i j) - algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (q i j)) := by
    simp only [B, Matrix.add_apply, Matrix.neg_apply, Matrix.map_apply, Matrix.of_apply, map_add, map_neg, map_sub,
      WeightedShifting.IntegralityOffFiniteSet.eval_zeroAtPlaces_of_notMem hw]
    ring
  rw [e1]
  refine h1.trans ?_
  rw [map_natCast, Nat.cast_mul, norm_mul, Nat.cast_mul, Nat.cast_mul, norm_mul, norm_mul]
  exact mul_le_of_le_one_left (by positivity) (AutomorphicCohomology.DenominatorNormBounds.natNorm_le w n₁)
end UnipotentConjugateLevel
end UnitaryCusps.Face
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL prodGL IsLev)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace UnitaryCusps.Face
namespace UnipotentConjugateLevel
open AutomorphicCohomology AutomorphicCohomology.UnipotentRadicalStructureProof AutomorphicCohomology.BlockMatrixDecomposition AutomorphicCohomology.UnipotentCoordinateConjugation WeightedShifting WeightedShifting.UnipotentCoordinateStatements WeightedShifting.UnipotentCoordinateKernel WeightedShifting.SmallMatrixSubgroup WeightedShifting.DenominatorPowerMembership
variable {F : Fld} [NumberField F]
theorem parabolicCellDescent_holds : ParabolicCellDescent := by
  intro F _ _ p _ a b k S m σ pj ha hb hk hS hp hm hpj
  obtain ⟨π, hπ, hπs⟩ := WeightedShifting.BlockProjectionSurjective.blk_holds F a b S m σ
  obtain ⟨c, hc, hL⟩ := _root_.WeightedShifting.unipotentCoordinateC_holds F p a b k m hk hm
  have hyadd : ∀ g h : ↥(faceCongruenceSubgroup a b S m σ), c (UpperRightBlock₇ (g * h)) = c (UpperRightBlock₇ g) + c (UpperRightBlock₇ h) := fun g h => coords_upperRightBlock_mul p c hc hp g h
  have hι := WeightedShifting.CongruenceParabolicEmbedding.congruenceParabolicInclusion_val F a b S m σ
  obtain ⟨s₁, hs₁0, hs₁c, -, hs₁⟩ := WeightedShifting.PrimeToPPart.unipotentCoordinateA_holds F p S hp m 0
  have hpl : HasLatticeOfIndexPrimeTo p (ZMod (p ^ k)) π.ker (fun γ => c (UpperRightBlock₇ γ)) := by
    refine WeightedShifting.ParabolicLattice.hasLatticeOfIndexPrimeTo_of_pow_mem hπ p c hyadd hL π.ker (N0 hπ p) le_rfl (fun γ hγ => hγ.1) s₁ hs₁c (fun γ hγ => hγ.2)
      (fun X hX => ?_) (fun γ hγ => pow_in hπ p WeightedShifting.PrimeToPPart.unipotentCoordinateA_holds hp γ hγ)
    exact ⟨_, (mk_N0 hπ p hs₁ hX).1, (mk_N0 hπ p hs₁ hX).2⟩
  have hD := fun (J : ∀ w : Pl F, Subgroup (GL (Fin (a + b)) (Fv F w))) (hJ : IsLev J) (g : GLa F (a + b)) h x hx =>
    UnipotentConjugateLevel.denseJ p hp pj hpj hι hπ J hJ g h x hx
  have hpe := AutomorphicCohomology.UnipotentCoordinateConjugation.p_eq pj hpj
  subst hpe
  refine ⟨_, WeightedShifting.CongruenceParabolicEmbedding.congruenceParabolicInclusion F a b S m σ, π, fun γ => c (UpperRightBlock₇ γ), hι, hyadd, fun J g hJ =>
    ⟨?_, ⟨hπs, ?_⟩, hpl, fun h => UnipotentConjugateLevel.exists_unipotent_lattice_basis p hp hι hπ c hyadd hL J hJ g h, hD J hJ g⟩⟩
  · intro γ
    refine Prod.ext (Units.ext (Matrix.ext fun i j => ?_)) (Units.ext (Matrix.ext fun i j => ?_))
    · change (WeightedShifting.CongruenceParabolicEmbedding.congruenceParabolicInclusion F a b S m σ γ).1.val (Fin.castAdd b i) (Fin.castAdd b j) =
        algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((π γ).1.1.val i j)
      rw [hι, (hπ γ).1]; rfl
    · change (WeightedShifting.CongruenceParabolicEmbedding.congruenceParabolicInclusion F a b S m σ γ).1.val (Fin.natAdd a i) (Fin.natAdd a j) =
        algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((π γ).2.1.val i j)
      rw [hι, (hπ γ).2]; rfl
  · rintro ⟨x, z⟩
    exact ⟨⟨AutomorphicCohomology.blockDiagonalGL a b (x, z), AutomorphicCohomology.UnipotentCoordinateConjugation.blockDiagonalGL_mem_maximalParabolic x z⟩, AutomorphicCohomology.UnipotentCoordinateConjugation.leviProjection_blockDiagonalGL _ x z rfl⟩
end UnipotentConjugateLevel
theorem parabolicCellDescent₂ : ParabolicCellDescent := UnipotentConjugateLevel.parabolicCellDescent_holds
end UnitaryCusps.Face
end
end
section
open scoped Matrix Classical
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryCusps
namespace EchelonCellOrder

def key {b N : ℕ} (r : Fin b → Fin N) : ℕ := ∑ j, 2 ^ (r j : ℕ)
def columnSetKey {N : ℕ} (S : Finset (Fin N)) : ℕ := ∑ y ∈ S, 2 ^ (y : ℕ)

theorem columnSetKey_injective {N : ℕ} : Function.Injective (columnSetKey (N := N)) := by
  intro S T h
  have e : S.map Fin.valEmbedding = T.map Fin.valEmbedding := by
    refine Finset.geomSum_injective le_rfl ?_
    simp only [Finset.sum_map, Fin.valEmbedding_apply]; exact h
  exact Finset.map_injective _ e

theorem key_perm {b N : ℕ} (r : Fin b → Fin N) (τ : Equiv.Perm (Fin b)) : key (r ∘ τ) = key r :=
  Equiv.sum_comp τ (fun j => 2 ^ (r j : ℕ))

theorem key_image {b N : ℕ} {r : Fin b → Fin N} (h : Function.Injective r) : key r = columnSetKey (Finset.univ.image r) := by
  unfold key columnSetKey; rw [Finset.sum_image fun x _ y _ e => h e]

theorem key_le {b N : ℕ} {r r' : Fin b → Fin N} (h : ∀ j, r j ≤ r' j) : key r ≤ key r' :=
  Finset.sum_le_sum fun j _ => Nat.pow_le_pow_right (by norm_num) (h j)

theorem key_eq {b N : ℕ} {r r' : Fin b → Fin N} (h : ∀ j, r j ≤ r' j) (e : key r = key r') : r = r' := by
  funext j
  have := (Finset.sum_eq_sum_iff_of_le fun j _ => Nat.pow_le_pow_right (by norm_num) (h j)).1 e j (Finset.mem_univ _)
  exact Fin.ext (Nat.pow_right_injective le_rfl this)

theorem key_update {b N : ℕ} (r : Fin b → Fin N) (x : Fin b) (y : Fin N) :
    key (Function.update r x y) + 2 ^ (r x : ℕ) = key r + 2 ^ (y : ℕ) := by
  have h1 := Finset.add_sum_erase Finset.univ (fun j => 2 ^ (Function.update r x y j : ℕ)) (Finset.mem_univ x)
  have h2 := Finset.add_sum_erase Finset.univ (fun j => 2 ^ (r j : ℕ)) (Finset.mem_univ x)
  have h3 : ∑ j ∈ Finset.univ.erase x, 2 ^ (Function.update r x y j : ℕ) =
      ∑ j ∈ Finset.univ.erase x, 2 ^ (r j : ℕ) :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [Function.update_self] at h1
  unfold key; linarith

theorem key_update_lt {b N : ℕ} (r : Fin b → Fin N) (x : Fin b) {y : Fin N} (hy : y < r x) :
    key (Function.update r x y) < key r := by
  have := key_update r x y
  have : 2 ^ (y : ℕ) < 2 ^ (r x : ℕ) := Nat.pow_lt_pow_right (by norm_num) hy
  omega

section shuf
variable {a b : ℕ} {A : Finset (Fin (a + b))}

def shufflePos (A : Finset (Fin (a + b))) (x : Fin (a + b)) : ℕ :=
  if x ∈ A then (A.filter (· < x)).card else a + (Aᶜ.filter (· < x)).card

theorem card_filt_lt {s : Finset (Fin (a + b))} {x : Fin (a + b)} (hx : x ∈ s) : (s.filter (· < x)).card < s.card :=
  Finset.card_lt_card (Finset.filter_ssubset.2 ⟨x, hx, lt_irrefl x⟩)

theorem card_filt_mono {s : Finset (Fin (a + b))} {x y : Fin (a + b)} (hx : x ∈ s) (h : x < y) :
    (s.filter (· < x)).card < (s.filter (· < y)).card := by
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun z hz => ?_).2 ⟨x, ?_, ?_⟩)
  · simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans h⟩
  · simp [hx, h]
  · simp

theorem shufflePos_lt (hA : A.card = a) (x : Fin (a + b)) : shufflePos A x < a + b := by
  unfold shufflePos; split_ifs with hx
  · have := card_filt_lt hx; omega
  · have h1 := card_filt_lt (s := Aᶜ) (Finset.mem_compl.2 hx)
    have h2 : Aᶜ.card = b := by rw [Finset.card_compl, hA]; simp
    omega

theorem shufflePos_mem (hA : A.card = a) (x : Fin (a + b)) : x ∈ A ↔ shufflePos A x < a := by
  unfold shufflePos; split_ifs with hx
  · have := card_filt_lt hx; simp only [hx, true_iff]; omega
  · simp only [hx, false_iff]; omega

theorem shufflePos_mono {x y : Fin (a + b)} (h : x < y) (e : x ∈ A ↔ y ∈ A) : shufflePos A x < shufflePos A y := by
  unfold shufflePos
  by_cases hx : x ∈ A
  · have hy := e.1 hx; simp only [hx, hy, if_true]; exact card_filt_mono hx h
  · have hy : y ∉ A := fun hy => hx (e.2 hy)
    simp only [hx, hy, if_false]
    have := card_filt_mono (s := Aᶜ) (Finset.mem_compl.2 hx) h; omega

theorem shufflePos_inj (hA : A.card = a) : Function.Injective (shufflePos A) := by
  intro x y e
  by_contra hne
  have key2 : ∀ x y : Fin (a + b), x < y → shufflePos A x ≠ shufflePos A y := fun x y h e' => by
    by_cases m : x ∈ A ↔ y ∈ A
    · exact (shufflePos_mono h m).ne e'
    · rw [shufflePos_mem hA, shufflePos_mem hA, e'] at m; exact m Iff.rfl
  rcases lt_or_gt_of_ne hne with h | h
  · exact key2 x y h e
  · exact key2 y x h e.symm

def shufflePerm₂ (A : Finset (Fin (a + b))) (hA : A.card = a) : Equiv.Perm (Fin (a + b)) :=
  Equiv.ofBijective (fun x => ⟨shufflePos A x, shufflePos_lt hA x⟩)
    (Finite.injective_iff_bijective.1 fun x y e => shufflePos_inj hA (congrArg Fin.val e))

theorem shufflePerm_val₃ (hA : A.card = a) (x : Fin (a + b)) : (shufflePerm₂ A hA x : ℕ) = shufflePos A x := rfl
theorem mem_iff_shufflePerm_lt (hA : A.card = a) (x : Fin (a + b)) : x ∈ A ↔ (shufflePerm₂ A hA x : ℕ) < a := shufflePos_mem hA x
theorem shuf_lt_shuf_of_mem_iff (hA : A.card = a) {x y : Fin (a + b)} (h : x < y) (e : x ∈ A ↔ y ∈ A) :
    shufflePerm₂ A hA x < shufflePerm₂ A hA y := shufflePos_mono h e
end shuf

section pm
variable {n : ℕ} {R : Type} [CommRing R]

theorem sum_ite_eq_perm_mul_eq_one_apply (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    ∑ k, (if i = σ k then (1 : R) else 0) * (if j = σ k then 1 else 0) = (1 : Matrix (Fin n) (Fin n) R) i j := by
  rw [Equiv.sum_comp σ (fun m => (if i = m then (1 : R) else 0) * (if j = m then 1 else 0))]
  simp [one_apply]

theorem sum_ite_eq_perm_apply_mul_eq_one_apply (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    ∑ k, (if k = σ i then (1 : R) else 0) * (if k = σ j then 1 else 0) = (1 : Matrix (Fin n) (Fin n) R) i j := by
  simp [one_apply, eq_comm]

def pm (σ : Equiv.Perm (Fin n)) : GL (Fin n) R :=
  ⟨of fun x y => if x = σ y then 1 else 0, of fun x y => if y = σ x then 1 else 0,
    by ext i j; simp only [mul_apply, of_apply]; exact sum_ite_eq_perm_mul_eq_one_apply σ i j,
    by ext i j; simp only [mul_apply, of_apply]; exact sum_ite_eq_perm_apply_mul_eq_one_apply σ i j⟩

theorem permMatrix_val (σ : Equiv.Perm (Fin n)) (x y : Fin n) : (pm (R := R) σ).val x y = if x = σ y then 1 else 0 := rfl
theorem permMatrix_inv_val_apply₂ (σ : Equiv.Perm (Fin n)) (x y : Fin n) :
    ((pm (R := R) σ)⁻¹).val x y = if y = σ x then 1 else 0 := rfl

theorem permMatrix_conj_apply₃ (σ : Equiv.Perm (Fin n)) (H : Matrix (Fin n) (Fin n) R) (y y' : Fin n) :
    (((pm σ : GL (Fin n) R)⁻¹ : GL (Fin n) R).val * H * (pm σ : GL (Fin n) R).val) y y' = H (σ y) (σ y') := by
  simp only [mul_apply, permMatrix_val, permMatrix_inv_val_apply₂, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  simp

theorem permMatrix_mul_apply_row (σ : Equiv.Perm (Fin n)) (H : Matrix (Fin n) (Fin n) R) (x y : Fin n) :
    ((pm (R := R) σ).val * H) x y = H (σ.symm x) y := by
  simp only [mul_apply, permMatrix_val, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (σ.symm x)]
  · simp
  · intro z _ hz; rw [if_neg]; rintro rfl; exact hz (by simp)
  · simp
end pm

section exp
variable {R : Type} [CommRing R] {b N : ℕ}

theorem det_mul_exp (M : Matrix (Fin b) (Fin N) R) (C : Matrix (Fin N) (Fin b) R) :
    (M * C).det = ∑ p : Fin b → Fin N, (∏ j, C (p j) j) * (M.submatrix id p).det := by
  simp only [det_apply', mul_apply, Finset.prod_univ_sum, Finset.mul_sum, Fintype.piFinset_univ, submatrix_apply, id]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib]; ring

theorem submatrix_id_mul_rectangular {m : ℕ} (Y : Matrix (Fin m) (Fin b) R) (M : Matrix (Fin b) (Fin N) R) (r : Fin m → Fin N) :
    (Y * M).submatrix id r = Y * M.submatrix id r := by
  ext i j; simp [mul_apply]

theorem submatrix_id_mul_square (M : Matrix (Fin b) (Fin N) R) (k : Matrix (Fin N) (Fin N) R) (r : Fin b → Fin N) :
    (M * k).submatrix id r = M * k.submatrix id r := by
  ext i j; simp [mul_apply]

theorem det_submatrix_update (M : Matrix (Fin b) (Fin N) R) (r : Fin b → Fin N) (h1 : M.submatrix id r = 1) (x : Fin b)
    (y : Fin N) : (M.submatrix id (Function.update r x y)).det = M x y := by
  have e : M.submatrix id (Function.update r x y) = Matrix.updateCol (1 : Matrix (Fin b) (Fin b) R) x (fun i => M i y) := by
    ext i j
    by_cases hj : j = x
    · subst hj; simp
    · rw [updateCol_ne hj, ← h1]; simp [Function.update_of_ne hj]
  rw [e, ← cramer_apply, cramer_one]; rfl

theorem exists_perm_le_of_det_submatrix_ne_zero (M : Matrix (Fin b) (Fin N) R) (r0 : Fin b → Fin N) (hs : ∀ x y, M x y ≠ 0 → r0 x ≤ y)
    (r : Fin b → Fin N) (hr : (M.submatrix id r).det ≠ 0) : ∃ τ : Equiv.Perm (Fin b), ∀ j, r0 (τ j) ≤ r j := by
  by_contra h
  push Not at h
  apply hr; rw [det_apply']
  refine Finset.sum_eq_zero fun τ _ => ?_
  obtain ⟨j, hj⟩ := h τ
  rw [Finset.prod_eq_zero (Finset.mem_univ j), mul_zero]
  by_contra h'
  exact absurd (hs _ _ h') (not_le.2 hj)

theorem echelon_minor_key_le (M : Matrix (Fin b) (Fin N) R) (r0 : Fin b → Fin N) (hs : ∀ x y, M x y ≠ 0 → r0 x ≤ y)
    (r : Fin b → Fin N) (hr : (M.submatrix id r).det ≠ 0) :
    key r0 ≤ key r ∧ (key r = key r0 → ∃ τ : Equiv.Perm (Fin b), r = r0 ∘ τ) := by
  obtain ⟨τ, hτ⟩ := exists_perm_le_of_det_submatrix_ne_zero M r0 hs r hr
  have h := key_le (r := r0 ∘ τ) (r' := r) hτ
  rw [key_perm] at h
  refine ⟨h, fun e => ⟨τ, (key_eq (r := r0 ∘ τ) hτ (by rw [key_perm, e])).symm⟩⟩
end exp

end EchelonCellOrder
end UnitaryCusps
end
end
section
open scoped Matrix Classical
open Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryCusps
namespace EchelonCellOrder
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {b N : ℕ}

def mu (M : Matrix (Fin b) (Fin N) (Fv F v)) (r : Fin b → Fin N) : ℝ := ‖(M.submatrix id r).det‖

def Good (M : Matrix (Fin b) (Fin N) (Fv F v)) (r0 : Fin b → Fin N) : Prop :=
  (∀ r, mu M r ≤ mu M r0) ∧ ∀ r, key r < key r0 → mu M r < mu M r0

theorem qv_inv_lt_one (v : Pl F) : (SymplecticTransfer.qv v)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ v)

theorem mu_nonneg (M : Matrix (Fin b) (Fin N) (Fv F v)) (r : Fin b → Fin N) : 0 ≤ mu M r := norm_nonneg _

theorem mu_perm (M : Matrix (Fin b) (Fin N) (Fv F v)) (r : Fin b → Fin N) (τ : Equiv.Perm (Fin b)) :
    mu M (r ∘ τ) = mu M r := by
  unfold mu
  have e : M.submatrix id (r ∘ τ) = (M.submatrix id r).submatrix id τ := by rw [submatrix_submatrix]; rfl
  rw [e, det_permute', norm_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]

theorem good_exists (hN : b ≤ N) (M : Matrix (Fin b) (Fin N) (Fv F v)) : ∃ r0, Good M r0 := by
  have ne : (Finset.univ : Finset (Fin b → Fin N)).Nonempty := ⟨fun j => ⟨j, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨r1, -, h1⟩ := Finset.exists_max_image Finset.univ (mu M) ne
  obtain ⟨r0, h0, h0'⟩ := Finset.exists_min_image (Finset.univ.filter fun r => mu M r = mu M r1) key
    ⟨r1, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h0 h0'
  refine ⟨r0, fun r => h0 ▸ h1 r (Finset.mem_univ _), fun r hr => ?_⟩
  rcases (h1 r (Finset.mem_univ _)).lt_or_eq with h | h
  · rwa [h0]
  · exact absurd (h0' r h) (not_le.2 hr)

theorem good_key {M : Matrix (Fin b) (Fin N) (Fv F v)} {r0 r1 : Fin b → Fin N} (h0 : Good M r0) (h1 : Good M r1) :
    key r0 = key r1 := by
  rcases lt_trichotomy (key r0) (key r1) with e | e | e
  · exact absurd (h0.1 r1) (not_le.2 (h1.2 r0 e))
  · exact e
  · exact absurd (h1.1 r0) (not_le.2 (h0.2 r1 e))

theorem good_perm {M : Matrix (Fin b) (Fin N) (Fv F v)} {r0 : Fin b → Fin N} (h : Good M r0)
    (τ : Equiv.Perm (Fin b)) : Good M (r0 ∘ τ) := by
  refine ⟨fun r => ?_, fun r hr => ?_⟩ <;> rw [mu_perm]
  · exact h.1 r
  · rw [key_perm] at hr; exact h.2 r hr

theorem mu_left (Y : Matrix (Fin b) (Fin b) (Fv F v)) (M : Matrix (Fin b) (Fin N) (Fv F v)) (r : Fin b → Fin N) :
    mu (Y * M) r = ‖Y.det‖ * mu M r := by
  unfold mu; rw [submatrix_id_mul_rectangular, det_mul, norm_mul]

theorem good_left {M : Matrix (Fin b) (Fin N) (Fv F v)} {r0 : Fin b → Fin N} (h : Good M r0)
    {Y : Matrix (Fin b) (Fin b) (Fv F v)} (hY : Y.det ≠ 0) : Good (Y * M) r0 := by
  have hp : 0 < ‖Y.det‖ := norm_pos_iff.2 hY
  refine ⟨fun r => ?_, fun r hr => ?_⟩ <;> rw [mu_left, mu_left]
  · exact mul_le_mul_of_nonneg_left (h.1 r) hp.le
  · exact mul_lt_mul_of_pos_left (h.2 r hr) hp

section iw
variable {n : ℕ}

theorem perm_lt {σ : Equiv.Perm (Fin n)} (h : σ ≠ 1) : ∃ i, i < σ i := by
  by_contra hc
  push Not at hc
  apply h
  have e : ∑ i, ((σ i : Fin n) : ℕ) = ∑ i : Fin n, (i : ℕ) := Equiv.sum_comp σ (fun i : Fin n => (i : ℕ))
  have := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := fun i => ((σ i : Fin n) : ℕ))
    (g := fun i : Fin n => (i : ℕ)) fun i _ => hc i).1 e
  ext i; exact congrArg Fin.val (Fin.ext (this i (Finset.mem_univ _)))

theorem prod_small {ι : Type} [Fintype ι] (f : ι → Fv F v) (h : ∀ i, ‖f i‖ ≤ 1) (i0 : ι) {c : ℝ}
    (h0 : ‖f i0‖ ≤ c) : ‖∏ i, f i‖ ≤ c := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0), norm_mul, norm_prod]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => h i)).trans h0

theorem prod_le1 {ι : Type} [Fintype ι] (f : ι → Fv F v) (h : ∀ i, ‖f i‖ ≤ 1) : ‖∏ i, f i‖ ≤ 1 := by
  rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => h i

theorem integral_of_mem_iwahori {k : GL (Fin n) (Fv F v)} (hk : k ∈ AutomorphicRepresentationsGL.Iw v n) : SymplecticTransfer.IsIntegralMatrix₃ v k.val :=
  (SymplecticTransfer.mem_integralGLSubgroup.1 (SimpleTraceFormula.Iw.mem_I.1 hk).1).1

theorem norm_lower_entry_le_of_mem_iwahori {k : GL (Fin n) (Fv F v)} (hk : k ∈ AutomorphicRepresentationsGL.Iw v n) {i j : Fin n} (h : j < i) :
    ‖k.val i j‖ ≤ (SymplecticTransfer.qv v)⁻¹ :=
  (SymplecticTransfer.norm_lt_one_iff _).1 ((SimpleTraceFormula.Iw.mem_I.1 hk).2 i j h)

theorem norm_diag_eq_one_of_mem_iwahori {k : GL (Fin n) (Fv F v)} (hk : k ∈ AutomorphicRepresentationsGL.Iw v n) (i0 : Fin n) : ‖k.val i0 i0‖ = 1 := by
  refine le_antisymm (integral_of_mem_iwahori hk i0 i0) (not_lt.1 fun hlt => ?_)
  have hd : ‖k.val.det‖ = 1 := (SymplecticTransfer.mem_integralGL_iff_norm_det.1 (SimpleTraceFormula.Iw.mem_I.1 hk).1).2
  have hq := SymplecticTransfer.inv_residueCard_pos₂ v
  have : ‖k.val.det‖ ≤ (SymplecticTransfer.qv v)⁻¹ := by
    rw [det_apply']
    refine SymplecticTransfer.norm_sum_le_of_le_local _ _ hq.le fun σ _ => ?_
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ?_
    · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    by_cases hσ : σ = 1
    · subst hσ
      exact prod_small _ (fun i => integral_of_mem_iwahori hk _ _) i0 (by simpa using (SymplecticTransfer.norm_lt_one_iff _).1 hlt)
    · obtain ⟨i, hi⟩ := perm_lt hσ
      exact prod_small _ (fun i => integral_of_mem_iwahori hk _ _) i (norm_lower_entry_le_of_mem_iwahori hk hi)
  linarith [qv_inv_lt_one v]

theorem sum_lt {ι : Type} (s : Finset ι) (f : ι → Fv F v) (g : ι → ℝ) {c : ℝ} (hg0 : ∀ i, 0 ≤ g i)
    (hg : ∀ i, g i < c) (hf : ∀ i ∈ s, ‖f i‖ ≤ g i) (hc : 0 < c) : ‖∑ i ∈ s, f i‖ < c := by
  rcases s.eq_empty_or_nonempty with e | ne
  · subst e; simpa using hc
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image s g ne
  exact (SymplecticTransfer.norm_sum_le_of_le_local s f (hg0 p) fun i hi => (hf i hi).trans (hmax i hi)).trans_lt (hg p)

theorem exp_right (M : Matrix (Fin b) (Fin N) (Fv F v)) (k : Matrix (Fin N) (Fin N) (Fv F v)) (J : Fin b → Fin N) :
    ((M * k).submatrix id J).det = ∑ p : Fin b → Fin N, (∏ j, k (p j) (J j)) * (M.submatrix id p).det := by
  rw [submatrix_id_mul_square, det_mul_exp]; rfl

theorem good_right {M : Matrix (Fin b) (Fin N) (Fv F v)} {r0 : Fin b → Fin N} (h : Good M r0)
    {k : GL (Fin N) (Fv F v)} (hk : k ∈ AutomorphicRepresentationsGL.Iw v N) : Good (M * k.val) r0 := by
  set ν := mu M r0 with hν
  have hq := SymplecticTransfer.inv_residueCard_pos₂ v
  have hq1 := qv_inv_lt_one v
  have hI := integral_of_mem_iwahori hk
  have tb : ∀ J p : Fin b → Fin N, ‖(∏ j, k.val (p j) (J j)) * (M.submatrix id p).det‖ ≤ mu M p := fun J p => by
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (prod_le1 _ fun j => hI _ _)
  have ts : ∀ (J p : Fin b → Fin N) (j : Fin b), J j < p j → ‖(∏ j, k.val (p j) (J j)) * (M.submatrix id p).det‖ ≤ (SymplecticTransfer.qv v)⁻¹ * mu M p :=
    fun J p j hj => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (prod_small _ (fun j => hI _ _) j (norm_lower_entry_le_of_mem_iwahori hk hj)) (norm_nonneg _)
  have h1 : ∀ J : Fin b → Fin N, mu (M * k.val) J ≤ ν := fun J => by
    unfold mu; rw [exp_right]
    exact SymplecticTransfer.norm_sum_le_of_le_local _ _ (mu_nonneg M r0) fun p _ => (tb J p).trans (h.1 p)
  rcases (mu_nonneg M r0).lt_or_eq with hpos | h0
  swap
  · have hν0 : ν = 0 := by rw [hν]; exact h0.symm
    have : ∀ J : Fin b → Fin N, mu (M * k.val) J = ν := fun J =>
      le_antisymm (h1 J) (by rw [hν0]; exact mu_nonneg _ _)
    refine ⟨fun r => by rw [this, this], fun r hr => ?_⟩
    have := h.2 r hr
    have := mu_nonneg M r
    linarith
  let g : (Fin b → Fin N) → ℝ := fun p => if mu M p < ν then mu M p else (SymplecticTransfer.qv v)⁻¹ * ν
  have hg0 : ∀ p, 0 ≤ g p := fun p => by
    simp only [g]; split_ifs; exacts [mu_nonneg _ _, mul_nonneg hq.le (mu_nonneg _ _)]
  have hg : ∀ p, g p < ν := fun p => by
    simp only [g]; split_ifs with e; exacts [e, by nlinarith]
  have big : ∀ J p : Fin b → Fin N, mu M p = ν → (∃ j, J j < p j) →
      ‖(∏ j, k.val (p j) (J j)) * (M.submatrix id p).det‖ ≤ g p := fun J p e ⟨j, hj⟩ => by
    simp only [g, e, lt_irrefl, if_false]; rw [← e]; exact ts J p j hj
  have gen : ∀ J p : Fin b → Fin N, (mu M p = ν → ∃ j, J j < p j) →
      ‖(∏ j, k.val (p j) (J j)) * (M.submatrix id p).det‖ ≤ g p := fun J p hp => by
    by_cases e : mu M p = ν
    · exact big J p e (hp e)
    · have : mu M p < ν := lt_of_le_of_ne (h.1 p) e
      simp only [g, this, if_true]; exact tb J p
  have h2 : ∀ J : Fin b → Fin N, key J < key r0 → mu (M * k.val) J < ν := fun J hJ => by
    unfold mu; rw [exp_right]
    refine sum_lt _ _ g hg0 hg (fun p _ => gen J p fun e => ?_) hpos
    by_contra hc; push Not at hc
    have kp : key r0 ≤ key p := not_lt.1 fun l => (h.2 p l).ne e
    exact absurd (key_le hc) (not_le.2 (hJ.trans_le kp))
  have h3 : mu (M * k.val) r0 = ν := by
    unfold mu; rw [exp_right, ← Finset.add_sum_erase _ _ (Finset.mem_univ r0)]
    have t0 : ‖(∏ j, k.val (r0 j) (r0 j)) * (M.submatrix id r0).det‖ = ν := by
      rw [norm_mul, norm_prod, Finset.prod_eq_one fun j _ => norm_diag_eq_one_of_mem_iwahori hk _, one_mul]; rfl
    have rest : ‖∑ p ∈ Finset.univ.erase r0, (∏ j, k.val (p j) (r0 j)) * (M.submatrix id p).det‖ < ν :=
      sum_lt _ _ g hg0 hg (fun p hp => gen r0 p fun e => ?_) hpos
    · rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [t0]; exact rest.ne'), t0]
      exact max_eq_left rest.le
    · by_contra hc; push Not at hc
      have kp : key r0 ≤ key p := not_lt.1 fun l => (h.2 p l).ne e
      exact Finset.ne_of_mem_erase hp (key_eq hc (le_antisymm (key_le hc) kp))
  refine ⟨fun r => h3 ▸ h1 r, fun r hr => h3 ▸ h2 r hr⟩
end iw

end EchelonCellOrder
end UnitaryCusps
end
end
section
open scoped Matrix Classical
open Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryCusps
namespace EchelonCellOrder

section cells
variable (a b : ℕ)
def keys : Finset ℕ := ((Finset.univ : Finset (Fin (a + b))).powersetCard a).image fun A => columnSetKey Aᶜ
def cellCount : ℕ := (keys a b).card
def cellKeyOrderEmb : Fin (cellCount a b) ↪o ℕ := (keys a b).orderEmbOfFin rfl

theorem cellCount_le : cellCount a b ≤ 2 ^ (a + b) := by
  unfold cellCount keys
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  exact Nat.choose_le_two_pow _ _

theorem ex_cell (i : Fin (cellCount a b)) : ∃ A : Finset (Fin (a + b)), A.card = a ∧ columnSetKey Aᶜ = cellKeyOrderEmb a b i := by
  obtain ⟨A, hA, e⟩ := Finset.mem_image.1 (Finset.orderEmbOfFin_mem (keys a b) rfl i)
  exact ⟨A, (Finset.mem_powersetCard.1 hA).2, e⟩

def cA (i : Fin (cellCount a b)) : Finset (Fin (a + b)) := (ex_cell a b i).choose
theorem card_cA (i : Fin (cellCount a b)) : (cA a b i).card = a := (ex_cell a b i).choose_spec.1
theorem keyS_compl_cA (i : Fin (cellCount a b)) : columnSetKey (cA a b i)ᶜ = cellKeyOrderEmb a b i := (ex_cell a b i).choose_spec.2
def cS (i : Fin (cellCount a b)) : Equiv.Perm (Fin (a + b)) := shufflePerm₂ (cA a b i) (card_cA a b i)
def cR (i : Fin (cellCount a b)) : Fin b → Fin (a + b) := fun j => (cS a b i).symm (Fin.natAdd a j)

theorem cS_mem (i : Fin (cellCount a b)) (x : Fin (a + b)) : x ∈ cA a b i ↔ (cS a b i x : ℕ) < a :=
  mem_iff_shufflePerm_lt (card_cA a b i) x

theorem cR_not_mem_cA (i : Fin (cellCount a b)) (j : Fin b) : cR a b i j ∉ cA a b i := by
  rw [cS_mem]; simp [cR]

theorem cell_columns_injective (i : Fin (cellCount a b)) : Function.Injective (cR a b i) := fun x y e =>
  (Fin.natAdd_injective b a) ((cS a b i).symm.injective e)

theorem image_cR_eq_compl_cA (i : Fin (cellCount a b)) : Finset.univ.image (cR a b i) = (cA a b i)ᶜ := by
  refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy; exact Finset.mem_compl.2 (cR_not_mem_cA a b i j)
  · rw [Finset.card_image_of_injective _ (cell_columns_injective a b i), Finset.card_compl, card_cA]; simp

theorem key_cR_eq_ekey (i : Fin (cellCount a b)) : key (cR a b i) = cellKeyOrderEmb a b i := by
  rw [key_image (cell_columns_injective a b i), image_cR_eq_compl_cA, keyS_compl_cA]

def cX (i : Fin (cellCount a b)) (y : Fin (a + b)) (hy : y ∉ cA a b i) : Fin b :=
  ⟨(cS a b i y : ℕ) - a, by
    have := (cS a b i y).isLt
    have h2 : ¬ ((cS a b i y : ℕ) < a) := fun h => hy ((cS_mem a b i y).2 h)
    omega⟩

theorem cR_cX_eq_self (i : Fin (cellCount a b)) {y : Fin (a + b)} (hy : y ∉ cA a b i) : cR a b i (cX a b i y hy) = y := by
  have h2 : ¬ ((cS a b i y : ℕ) < a) := fun h => hy ((cS_mem a b i y).2 h)
  have e : Fin.natAdd a (cX a b i y hy) = cS a b i y := Fin.ext (by simp only [Fin.coe_natAdd, cX]; omega)
  simp only [cR]; rw [e, Equiv.symm_apply_apply]

theorem cX_cR_eq_self (i : Fin (cellCount a b)) (j : Fin b) : cX a b i (cR a b i j) (cR_not_mem_cA a b i j) = j :=
  cell_columns_injective a b i (cR_cX_eq_self a b i (cR_not_mem_cA a b i j))

def cW {R : Type} [CommRing R] (i : Fin (cellCount a b)) : GL (Fin (a + b)) R := pm (cS a b i)

def bot {R : Type} [CommRing R] (g : GL (Fin (a + b)) R) : Matrix (Fin b) (Fin (a + b)) R :=
  Matrix.of fun x y => g.val (Fin.natAdd a x) y

theorem bot_mul {R : Type} [CommRing R] (g k : GL (Fin (a + b)) R) : bot a b (g * k) = bot a b g * k.val := by
  ext x y; simp [bot, mul_apply]

theorem par_zero {R : Type} [CommRing R] {h : GL (Fin (a + b)) R}
    (hh : h.val.BlockTriangular fun x : Fin (a + b) => decide (a ≤ (x : ℕ))) (x : Fin b) (j : Fin a) :
    h.val (Fin.natAdd a x) (Fin.castAdd b j) = 0 :=
  @hh (Fin.natAdd a x) (Fin.castAdd b j) (by have := j.isLt; simp [Nat.not_le.2 this])

theorem bot_par {R : Type} [CommRing R] {h g : GL (Fin (a + b)) R}
    (hh : h.val.BlockTriangular fun x : Fin (a + b) => decide (a ≤ (x : ℕ))) :
    bot a b (h * g) = (Matrix.of fun x z : Fin b => h.val (Fin.natAdd a x) (Fin.natAdd a z)) * bot a b g := by
  ext x y
  simp only [bot, Units.val_mul, mul_apply, Fin.sum_univ_add, of_apply]
  rw [Finset.sum_eq_zero fun j _ => by rw [par_zero a b hh x j, zero_mul], zero_add]

theorem gl_det {n : ℕ} {R : Type} [Field R] (u : GL (Fin n) R) : u.val.det ≠ 0 := fun e => by
  have := congrArg det u.mul_inv
  rw [det_mul, e, zero_mul, det_one] at this; exact zero_ne_one this
end cells

section good
variable {F : Type} [Field F] [NumberField F] {v : Pl F} (a b : ℕ)

theorem bottom_rows_cell_representative (i : Fin (cellCount a b)) (x : Fin b) (y : Fin (a + b)) :
    bot a b (cW (R := Fv F v) a b i) x y = if Fin.natAdd a x = cS a b i y then 1 else 0 := rfl

theorem good_bottom_rows_cell_representative (i : Fin (cellCount a b)) : Good (bot a b (cW (R := Fv F v) a b i)) (cR a b i) := by
  set M := bot a b (cW (R := Fv F v) a b i)
  have h1 : M.submatrix id (cR a b i) = 1 := by
    ext x j; simp only [M, submatrix_apply, id, bottom_rows_cell_representative, cR, Equiv.apply_symm_apply, one_apply]
    simp [(Fin.natAdd_injective b a).eq_iff]
  have hs : ∀ x y, M x y ≠ 0 → cR a b i x ≤ y := fun x y h => by
    simp only [M, bottom_rows_cell_representative] at h; split_ifs at h with e
    · rw [cR, e, Equiv.symm_apply_apply]
    · exact absurd rfl h
  have m1 : mu M (cR a b i) = 1 := by unfold mu; rw [h1, det_one, norm_one]
  have hint : ∀ r, mu M r ≤ 1 := fun r => SymplecticTransfer.IsIntegralMatrix₃.det fun x j => by
    simp only [M, submatrix_apply, id, bottom_rows_cell_representative]; split_ifs <;> simp
  refine ⟨fun r => m1 ▸ hint r, fun r hr => ?_⟩
  rw [m1]
  by_contra hc
  have hne : (M.submatrix id r).det ≠ 0 := fun e => by
    apply hc; unfold mu; rw [e, norm_zero]; exact one_pos
  exact absurd (echelon_minor_key_le M _ hs r hne).1 (not_le.2 hr)

theorem good_cell {h : GL (Fin (a + b)) (Fv F v)} (hh : h ∈ AutomorphicCohomology.parJ (Fv F v) (a + b) a)
    (i : Fin (cellCount a b)) {g : GL (Fin (a + b)) (Fv F v)} (hg : (h * cW a b i)⁻¹ * g ∈ AutomorphicRepresentationsGL.Iw v (a + b)) :
    Good (bot a b g) (cR a b i) := by
  set k := (h * cW a b i)⁻¹ * g
  have e : g = h * (cW a b i * k) := by simp only [k]; group
  rw [e, bot_par a b hh.1, bot_mul]
  refine good_left (good_right (good_bottom_rows_cell_representative a b i) hg) ?_
  have hd : (h⁻¹ * h).val.BlockTriangular fun x : Fin (a + b) => decide (a ≤ (x : ℕ)) := by
    rw [inv_mul_cancel]; exact blockTriangular_one
  have e2 : (Matrix.of fun x z : Fin b => (h⁻¹).val (Fin.natAdd a x) (Fin.natAdd a z)) *
      (Matrix.of fun x z : Fin b => h.val (Fin.natAdd a x) (Fin.natAdd a z)) = 1 := by
    ext x z
    have := congrFun (congrFun (congrArg (fun u : GL (Fin (a + b)) (Fv F v) => u.val) (inv_mul_cancel h))
      (Fin.natAdd a x)) (Fin.natAdd a z)
    simp only [Units.val_mul, mul_apply, Fin.sum_univ_add, Units.val_one] at this
    rw [Finset.sum_eq_zero fun j _ => by rw [par_zero a b hh.2 x j, zero_mul], zero_add] at this
    simp only [mul_apply, of_apply, this, one_apply, (Fin.natAdd_injective b a).eq_iff]
  intro hz
  have := congrArg det e2
  rw [det_mul, hz, mul_zero, det_one] at this; exact zero_ne_one this

theorem cell_disj (i i' : Fin (cellCount a b)) (h : GL (Fin (a + b)) (Fv F v))
    (hh : h ∈ AutomorphicCohomology.parJ (Fv F v) (a + b) a) (hg : (h * cW a b i)⁻¹ * cW a b i' ∈ AutomorphicRepresentationsGL.Iw v (a + b)) : i = i' := by
  have := good_key (good_cell a b hh i hg) (good_bottom_rows_cell_representative a b i')
  rw [key_cR_eq_ekey, key_cR_eq_ekey] at this
  exact (cellKeyOrderEmb a b).injective this
end good

end EchelonCellOrder
end UnitaryCusps
end
end
section
open scoped Matrix Classical
open Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryCusps
namespace EchelonCellOrder

theorem inj_of_det {R : Type} [CommRing R] {b N : ℕ} (M : Matrix (Fin b) (Fin N) R) (r : Fin b → Fin N)
    (h : (M.submatrix id r).det ≠ 0) : Function.Injective r := by
  intro j j' e; by_contra hne; exact h (det_zero_of_column_eq hne fun k => by simp [e])

theorem perm_of_image {b N : ℕ} {r r' : Fin b → Fin N} (hr : Function.Injective r) (hr' : Function.Injective r')
    (e : Finset.univ.image r = Finset.univ.image r') : ∃ τ : Equiv.Perm (Fin b), r' = r ∘ τ := by
  have ex : ∀ j, ∃ j', r j' = r' j := fun j => by
    have : r' j ∈ Finset.univ.image r := e ▸ Finset.mem_image_of_mem r' (Finset.mem_univ j)
    obtain ⟨j', -, h⟩ := Finset.mem_image.1 this; exact ⟨j', h⟩
  choose f hf using ex
  have fi : Function.Injective f := fun x y h => hr' (by rw [← hf x, ← hf y, h])
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 fi), funext fun j => (hf j).symm⟩

theorem natAdd_ne_castAdd {a b : ℕ} (u : Fin b) (c : Fin a) : (Fin.natAdd a u : Fin (a + b)) ≠ Fin.castAdd b c :=
  fun h => by have := congrArg Fin.val h; simp at this; omega

section cover
variable {F : Type} [Field F] [NumberField F] {v : Pl F} (a b : ℕ)

theorem good_pos (g : GL (Fin (a + b)) (Fv F v)) {r0 : Fin b → Fin (a + b)} (h : Good (bot a b g) r0) :
    ((bot a b g).submatrix id r0).det ≠ 0 := by
  intro h0
  let C : Matrix (Fin (a + b)) (Fin b) (Fv F v) := Matrix.of fun y j => (g⁻¹).val y (Fin.natAdd a j)
  have hMC : bot a b g * C = 1 := by
    ext x j
    have := congrFun (congrFun (congrArg (fun u : GL (Fin (a + b)) (Fv F v) => u.val) (mul_inv_cancel g))
      (Fin.natAdd a x)) (Fin.natAdd a j)
    simp only [Units.val_mul, Units.val_one, mul_apply] at this
    simp only [C, bot, mul_apply, of_apply]; rw [this]
    simp [one_apply, (Fin.natAdd_injective b a).eq_iff]
  have := det_mul_exp (bot a b g) C
  rw [hMC, det_one, Finset.sum_eq_zero fun p _ => ?_] at this
  · exact one_ne_zero this
  · have h2 : mu (bot a b g) p ≤ 0 := by have := h.1 p; unfold mu at this; rwa [h0, norm_zero] at this
    rw [norm_le_zero_iff.1 h2, mul_zero]

theorem cover (g : GL (Fin (a + b)) (Fv F v)) : ∃ (i : Fin (cellCount a b)) (h : AutomorphicCohomology.parJ (Fv F v) (a + b) a),
    (h.1 * cW a b i)⁻¹ * g ∈ AutomorphicRepresentationsGL.Iw v (a + b) := by
  set M := bot a b g with hM
  obtain ⟨r0, hr0⟩ := good_exists (N := a + b) (by omega) M
  have inj0 := inj_of_det M r0 (good_pos a b g hr0)
  set A : Finset (Fin (a + b)) := (Finset.univ.image r0)ᶜ with hA
  have cardA : A.card = a := by rw [hA, Finset.card_compl, Finset.card_image_of_injective _ inj0]; simp
  obtain ⟨i, hi⟩ : ∃ i, cellKeyOrderEmb a b i = columnSetKey Aᶜ := by
    have : columnSetKey Aᶜ ∈ keys a b :=
      Finset.mem_image.2 ⟨A, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, cardA⟩, rfl⟩
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin (keys a b) rfl] at this
    obtain ⟨i, hi⟩ := this; exact ⟨i, hi⟩
  have hAi : (cA a b i)ᶜ = Finset.univ.image r0 := by
    rw [columnSetKey_injective ((keyS_compl_cA a b i).trans hi), hA, compl_compl]
  obtain ⟨τ, hτ⟩ := perm_of_image inj0 (cell_columns_injective a b i) (by rw [image_cR_eq_compl_cA, hAi])
  have g1 : Good M (cR a b i) := by rw [hτ]; exact good_perm hr0 τ
  have hd1 : (M.submatrix id (cR a b i)).det ≠ 0 := good_pos a b g g1
  set Y := (M.submatrix id (cR a b i))⁻¹ with hYd
  set M' := Y * M with hM'
  have hYM : Y * M.submatrix id (cR a b i) = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hd1)
  have h1 : M'.submatrix id (cR a b i) = 1 := by rw [hM', submatrix_id_mul_rectangular]; exact hYM
  have hYn : ‖Y.det‖ * mu M (cR a b i) = 1 := by
    unfold mu; rw [← norm_mul, ← det_mul, hYM, det_one, norm_one]
  have hpos : 0 < ‖Y.det‖ := by
    rcases (norm_nonneg Y.det).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hYn; exact absurd hYn zero_ne_one
  have ent : ∀ x y, ‖M' x y‖ = ‖Y.det‖ * mu M (Function.update (cR a b i) x y) := fun x y => by
    rw [← det_submatrix_update M' (cR a b i) h1 x y, hM', ← mu_left]; rfl
  have e1 : ∀ x y, ‖M' x y‖ ≤ 1 := fun x y => by
    rw [ent, ← hYn]; exact mul_le_mul_of_nonneg_left (g1.1 _) (norm_nonneg _)
  have e2 : ∀ x y, y < cR a b i x → ‖M' x y‖ < 1 := fun x y hy => by
    rw [ent, ← hYn]; exact mul_lt_mul_of_pos_left (g1.2 _ (key_update_lt _ x hy)) hpos
  let G : Matrix (Fin (a + b)) (Fin (a + b)) (Fv F v) := Matrix.of fun x y' =>
    if hx : (x : ℕ) < a then (if x = cS a b i y' then 1 else 0) else M' ⟨(x : ℕ) - a, by have := x.isLt; omega⟩ y'
  have hG1 : ∀ y y', y ∈ cA a b i → G (cS a b i y) y' = (1 : Matrix (Fin (a + b)) (Fin (a + b)) (Fv F v)) y y' :=
    fun y y' hy => by
      have : (cS a b i y : ℕ) < a := (cS_mem a b i y).1 hy
      simp only [G, of_apply, dif_pos this, one_apply, (cS a b i).injective.eq_iff]
  have hG2 : ∀ y y' (hy : y ∉ cA a b i), G (cS a b i y) y' = M' (cX a b i y hy) y' := fun y y' hy => by
    have : ¬ (cS a b i y : ℕ) < a := fun h => hy ((cS_mem a b i y).2 h)
    simp only [G, of_apply, dif_neg this]; rfl
  have hM1 : ∀ x y' (hy' : y' ∉ cA a b i), M' x y' = (1 : Matrix (Fin b) (Fin b) (Fv F v)) x (cX a b i y' hy') :=
    fun x y' hy' => by
      have := congrFun (congrFun h1 x) (cX a b i y' hy')
      simp only [submatrix_apply, id] at this; rwa [cR_cX_eq_self a b i hy'] at this
  have hrow : ∀ (x : Fin b) z, G (Fin.natAdd a x) z = (Y * bot a b g) x z := fun x z => by
    have : ¬ ((Fin.natAdd a x : Fin (a + b)) : ℕ) < a := by simp
    simp only [G, of_apply, dif_neg this, hM', hM]
    congr 1; ext; simp
  let ιm : Matrix (Fin (a + b)) (Fin (a + b)) (Fv F v) := ((cW (R := Fv F v) a b i)⁻¹).val * G
  have hι : ∀ y y', ιm y y' = G (cS a b i y) y' := fun y y' => by
    simp only [ιm, mul_apply, cW, permMatrix_inv_val_apply₂, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  have hN : ∀ y y', (1 - ιm) y y' =
      if hy : y ∉ cA a b i then (if y' ∈ cA a b i then -M' (cX a b i y hy) y' else 0) else 0 := fun y y' => by
    rw [Matrix.sub_apply, hι]
    by_cases hy : y ∈ cA a b i
    · rw [hG1 y y' hy, dif_neg (not_not.2 hy), sub_self]
    · rw [hG2 y y' hy, dif_pos hy]
      by_cases hy' : y' ∈ cA a b i
      · rw [if_pos hy', one_apply_ne (fun e => hy (by rw [e]; exact hy')), zero_sub]
      · rw [if_neg hy', hM1 _ _ hy', one_apply, one_apply]
        have : y = y' ↔ cX a b i y hy = cX a b i y' hy' :=
          ⟨fun e => by subst e; rfl, fun e => by rw [← cR_cX_eq_self a b i hy, ← cR_cX_eq_self a b i hy', e]⟩
        simp only [this, sub_self]
  have hNN : (1 - ιm) * (1 - ιm) = 0 := by
    refine Matrix.ext fun y y'' => ?_
    rw [mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : z ∈ cA a b i
    · rw [hN z y'', dif_neg (not_not.2 hz), mul_zero]
    · rw [hN y z]; split_ifs <;> simp_all
  have hint : SymplecticTransfer.IsIntegralMatrix₃ v (1 - ιm) := fun y y' => by
    rw [hN]; split_ifs <;> first | (rw [norm_neg]; exact e1 _ _) | simp
  have hlow : ∀ y y', y' < y → ‖(1 - ιm) y y'‖ < 1 := fun y y' hl => by
    rw [hN]; split_ifs with hy hy' <;> first | (rw [norm_neg]; exact e2 _ _ (by rw [cR_cX_eq_self a b i hy]; exact hl)) | simp
  obtain ⟨ι, hιI, hιv⟩ := SimpleTraceFormula.Iw.uni (1 - ιm) hNN hint hlow
  rw [sub_sub_cancel] at hιv
  let q : GL (Fin (a + b)) (Fv F v) := cW a b i * ι * g⁻¹
  have hWG : (cW (R := Fv F v) a b i).val * ιm = G := by
    simp only [ιm]; rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
  have hqv : q.val = G * (g⁻¹).val := by simp only [q, Units.val_mul]; rw [hιv, hWG]
  have hbot : ∀ (x : Fin b) c, q.val (Fin.natAdd a x) c = (Y * bot a b (1 : GL (Fin (a + b)) (Fv F v)) : Matrix (Fin b) (Fin (a + b)) (Fv F v)) x c := fun x c => by
    rw [hqv, mul_apply]
    simp_rw [hrow x]
    rw [← mul_apply, Matrix.mul_assoc, ← bot_mul, mul_inv_cancel]
  have BTq : q.val.BlockTriangular fun x : Fin (a + b) => decide (a ≤ (x : ℕ)) := by
    intro r c hrc
    obtain ⟨h3, h4⟩ := WeightedShifting.ParabolicIwasawa.bool_lt hrc
    induction r using Fin.addCases with
    | left r => simp at h4; omega
    | right x =>
      induction c using Fin.addCases with
      | right c => simp at h3
      | left c =>
        rw [hbot, mul_apply]
        refine Finset.sum_eq_zero fun u _ => ?_
        simp [bot, one_apply_ne (natAdd_ne_castAdd u c)]
  have BTqi : (q⁻¹).val.BlockTriangular fun x : Fin (a + b) => decide (a ≤ (x : ℕ)) := by
    haveI : Invertible q.val := q.invertible
    rw [Matrix.coe_units_inv]; exact blockTriangular_inv_of_blockTriangular BTq
  have hq : q ∈ AutomorphicCohomology.parJ (Fv F v) (a + b) a := ⟨BTq, BTqi⟩
  refine ⟨i, ⟨q⁻¹, (AutomorphicCohomology.parJ (Fv F v) (a + b) a).inv_mem hq⟩, ?_⟩
  have : (q⁻¹ * cW a b i)⁻¹ * g = ι := by simp only [q]; group
  rw [show ((⟨q⁻¹, (AutomorphicCohomology.parJ (Fv F v) (a + b) a).inv_mem hq⟩ : AutomorphicCohomology.parJ (Fv F v) (a + b) a).1) = q⁻¹ from rfl, this]
  exact hιI
end cover

end EchelonCellOrder
end UnitaryCusps
end
end
section
open scoped Matrix Classical
open Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryCusps
namespace EchelonCellOrder
variable {F : Type} [Field F] [NumberField F] {v : Pl F} (a b : ℕ)

theorem grow (i : Fin (cellCount a b)) (k : ℕ) (u : GL (Fin (a + b)) (Fv F v))
    (hu : ∀ r s, (u.val - 1) r s ≠ 0 → r.val < k ∧ k ≤ s.val ∧ r ∉ cA a b i ∧ s ∈ cA a b i)
    (norms_le_uniformBound : ∃ r s, 1 < ‖(u.val - 1) r s‖) :
    UnitaryCusps.Face.After (AutomorphicCohomology.parJ (Fv F v) (a + b) a).subtype (AutomorphicRepresentationsGL.Iw v (a + b)) (cW a b) i (cW a b i * u) := by
  obtain ⟨i', h, hh⟩ := cover a b (cW a b i * u)
  refine ⟨i', ?_, h, hh⟩
  have gd := good_cell a b h.2 i' hh
  set M := bot a b (cW (R := Fv F v) a b i * u) with hM
  have hMe : ∀ x y, M x y = u.val (cR a b i x) y := fun x y => by
    simp only [hM, bot, of_apply, cW, Units.val_mul, permMatrix_mul_apply_row]; rfl
  have hu0 : ∀ r s, s ∉ cA a b i → u.val r s = (1 : Matrix (Fin (a + b)) (Fin (a + b)) (Fv F v)) r s :=
    fun r s hs => by
      by_contra hc
      have : (u.val - 1) r s ≠ 0 := by rw [Matrix.sub_apply]; exact sub_ne_zero.2 hc
      exact hs (hu r s this).2.2.2
  have h1 : M.submatrix id (cR a b i) = 1 := by
    refine Matrix.ext fun x j => ?_
    rw [submatrix_apply, id, hMe, hu0 _ _ (cR_not_mem_cA a b i j)]
    simp only [one_apply, (cell_columns_injective a b i).eq_iff]
  have hs : ∀ x y, M x y ≠ 0 → cR a b i x ≤ y := fun x y h => by
    rw [hMe] at h
    by_cases e : cR a b i x = y
    · exact e.le
    · have h2 : (u.val - 1) (cR a b i x) y ≠ 0 := by rwa [Matrix.sub_apply, one_apply_ne e, sub_zero]
      have := hu _ _ h2
      exact (Fin.lt_iff_val_lt_val.2 (by omega)).le
  obtain ⟨r, s, hrs⟩ := norms_le_uniformBound
  have hne : (u.val - 1) r s ≠ 0 := fun e => by rw [e, norm_zero] at hrs; linarith
  obtain ⟨hr1, hr2, hr3, hr4⟩ := hu r s hne
  have hrs' : r ≠ s := fun e => hr3 (by rw [e]; exact hr4)
  have w1 : 1 < mu M (Function.update (cR a b i) (cX a b i r hr3) s) := by
    unfold mu; rw [det_submatrix_update M _ h1, hMe, cR_cX_eq_self a b i hr3]
    rwa [Matrix.sub_apply, one_apply_ne hrs', sub_zero] at hrs
  have m1 : mu M (cR a b i) = 1 := by unfold mu; rw [h1, det_one, norm_one]
  have big : 1 < mu M (cR a b i') := w1.trans_le (gd.1 _)
  have hd : (M.submatrix id (cR a b i')).det ≠ 0 := fun e => by
    unfold mu at big; rw [e, norm_zero] at big; linarith
  obtain ⟨hk1, hk2⟩ := echelon_minor_key_le M (cR a b i) hs (cR a b i') hd
  rw [← (cellKeyOrderEmb a b).lt_iff_lt, ← key_cR_eq_ekey, ← key_cR_eq_ekey]
  refine lt_of_le_of_ne hk1 fun e => ?_
  obtain ⟨τ, hτ⟩ := hk2 e.symm
  rw [hτ, mu_perm, m1] at big; exact lt_irrefl _ big

theorem cS_lt_iff (i : Fin (cellCount a b)) {x y : Fin (a + b)} (hx : x ∈ cA a b i ↔ y ∈ cA a b i) :
    cS a b i x < cS a b i y ↔ x < y := by
  refine ⟨fun h => ?_, fun h => shuf_lt_shuf_of_mem_iff (card_cA a b i) h hx⟩
  by_contra hc
  rcases (not_lt.1 hc).lt_or_eq with h2 | h2
  · exact absurd (shuf_lt_shuf_of_mem_iff (card_cA a b i) h2 hx.symm) (not_lt.2 h.le)
  · rw [h2] at h; exact lt_irrefl _ h

theorem conj_val (i : Fin (cellCount a b)) (x : GL (Fin (a + b)) (Fv F v)) (y y' : Fin (a + b)) :
    ((cW a b i)⁻¹ * x * cW a b i).val y y' = x.val (cS a b i y) (cS a b i y') := by
  simp only [Units.val_mul]; exact permMatrix_conj_apply₃ (cS a b i) x.val y y'

theorem bd_low {A : GL (Fin a) (Fv F v)} {B : GL (Fin b) (Fv F v)} (hA : A ∈ AutomorphicRepresentationsGL.Iw v a) (hB : B ∈ AutomorphicRepresentationsGL.Iw v b)
    (z z' : Fin (a + b)) (h : ((z : ℕ) < a ↔ (z' : ℕ) < a) → z' < z) :
    ‖WeightedShifting.IntegralBlockDiagonal.bdiag A.val B.val z z'‖ < 1 := by
  induction z using Fin.addCases with
  | left z =>
    induction z' using Fin.addCases with
    | left z' =>
      rw [WeightedShifting.IntegralBlockDiagonal.blockDiag_apply_castAdd_castAdd]
      exact (SimpleTraceFormula.Iw.mem_I.1 hA).2 _ _ (by have := h (by simp); rw [Fin.lt_iff_val_lt_val] at this ⊢; simpa using this)
    | right z' => rw [WeightedShifting.IntegralBlockDiagonal.bdiag_lr]; simp
  | right z =>
    induction z' using Fin.addCases with
    | left z' => rw [WeightedShifting.IntegralBlockDiagonal.blockDiag_apply_natAdd_castAdd]; simp
    | right z' =>
      rw [WeightedShifting.IntegralBlockDiagonal.blockDiag_apply_natAdd_natAdd]
      exact (SimpleTraceFormula.Iw.mem_I.1 hB).2 _ _ (by have := h (by simp); rw [Fin.lt_iff_val_lt_val] at this ⊢; simpa using this)

theorem lev_eq (p : AutomorphicCohomology.parJ (Fv F v) (a + b) a →* GL (Fin a) (Fv F v) × GL (Fin b) (Fv F v))
    (hp : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection a b p) (i : Fin (cellCount a b)) :
    (UnitaryCusps.Face.cellLevel₂ (AutomorphicCohomology.parJ (Fv F v) (a + b) a).subtype (AutomorphicRepresentationsGL.Iw v (a + b)) (cW a b i)).map p =
      (AutomorphicRepresentationsGL.Iw v a).prod (AutomorphicRepresentationsGL.Iw v b) := by
  have memW : ∀ x : AutomorphicCohomology.parJ (Fv F v) (a + b) a,
      x ∈ UnitaryCusps.Face.cellLevel₂ (AutomorphicCohomology.parJ (Fv F v) (a + b) a).subtype (AutomorphicRepresentationsGL.Iw v (a + b)) (cW a b i) ↔
        (cW a b i)⁻¹ * x.1 * cW a b i ∈ AutomorphicRepresentationsGL.Iw v (a + b) := fun x => by
    simp [UnitaryCusps.Face.cellLevel₂, MulAut.conj_apply]
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap]
    intro x hx
    have hk := (memW x).1 hx
    have hk' : (cW a b i)⁻¹ * (x⁻¹).1 * cW a b i ∈ AutomorphicRepresentationsGL.Iw v (a + b) := by
      have := inv_mem hk; simpa [mul_assoc] using this
    have hi : (p x)⁻¹ = p x⁻¹ := (map_inv p x).symm
    have entA : ∀ (y : AutomorphicCohomology.parJ (Fv F v) (a + b) a), (cW a b i)⁻¹ * y.1 * cW a b i ∈ AutomorphicRepresentationsGL.Iw v (a + b) →
        ∀ r c : Fin a, ‖y.1.val (Fin.castAdd b r) (Fin.castAdd b c)‖ ≤ 1 := fun y hy r c => by
      have := integral_of_mem_iwahori hy ((cS a b i).symm (Fin.castAdd b r)) ((cS a b i).symm (Fin.castAdd b c))
      rwa [conj_val, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
    have entB : ∀ (y : AutomorphicCohomology.parJ (Fv F v) (a + b) a), (cW a b i)⁻¹ * y.1 * cW a b i ∈ AutomorphicRepresentationsGL.Iw v (a + b) →
        ∀ r c : Fin b, ‖y.1.val (Fin.natAdd a r) (Fin.natAdd a c)‖ ≤ 1 := fun y hy r c => by
      have := integral_of_mem_iwahori hy ((cS a b i).symm (Fin.natAdd a r)) ((cS a b i).symm (Fin.natAdd a c))
      rwa [conj_val, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
    refine Subgroup.mem_prod.2 ⟨SimpleTraceFormula.Iw.mem_I.2 ⟨SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun r c => ?_, fun r c => ?_⟩, fun r c hrc => ?_⟩,
      SimpleTraceFormula.Iw.mem_I.2 ⟨SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun r c => ?_, fun r c => ?_⟩, fun r c hrc => ?_⟩⟩
    · rw [(hp x).1 r c]; exact entA x hk r c
    · rw [← Prod.fst_inv, hi, (hp x⁻¹).1 r c]; exact entA x⁻¹ hk' r c
    · rw [(hp x).1 r c]
      have hm : ∀ z : Fin a, (cS a b i).symm (Fin.castAdd b z) ∈ cA a b i := fun z => by
        rw [cS_mem, Equiv.apply_symm_apply]; simp
      have hlt : (cS a b i).symm (Fin.castAdd b c) < (cS a b i).symm (Fin.castAdd b r) := by
        rw [← cS_lt_iff a b i (iff_of_true (hm c) (hm r)), Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact Fin.lt_iff_val_lt_val.2 (by simpa using hrc)
      have := (SimpleTraceFormula.Iw.mem_I.1 hk).2 _ _ hlt
      rwa [conj_val, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
    · rw [(hp x).2 r c]; exact entB x hk r c
    · rw [← Prod.snd_inv, hi, (hp x⁻¹).2 r c]; exact entB x⁻¹ hk' r c
    · rw [(hp x).2 r c]
      have hm : ∀ z : Fin b, (cS a b i).symm (Fin.natAdd a z) ∉ cA a b i := fun z => by
        rw [cS_mem, Equiv.apply_symm_apply]; simp
      have hlt : (cS a b i).symm (Fin.natAdd a c) < (cS a b i).symm (Fin.natAdd a r) := by
        rw [← cS_lt_iff a b i (iff_of_false (hm c) (hm r)), Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact Fin.lt_iff_val_lt_val.2 (by simpa using hrc)
      have := (SimpleTraceFormula.Iw.mem_I.1 hk).2 _ _ hlt
      rwa [conj_val, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
  · rintro ⟨k₁, k₂⟩ hk
    obtain ⟨hk₁, hk₂⟩ := Subgroup.mem_prod.1 hk
    obtain ⟨a1, a2⟩ := SymplecticTransfer.mem_integralGLSubgroup.1 (SimpleTraceFormula.Iw.mem_I.1 hk₁).1
    obtain ⟨b1, b2⟩ := SymplecticTransfer.mem_integralGLSubgroup.1 (SimpleTraceFormula.Iw.mem_I.1 hk₂).1
    refine ⟨⟨WeightedShifting.IntegralBlockDiagonal.blockDiagonalGL₃ k₁ k₂, WeightedShifting.IntegralBlockDiagonal.blockDiagonalGL_mem_parabolic k₁ k₂⟩, (memW _).2 ?_, ?_⟩
    · refine SimpleTraceFormula.Iw.mem_I.2 ⟨SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun y y' => ?_, fun y y' => ?_⟩, fun y y' hl => ?_⟩
      · rw [conj_val]; exact WeightedShifting.IntegralBlockDiagonal.integralMatrix_blockDiagonal a1 b1 _ _
      · have e : ((cW a b i)⁻¹ * WeightedShifting.IntegralBlockDiagonal.blockDiagonalGL₃ k₁ k₂ * cW a b i)⁻¹ =
            (cW a b i)⁻¹ * (WeightedShifting.IntegralBlockDiagonal.blockDiagonalGL₃ k₁ k₂)⁻¹ * cW a b i := by group
        rw [e, conj_val]; exact WeightedShifting.IntegralBlockDiagonal.integralMatrix_blockDiagonal a2 b2 _ _
      · rw [conj_val]
        refine bd_low a b hk₁ hk₂ _ _ fun hz => ?_
        refine shuf_lt_shuf_of_mem_iff (card_cA a b i) hl ?_
        rw [cS_mem, cS_mem]; exact hz.symm
    · refine Prod.ext (Units.ext (Matrix.ext fun r c => ?_)) (Units.ext (Matrix.ext fun r c => ?_))
      · rw [(hp _).1 r c]; exact WeightedShifting.IntegralBlockDiagonal.blockDiag_apply_castAdd_castAdd _ _ r c
      · rw [(hp _).2 r c]; exact WeightedShifting.IntegralBlockDiagonal.blockDiag_apply_natAdd_natAdd _ _ r c

end EchelonCellOrder
end UnitaryCusps
end
end
section
open scoped Matrix
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace UnitaryCusps.Face

theorem locGeo : LocGeo := by
  intro F _ _ v a b p hp
  refine ⟨EchelonCellOrder.cellCount a b, EchelonCellOrder.cA a b, EchelonCellOrder.cW a b, EchelonCellOrder.cellCount_le a b, fun i => ⟨EchelonCellOrder.card_cA a b i,
    EchelonCellOrder.cS a b i, fun x y => rfl, EchelonCellOrder.cS_mem a b i, fun x y h e => EchelonCellOrder.shuf_lt_shuf_of_mem_iff (EchelonCellOrder.card_cA a b i) h e⟩,
    ⟨fun g => EchelonCellOrder.cover a b g, fun i i' h hh => EchelonCellOrder.cell_disj a b i i' h.1 h.2 hh⟩,
    fun i => EchelonCellOrder.lev_eq a b p hp i, fun i k u hu _ norms_le_uniformBound => EchelonCellOrder.grow a b i k u hu norms_le_uniformBound⟩

end UnitaryCusps.Face
end
end
section
open scoped Matrix Classical
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps
namespace LeviBlockHecke
section alg
variable {S G H : Type} [CommRing S] [Group G] [Group H]
theorem mapIdeal (f : G →* H) (K : Subgroup G) (K' : Subgroup H) (hK : ∀ k ∈ K, f k ∈ K')
    {x : MonoidAlgebra S G} (hx : x ∈ (Level.triv S K).ideal) :
    MonoidAlgebra.mapDomain f x ∈ (Level.triv S K').ideal := by
  have e : ∀ y : MonoidAlgebra S G, MonoidAlgebra.mapDomain f y = MonoidAlgebra.mapDomainRingHom S f y := fun y => rfl
  rw [e]
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, rfl⟩ := hy
    rw [map_sub, ← e, ← e, MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single, map_one]
    have : ((Level.triv S K).χ k).val = 1 := rfl
    rw [this]
    exact WeightedShifting.LocalCosetSum.single_sub_single_mem_trivialLevel_ideal K' (by rw [inv_one, one_mul]; exact hK _ k.2)
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul c y _ hy => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hy
theorem inl_inr_comm (x : MonoidAlgebra S G) (y : MonoidAlgebra S H) :
    MonoidAlgebra.mapDomain (MonoidHom.inl G H) x * MonoidAlgebra.mapDomain (MonoidHom.inr G H) y =
      MonoidAlgebra.mapDomain (MonoidHom.inr G H) y * MonoidAlgebra.mapDomain (MonoidHom.inl G H) x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => rw [MonoidAlgebra.mapDomain_add, add_mul, mul_add, hp, hq]
  | single g c =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => rw [MonoidAlgebra.mapDomain_add, mul_add, add_mul, hp, hq]
    | single h d =>
      rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.single_mul_single, mul_comm c d]
      congr 1
      exact Prod.ext (by simp) (by simp)
theorem prod_mem {K₁ : Subgroup G} {K₂ : Subgroup H} {x x' : MonoidAlgebra S G} {y y' : MonoidAlgebra S H}
    (hx : x - x' ∈ (Level.triv S K₁).ideal) (hy : y - y' ∈ (Level.triv S K₂).ideal) :
    MonoidAlgebra.mapDomain (MonoidHom.inl G H) x * MonoidAlgebra.mapDomain (MonoidHom.inr G H) y -
      MonoidAlgebra.mapDomain (MonoidHom.inl G H) x' * MonoidAlgebra.mapDomain (MonoidHom.inr G H) y' ∈
      (Level.triv S (K₁.prod K₂)).ideal := by
  have h1 := mapIdeal (MonoidHom.inl G H) K₁ (K₁.prod K₂) (fun k hk => Subgroup.mem_prod.2 ⟨hk, one_mem _⟩) hx
  have h2 := mapIdeal (MonoidHom.inr G H) K₂ (K₁.prod K₂) (fun k hk => Subgroup.mem_prod.2 ⟨one_mem _, hk⟩) hy
  have e1 : MonoidAlgebra.mapDomain (MonoidHom.inl G H) (x - x') =
      MonoidAlgebra.mapDomain (MonoidHom.inl G H) x - MonoidAlgebra.mapDomain (MonoidHom.inl G H) x' :=
    map_sub (MonoidAlgebra.mapDomainRingHom S (MonoidHom.inl G H)) x x'
  have e2 : MonoidAlgebra.mapDomain (MonoidHom.inr G H) (y - y') =
      MonoidAlgebra.mapDomain (MonoidHom.inr G H) y - MonoidAlgebra.mapDomain (MonoidHom.inr G H) y' :=
    map_sub (MonoidAlgebra.mapDomainRingHom S (MonoidHom.inr G H)) y y'
  have e : MonoidAlgebra.mapDomain (MonoidHom.inl G H) x * MonoidAlgebra.mapDomain (MonoidHom.inr G H) y -
      MonoidAlgebra.mapDomain (MonoidHom.inl G H) x' * MonoidAlgebra.mapDomain (MonoidHom.inr G H) y' =
      MonoidAlgebra.mapDomain (MonoidHom.inr G H) y * MonoidAlgebra.mapDomain (MonoidHom.inl G H) (x - x') +
        MonoidAlgebra.mapDomain (MonoidHom.inl G H) x' * MonoidAlgebra.mapDomain (MonoidHom.inr G H) (y - y') := by
    rw [e1, e2, mul_sub, mul_sub, ← inl_inr_comm, ← inl_inr_comm]
    abel
  rw [e]
  exact add_mem (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2)
end alg
section proj
variable {F : Type} [Field F] [NumberField F] (v : Pl F) {a b : ℕ} (A : Finset (Fin (a + b)))
  {w : GL (Fin (a + b)) (Fv F v)} {σ : Equiv.Perm (Fin (a + b))}
theorem block_projection_identity (p : AutomorphicCohomology.parJ (Fv F v) (a + b) a →* GL (Fin a) (Fv F v) × GL (Fin b) (Fv F v)) (hp : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection a b p)
    (hw : ∀ x y, w.val x y = if x = σ y then 1 else 0) (hA : ∀ x, x ∈ A ↔ (σ x).val < a)
    (hm : ∀ x y, x < y → (x ∈ A ↔ y ∈ A) → σ x < σ y) (hc : A.card = a) {k : ℕ} (hk : k ≤ a + b)
    (X : Matrix (Fin (a + b)) (Fin (a + b)) (Fv F v)) :
    p (pe v A hw hA k X) = (uM (A.filter fun x => x.val < k).card (yOne σ X) * UnitaryTraceFormula.tk v a (A.filter fun x => x.val < k).card,
      uM (k - (A.filter fun x => x.val < k).card) (yTwo σ X) * UnitaryTraceFormula.tk v b (k - (A.filter fun x => x.val < k).card)) := by
  refine Prod.ext (Units.ext (Matrix.ext fun i j => ?_)) (Units.ext (Matrix.ext fun i j => ?_))
  · rw [(hp _).1 i j]
    show (conjMaskedUnipotentTorus v A k X w).val _ _ = _
    have si := mem_and_lt_iff_of_eq_castAdd A hA hm k (r := σ.symm (Fin.castAdd b i)) (i := i) (by simp)
    have sj := mem_and_lt_iff_of_eq_castAdd A hA hm k (r := σ.symm (Fin.castAdd b j)) (i := j) (by simp)
    have hb := blk_iff (k := k) si.2 sj.2
    have h1 : bOne A k (σ.symm (Fin.castAdd b i)) (σ.symm (Fin.castAdd b j)) ↔
        blk k (σ.symm (Fin.castAdd b i)) (σ.symm (Fin.castAdd b j)) := by
      unfold bOne; have := si.1; have := sj.1; tauto
    rw [conjMaskedUnipotentTorus, conj_val hw, Units.val_mul, Units.val_mul, uniformizerTorus_val_eq_diagonal, uniformizerTorus_val_eq_diagonal, Matrix.mul_diagonal, Matrix.mul_diagonal,
      maskedUnipotent_val, maskedUnipotent_val, Matrix.add_apply, Matrix.add_apply, Matrix.one_apply, Matrix.one_apply, mask_apply, mask_apply,
      mask_apply]
    simp only [sj.2, h1, hb, yOne]
    by_cases hij : i = j
    · subst hij; by_cases hbb : blk (A.filter fun x => x.val < k).card i i <;> simp [hbb]
    · by_cases hbb : blk (A.filter fun x => x.val < k).card i j <;> simp [hij, hbb]
  · rw [(hp _).2 i j]
    show (conjMaskedUnipotentTorus v A k X w).val _ _ = _
    have si := not_mem_and_lt_iff_of_eq_natAdd A hA hm hc hk (r := σ.symm (Fin.natAdd a i)) (i := i) (by simp)
    have sj := not_mem_and_lt_iff_of_eq_natAdd A hA hm hc hk (r := σ.symm (Fin.natAdd a j)) (i := j) (by simp)
    have hb := blk_iff (k := k) si.2 sj.2
    have h1 : bOne A k (σ.symm (Fin.natAdd a i)) (σ.symm (Fin.natAdd a j)) ↔
        blk k (σ.symm (Fin.natAdd a i)) (σ.symm (Fin.natAdd a j)) := by
      unfold bOne; have := si.1; have := sj.1; tauto
    rw [conjMaskedUnipotentTorus, conj_val hw, Units.val_mul, Units.val_mul, uniformizerTorus_val_eq_diagonal, uniformizerTorus_val_eq_diagonal, Matrix.mul_diagonal, Matrix.mul_diagonal,
      maskedUnipotent_val, maskedUnipotent_val, Matrix.add_apply, Matrix.add_apply, Matrix.one_apply, Matrix.one_apply, mask_apply, mask_apply,
      mask_apply]
    simp only [sj.2, h1, hb, yTwo]
    by_cases hij : i = j
    · subst hij; by_cases hbb : blk (k - (A.filter fun x => x.val < k).card) i i <;> simp [hbb]
    · by_cases hbb : blk (k - (A.filter fun x => x.val < k).card) i j <;> simp [hij, hbb]
theorem card_filter_isBlockPairMixed (hc : A.card = a) {k : ℕ} (hk : k ≤ a + b) :
    (Finset.univ.filter fun q : Fin (a + b) × Fin (a + b) => isBlockPairMixed A k q.1 q.2).card =
      (A.filter fun x => x.val < k).card * (b - (k - (A.filter fun x => x.val < k).card)) := by
  have e : (Finset.univ.filter fun q : Fin (a + b) × Fin (a + b) => isBlockPairMixed A k q.1 q.2) =
      (A.filter fun x => x.val < k) ×ˢ (Aᶜ.filter fun x => ¬ x.val < k) := by
    ext ⟨r, s⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter, Finset.mem_filter, Finset.mem_compl]
    simp only [Finset.mem_univ, true_and, isBlockPairMixed, blk, not_lt]
    tauto
  rw [e, Finset.card_product]
  congr 1
  have h1 := cardLow (A := A) hk
  have h2 := Finset.card_filter_add_card_filter_not (s := Aᶜ) (fun x : Fin (a + b) => x.val < k)
  have h3 : Aᶜ.card = b := by rw [Finset.card_compl, Fintype.card_fin, hc]; omega
  omega
theorem count_main (p : AutomorphicCohomology.parJ (Fv F v) (a + b) a →* GL (Fin a) (Fv F v) × GL (Fin b) (Fv F v))
    (hp : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection a b p) (hw : ∀ x y, w.val x y = if x = σ y then 1 else 0) (hA : ∀ x, x ∈ A ↔ (σ x).val < a)
    (hm : ∀ x y, x < y → (x ∈ A ↔ y ∈ A) → σ x < σ y) (hc : A.card = a) {k : ℕ} (hk : k ≤ a + b)
    (ρ : Finset (Fv F v)) (S : Type) [CommRing S] :
    MonoidAlgebra.mapDomain p (∑ X ∈ fill ρ (bOne A k), MonoidAlgebra.single (pe v A hw hA k X) (1 : S)) =
      (ρ.card ^ ((A.filter fun x => x.val < k).card * (b - (k - (A.filter fun x => x.val < k).card)))) •
        ∑ Z₁ ∈ fill ρ (blk (A.filter fun x => x.val < k).card),
          ∑ Z₂ ∈ fill ρ (blk (k - (A.filter fun x => x.val < k).card)),
            MonoidAlgebra.single (uM (A.filter fun x => x.val < k).card Z₁ * UnitaryTraceFormula.tk v a (A.filter fun x => x.val < k).card,
              uM (k - (A.filter fun x => x.val < k).card) Z₂ * UnitaryTraceFormula.tk v b (k - (A.filter fun x => x.val < k).card)) (1 : S) := by
  have hsplit : ∀ r s, bOne A k r s ↔ isBlockPairSameSide A k r s ∨ isBlockPairMixed A k r s := fun r s => by unfold bOne isBlockPairSameSide isBlockPairMixed; tauto
  have hdisj : ∀ r s, isBlockPairSameSide A k r s → ¬ isBlockPairMixed A k r s := fun r s => by unfold isBlockPairSameSide isBlockPairMixed; tauto
  have hy : ∀ X₁, ∀ X₂ ∈ fill ρ (isBlockPairMixed A k), yOne σ (X₁ + X₂) = yOne σ X₁ ∧ yTwo σ (X₁ + X₂) = yTwo σ X₁ := by
    intro X₁ X₂ h₂
    refine ⟨funext fun i => funext fun j => ?_, funext fun i => funext fun j => ?_⟩
    · simp only [yOne, Matrix.add_apply]
      have sj := mem_and_lt_iff_of_eq_castAdd A hA hm k (r := σ.symm (Fin.castAdd b j)) (i := j) (by simp)
      rw [(mem_fill.1 h₂ _ _).2 (fun q => q.2.2 sj.1), add_zero]
    · simp only [yTwo, Matrix.add_apply]
      have si := not_mem_and_lt_iff_of_eq_natAdd A hA hm hc hk (r := σ.symm (Fin.natAdd a i)) (i := i) (by simp)
      rw [(mem_fill.1 h₂ _ _).2 (fun q => si.1 q.2.1), add_zero]
  rw [WeightedShifting.LocalCosetSum.mapSumS]
  simp_rw [block_projection_identity v A p hp hw hA hm hc hk]
  rw [sum_split ρ (bOne A k) (isBlockPairSameSide A k) (isBlockPairMixed A k) hsplit hdisj]
  rw [Finset.sum_congr rfl fun X₁ _ => Finset.sum_congr rfl fun X₂ h₂ => by rw [(hy X₁ X₂ h₂).1, (hy X₁ X₂ h₂).2]]
  simp_rw [Finset.sum_const, card_fill, card_filter_isBlockPairMixed A hc hk]
  rw [← Finset.smul_sum]
  congr 1
  exact sum_blocks A hA hm hc hk ρ (fun Z₁ Z₂ => MonoidAlgebra.single (uM (A.filter fun x => x.val < k).card Z₁ *
    UnitaryTraceFormula.tk v a (A.filter fun x => x.val < k).card, uM (k - (A.filter fun x => x.val < k).card) Z₂ *
    UnitaryTraceFormula.tk v b (k - (A.filter fun x => x.val < k).card)) (1 : S))
end proj
end LeviBlockHecke
end UnitaryCusps
end
end
section
open scoped Matrix Classical
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level)
open UnitaryCusps.Face (LocGeo LocCos IwahoriCellAction iwahoriDoubleCosetOperator)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps
namespace LeviBlockHecke
section reps
variable {F : Type} [Field F] [NumberField F] (v : Pl F)
theorem exists_residue_representatives_with_zero : ∃ ρ : Finset (Fv F v), (∀ x ∈ ρ, ‖x‖ ≤ 1) ∧ (∀ x : Fv F v, ‖x‖ ≤ 1 → ∃! y, y ∈ ρ ∧ ‖x - y‖ < 1) ∧
    (0 : Fv F v) ∈ ρ ∧ (∀ y ∈ ρ, y ≠ 0 → ‖y‖ = 1) ∧ ρ.card = Ideal.absNorm v.asIdeal := by
  obtain ⟨R, hc, h1, h2, h3⟩ := SymplecticTransfer.exists_reps v
  have p1 : ∀ x ∈ insert 0 (R.filter fun r => 1 ≤ ‖r‖), ‖x‖ ≤ 1 := fun x hx => by
    rcases Finset.mem_insert.1 hx with rfl | hx
    · simp
    · exact h1 _ (Finset.mem_filter.1 hx).1
  have p0 : (0 : Fv F v) ∈ insert 0 (R.filter fun r => 1 ≤ ‖r‖) := Finset.mem_insert_self _ _
  have p2 : ∀ y ∈ insert 0 (R.filter fun r => 1 ≤ ‖r‖), y ≠ 0 → ‖y‖ = 1 := fun y hy hy0 => by
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact absurd rfl hy0
    · exact le_antisymm (h1 _ (Finset.mem_filter.1 hy).1) (Finset.mem_filter.1 hy).2
  have ex : ∀ x : Fv F v, ‖x‖ ≤ 1 → ∃ y ∈ insert 0 (R.filter fun r => 1 ≤ ‖r‖), ‖x - y‖ < 1 := by
    intro x hx
    obtain ⟨r, hr, hxr⟩ := h3 x hx
    by_cases h : 1 ≤ ‖r‖
    · exact ⟨r, Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hr, h⟩), hxr⟩
    · refine ⟨0, p0, ?_⟩
      have := SymplecticTransfer.norm_add_lt_of_lt_local hxr (not_le.1 h)
      rwa [sub_add_cancel, ← sub_zero x] at this
  have uq : ∀ x y y', y ∈ insert 0 (R.filter fun r => 1 ≤ ‖r‖) → y' ∈ insert 0 (R.filter fun r => 1 ≤ ‖r‖) →
      ‖x - y‖ < 1 → ‖x - y'‖ < 1 → y = y' := by
    intro x y y' hy hy' h h'
    have hyy : ‖y - y'‖ < 1 := by
      have := GT.Loc.sub_lt h' h
      rwa [sub_sub_sub_cancel_left] at this
    rcases Finset.mem_insert.1 hy with rfl | hy <;> rcases Finset.mem_insert.1 hy' with rfl | hy'
    · rfl
    · rw [zero_sub, norm_neg] at hyy; exact absurd (Finset.mem_filter.1 hy').2 (not_le.2 hyy)
    · rw [sub_zero] at hyy; exact absurd (Finset.mem_filter.1 hy).2 (not_le.2 hyy)
    · exact h2 _ (Finset.mem_filter.1 hy).1 _ (Finset.mem_filter.1 hy').1 hyy
  refine ⟨insert 0 (R.filter fun r => 1 ≤ ‖r‖), p1, fun x hx => ?_, p0, p2, ?_⟩
  · obtain ⟨y, hy, hxy⟩ := ex x hx
    exact ⟨y, ⟨hy, hxy⟩, fun y' h' => uq x y' y h'.1 hy h'.2 hxy⟩
  · have := GT.Loc.reps_card (ι := ↥(insert 0 (R.filter fun r => 1 ≤ ‖r‖))) (b := Subtype.val)
      ⟨fun i => p1 _ i.2, fun x hx => by
        obtain ⟨y, hy, hxy⟩ := ex x hx
        exact ⟨⟨y, hy⟩, hxy, fun i hi => Subtype.ext (uq x i y i.2 hy hi hxy)⟩⟩
    rwa [Fintype.card_coe] at this
end reps
end LeviBlockHecke
open LeviBlockHecke in
theorem iwahoriCellAction_of (hG : LocGeo) (hC : LocCos) : IwahoriCellAction := by
  intro F _ _ v a b p hp
  obtain ⟨m, A, w, hm, hAw, hcells, hlev, haft⟩ := hG F v a b p hp
  refine ⟨m, A, w, hm, hAw, hcells, hlev, fun S _ i k hk => ?_⟩
  obtain ⟨σ, hw, hA, hmo⟩ := (hAw i).2
  have hc := (hAw i).1
  obtain ⟨ρ, hρ, hρu, hρ0, hρ1, hρc⟩ := exists_residue_representatives_with_zero v
  have hU : ∀ (N k' : ℕ), k' ≤ N → iwahoriDoubleCosetOperator v S N k' - ∑ u ∈ (fill ρ (blk k')).image (uM k'),
      MonoidAlgebra.single (u * UnitaryTraceFormula.tk v N k') (1 : S) ∈ (Level.triv S (AutomorphicRepresentationsGL.Iw v N)).ideal :=
    fun N k' hk' => hC F v S N k' ρ _ hk' hρ hρu (memU ρ k')
  refine ⟨_, upto_cell v (A i) w i hw hA k (haft i k) ρ hρ hρ0 hρ1 S (hU _ _ hk), ?_⟩
  rw [count_main v (A i) p hp hw hA hmo hc hk ρ S, hρc, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  have k1 : ((A i).filter fun x => x.val < k).card ≤ a := by
    have := Finset.card_filter_le (A i) (fun x : Fin (a + b) => x.val < k); omega
  have k2 : k - ((A i).filter fun x => x.val < k).card ≤ b := by
    have h1 := cardLow (A := A i) hk
    have h2 : ((A i)ᶜ.filter fun x => x.val < k).card ≤ b := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_compl, Fintype.card_fin, hc]; omega
    omega
  have hpm := prod_mem (hU a _ k1) (hU b _ k2)
  have e : MonoidAlgebra.mapDomain (MonoidHom.inl _ _) (∑ u ∈ (fill ρ (blk ((A i).filter fun x => x.val < k).card)).image
        (uM ((A i).filter fun x => x.val < k).card),
        MonoidAlgebra.single (u * UnitaryTraceFormula.tk v a ((A i).filter fun x => x.val < k).card) (1 : S)) *
      MonoidAlgebra.mapDomain (MonoidHom.inr _ _) (∑ u ∈ (fill ρ (blk (k - ((A i).filter fun x => x.val < k).card))).image
        (uM (k - ((A i).filter fun x => x.val < k).card)),
        MonoidAlgebra.single (u * UnitaryTraceFormula.tk v b (k - ((A i).filter fun x => x.val < k).card)) (1 : S)) =
      ∑ Z₁ ∈ fill ρ (blk ((A i).filter fun x => x.val < k).card),
        ∑ Z₂ ∈ fill ρ (blk (k - ((A i).filter fun x => x.val < k).card)),
          MonoidAlgebra.single (uM ((A i).filter fun x => x.val < k).card Z₁ * UnitaryTraceFormula.tk v a ((A i).filter fun x => x.val < k).card,
            uM (k - ((A i).filter fun x => x.val < k).card) Z₂ *
              UnitaryTraceFormula.tk v b (k - ((A i).filter fun x => x.val < k).card)) (1 : S) := by
    rw [sum_image_maskedUnipotent, sum_image_maskedUnipotent, WeightedShifting.LocalCosetSum.mapSumS, WeightedShifting.LocalCosetSum.mapSumS, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun Z₁ _ => Finset.sum_congr rfl fun Z₂ _ => ?_
    rw [MonoidAlgebra.single_mul_single, mul_one]
    congr 1
    exact Prod.ext (by simp) (by simp)
  rw [e] at hpm
  have := WeightedShifting.LocalCosetSum.smul_mem_trivialLevel_ideal _ ((Ideal.absNorm v.asIdeal ^ (((A i).filter fun x => x.val < k).card *
    (b - (k - ((A i).filter fun x => x.val < k).card))) : ℕ) : S) hpm
  rw [Nat.cast_smul_eq_nsmul, smul_sub] at this
  rw [← neg_sub, ← smul_sub]
  exact neg_mem (by rwa [smul_sub])
end UnitaryCusps
end
end
section
open scoped NumberField Matrix
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryLift (cP)
open ArithmeticGroupCohomology (Level GLa prodGL localComponentGL localToAdelicGL)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryCusps.Face
namespace IwahoriLeviSubgroup
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]
theorem iwahori_le_integralGL₁₀ (w : Pl F) (n : ℕ) : AutomorphicRepresentationsGL.Iw w n ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin n) :=
  (Subgroup.closure_le _).2 fun _ hg => hg.1
theorem mem_iwahori_level_iff {n : ℕ} {S : Finset (Pl F)} {v : Pl F} {g : GLa F n} :
    g ∈ (iwahoriPairLevel p n S v).K ↔ ∀ w, w ∉ S → localComponentGL w g ∈ iwahoriAtConjugatePair v n w := by
  show g ∈ prodGL _ ↔ _
  simp only [prodGL, Subgroup.mem_iInf, Subgroup.mem_comap]
  refine ⟨fun h w hw => by simpa [hw] using h w, fun h w => ?_⟩
  by_cases hw : w ∈ S
  · simp [hw]
  · simpa [hw] using h w hw
theorem gl_ext {n : ℕ} {g h : GLa F n} (H : ∀ u, localComponentGL u g = localComponentGL u h) : g = h :=
  Units.ext (Matrix.ext fun i j => AutomorphicRepresentationsGL.ext_ev fun u => congrArg (fun x : GL (Fin n) (Fv F u) => x.val i j) (H u))
theorem cmp_self {n : ℕ} (w : Pl F) (g : GL (Fin n) (Fv F w)) : localComponentGL w (localToAdelicGL w g) = g := WeightedShifting.LocalParabolicEmbedding.cmp_loc_self w g
theorem cmp_ne {n : ℕ} {u w : Pl F} (h : u ≠ w) (g : GL (Fin n) (Fv F w)) : localComponentGL u (localToAdelicGL w g) = 1 :=
  WeightedShifting.LocalParabolicEmbedding.cmp_loc_ne h g
theorem loc_comm {n : ℕ} {u w : Pl F} (h : u ≠ w) (x : GL (Fin n) (Fv F u)) (y : GL (Fin n) (Fv F w)) :
    localToAdelicGL u x * localToAdelicGL w y = localToAdelicGL w y * localToAdelicGL u x := by
  refine gl_ext fun t => ?_
  simp only [map_mul]
  by_cases hu : t = u
  · subst hu; rw [cmp_self, cmp_ne h]; simp
  · by_cases hw : t = w
    · subst hw; rw [cmp_self, cmp_ne hu]; simp
    · rw [cmp_ne hu, cmp_ne hw]
theorem jIw_v {n : ℕ} (v : Pl F) : iwahoriAtConjugatePair v n v = AutomorphicRepresentationsGL.Iw v n := by simp [iwahoriAtConjugatePair]
theorem jIw_c {n : ℕ} (v : Pl F) : iwahoriAtConjugatePair v n (cP v) = AutomorphicRepresentationsGL.Iw (cP v) n := by simp [iwahoriAtConjugatePair]
theorem jIw_o {n : ℕ} {v w : Pl F} (h1 : w ≠ v) (h2 : w ≠ cP v) : iwahoriAtConjugatePair v n w = SymplecticTransfer.IntegralGLSubgroup w (Fin n) := by simp [iwahoriAtConjugatePair, h1, h2]
theorem locGL_mem_iwahori_level {n : ℕ} {S : Finset (Pl F)} {v w : Pl F} {k : GL (Fin n) (Fv F w)} (hk : k ∈ iwahoriAtConjugatePair v n w) :
    localToAdelicGL w k ∈ (iwahoriPairLevel p n S v).K := by
  rw [mem_iwahori_level_iff]
  intro u hu
  by_cases h : u = w
  · subst h; rw [cmp_self]; exact hk
  · rw [cmp_ne h]; exact one_mem _
section cells
variable {a b : ℕ}
def wG (v : Pl F) {m₁ m₂ : ℕ} (w₁ : Fin m₁ → GL (Fin (a + b)) (Fv F v)) (w₂ : Fin m₂ → GL (Fin (a + b)) (Fv F (cP v)))
    (e : Fin (m₁ * m₂)) : GLa F (a + b) :=
  localToAdelicGL v (w₁ (finProdFinEquiv.symm e).1) * localToAdelicGL (cP v) (w₂ (finProdFinEquiv.symm e).2)
theorem cellsG (S : Finset (Pl F)) (v : Pl F) (hvS : v ∉ S) (hcS : cP v ∉ S) (hc : cP v ≠ v) {m₁ m₂ : ℕ}
    (w₁ : Fin m₁ → GL (Fin (a + b)) (Fv F v)) (w₂ : Fin m₂ → GL (Fin (a + b)) (Fv F (cP v)))
    (h₁ : Cells (AutomorphicCohomology.parJ (Fv F v) (a + b) a).subtype (AutomorphicRepresentationsGL.Iw v (a + b)) w₁)
    (h₂ : Cells (AutomorphicCohomology.parJ (Fv F (cP v)) (a + b) a).subtype (AutomorphicRepresentationsGL.Iw (cP v) (a + b)) w₂) :
    Cells (AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a).subtype (iwahoriPairLevel p (a + b) S v).K (wG v w₁ w₂) := by
  constructor
  · intro g
    obtain ⟨h, hh⟩ := WeightedShifting.GlobalIwasawaProof.globalIwasawaDecomposition_holds F p a b S g
    obtain ⟨i, hv, hiv⟩ := h₁.cov (localComponentGL v ((h.1)⁻¹ * g))
    obtain ⟨i', hw', hic⟩ := h₂.cov (localComponentGL (cP v) ((h.1)⁻¹ * g))
    refine ⟨finProdFinEquiv (i, i'), h * WeightedShifting.LocalParabolicEmbedding.localParabolicToAdelic v hv * WeightedShifting.LocalParabolicEmbedding.localParabolicToAdelic (cP v) hw', ?_⟩
    simp only [wG, Equiv.symm_apply_apply]
    have e : ((AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a).subtype (h * WeightedShifting.LocalParabolicEmbedding.localParabolicToAdelic v hv * WeightedShifting.LocalParabolicEmbedding.localParabolicToAdelic (cP v) hw') *
        (localToAdelicGL v (w₁ i) * localToAdelicGL (cP v) (w₂ i')))⁻¹ * g = (localToAdelicGL (cP v) (w₂ i'))⁻¹ * (localToAdelicGL v (w₁ i))⁻¹ *
        (localToAdelicGL (cP v) hw'.1)⁻¹ * (localToAdelicGL v hv.1)⁻¹ * ((h.1)⁻¹ * g) := by
      show ((h.1 * localToAdelicGL v hv.1 * localToAdelicGL (cP v) hw'.1) * (localToAdelicGL v (w₁ i) * localToAdelicGL (cP v) (w₂ i')))⁻¹ * g = _
      group
    rw [e, mem_iwahori_level_iff]
    intro w hw
    simp only [map_mul, map_inv]
    by_cases h1 : w = v
    · subst h1
      rw [cmp_self, cmp_self, cmp_ne hc.symm, cmp_ne hc.symm, jIw_v]
      simpa [mul_inv_rev, mul_assoc] using hiv
    · by_cases h2 : w = cP v
      · subst h2
        rw [cmp_self, cmp_self, cmp_ne hc, cmp_ne hc, jIw_c]
        simpa [mul_inv_rev, mul_assoc] using hic
      · rw [cmp_ne h1, cmp_ne h1, cmp_ne h2, cmp_ne h2, jIw_o h1 h2]
        simpa using WeightedShifting.BlockDiagonalLevel.mem_sphericalLevel_iff.1 hh w hw
  · intro e e' h hmem
    have hv := mem_iwahori_level_iff.1 hmem v hvS
    have hw := mem_iwahori_level_iff.1 hmem (cP v) hcS
    rw [jIw_v] at hv
    rw [jIw_c] at hw
    simp only [wG, map_mul, map_inv, mul_inv_rev, cmp_self, cmp_ne hc.symm, cmp_ne hc, inv_one, one_mul, mul_one] at hv hw
    have k1 : (localComponentGL v (h : GLa F (a + b)) * w₁ (finProdFinEquiv.symm e).1)⁻¹ * w₁ (finProdFinEquiv.symm e').1 ∈
        AutomorphicRepresentationsGL.Iw v (a + b) := by simpa [mul_inv_rev, mul_assoc] using hv
    have k2 : (localComponentGL (cP v) (h : GLa F (a + b)) * w₂ (finProdFinEquiv.symm e).2)⁻¹ * w₂ (finProdFinEquiv.symm e').2 ∈
        AutomorphicRepresentationsGL.Iw (cP v) (a + b) := by simpa [mul_inv_rev, mul_assoc] using hw
    have i1 := h₁.dis _ _ (WeightedShifting.BlockDiagonalLevel.locP v h) k1
    have i2 := h₂.dis _ _ (WeightedShifting.BlockDiagonalLevel.locP (cP v) h) k2
    exact finProdFinEquiv.symm.injective (Prod.ext i1 i2)
end cells
section levw
variable {a b : ℕ}
theorem mem_conjugated_level_iff {P G : Type} [Group P] [Group G] (j : P →* G) (K : Subgroup G) (g : G) (h : P) :
    h ∈ cellLevel₂ j K g ↔ g⁻¹ * j h * g ∈ K := by
  simp [cellLevel₂]
def bdP {R : Type} [CommRing R] (x : GL (Fin a) R) (y : GL (Fin b) R) : AutomorphicCohomology.parJ R (a + b) a :=
  ⟨WeightedShifting.BlockDiagonalLevel.blockDiagGL x y, WeightedShifting.BlockDiagonalLevel.blockDiagGL_mem_parabolic x y⟩
theorem levi_proj_blockDiagonal {R : Type} [CommRing R] (q : AutomorphicCohomology.parJ R (a + b) a →* GL (Fin a) R × GL (Fin b) R) (hq : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection a b q)
    (x : GL (Fin a) R) (y : GL (Fin b) R) : q (bdP x y) = (x, y) :=
  Prod.ext (Units.ext (Matrix.ext fun i j => by rw [(hq _).1]; exact WeightedShifting.BlockDiagonalLevel.blockDiag_castAdd_castAdd₂ _ _ i j))
    (Units.ext (Matrix.ext fun i j => by rw [(hq _).2]; exact WeightedShifting.BlockDiagonalLevel.blockDiag_natAdd_natAdd₂ _ _ i j))
theorem pj_localParabolicToAdelic_eq_one (w : Pl F) (pj : AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a →* GLa F a × GLa F b) (hpj : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection a b pj)
    (pw : AutomorphicCohomology.parJ (Fv F w) (a + b) a →* GL (Fin a) (Fv F w) × GL (Fin b) (Fv F w)) (hpw : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection a b pw)
    (x : AutomorphicCohomology.parJ (Fv F w) (a + b) a) (hx : pw x = 1) : pj (WeightedShifting.LocalParabolicEmbedding.localParabolicToAdelic w x) = 1 := by
  have := DFunLike.congr_fun (WeightedShifting.LocalParabolicEmbedding.comp_localParabolicToAdelic_eq w pj hpj pw hpw) x
  simp only [MonoidHom.comp_apply] at this
  rw [this, hx, map_one]
theorem map_levi_proj_conjugated_iwahori_level (S : Finset (Pl F)) (v : Pl F) (hvS : v ∉ S) (hcS : cP v ∉ S) (hc : cP v ≠ v) {m₁ m₂ : ℕ}
    (w₁ : Fin m₁ → GL (Fin (a + b)) (Fv F v)) (w₂ : Fin m₂ → GL (Fin (a + b)) (Fv F (cP v)))
    (pv : AutomorphicCohomology.parJ (Fv F v) (a + b) a →* GL (Fin a) (Fv F v) × GL (Fin b) (Fv F v)) (hpv : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection a b pv)
    (pc : AutomorphicCohomology.parJ (Fv F (cP v)) (a + b) a →* GL (Fin a) (Fv F (cP v)) × GL (Fin b) (Fv F (cP v)))
    (hpc : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection a b pc)
    (l₁ : ∀ i, (cellLevel₂ (AutomorphicCohomology.parJ (Fv F v) (a + b) a).subtype (AutomorphicRepresentationsGL.Iw v (a + b)) (w₁ i)).map pv = (AutomorphicRepresentationsGL.Iw v a).prod (AutomorphicRepresentationsGL.Iw v b))
    (l₂ : ∀ i, (cellLevel₂ (AutomorphicCohomology.parJ (Fv F (cP v)) (a + b) a).subtype (AutomorphicRepresentationsGL.Iw (cP v) (a + b)) (w₂ i)).map pc =
      (AutomorphicRepresentationsGL.Iw (cP v) a).prod (AutomorphicRepresentationsGL.Iw (cP v) b))
    (pj : AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a →* GLa F a × GLa F b) (hpj : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection a b pj) (e : Fin (m₁ * m₂)) :
    (cellLevel₂ (AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a).subtype (iwahoriPairLevel p (a + b) S v).K (wG v w₁ w₂ e)).map pj =
      (iwahoriPairLevel p a S v).K.prod (iwahoriPairLevel p b S v).K := by
  obtain ⟨⟨i, i'⟩, rfl⟩ := finProdFinEquiv.surjective e
  apply le_antisymm
  · rintro _ ⟨h, hh, rfl⟩
    rw [SetLike.mem_coe, mem_conjugated_level_iff] at hh
    have loc : ∀ w, w ∉ S → (localComponentGL w (pj h).1, localComponentGL w (pj h).2) ∈ (iwahoriAtConjugatePair v a w).prod (iwahoriAtConjugatePair v b w) := by
      intro w hw
      have hm := mem_iwahori_level_iff.1 hh w hw
      simp only [wG, Equiv.symm_apply_apply, map_mul, map_inv] at hm
      obtain ⟨pw, hpw⟩ := AutomorphicCohomology.RationalParabolicEmbedding.lvProj (Fv F w) a b
      by_cases h1 : w = v
      · subst h1
        rw [cmp_self, cmp_ne hc.symm, jIw_v] at hm
        rw [jIw_v, jIw_v, ← WeightedShifting.BlockDiagonalLevel.leviProjection_localParabolic _ pj hpj pv hpv h, ← l₁ i]
        exact ⟨WeightedShifting.BlockDiagonalLevel.locP _ h, by rw [SetLike.mem_coe, mem_conjugated_level_iff]; simp only [mul_assoc, mul_one, one_mul] at hm ⊢; exact hm, rfl⟩
      · by_cases h2 : w = cP v
        · subst h2
          rw [cmp_self, cmp_ne hc, jIw_c] at hm
          rw [jIw_c, jIw_c, ← WeightedShifting.BlockDiagonalLevel.leviProjection_localParabolic _ pj hpj pc hpc h, ← l₂ i']
          exact ⟨WeightedShifting.BlockDiagonalLevel.locP _ h, by rw [SetLike.mem_coe, mem_conjugated_level_iff]; simp only [mul_assoc, mul_one, one_mul] at hm ⊢; exact hm, rfl⟩
        · rw [cmp_ne h1, cmp_ne h2, jIw_o h1 h2] at hm
          simp only [mul_one, inv_one, one_mul] at hm
          rw [jIw_o h1 h2, jIw_o h1 h2, ← WeightedShifting.BlockDiagonalLevel.leviProjection_localParabolic w pj hpj pw hpw h, ← (WeightedShifting.locIw_holds F w a b pw hpw).2]
          exact ⟨WeightedShifting.BlockDiagonalLevel.locP w h, hm, rfl⟩
    exact ⟨mem_iwahori_level_iff.2 fun w hw => (loc w hw).1, mem_iwahori_level_iff.2 fun w hw => (loc w hw).2⟩
  · rintro ⟨k₁, k₂⟩ ⟨h₁', h₂'⟩
    obtain ⟨hv, hvm, hvp⟩ : (localComponentGL v k₁, localComponentGL v k₂) ∈
        (cellLevel₂ (AutomorphicCohomology.parJ (Fv F v) (a + b) a).subtype (AutomorphicRepresentationsGL.Iw v (a + b)) (w₁ i)).map pv := by
      rw [l₁ i]
      exact ⟨by simpa [jIw_v] using mem_iwahori_level_iff.1 h₁' v hvS, by simpa [jIw_v] using mem_iwahori_level_iff.1 h₂' v hvS⟩
    obtain ⟨hw, hwm, hwp⟩ : (localComponentGL (cP v) k₁, localComponentGL (cP v) k₂) ∈
        (cellLevel₂ (AutomorphicCohomology.parJ (Fv F (cP v)) (a + b) a).subtype (AutomorphicRepresentationsGL.Iw (cP v) (a + b)) (w₂ i')).map pc := by
      rw [l₂ i']
      exact ⟨by simpa [jIw_c] using mem_iwahori_level_iff.1 h₁' (cP v) hcS, by simpa [jIw_c] using mem_iwahori_level_iff.1 h₂' (cP v) hcS⟩
    rw [SetLike.mem_coe, mem_conjugated_level_iff] at hvm hwm
    refine ⟨bdP k₁ k₂ * WeightedShifting.LocalParabolicEmbedding.localParabolicToAdelic v ((bdP (localComponentGL v k₁) (localComponentGL v k₂))⁻¹ * hv) *
      WeightedShifting.LocalParabolicEmbedding.localParabolicToAdelic (cP v) ((bdP (localComponentGL (cP v) k₁) (localComponentGL (cP v) k₂))⁻¹ * hw), ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_conjugated_level_iff, mem_iwahori_level_iff]
      intro w hw'
      show localComponentGL w ((wG v w₁ w₂ (finProdFinEquiv (i, i')))⁻¹ * (WeightedShifting.BlockDiagonalLevel.blockDiagGL k₁ k₂ *
        localToAdelicGL v ((WeightedShifting.BlockDiagonalLevel.blockDiagGL (localComponentGL v k₁) (localComponentGL v k₂))⁻¹ * hv.1) *
        localToAdelicGL (cP v) ((WeightedShifting.BlockDiagonalLevel.blockDiagGL (localComponentGL (cP v) k₁) (localComponentGL (cP v) k₂))⁻¹ * hw.1)) * wG v w₁ w₂ (finProdFinEquiv (i, i'))) ∈ _
      simp only [wG, Equiv.symm_apply_apply, map_mul, map_inv, WeightedShifting.BlockDiagonalLevel.cmp_bd]
      by_cases h1 : w = v
      · subst h1
        simp only [cmp_self, cmp_ne hc.symm, jIw_v, inv_one, mul_one, mul_assoc, mul_inv_cancel_left]
        simpa [mul_assoc] using hvm
      · by_cases h2 : w = cP v
        · subst h2
          simp only [cmp_self, cmp_ne hc, jIw_c, inv_one, one_mul, mul_one, mul_assoc, mul_inv_cancel_left]
          simpa [mul_assoc] using hwm
        · simp only [cmp_ne h1, cmp_ne h2, jIw_o h1 h2, mul_one, inv_one, one_mul]
          rw [WeightedShifting.BlockDiagonalLevel.bd_split]
          exact mul_mem (WeightedShifting.BlockDiagonalLevel.blockDiagLeft_mem_integralGL w (by simpa [jIw_o h1 h2] using mem_iwahori_level_iff.1 h₁' w hw'))
            (WeightedShifting.BlockDiagonalLevel.blockDiagRight_mem_integralGL w (by simpa [jIw_o h1 h2] using mem_iwahori_level_iff.1 h₂' w hw'))
    · have t1 := pj_localParabolicToAdelic_eq_one v pj hpj pv hpv ((bdP (localComponentGL v k₁) (localComponentGL v k₂))⁻¹ * hv)
        (by rw [map_mul, map_inv, levi_proj_blockDiagonal pv hpv, hvp, inv_mul_cancel])
      have t2 := pj_localParabolicToAdelic_eq_one (cP v) pj hpj pc hpc ((bdP (localComponentGL (cP v) k₁) (localComponentGL (cP v) k₂))⁻¹ * hw)
        (by rw [map_mul, map_inv, levi_proj_blockDiagonal pc hpc, hwp, inv_mul_cancel])
      rw [map_mul, map_mul, t1, t2, levi_proj_blockDiagonal pj hpj, mul_one, mul_one]
end levw
end IwahoriLeviSubgroup
end UnitaryCusps.Face
end
end
section
open scoped NumberField Matrix
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryLift (cP)
open ArithmeticGroupCohomology (Level GLa prodGL localComponentGL localToAdelicGL)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryCusps.Face
namespace IwahoriLeviSubgroup
section alg
variable {R H G : Type} [CommRing R] [Group H] [Group G]
theorem mapDomain_mul_single_mem_ideal (f : H →* G) (K' : Subgroup H) (K : Subgroup G) (g : G) (hK : ∀ k ∈ K', g⁻¹ * f k * g ∈ K)
    {z : MonoidAlgebra R H} (hz : z ∈ (Level.triv R K').ideal) :
    MonoidAlgebra.mapDomain f z * MonoidAlgebra.single g 1 ∈ (Level.triv R K).ideal := by
  show MonoidAlgebra.mapDomainAlgHom R R f z * _ ∈ _
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    have := WeightedShifting.ParabolicSatakeGenerator.single_sub_single_mem_triv_ideal₂ (R := R) K (g := f k.1 * g) (g' := g) (by rw [← mul_assoc]; exact hK _ k.2)
    convert this using 1
    rw [map_sub, sub_mul]
    simp [Level.triv, MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_mul_single]
    rfl
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, add_mul]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, map_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ hx
theorem single_comm (f : H →* G) (y : G) (hy : ∀ g, y * f g = f g * y) (z : MonoidAlgebra R H) :
    MonoidAlgebra.single y (1 : R) * MonoidAlgebra.mapDomain f z = MonoidAlgebra.mapDomain f z * MonoidAlgebra.single y 1 := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x z hx hz => rw [MonoidAlgebra.mapDomain_add, mul_add, add_mul, hx, hz]
  | single g c => rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, hy,
      one_mul, mul_one]
theorem map_mul_single (f : H → G) (y : G) (z : MonoidAlgebra R H) :
    MonoidAlgebra.mapDomain f z * MonoidAlgebra.single y (1 : R) = MonoidAlgebra.mapDomain (fun g => f g * y) z := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x z hx hz => rw [MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add, add_mul, hx, hz]
  | single g c => rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_mul_single, mul_one]
theorem supp_map (f : H → G) (z : MonoidAlgebra R H) {g : G} (hg : g ∈ (MonoidAlgebra.mapDomain f z).coeff.support) :
    ∃ h ∈ z.coeff.support, f h = g := by
  classical
  have := Finsupp.mapDomain_support hg
  simpa using this
end alg
theorem lex_lt {m₁ m₂ : ℕ} {i i₀ : Fin m₁} (i' : Fin m₂) (h : i < i₀) :
    finProdFinEquiv (i, i') < finProdFinEquiv (i₀, i') := by
  rw [Fin.lt_def, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]
  have h2 : m₂ * (i : ℕ) < m₂ * (i₀ : ℕ) := (Nat.mul_lt_mul_left (by have := i'.isLt; omega)).2 h
  dsimp only
  omega
section step
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {a b : ℕ}
theorem wG_mul_locGL_comm (v u : Pl F) (hu : u ≠ v) (hu' : u ≠ cP v) {m₁ m₂ : ℕ} (w₁ : Fin m₁ → GL (Fin (a + b)) (Fv F v))
    (w₂ : Fin m₂ → GL (Fin (a + b)) (Fv F (cP v))) (e : Fin (m₁ * m₂)) (g : GL (Fin (a + b)) (Fv F u)) :
    wG v w₁ w₂ e * localToAdelicGL u g = localToAdelicGL u g * wG v w₁ w₂ e := by
  simp only [wG]
  rw [mul_assoc, loc_comm hu'.symm, ← mul_assoc, loc_comm hu.symm, mul_assoc]
theorem uStep (S : Finset (Pl F)) (v : Pl F) (hc : cP v ≠ v) {m₁ m₂ : ℕ} (w₁ : Fin m₁ → GL (Fin (a + b)) (Fv F v))
    (w₂ : Fin m₂ → GL (Fin (a + b)) (Fv F (cP v))) (e : Fin (m₁ * m₂))
    (D : MonoidAlgebra (Ol p) (GL (Fin (a + b)) (Fv F v))) (X : MonoidAlgebra (Ol p) (GLa F (a + b)))
    (hX : X - MonoidAlgebra.mapDomain (localToAdelicGL v) D ∈ (iwahoriPairLevel p (a + b) S v).ideal)
    (o : MonoidAlgebra (Ol p) (AutomorphicCohomology.parJ (Fv F v) (a + b) a))
    (ho : Upto (AutomorphicCohomology.parJ (Fv F v) (a + b) a).subtype (AutomorphicRepresentationsGL.Iw v (a + b)) w₁ (finProdFinEquiv.symm e).1 D o) :
    Upto (AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a).subtype (iwahoriPairLevel p (a + b) S v).K (wG v w₁ w₂) e X
      (MonoidAlgebra.mapDomain (WeightedShifting.LocalParabolicEmbedding.localParabolicToAdelic v) o) := by
  obtain ⟨r, hr, hm⟩ := ho
  obtain ⟨⟨i, i'⟩, rfl⟩ := finProdFinEquiv.surjective e
  simp only [Equiv.symm_apply_apply] at hr hm
  have hcomm : ∀ g, localToAdelicGL (cP v) (w₂ i') * localToAdelicGL v g = localToAdelicGL v g * localToAdelicGL (cP v) (w₂ i') :=
    fun g => (loc_comm hc.symm _ _).symm
  have hwg : wG v w₁ w₂ (finProdFinEquiv (i, i')) = localToAdelicGL v (w₁ i) * localToAdelicGL (cP v) (w₂ i') := by
    simp only [wG, Equiv.symm_apply_apply]
  refine ⟨MonoidAlgebra.mapDomain (fun g => localToAdelicGL v g * localToAdelicGL (cP v) (w₂ i')) r, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := supp_map _ r hg
    obtain ⟨i₀, hi, h, hh⟩ := hr g0 hg0
    refine ⟨finProdFinEquiv (i₀, i'), lex_lt i' hi, WeightedShifting.LocalParabolicEmbedding.localParabolicToAdelic v h, ?_⟩
    simp only [wG, Equiv.symm_apply_apply]
    have E : ((AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a).subtype (WeightedShifting.LocalParabolicEmbedding.localParabolicToAdelic v h) * (localToAdelicGL v (w₁ i₀) * localToAdelicGL (cP v) (w₂ i')))⁻¹ *
        (localToAdelicGL v g0 * localToAdelicGL (cP v) (w₂ i')) = localToAdelicGL v ((h.1 * w₁ i₀)⁻¹ * g0) := by
      show (localToAdelicGL v h.1 * (localToAdelicGL v (w₁ i₀) * localToAdelicGL (cP v) (w₂ i')))⁻¹ * (localToAdelicGL v g0 * localToAdelicGL (cP v) (w₂ i')) = _
      calc _ = (localToAdelicGL (cP v) (w₂ i'))⁻¹ * (localToAdelicGL v ((h.1 * w₁ i₀)⁻¹ * g0) * localToAdelicGL (cP v) (w₂ i')) := by
            simp only [map_mul, map_inv]; group
        _ = _ := by rw [← hcomm]; group
    rw [E]
    exact locGL_mem_iwahori_level (by rw [jIw_v]; exact hh)
  · have e1 : MonoidAlgebra.mapDomain (localToAdelicGL v) (MonoidAlgebra.single (w₁ i) 1 * D) *
        MonoidAlgebra.single (localToAdelicGL (cP v) (w₂ i')) 1 =
        MonoidAlgebra.single (wG v w₁ w₂ (finProdFinEquiv (i, i'))) 1 * MonoidAlgebra.mapDomain (localToAdelicGL v) D := by
      show MonoidAlgebra.mapDomainAlgHom (Ol p) (Ol p) (localToAdelicGL v) _ * _ = _
      rw [map_mul, mul_assoc]
      show MonoidAlgebra.mapDomain (localToAdelicGL v) (MonoidAlgebra.single (w₁ i) 1) *
        (MonoidAlgebra.mapDomain (localToAdelicGL v) D * MonoidAlgebra.single (localToAdelicGL (cP v) (w₂ i')) 1) = _
      rw [← single_comm _ _ hcomm, ← mul_assoc, MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_mul_single, one_mul, hwg]
    have e2 : MonoidAlgebra.mapDomain (localToAdelicGL v) (MonoidAlgebra.mapDomain (AutomorphicCohomology.parJ (Fv F v) (a + b) a).subtype o *
        MonoidAlgebra.single (w₁ i) 1) * MonoidAlgebra.single (localToAdelicGL (cP v) (w₂ i')) 1 =
        MonoidAlgebra.mapDomain (AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a).subtype (MonoidAlgebra.mapDomain (WeightedShifting.LocalParabolicEmbedding.localParabolicToAdelic v) o) *
          MonoidAlgebra.single (wG v w₁ w₂ (finProdFinEquiv (i, i'))) 1 := by
      show MonoidAlgebra.mapDomainAlgHom (Ol p) (Ol p) (localToAdelicGL v) _ * _ = _
      rw [map_mul, mul_assoc]
      show MonoidAlgebra.mapDomain (localToAdelicGL v) (MonoidAlgebra.mapDomain (AutomorphicCohomology.parJ (Fv F v) (a + b) a).subtype o) *
        (MonoidAlgebra.mapDomain (localToAdelicGL v) (MonoidAlgebra.single (w₁ i) 1) * MonoidAlgebra.single (localToAdelicGL (cP v) (w₂ i')) 1) = _
      rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_mul_single, one_mul, ← WeightedShifting.ParabolicSatakeGenerator.mapDomain_monoidHom_comp_apply, ← WeightedShifting.ParabolicSatakeGenerator.mapDomain_monoidHom_comp_apply,
        WeightedShifting.LocalParabolicEmbedding.sub_localParabolicToAdelic, hwg]
    have e3 := map_mul_single (R := Ol p) (localToAdelicGL v) (localToAdelicGL (cP v) (w₂ i')) r
    have E : MonoidAlgebra.single (wG v w₁ w₂ (finProdFinEquiv (i, i'))) 1 * X -
        MonoidAlgebra.mapDomain (AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a).subtype (MonoidAlgebra.mapDomain (WeightedShifting.LocalParabolicEmbedding.localParabolicToAdelic v) o) *
          MonoidAlgebra.single (wG v w₁ w₂ (finProdFinEquiv (i, i'))) 1 -
        MonoidAlgebra.mapDomain (fun g => localToAdelicGL v g * localToAdelicGL (cP v) (w₂ i')) r =
        MonoidAlgebra.single (wG v w₁ w₂ (finProdFinEquiv (i, i'))) 1 * (X - MonoidAlgebra.mapDomain (localToAdelicGL v) D) +
        MonoidAlgebra.mapDomain (localToAdelicGL v) (MonoidAlgebra.single (w₁ i) 1 * D -
          MonoidAlgebra.mapDomain (AutomorphicCohomology.parJ (Fv F v) (a + b) a).subtype o * MonoidAlgebra.single (w₁ i) 1 - r) *
          MonoidAlgebra.single (localToAdelicGL (cP v) (w₂ i')) 1 := by
      have hs : ∀ x y : MonoidAlgebra (Ol p) (GL (Fin (a + b)) (Fv F v)),
          MonoidAlgebra.mapDomain (localToAdelicGL v) (x - y) = MonoidAlgebra.mapDomain (localToAdelicGL v) x - MonoidAlgebra.mapDomain (localToAdelicGL v) y :=
        fun x y => map_sub (MonoidAlgebra.mapDomainAlgHom (Ol p) (Ol p) (localToAdelicGL v)) x y
      rw [hs, hs, sub_mul, sub_mul, e1, e2, e3, mul_sub]
      abel
    rw [E]
    refine add_mem (Ideal.mul_mem_left _ _ hX) (mapDomain_mul_single_mem_ideal (localToAdelicGL v) _ _ _ (fun k hk => ?_) hm)
    rw [mul_assoc, ← hcomm, ← mul_assoc, inv_mul_cancel, one_mul]
    exact locGL_mem_iwahori_level (by rw [jIw_v]; exact hk)
theorem sStep (S : Finset (Pl F)) (v u : Pl F) (huS : u ∉ S) (hu : u ≠ v) (hu' : u ≠ cP v) {m₁ m₂ : ℕ}
    (w₁ : Fin m₁ → GL (Fin (a + b)) (Fv F v)) (w₂ : Fin m₂ → GL (Fin (a + b)) (Fv F (cP v))) (e : Fin (m₁ * m₂))
    (D : MonoidAlgebra (Ol p) (GL (Fin (a + b)) (Fv F u))) (X : MonoidAlgebra (Ol p) (GLa F (a + b)))
    (hX : X - MonoidAlgebra.mapDomain (localToAdelicGL u) D ∈ (iwahoriPairLevel p (a + b) S v).ideal)
    (o : MonoidAlgebra (Ol p) (AutomorphicCohomology.parJ (Fv F u) (a + b) a))
    (ho : D - MonoidAlgebra.mapDomain (AutomorphicCohomology.parJ (Fv F u) (a + b) a).subtype o ∈ (Level.triv (Ol p) (SymplecticTransfer.IntegralGLSubgroup u (Fin (a + b)))).ideal) :
    Upto (AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a).subtype (iwahoriPairLevel p (a + b) S v).K (wG v w₁ w₂) e X
      (MonoidAlgebra.mapDomain (WeightedShifting.LocalParabolicEmbedding.localParabolicToAdelic u) o) := by
  have hcomm := wG_mul_locGL_comm v u hu hu' w₁ w₂ e
  refine ⟨0, fun g hg => by simp at hg, ?_⟩
  have e2 : MonoidAlgebra.mapDomain (AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a).subtype (MonoidAlgebra.mapDomain (WeightedShifting.LocalParabolicEmbedding.localParabolicToAdelic u) o) =
      MonoidAlgebra.mapDomain (localToAdelicGL u) (MonoidAlgebra.mapDomain (AutomorphicCohomology.parJ (Fv F u) (a + b) a).subtype o) := by
    rw [← WeightedShifting.ParabolicSatakeGenerator.mapDomain_monoidHom_comp_apply, ← WeightedShifting.ParabolicSatakeGenerator.mapDomain_monoidHom_comp_apply, WeightedShifting.LocalParabolicEmbedding.sub_localParabolicToAdelic]
  have E : MonoidAlgebra.single (wG v w₁ w₂ e) 1 * X -
      MonoidAlgebra.mapDomain (AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a).subtype (MonoidAlgebra.mapDomain (WeightedShifting.LocalParabolicEmbedding.localParabolicToAdelic u) o) *
        MonoidAlgebra.single (wG v w₁ w₂ e) 1 - 0 =
      MonoidAlgebra.single (wG v w₁ w₂ e) 1 * (X - MonoidAlgebra.mapDomain (localToAdelicGL u) D) +
      MonoidAlgebra.mapDomain (localToAdelicGL u) (D - MonoidAlgebra.mapDomain (AutomorphicCohomology.parJ (Fv F u) (a + b) a).subtype o) *
        MonoidAlgebra.single (wG v w₁ w₂ e) 1 := by
    have hs : MonoidAlgebra.mapDomain (localToAdelicGL u) (D - MonoidAlgebra.mapDomain (AutomorphicCohomology.parJ (Fv F u) (a + b) a).subtype o) =
        MonoidAlgebra.mapDomain (localToAdelicGL u) D - MonoidAlgebra.mapDomain (localToAdelicGL u)
          (MonoidAlgebra.mapDomain (AutomorphicCohomology.parJ (Fv F u) (a + b) a).subtype o) :=
      map_sub (MonoidAlgebra.mapDomainAlgHom (Ol p) (Ol p) (localToAdelicGL u)) _ _
    rw [hs, e2, sub_mul, mul_sub, single_comm _ _ hcomm]
    abel
  rw [E]
  refine add_mem (Ideal.mul_mem_left _ _ hX) (mapDomain_mul_single_mem_ideal (localToAdelicGL u) _ _ _ (fun k hk => ?_) ho)
  rw [mul_assoc, ← hcomm, ← mul_assoc, inv_mul_cancel, one_mul]
  exact locGL_mem_iwahori_level (by rw [jIw_o hu hu']; exact hk)
end step
end IwahoriLeviSubgroup
end UnitaryCusps.Face
end
end
section
open scoped NumberField Matrix
open NumberField Matrix MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa prodGL localComponentGL localToAdelicGL dbl)
open WeightedShifting (IxG LeviHeckeRing tv qu parabolicSatake)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryCusps.Face
namespace IwahoriLeviSubgroup
section gl
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {a b : ℕ} {S : Finset (Pl F)}
variable {K₁ : Subgroup (GLa F a)} {K₂ : Subgroup (GLa F b)} (B : (Level.triv (Ol p) (K₁.prod K₂)).Act (LeviHeckeRing p a b S))
theorem rAG (hK₁ : ∀ w, w ∉ S → ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin a), localToAdelicGL w k ∈ K₁) (hl : ∀ x : IxG a S, B.op (X (Sum.inl x)) - MonoidAlgebra.mapDomain (MonoidHom.inl _ _) (dbl (Ol p) (localToAdelicGL x.1.1)
    (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin a)) (if x.2.2 then UnitaryTraceFormula.tk x.1.1 a x.2.1 else (UnitaryTraceFormula.tk x.1.1 a x.2.1)⁻¹)) ∈
      (Level.triv (Ol p) (K₁.prod K₂)).ideal)
    (w : Pl F) (hwS : w ∉ S) (hwc : UnitaryLift.cP w ≠ w) (β : Bool) (i : ℕ) (hi : i ≤ a) :
    B.op (rename Sum.inl (tv p a S w i β)) - MonoidAlgebra.mapDomain (MonoidHom.inl _ (GLa F b))
      (dbl (Ol p) (localToAdelicGL w) (SymplecticTransfer.IntegralGLSubgroup w (Fin a)) (WeightedShifting.SatakeGeneratorStatements.dT w a i β)) ∈
      (Level.triv (Ol p) (K₁.prod K₂)).ideal := by
  by_cases h0 : i = 0
  · subst h0
    rw [tv, if_pos rfl, map_one, WeightedShifting.LocalParabolicEmbedding.map_dbl, WeightedShifting.ParabolicSatakeGenerator.satakeGenerator_zero]
    have := sub_mem (WeightedShifting.ParabolicSatakeGenerator.act_one B) (WeightedShifting.ParabolicSatakeGenerator.dbl_one ((MonoidHom.inl _ (GLa F b)).comp (localToAdelicGL w)) (SymplecticTransfer.IntegralGLSubgroup w (Fin a))
      (K₁.prod K₂) (fun k hk => Subgroup.mem_prod.2 ⟨hK₁ w hwS k hk, one_mem _⟩) (one_mem _))
    simpa using this
  · have hc : w ∉ S ∧ UnitaryLift.cP w ≠ w ∧ i ≤ a := ⟨hwS, hwc, hi⟩
    rw [tv, if_neg h0, dif_pos hc, rename_X]
    exact hl (⟨w, hwS, hwc⟩, ⟨i, by omega⟩, β)
theorem rBG (hK₂ : ∀ w, w ∉ S → ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin b), localToAdelicGL w k ∈ K₂) (hr : ∀ x : IxG b S, B.op (X (Sum.inr x)) - MonoidAlgebra.mapDomain (MonoidHom.inr _ _) (dbl (Ol p) (localToAdelicGL x.1.1)
    (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin b)) (if x.2.2 then UnitaryTraceFormula.tk x.1.1 b x.2.1 else (UnitaryTraceFormula.tk x.1.1 b x.2.1)⁻¹)) ∈
      (Level.triv (Ol p) (K₁.prod K₂)).ideal)
    (w : Pl F) (hwS : w ∉ S) (hwc : UnitaryLift.cP w ≠ w) (β : Bool) (i : ℕ) (hi : i ≤ b) :
    B.op (rename Sum.inr (tv p b S w i β)) - MonoidAlgebra.mapDomain (MonoidHom.inr (GLa F a) _)
      (dbl (Ol p) (localToAdelicGL w) (SymplecticTransfer.IntegralGLSubgroup w (Fin b)) (WeightedShifting.SatakeGeneratorStatements.dT w b i β)) ∈
      (Level.triv (Ol p) (K₁.prod K₂)).ideal := by
  by_cases h0 : i = 0
  · subst h0
    rw [tv, if_pos rfl, map_one, WeightedShifting.LocalParabolicEmbedding.map_dbl, WeightedShifting.ParabolicSatakeGenerator.satakeGenerator_zero]
    have := sub_mem (WeightedShifting.ParabolicSatakeGenerator.act_one B) (WeightedShifting.ParabolicSatakeGenerator.dbl_one ((MonoidHom.inr (GLa F a) _).comp (localToAdelicGL w)) (SymplecticTransfer.IntegralGLSubgroup w (Fin b))
      (K₁.prod K₂) (fun k hk => Subgroup.mem_prod.2 ⟨one_mem _, hK₂ w hwS k hk⟩) (one_mem _))
    simpa using this
  · have hc : w ∉ S ∧ UnitaryLift.cP w ≠ w ∧ i ≤ b := ⟨hwS, hwc, hi⟩
    rw [tv, if_neg h0, dif_pos hc, rename_X]
    exact hr (⟨w, hwS, hwc⟩, ⟨i, by omega⟩, β)
theorem satSumG (hK₁ : ∀ w, w ∉ S → ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin a), localToAdelicGL w k ∈ K₁)
    (hK₂ : ∀ w, w ∉ S → ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin b), localToAdelicGL w k ∈ K₂) (hl : ∀ x : IxG a S, B.op (X (Sum.inl x)) - MonoidAlgebra.mapDomain (MonoidHom.inl _ _) (dbl (Ol p) (localToAdelicGL x.1.1)
    (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin a)) (if x.2.2 then UnitaryTraceFormula.tk x.1.1 a x.2.1 else (UnitaryTraceFormula.tk x.1.1 a x.2.1)⁻¹)) ∈
      (Level.triv (Ol p) (K₁.prod K₂)).ideal)
    (hr : ∀ x : IxG b S, B.op (X (Sum.inr x)) - MonoidAlgebra.mapDomain (MonoidHom.inr _ _) (dbl (Ol p) (localToAdelicGL x.1.1)
    (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin b)) (if x.2.2 then UnitaryTraceFormula.tk x.1.1 b x.2.1 else (UnitaryTraceFormula.tk x.1.1 b x.2.1)⁻¹)) ∈
      (Level.triv (Ol p) (K₁.prod K₂)).ideal)
    (hS : UnitaryTraceFormula.ovP F p ⊆ S) (w : Pl F) (hwS : w ∉ S) (hwc : UnitaryLift.cP w ≠ w) (k : ℕ) (hk : k < a + b + 1) (β : Bool) :
    B.op (parabolicSatake p a b S (X (⟨w, hwS, hwc⟩, ⟨k, hk⟩, β))) -
      ∑ q ∈ (Finset.range (a + 1) ×ˢ Finset.range (b + 1)).filter (fun q => q.1 + q.2 = k),
        ((Ideal.absNorm w.asIdeal : Ol p) ^ (if β then q.1 * (b - q.2) else (a - q.1) * q.2)) •
          (MonoidAlgebra.mapDomain (MonoidHom.inl _ (GLa F b)) (dbl (Ol p) (localToAdelicGL w) (SymplecticTransfer.IntegralGLSubgroup w (Fin a)) (WeightedShifting.SatakeGeneratorStatements.dT w a q.1 β)) *
            MonoidAlgebra.mapDomain (MonoidHom.inr (GLa F a) _) (dbl (Ol p) (localToAdelicGL w) (SymplecticTransfer.IntegralGLSubgroup w (Fin b)) (WeightedShifting.SatakeGeneratorStatements.dT w b q.2 β))) ∈
      (Level.triv (Ol p) (K₁.prod K₂)).ideal := by
  have hq : ((qu p w : (Ol p)ˣ) : Ol p) = ((Ideal.absNorm w.asIdeal : ℕ) : Ol p) := WeightedShifting.ResidueCardCoefficient.val_normUnit_eq_absNorm w (fun h => hwS (hS h))
  rw [parabolicSatake, aeval_X, Finset.sum_filter, Finset.sum_product]
  refine WeightedShifting.ParabolicSatakeGenerator.act_sum B _ _ _ fun i hi => WeightedShifting.ParabolicSatakeGenerator.act_sum B _ _ _ fun j hj => ?_
  have hi' : i ≤ a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hj' : j ≤ b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  dsimp only
  by_cases hij : i + j = k
  · rw [if_pos hij, if_pos hij, hq, ← MvPolynomial.algebraMap_eq, mul_assoc]
    exact WeightedShifting.ParabolicSatakeGenerator.act_smul B _ (WeightedShifting.ParabolicSatakeGenerator.act_mul B (rAG B hK₁ hl w hwS hwc β i hi') (rBG B hK₂ hr w hwS hwc β j hj'))
  · rw [if_neg hij, if_neg hij, sub_zero]; exact WeightedShifting.ParabolicSatakeGenerator.act_zero B
end gl
section lev
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {a b : ℕ}
theorem card_lt (c : Finset (Fin (a + b))) (hc : c.card = a) (k : ℕ) (hk : k ≤ a + b) :
    (c.filter fun x => x.val < k).card ≤ a ∧ k - (c.filter fun x => x.val < k).card ≤ b := by
  refine ⟨(Finset.card_filter_le c _).trans hc.le, ?_⟩
  have hs : (Finset.univ.filter fun x : Fin (a + b) => x.val < k).card = k := by
    rw [Fin.card_filter_val_lt]; omega
  have hsub : (Finset.univ.filter fun x : Fin (a + b) => x.val < k) ⊆ (c.filter fun x => x.val < k) ∪ cᶜ := by
    intro x hx
    by_cases h : x ∈ c
    · simp_all
    · simp_all
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (c.filter fun x => x.val < k) cᶜ
  have h3 : cᶜ.card = a + b - a := by rw [Finset.card_compl, Fintype.card_fin, hc]
  omega
theorem locGL_mem_levI_of_integral (S : Finset (Pl F)) (v : Pl F) (n : ℕ) (w : Pl F) (hw : w ∉ sPlus S v) (k : GL (Fin n) (Fv F w))
    (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n)) : localToAdelicGL w k ∈ (iwahoriPairLevel p n S v).K := by
  simp only [sPlus, Finset.mem_insert, not_or] at hw
  exact locGL_mem_iwahori_level (by rw [jIw_o hw.1 hw.2.1]; exact hk)
theorem locGL_mem_iwahori_level_of_mem_iwahori (S : Finset (Pl F)) (v : Pl F) (n : ℕ) (k : GL (Fin n) (Fv F v))
    (hk : k ∈ AutomorphicRepresentationsGL.Iw v n) : localToAdelicGL v k ∈ (iwahoriPairLevel p n S v).K :=
  locGL_mem_iwahori_level (by rw [jIw_v]; exact hk)
theorem pj_localParabolicToAdelic_eq_mapDomain (w : Pl F) (pj : AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a →* GLa F a × GLa F b) (hpj : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection a b pj)
    (pw : AutomorphicCohomology.parJ (Fv F w) (a + b) a →* GL (Fin a) (Fv F w) × GL (Fin b) (Fv F w)) (hpw : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection a b pw)
    (o : MonoidAlgebra (Ol p) (AutomorphicCohomology.parJ (Fv F w) (a + b) a)) :
    MonoidAlgebra.mapDomain pj (MonoidAlgebra.mapDomain (WeightedShifting.LocalParabolicEmbedding.localParabolicToAdelic w) o) =
      MonoidAlgebra.mapDomainAlgHom (Ol p) (Ol p) ((localToAdelicGL w).prodMap (localToAdelicGL w)) (MonoidAlgebra.mapDomain pw o) := by
  show _ = MonoidAlgebra.mapDomain _ _
  rw [← WeightedShifting.ParabolicSatakeGenerator.mapDomain_monoidHom_comp_apply, ← WeightedShifting.ParabolicSatakeGenerator.mapDomain_monoidHom_comp_apply]
  exact congrArg (fun f => MonoidAlgebra.mapDomain f o) (congrArg DFunLike.coe (WeightedShifting.LocalParabolicEmbedding.comp_localParabolicToAdelic_eq w pj hpj pw hpw))
theorem clG {n m : ℕ} (w : Pl F) (K : Subgroup (GL (Fin n) (Fv F w))) (δ : GL (Fin n) (Fv F w)) :
    MonoidAlgebra.mapDomainAlgHom (Ol p) (Ol p) ((localToAdelicGL w).prodMap (localToAdelicGL w))
      (MonoidAlgebra.mapDomain (MonoidHom.inl _ (GL (Fin m) (Fv F w))) (dbl (Ol p) (MonoidHom.id _) K δ)) =
      MonoidAlgebra.mapDomain (MonoidHom.inl _ (GLa F m)) (dbl (Ol p) (localToAdelicGL w) K δ) := by
  show MonoidAlgebra.mapDomain _ _ = _
  rw [WeightedShifting.LocalParabolicEmbedding.map_dbl, WeightedShifting.LocalParabolicEmbedding.map_dbl, WeightedShifting.LocalParabolicEmbedding.map_dbl]
  congr 1
  exact MonoidHom.ext fun x => Prod.ext rfl (show localToAdelicGL w 1 = 1 from map_one _)
theorem crG {n m : ℕ} (w : Pl F) (K : Subgroup (GL (Fin n) (Fv F w))) (δ : GL (Fin n) (Fv F w)) :
    MonoidAlgebra.mapDomainAlgHom (Ol p) (Ol p) ((localToAdelicGL w).prodMap (localToAdelicGL w))
      (MonoidAlgebra.mapDomain (MonoidHom.inr (GL (Fin m) (Fv F w)) _) (dbl (Ol p) (MonoidHom.id _) K δ)) =
      MonoidAlgebra.mapDomain (MonoidHom.inr (GLa F m) _) (dbl (Ol p) (localToAdelicGL w) K δ) := by
  show MonoidAlgebra.mapDomain _ _ = _
  rw [WeightedShifting.LocalParabolicEmbedding.map_dbl, WeightedShifting.LocalParabolicEmbedding.map_dbl, WeightedShifting.LocalParabolicEmbedding.map_dbl]
  congr 1
  exact MonoidHom.ext fun x => Prod.ext (show localToAdelicGL w 1 = 1 from map_one _) rfl
end lev
end IwahoriLeviSubgroup
end UnitaryCusps.Face
end
end
section
open scoped NumberField Matrix
open NumberField Matrix MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryLift (cP)
open ArithmeticGroupCohomology (Level GLa prodGL localComponentGL localToAdelicGL dbl)
open WeightedShifting (IxG LeviHeckeRing tv qu parabolicSatake)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryCusps.Face
namespace IwahoriLeviSubgroup
section levi
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {a b : ℕ} (S : Finset (Pl F)) (v : Pl F)
  (B : (Level.triv (Ol p) ((iwahoriPairLevel p a S v).K.prod (iwahoriPairLevel p b S v).K)).Act (MvPolynomial (IxI a S v ⊕ IxI b S v) (Ol p)))
  (A₁ : (iwahoriPairLevel p a S v).Act (TIw p a S v)) (A₂ : (iwahoriPairLevel p b S v).Act (TIw p b S v))
theorem uB (hS : UnitaryTraceFormula.ovP F p ⊆ S) (hvS : v ∉ S) (hA₁ : IsIwahoriOperatorAction p A₁) (hA₂ : IsIwahoriOperatorAction p A₂)
    (hBl : ∀ t, B.op (rename Sum.inl t) - MonoidAlgebra.mapDomain (MonoidHom.inl _ _) (A₁.op t) ∈
      (Level.triv (Ol p) ((iwahoriPairLevel p a S v).K.prod (iwahoriPairLevel p b S v).K)).ideal)
    (hBr : ∀ t, B.op (rename Sum.inr t) - MonoidAlgebra.mapDomain (MonoidHom.inr _ _) (A₂.op t) ∈
      (Level.triv (Ol p) ((iwahoriPairLevel p a S v).K.prod (iwahoriPairLevel p b S v).K)).ideal)
    (pj : AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a →* GLa F a × GLa F b) (hpj : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection a b pj)
    (pv : AutomorphicCohomology.parJ (Fv F v) (a + b) a →* GL (Fin a) (Fv F v) × GL (Fin b) (Fv F v)) (hpv : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection a b pv)
    (c : Finset (Fin (a + b))) (hc : c.card = a) (k : Fin (a + b + 1))
    (o : MonoidAlgebra (Ol p) (AutomorphicCohomology.parJ (Fv F v) (a + b) a))
    (hB : MonoidAlgebra.mapDomain pv o - ((Ideal.absNorm v.asIdeal : Ol p) ^ ((c.filter fun x => x.val < k.val).card *
          (b - (k.val - (c.filter fun x => x.val < k.val).card)))) •
        (MonoidAlgebra.mapDomain (MonoidHom.inl _ _) (iwahoriDoubleCosetOperator v (Ol p) a (c.filter fun x => x.val < k.val).card) *
          MonoidAlgebra.mapDomain (MonoidHom.inr _ _) (iwahoriDoubleCosetOperator v (Ol p) b (k.val - (c.filter fun x => x.val < k.val).card))) ∈
        (Level.triv (Ol p) ((AutomorphicRepresentationsGL.Iw v a).prod (AutomorphicRepresentationsGL.Iw v b))).ideal) :
    B.op (satI p a b S v c (X (Sum.inr k))) - MonoidAlgebra.mapDomain pj (MonoidAlgebra.mapDomain (WeightedShifting.LocalParabolicEmbedding.localParabolicToAdelic v) o) ∈
      (Level.triv (Ol p) ((iwahoriPairLevel p a S v).K.prod (iwahoriPairLevel p b S v).K)).ideal := by
  obtain ⟨h1, h2⟩ := card_lt c hc k.val (by omega)
  have hq : ((qu p v : (Ol p)ˣ) : Ol p) = ((Ideal.absNorm v.asIdeal : ℕ) : Ol p) := WeightedShifting.ResidueCardCoefficient.val_normUnit_eq_absNorm v (fun h => hvS (hS h))
  have u1 : uVar p a S v (c.filter fun x => x.val < k.val).card = X (Sum.inr ⟨_, Nat.lt_succ_of_le h1⟩) := by
    rw [uVar, dif_pos (Nat.lt_succ_of_le h1)]
  have u2 : uVar p b S v (k.val - (c.filter fun x => x.val < k.val).card) = X (Sum.inr ⟨_, Nat.lt_succ_of_le h2⟩) := by
    rw [uVar, dif_pos (Nat.lt_succ_of_le h2)]
  have rA' : B.op (rename Sum.inl (uVar p a S v (c.filter fun x => x.val < k.val).card)) -
      MonoidAlgebra.mapDomain (MonoidHom.inl _ (GLa F b)) (dbl (Ol p) (localToAdelicGL v) (AutomorphicRepresentationsGL.Iw v a)
        (UnitaryTraceFormula.tk v a (c.filter fun x => x.val < k.val).card)) ∈
      (Level.triv (Ol p) ((iwahoriPairLevel p a S v).K.prod (iwahoriPairLevel p b S v).K)).ideal := by
    have e1 := hBl (uVar p a S v (c.filter fun x => x.val < k.val).card)
    have e2 := WeightedShifting.ProductHeckeAlgebra.il_mem_prod_ideal (iwahoriPairLevel p a S v).K (iwahoriPairLevel p b S v).K (hA₁.2 ⟨_, Nat.lt_succ_of_le h1⟩)
    rw [u1] at e1 ⊢
    convert add_mem e1 e2 using 1
    rw [map_sub]; simp only [WeightedShifting.ProductHeckeAlgebra.monoidAlgebraInl_apply]; abel
  have rB' : B.op (rename Sum.inr (uVar p b S v (k.val - (c.filter fun x => x.val < k.val).card))) -
      MonoidAlgebra.mapDomain (MonoidHom.inr (GLa F a) _) (dbl (Ol p) (localToAdelicGL v) (AutomorphicRepresentationsGL.Iw v b)
        (UnitaryTraceFormula.tk v b (k.val - (c.filter fun x => x.val < k.val).card))) ∈
      (Level.triv (Ol p) ((iwahoriPairLevel p a S v).K.prod (iwahoriPairLevel p b S v).K)).ideal := by
    have e1 := hBr (uVar p b S v (k.val - (c.filter fun x => x.val < k.val).card))
    have e2 := WeightedShifting.ProductHeckeAlgebra.ir_mem_prod_ideal (iwahoriPairLevel p a S v).K (iwahoriPairLevel p b S v).K (hA₂.2 ⟨_, Nat.lt_succ_of_le h2⟩)
    rw [u2] at e1 ⊢
    convert add_mem e1 e2 using 1
    rw [map_sub]; simp only [WeightedShifting.ProductHeckeAlgebra.ir_eq_mapDomain_inr]; abel
  have hact := WeightedShifting.ParabolicSatakeGenerator.act_smul B (((Ideal.absNorm v.asIdeal : ℕ) : Ol p) ^ ((c.filter fun x => x.val < k.val).card *
    (b - (k.val - (c.filter fun x => x.val < k.val).card)))) (WeightedShifting.ParabolicSatakeGenerator.act_mul B rA' rB')
  have hsat : satI p a b S v c (X (Sum.inr k)) = algebraMap (Ol p) _ (((Ideal.absNorm v.asIdeal : ℕ) : Ol p) ^
      ((c.filter fun x => x.val < k.val).card * (b - (k.val - (c.filter fun x => x.val < k.val).card)))) *
      (rename Sum.inl (uVar p a S v (c.filter fun x => x.val < k.val).card) *
        rename Sum.inr (uVar p b S v (k.val - (c.filter fun x => x.val < k.val).card))) := by
    simp only [satI, aeval_X, Sum.elim_inr, hq]
    rw [MvPolynomial.algebraMap_eq, mul_assoc]
  have hm2 := WeightedShifting.LocalParabolicEmbedding.mapDomain_mem_trivialLevel_ideal (R := Ol p) ((localToAdelicGL v).prodMap (localToAdelicGL v)) _ ((iwahoriPairLevel p a S v).K.prod (iwahoriPairLevel p b S v).K)
    (fun k hk => Subgroup.mem_prod.2 ⟨locGL_mem_iwahori_level_of_mem_iwahori S v a _ (Subgroup.mem_prod.1 hk).1, locGL_mem_iwahori_level_of_mem_iwahori S v b _ (Subgroup.mem_prod.1 hk).2⟩) hB
  replace hm2 : MonoidAlgebra.mapDomainAlgHom (Ol p) (Ol p) ((localToAdelicGL v).prodMap (localToAdelicGL v)) _ ∈ _ := hm2
  simp only [iwahoriDoubleCosetOperator, map_sub, map_smul, map_mul, clG, crG] at hm2
  rw [hsat, pj_localParabolicToAdelic_eq_mapDomain v pj hpj pv hpv]
  have := sub_mem hact hm2
  convert this using 1
  abel
theorem sB (hS : UnitaryTraceFormula.ovP F p ⊆ S) (hA₁ : IsIwahoriOperatorAction p A₁) (hA₂ : IsIwahoriOperatorAction p A₂)
    (hBl : ∀ t, B.op (rename Sum.inl t) - MonoidAlgebra.mapDomain (MonoidHom.inl _ _) (A₁.op t) ∈
      (Level.triv (Ol p) ((iwahoriPairLevel p a S v).K.prod (iwahoriPairLevel p b S v).K)).ideal)
    (hBr : ∀ t, B.op (rename Sum.inr t) - MonoidAlgebra.mapDomain (MonoidHom.inr _ _) (A₂.op t) ∈
      (Level.triv (Ol p) ((iwahoriPairLevel p a S v).K.prod (iwahoriPairLevel p b S v).K)).ideal)
    (pj : AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a →* GLa F a × GLa F b) (hpj : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection a b pj) (c : Finset (Fin (a + b)))
    (u : Pl F) (hu1 : u ∉ sPlus S v) (hu2 : cP u ≠ u) (k : ℕ) (hk : k < a + b + 1) (β : Bool)
    (pu : AutomorphicCohomology.parJ (Fv F u) (a + b) a →* GL (Fin a) (Fv F u) × GL (Fin b) (Fv F u)) (hpu : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection a b pu)
    (o : MonoidAlgebra (Ol p) (AutomorphicCohomology.parJ (Fv F u) (a + b) a))
    (h2 : MonoidAlgebra.mapDomain pu o - ∑ q ∈ (Finset.range (a + 1) ×ˢ Finset.range (b + 1)).filter (fun q => q.1 + q.2 = k),
      ((Ideal.absNorm u.asIdeal : Ol p) ^ (if β then q.1 * (b - q.2) else (a - q.1) * q.2)) •
        (MonoidAlgebra.mapDomain (MonoidHom.inl _ _) (ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup u (Fin a)) (WeightedShifting.SatakeGeneratorStatements.dT u a q.1 β)) *
          MonoidAlgebra.mapDomain (MonoidHom.inr _ _) (ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup u (Fin b)) (WeightedShifting.SatakeGeneratorStatements.dT u b q.2 β))) ∈
      (Level.triv (Ol p) ((SymplecticTransfer.IntegralGLSubgroup u (Fin a)).prod (SymplecticTransfer.IntegralGLSubgroup u (Fin b)))).ideal) :
    B.op (satI p a b S v c (X (Sum.inl (⟨u, hu1, hu2⟩, ⟨k, hk⟩, β)))) -
      MonoidAlgebra.mapDomain pj (MonoidAlgebra.mapDomain (WeightedShifting.LocalParabolicEmbedding.localParabolicToAdelic u) o) ∈
      (Level.triv (Ol p) ((iwahoriPairLevel p a S v).K.prod (iwahoriPairLevel p b S v).K)).ideal := by
  let B' := WeightedShifting.AnnihilationModPrimePower.compAct B (rename (Sum.map Sum.inl Sum.inl) :
    LeviHeckeRing p a b (sPlus S v) →ₐ[Ol p] MvPolynomial (IxI a S v ⊕ IxI b S v) (Ol p))
  have hl' : ∀ x : IxG a (sPlus S v), B'.op (X (Sum.inl x)) - MonoidAlgebra.mapDomain (MonoidHom.inl _ _)
      (dbl (Ol p) (localToAdelicGL x.1.1) (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin a)) (if x.2.2 then UnitaryTraceFormula.tk x.1.1 a x.2.1 else (UnitaryTraceFormula.tk x.1.1 a x.2.1)⁻¹)) ∈
      (Level.triv (Ol p) ((iwahoriPairLevel p a S v).K.prod (iwahoriPairLevel p b S v).K)).ideal := by
    intro x
    show B.op (rename (Sum.map Sum.inl Sum.inl) (X (Sum.inl x))) - _ ∈ _
    rw [rename_X, Sum.map_inl, ← rename_X (R := Ol p) (Sum.inl : IxI a S v → IxI a S v ⊕ IxI b S v) (Sum.inl x)]
    have e1 := hBl (X (Sum.inl x))
    have e2 := WeightedShifting.ProductHeckeAlgebra.il_mem_prod_ideal (iwahoriPairLevel p a S v).K (iwahoriPairLevel p b S v).K (hA₁.1 x)
    convert add_mem e1 e2 using 1
    rw [map_sub]; simp only [WeightedShifting.ProductHeckeAlgebra.monoidAlgebraInl_apply]; abel
  have hr' : ∀ x : IxG b (sPlus S v), B'.op (X (Sum.inr x)) - MonoidAlgebra.mapDomain (MonoidHom.inr _ _)
      (dbl (Ol p) (localToAdelicGL x.1.1) (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin b)) (if x.2.2 then UnitaryTraceFormula.tk x.1.1 b x.2.1 else (UnitaryTraceFormula.tk x.1.1 b x.2.1)⁻¹)) ∈
      (Level.triv (Ol p) ((iwahoriPairLevel p a S v).K.prod (iwahoriPairLevel p b S v).K)).ideal := by
    intro x
    show B.op (rename (Sum.map Sum.inl Sum.inl) (X (Sum.inr x))) - _ ∈ _
    rw [rename_X, Sum.map_inr, ← rename_X (R := Ol p) (Sum.inr : IxI b S v → IxI a S v ⊕ IxI b S v) (Sum.inl x)]
    have e1 := hBr (X (Sum.inl x))
    have e2 := WeightedShifting.ProductHeckeAlgebra.ir_mem_prod_ideal (iwahoriPairLevel p a S v).K (iwahoriPairLevel p b S v).K (hA₂.1 x)
    convert add_mem e1 e2 using 1
    rw [map_sub]; simp only [WeightedShifting.ProductHeckeAlgebra.ir_eq_mapDomain_inr]; abel
  have hS' : UnitaryTraceFormula.ovP F p ⊆ sPlus S v := hS.trans fun w hw => by simp [sPlus, hw]
  have hs := satSumG B' (fun w hw k hk => locGL_mem_levI_of_integral S v a w hw k hk) (fun w hw k hk => locGL_mem_levI_of_integral S v b w hw k hk)
    hl' hr' hS' u hu1 hu2 k hk β
  have hm2 := WeightedShifting.LocalParabolicEmbedding.mapDomain_mem_trivialLevel_ideal (R := Ol p) ((localToAdelicGL u).prodMap (localToAdelicGL u)) _ ((iwahoriPairLevel p a S v).K.prod (iwahoriPairLevel p b S v).K)
    (fun k hk => Subgroup.mem_prod.2 ⟨locGL_mem_levI_of_integral S v a u hu1 _ (Subgroup.mem_prod.1 hk).1,
      locGL_mem_levI_of_integral S v b u hu1 _ (Subgroup.mem_prod.1 hk).2⟩) h2
  replace hm2 : MonoidAlgebra.mapDomainAlgHom (Ol p) (Ol p) ((localToAdelicGL u).prodMap (localToAdelicGL u)) _ ∈ _ := hm2
  rw [map_sub, map_sum] at hm2
  simp only [map_smul, map_mul, clG, crG] at hm2
  have hsat : satI p a b S v c (X (Sum.inl (⟨u, hu1, hu2⟩, ⟨k, hk⟩, β))) =
      rename (Sum.map Sum.inl Sum.inl) (parabolicSatake p a b (sPlus S v) (X (⟨u, hu1, hu2⟩, ⟨k, hk⟩, β))) := by
    rw [satI, aeval_X, Sum.elim_inl]
  rw [hsat, pj_localParabolicToAdelic_eq_mapDomain u pj hpj pu hpu]
  have hs2 : B.op (rename (Sum.map Sum.inl Sum.inl) (parabolicSatake p a b (sPlus S v) (X (⟨u, hu1, hu2⟩, ⟨k, hk⟩, β)))) - _ ∈ _ := hs
  have := sub_mem hs2 hm2
  convert this using 1
  abel
end levi
end IwahoriLeviSubgroup
end UnitaryCusps.Face
end
end
section
open scoped NumberField Matrix
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa localToAdelicGL)
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryCusps.Face
theorem satI_of_iwahoriCellAction (h : IwahoriCellAction) : SatakeIwahoriGlobalCells := by
  intro F _ _ p _ a b S v A B A₁ A₂ pj hS hvS hcS hc hpj hA hA₁ hA₂ hBl hBr
  obtain ⟨pv, hpv⟩ := AutomorphicCohomology.RationalParabolicEmbedding.lvProj (Fv F v) a b
  obtain ⟨pc, hpc⟩ := AutomorphicCohomology.RationalParabolicEmbedding.lvProj (Fv F (UnitaryLift.cP v)) a b
  obtain ⟨m₁, c₁, w₁, hm₁, hs₁, hc₁, hl₁, hu₁⟩ := h F v a b pv hpv
  obtain ⟨m₂, c₂, w₂, hm₂, hs₂, hc₂, hl₂, hu₂⟩ := h F (UnitaryLift.cP v) a b pc hpc
  refine ⟨m₁ * m₂, fun e => c₁ (finProdFinEquiv.symm e).1, IwahoriLeviSubgroup.wG v w₁ w₂, ?_, fun e => (hs₁ _).1,
    IwahoriLeviSubgroup.cellsG S v hvS hcS hc w₁ w₂ hc₁ hc₂, fun e => IwahoriLeviSubgroup.map_levi_proj_conjugated_iwahori_level S v hvS hcS hc w₁ w₂ pv hpv pc hpc hl₁ hl₂ pj hpj e, ?_⟩
  · calc m₁ * m₂ ≤ 2 ^ (a + b) * 2 ^ (a + b) := Nat.mul_le_mul hm₁ hm₂
      _ = 4 ^ (a + b) := by rw [← mul_pow]; norm_num
  · intro e x
    rcases x with ⟨⟨u, hu1, hu2⟩, ⟨k, hk⟩, β⟩ | k
    · have hL := WeightedShifting.LocalSatakeBlock.locSatB_of WeightedShifting.locSatN_holds (WeightedShifting.LocalSatakeInverseTerms.locSatInv_of WeightedShifting.locSatN_holds)
      obtain ⟨pu, hpu⟩ := AutomorphicCohomology.RationalParabolicEmbedding.lvProj (Fv F u) a b
      obtain ⟨o, h1, h2⟩ := hL F u (Ol p) a b k β pu hpu (by omega)
      have hu' := hu1
      simp only [sPlus, Finset.mem_insert, not_or] at hu'
      have hX : A.op (X (Sum.inl (⟨u, hu1, hu2⟩, ⟨k, hk⟩, β))) - MonoidAlgebra.mapDomain (localToAdelicGL u)
          (ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup u (Fin (a + b))) (WeightedShifting.SatakeGeneratorStatements.dT u (a + b) k β)) ∈
          (iwahoriPairLevel p (a + b) S v).ideal := by
        rw [WeightedShifting.LocalParabolicEmbedding.map_dbl, MonoidHom.comp_id]
        exact hA.1 (⟨u, hu1, hu2⟩, ⟨k, hk⟩, β)
      exact ⟨_, IwahoriLeviSubgroup.sStep S v u hu'.2.2 hu'.1 hu'.2.1 w₁ w₂ e _ _ hX o h1,
        IwahoriLeviSubgroup.sB S v B A₁ A₂ hS hA₁ hA₂ hBl hBr pj hpj _ u hu1 hu2 k hk β pu hpu o h2⟩
    · obtain ⟨o, ho, hB⟩ := hu₁ (Ol p) (finProdFinEquiv.symm e).1 k.val (by omega)
      have hX : A.op (X (Sum.inr k)) - MonoidAlgebra.mapDomain (localToAdelicGL v) (iwahoriDoubleCosetOperator v (Ol p) (a + b) k.val) ∈
          (iwahoriPairLevel p (a + b) S v).ideal := by
        rw [iwahoriDoubleCosetOperator, WeightedShifting.LocalParabolicEmbedding.map_dbl, MonoidHom.comp_id]
        exact hA.2 k
      exact ⟨_, IwahoriLeviSubgroup.uStep S v hc w₁ w₂ e _ _ hX o ho,
        IwahoriLeviSubgroup.uB S v B A₁ A₂ hS hvS hA₁ hA₂ hBl hBr pj hpj pv hpv _ (hs₁ _).1 k o hB⟩
end UnitaryCusps.Face
end
end
section
namespace UnitaryCusps.Face
theorem parKillI : ParKillI := parKillI_of faceKillF parabolicCellDescent₂ (satI_of_iwahoriCellAction (iwahoriCellAction_of locGeo locCos))
end UnitaryCusps.Face
end
