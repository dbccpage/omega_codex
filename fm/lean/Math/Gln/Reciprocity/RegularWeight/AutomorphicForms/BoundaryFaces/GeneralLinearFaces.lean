import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DegreeShifting.CupInjective
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.ScaledMultisetPolynomials
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.NormValuationInequality
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.GlobalIwasawa
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.UnipotentElements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.LatticeStatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.LowAndHighDegrees
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.LeviImageOfLevel
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.LocalHeckeOperators
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.CoefficientAnnihilator
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.LevelChangeMap
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.CupProductLeibniz
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.HeckeSystem
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.Statement
import Gln.Reciprocity.RegularWeight.Algebra.CommutativeRings.UniversalResultant
import Gln.Reciprocity.RegularWeight.PadicGroups.SupercuspidalTypes.LatticeFiltration
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.Substatements
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.TwistedCupProduct
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.DimensionShiftingFiltration
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.ProductCochains
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.ConjugatePlaces
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.TransferInvariance
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.AscentDescent
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.LocalStatements
section
namespace WeightedShifting
theorem deepLevelUnipotentCoordinateHom_holds : DeepLevelUnipotentCoordinateHom := DeepLevelCoordinateReduction.deepLevelUnipotentCoordinateHom_of_yc unipotentCoordinateC_holds
theorem parKillG_of_sat (hSat : GlobalSatakeParabolic) : ParKillG := parKillG_holds faceKill_proved deepLevelUnipotentCoordinateHom_holds hSat
end WeightedShifting
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent siegel)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace DeeperLevelOverPrime
open LeviSectionEntries
variable [Rank] {F : Fld} [NumberField F] [IsCMField F]
def deeperLevel (p : ℕ) (m : Pl F → ℕ) (M : ℕ) : Pl F → ℕ := fun w => if w ∈ UnitaryTraceFormula.ovP F p then M else m w
theorem deeperLevel_of_mem_ovP {p : ℕ} {m : Pl F → ℕ} {M : ℕ} {w : Pl F} (h : w ∈ UnitaryTraceFormula.ovP F p) : deeperLevel p m M w = M := if_pos h
theorem deeperLevel_off {p : ℕ} {m : Pl F → ℕ} {M : ℕ} {w : Pl F} (h : w ∉ UnitaryTraceFormula.ovP F p) : deeperLevel p m M w = m w := if_neg h
theorem cP_mem_ovP_iff {p : ℕ} (w : Pl F) : cP w ∈ UnitaryTraceFormula.ovP F p ↔ w ∈ UnitaryTraceFormula.ovP F p := UnitarySimilitudeShimura.E.nat_mem_cPl w p
theorem exists_normal_deeperLevel {p : ℕ} [Fact p.Prime] {k : ℕ} {S : Finset (Pl F)} {w₀ : Pl F} {m : Pl F → ℕ}
    {J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))} {lam : J w₀ →* Multiplicative (ZMod (p ^ k))}
    {X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀))}
    {pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r} {prq : siegel F →* GLq F Rank.r}
    (hy : SiegelDataStatements.Hy F p k S w₀ m J lam X pr prq) (hsym : ∀ w ∉ UnitaryTraceFormula.ovP F p, m (cP w) = m w) :
    ∃ (ΓM : Subgroup (GLq F Rank.r)) (π : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F) →* ΓM),
      (∀ γ, (π γ).1 = prq ⟨γ.1, γ.2.2⟩) ∧ Function.Surjective π ∧ ΓM ≤ cong Rank.r S m ∧
      (∀ g ∈ cong Rank.r S m, ∀ γ ∈ ΓM, g * γ * g⁻¹ ∈ ΓM) ∧
      ∃ m' : Pl F → ℕ, cong Rank.r S m' ≤ ΓM ∧ (∀ w, m w ≤ m' w) ∧ (∀ w ∉ UnitaryTraceFormula.ovP F p, m' w = m w) := by
  have hp := hy.isSiegelProjection_rational
  let f : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F) →* GLq F Rank.r := prq.comp (Subgroup.inclusion inf_le_right)
  have w0S : w₀ ∈ S := hy.ovp hy.wzero
  have hc : cP w₀ ∈ UnitaryTraceFormula.ovP F p := (cP_mem_ovP_iff w₀).2 hy.wzero
  have fr : 0 < Module.finrank ℚ F := Module.finrank_pos
  have m0 : 1 ≤ m w₀ := Nat.succ_le_of_lt ((Nat.mul_pos hy.kpos fr).trans_le (hy.deep _ hy.wzero))
  have m1 : 1 ≤ m (cP w₀) := Nat.succ_le_of_lt ((Nat.mul_pos hy.kpos fr).trans_le (hy.deep _ hc))
  refine ⟨f.range, f.rangeRestrict, fun γ => rfl, f.rangeRestrict_surjective, ?_, ?_, ?_⟩
  · rintro _ ⟨γ, rfl⟩
    rw [mem_cong]
    intro w hw
    have hγ := (mem_unitaryCongruenceSubgroup_iff₂.1 γ.2.1) w hw
    show localComponentGL w (rationalToAdelicGL₅ F Rank.r (prq ⟨γ.1, γ.2.2⟩)) ∈ _
    by_cases e0 : w = w₀
    · rw [e0] at hγ ⊢; exact (blk w₀ prq hp γ.1 γ.2.2 (hy.isCuspidalType₂.le hγ)).1
    by_cases e1 : w = cP w₀
    · rw [e1]
      have h0 := (mem_unitaryCongruenceSubgroup_iff₂.1 γ.2.1) w₀ w0S
      exact lvl (blk w₀ prq hp γ.1 γ.2.2 (hy.isCuspidalType₂.le h0)).2 hy.exponent_conj_le
    · rw [hy.level_eq_congruence w hw e0 e1] at hγ; exact (blk w prq hp γ.1 γ.2.2 hγ).1
  · intro g hg γ hγ
    obtain ⟨δ, rfl⟩ := hγ
    have hgS := mem_cong.1 hg
    have ha := leviEmbedding_mem_siegel₂ g
    have hd : UnitaryLift.mH (n := Rank.r) g * δ.1 * (UnitaryLift.mH (n := Rank.r) g)⁻¹ ∈ unitaryCongruenceSubgroup S J ⊓ siegel F := by
      refine ⟨mem_unitaryCongruenceSubgroup_iff₂.2 fun w hw => ?_, (siegel F).mul_mem ((siegel F).mul_mem ha δ.2.2) ((siegel F).inv_mem ha)⟩
      have hx := (mem_unitaryCongruenceSubgroup_iff₂.1 δ.2.1) w hw
      have hcw := (hy.spl w hw).2
      rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv]
      by_cases e0 : w = w₀
      · rw [e0] at hx hcw hw ⊢
        exact hy.isCuspidalType₂.norm _ (leviEmbedding_mem_principalCongruence₂ w₀ g (hgS _ w0S) (hgS _ hcw) m0 m1) _ hx
      by_cases e1 : w = cP w₀
      · have hk := mem_integralGLSubgroup_of_mem_congruenceLevel (leviEmbedding_mem_principalCongruence₂ w g (hgS _ hw) (hgS _ hcw) (Nat.zero_le (m w)) (Nat.zero_le (m (cP w))))
        rw [e1] at hx hk ⊢; rw [hy.top] at hx ⊢
        exact mul_mem (mul_mem hk hx) (inv_mem hk)
      · rw [hy.level_eq_congruence w hw e0 e1] at hx ⊢
        exact conj_mem_principalCongruence₃ (mem_integralGLSubgroup_of_mem_congruenceLevel (leviEmbedding_mem_principalCongruence₂ w g (hgS _ hw) (hgS _ hcw) (Nat.zero_le (m w)) (Nat.zero_le (m (cP w))))) hx
    refine ⟨⟨_, hd⟩, ?_⟩
    show prq ⟨_, hd.2⟩ = g * prq ⟨δ.1, δ.2.2⟩ * g⁻¹
    have e : (⟨_, hd.2⟩ : siegel F) = ⟨_, ha⟩ * ⟨δ.1, δ.2.2⟩ * (⟨_, ha⟩ : siegel F)⁻¹ := rfl
    rw [e, map_mul, map_mul, map_inv, siegelProjection_leviEmbedding₂ prq hp g]
  · obtain ⟨r₁, hr₁⟩ := hy.isCuspidalType₂.deep
    have hmS : ∀ w ∈ S, m w ≤ r₁ + ∑ u ∈ S, m u := fun w hw =>
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hw).trans (Nat.le_add_left _ _)
    have hge : ∀ w ∈ S, m w ≤ deeperLevel p m (r₁ + ∑ u ∈ S, m u) w := fun w hw => by
      by_cases h : w ∈ UnitaryTraceFormula.ovP F p
      · rw [deeperLevel_of_mem_ovP h]; exact hmS w hw
      · rw [deeperLevel_off h]
    have hgc : ∀ w ∈ S, m w ≤ deeperLevel p m (r₁ + ∑ u ∈ S, m u) (cP w) := fun w hw => by
      by_cases h : w ∈ UnitaryTraceFormula.ovP F p
      · rw [deeperLevel_of_mem_ovP ((cP_mem_ovP_iff w).2 h)]; exact hmS w hw
      · rw [deeperLevel_off (fun h' => h ((cP_mem_ovP_iff w).1 h')), hsym w h]
    refine ⟨deeperLevel p m (r₁ + ∑ u ∈ S, m u), fun g hg => ?_, fun w => ?_, fun w hw => deeperLevel_off hw⟩
    rotate_left
    · by_cases h : w ∈ UnitaryTraceFormula.ovP F p
      · rw [deeperLevel_of_mem_ovP h]; exact hmS w (hy.ovp h)
      · rw [deeperLevel_off h]
    have hgS := mem_cong.1 hg
    have hd : UnitaryLift.mH (n := Rank.r) g ∈ unitaryCongruenceSubgroup S J ⊓ siegel F := by
      refine ⟨mem_unitaryCongruenceSubgroup_iff₂.2 fun w hw => ?_, leviEmbedding_mem_siegel₂ g⟩
      have hcw := (hy.spl w hw).2
      by_cases e0 : w = w₀
      · have hk := leviEmbedding_mem_principalCongruence₂ w g (hgS w hw) (hgS _ hcw) (c := r₁)
          (by rw [e0, deeperLevel_of_mem_ovP hy.wzero]; exact Nat.le_add_right _ _) (by rw [e0, deeperLevel_of_mem_ovP hc]; exact Nat.le_add_right _ _)
        rw [e0] at hk ⊢; exact (hr₁ _ hk).fst
      by_cases e1 : w = cP w₀
      · have hk := leviEmbedding_mem_principalCongruence₂ w g (hgS w hw) (hgS _ hcw) (c := 0) (Nat.zero_le _) (Nat.zero_le _)
        rw [e1] at hk ⊢; rw [hy.top]; exact mem_integralGLSubgroup_of_mem_congruenceLevel hk
      · rw [hy.level_eq_congruence w hw e0 e1]; exact leviEmbedding_mem_principalCongruence₂ w g (hgS w hw) (hgS _ hcw) (hge w hw) (hgc w hw)
    exact ⟨⟨_, hd⟩, siegelProjection_leviEmbedding₂ prq hp g⟩
end DeeperLevelOverPrime
end WeightedShifting
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localComponentGL)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace FaceSmallness
open SiegelUnipotentShape SiegelUnipotentPower
section intg
variable {F : Type} [Field F] [NumberField F]
theorem small2 (p : ℕ) (hpp : p.Prime) {ι : Type} [Fintype ι] (u : ι → AutomorphicRepresentationsGL.FiniteAdeles₄ F) (T' : Finset (Pl F)) (c : Pl F → ℕ)
    (hT' : ∀ w ∈ T', (p : 𝓞 F) ∉ w.asIdeal) :
    ∃ e : ℕ, e.Coprime p ∧ (∀ w : Pl F, (p : 𝓞 F) ∉ w.asIdeal → ∀ i, ‖AutomorphicRepresentationsGL.ev w ((e : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * u i)‖ ≤ 1) ∧
      ∀ w ∈ T', ∀ i, ‖AutomorphicRepresentationsGL.ev w ((e : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * u i)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ c w := by
  have hev : ∀ᶠ w in Filter.cofinite, ∀ i, ‖AutomorphicRepresentationsGL.ev w (u i)‖ ≤ 1 :=
    Filter.eventually_all.2 fun i => AutomorphicRepresentationsGL.ev_int (u i)
  have hT : {w : Pl F | ¬ ∀ i, ‖AutomorphicRepresentationsGL.ev w (u i)‖ ≤ 1}.Finite := hev
  choose! b hbc hbm using fun (w : Pl F) (hw : (p : 𝓞 F) ∉ w.asIdeal) => int_in hpp w hw
  let T := (hT.toFinset ∪ T').filter (fun w => (p : 𝓞 F) ∉ w.asIdeal)
  let cc := ∏ w ∈ T, b w
  let M : ℝ := ∑ w ∈ hT.toFinset, ∑ i, ‖AutomorphicRepresentationsGL.ev w (u i)‖ + 1
  let Q : ℝ := ∑ w ∈ T', SymplecticTransfer.qv w ^ c w
  have hM0 : 1 ≤ M := le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun w _ => pow_nonneg (by unfold SymplecticTransfer.qv; exact Nat.cast_nonneg _) _
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (M * (Q + 1)) (by norm_num : (1 : ℝ) < 2)
  have hbd : ∀ w i, ‖AutomorphicRepresentationsGL.ev w (u i)‖ ≤ M := fun w i => by
    by_cases hg : ∀ j, ‖AutomorphicRepresentationsGL.ev w (u j)‖ ≤ 1
    · exact (hg i).trans hM0
    have hwT : w ∈ hT.toFinset := hT.mem_toFinset.2 hg
    refine le_add_of_le_of_nonneg ((Finset.single_le_sum (f := fun j => ‖AutomorphicRepresentationsGL.ev w (u j)‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun v => ∑ j, ‖AutomorphicRepresentationsGL.ev v (u j)‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hwT)) zero_le_one
  have hsm : ∀ w ∈ T, ∀ i, ‖AutomorphicRepresentationsGL.ev w ((cc ^ n : ℕ) * u i)‖ ≤ (1 / 2) ^ n * M := fun w hw i => by
    have hcw : (cc : 𝓞 F) ∈ w.asIdeal := by
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem b hw
      rw [show cc = b w * k from hk, Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ (hbm w (Finset.mem_filter.1 hw).2)
    rw [map_mul, map_natCast, norm_mul, Nat.cast_pow, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (nat_norm_half w cc hcw) n) (hbd w i) (norm_nonneg _) (by positivity)
  have h2n : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
  refine ⟨cc ^ n, Nat.Coprime.pow_left n (Nat.Coprime.prod_left fun w hw => hbc w (Finset.mem_filter.1 hw).2), fun w hw i => ?_,
    fun w hw i => ?_⟩
  · by_cases hg : ∀ j, ‖AutomorphicRepresentationsGL.ev w (u j)‖ ≤ 1
    · rw [map_mul, map_natCast, norm_mul]; exact mul_le_one₀ (nat_norm_le w _) (norm_nonneg _) (hg i)
    have hwT : w ∈ T := Finset.mem_filter.2 ⟨Finset.mem_union_left _ (hT.mem_toFinset.2 hg), hw⟩
    refine (hsm w hwT i).trans ?_
    calc (1 / 2 : ℝ) ^ n * M ≤ (1 / 2) ^ n * 2 ^ n := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (le_mul_of_one_le_right (by linarith) (by linarith)).trans hn.le
      _ = 1 := h2n
  · have hwT : w ∈ T := Finset.mem_filter.2 ⟨Finset.mem_union_right _ hw, hT' w hw⟩
    have hq : (0 : ℝ) < SymplecticTransfer.qv w ^ c w := pow_pos (lt_of_lt_of_le (by norm_num) (SymplecticTransfer.two_le_residueCard₃ w)) _
    refine (hsm w hwT i).trans ?_
    rw [inv_pow, ← one_div, le_div_iff₀ hq]
    have hqQ : SymplecticTransfer.qv w ^ c w ≤ Q + 1 :=
      (Finset.single_le_sum (f := fun v => SymplecticTransfer.qv v ^ c v) (fun v _ => pow_nonneg (by unfold SymplecticTransfer.qv; exact Nat.cast_nonneg _) _) hw).trans
        (le_add_of_nonneg_right zero_le_one)
    calc (1 / 2 : ℝ) ^ n * M * SymplecticTransfer.qv w ^ c w ≤ (1 / 2) ^ n * (M * (Q + 1)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqQ (by linarith)) (by positivity)
      _ ≤ (1 / 2) ^ n * 2 ^ n := mul_le_mul_of_nonneg_left hn.le (by positivity)
      _ = 1 := h2n
end intg
end FaceSmallness
end WeightedShifting
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localComponentGL)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace FaceStabilizerCongruence
open SiegelUnipotentShape SiegelUnipotentPower FaceSmallness
variable [Rank] {F : Fld} [NumberField F] [IsCMField F]
theorem ent_a (w : Pl F) (z : UUa F) (a b : UnitaryLift.EvenUnitaryIndex Rank.r) :
    (unitaryLocalComponent w z).val (IwahoriModel.VH.ix4 a) (IwahoriModel.VH.ix4 b) = AutomorphicRepresentationsGL.ev w (UnitaryLift.mat z a b) := by
  simp [unitaryLocalComponent, IwahoriModel.VH.reindexGL₃, localComponentGL]
theorem one_apply_reindex (w : Pl F) (a b : UnitaryLift.EvenUnitaryIndex Rank.r) :
    (1 : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w)) (IwahoriModel.VH.ix4 a) (IwahoriModel.VH.ix4 b) =
      (1 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (Fv F w)) a b := by
  simp [one_apply, IwahoriModel.VH.ix4.injective.eq_iff]
theorem cong_of (w : Pl F) {c : ℕ} (z : UUa F) (v : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (hz : UnitaryLift.mat z = 1 + v)
    (hv : ∀ i j, ‖AutomorphicRepresentationsGL.ev w (v i j)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ c) : SymplecticTransfer.Cong w c (unitaryLocalComponent w z).val := by
  intro a b
  obtain ⟨i, rfl⟩ := IwahoriModel.VH.ix4.surjective a
  obtain ⟨j, rfl⟩ := IwahoriModel.VH.ix4.surjective b
  rw [Matrix.sub_apply, ent_a, one_apply_reindex, hz, Matrix.add_apply, map_add]
  have h1 : AutomorphicRepresentationsGL.ev w ((1 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) i j) =
      (1 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (Fv F w)) i j := by
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [h1, add_sub_cancel_left]; exact hv i j
theorem exists_coprime_pow_conj_mem_level {p : ℕ} [Fact p.Prime] {S₀ S : Finset (Pl F)} {J : AutomorphicCohomology.LocalLevelFamily F} (hs : AutomorphicCohomology.LevelShape p S₀ S J)
    (prq : siegel F →* GLq F Rank.r) (hp : IsSiegelProjection prq) (g : UUa F) (γ : UUq F) (hγ : γ ∈ siegel F)
    (hq : prq ⟨γ, hγ⟩ = 1) :
    ∃ e : ℕ, e.Coprime p ∧ g⁻¹ * rationalToAdelicUnitary₂ F (γ ^ e) * g ∈ (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S₀ J).K := by
  have h21 : (UnitaryLift.mat γ).toBlocks₂₁ = 0 := hγ
  have h11 : (UnitaryLift.mat γ).toBlocks₁₁ = 1 := by
    ext i j
    simp only [toBlocks₁₁, of_apply]
    rw [← hp ⟨γ, hγ⟩ i j, hq]; rfl
  set N := UnitaryLift.mat γ - 1 with hNdef
  have hN : N * N = 0 := nil_sq _ h21 h11
  let f := algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)
  set y : UUa F := g⁻¹ * rationalToAdelicUnitary₂ F γ * g with hydef
  set u := UnitaryLift.mat g⁻¹ * N.map f * UnitaryLift.mat g with hudef
  have hgg : UnitaryLift.mat g * UnitaryLift.mat g⁻¹ = 1 := by rw [← mat_mul, mul_inv_cancel]; rfl
  have hgg' : UnitaryLift.mat g⁻¹ * UnitaryLift.mat g = 1 := by rw [← mat_mul, inv_mul_cancel]; rfl
  have hrat : UnitaryLift.mat (rationalToAdelicUnitary₂ F γ) = 1 + N.map f := by
    have : UnitaryLift.mat (rationalToAdelicUnitary₂ F γ) = (UnitaryLift.mat γ).map f := rfl
    rw [this, show UnitaryLift.mat γ = 1 + N by rw [hNdef]; abel, Matrix.map_add _ (map_add f), Matrix.map_one _ (map_zero f) (map_one f)]
  have hy1 : UnitaryLift.mat y = 1 + u := by
    rw [hydef, mat_mul, mat_mul, hrat, Matrix.mul_add, Matrix.mul_one, add_mul, hgg', hudef]
  have hu : u * u = 0 := by
    have hNf : N.map f * N.map f = 0 := by rw [← Matrix.map_mul, hN]; simp
    rw [hudef]
    calc _ = UnitaryLift.mat g⁻¹ * N.map f * (UnitaryLift.mat g * UnitaryLift.mat g⁻¹) * N.map f * UnitaryLift.mat g := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hgg, Matrix.mul_one, Matrix.mul_assoc (UnitaryLift.mat g⁻¹), hNf]; simp
  have hop : ∀ w, ∃ c : ℕ, ∀ x ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin (2 * Rank.r)) c, x ∈ J w := fun w =>
    SymplecticTransfer.exists_principalCongruenceSubgroupGL ((hs.lev.1 w).1.mem_nhds (J w).one_mem)
  choose c hc using hop
  obtain ⟨e, he, hsm, hsm2⟩ := small2 p (Fact.out) (fun ij : UnitaryLift.EvenUnitaryIndex Rank.r × UnitaryLift.EvenUnitaryIndex Rank.r => u ij.1 ij.2) (S \ S₀) c
    (fun w hw hpw => (Finset.mem_sdiff.1 hw).2 (hs.ov hpw))
  refine ⟨e, he, ?_⟩
  have hpow : g⁻¹ * rationalToAdelicUnitary₂ F (γ ^ e) * g = y ^ e := by
    have := conj_pow (a := g⁻¹) (b := rationalToAdelicUnitary₂ F γ) (i := e)
    rw [inv_inv] at this
    rw [hydef, this, ← map_pow]
  rw [hpow]
  change y ^ e ∈ unitaryProductLevel₂ _
  rw [unitaryProductLevel₂, Subgroup.mem_iInf]
  intro w
  rw [Subgroup.mem_comap]
  split_ifs with hwS
  · trivial
  have hpw : (p : 𝓞 F) ∉ w.asIdeal := fun h => hwS (hs.ov (show w ∈ UnitaryTraceFormula.ovP F p from h))
  obtain ⟨m1, m2⟩ := pow_mats y u hy1 hu e
  by_cases hS : w ∈ S
  · apply hc w
    have hw' : w ∈ S \ S₀ := Finset.mem_sdiff.2 ⟨hS, hwS⟩
    refine ⟨cong_of w _ _ m1 fun i j => ?_, ?_⟩
    · rw [Matrix.smul_apply, smul_eq_mul]; exact hsm2 w hw' (i, j)
    · rw [← map_inv]; refine cong_of w _ _ m2 fun i j => ?_
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply, mul_neg, map_neg, norm_neg]; exact hsm2 w hw' (i, j)
  · rw [hs.off w hS]
    apply SiegelUnipotentPower.component_mem_integralGL_of_norm_le_one
    · intro i j; rw [m1]; exact ent_le w e u (fun a b => hsm w hpw (a, b)) i j
    · intro i j; rw [m2]
      refine ent_le w e (-u) (fun a b => ?_) i j
      rw [Matrix.neg_apply, mul_neg, map_neg, norm_neg]; exact hsm w hpw (a, b)
end FaceStabilizerCongruence
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
def DenseJ : Prop := ∀ [IwahoriModel.Rank] (E : Fld) [NumberField E] [IsCMField E] (p : ℕ) [Fact p.Prime] (S₀ S : Finset (Pl E))
  (J : AutomorphicCohomology.LocalLevelFamily E) (pr : IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ E) →* ArithmeticGroupCohomology.GLa E IwahoriModel.Rank.r) (prq : IwahoriModel.VH.siegel E →* ArithmeticGroupCohomology.GLq E IwahoriModel.Rank.r),
  AutomorphicCohomology.LevelShape p S₀ S J → IsSiegelProjection pr → IsSiegelProjection prq → ∀ g x : IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ E), pr x = 1 →
    ∃ γ : SiegelDatumStatements.siegelParabolicArithmeticSubgroup S₀ J, prq ⟨γ.1, γ.2.2⟩ = 1 ∧
      g.1⁻¹ * ((IwahoriModel.VH.rationalToAdelicUnitary₂ E γ.1)⁻¹ * x.1) * g.1 ∈ (AutomorphicCohomology.unitaryLevelAwayFrom (AutomorphyLiftingStatement.Ol p) S₀ J).K
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localComponentGL)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent siegel)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
theorem siegelLevelDatum_holds (hY : SiegelDataStatements.SgY) (hD : DenseJ) : SiegelDatumStatements.SiegelLevelDatum := by
  intro _ E _ _ p _ k S₀ S J w₀ m lam X hk hIQ hBs hsh hw hfs htop hmc hkm hsym hdeep
  obtain ⟨prq, hprq⟩ := siegelProjectionExists_holds E
  obtain ⟨pr₀, hpr₀⟩ := siegelProjectionExists_holds (AutomorphicRepresentationsGL.FiniteAdeles₄ E)
  have hunr : UnitaryLift.Unr E := hBs.1.1
  have hspl : ∀ w ∈ S₀, cP w ≠ w ∧ cP w ∈ S₀ := fun w hw => ⟨(hsh.split w (hsh.sub hw)).1, (hsh.cj w).2 hw⟩
  have H : ∀ pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ E) →* GLa E Rank.r, IsSiegelProjection pr → SiegelDataStatements.Hy E p k S₀ w₀ m J lam X pr prq :=
    fun pr hpr => ⟨hk, hunr, hspl, hsh.ov, hw, hfs, htop, hmc, hkm, hdeep, hpr, hprq⟩
  obtain ⟨ΓM, π, hπ, hπs, hle, hnorm, m', hm'le, hmm', hoff⟩ := DeeperLevelOverPrime.exists_normal_deeperLevel (H pr₀ hpr₀) hsym
  refine ⟨ΓM, m', π, prq, hprq, hπ, hle, ⟨fun a ha g => ?_⟩, hm'le, hmm', hoff, fun pr hpr => ?_⟩
  · rw [Subgroup.mem_subgroupOf] at ha ⊢
    exact hnorm g.1 g.2 a.1 ha
  obtain ⟨R, hR, y, hRe, hy, hy0, hpl⟩ := hY E p k S₀ w₀ m J lam X pr prq (H pr hpr)
  subst hRe
  let ιP : SiegelDatumStatements.siegelParabolicArithmeticSubgroup S₀ J →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ E) :=
    ((rationalToAdelicUnitary₂ E).comp (SiegelDatumStatements.siegelParabolicArithmeticSubgroup S₀ J).subtype).codRestrict _ (fun γ => SiegelMapSurjectivity.rationalSiegelMapsToAdelic_holds E γ.1 γ.2.2)
  have hker : π.ker = SiegelDataStatements.siegelUnipotentKernel S₀ J prq := by
    ext γ
    rw [MonoidHom.mem_ker, ← OneMemClass.coe_eq_one, hπ]
    exact Iff.rfl
  refine ⟨ιP, y, hR, fun γ => rfl, hy, hy0, ?_⟩
  refine ⟨fun γ => ?_, ⟨hπs, SiegelMapSurjectivity.siegelProjectionSurjective_holds _ pr hpr⟩, hker ▸ hpl, fun g => ?_, fun g x hx => ?_⟩
  · show pr ⟨rationalToAdelicUnitary₂ E γ.1, _⟩ = rationalToAdelicGL₅ E Rank.r (π γ).1
    rw [hπ γ]
    exact SiegelMapSurjectivity.siegelProjectionCompatible_holds E pr prq hpr hprq γ.1 γ.2.2 _
  · refine ParabolicLatticeSubgroup.pLatSub_holds _ p k _ π.ker _ y (Fact.out) (hker ▸ hpl) inf_le_left (fun a ha => ?_)
    have hq : prq ⟨a.1, a.2.2⟩ = 1 := (hker ▸ ha : a ∈ SiegelDataStatements.siegelUnipotentKernel S₀ J prq)
    obtain ⟨e, he, hm⟩ := FaceStabilizerCongruence.exists_coprime_pow_conj_mem_level hsh prq hprq g.1 a.1 a.2.2 hq
    refine ⟨e, he, pow_mem ha e, ?_⟩
    show ((g⁻¹ * ιP (a ^ e) * g⁻¹⁻¹ : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : UUa E) ∈ (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S₀ J).K
    have ee : ((g⁻¹ * ιP (a ^ e) * g⁻¹⁻¹ : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : UUa E) = (g : UUa E)⁻¹ * rationalToAdelicUnitary₂ E (a.1 ^ e) * g := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, inv_inv]; rfl
    rw [ee]; exact hm
  · obtain ⟨γ, hγ, h⟩ := hD E p S₀ S J pr prq hsh hpr hprq g x hx
    refine ⟨γ, hker ▸ hγ, ?_⟩
    show ((g⁻¹ * ((ιP γ)⁻¹ * x) * g : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : UUa E) ∈ (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S₀ J).K
    have ee : ((g⁻¹ * ((ιP γ)⁻¹ * x) * g : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : UUa E) =
        (g : UUa E)⁻¹ * ((rationalToAdelicUnitary₂ E γ.1)⁻¹ * x.1) * g := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]; rfl
    rw [ee]; exact h
end WeightedShifting
end
end
section
open Matrix Module NumberField
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting.SiegelIsotropicStabilizer
variable [IwahoriModel.Rank]

def inclusionLeft (E : Type) [Field E] : (Fin IwahoriModel.Rank.r → E) →ₗ[E] (UnitaryLift.EvenUnitaryIndex IwahoriModel.Rank.r → E) where
  toFun v := Sum.elim v 0
  map_add' v w := by funext x; cases x <;> simp
  map_smul' c v := by funext x; cases x <;> simp

theorem jL_apply_inl (E : Type) [Field E] (v : Fin IwahoriModel.Rank.r → E) (i) : inclusionLeft E v (.inl i) = v i := rfl
theorem jL_apply_inr (E : Type) [Field E] (v : Fin IwahoriModel.Rank.r → E) (i) : inclusionLeft E v (.inr i) = 0 := rfl

theorem firstBlockInclusion_injective (E : Type) [Field E] : Function.Injective (inclusionLeft E) := fun v w e => funext fun i => congrFun e (.inl i)

theorem stdRep_apply (E ι : Type) [Field E] [Fintype ι] [DecidableEq ι] (g : GL ι E) (v : ι → E) :
    IntegralDuality.stdRep E ι g v = g.val *ᵥ v := rfl

theorem firstBlockInclusion_apply (E : Type) [Field E] (v : Fin IwahoriModel.Rank.r → E) : inclusionLeft E v = Sum.elim v 0 := rfl

section cm
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem jL_mulVec (g : IwahoriModel.VH.UUq E) (hg : g ∈ IwahoriModel.VH.siegel E) (A : GL (Fin IwahoriModel.Rank.r) E)
    (hA : ∀ i k, A.val i k = UnitaryLift.mat g (.inl i) (.inl k)) (v : Fin IwahoriModel.Rank.r → E) :
    inclusionLeft E (A.val *ᵥ v) = UnitaryLift.mat g *ᵥ inclusionLeft E v := by
  have h0 : ∀ i k, UnitaryLift.mat g (.inr i) (.inl k) = 0 := fun i k => congrFun (congrFun hg i) k
  funext x
  cases x with
  | inl i => simp [firstBlockInclusion_apply, mulVec, dotProduct, Fintype.sum_sum_type, hA]
  | inr i => simp [firstBlockInclusion_apply, mulVec, dotProduct, Fintype.sum_sum_type, h0]

theorem hermS_eq_zero_of_mem_range_jL (v w : UnitaryLift.EvenUnitaryIndex IwahoriModel.Rank.r → E) (hv : v ∈ LinearMap.range (inclusionLeft E)) (hw : w ∈ LinearMap.range (inclusionLeft E)) :
    IntegralDuality.standardHermitianForm v w = 0 := by
  obtain ⟨a, rfl⟩ := hv
  obtain ⟨b, rfl⟩ := hw
  simp [IntegralDuality.standardHermitianForm, UnitaryLift.EvenFormMatrix, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, firstBlockInclusion_apply]

theorem iso_rank (W : Submodule E (UnitaryLift.EvenUnitaryIndex IwahoriModel.Rank.r → E)) (h : ∀ v ∈ W, ∀ w ∈ W, IntegralDuality.standardHermitianForm v w = 0) :
    finrank E W ≤ IwahoriModel.Rank.r := by
  have := IsotropicSubspaceRank.iso_le (UnitaryLift.EvenFormMatrix IwahoriModel.Rank.r E) UnitaryLift.evenFormMatrix_mul_self W h
  simp only [Fintype.card_sum, Fintype.card_fin] at this
  omega

theorem stab_sieg (g : IwahoriModel.VH.UUq E) (h : ∀ v, UnitaryLift.mat g *ᵥ inclusionLeft E v ∈ LinearMap.range (inclusionLeft E)) : g ∈ IwahoriModel.VH.siegel E := by
  show (UnitaryLift.mat g).toBlocks₂₁ = 0
  funext i k
  obtain ⟨w, hw⟩ := h (Pi.single k 1)
  have := congrFun hw (.inr i)
  simp [firstBlockInclusion_apply, mulVec, dotProduct, Fintype.sum_sum_type, Pi.single_apply] at this
  simp [toBlocks₂₁, this]

end cm
end WeightedShifting.SiegelIsotropicStabilizer
end
end
section
open Matrix Module NumberField
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting

theorem hsG_holds : SiegelDatumStatements.HsG := by
  intro _ E _ _ S₀ J ΓM π prq hpr hπ
  obtain ⟨⟨φ, ψ, e1, e2, e3⟩, hm, hs⟩ := IntegralDuality.siegU E (AutomorphicCohomology.unitaryCongruenceSubgroup₂ S₀ J) (SiegelDatumStatements.siegelParabolicArithmeticSubgroup S₀ J)
    (UnitaryLift.EvenUnitaryIndex IwahoriModel.Rank.r → E) (Fin IwahoriModel.Rank.r → E) ((IntegralDuality.unitaryStandardRep E).comp (AutomorphicCohomology.unitaryCongruenceSubgroup₂ S₀ J).subtype)
    ((IntegralDuality.stdRep E (Fin IwahoriModel.Rank.r)).comp (ΓM.subtype.comp π)) (IntegralDuality.unitaryIsotropicSubspaces E (AutomorphicCohomology.unitaryCongruenceSubgroup₂ S₀ J).subtype)
    (SiegelDatumStatements.siegelArithmeticInclusion S₀ J) (SiegelIsotropicStabilizer.inclusionLeft E) IwahoriModel.Rank.r (Subgroup.inclusion_injective _) (SiegelIsotropicStabilizer.firstBlockInclusion_injective E)
    (Module.finrank_fin_fun E) (fun γ v => SiegelIsotropicStabilizer.jL_mulVec γ.1 γ.2.2 (π γ).1
      (fun i k => by rw [hπ γ]; exact hpr _ i k) v)
    (fun v hv w hw => SiegelIsotropicStabilizer.hermS_eq_zero_of_mem_range_jL v w hv hw) (fun W hW => SiegelIsotropicStabilizer.iso_rank W hW)
    (fun γ h => ⟨⟨γ.1, γ.2, SiegelIsotropicStabilizer.stab_sieg γ.1 fun v => by
      rw [← h]; exact Submodule.mem_map_of_mem (LinearMap.mem_range_self _ v)⟩, rfl⟩)
  dsimp only at hm
  subst hm
  refine ⟨IntegralDuality.RepresentationLines ((IntegralDuality.stdRep E (Fin IwahoriModel.Rank.r)).comp (ΓM.subtype.comp π)), inferInstance,
    (IntegralDuality.InvariantSubspaceFamily.prop ((IntegralDuality.stdRep E (Fin IwahoriModel.Rank.r)).comp (ΓM.subtype.comp π))).spanDownwardFamily,
    ⟨π, id, fun _ _ => rfl, fun A h => by erw [Set.image_id]; exact h, fun A _ h => h.elim⟩, rfl, ?_⟩
  intro Λ T N _ _ _ _ _ a ρ t ht z hz
  have hY' : Nonempty (IntegralDuality.RepresentationLines ((IntegralDuality.stdRep E (Fin IwahoriModel.Rank.r)).comp (ΓM.subtype.comp π))) :=
    ⟨(Projectivization.mk E (fun _ => (1 : E)) (fun h => one_ne_zero (congrFun h ⟨0, IwahoriModel.Rank.pos⟩)) :
      Projectivization E (Fin IwahoriModel.Rank.r → E))⟩
  have hY : Nonempty (IntegralDuality.RepresentationLines ((IntegralDuality.unitaryStandardRep E).comp (AutomorphicCohomology.unitaryCongruenceSubgroup₂ S₀ J).subtype)) :=
    ⟨(Projectivization.mk E (fun _ => (1 : E)) (fun h => one_ne_zero (congrFun h (.inl ⟨0, IwahoriModel.Rank.pos⟩))) :
      Projectivization E (UnitaryLift.EvenUnitaryIndex IwahoriModel.Rank.r → E))⟩
  obtain ⟨Y, e⟩ := IntegralDuality.siegS _ _ _ _ T _ _ _ (AutomorphicCohomology.coefficientModule a ρ (AutomorphicCohomology.ιU S₀ J)) _ (Ideal.span {t}) (AutomorphicCohomology.middleDegree E) hs
    (fun A h => h.1) hY' hY (fun t' ht' x => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ht'
      rw [mul_smul, ht x, smul_zero]) z hz t (Ideal.mem_span_singleton_self t)
  exact ⟨Y, e.symm⟩

end WeightedShifting
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace InteriorAnnihilationCongruenceProof

def underlyingFunctionId {S T T' 𝒢 : Type} [CommRing S] [CommRing T] [Algebra S T] [CommRing T'] [Algebra S T'] [Group 𝒢]
    {L : ArithmeticGroupCohomology.Level S 𝒢} (a : L.Act T) (a' : L.Act T') (N : Type) [AddCommGroup N] [Module S N] :
    ArithmeticGroupCohomology.Fn a N →+ ArithmeticGroupCohomology.Fn a' N where
  toFun := id
  map_zero' := rfl
  map_add' _ _ := rfl

theorem cocycles_eq {T Γ : Type} [CommRing T] [Group Γ] (M : Rep.{0} T Γ) {n : ℕ} (w w' : cocycles M n)
    (h : ∀ γ, (iCocycles M n w : (Fin n → Γ) → M.V) γ = (iCocycles M n w' : (Fin n → Γ) → M.V) γ) : w = w' :=
  (ModuleCat.mono_iff_injective (iCocycles M n)).1 inferInstance (funext h)

theorem interiorAnnihilationCongruence_holds : NeatInteriorStatements.InteriorAnnihilationCongruence := by
  intro S T T' 𝒢 Γ Y N _ _ _ _ _ _ _ _ _ _ L a a' ρ ι 𝒜 q t t' hop hK x hx
  obtain ⟨β, hβ, hsm, -⟩ := ArithmeticGroupCohomology.semiMap T' T Γ Γ (MonoidHom.id Γ) (AutomorphicCohomology.coefficientModule a ρ ι) (AutomorphicCohomology.coefficientModule a' ρ ι)
    (underlyingFunctionId a a' N) q fun γ f => ArithmeticGroupCohomology.Fn.ext (a := a') (N := N) fun g => rfl
  obtain ⟨β', hβ', -, -⟩ := ArithmeticGroupCohomology.semiMap T T' Γ Γ (MonoidHom.id Γ) (AutomorphicCohomology.coefficientModule a' ρ ι) (AutomorphicCohomology.coefficientModule a ρ ι)
    (underlyingFunctionId a' a N) q fun γ f => ArithmeticGroupCohomology.Fn.ext (a := a) (N := N) fun g => rfl
  have hinv : ∀ y, β' (β y) = y := by
    intro y
    induction y using groupCohomology_induction_on with
    | h z =>
      obtain ⟨z', hz', e1⟩ := hβ z
      obtain ⟨z'', hz'', e2⟩ := hβ' z'
      rw [e1, e2]
      congr 1
      exact cocycles_eq _ _ _ fun γ => by rw [hz'', hz']; rfl
  have hc : ∀ f : ArithmeticGroupCohomology.Fn a N, underlyingFunctionId a a' N (t • f) = t' • underlyingFunctionId a a' N f := fun f =>
    ArithmeticGroupCohomology.Fn.ext (a := a') (N := N) fun g => congrFun (ArithmeticGroupCohomology.Level.Act.congr N hop f.2) g
  have h1 : β (t • x) = t' • β x := hsm t' t hc x
  have h2 : β x ∈ IntegralDuality.InteriorCohomology 𝒜 (AutomorphicCohomology.coefficientModule a' ρ ι) q :=
    IntegralDuality.intN1 Γ Γ Y Y T T' 𝒜 𝒜 (AutomorphicCohomology.coefficientModule a ρ ι) (AutomorphicCohomology.coefficientModule a' ρ ι)
      (IntegralDuality.Mor.ofLe (𝒜 := 𝒜) (ℬ := IntegralDuality.InvariantDownwardFamily.emp) (𝒜' := 𝒜) (ℬ' := IntegralDuality.InvariantDownwardFamily.emp) (fun _ h => h) fun _ _ h => h)
      (underlyingFunctionId a a' N) q β (fun γ f => ArithmeticGroupCohomology.Fn.ext (a := a') (N := N) fun g => rfl) (by exact hβ) x hx
  rw [← hinv (t • x), h1, hK _ h2, map_zero]

end InteriorAnnihilationCongruenceProof
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace FacePadding

theorem pad_a : SiegelDatumStatements.CoefficientPadicContinuity := by
  intro _ E _ _ p _ k S₀ J w₀ r₀ lam X lam' ρ hk hw₀ hS hF hlam hA s
  obtain ⟨r₁, hr₁⟩ := hF.deep
  refine ⟨r₁, fun γ hγ v => ⟨0, ?_⟩⟩
  obtain ⟨h, h1⟩ := hr₁ _ (hγ w₀ hw₀)
  have h2 : lam' γ = 1 := (hlam γ h).trans h1
  rw [hA γ v, h2, toAdd_one, ZMod.val_zero, pow_zero, one_mul, sub_self, smul_zero]

end FacePadding
end WeightedShifting
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level IsCoc IsCob IsLatticeSubgroup headProd Induces Fn)
open AutomorphicCohomology (coefficientCohomology coefficientModule)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
def CupInjC : Prop := ∀ (T Λ Γ Q : Type) [CommRing T] [CommRing Λ] [Group Γ] [Group Q] (π : Γ →* Q) (R b q : ℕ)
  (y : Γ → Fin R → Λ) (A : Q →* Matrix (Fin R) (Fin R) Λ) (e : Fin b → Fin R) (φ : Λ → T) (M : Rep T Q),
  Function.Surjective π → StrictMono e → (∀ g h, y (g * h) = y g + (A (π g)).mulVec (y h)) →
  (∀ x i j, (i ∈ Set.range e ∨ j ∈ Set.range e) → A x i j = if i = j then 1 else 0) →
  HasMonomialCohomologyBasis Λ π.ker y → Via φ M.V →
  ∃ α : groupCohomology M q →ₗ[T] groupCohomology (Rep.res π M) (b + q), Function.Injective α ∧
    IsCupProductAlong π M (Rep.res π M) b q (fun γ => scalarMulAddHom φ M.V (mono y e γ)) α.toAddMonoidHom
def CupInjL : Prop := ∀ (T Λ Γ Q : Type) [CommRing T] [CommRing Λ] [Group Γ] [Group Q] (π : Γ →* Q) (R b q : ℕ)
  (y : Γ → Fin R → Λ) (A : Q →* Matrix (Fin R) (Fin R) Λ) (e : Fin b → Fin R) (φ : Λ → T) (M : Rep T Q),
  Function.Surjective π → StrictMono e → (∀ g h, y (g * h) = y g + (A (π g)).mulVec (y h)) →
  (∀ x i j, (i ∈ Set.range e ∨ j ∈ Set.range e) → A x i j = if i = j then 1 else 0) →
  HasMonomialCohomologyBasis Λ π.ker y → Via φ M.V →
  ∃ α : groupCohomology M q →ₗ[T] groupCohomology (Rep.res π M) (b + q),
    (∀ x, α x = 0 → ((R.factorial ^ (2 * (b + q) + 1) : ℕ) : T) • x = 0) ∧
    IsCupProductAlong π M (Rep.res π M) b q (fun γ => scalarMulAddHom φ M.V (mono y e γ)) α.toAddMonoidHom
def UnipotentCoefficientComparison : Prop := ∀ (S T Λ ΓP ΓM 𝔊 𝔐 N : Type) [CommRing S] [CommRing T] [Algebra S T] [CommRing Λ] [Group ΓP] [Group ΓM]
  [Group 𝔊] [Group 𝔐] [AddCommGroup N] [Module S N] (ιP : ΓP →* 𝔊) (ιM : ΓM →* 𝔐) (π : ΓP →* ΓM) (pr : 𝔊 →* 𝔐)
  (K : Subgroup 𝔊) (p k R s : ℕ) (y : ΓP → Fin R → Λ) (φ : Λ → S) (aP : (Level.triv S K).Act T)
  (aM : (Level.triv S (K.map pr)).Act T) (ρ : Representation S ΓP N) (Fl : ℕ → Submodule S N),
  p.Prime → (p : Λ) ^ k = 0 → Via φ N → ParabolicLeviDatum ιP ιM π pr K p y →
  (∀ t, aM.op t - MonoidAlgebra.mapDomain pr (aP.op t) ∈ (Level.triv S (K.map pr)).ideal) →
  Fl 0 = ⊥ → Fl s = ⊤ → Monotone Fl → (∀ i γ, ∀ v ∈ Fl i, ρ γ v ∈ Fl i) →
  (∀ i γ, π γ = 1 → ∀ v ∈ Fl (i + 1), ρ γ v - v ∈ Fl i) →
  ∃ u : coefficientModule aM ρ (ιM.comp π) ⟶ coefficientModule aP ρ ιP,
    (∀ (f : Fn aM N) g, Fn.val (a := aP) (N := N) (u.hom f) g = f.val (pr g)) ∧
    ∀ n, ∃ e : groupCohomology (coefficientModule aM ρ (ιM.comp π)) n ≃ₗ[T] groupCohomology (coefficientModule aP ρ ιP) n,
      Induces (MonoidHom.id ΓP) (coefficientModule aM ρ (ιM.comp π)) (coefficientModule aP ρ ιP) u.hom.toLinearMap.toAddMonoidHom n
        e.toLinearMap.toAddMonoidHom
def tprod {R : Type} [CommRing R] {N r : ℕ} (X : Fin r → Matrix (Fin N) (Fin N) R) (a : Fin r → ℕ) :
    Matrix (∀ i, Fin (a i) → Fin N) (∀ i, Fin (a i) → Fin N) R := fun I J => ∏ i, AutomorphicCohomology.tens (a i) (X i) (I i) (J i)
def TensorProdMultiplicative : Prop := ∀ (R : Type) [CommRing R] (N r : ℕ) (X Y : Fin r → Matrix (Fin N) (Fin N) R) (a : Fin r → ℕ),
  tprod (fun i => X i * Y i) a = tprod X a * tprod Y a ∧ tprod (fun _ => (1 : Matrix (Fin N) (Fin N) R)) a = 1
section arith
open scoped Matrix
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
open scoped Classical
def unitaryLocalLevel [Rank] {F : Fld} [NumberField F] (iw : Prop) (w : Pl F) : Subgroup (GL (Fin (2 * Rank.r)) (Fv F w)) :=
  if iw then AutomorphicRepresentationsGL.Iw w (2 * Rank.r) else SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))
def antidiagonalPermutationMatrix {F : Fld} [NumberField F] (w : Pl F) (n : ℕ) : GL (Fin n) (Fv F w) :=
  ⟨(Fin.revPerm : Equiv.Perm (Fin n))⁻¹.permMatrix (Fv F w), (Fin.revPerm : Equiv.Perm (Fin n)).permMatrix (Fv F w),
    by rw [← Matrix.permMatrix_mul]; simp, by rw [← Matrix.permMatrix_mul]; simp⟩
def leviConjugateLevel {F : Fld} [NumberField F] (iw : Prop) (n : ℕ) (w : Pl F) : Subgroup (GL (Fin n) (Fv F w)) :=
  if iw then (AutomorphicRepresentationsGL.Iw w n).map (MulAut.conj (antidiagonalPermutationMatrix w n)).toMonoidHom else SymplecticTransfer.IntegralGLSubgroup w (Fin n)
def SiegDatW : Prop := ∀ [Rank] (iw : Prop) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ)
  (k : ℕ) (S : Finset (Pl F)) (w w₀ : Pl F) (m : Pl F → ℕ) (J : ∀ u : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F u)))
  (lam : J w₀ →* Multiplicative (ZMod (p ^ k))) (X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀)))
  (pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r) (prq : siegel F →* GLq F Rank.r),
  0 < k → UnitaryLift.Unr F → (∀ u ∈ S, cP u ≠ u ∧ cP u ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → w ∈ UnitaryTraceFormula.ovP F p → w₀ ∈ UnitaryTraceFormula.ovP F p →
  w₀ ≠ w → w₀ ≠ cP w → AutomorphicCohomology.IsCuspidalType (w := w₀) (n := Rank.r) p k (m w₀) (J w₀) lam X → (∀ u, m (cP u) = m u ∨ u = w₀ ∨ cP u = w₀) →
  J (cP w₀) = SymplecticTransfer.IntegralGLSubgroup (cP w₀) (Fin (2 * Rank.r)) → m (cP w₀) ≤ m w₀ → J w = unitaryLocalLevel iw w → J (cP w) = SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin (2 * Rank.r)) →
  (∀ u ∈ S, u ≠ w₀ → u ≠ cP w₀ → u ≠ w → u ≠ cP w → J u = UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u (2 * Rank.r) (m u)) →
  (∀ u ∈ UnitaryTraceFormula.ovP F p, u ≠ w → u ≠ cP w → k * Module.finrank ℚ F ≤ m u) → IsSiegelProjection pr → IsSiegelProjection prq →
  ∃ (R Ra : ℕ) (hR : Ra < R) (ιP : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F) →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (ΓM : Subgroup (GLq F Rank.r))
    (π : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F) →* ΓM) (y : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F) → Fin R → ZMod (p ^ k))
    (A : ΓM →* Matrix (Fin R) (Fin R) (ZMod (p ^ k))) (d : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)),
    R = Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP F) ∧ Ra = Rank.r ^ 2 * (Finset.univ.filter fun τ => OvA ι τ w).card ∧
    (∀ γ, (ιP γ).1 = rationalToAdelicUnitary₂ F γ.1) ∧ (∀ γ, (π γ).1 = prq ⟨γ.1, γ.2.2⟩) ∧ Function.Surjective π ∧
    (∀ g h, y (g * h) = y g + (A (π g)).mulVec (y h)) ∧
    (∀ x i j, (i.val < R - Ra ∨ j.val < R - Ra) → A x i j = if i = j then 1 else 0) ∧
    (∀ γ, ∃ h : unitaryLocalComponent w₀ (rationalToAdelicUnitary₂ F γ.1) ∈ J w₀, y γ ⟨0, by omega⟩ = Multiplicative.toAdd (lam ⟨_, h⟩)) ∧
    ParabolicLeviDatum ιP ((rationalToAdelicGL₅ F Rank.r).comp ΓM.subtype) π pr ((hyperspecialUnitaryLevel p S).K.comap (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype) p y ∧
    (∀ γ, π (d⁻¹ * γ * d) = π γ) ∧
    (∀ γ i, y (d⁻¹ * γ * d) i = (if R - Ra ≤ i.val then ((1 + p : ZMod (p ^ k)))⁻¹ else 1) * y γ i) ∧
    (∃ x z : Fv F w, (∀ i j, (unitaryLocalComponent w (rationalToAdelicUnitary₂ F d.1)).val i j = if i = j then (if i.val < Rank.r then x else z) else 0) ∧
      ∀ e : Fv F w →+* Ql p, Continuous e → (∃ o : Ol p, e x - (1 + p) = (p : Ql p) ^ k * o) ∧ ∃ o : Ol p, e z - 1 = (p : Ql p) ^ k * o) ∧
    ΓM ≤ arithmeticGroupOfLevel Rank.r S (fun u => if u = w ∨ u = cP w then iwahoriOrHyperspecialLevel₂ iw Rank.r u else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u Rank.r (m u)) ∧
    (∀ g ∈ arithmeticGroupOfLevel Rank.r S (fun u => if u = w ∨ u = cP w then iwahoriOrHyperspecialLevel₂ iw Rank.r u else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u Rank.r (m u)),
      ∀ γ ∈ ΓM, g * γ * g⁻¹ ∈ ΓM) ∧
    ∃ m' : Pl F → ℕ, (∀ u, m u ≤ m' u) ∧ (∀ u, u ≠ w₀ → u ≠ cP w₀ → m' u = m u) ∧
      arithmeticGroupOfLevel Rank.r S (fun u => if u = w ∨ u = cP w then iwahoriOrHyperspecialLevel₂ iw Rank.r u else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u Rank.r (m' u)) ≤ ΓM
def IsContinuousExtensionToCompletion {F : Fld} [NumberField F] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (τ : F →+* ℂ) (w : Pl F)
    (e : Fv F w →+* Ql p) : Prop := Continuous e ∧ ∀ x : F, e (algebraMap F (Fv F w) x) = ι.symm (τ x)
abbrev TensorPowerIndex [Rank] (r : ℕ) (a b : Fin r → ℕ) : Type := (i : Fin (r + r)) → Fin (Fin.append a b i) → Fin (2 * Rank.r)
def tensorPowerRep {F : Fld} [NumberField F] {p : ℕ} [Fact p.Prime] [Rank] (w : Pl F) {r : ℕ} (e : Fin r → (Fv F w →+* Ql p))
    (a b : Fin r → ℕ) (g : GL (Fin (2 * Rank.r)) (Fv F w)) :=
  tprod (Fin.append (fun i => g.val.map (e i)) (fun i => ((g⁻¹).val.map (e i))ᵀ)) (Fin.append a b)
def WeightedTensorCoefficients : Prop := ∀ [Rank] (d B : ℕ), ∃ (c C : ℕ), ∀ (iw : Prop) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ)
  [Fact p.Prime] (ι : Ql p ≃+* ℂ) (k : ℕ) (S : Finset (Pl F)) (w : Pl F) (J : ∀ u : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F u)))
  (lam : (F →+* ℂ) → Fin Rank.r → ℤ) (j : ℤ) (R Ra : ℕ) (ΓM : Subgroup (GLq F Rank.r))
  (π : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F) →* ΓM) (y : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F) → Fin R → ZMod (p ^ k))
  (A : ΓM →* Matrix (Fin R) (Fin R) (ZMod (p ^ k))) (dd : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) (uI : Ol p)
  (r : ℕ) (τ : Fin r → (F →+* ℂ)) (e : Fin r → (Fv F w →+* Ql p)) (a b : Fin r → ℕ) (prq : siegel F →* GLq F Rank.r),
  Fintype.card (AutomorphicRepresentationsGL.CP F) = d → w ∈ S → cP w ∈ S → cP w ≠ w → J w = unitaryLocalLevel iw w → J (cP w) = SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin (2 * Rank.r)) →
  IsSiegelProjection prq → (∀ γ, (π γ).1 = prq ⟨γ.1, γ.2.2⟩) → Function.Surjective π →
  uI * (1 + (p : Ol p)) = 1 → (∀ τ i, |lam τ i| ≤ B) → (∀ τ, Antitone (lam τ)) → |j| ≤ B →
  (∀ g h, y (g * h) = y g + (A (π g)).mulVec (y h)) → (∀ γ, π (dd⁻¹ * γ * dd) = π γ) →
  (∀ γ i, y (dd⁻¹ * γ * dd) i = (if R - Ra ≤ i.val then ((1 + p : ZMod (p ^ k)))⁻¹ else 1) * y γ i) →
  (∃ x z : Fv F w, (∀ i i', (unitaryLocalComponent w (rationalToAdelicUnitary₂ F dd.1)).val i i' = if i = i' then (if i.val < Rank.r then x else z) else 0) ∧
    ∀ i, (∃ o : Ol p, e i x - (1 + p) = (p : Ql p) ^ k * o) ∧ ∃ o : Ol p, e i z - 1 = (p : Ql p) ^ k * o) →
  (∃ m' : Pl F → ℕ, arithmeticGroupOfLevel Rank.r S (fun u => if u = w ∨ u = cP w then iwahoriOrHyperspecialLevel₂ iw Rank.r u else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u Rank.r (m' u)) ≤ ΓM) →
  Ra = Rank.r ^ 2 * (Finset.univ.filter fun τ => OvA ι τ w).card → w ∈ UnitaryTraceFormula.ovP F p → Ra ≤ R →
  Function.Injective τ → (∀ σ, OvA ι σ w ↔ σ ∈ Set.range τ) → (∀ i, IsContinuousExtensionToCompletion ι (τ i) w (e i)) →
  (∀ σ i, 0 ≤ lam σ i + j) → (∀ i, a i = ∑ t, Int.toNat (lam (τ i) t + j)) →
  (∀ i, b i = ∑ t, Int.toNat (lam ((τ i).comp (IsCMField.complexConj F).toRingEquiv.toRingHom) t + j)) →
  ∃ (δM : ℕ) (Wu : unitaryCongruenceSubgroup S J →* Matrix (TensorPowerIndex r a b) (TensorPowerIndex r a b) (Ol p)) (WM : ΓM →* Matrix (Fin δM) (Fin δM) (Ol p))
    (ι₀ : Matrix (TensorPowerIndex r a b) (Fin δM) (Ol p)) (s : ℕ) (Fl : ℕ → Submodule (Ol p) (TensorPowerIndex r a b → Ok p k)) (ew : ℕ → Ol p) (d' : Ol p),
    (∀ γ : unitaryCongruenceSubgroup S J, (Wu γ).map (algebraMap (Ol p) (Ql p)) = tensorPowerRep w e a b (unitaryLocalComponent w (rationalToAdelicUnitary₂ F γ.1))) ∧
    (∀ γ : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F), Wu ⟨γ.1, γ.2.1⟩ * ι₀ = ι₀ * WM (π γ)) ∧
    Function.Injective ((ι₀.map (algebraMap (Ol p) (Ok p k))).mulVecLin) ∧
    Fl 0 = LinearMap.range ((ι₀.map (algebraMap (Ol p) (Ok p k))).mulVecLin.restrictScalars (Ol p)) ∧ Fl s = ⊤ ∧ Monotone Fl ∧
    (∀ i (γ : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)), ∀ v ∈ Fl i, (Wu ⟨γ.1, γ.2.1⟩).map (algebraMap (Ol p) (Ok p k)) *ᵥ v ∈ Fl i) ∧
    (∀ i, ∀ v ∈ Fl (i + 1), (Wu ⟨dd.1, dd.2.1⟩).map (algebraMap (Ol p) (Ok p k)) *ᵥ v - ew (i + 1) • v ∈ Fl i) ∧
    (∀ i (γ : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)), π γ = 1 → ∀ v ∈ Fl (i + 1),
      (Wu ⟨γ.1, γ.2.1⟩).map (algebraMap (Ol p) (Ok p k)) *ᵥ v - v ∈ Fl i) ∧
    (∀ v, (Wu ⟨dd.1, dd.2.1⟩) *ᵥ (ι₀ *ᵥ v) = ew 0 • (ι₀ *ᵥ v)) ∧
    d' * (∏ i ∈ Finset.Icc 1 s, ∏ I ∈ (Finset.univ : Finset (Finset (Fin Ra))), (ew 0 - ew i * uI ^ I.card)) = (p : Ol p) ^ C ∧
    (∀ s' : ℕ, ∃ m' : ℕ, ∀ γ : unitaryCongruenceSubgroup S J, (∀ u ∈ UnitaryTraceFormula.ovP F p, unitaryLocalComponent u (rationalToAdelicUnitary₂ F γ.1) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u (2 * Rank.r) m') →
      ∀ x x', ∃ o : Ol p, Wu γ x x' - (1 : Matrix (TensorPowerIndex r a b) (TensorPowerIndex r a b) (Ol p)) x x' = (p : Ol p) ^ s' * o) ∧
    (∀ (dW : ℕ) (W : ΓM →* Matrix (Fin dW) (Fin dW) (Ol p)), IsLatticeOfWeight ι w (fun τ i => lam τ i + j) ΓM W →
      ∃ (P : Matrix (Fin dW) (Fin δM) (Ol p)) (I : Matrix (Fin δM) (Fin dW) (Ol p)),
        P * I = (p : Matrix (Fin dW) (Fin dW) (Ol p)) ^ c ∧ ∀ γ, WM γ * I = I * W γ ∧ P * WM γ = W γ * P)
def DecTens : Prop := ∀ [Rank] (B : ℕ), ∃ B' : ℕ, ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]
  (ι : Ql p ≃+* ℂ) (k r₀ : ℕ) (S₀ S : Finset (Pl F)) (J : AutomorphicCohomology.LocalLevelFamily F) (w w₀ : Pl F) (r : ℕ) (τ : Fin r → (F →+* ℂ))
  (e : Fin r → (Fv F w →+* Ql p)) (a b : Fin r → ℕ) (lamc : J w₀ →* Multiplicative (ZMod (p ^ k)))
  (X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀)))
  (Wu : AutomorphicCohomology.unitaryCongruenceSubgroup₂ S₀ J →* Matrix (TensorPowerIndex r a b) (TensorPowerIndex r a b) (Ol p))
  (ρA : Representation (Ol p) (AutomorphicCohomology.unitaryCongruenceSubgroup₂ S₀ J) (TensorPowerIndex r a b → ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k))),
  AutomorphicCohomology.LevelShape p S₀ S J → Function.Injective τ → (∀ σ, OvA ι σ w ↔ σ ∈ Set.range τ) → (∀ i, IsContinuousExtensionToCompletion ι (τ i) w (e i)) →
  (∀ i, a i ≤ B ∧ b i ≤ B) → w ∈ S₀ → cP w ∈ S₀ → w₀ ∈ S₀ → w₀ ≠ w → w₀ ≠ cP w →
  AutomorphicCohomology.IsCuspidalType (w := w₀) (n := Rank.r) p k r₀ (J w₀) lamc X → J (cP w₀) = SymplecticTransfer.IntegralGLSubgroup (cP w₀) (Fin (2 * Rank.r)) →
  (∀ γ, (Wu γ).map (algebraMap (Ol p) (Ql p)) = tensorPowerRep w e a b (unitaryLocalComponent w (rationalToAdelicUnitary₂ F γ.1))) →
  (∀ γ (h : unitaryLocalComponent w₀ (rationalToAdelicUnitary₂ F γ.1) ∈ J w₀) x, ρA γ x = fun i => (AdjoinRoot.root _ : ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k)) ^
    (Multiplicative.toAdd (lamc ⟨_, h⟩)).val * ∑ i', algebraMap (Ol p) (ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k)) (Wu γ i i') * x i') →
  ∃ (I : Type) (_ : Fintype I) (l : I → AutomorphicCohomology.UnitaryWeight F) (L : I → ArithmeticGroupCohomology.Level ℂ (UUa F))
    (u : ∀ i, (TensorPowerIndex r a b → ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k)) →ₛₗ[AutomorphicCohomology.toC ι] ((∀ c, Fin ((l i).d c)) → ℂ)),
    AutomorphicCohomology.SupercuspidalTypeDecomposition ι S ρA I l L u ∧ ∀ i σ t, |(l i).a σ t| ≤ B'
def WeightedInteriorShiftingOfInputs : Prop := SiegDatW → WeightedTensorCoefficients → DecTens → InteriorDegreeShiftWeighted → AlphaInj → CupInjL → UnipotentCoefficientComparison → BocksteinFreeCoefficients → (∀ [Rank], AutomorphicCohomology.LiftCW) → IntegralDuality.SiegelStratumInteriorClassExtends →
  IntegralDuality.UnitarySiegelStratum₂ → ResSec → Cmp → GlobalSatakeSiegel → ActExU → SiegelProjectionExists → IntegralDuality.InteriorMapNaturality → IntegralDuality.InteriorCupNaturality → IntegralDuality.FinTop → IntegralDuality.Elem → ConjugationCohomologyEquiv →
  (∀ [Rank], AutomorphicCohomology.FSEx) → AutomorphicCohomology.TwChar → UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms → ∀ n, 0 < n → InteriorTorsionGaloisWeighted n
def trT (p : ℕ) [Fact p.Prime] (n : ℕ) {F : Fld} [NumberField F] [IsCMField F] (S : Finset (Pl F)) : HeckeRingGLAwayS p n S →ₐ[Ol p] HeckeRingGLAwayS p n S :=
  rename fun x => (x.1, x.2.1, !x.2.2)
def cStar (p : ℕ) [Fact p.Prime] (N : ℕ) {F : Fld} [NumberField F] [IsCMField F] (S : Finset (Pl F)) : HeckeRingUnitaryAwayS p N S →ₐ[Ol p] HeckeRingUnitaryAwayS p N S :=
  rename fun x => if h : cP x.1.1 ∉ S ∧ cP (cP x.1.1) ≠ cP x.1.1 then (⟨cP x.1.1, h⟩, x.2) else x
def TrSat : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Finset (Pl F)) (j : ℤ),
  (∀ w, cP w ∈ S ↔ w ∈ S) → ∀ Q, trT p n S (siegelSatake p n S j Q) = siegelSatake p n S (-(n : ℤ) - j) (cStar p (2 * n) S Q)
def ConjFam : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (E₀ : Fld) (N : ℕ)
  (S : Finset (Pl F)) (J : Type) [Fintype J] (x : J → GPt p ι E₀ N S), UnitarySimilitudeShimura.Base F E₀ → (∀ w, cP w ∈ S ↔ w ∈ S) →
  ∃ x' : J → GPt p ι E₀ N S, (∀ Q ∈ galoisPointVanishingIdeal p ι x, cStar p N S Q ∈ galoisPointVanishingIdeal p ι x') ∧
    ∀ (iw : Prop) (B : ℕ) (a : Pl F) i, IsSumOfRACSDCTwists ι iw B a (x i).lam N → IsSumOfRACSDCTwists ι iw B a (x' i).lam N
def WeightedAllDegreesOfInputs : Prop := (∀ n, 0 < n → InteriorTorsionGaloisWeighted n) → TrSat → ConjFam → IntegralDuality.FixedLevelDuality → IntegralDuality.BdK → (∀ n, 0 < n → TGn n) → HochschildSerreIdealPower →
  IntegralDuality.FinTop → IntegralDuality.RelativeLongExactSequence → IntegralDuality.Elem → FlagStd → ConjugationCohomologyEquiv → SphericalOperatorsAct → TwK → AutomorphicCohomology.TwChar → ∀ n, 0 < n → HGw n
end arith
end WeightedShifting
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (IsCoc IsCob headProd)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace LerayHirschCupInjectivity
open DeterminantCocycleKernel

theorem cupProduct_injective_of_lerayHirsch (h1 : TopDegreeLerayHirsch) (h2 : MonoPerm) (h3 : DeterminantCochainIsCocycle) : CupInjL := by
  intro T Λ Γ Q _ _ _ _ π R b q y A e φ M hπ he hy hA hm hv
  let _ : Module Λ M.V := CoboundaryRestriction.scalarModuleVia φ hv
  have hs : ∀ (c : Λ) (x : M.V), c • x = φ c • x := fun _ _ => rfl
  let y' : Γ → Fin R → Λ := fun g i => if i ∈ Set.range e then y g i else 0
  have hy' : ∀ g h, y' (g * h) = y' g + y' h := fun g h => funext fun i => by
    by_cases hi : i ∈ Set.range e
    · simp only [y', if_pos hi, Pi.add_apply]
      rw [hy, Pi.add_apply, row_id _ i (fun i' => hA _ i i' (Or.inl hi))]
    · simp only [y', Pi.add_apply, if_neg hi, add_zero]
  have hmono : ∀ (γ : Fin b → Γ), mono y' e γ = mono y e γ := fun γ => by
    unfold mono
    exact Finset.prod_congr rfl fun k _ => if_pos (Set.mem_range_self k)
  let s : IncreasingSequenceBasis.IncreasingSeq R b := ⟨e, he⟩
  let C : ((Fin q → Q) → M.V) →ₗ[T] ((Fin (b + q) → Γ) → (Rep.res π M).V) :=
    { toFun := fun z => LerayHirschCupCochain.monomialCup (Rep.of (CoboundaryRestriction.changeScalarsRep φ M hs)) s π y' z
      map_add' := fun z w => by
        funext γ
        show φ _ • M.ρ _ (z _ + w _) = φ _ • M.ρ _ (z _) + φ _ • M.ρ _ (w _)
        rw [map_add, smul_add]
      map_smul' := fun t z => by
        funext γ
        show φ _ • M.ρ _ (t • z _) = t • (φ _ • M.ρ _ (z _))
        rw [map_smul, smul_comm] }
  have hC : ∀ z, C z = fun γ => φ (mono y e (fun i => γ (Fin.castAdd q i))) •
      M.ρ (π (headProd γ b)) (z fun i => π (γ (Fin.natAdd b i))) := fun z => funext fun γ => by
    show LerayHirschCupCochain.monomialCup (Rep.of (CoboundaryRestriction.changeScalarsRep φ M hs)) s π y' z γ = _
    unfold LerayHirschCupCochain.monomialCup
    rw [hmono]
    rfl
  obtain ⟨α, hα, -⟩ := CochainMapDescent.exists_desc C
    (fun z hz => (CoboundaryRestriction.isCoc_res_iff_changeScalarsRep φ M hs π _ _).2
      (CupInjectivity.isCoc_monomialCup (Rep.of (CoboundaryRestriction.changeScalarsRep φ M hs)) s π y' hy' z ((CoboundaryRestriction.isCoc_iff_changeScalarsRep φ M hs q z).1 hz)))
    (fun z hz => (CoboundaryRestriction.cob_res φ M hs π _ _).2
      (CupInjectivity.cup_cob (Rep.of (CoboundaryRestriction.changeScalarsRep φ M hs)) s π y' hy' z ((CoboundaryRestriction.cob_q φ M hs q z).1 hz)))
  refine ⟨α, fun x hx => ?_, fun z => ?_⟩
  · obtain ⟨z0, rfl⟩ := ArithmeticGroupCohomology.CupProductInjectivity₂.pi_surj M q x
    obtain ⟨z', e1, e2⟩ := hα z0
    have hz' := (ArithmeticGroupCohomology.CupProductInjectivity₂.pi_zero_iff _ _ z').1 (e2.symm.trans hx)
    rw [e1, hC] at hz'
    have hk := CupProductAnnihilation.kill h1 h2 h3 T Λ Γ Q π R b q y A e φ M hπ he hy hA hm hv _
      (ArithmeticGroupCohomology.CupProductInjectivity₂.d_cocycle M q z0) hz'
    rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, ArithmeticGroupCohomology.CupProductInjectivity₂.pi_zero_iff, map_nsmul]
    exact hk
  · obtain ⟨z', e1, e2⟩ := hα z
    refine ⟨z', fun γ => ?_, e2⟩
    rw [e1, hC]
    rfl

end LerayHirschCupInjectivity
end WeightedShifting
end
end
section
namespace WeightedShifting

theorem cupInjT_of (h1 : TopDegreeLerayHirsch) (h2 : MonoPerm) (h3 : DeterminantCochainIsCocycle) : CupInjT :=
  TopCupProduct.cupInjT_of_topDegreeLerayHirsch h1 h2 h3

theorem cupInjL_of (h1 : TopDegreeLerayHirsch) (h2 : MonoPerm) (h3 : DeterminantCochainIsCocycle) : CupInjL :=
  LerayHirschCupInjectivity.cupProduct_injective_of_lerayHirsch h1 h2 h3

end WeightedShifting
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol)
open IwahoriModel (Rank)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace WeightedShifting.WeightedLevelShape
variable [Rank] {F : Fld} [NumberField F] [IsCMField F]
def principalCongruenceLevel₂ (S : Finset (Pl F)) (m : Pl F → ℕ) : AutomorphicCohomology.LocalLevelFamily F := fun w =>
  if w ∈ S then UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) (m w) else SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))
def lev (S : Finset (Pl F)) (m : Pl F → ℕ) (w₀ : Pl F) (J₀ : Subgroup (AutomorphicComparison.GLv (Fin (2 * Rank.r)) w₀)) : AutomorphicCohomology.LocalLevelFamily F :=
  Function.update (fun w => if w = cP w₀ then SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) else principalCongruenceLevel₂ S m w) w₀ J₀
variable {S : Finset (Pl F)} {m : Pl F → ℕ} {w₀ : Pl F} {J₀ : Subgroup (AutomorphicComparison.GLv (Fin (2 * Rank.r)) w₀)}
theorem lev_w0 : lev S m w₀ J₀ w₀ = J₀ := by simp [lev]
theorem lev_ne {w : Pl F} (h : w ≠ w₀) : lev S m w₀ J₀ w = if w = cP w₀ then SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) else principalCongruenceLevel₂ S m w := by
  simp [lev, h]
theorem lev_c (hc : cP w₀ ≠ w₀) : lev S m w₀ J₀ (cP w₀) = SymplecticTransfer.IntegralGLSubgroup (cP w₀) (Fin (2 * Rank.r)) := by
  rw [lev_ne hc, if_pos rfl]
theorem lev_other {w : Pl F} (h : w ≠ w₀) (h' : w ≠ cP w₀) : lev S m w₀ J₀ w = principalCongruenceLevel₂ S m w := by
  rw [lev_ne h, if_neg h']
theorem cc (w : Pl F) : cP (cP w) = w := AutomorphyLiftingStatement.cPl_cPl w
theorem lev_off (hw₀S : w₀ ∈ S) {w : Pl F} (hw : w ∉ S) : lev S m w₀ J₀ w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := by
  have h : w ≠ w₀ := fun e => hw (e ▸ hw₀S)
  rw [lev_ne h]
  split_ifs with h'
  · rfl
  · simp [principalCongruenceLevel₂, hw]
theorem lev_loc (hw₀S : w₀ ∈ S) (hJ₀o : IsOpen (J₀ : Set (AutomorphicComparison.GLv (Fin (2 * Rank.r)) w₀)))
    (hJ₀ : J₀ ≤ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₀ (2 * Rank.r) (m w₀)) (w : Pl F) :
    IsOpen (lev S m w₀ J₀ w : Set (AutomorphicComparison.GLv (Fin (2 * Rank.r)) w)) ∧ lev S m w₀ J₀ w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := by
  by_cases h : w = w₀
  · subst h
    rw [lev_w0]
    exact ⟨hJ₀o, hJ₀.trans (UnitaryTraceFormula.LocalRepresentationTraces.principalCongruenceSubgroup_le_maximalCompact₂ UnitaryTraceFormula.os0 _)⟩
  · rw [lev_ne h]
    split_ifs with h'
    · exact ⟨SymplecticTransfer.integralGLSubgroup_open, le_rfl⟩
    · unfold principalCongruenceLevel₂
      split_ifs with h''
      · exact ⟨UnitaryTraceFormula.LocalRepresentationTraces.isOpen_principalCongruenceSubgroup₃ UnitaryTraceFormula.os0 _, UnitaryTraceFormula.LocalRepresentationTraces.principalCongruenceSubgroup_le_maximalCompact₂ UnitaryTraceFormula.os0 _⟩
      · exact ⟨SymplecticTransfer.integralGLSubgroup_open, le_rfl⟩
theorem shp {p : ℕ} [Fact p.Prime] (k : ℕ) (hk : 0 < k) (hN : NeatInteriorStatements.DeepAtPLevelNeat) (hsp : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S)
    (hov : UnitaryTraceFormula.ovP F p ⊆ S) (hw₀ : w₀ ∈ UnitaryTraceFormula.ovP F p) (hdeep : ∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w)
    (hJ₀o : IsOpen (J₀ : Set (AutomorphicComparison.GLv (Fin (2 * Rank.r)) w₀))) (hJ₀ : J₀ ≤ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₀ (2 * Rank.r) (m w₀)) :
    AutomorphicCohomology.LevelShape p S S (lev S m w₀ J₀) := by
  have hw₀S : w₀ ∈ S := hov hw₀
  refine ⟨⟨lev_loc hw₀S hJ₀o hJ₀, S.finite_toSet.subset fun w hw => ?_⟩, fun w hw => lev_off hw₀S hw, hsp,
    subset_rfl, fun w => ⟨fun h => ?_, fun h => (hsp w h).2⟩, hov, ?_⟩
  · by_contra hS
    exact hw (lev_off hw₀S hS)
  · have := (hsp _ h).2
    rwa [cc] at this
  · refine hN F p k _ m hk (fun w hw => (hsp w (hov hw)).1) hdeep fun w hw => ?_
    have hc : cP w₀ ≠ w₀ := (hsp w₀ hw₀S).1
    by_cases h : w = w₀
    · subst h
      left
      rw [lev_w0]
      exact hJ₀
    · by_cases h' : w = cP w₀
      · subst h'
        right
        rw [cc, lev_w0]
        exact hJ₀
      · left
        rw [lev_other h h']
        unfold principalCongruenceLevel₂
        rw [if_pos (show w ∈ S from hov hw)]
end WeightedShifting.WeightedLevelShape
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol)
open IwahoriModel (Rank)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace WeightedShifting.WeightedLevelActions
variable [Rank] {F : Fld} [NumberField F] [IsCMField F]
theorem unitaryLevel_eq_of_integral_off {p : ℕ} [Fact p.Prime] {S : Finset (Pl F)} {J : AutomorphicCohomology.LocalLevelFamily F}
    (h : ∀ w ∉ S, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) : AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S J = hyperspecialUnitaryLevel p S := by
  unfold AutomorphicCohomology.unitaryLevelAwayFrom hyperspecialUnitaryLevel
  congr 2
  funext w
  split_ifs with hw
  · rfl
  · exact h w hw
theorem cuspidalType_congr {w : Pl F} {p k r₀ : ℕ} {J₁ J₂ : Subgroup (AutomorphicComparison.GLv (Fin (2 * Rank.r)) w)} (h : J₁ = J₂)
    {X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w))}
    (hx : ∃ lam, AutomorphicCohomology.IsCuspidalType (w := w) (n := Rank.r) p k r₀ J₂ lam X) : ∃ lam, AutomorphicCohomology.IsCuspidalType (w := w) (n := Rank.r) p k r₀ J₁ lam X := by
  subst h
  exact hx
def cmpHom {S : Finset (Pl F)} {J : AutomorphicCohomology.LocalLevelFamily F} {w₀ : Pl F} (hw : w₀ ∈ S) : AutomorphicCohomology.unitaryCongruenceSubgroup₂ S J →* J w₀ :=
  MonoidHom.codRestrict (((IwahoriModel.VH.unitaryLocalComponent w₀).comp (IwahoriModel.VH.rationalToAdelicUnitary₂ F)).comp (AutomorphicCohomology.unitaryCongruenceSubgroup₂ S J).subtype) (J w₀) fun γ => by
    have h := γ.2
    simp only [AutomorphicCohomology.unitaryCongruenceSubgroup₂, Subgroup.mem_iInf] at h
    exact h w₀ hw
theorem hasImagQuadraticSplitAtTwo_of_base₂ {E₀ : Fld} (h : UnitarySimilitudeShimura.Base F E₀) : MiddleDegreeVanishing.HasImagQuadraticSplitAtTwo F := by
  obtain ⟨d, δ, hd, hδ, e⟩ := h.two
  refine ⟨d, ⟨δ, h.le hδ⟩, hd, ?_⟩
  apply Subtype.ext
  simpa using e
theorem conjugatePlace_mem_placesAbove {p : ℕ} {w : Pl F} (h : w ∈ UnitaryTraceFormula.ovP F p) : cP w ∈ UnitaryTraceFormula.ovP F p := (UnitarySimilitudeShimura.E.nat_mem_cPl w p).2 h
theorem exists_w0 {p : ℕ} (hp : p.Prime) {S : Finset (Pl F)} (hov : UnitaryTraceFormula.ovP F p ⊆ S) (m : Pl F → ℕ) :
    ∃ w₀ ∈ UnitaryTraceFormula.ovP F p, ∀ w ∈ UnitaryTraceFormula.ovP F p, m w ≤ m w₀ := by
  obtain ⟨v, hv⟩ := DedekindConjecture.deg1.exists_place (F := F) hp
  have hne : (S.filter (· ∈ UnitaryTraceFormula.ovP F p)).Nonempty := ⟨v, Finset.mem_filter.2 ⟨hov hv, hv⟩⟩
  obtain ⟨w₀, hw₀, hmax⟩ := Finset.exists_max_image _ m hne
  exact ⟨w₀, (Finset.mem_filter.1 hw₀).2, fun w hw => hmax w (Finset.mem_filter.2 ⟨hov hw, hw⟩)⟩
def satakePullbackAction {p : ℕ} [Fact p.Prime] {S : Finset (Pl F)} (a : (hyperspecialAwayLevel p Rank.r S).Act (HeckeRingGLAwayS p Rank.r S)) :
    (hyperspecialAwayLevel p Rank.r S).Act (HeckeRingUnitaryAwayS p (2 * Rank.r) S) where
  op t := a.op (siegelSatake p Rank.r S 0 t)
  mem t := a.mem _
  add s t := by rw [map_add]; exact a.add _ _
  mul s t := by rw [map_mul]; exact a.mul _ _
  alg s := by rw [AlgHom.commutes]; exact a.alg s
theorem exists_act_of_level_eq {Λ 𝒢 T : Type} [CommRing Λ] [Group 𝒢] [CommRing T] [Algebra Λ T] {L L' : ArithmeticGroupCohomology.Level Λ 𝒢} (h : L = L')
    (P : (M : ArithmeticGroupCohomology.Level Λ 𝒢) → M.Act T → Prop) (a : L'.Act T) (ha : P L' a) : ∃ a' : L.Act T, P L a' := by
  subst h
  exact ⟨a, ha⟩
end WeightedShifting.WeightedLevelActions
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace TensorIndexCount
variable {R : Type} [CommRing R] {N n : ℕ}
def cnt (top : Fin n → Fin N → Prop) (c : Fin n → ℕ) (I : ∀ l, Fin (c l) → Fin N) : ℕ :=
  ∑ l, (Finset.univ.filter fun t => ¬ top l (I l t)).card
theorem tprod_apply (X : Fin n → Matrix (Fin N) (Fin N) R) (c : Fin n → ℕ) (I J : ∀ l, Fin (c l) → Fin N) :
    tprod X c I J = ∏ l, ∏ t, X l (I l t) (J l t) := rfl
theorem fac_ne {X : Fin n → Matrix (Fin N) (Fin N) R} {c : Fin n → ℕ} {I J : ∀ l, Fin (c l) → Fin N}
    (h : tprod X c I J ≠ 0) (l : Fin n) (t : Fin (c l)) : X l (I l t) (J l t) ≠ 0 := by
  intro h0
  apply h
  rw [tprod_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ l) (Finset.prod_eq_zero (Finset.mem_univ t) h0)
theorem filt_sub {X : Fin n → Matrix (Fin N) (Fin N) R} {top : Fin n → Fin N → Prop}
    (H1 : ∀ l i j, X l i j ≠ 0 → top l j → top l i) {c : Fin n → ℕ} {I J : ∀ l, Fin (c l) → Fin N}
    (h : tprod X c I J ≠ 0) (l : Fin n) :
    (Finset.univ.filter fun t => ¬ top l (I l t)) ⊆ Finset.univ.filter fun t => ¬ top l (J l t) := fun t ht => by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  exact fun hj => ht (H1 l _ _ (fac_ne h l t) hj)
theorem cnt_le {X : Fin n → Matrix (Fin N) (Fin N) R} {top : Fin n → Fin N → Prop}
    (H1 : ∀ l i j, X l i j ≠ 0 → top l j → top l i) {c : Fin n → ℕ} {I J : ∀ l, Fin (c l) → Fin N}
    (h : tprod X c I J ≠ 0) : cnt top c I ≤ cnt top c J :=
  Finset.sum_le_sum fun l _ => Finset.card_le_card (filt_sub H1 h l)
theorem top_iff {X : Fin n → Matrix (Fin N) (Fin N) R} {top : Fin n → Fin N → Prop}
    (H1 : ∀ l i j, X l i j ≠ 0 → top l j → top l i) {c : Fin n → ℕ} {I J : ∀ l, Fin (c l) → Fin N}
    (h : tprod X c I J ≠ 0) (he : cnt top c I = cnt top c J) (l : Fin n) (t : Fin (c l)) :
    top l (I l t) ↔ top l (J l t) := by
  have hc := (Finset.sum_eq_sum_iff_of_le (fun l _ => Finset.card_le_card (filt_sub H1 h l))).1 he l (Finset.mem_univ _)
  have heq := Finset.eq_of_subset_of_card_le (filt_sub H1 h l) hc.ge
  constructor
  · intro hi
    by_contra hj
    have ht : t ∈ Finset.univ.filter fun t => ¬ top l (J l t) := by simp [hj]
    rw [← heq] at ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    exact ht hi
  · exact H1 l _ _ (fac_ne h l t)
theorem tprod_blk {X : Fin n → Matrix (Fin N) (Fin N) R} {top : Fin n → Fin N → Prop}
    (H1 : ∀ l i j, X l i j ≠ 0 → top l j → top l i)
    (H2 : ∀ l i j, (top l i ↔ top l j) → X l i j = if i = j then 1 else 0) {c : Fin n → ℕ}
    {I J : ∀ l, Fin (c l) → Fin N} (he : cnt top c I = cnt top c J) : tprod X c I J = if I = J then 1 else 0 := by
  by_cases hIJ : I = J
  · subst hIJ
    rw [if_pos rfl, tprod_apply]
    exact Finset.prod_eq_one fun l _ => Finset.prod_eq_one fun t _ => by rw [H2 l _ _ Iff.rfl, if_pos rfl]
  · rw [if_neg hIJ]
    by_contra h
    apply hIJ
    funext l t
    have := fac_ne h l t
    rw [H2 l _ _ (top_iff H1 h he l t)] at this
    by_contra hne
    exact this (if_neg hne)
theorem tprod_diag {X : Fin n → Matrix (Fin N) (Fin N) R} (H : ∀ l i j, i ≠ j → X l i j = 0) {c : Fin n → ℕ}
    (I J : ∀ l, Fin (c l) → Fin N) : tprod X c I J = if I = J then ∏ l, ∏ t, X l (I l t) (I l t) else 0 := by
  split_ifs with hIJ
  · subst hIJ; rfl
  · by_contra h
    apply hIJ
    funext l t
    by_contra hne
    exact fac_ne h l t (H l _ _ hne)
theorem diag_rel {X : Fin n → Matrix (Fin N) (Fin N) R} {top : Fin n → Fin N → Prop} (α β P Q : Fin n → R)
    (hX : ∀ l i, X l i i = if top l i then α l else β l) (hr : ∀ l i, ¬ top l i → β l * P l = α l * Q l) {c : Fin n → ℕ}
    (I : ∀ l, Fin (c l) → Fin N) :
    (∏ l, ∏ t, X l (I l t) (I l t)) * ∏ l, ∏ t, (if top l (I l t) then 1 else P l) =
      (∏ l, ∏ t : Fin (c l), α l) * ∏ l, ∏ t, (if top l (I l t) then 1 else Q l) := by
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => Finset.prod_congr rfl fun t _ => ?_
  rw [hX]
  by_cases h : top l (I l t)
  · simp [h]
  · simp only [h, if_false]; exact hr l _ h
theorem cnt_le_sum (top : Fin n → Fin N → Prop) (c : Fin n → ℕ) (I : ∀ l, Fin (c l) → Fin N) :
    cnt top c I ≤ ∑ l, c l :=
  Finset.sum_le_sum fun l _ => (Finset.card_filter_le _ _).trans (by simp)
theorem prod_ite_pow {S : Type} [CommMonoid S] (top : Fin n → Fin N → Prop) (c : Fin n → ℕ)
    (I : ∀ l, Fin (c l) → Fin N) (u : S) :
    ∏ l, ∏ t : Fin (c l), (if top l (I l t) then 1 else u) = u ^ cnt top c I := by
  unfold cnt
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
theorem sum_append {r : ℕ} (a b : Fin r → ℕ) : ∑ l, Fin.append a b l = ∑ i, (a i + b i) := by
  rw [Fin.sum_univ_add, Finset.sum_add_distrib]
  simp only [Fin.append_left, Fin.append_right]
theorem tprod_sub {M : ℕ} (X : Fin n → Matrix (Fin N) (Fin N) R) (c : Fin n → ℕ) (φ : Fin n → Fin M → Fin N)
    (K K' : ∀ l, Fin (c l) → Fin M) :
    tprod X c (fun l t => φ l (K l t)) (fun l t => φ l (K' l t)) = tprod (fun l => (X l).submatrix (φ l) (φ l)) c K K' := rfl
theorem cnt_zero {M : ℕ} (top : Fin n → Fin N → Prop) (c : Fin n → ℕ) (φ : Fin n → Fin M → Fin N)
    (h : ∀ l a, top l (φ l a)) (K : ∀ l, Fin (c l) → Fin M) : cnt top c (fun l t => φ l (K l t)) = 0 := by
  unfold cnt; simp [h]
theorem cnt_top {M : ℕ} (top : Fin n → Fin N → Prop) (c : Fin n → ℕ) (φ : Fin n → Fin M → Fin N)
    (h : ∀ l a, ¬ top l (φ l a)) (K : ∀ l, Fin (c l) → Fin M) : cnt top c (fun l t => φ l (K l t)) = ∑ l, c l := by
  unfold cnt; simp [h]
theorem all_top {top : Fin n → Fin N → Prop} {c : Fin n → ℕ} {I : ∀ l, Fin (c l) → Fin N} (h : cnt top c I = 0)
    (l : Fin n) (t : Fin (c l)) : top l (I l t) := by
  by_contra ht
  have h0 := (Finset.sum_eq_zero_iff.1 h) l (Finset.mem_univ _)
  rw [Finset.card_eq_zero] at h0
  have : t ∈ Finset.univ.filter fun t => ¬ top l (I l t) := by simp [ht]
  rw [h0] at this
  simp at this
theorem not_top_of_sum_le_count {top : Fin n → Fin N → Prop} {c : Fin n → ℕ} {I : ∀ l, Fin (c l) → Fin N}
    (h : ∑ l, c l ≤ cnt top c I) (l : Fin n) (t : Fin (c l)) : ¬ top l (I l t) := by
  have hle : ∀ l ∈ Finset.univ, (Finset.univ.filter fun t => ¬ top l (I l t)).card ≤ c l :=
    fun l _ => (Finset.card_filter_le _ _).trans (by simp)
  have he := (Finset.sum_eq_sum_iff_of_le hle).1 (le_antisymm (Finset.sum_le_sum hle) h) l (Finset.mem_univ _)
  have hu : (Finset.univ.filter fun t => ¬ top l (I l t)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [he, Fintype.card_fin])
  have : t ∈ Finset.univ.filter fun t => ¬ top l (I l t) := by rw [hu]; exact Finset.mem_univ _
  simpa using this
theorem ex_pre {M : ℕ} {P : Fin n → Fin N → Prop} (φ : Fin n → Fin M → Fin N) (hs : ∀ l i, P l i → ∃ a, φ l a = i)
    {c : Fin n → ℕ} {I : ∀ l, Fin (c l) → Fin N} (h : ∀ l t, P l (I l t)) : ∃ K : ∀ l, Fin (c l) → Fin M,
    I = fun l t => φ l (K l t) := by
  choose f hf using hs
  exact ⟨fun l t => f l (I l t) (h l t), funext fun l => funext fun t => (hf l _ (h l t)).symm⟩
theorem diag_const {X : Fin n → Matrix (Fin N) (Fin N) R} {top : Fin n → Fin N → Prop} (α β : Fin n → R)
    (hX : ∀ l i, X l i i = if top l i then α l else β l) {c : Fin n → ℕ} {I J : ∀ l, Fin (c l) → Fin N}
    (h : ∀ l t, top l (I l t) ↔ top l (J l t)) : ∏ l, ∏ t, X l (I l t) (I l t) = ∏ l, ∏ t, X l (J l t) (J l t) :=
  Finset.prod_congr rfl fun l _ => Finset.prod_congr rfl fun t _ => by rw [hX, hX, if_congr (h l t) rfl rfl]
end TensorIndexCount
end WeightedShifting
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLq)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUq rationalToAdelicUnitary₂ unitaryLocalComponent siegel)
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace BlockIndexEntries
variable [Rank] {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F]
def fst (a : Fin Rank.r) : Fin (2 * Rank.r) := IwahoriModel.VH.ix4 (Sum.inl a)
def sec (a : Fin Rank.r) : Fin (2 * Rank.r) := IwahoriModel.VH.ix4 (Sum.inr (Fin.rev a))
theorem fst_lt (a : Fin Rank.r) : (fst a).val < Rank.r := by simp [fst, IwahoriModel.VH.ix4]
theorem sec_ge (a : Fin Rank.r) : ¬ (sec a).val < Rank.r := by simp [sec, IwahoriModel.VH.ix4]
theorem fst_inj : Function.Injective (fst : Fin Rank.r → Fin (2 * Rank.r)) := fun a b h =>
  Sum.inl_injective (IwahoriModel.VH.ix4.injective h)
theorem sec_inj : Function.Injective (sec : Fin Rank.r → Fin (2 * Rank.r)) := fun a b h =>
  Fin.rev_injective (Sum.inr_injective (IwahoriModel.VH.ix4.injective h))
theorem fst_surj {i : Fin (2 * Rank.r)} (h : i.val < Rank.r) : ∃ a, fst a = i := by
  obtain ⟨s, rfl⟩ := IwahoriModel.VH.ix4.surjective i
  rcases s with a | a
  · exact ⟨a, rfl⟩
  · exact absurd h (by simpa [sec, Fin.rev_rev] using sec_ge (Fin.rev a))
theorem sec_surj {i : Fin (2 * Rank.r)} (h : ¬ i.val < Rank.r) : ∃ a, sec a = i := by
  obtain ⟨s, rfl⟩ := IwahoriModel.VH.ix4.surjective i
  rcases s with a | a
  · exact absurd (fst_lt a) h
  · exact ⟨Fin.rev a, by simp [sec, Fin.rev_rev]⟩
theorem g_low (w : Pl F) (x : UUq F) (hx : x ∈ siegel F) (i j : Fin (2 * Rank.r)) (hi : ¬ i.val < Rank.r)
    (hj : j.val < Rank.r) : (unitaryLocalComponent w (rationalToAdelicUnitary₂ F x)).val i j = 0 := by
  obtain ⟨a, rfl⟩ := sec_surj hi
  obtain ⟨b, rfl⟩ := fst_surj hj
  rw [sec, fst, LeviSectionEntries.component_entry_blockIndex]
  have h0 : (UnitaryLift.mat x).toBlocks₂₁ = 0 := hx
  have h2 : UnitaryLift.mat x (Sum.inr (Fin.rev a)) (Sum.inl b) = 0 := by
    have := congrFun (congrFun h0 (Fin.rev a)) b
    simpa [Matrix.toBlocks₂₁] using this
  rw [h2, map_zero]
theorem component_fst_entry (w : Pl F) (x : UUq F) (a b : Fin Rank.r) :
    (unitaryLocalComponent w (rationalToAdelicUnitary₂ F x)).val (fst a) (fst b) = AdelicSymplecticBasics.toV w (UnitaryLift.mat x (.inl a) (.inl b)) := LeviSectionEntries.component_entry_blockIndex w x _ _
theorem component_snd_entry (w : Pl F) (x : UUq F) (a b : Fin Rank.r) :
    (unitaryLocalComponent w (rationalToAdelicUnitary₂ F x)).val (sec a) (sec b) = AdelicSymplecticBasics.toV w (star (UnitaryLift.mat x⁻¹ (.inl (Fin.rev b)) (.inl (Fin.rev a)))) := by
  rw [sec, sec, LeviSectionEntries.component_entry_blockIndex, ← LeviSectionEntries.inv_entry_inr_inr, inv_inv]
theorem localComponent_rational_inv (w : Pl F) (x : UUq F) : (unitaryLocalComponent w (rationalToAdelicUnitary₂ F x))⁻¹ = unitaryLocalComponent w (rationalToAdelicUnitary₂ F x⁻¹) := by
  simp [map_inv]
theorem unitaryComponent_apply_of_identity_blocks (w : Pl F) (y : UUq F) (hq : ∀ i j, UnitaryLift.mat y (.inl i) (.inl j) = (1 : Matrix (Fin Rank.r) (Fin Rank.r) F) i j)
    (hq' : ∀ i j, UnitaryLift.mat y⁻¹ (.inl i) (.inl j) = (1 : Matrix (Fin Rank.r) (Fin Rank.r) F) i j) (i j : Fin (2 * Rank.r))
    (hij : i.val < Rank.r ↔ j.val < Rank.r) : (unitaryLocalComponent w (rationalToAdelicUnitary₂ F y)).val i j = if i = j then 1 else 0 := by
  by_cases hi : i.val < Rank.r
  · obtain ⟨a, rfl⟩ := fst_surj hi
    obtain ⟨b, rfl⟩ := fst_surj (hij.1 hi)
    rw [component_fst_entry, hq]
    by_cases hab : a = b
    · subst hab; simp [Matrix.one_apply]
    · simp [Matrix.one_apply, hab, fst_inj.ne hab]
  · obtain ⟨a, rfl⟩ := sec_surj hi
    obtain ⟨b, rfl⟩ := sec_surj (fun h => hi (hij.2 h))
    rw [component_snd_entry, hq']
    by_cases hab : a = b
    · subst hab; simp [Matrix.one_apply]
    · have : Fin.rev b ≠ Fin.rev a := fun h => hab (Fin.rev_injective h).symm
      simp [Matrix.one_apply, this, sec_inj.ne hab]
end BlockIndexEntries
end WeightedShifting
end
end
