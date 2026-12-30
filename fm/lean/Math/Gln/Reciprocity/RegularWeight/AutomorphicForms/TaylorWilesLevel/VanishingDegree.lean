import Gln.Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.ResidualCohomologyFinite
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.LevelCochains.FunctionSpaces
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.TransferInvariance
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL localToAdelicGL prodGL IsLev IsTorsionFreeLevel Level)
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (OE)
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace IntegralDuality.TaylorWilesLevelVanishing
variable {L : Fld} [NumberField L] {m : ℕ}

theorem cmp_loc (w : Pl L) (x : GL (Fin m) (Fv L w)) : localComponentGL w (localToAdelicGL w x) = x :=
  Units.ext (Matrix.ext fun _ _ => AutomorphicRepresentationsGL.ev_update_self _ _ _)

theorem cmp_loc_ne {w w' : Pl L} (h : w' ≠ w) (x : GL (Fin m) (Fv L w)) : localComponentGL w' (localToAdelicGL w x) = 1 :=
  Units.ext (Matrix.ext fun a b => (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (by
    simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev w')]))

def depthOneCongruenceLevel (J : NormFunctor.LvJ L m) (P : Set (Pl L)) : NormFunctor.LvJ L m := fun w => if w ∈ P then J w ⊓ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m 1 else J w

theorem depthOneCongruenceLevel_le (J : NormFunctor.LvJ L m) (P : Set (Pl L)) (w : Pl L) : depthOneCongruenceLevel J P w ≤ J w := by
  unfold depthOneCongruenceLevel; split_ifs
  · exact inf_le_left
  · exact le_rfl

theorem isLev_depthOneCongruenceLevel {J : NormFunctor.LvJ L m} {P : Set (Pl L)} (hJ : IsLev J) (hP : P.Finite) : IsLev (depthOneCongruenceLevel J P) := by
  refine ⟨fun w => ⟨?_, (depthOneCongruenceLevel_le J P w).trans (hJ.1 w).2⟩, (hJ.2.union hP).subset fun w hw => ?_⟩
  · unfold depthOneCongruenceLevel; split_ifs
    · rw [Subgroup.coe_inf]; exact (hJ.1 w).1.inter ((UnitaryTraceFormula.os0 L w m).2.2.2.2.2.1 1).1
    · exact (hJ.1 w).1
  · simp only [Set.mem_ofPred_eq] at hw
    by_cases h : w ∈ P
    · exact Or.inr h
    · left; show J w ≠ _; unfold depthOneCongruenceLevel at hw; rwa [if_neg h] at hw

end IntegralDuality.TaylorWilesLevelVanishing

namespace IntegralDuality.TaylorWilesLevelVanishing
variable {L : Fld} [NumberField L] {m : ℕ}

theorem one_lt_qv₂ (w : Pl L) : 1 < SymplecticTransfer.qv w := by
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot
  have h1 : Ideal.absNorm w.asIdeal ≠ 1 := by rw [Ne, Ideal.absNorm_eq_one_iff]; exact w.isPrime.ne_top
  unfold SymplecticTransfer.qv; exact_mod_cast (by omega : 1 < Ideal.absNorm w.asIdeal)

theorem v_lt {w : Pl L} {x : Fv L w} (h : ‖x‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ 1) : Valued.v x < 1 := by
  have : ‖x‖ < 1 := lt_of_le_of_lt h (by rw [pow_one]; exact inv_lt_one_of_one_lt₀ (one_lt_qv₂ w))
  exact (Valued.toNormedField.norm_lt_one_iff).1 this

theorem mem_iwahoriPowerSubgroup_of_mem_Km_one {w : Pl L} {g : GL (Fin m) (Fv L w)} (M : ℕ) (hg : g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m 1) : g ∈ NormFunctor.IwahoriPowerSubgroup (v := w) m M := by
  have := (((UnitaryTraceFormula.os0 L w m).2.2.2.2.2.1 1).2.2.1 g).1 hg
  exact NormFunctor.HeckeFixedSubmoduleBasics.mem_iwahoriPowerSubgroup_of_congr_one fun i j => v_lt (this.2 i j)

end IntegralDuality.TaylorWilesLevelVanishing

namespace IntegralDuality.TaylorWilesLevelVanishing
variable {L : Fld} [NumberField L] {m : ℕ}

theorem valued_entry_le_one_of_mem_Kx {v : Pl L} {g : GL (Fin m) (Fv L v)} (hg : g ∈ TameTaylorWilesSystems.Kx v m) (i j : Fin m) : Valued.v (g.val i j) ≤ 1 :=
  ((((TameTaylorWilesSystems.finIdx L v m (fun _ => 0) (fun _ => 0) 1).2.1 g).1 hg).1 i j).1

theorem dia_neg_one_notMem_Kx {v : Pl L} {ϖ : (Fv L v)ˣ} (hϖ : TameTaylorWilesSystems.Unif ϖ) (hm : 0 < m) :
    TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ (fun _ : Fin m => (-1 : ℤ)) ∉ TameTaylorWilesSystems.Kx v m := by
  intro h
  have := valued_entry_le_one_of_mem_Kx h ⟨0, hm⟩ ⟨0, hm⟩
  simp only [TameTaylorWilesSystems.uniformiserDiagonal₂, Matrix.diagonal_apply_eq, zpow_neg, zpow_one, Units.val_inv_eq_inv_val, map_inv₀] at this
  rw [hϖ] at this
  exact absurd this (by decide)

end IntegralDuality.TaylorWilesLevelVanishing

namespace IntegralDuality.TaylorWilesLevelVanishing
variable {L : Fld} [NumberField L] {m : ℕ}

theorem place_not_mem_ovP {l : ℕ} {J : NormFunctor.LvJ L m} {q : ℕ} {w : Fin q → Pl L} (D : NormFunctor.HyperspecialFactorData w m (GLa L m) (NormFunctor.levelAwayFromPrime l J))
    (hp : ∀ g i, D.p g i = localComponentGL (w i) g) (ϖ : ∀ i, (Fv L (w i))ˣ) (hϖ : ∀ i, TameTaylorWilesSystems.Unif (ϖ i)) (hm : 0 < m) (i : Fin q) :
    w i ∉ UnitaryTraceFormula.ovP L l := by
  intro h
  have hu : localToAdelicGL (w i) (TameTaylorWilesSystems.uniformiserDiagonal₂ (ϖ i) (fun _ : Fin m => (-1 : ℤ))) ∈ NormFunctor.levelAwayFromPrime l J := by
    rw [NormFunctor.levelAwayFromPrime, NeatLevelFiniteCohomology.mem_prod]
    intro w'
    by_cases e : w' = w i
    · subst e; rw [if_pos h]; exact Subgroup.mem_top _
    · rw [cmp_loc_ne e]; exact one_mem _
  have hk := (Subgroup.mem_pi _).1 (D.pK _ hu) i (Set.mem_univ _)
  rw [hp, cmp_loc] at hk
  exact dia_neg_one_notMem_Kx (hϖ i) hm hk

theorem lev_le {l : ℕ} {J : NormFunctor.LvJ L m} {q : ℕ} {w : Fin q → Pl L} (D : NormFunctor.HyperspecialFactorData w m (GLa L m) (NormFunctor.levelAwayFromPrime l J))
    (hp : ∀ g i, D.p g i = localComponentGL (w i) g) (hw : ∀ i, w i ∉ UnitaryTraceFormula.ovP L l) (M : ℕ) :
    NormFunctor.levelAwayFromPrime l (depthOneCongruenceLevel J (Set.range w)) ≤ D.lev (NormFunctor.IwahoriPowerSubgroupPi w m M) := by
  intro g hg
  rw [NormFunctor.levelAwayFromPrime, NeatLevelFiniteCohomology.mem_prod] at hg
  refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
  · show g ∈ NormFunctor.levelAwayFromPrime l J
    rw [NormFunctor.levelAwayFromPrime, NeatLevelFiniteCohomology.mem_prod]
    intro w'
    have := hg w'
    try dsimp only at this ⊢
    split_ifs at this ⊢
    · exact this
    · exact depthOneCongruenceLevel_le J _ w' this
  · show D.p g ∈ NormFunctor.IwahoriPowerSubgroupPi w m M
    refine (Subgroup.mem_pi _).2 fun i _ => ?_
    have := hg (w i)
    try dsimp only at this
    rw [if_neg (hw i), depthOneCongruenceLevel, if_pos ⟨i, rfl⟩] at this
    rw [hp]
    exact mem_iwahoriPowerSubgroup_of_mem_Km_one M this.2

end IntegralDuality.TaylorWilesLevelVanishing

namespace IntegralDuality.TaylorWilesLevelVanishing
variable {L : Fld} [NumberField L] [NumberField.IsCMField L] {m : ℕ}

theorem geo_at (hG : GeneralLinearGeometricData) (hP : PartGL) (hS : GeometricDatumSLevel) {l : ℕ} (hm : 0 < m) {J : NormFunctor.LvJ L m} {S : Finset (Pl L)}
    (hJ : NormFunctor.IsHyperspecialOutsideLevel l J S) {K' : Subgroup (GLa L m)} (hK' : K' ≤ NormFunctor.levelAwayFromPrime l J) (J' : NormFunctor.LvJ L m) (hJ'l : IsLev J')
    (hJ' : NormFunctor.levelAwayFromPrime l J' ≤ K') : ∃ (Yt : Type) (_ : MulAction (NormFunctor.levelArithmeticSubgroup l J) Yt) (𝒮 : InvariantDownwardFamily (NormFunctor.levelArithmeticSubgroup l J) Yt),
      HasGeo (NormFunctor.arithmeticSubgroupEmbedding l J) K' 𝒮 (Fintype.card (AutomorphicRepresentationsGL.CP L) * m ^ 2 - 1) := by
  obtain ⟨e, hc0, hi, hcm, -⟩ := hP L m (S.filter (· ∈ UnitaryTraceFormula.ovP L l))
  have hc : ∀ g w, localComponentGL w (e g) = if w ∈ UnitaryTraceFormula.ovP L l then localComponentGL w g else 1 := by
    intro g w
    rw [hc0]
    by_cases hw : w ∈ UnitaryTraceFormula.ovP L l
    · rw [if_pos (Finset.mem_filter.2 ⟨hJ.ell w hw, hw⟩), if_pos hw]
    · rw [if_neg (fun h => hw (Finset.mem_filter.1 h).2), if_neg hw]
  have hgeo := hG L m (NeatLevelFiniteCohomology.projectionSplitLevel e hi hcm J K') hm (NeatLevelFiniteCohomology.levGL_projectionSplitLevel e hc hJ.lev hK' J' hJ'l hJ')
    (NeatLevelFiniteCohomology.neat_kernelLevel e hc hK' hJ.neat)
  exact ⟨_, _, _, hS (GLq L m) (GLa L m) (RepresentationLines (stdRep L (Fin m))) (RepresentationLines (stdRep L (Fin m))) (rationalToAdelicGL₅ L m) _ K'
    (NormFunctor.levelArithmeticSubgroup l J) e _ (((InvariantSubspaceFamily.prop (stdRep L (Fin m))).spanDownwardFamily).comap (NormFunctor.levelArithmeticSubgroup l J).subtype id fun _ _ => rfl) _ id
    (NeatLevelFiniteCohomology.spart e hc J' hJ') Function.bijective_id (fun _ _ => rfl) (fun _ => Iff.rfl) hgeo⟩

theorem kill (hG : GeneralLinearGeometricData) (hP : PartGL) (hS : GeometricDatumSLevel) (hF : FinTop) {l : ℕ} [Fact l.Prime] (hm : 0 < m)
    {E : LocalLiftingRing.Cf l} {J : NormFunctor.LvJ L m} {S : Finset (Pl L)} (hJ : NormFunctor.IsHyperspecialOutsideLevel l J S) {q n : ℕ}
    {Y : NormFunctor.TaylorWilesLevelData E L m q n (GLa L m) (NormFunctor.levelAwayFromPrime l J) (NormFunctor.sphericalHeckeMultiset m S)} {Q : FramedDeformation.TaylorWilesPrimes q} {Iw : Set (Pl L)}
    (hT : NormFunctor.TwOf Y Q Iw) {d : ℕ} (b j : ℕ) (W : NormFunctor.levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E))
    (hj : m ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP L) ≤ j) (f : Y.T₁) : NormFunctor.AnnihilatesLatticeCohomology Y.a₁ (NormFunctor.arithmeticSubgroupEmbedding l J) W (NormFunctor.IntegersModPrimePow E b) j f := by
  have hw := place_not_mem_ovP Y.D hT.proj Y.ϖ (fun i => (Y.tw i).unif) hm
  obtain ⟨Yt, _, 𝒮, hgeo⟩ := geo_at hG hP hS hm hJ (K' := Y.D.lev (NormFunctor.IwahoriPowerSubgroupPi Y.w m (l ^ n))) inf_le_left _
    (isLev_depthOneCongruenceLevel hJ.lev (Set.finite_range _)) (lev_le Y.D hT.proj hw _)
  have hc : 0 < Fintype.card (AutomorphicRepresentationsGL.CP L) :=
    Fintype.card_pos_iff.2 ⟨⟨Classical.arbitrary _, NumberField.IsTotallyComplex.isComplex _⟩⟩
  have hlt : Fintype.card (AutomorphicRepresentationsGL.CP L) * m ^ 2 - 1 < j := by
    have := Nat.mul_pos (pow_pos hm 2) hc
    rw [mul_comm]; omega
  have h := (hF (OE E) Y.T₁ (NormFunctor.levelArithmeticSubgroup l J) (GLa L m) (Fin d → NormFunctor.IntegersModPrimePow E b) Yt (Level.triv (OE E) _) Y.a₁
    (NormFunctor.latticeRepBaseChange W (NormFunctor.IntegersModPrimePow E b)) (NormFunctor.arithmeticSubgroupEmbedding l J) 𝒮 _ hgeo rfl j).1 hlt
  intro x
  haveI := h.1
  exact Subsingleton.elim _ _

end IntegralDuality.TaylorWilesLevelVanishing
