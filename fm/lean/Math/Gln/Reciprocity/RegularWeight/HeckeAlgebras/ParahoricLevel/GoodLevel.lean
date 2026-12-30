import Gln.Reciprocity.RegularWeight.PadicGroups.ParahoricVectors.FixedVectors
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.EndpointStatements
import Gln.Reciprocity.RegularWeight.Families.LimitPoints.HyperspecialWeightLattice
section

open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions

noncomputable section
namespace SemistableCompatibility
namespace ParahoricLifting
variable {L : Fld} [NumberField L] {m : ℕ}

theorem goodJ_parahoricLevelOver (l : ℕ) (J : NormFunctor.LvJ L m) (S : Finset (Pl L)) (rw : Pl L → SymplecticTransfer.Blocks m) (hJ : NormFunctor.IsHyperspecialOutsideLevel l J S)
    (hH : NormFunctor.IsHyperspecialOutsideLevel l (fun w => if w ∈ UnitaryTraceFormula.ovP L l then SymplecticTransfer.IntegralGLSubgroup w (Fin m) else J w) S) :
    NormFunctor.IsHyperspecialOutsideLevel l (parahoricLevelOver l J rw) S := by
  refine ⟨⟨fun w => ?_, ?_⟩, ?_, ?_, hH.ell⟩
  · by_cases hw : w ∈ UnitaryTraceFormula.ovP L l
    · simp only [parahoricLevelOver, hw, if_true]; exact ⟨NormFunctor.IwahoriParahoricFixedVectors.par_open w (rw w), NormFunctor.IwahoriParahoricFixedVectors.par_le w (rw w)⟩
    · simp only [parahoricLevelOver, hw, if_false]; exact hJ.lev.1 w
  · apply (hJ.lev.2.union S.finite_toSet).subset
    intro w hw
    by_cases h : w ∈ UnitaryTraceFormula.ovP L l
    · exact Or.inr (hH.ell w h)
    · left; simpa [parahoricLevelOver, h] using hw
  · intro g γ hγ hfin
    refine hH.neat g γ ?_ hfin
    simp only [ArithmeticGroupCohomology.prodGL, Subgroup.mem_iInf, Subgroup.mem_comap] at hγ ⊢
    intro w
    have := hγ w
    by_cases h : w ∈ UnitaryTraceFormula.ovP L l
    · simp only [parahoricLevelOver, h, if_true] at this ⊢; exact NormFunctor.IwahoriParahoricFixedVectors.par_le w (rw w) this
    · simpa [parahoricLevelOver, h] using this
  · intro w hw
    have : w ∉ UnitaryTraceFormula.ovP L l := fun h => hw (hH.ell w h)
    simp only [parahoricLevelOver, this, if_false]; exact hJ.off w hw

theorem levP_eq_of_eq_off (l : ℕ) {J₁ J₂ : NormFunctor.LvJ L m} (h : ∀ w ∉ UnitaryTraceFormula.ovP L l, J₂ w = J₁ w) : NormFunctor.levelAwayFromPrime l J₂ = NormFunctor.levelAwayFromPrime l J₁ := by
  unfold NormFunctor.levelAwayFromPrime; congr 1; funext w; by_cases hw : w ∈ UnitaryTraceFormula.ovP L l <;> simp [hw, h]

theorem generalLinearGlobalData_of_eq_off {l q : ℕ} {U : Ultrafilter ℕ} {Λ : Classicality.AuxiliaryLocalData L l q U} {𝒬 : Classicality.GlobalLevelData Λ m (ArithmeticGroupCohomology.GLa L m)} {J₁ J₂ : NormFunctor.LvJ L m}
    {ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool} (h : Classicality.GeneralLinearGlobalData 𝒬 J₁ ix) (hJ : ∀ w ∉ UnitaryTraceFormula.ovP L l, J₂ w = J₁ w) :
    Classicality.GeneralLinearGlobalData 𝒬 J₂ ix where
  K := h.K.trans (levP_eq_of_eq_off l hJ).symm
  proj := h.proj
  emb := h.emb
  inj := h.inj
  off n i := ⟨(h.off n i).1, (hJ _ (h.off n i).1).trans (h.off n i).2⟩
  ops n i := by
    obtain ⟨h1, h2, h3⟩ := h.ops n i
    exact ⟨h1, (hJ _ h1).trans h2, h3⟩
end ParahoricLifting
end SemistableCompatibility
end
end
section

open scoped Matrix
open ChangeOfWeight CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)
open IwahoriModel (Rank)
open ReciprocityAssembly.A (hyperspecialSubgroup hyperspecialAtResidueCharLevel)

noncomputable section
namespace SemistableCompatibility.ParahoricWeightLattice

theorem parahoric_le_integralGL {L : Fld} [NumberField L] (w : AdelicSymplecticBasics.Pl L) {m : ℕ} (β : SymplecticTransfer.Blocks m) :
    AutomorphicTensorProduct.Par w β ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin m) :=
  (Subgroup.closure_le _).2 fun _ hg => hg.1

theorem kpG_le_khG {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
    (LA : Classicality.LocalDataAtPrime p O E) {N : ℕ} (β : LA.V → SymplecticTransfer.Blocks N) : SemistableCompatibility.ParahoricLifting.kpG LA β ≤ ReciprocityAssembly.A.hyperspecialSubgroup LA N :=
  Subgroup.closure_le _ |>.2 fun _ hg => Subgroup.subset_closure fun v i j => ⟨(hg v i j).1, (hg v i j).2.1⟩

set_option maxHeartbeats 3200000 in
theorem wtLatP : SemistableCompatibility.ParahoricLifting.T.WtLatP := by
  intro hExt hLat _ l _ E L _ _ q U Λ 𝒬 J hA _ O' _ _ LB 𝔇 W J' K' T s₀ ϖ hL eb ι lam hlam I V B rw β fd hBlk hJ' hK'
    hJ hoe heb hpe hStd hB
  have hpe' := hpe
  obtain ⟨e, he, w, hw⟩ := hpe'
  have : CharZero E := inferInstance
  have : IsNoetherianRing (PS E hA) := (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin hA)).noeth
  have := NormFunctor.CompleteLocalFiniteDomain.fin_res E hA fd
  have hX := hExt E O' LB s₀ ϖ hL lam hlam (PS E hA) I V l e inferInstance inferInstance he ⟨w, hw⟩ hStd
  obtain ⟨V', ev, nv, hH, hF, hDl, hact, hbi, h1, -, hdiag, hsc⟩ := hX
  have hY := hLat l E L q U Λ 𝒬 J (hyperspecialAtResidueCharLevel l J) hA O' LB 𝔇 W ι eb s₀ ϖ (PS E hA) I lam V' hL hlam heb
      (fun w hw => if_pos hw) hH
  obtain ⟨d, Wm, ρC, wt, eV, hwt, hlat, hwe, hanti, hbd, hWm⟩ := hY
  have hle : NormFunctor.levelArithmeticSubgroup l J' ≤ NormFunctor.levelArithmeticSubgroup l (hyperspecialAtResidueCharLevel l J) := by
    refine NearbyCycles.WeightLatticeBoundLemmas.gam_le l J J' fun w hw => ?_
    rw [hJ', show SemistableCompatibility.ParahoricLifting.parahoricLevelOver l J rw w = AutomorphicTensorProduct.Par w (rw w) from if_pos hw,
      show hyperspecialAtResidueCharLevel l J w = SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r) from if_pos hw]
    exact parahoric_le_integralGL w (rw w)
  have hInt : ∀ x ∈ T.P.Δ, NearbyCycles.HyperspecialIntegralEntries.HasIntegralEntriesWithInverse W.LA LB.m x := by
    intro x hx
    have hx' : x ∈ (K' : Set (W.LA.G LB.m)) := T.hΔ ▸ hx
    rw [hK'] at hx'
    exact NearbyCycles.HyperspecialIntegralEntries.hasIntegralEntriesWithInverse_of_mem_hyperspecial _ _ (kpG_le_khG W.LA β hx')
  obtain ⟨-, -, -, -, hFi, -⟩ := hH
  exact ⟨d, Wm.comp (Subgroup.inclusion hle), ρC, wt, NearbyCycles.HyperspecialIntegralEntries.restrictProfiniteModule V' (NearbyCycles.HyperspecialIntegralEntries.toIntegralMatrixMonoid W.D T.P.Δ hInt),
    fun τ i => hbd B (fun e i => hB e i) τ i, hanti, hwt, NearbyCycles.WeightLatticeBoundLemmas.latOf_res hle ι ρC Wm hlat,
    NearbyCycles.WeightLatticeBoundLemmas.latV_of T I hle Wm V' eV hInt hoe hFi hWm,
    NearbyCycles.WeightLatticeBoundLemmas.weightLatticeBound_of T lam V V' ev nv hInt hF hDl hact hbi h1 hdiag hsc, hwe⟩

end SemistableCompatibility.ParahoricWeightLattice
end
end
