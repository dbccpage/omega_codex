import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.IwahoriToParahoric
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.WeightCorrespondence
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.BaseAndSteps
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.NormFunctor.BaseChange
import Gln.Reciprocity.RegularWeight.Families.LimitPoints.ClearingDenominators
import Gln.Reciprocity.RegularWeight.Families.LimitPoints.LocalIwahoriData
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.ResidueFieldCardinality
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.RefinedEigenvalues
import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.DepthAssociatedPrimes
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)
open IwahoriModel (Rank)
open ReciprocityAssembly.A (hyperspecialSubgroup hyperspecialAtResidueCharLevel)
set_option linter.unusedVariables false

open ChangeOfWeight ChangeOfWeight.CharpolyCoefficientIndex ReciprocityAssembly.A
noncomputable section
namespace SemistableCompatibility.ParahoricLifting
def parahoricLevelOver {L : Fld} [NumberField L] {m : ℕ} (l : ℕ) (J : LvJ L m) (rw : AdelicSymplecticBasics.Pl L → SymplecticTransfer.Blocks m) : LvJ L m :=
  fun w => if w ∈ UnitaryTraceFormula.ovP L l then AutomorphicTensorProduct.Par w (rw w) else J w
def kpG {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
    (LA : Classicality.LocalDataAtPrime p O E) {N : ℕ} (β : LA.V → SymplecticTransfer.Blocks N) : Subgroup (LA.G N) :=
  Subgroup.closure {g | ∀ v i j, (g v).val i j ∈ LA.Ov v ∧ (g v)⁻¹.val i j ∈ LA.Ov v ∧
    ((β v).blk j < (β v).blk i → (g v).val i j * ((LA.ϖ v)⁻¹ : (LA.K v)ˣ) ∈ LA.Ov v)}
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ} [IsLocalRing (PS E hA)]
  {O' : Subring E} {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}
def BlkOf (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (rw : AdelicSymplecticBasics.Pl L → SymplecticTransfer.Blocks Rank.r) (β : W.LA.V → SymplecticTransfer.Blocks LB.m) : Prop :=
  ∀ v (a : Fin Rank.r), ((β v).blk (a.cast W.rk.symm) : ℕ) = (rw (W.pa v)).blk a
def IsBlockGeneric (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (β : W.LA.V → SymplecticTransfer.Blocks LB.m) (lam : LB.Emb → Fin LB.m → ℤ) (val : LB.IwahoriDoubleCoset₃ → Ql l) : Prop :=
  ∀ (v : W.LA.V) (δ : ℕ → LB.IwahoriTorusMonoid), (∀ k ≤ LB.m, (W.D.φ (δ k) : W.LA.G LB.m) =
      W.LA.tor fun v' a => if v' = v ∧ a.val < k then 1 else 0) →
    let u : ℕ → Ql l := fun k => val (LB.cls (δ k)) *
      ∏ e ∈ Finset.univ.filter (fun e => W.LA.pl (W.D.em e) = v), (((LB.τ e LB.ϖp : O') : E) : Ql l) ^
        (∑ a ∈ Finset.univ.filter (fun a : Fin LB.m => a.val < k), lam e a.rev)
    let qv : Ql l := Ideal.absNorm (W.pa v).asIdeal
    (∀ k ≤ LB.m, u k ≠ 0) ∧ ∀ a b : Fin LB.m, a ≠ b → (β v).blk a = (β v).blk b →
      qv ^ a.val * u (a + 1) / u a ≠ qv * (qv ^ b.val * u (b + 1) / u b)
end
namespace T
def DlpP : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ)
  (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (J : LvJ L Rank.r) (hA : ℕ)
  [IsLocalRing (PS E hA)] (O' : Subring E) [IsLocalRing O'] [Algebra O' (PS E hA)] (LB : LocalDataAtP O')
  (𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U) (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (β : W.LA.V → SymplecticTransfer.Blocks LB.m)
  (lam : LB.Emb → Fin LB.m → ℤ),
  ∃ dl : MvPolynomial LB.IwahoriDoubleCoset₃ (OE E), ∀ val : LB.IwahoriDoubleCoset₃ → Ql l,
    eval₂ (algebraMap (OE E) (Ql l)) val dl ≠ 0 ↔ IsBlockGeneric W β lam val
def WtLatP : Prop := ChangeOfWeight.T.StdExt → ChangeOfWeight.T.StdLat → ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ)
  (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (J : LvJ L Rank.r) (hA : ℕ)
  [IsLocalRing (PS E hA)] (O' : Subring E) [IsLocalRing O'] [Algebra O' (PS E hA)] (LB : LocalDataAtP O')
  (𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U) (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (J' : LvJ L Rank.r)
  (K' : Subgroup (W.LA.G LB.m)) (T : AuxiliaryLevelData W J' K') (s₀ : ℕ) (ϖ : O') (hL : LocalHypotheses₂ LB s₀ ϖ)
  (eb : LB.Emb ≃ (L →+* Ql l)) (ι : Ql l ≃+* ℂ) (lam : LB.Emb → Fin LB.m → ℤ) (hlam : ∀ e, Antitone (lam e))
  (I : Ideal (PS E hA)) (V : ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid) (B : ℕ) (rw : AdelicSymplecticBasics.Pl L → SymplecticTransfer.Blocks Rank.r)
  (β : W.LA.V → SymplecticTransfer.Blocks LB.m), FiniteDimensional ℚ_[l] E →
  BlkOf W rw β → J' = parahoricLevelOver l J rw → K' = kpG W.LA β →
  (∀ w ∈ UnitaryTraceFormula.ovP L l, J w = AutomorphicRepresentationsGL.Iw w Rank.r) → (∀ x, algebraMap O' (PS E hA) (W.D.oe x) = MvPowerSeries.C x) →
  (∀ e (x : L), eb e x = ((W.LA.τ (W.D.em e) ((W.κa _).symm (algebraMap L _ x)) : E) : Ql l)) →
  (∃ e : ℕ, 0 < e ∧ ∃ w : O'ˣ, ((l : ℕ) : O') = ϖ ^ e * w) → hL.IsStd lam hlam I V → (∀ e a, |lam e a| ≤ B) →
  ∃ (d : ℕ) (Wm : levelArithmeticSubgroup l J' →* Matrix (Fin d) (Fin d) (OE E)) (ρC : Representation ℂ (GLq L Rank.r) (Fin d → ℂ))
    (wt : (L →+* ℂ) → Fin Rank.r → ℤ) (V₂ : ProfiniteCoefficientModule (PS E hA) T.P.Δ),
    (∀ τ i, |wt τ i| ≤ B) ∧ (∀ τ, Antitone (wt τ)) ∧ AutomorphicCohomology.IsWt wt ρC ∧ LatOf ι ρC Wm ∧ IsReducedLattice T I Wm V₂ ∧ IsActionExtension T lam V V₂ ∧
    ∀ e i, wt ((ι : Ql l →+* ℂ).comp (eb e)) i = lam e (i.cast W.rk.symm)
def IwahoriToParahoricTransfer : Prop := IwahoriToParahoric → ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ)
  (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (J : LvJ L Rank.r) (hA : ℕ)
  [IsLocalRing (PS E hA)] (O' : Subring E) [IsLocalRing O'] [Algebra O' (PS E hA)] (LB : LocalDataAtP O')
  (𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U) (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (J' : LvJ L Rank.r)
  (K' : Subgroup (W.LA.G LB.m)) (T : AuxiliaryLevelData W J' K') (lam : LB.Emb → Fin LB.m → ℤ)
  (V : ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid) (V₂ : ProfiniteCoefficientModule (PS E hA) T.P.Δ) (𝒦₀ : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid)) (j : ℕ)
  (z : 𝔇.Tr l →+* Ql l) (β : W.LA.V → SymplecticTransfer.Blocks LB.m), FiniteDimensional ℚ_[l] E → 0 < Rank.r → 𝔇.I = maximalIdeal (PS E hA) →
  (∀ x, algebraMap O' (PS E hA) (W.D.oe x) = MvPowerSeries.C x) → (∀ e, Antitone (lam e)) → IsActionExtension T lam V V₂ →
  IsAnchoredToPlainComplexes 𝔇 l 𝒦₀ → (∀ f : 𝔇.Tr l, (∀ v : 𝒦₀.K j V, f • v = 0) → z f = 0) →
  (∀ o : OE E, z (𝔇.alg l (algebraMap (OE E) (PS E hA) o)) = o) →
  K' = kpG W.LA β → IsBlockGeneric W β lam (fun s => z (𝔇.utT l s)) → KillsPatchedAnnihilator T V₂ (z.comp (thR W))
def ParahoricTwinOfIwahoriTwin : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ)
  (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData L l q U) (𝒬 𝒬b : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (ιb : ∀ n, 𝒬.I n → 𝒬b.I n) ix ixb
  (J : LvJ L Rank.r) (S : Finset (AdelicSymplecticBasics.Pl L)) (hA : ℕ) [IsLocalRing (PS E hA)] (O' : Subring E) [IsLocalRing O']
  (LB : LocalDataAtP O') (𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U) (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇)
  (rw : AdelicSymplecticBasics.Pl L → SymplecticTransfer.Blocks Rank.r) (β : W.LA.V → SymplecticTransfer.Blocks LB.m), FiniteDimensional ℚ_[l] E → 0 < Rank.r →
  (∀ w ∈ UnitaryTraceFormula.ovP L l, J w = AutomorphicRepresentationsGL.Iw w Rank.r) → GeneralLinearGlobalData 𝒬 J ix → GeneralLinearGlobalData 𝒬b J ixb → BlkOf W rw β → IsHyperspecialOutsideLevel l J S →
  IsHyperspecialOutsideLevel l (parahoricLevelOver l J rw) S → (∀ a, W.η a ∈ maximalIdeal (PS E hA)) → Twin W 𝒬b ιb J (W.LA.SemilocalIwahoriSubgroup LB.m) → Twin W 𝒬b ιb (parahoricLevelOver l J rw) (kpG W.LA β)
end T
end SemistableCompatibility.ParahoricLifting
end
end
section

open ChangeOfWeight Classicality NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open AdelicSymplecticBasics (Fv)
open ArithmeticGroupCohomology (GLa GLq localComponentGL localToAdelicGL prodGL)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedSectionVars false
noncomputable section
namespace SemistableCompatibility.ParahoricGoodLevel
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L]
  {LA : Classicality.LocalDataAtPrime l (OE E) E} {pa : LA.V → AdelicSymplecticBasics.Pl L} {κa : ∀ v, LA.K v ≃+* Fv L (pa v)}

theorem mem_kpG_iff_cmpGL_mem_par (hA : IsLocA LA pa κa) (N : ℕ) (rk : N = Rank.r) (j : GLa L Rank.r →* LA.G N)
    (hj : ∀ g v a b, κa v ((j g v).val a b) = (localComponentGL (pa v) g).val (a.cast rk) (b.cast rk))
    (rw : AdelicSymplecticBasics.Pl L → SymplecticTransfer.Blocks Rank.r) (β : LA.V → SymplecticTransfer.Blocks N)
    (hb : ∀ v (a : Fin Rank.r), ((β v).blk (a.cast rk.symm) : ℕ) = (rw (pa v)).blk a) (g : GLa L Rank.r) :
    j g ∈ SemistableCompatibility.ParahoricLifting.kpG LA β ↔ ∀ v, localComponentGL (pa v) g ∈ AutomorphicTensorProduct.Par (pa v) (rw (pa v)) := by
  subst rk
  let Ψ : LA.G Rank.r ≃* (∀ v, GL (Fin Rank.r) (Fv L (pa v))) :=
    MulEquiv.piCongrRight fun v => Units.mapEquiv ((κa v).mapMatrix.toMulEquiv)
  have hΨ : ∀ y v a b, (Ψ y v).val a b = κa v ((y v).val a b) := fun _ _ _ _ => rfl
  have hΨi : ∀ y v a b, ((Ψ y v)⁻¹).val a b = κa v ((y v)⁻¹.val a b) := fun _ _ _ _ => rfl
  let S : ∀ v, Set (GL (Fin Rank.r) (Fv L (pa v))) :=
    fun v => {g | g ∈ SymplecticTransfer.IntegralGLSubgroup (pa v) (Fin Rank.r) ∧ ∀ a b, (rw (pa v)).blk b < (rw (pa v)).blk a → ‖g.val a b‖ < 1}
  have hS1 : ∀ v, (1 : GL (Fin Rank.r) (Fv L (pa v))) ∈ S v :=
    fun v => ⟨one_mem _, fun a b hab => by
      have : a ≠ b := fun e => by rw [e] at hab; exact lt_irrefl _ hab
      simp [Matrix.one_apply_ne this]⟩
  have hn : ∀ v (z : LA.K v), ‖κa v z‖ ≤ 1 ↔ z ∈ LA.Ov v := fun v z => by
    rw [hA.int, ArithmeticGroupCohomology.HeightProductBounds.norm_le_one_iff]
  have hbl : ∀ v (a b : Fin Rank.r), (β v).blk b < (β v).blk a ↔ (rw (pa v)).blk b < (rw (pa v)).blk a := by
    intro v a b
    have ha := hb v a
    have hb' := hb v b
    simp only [Fin.cast_eq_self] at ha hb'
    rw [Fin.lt_def, Fin.lt_def, ha, hb']
  have hT : ∀ y : LA.G Rank.r, (∀ v i j, (y v).val i j ∈ LA.Ov v ∧ (y v)⁻¹.val i j ∈ LA.Ov v ∧
      ((β v).blk j < (β v).blk i → (y v).val i j * (((LA.ϖ v)⁻¹ : (LA.K v)ˣ) : LA.K v) ∈ LA.Ov v)) ↔
      Ψ y ∈ Set.univ.pi S := by
    intro y
    simp only [Set.mem_univ_pi, S, Set.mem_ofPred_eq, SymplecticTransfer.mem_integralGLSubgroup, SymplecticTransfer.IsIntegralMatrix₃, hΨ, hΨi, hn, NormFunctor.IwahoriLevelProjection.lt_iff hA, hbl]
    constructor
    · intro H v
      exact ⟨⟨fun i j => (H v i j).1, fun i j => (H v i j).2.1⟩, fun a b hab => (H v a b).2.2 hab⟩
    · intro H v i j
      exact ⟨(H v).1.1 i j, (H v).1.2 i j, fun hji => (H v).2 i j hji⟩
  have hK : SemistableCompatibility.ParahoricLifting.kpG LA β = (Subgroup.closure (Set.univ.pi S)).map Ψ.symm.toMonoidHom := by
    rw [MonoidHom.map_closure]
    unfold SemistableCompatibility.ParahoricLifting.kpG
    congr 1
    ext y
    rw [Set.mem_ofPred_eq, hT]
    constructor
    · intro hy
      exact ⟨Ψ y, hy, by simp⟩
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
  have hjg : Ψ (j g) = fun v => localComponentGL (pa v) g := by
    funext v
    refine Units.ext (Matrix.ext fun a b => ?_)
    rw [hΨ, hj]
    simp
  rw [hK, Subgroup.mem_map_equiv, MulEquiv.symm_symm, Subgroup.closure_pi hS1, Subgroup.mem_pi, hjg]
  simp only [Set.mem_univ, true_implies]
  exact Iff.rfl

theorem generalLinearAtP_parahoric (hA : IsLocA LA pa κa) (N : ℕ) (rk : N = Rank.r) (j : GLa L Rank.r →* LA.G N)
    (hj : ∀ g v a b, κa v ((j g v).val a b) = (localComponentGL (pa v) g).val (a.cast rk) (b.cast rk))
    (rw : AdelicSymplecticBasics.Pl L → SymplecticTransfer.Blocks Rank.r) (β : LA.V → SymplecticTransfer.Blocks N)
    (hb : ∀ v (a : Fin Rank.r), ((β v).blk (a.cast rk.symm) : ℕ) = (rw (pa v)).blk a) (J : NormFunctor.LvJ L Rank.r)
    {σ : Type} (P : Classicality.HeckeMonoidDatum (GLq L Rank.r) (LA.G N) σ) (ha : GeneralLinearAtP l j J P) :
    GeneralLinearAtP l j (SemistableCompatibility.ParahoricLifting.parahoricLevelOver l J rw) (NormFunctor.PatchedFunctorAtDatum.trivialOperatorDatum P.ι (SemistableCompatibility.ParahoricLifting.kpG LA β)) := by
  have mp : ∀ (J : NormFunctor.LvJ L Rank.r) (g : GLa L Rank.r), g ∈ prodGL J ↔ ∀ v, localComponentGL v g ∈ J v := fun J g => by
    unfold prodGL; simp only [Subgroup.mem_iInf, Subgroup.mem_comap]
  refine ⟨ha.sur, ha.ker, ha.iot, fun g => ?_⟩
  show _ ↔ _ ∧ j g ∈ SemistableCompatibility.ParahoricLifting.kpG LA β
  rw [mem_kpG_iff_cmpGL_mem_par hA N rk j hj rw β hb, NormFunctor.levelAwayFromPrime, mp, mp]
  constructor
  · intro hg
    refine ⟨fun w => ?_, fun v => ?_⟩
    · split_ifs with hw
      · trivial
      · have := hg w
        simpa [SemistableCompatibility.ParahoricLifting.parahoricLevelOver, hw] using this
    · have := hg (pa v)
      simpa [SemistableCompatibility.ParahoricLifting.parahoricLevelOver, (hA.mem _).2 ⟨v, rfl⟩] using this
  · rintro ⟨h1, h2⟩ w
    by_cases hw : w ∈ UnitaryTraceFormula.ovP L l
    · obtain ⟨v, rfl⟩ := (hA.mem w).1 hw
      simpa [SemistableCompatibility.ParahoricLifting.parahoricLevelOver, hw] using h2 v
    · have := h1 w
      rw [if_neg hw] at this
      simpa [SemistableCompatibility.ParahoricLifting.parahoricLevelOver, hw] using this
end

theorem generalLinearGlobalData_parahoricLevelOver {L : Fld} [NumberField L] {m l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ m (GLa L m)}
    {J : NormFunctor.LvJ L m} {ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool} (rw : AdelicSymplecticBasics.Pl L → SymplecticTransfer.Blocks m) (hd : GeneralLinearGlobalData 𝒬 J ix) :
    GeneralLinearGlobalData 𝒬 (SemistableCompatibility.ParahoricLifting.parahoricLevelOver l J rw) ix := by
  have e : ∀ w, w ∉ UnitaryTraceFormula.ovP L l → SemistableCompatibility.ParahoricLifting.parahoricLevelOver l J rw w = J w := fun w hw => by simp [SemistableCompatibility.ParahoricLifting.parahoricLevelOver, hw]
  refine ⟨?_, hd.proj, hd.emb, hd.inj, fun n i => ?_, fun n i => ?_⟩
  · rw [hd.K]
    unfold NormFunctor.levelAwayFromPrime
    congr 1
    funext w
    by_cases hw : w ∈ UnitaryTraceFormula.ovP L l <;> simp [SemistableCompatibility.ParahoricLifting.parahoricLevelOver, hw]
  · exact ⟨(hd.off n i).1, (e _ (hd.off n i).1).trans (hd.off n i).2⟩
  · obtain ⟨h1, h2, h3⟩ := hd.ops n i
    exact ⟨h1, (e _ h1).trans h2, h3⟩

theorem natCast_mem_maximalIdeal_PS {l : ℕ} [Fact l.Prime] (E : Cf l) (hA : ℕ) [IsLocalRing (PS E hA)] : ((l : ℕ) : PS E hA) ∈ IsLocalRing.maximalIdeal (PS E hA) := by
  have hnu : ¬ IsUnit ((l : ℕ) : OE E) := by
    rintro ⟨u, hu⟩
    have h1 : ‖(((u⁻¹ : (OE E)ˣ) : OE E) : Ql l)‖ ≤ 1 := (((u⁻¹ : (OE E)ˣ) : OE E)).2.2
    have h2 : ((((u : OE E) * ((u⁻¹ : (OE E)ˣ) : OE E) : OE E)) : Ql l) = 1 := by rw [Units.mul_inv]; rfl
    rw [hu] at h2
    have h3 : ‖(((l : ℕ) : OE E) : Ql l)‖ * ‖(((u⁻¹ : (OE E)ˣ) : OE E) : Ql l)‖ = 1 := by
      rw [← norm_mul]; push_cast at h2 ⊢; rw [h2, norm_one]
    have h4 : ‖(((l : ℕ) : OE E) : Ql l)‖ < 1 := by
      have e : ((((l : ℕ) : OE E)) : Ql l) = algebraMap ℚ_[l] (Ql l) (l : ℚ_[l]) := by simp
      rw [e, norm_algebraMap']
      exact Padic.norm_p_lt_one
    nlinarith [norm_nonneg (((l : ℕ) : OE E) : Ql l), norm_nonneg (((u⁻¹ : (OE E)ˣ) : OE E) : Ql l)]
  have := NormFunctor.PatchedFunctorAtDatum.alg_max E hA ((l : ℕ) : OE E) hnu
  rwa [map_natCast] at this
end SemistableCompatibility.ParahoricGoodLevel
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)
open IwahoriModel (Rank)

noncomputable section
namespace SemistableCompatibility.ParahoricGenericityPolynomial

def BlockGenericityAtPlace {K : Type} [Field K] (m : ℕ) (S : Fin m → Fin m → Prop) (u : ℕ → K) (qv : K) : Prop :=
  (∀ k ≤ m, u k ≠ 0) ∧ ∀ a b : Fin m, a ≠ b → S a b →
    qv ^ a.val * u (a + 1) / u a ≠ qv * (qv ^ b.val * u (b + 1) / u b)

theorem blockGenericityAtPlace_of_eq {K : Type} [Field K] {m : ℕ} {S : Fin m → Fin m → Prop} {u u' : ℕ → K} {qv : K}
    (h : ∀ k ≤ m, u k = u' k) (hc : BlockGenericityAtPlace m S u qv) : BlockGenericityAtPlace m S u' qv := by
  obtain ⟨h1, h2⟩ := hc
  refine ⟨fun k hk => h k hk ▸ h1 k hk, fun a b hab hS => ?_⟩
  rw [← h a a.isLt.le, ← h (a + 1) a.isLt, ← h b b.isLt.le, ← h (b + 1) b.isLt]
  exact h2 a b hab hS

theorem blockGenericityAtPlace_congr {K : Type} [Field K] {m : ℕ} {S : Fin m → Fin m → Prop} {u u' : ℕ → K} {qv : K}
    (h : ∀ k ≤ m, u k = u' k) : BlockGenericityAtPlace m S u qv ↔ BlockGenericityAtPlace m S u' qv :=
  ⟨blockGenericityAtPlace_of_eq h, blockGenericityAtPlace_of_eq fun k hk => (h k hk).symm⟩

theorem blockGenericityAtPlace_iff_prod_ne_zero {K : Type} [Field K] (m : ℕ) (S : Fin m → Fin m → Prop) (u : ℕ → K) (qv : K) :
    BlockGenericityAtPlace m S u qv ↔ (∀ k ∈ Finset.range (m + 1), u k ≠ 0) ∧ ∀ a ∈ (Finset.univ : Finset (Fin m)),
      ∀ b ∈ (Finset.univ : Finset (Fin m)), (if a = b ∨ ¬ S a b then 1 else
        qv ^ a.val * u (a + 1) * u b - qv * (qv ^ b.val * u (b + 1)) * u a) ≠ 0 := by
  simp only [Finset.mem_range, Nat.lt_succ_iff, Finset.mem_univ, true_implies]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun a b => ?_⟩
    split_ifs with hab
    · exact one_ne_zero
    · have hab' := not_or.1 hab
      have e := h2 a b hab'.1 (not_not.1 hab'.2)
      rw [← mul_div_assoc, ne_eq, div_eq_div_iff (h1 a a.isLt.le) (h1 b b.isLt.le)] at e
      exact sub_ne_zero.mpr e
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun a b hab hS => ?_⟩
    have e := h2 a b
    rw [if_neg (by tauto)] at e
    rw [← mul_div_assoc, ne_eq, div_eq_div_iff (h1 a a.isLt.le) (h1 b b.isLt.le)]
    exact sub_ne_zero.mp e

end SemistableCompatibility.ParahoricGenericityPolynomial

namespace SemistableCompatibility.ParahoricGenericityPolynomial

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ} [IsLocalRing (PS E hA)]
  {O' : Subring E} {LB : ChangeOfWeight.LocalDataAtP O'} {𝔇 : ChangeOfWeight.PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}

theorem isBlockGeneric_iff (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (β : W.LA.V → SymplecticTransfer.Blocks LB.m) (lam : LB.Emb → Fin LB.m → ℤ)
    (val : LB.IwahoriDoubleCoset₃ → Ql l) :
    SemistableCompatibility.ParahoricLifting.IsBlockGeneric W β lam val ↔ ∀ v (δ : ℕ → LB.IwahoriTorusMonoid), (∀ k ≤ LB.m, NearbyCycles.GenericityConditionPolynomials.SatisfiesGenericityHypothesis W v k (δ k)) →
      BlockGenericityAtPlace LB.m (fun a b => (β v).blk a = (β v).blk b) (NearbyCycles.GenericityConditionPolynomials.uQ W lam val v δ)
        (Ideal.absNorm (W.pa v).asIdeal : Ql l) := by
  unfold SemistableCompatibility.ParahoricLifting.IsBlockGeneric BlockGenericityAtPlace
  refine forall_congr' fun v => forall_congr' fun δ => imp_congr_right fun _ => and_congr_right fun _ => ?_
  exact forall_congr' fun a => forall_congr' fun b => ⟨fun h hab hS => h hab hS, fun h hab hS => h hab hS⟩

def PvB (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (β : W.LA.V → SymplecticTransfer.Blocks LB.m) (lam : LB.Emb → Fin LB.m → ℤ) (v : W.LA.V) :
    MvPolynomial LB.IwahoriDoubleCoset₃ E :=
  if ∀ k ≤ LB.m, ∃ d, NearbyCycles.GenericityConditionPolynomials.SatisfiesGenericityHypothesis W v k d then
    (∏ k ∈ Finset.range (LB.m + 1), NearbyCycles.GenericityConditionPolynomials.ScaledClassMonomial W lam v k) * ∏ a : Fin LB.m, ∏ b : Fin LB.m,
      if a = b ∨ ¬ (β v).blk a = (β v).blk b then 1 else
        C (NearbyCycles.GenericityConditionPolynomials.placeNorm₅ W v ^ a.val) * NearbyCycles.GenericityConditionPolynomials.ScaledClassMonomial W lam v (a + 1) * NearbyCycles.GenericityConditionPolynomials.ScaledClassMonomial W lam v b -
          C (NearbyCycles.GenericityConditionPolynomials.placeNorm₅ W v) * (C (NearbyCycles.GenericityConditionPolynomials.placeNorm₅ W v ^ b.val) * NearbyCycles.GenericityConditionPolynomials.ScaledClassMonomial W lam v (b + 1)) *
            NearbyCycles.GenericityConditionPolynomials.ScaledClassMonomial W lam v a
  else 1

theorem eval_ne_zero_iff_blockGenericityAtPlace (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (β : W.LA.V → SymplecticTransfer.Blocks LB.m) (lam : LB.Emb → Fin LB.m → ℤ)
    (val : LB.IwahoriDoubleCoset₃ → Ql l) (v : W.LA.V) :
    eval₂ (algebraMap E (Ql l)) val (PvB W β lam v) ≠ 0 ↔ ∀ δ : ℕ → LB.IwahoriTorusMonoid, (∀ k ≤ LB.m, NearbyCycles.GenericityConditionPolynomials.SatisfiesGenericityHypothesis W v k (δ k)) →
      BlockGenericityAtPlace LB.m (fun a b => (β v).blk a = (β v).blk b) (NearbyCycles.GenericityConditionPolynomials.uQ W lam val v δ)
        (Ideal.absNorm (W.pa v).asIdeal : Ql l) := by
  unfold PvB
  split_ifs with hex
  · have hd : ∀ k ≤ LB.m, NearbyCycles.GenericityConditionPolynomials.SatisfiesGenericityHypothesis W v k (NearbyCycles.GenericityConditionPolynomials.d0 W v k) := fun k hk => by
      have h := hex k hk
      simp only [NearbyCycles.GenericityConditionPolynomials.d0, dif_pos h]
      exact h.choose_spec
    have hu : ∀ δ : ℕ → LB.IwahoriTorusMonoid, (∀ k ≤ LB.m, NearbyCycles.GenericityConditionPolynomials.SatisfiesGenericityHypothesis W v k (δ k)) →
        ∀ k ≤ LB.m, NearbyCycles.GenericityConditionPolynomials.uQ W lam val v (NearbyCycles.GenericityConditionPolynomials.d0 W v) k = NearbyCycles.GenericityConditionPolynomials.uQ W lam val v δ k := by
      intro δ hδ k hk
      simp only [NearbyCycles.GenericityConditionPolynomials.uQ]
      rw [NearbyCycles.GenericityConditionPolynomials.phi_inj W.D ((hd k hk).trans (hδ k hk).symm)]
    have hcl : BlockGenericityAtPlace LB.m (fun a b => (β v).blk a = (β v).blk b) (NearbyCycles.GenericityConditionPolynomials.uQ W lam val v (NearbyCycles.GenericityConditionPolynomials.d0 W v))
          (Ideal.absNorm (W.pa v).asIdeal : Ql l) ↔
        ∀ δ : ℕ → LB.IwahoriTorusMonoid, (∀ k ≤ LB.m, NearbyCycles.GenericityConditionPolynomials.SatisfiesGenericityHypothesis W v k (δ k)) →
          BlockGenericityAtPlace LB.m (fun a b => (β v).blk a = (β v).blk b) (NearbyCycles.GenericityConditionPolynomials.uQ W lam val v δ)
            (Ideal.absNorm (W.pa v).asIdeal : Ql l) :=
      ⟨fun h δ hδ => (blockGenericityAtPlace_congr (hu δ hδ)).mp h, fun h => h _ hd⟩
    rw [← hcl, blockGenericityAtPlace_iff_prod_ne_zero]
    simp only [eval₂_mul, eval₂_prod, eval₂_sub, eval₂_C, eval₂_one, apply_ite (eval₂ (algebraMap E (Ql l)) val),
      NearbyCycles.GenericityConditionPolynomials.eval_scaledClassMonomial]
    simp only [NearbyCycles.GenericityConditionPolynomials.placeNorm₅, map_pow, map_natCast, mul_ne_zero_iff, Finset.prod_ne_zero_iff]
    first | exact Iff.rfl | convert Iff.rfl
  · simp only [eval₂_one, ne_eq, one_ne_zero, not_false_eq_true, true_iff]
    intro δ hδ
    exact absurd (fun k hk => ⟨δ k, hδ k hk⟩) hex

end
end SemistableCompatibility.ParahoricGenericityPolynomial

namespace SemistableCompatibility.ParahoricLifting

theorem dlpP : SemistableCompatibility.ParahoricLifting.T.DlpP := by
  intro _ l _ E L _ _ q U Λ 𝒬 J hA _ O' _ _ LB 𝔇 W β lam
  obtain ⟨dl, hdl⟩ := NearbyCycles.PolynomialClearDenominators.exists_int (σ := LB.IwahoriDoubleCoset₃) (E := E) (∏ v : W.LA.V, SemistableCompatibility.ParahoricGenericityPolynomial.PvB W β lam v)
  refine ⟨dl, fun val => (hdl val).trans ?_⟩
  rw [SemistableCompatibility.ParahoricGenericityPolynomial.isBlockGeneric_iff, eval₂_prod, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, true_implies, SemistableCompatibility.ParahoricGenericityPolynomial.eval_ne_zero_iff_blockGenericityAtPlace]

end SemistableCompatibility.ParahoricLifting

end
end
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)
open IwahoriModel (Rank)
set_option linter.unusedVariables false

noncomputable section
namespace SemistableCompatibility.ParahoricGenericRelation

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {LA : Classicality.LocalDataAtPrime p O E} {L : CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L] {pa : LA.V → AdelicSymplecticBasics.Pl L}
  {κa : ∀ v, LA.K v ≃+* AdelicSymplecticBasics.Fv L (pa v)} (hl : Classicality.IsLocA LA pa κa)

theorem mem_kpG_iff_mem_blockParahoric {m : ℕ} (β : LA.V → SymplecticTransfer.Blocks m) (g : LA.G m) :
    g ∈ SemistableCompatibility.ParahoricLifting.kpG LA β ↔ ∀ v, g v ∈ SemistableCompatibility.ParahoricLifting.blockParahoric (NearbyCycles.LocalFieldIwahoriMembership.ldC hl v) (β v) := by
  have e : {g : LA.G m | ∀ v i j, (g v).val i j ∈ LA.Ov v ∧ (g v)⁻¹.val i j ∈ LA.Ov v ∧
      ((β v).blk j < (β v).blk i → (g v).val i j * ((LA.ϖ v)⁻¹ : (LA.K v)ˣ) ∈ LA.Ov v)} =
      Set.univ.pi fun v => {x : GL (Fin m) (LA.K v) | x ∈ EichlerShimuraIwahori.IwahoriHeckeStatements.integralGL₂ (NearbyCycles.LocalFieldIwahoriMembership.ldC hl v) m ∧
        ∀ a b, (β v).blk b < (β v).blk a →
          (x : Matrix (Fin m) (Fin m) (LA.K v)) a b * (((NearbyCycles.LocalFieldIwahoriMembership.ldC hl v).ϖ⁻¹ : (LA.K v)ˣ) : LA.K v) ∈
            (NearbyCycles.LocalFieldIwahoriMembership.ldC hl v).O} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    exact forall_congr' fun v => ⟨fun h => ⟨⟨fun i j => (h i j).1, fun i j => (h i j).2.1⟩,
      fun i j hij => (h i j).2.2 hij⟩, fun h i j => ⟨h.1.1 i j, h.1.2 i j, h.2 i j⟩⟩
  have h1 : ∀ v, (1 : GL (Fin m) (LA.K v)) ∈ {x : GL (Fin m) (LA.K v) | x ∈ EichlerShimuraIwahori.IwahoriHeckeStatements.integralGL₂ (NearbyCycles.LocalFieldIwahoriMembership.ldC hl v) m ∧
        ∀ a b, (β v).blk b < (β v).blk a →
          (x : Matrix (Fin m) (Fin m) (LA.K v)) a b * (((NearbyCycles.LocalFieldIwahoriMembership.ldC hl v).ϖ⁻¹ : (LA.K v)ˣ) : LA.K v) ∈
            (NearbyCycles.LocalFieldIwahoriMembership.ldC hl v).O} := by
    intro v
    refine ⟨(EichlerShimuraIwahori.IwahoriHeckeStatements.integralGL₂ (NearbyCycles.LocalFieldIwahoriMembership.ldC hl v) m).one_mem, fun a b hab => ?_⟩
    have hne : a ≠ b := fun h => by subst h; exact lt_irrefl _ hab
    rw [Units.val_one, Matrix.one_apply_ne hne, zero_mul]
    exact (NearbyCycles.LocalFieldIwahoriMembership.ldC hl v).O.zero_mem
  unfold SemistableCompatibility.ParahoricLifting.kpG
  rw [e, Subgroup.closure_pi h1, Subgroup.mem_pi]
  simp only [Set.mem_univ, true_implies]
  rfl

end

theorem genRelB {F : Type} [Field F] {m : ℕ} (S : Fin m → Fin m → Prop) (uI uG : ℕ → F) (q C : F) (hC : C ≠ 0)
    (hrel : ∀ k ≤ m, uI k = uG k * C ^ k) (h1 : ∀ k ≤ m, uG k ≠ 0)
    (h2 : ∀ a b : Fin m, a ≠ b → S a b → q ^ a.val * uG (a + 1) / uG a ≠ q * (q ^ b.val * uG (b + 1) / uG b)) :
    (∀ k ≤ m, uI k ≠ 0) ∧
      ∀ a b : Fin m, a ≠ b → S a b → q ^ a.val * uI (a + 1) / uI a ≠ q * (q ^ b.val * uI (b + 1) / uI b) := by
  refine ⟨fun k hk => by rw [hrel k hk]; exact mul_ne_zero (h1 k hk) (pow_ne_zero _ hC), fun a b hab hS => ?_⟩
  rw [hrel (a + 1) a.isLt, hrel a a.isLt.le, hrel (b + 1) b.isLt, hrel b b.isLt.le]
  exact NearbyCycles.GenericRatioRelation.ratio_ne hC (h1 a a.isLt.le) (h1 b b.isLt.le) a b (h2 a b hab hS)

end SemistableCompatibility.ParahoricGenericRelation

namespace SemistableCompatibility.ParahoricLifting
open ChangeOfWeight ChangeOfWeight.CharpolyCoefficientIndex ReciprocityAssembly.A

set_option maxHeartbeats 1000000 in
theorem parahoric_kilP_holds : SemistableCompatibility.ParahoricLifting.T.IwahoriToParahoricTransfer := by
  intro hIw _ l _ E L _ _ q U Λ 𝒬 J hA _ O' _ _ LB 𝔇 W J' K' T lam V V₂ 𝒦₀ j z β hfd hr hI hoe hlam hLnk hAnch hz
    hzo hK' hgen
  obtain ⟨V', ev, nv, e₂, hevF, hDlMi, hnvAct, hnvIw, hnv1, hnvDiag, descentField1, he₂F, hact₂⟩ := hLnk
  let Lc : ∀ v, EichlerShimuraIwahori.IwahoriHeckeStatements.DiscretelyValuedFieldData (W.LA.K v) := fun v => NearbyCycles.LocalFieldIwahoriMembership.ldC W.loc v
  let lift := NearbyCycles.DiagonalMatrixLift.liftH W.D
  let ac : NearbyCycles.DiagonalMatrixLift.MiS W.LA LB.m →* Module.End (PS E hA) V.X :=
    { toFun := fun g => ((ev.symm : V'.X →ₗ[PS E hA] V.X) ∘ₗ V'.act (lift g)) ∘ₗ (ev : V.X →ₗ[PS E hA] V'.X)
      map_one' := by ext x; simp
      map_mul' := fun g h => by ext x; simp }
  let nvI : W.P.Δ → PS E hA := fun δ => algebraMap O' (PS E hA) (nv (W.e δ))
  let tU : W.LA.V → ℕ → LB.IwahoriDoubleCoset₃ := fun v k => LB.cls ⟨NearbyCycles.DiagonalMatrixLift.dk W.D v k, NearbyCycles.DiagonalMatrixLift.dk_mem_Dl W.D v k⟩
  have key := hIw l (PS E hA) (GLq L Rank.r) (W.LA.G LB.m) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ T.P.Δ Unit (GLLines L Rank.r) U
    (fun n => 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n) W.Pk.𝒟 W.P T.P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp W.e (MulEquiv.refl _) 𝔇 W.φ W.ε
    T.𝔇 T.φ T.ε LB.m W.LA.V W.LA.K Lc β (MulEquiv.refl _) tU (NearbyCycles.DiagonalMatrixLift.MiS W.LA LB.m) V V₂ (ev.trans e₂) ac nvI
    𝒦₀ j z W.pat T.pat (T.generalLinearAtP₂.iot.trans W.generalLinearAtP₂.iot.symm)
    NearbyCycles.GenericRatioRelation.l_mem
    (fun v => NearbyCycles.LocalFieldIwahoriMembership.absNorm_pow (W.pa v) ((W.loc.mem (W.pa v)).2 ⟨v, rfl⟩))
    (fun g => by rw [W.kk]; exact NearbyCycles.LocalFieldIwahoriMembership.mem_iwahori_iff_forall_place₃ W.loc g)
    (fun g => by rw [T.hK, hK']; exact SemistableCompatibility.ParahoricGenericRelation.mem_kpG_iff_mem_blockParahoric W.loc β g)
    (fun g => by rw [T.hK]; exact Iff.of_eq (congrArg (fun S : Set (W.LA.G LB.m) => g ∈ S) T.hΔ))
    (fun g => Iff.rfl)
    (fun v k _ => (W.tcl _ _ (NearbyCycles.DiagonalMatrixLift.map_diagonalLift_eq_torus W.D v k)).trans (NearbyCycles.TorusCentreLift.tor_eq (LB := LB) Lc (fun w => rfl) v k))
    (fun i x => (he₂F i (ev x)).trans (hevF i x))
    (fun g i x hx => by
      show ev.symm (V'.act (lift g) (ev x)) ∈ V.F i
      rw [← hevF, LinearEquiv.apply_symm_apply]
      exact V'.stab i _ _ ((hevF i x).2 hx))
    (fun δ' g hδ x => by
      show V₂.act δ' (e₂ (ev x)) = e₂ (ev (ev.symm (V'.act (lift g) (ev x))))
      rw [LinearEquiv.apply_symm_apply]
      refine hact₂ δ' (lift g) (fun v a b => ?_) (ev x)
      rw [hδ]
      exact (NearbyCycles.DiagonalMatrixLift.fv_liftM_apply W.D g.1 _ v a b).symm)
    (fun δ g hδ x => by
      have hlift : (lift g : LB.UniformiserPowerDetMonoid) = ⟨(W.e δ).1, hDlMi (W.e δ)⟩ := by
        apply Subtype.ext
        rw [NearbyCycles.DiagonalMatrixLift.liftH_val]
        ext a b
        apply NearbyCycles.DiagonalMatrixLift.ext_placeComponent W.D
        intro v
        refine (NearbyCycles.DiagonalMatrixLift.fv_liftM_apply W.D g.1 (NearbyCycles.DiagonalMatrixLift.mem_integralMatrices_iff.1 g.2) v a b).trans ?_
        have := W.D.φ_eq (W.e δ) v a b
        rw [W.he δ, hδ] at this
        exact this
      calc ac g x = ev.symm (V'.act (lift g) (ev x)) := rfl
        _ = ev.symm (V'.act ⟨(W.e δ).1, hDlMi (W.e δ)⟩ (ev x)) := by rw [hlift]
        _ = ev.symm (algebraMap O' (PS E hA) (nv (W.e δ)) • ev (V.act (W.e δ) x)) := by
          rw [hnvAct (W.e δ) (hDlMi (W.e δ)) x]
        _ = nvI δ • V.act (W.e δ) x := by rw [LinearEquiv.map_smul, LinearEquiv.symm_apply_apply])
    (fun δ δ' h => by
      show algebraMap O' (PS E hA) (nv (W.e δ)) = algebraMap O' (PS E hA) (nv (W.e δ'))
      congr 1
      rw [W.cls] at h
      have hq : Relation.EqvGen LB.DcR (W.e δ) (W.e δ') := Quot.eqvGen_exact h
      suffices hs : ∀ a b, Relation.EqvGen LB.DcR a b → nv a = nv b from hs _ _ hq
      intro a b hab
      induction hab with
      | rel a b hab =>
        obtain ⟨k, hk, k', hk', e⟩ := hab
        have eb : b = ⟨k, Submonoid.subset_closure (Or.inl hk)⟩ * a * ⟨k', Submonoid.subset_closure (Or.inl hk')⟩ :=
          Subtype.ext e
        rw [eb, hnvIw _ _ _ hk hk']
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2)
    (by
      show algebraMap O' (PS E hA) (nv (W.e 1)) = 1
      rw [map_one W.e, hnv1, map_one])
    (fun v g hg => by
      have hlift : ((lift g : LB.UniformiserPowerDetMonoid) : LB.IntegralMatrix₂) = Matrix.diagonal fun _ => NearbyCycles.DiagonalMatrixLift.xv W.D v :=
        NearbyCycles.TorusCentreLift.liftM_center W.D Lc (fun w => rfl) v g.1 _ hg
      obtain ⟨c, N, hc, hact⟩ := descentField1 (NearbyCycles.DiagonalMatrixLift.xv W.D v) (hlift ▸ (lift g).2)
      refine ⟨algebraMap O' (PS E hA) c, N, ?_, fun x => ?_⟩
      · have := map_dvd (algebraMap O' (PS E hA)) hc
        rwa [map_pow, map_natCast] at this
      · show ev.symm (V'.act (lift g) (ev x)) = _
        have e3 : lift g = ⟨_, hlift ▸ (lift g).2⟩ := Subtype.ext hlift
        rw [e3, hact, LinearEquiv.map_smul, LinearEquiv.symm_apply_apply])
    (hAnch V j) hz
  intro r hr'
  have hne : ∀ e, (((LB.τ e LB.ϖp : O') : E) : Ql l) ≠ 0 := by
    intro e h0
    have h2 : ((LB.τ e LB.ϖp : O') : E) = 0 := by exact_mod_cast h0
    rw [W.D.τ_eq] at h2
    have h3 := (map_eq_zero_iff _ (RingHom.injective (W.LA.τ (W.D.em e)).toRingHom)).1 h2
    rw [W.D.op_ϖ] at h3
    exact Units.ne_zero _ h3
  let Cv : W.LA.V → Ql l := fun v => ∏ e ∈ Finset.univ.filter (fun e => W.LA.pl (W.D.em e) = v),
    (((LB.τ e LB.ϖp : O') : E) : Ql l) ^ (-MinorMonomialLattice.wDet (lam e))
  have hC : ∀ v, Cv v ≠ 0 := fun v => Finset.prod_ne_zero_iff.2 fun e _ => zpow_ne_zero _ (hne e)
  have hfin := fun v => SemistableCompatibility.ParahoricGenericRelation.genRelB (m := LB.m) (fun a b => (β v).blk a = (β v).blk b)
    (fun k => z (𝔇.alg l (nvI (W.P.t (tU v k))) * 𝔇.utT l (tU v k)))
    (fun k => z (𝔇.utT l (tU v k)) * ∏ e ∈ Finset.univ.filter (fun e => W.LA.pl (W.D.em e) = v),
      (((LB.τ e LB.ϖp : O') : E) : Ql l) ^ (∑ a ∈ Finset.univ.filter (fun a : Fin LB.m => a.val < k), lam e a.rev))
    (Ideal.absNorm (W.pa v).asIdeal : Ql l) (Cv v) (hC v)
    (fun k hk => (map_mul z _ _).trans ((congrArg (· * z (𝔇.utT l (tU v k)))
      (NearbyCycles.DiagonalHeckeOperatorValue.diagonal_value_eq_prod_uniformiser_pow W lam hlam nv hnvDiag hoe z hzo v k hk)).trans
        ((mul_right_comm _ _ _).trans (congrArg (· * _) (mul_comm _ _)))))
    (hgen v (fun k => ⟨NearbyCycles.DiagonalMatrixLift.dk W.D v k, NearbyCycles.DiagonalMatrixLift.dk_mem_Dl W.D v k⟩) (fun k _ => NearbyCycles.DiagonalMatrixLift.map_diagonalLift_eq_torus W.D v k)).1
    (hgen v (fun k => ⟨NearbyCycles.DiagonalMatrixLift.dk W.D v k, NearbyCycles.DiagonalMatrixLift.dk_mem_Dl W.D v k⟩) (fun k _ => NearbyCycles.DiagonalMatrixLift.map_diagonalLift_eq_torus W.D v k)).2
  exact key (fun v => (hfin v).1) (fun v => (hfin v).2) r hr'

end SemistableCompatibility.ParahoricLifting

end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData)
open ChangeOfWeight ChangeOfWeight.PatchingLocalRings

noncomputable section
namespace SemistableCompatibility.ParahoricGenericity
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}

theorem isBlockGeneric_of_no_ratio_eq (b : WeightChangeBaseData E L D Q J S r Λp) (β : b.W.LA.V → SymplecticTransfer.Blocks Rank.r) (lam : b.LocalRingAtRank.Emb → Fin Rank.r → ℤ)
    (α : b.Pd.V → Fin Rank.r → Ql l) (val : b.LocalRingAtRank.IwahoriDoubleCoset₃ → Ql l)
    (hOrd : b.Pd.Ord lam α (fun _ => 1) val) (hα : ∀ v i, α v i ≠ 0)
    (hgen : ∀ v (a c : Fin Rank.r), a ≠ c → (β (b.Cp.pv v)).blk a = (β (b.Cp.pv v)).blk c →
      α v a ≠ (l : Ql l) ^ b.Pd.f v * α v c) :
    SemistableCompatibility.ParahoricLifting.IsBlockGeneric b.W β lam val := by
  intro v δ hδ
  obtain ⟨v', rfl⟩ := b.Cp.pv.surjective v
  dsimp only
  have hcls : ∀ k ≤ Rank.r, b.LocalRingAtRank.cls (δ k) = b.Pd.tU v' k := fun k hk => by
    obtain ⟨δ', h1, h2⟩ := b.Cp.tU v' k hk
    rw [h1, SemistableCompatibility.LocalResidueCardinality.phi_inj b.W.D (Subtype.ext ((hδ k hk).trans h2.symm))]
  let _ : Fintype b.LocalRingAtRank.Emb := b.LocalRingAtRank.ft
  have hprod : ∀ k : ℕ, (∏ e ∈ Finset.univ.filter (fun e => b.W.LA.pl (b.W.D.em e) = b.Cp.pv v'),
      (((b.LocalRingAtRank.τ e b.LocalRingAtRank.ϖp : b.O') : E) : Ql l) ^ (∑ a ∈ Finset.univ.filter (fun a : Fin Rank.r => a.val < k), lam e a.rev)) =
      ∏ δ ∈ b.Pd.T v', b.Pd.π v' δ ^ PeriodModule.partialWeightSum (fun a : Fin Rank.r => lam (b.Pd.em v' δ) a.rev) k := fun k => by
    symm
    apply Finset.prod_nbij (b.Pd.em v')
    · intro d hd; simpa using (b.Cp.em v').mapsTo hd
    · exact (b.Cp.em v').injOn
    · intro e he; simpa using (b.Cp.em v').surjOn (by simpa using he)
    · intro d hd; rw [b.Cp.π v' d hd, PeriodModule.partialWeightSum, Finset.sum_filter]
  simp only [hprod]
  have hq : (Ideal.absNorm (b.W.pa (b.Cp.pv v')).asIdeal : Ql l) = (l : Ql l) ^ b.Pd.f v' := by
    rw [← SemistableCompatibility.LocalResidueCardinality.card_eq_absNorm b.W.loc, b.Cp.q v']; push_cast; rfl
  have hr := SemistableCompatibility.RefinedEigenvalueRatios.ratio2 b.Pd hOrd hα v' (fun k => b.LocalRingAtRank.cls (δ k)) hcls
  refine ⟨fun k hk => by convert hr.1 k hk using 3, ?_⟩
  intro a1 a2 hne hblk heq
  apply hgen v' a1 a2 hne hblk
  exact SemistableCompatibility.RefinedEigenvalueRatios.last _ _ _ _ _ _ _ _ _ _ hq (hr.2 a1 a1.isLt) (hr.2 a2 a2.isLt) heq

theorem f_pos (b : WeightChangeBaseData E L D Q J S r Λp) (v : b.Pd.V) : 0 < b.Pd.f v := by
  have h := SemistableCompatibility.LocalResidueCardinality.card_eq_absNorm b.W.loc (b.Cp.pv v)
  rw [b.Cp.q v] at h
  rcases Nat.eq_zero_or_pos (b.Pd.f v) with h0 | h0
  · rw [h0, pow_zero, eq_comm, Ideal.absNorm_eq_one_iff] at h
    exact absurd h (b.W.pa (b.Cp.pv v)).isPrime.ne_top
  · exact h0

end SemistableCompatibility.ParahoricGenericity
end
end
