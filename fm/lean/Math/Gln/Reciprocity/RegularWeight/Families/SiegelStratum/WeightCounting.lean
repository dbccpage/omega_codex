import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.TransportToStratum
import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.CentralTorusElements
section

open ChangeOfWeight Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace WindowCellCounting
open T FamilyNonvanishingStatements FamilyDegreeWindow

theorem one_le_card_complexPlaces (K : Fld) [NumberField K] [IsCMField K] : 1 ≤ Fintype.card (AutomorphicRepresentationsGL.CP K) := by
  have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [NumberField.IsTotallyComplex.nrRealPlaces_eq_zero, zero_add] at h
  have e : Fintype.card (AutomorphicRepresentationsGL.CP K) = NumberField.InfinitePlace.nrComplexPlaces K := by
    simp only [NumberField.InfinitePlace.nrComplexPlaces, Fintype.card_eq_nat_card]
  have hp : 0 < Module.finrank ℚ K := Module.finrank_pos
  omega

theorem greedy {V : Type} [Fintype V] (w : V → ℕ) (B a : ℕ) (v₀ : V) (hB : ∀ v, w v ≤ B) (ha : a ≤ ∑ v, w v) (h1 : 1 ≤ a) :
    ∃ u : Finset V, v₀ ∈ u ∧ a ≤ ∑ v ∈ u, w v ∧ ∑ v ∈ u, w v ≤ a + B := by
  have hex : ∃ n, ∃ u : Finset V, u.card = n ∧ v₀ ∈ u ∧ a ≤ ∑ v ∈ u, w v := ⟨_, Finset.univ, rfl, Finset.mem_univ _, ha⟩
  obtain ⟨u, hc, h0, hu⟩ := Nat.find_spec hex
  refine ⟨u, h0, hu, ?_⟩
  by_cases h : ∃ v ∈ u, v ≠ v₀
  · obtain ⟨v, hv, hne⟩ := h
    have hlt : (u.erase v).card < Nat.find hex := by rw [← hc]; exact Finset.card_erase_lt_of_mem hv
    have hn := Nat.find_min hex hlt
    have h2 : ¬ a ≤ ∑ x ∈ u.erase v, w x := fun h' => hn ⟨_, rfl, Finset.mem_erase.2 ⟨hne.symm, h0⟩, h'⟩
    have h3 := Finset.add_sum_erase u w hv
    have := hB v
    omega
  · have e : u = {v₀} := Finset.eq_singleton_iff_unique_mem.2 ⟨h0, fun x hx => by
      by_contra hx'; exact h ⟨x, hx, hx'⟩⟩
    rw [e, Finset.sum_singleton]
    have := hB v₀
    omega

theorem windowDegreeWithCell_holds : WindowDegreeWithCell := by
  intro Rk l _ E L _ _ q U _ _ F Z hF hZ hB hmid c hc
  have hd := hF.deg
  have hN := hF.many
  have htwo := hF.two
  have hdim := hB.dim
  rw [← hdim] at hN
  have hR : 4 ≤ Rank.r ^ 2 := by nlinarith
  have hw : ∀ v, Rank.r ^ 2 * F.Lc.d v ≤ Fintype.card (AutomorphicRepresentationsGL.CP L) - 4 := fun v => by
    have h1 := hN v
    have h2 := hd v
    rw [add_mul] at h1
    generalize Rank.r ^ 2 * F.Lc.d v = P at *
    omega
  have hA : 8 ≤ Fintype.card (AutomorphicRepresentationsGL.CP L) := by
    have h1 := hN F.v₀
    have h2 := hd F.v₀
    nlinarith
  have hs : ∑ v, Rank.r ^ 2 * F.Lc.d v = AutomorphicCohomology.middleDegree L := by rw [hmid, Finset.mul_sum]
  have hM : 8 ≤ AutomorphicCohomology.middleDegree L := by rw [hmid, ← hdim]; nlinarith
  obtain ⟨u, h0, h1, h2⟩ := greedy (fun v => Rank.r ^ 2 * F.Lc.d v) (Fintype.card (AutomorphicRepresentationsGL.CP L) - 4)
    (AutomorphicCohomology.middleDegree L + 5 - c - Fintype.card (AutomorphicRepresentationsGL.CP L)) F.v₀ hw (by rw [hs]; omega) (by omega)
  have h3 : ∑ v ∈ u, Rank.r ^ 2 * F.Lc.d v ≤ AutomorphicCohomology.middleDegree L := by
    rw [← hs]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ u)
  have hfil : (Finset.univ.filter fun v => decide (v ∈ u) = true) = u := by ext v; simp
  have hsh : shK (F := F) (fun v => decide (v ∈ u)) = ∑ v ∈ u, Rank.r ^ 2 * F.Lc.d v := by
    unfold shK; rw [hfil, Finset.mul_sum]
  refine ⟨fun v => decide (v ∈ u), AutomorphicCohomology.middleDegree L + 1 - ∑ v ∈ u, Rank.r ^ 2 * F.Lc.d v, by simpa using h0, ?_, ?_, ?_, ?_⟩
  all_goals (try rw [hsh])
  all_goals
    generalize ∑ v ∈ u, Rank.r ^ 2 * F.Lc.d v = P at *
    omega
theorem midEq_holds : MidEq := by
  intro _ Rk l _ E L _ _ q U _ _ F Z hF hZ hB
  show Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP L) = _
  rw [hB.dim]
end WindowCellCounting
end Classicality
end
end
section

namespace Classicality
open T FamilyNonvanishingStatements FamilyDegreeWindow WindowCellCounting

theorem zMidOf_holds (hB : BaseEx) (hW : DegreeWindowOverBase) (hF : FamEx) (hP : TransportToSiegelStratum) (hO : SiegelToInteriorPrime) : ZMidOf :=
  middleDegree_of_cell_of_transport_of_interiorPrime (cellFamilyNonvanishing_of_window hB midEq_holds hW windowDegreeWithCell_holds hF) hP hO

end Classicality

end
section

open ChangeOfWeight Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
open T FamilyNonvanishingStatements FamilyDegreeWindow

theorem degreeWindowOverBase_holds : FamilyDegreeWindow.DegreeWindowOverBase := by
  intro gs ma liw pid cf Rk l _ E L _ _ q U _ _ F Z hF hZ hBnd B hBo
  obtain ⟨𝒳B, eB, fB, aB, MB⟩ := B
  obtain ⟨ν, hν, hfin⟩ := hBnd.un
  have hirr : Irreducible F.ϖ := hF.coefficientConditions.irr
  have hgood := TorusExponentStrictAntitone.good hirr hF.coefficientConditions.cpl hF.coefficientConditions.fin
  obtain ⟨M₀, hM₀⟩ := (ma (PowerSeries (OE E)) (OE E) F.PG.Δ (F.Lc.dbl.MonomialExponent Rank.r) (PowerSeries.C F.ϖ) LocalDataAtPrime.deg Z.C Z.𝔟
    PowerSeries.constantCoeff hgood).1
  obtain ⟨q₀, hq₀⟩ := hZ.occ M₀ hM₀
  have hI : Z.Pk₂.𝒟.I = Ideal.span {F.ϖ} := Z.Pk₂.hD.I.trans (Z.Pk₂.hE.I.trans Z.Pk₂.hC.I)
  have hd := TorusExponentStrictAntitone.diag_of F.Lc.dbl (fun C β η 𝔞 hp a h ha =>
    (liw l (OE E) E F.ϖ F.Lc.dbl hF.coefficientConditions Rank.r).2.2.2.2 C β η 𝔞 hp pid a h ha) F.PG.Δ hF.kg.2 Z.𝔟 hZ.pts
    (F.PG.t (.inl ())) _ (hF.tg _) TorusExponentStrictAntitone.torusExponent_strictAnti
  have hu : F.ϖ ^ Z.h * (Z.u₀ : OE E) ≠ 0 := mul_ne_zero (pow_ne_zero _ hirr.ne_zero) Z.u₀.ne_zero
  have hv : (fun _ : Fin Rank.r => (1 : L)) ≠ 0 := fun h => by
    have := congrFun h ⟨0, by have := hF.two; omega⟩
    simp at this
  have : Nonempty (GLLines L Rank.r) := ⟨(Projectivization.mk L (fun _ : Fin Rank.r => (1 : L)) hv : Projectivization L (Fin Rank.r → L))⟩
  obtain ⟨c, hc, hw⟩ := gs l E F.ϖ (GLq L Rank.r) (F.Lc.dbl.G Rank.r) (IxG F.Lc.V Rank.r) (F.Lc.dbl.MonomialExponent Rank.r) U
    (fun n => F.𝒬₂.WeylInvariantLevelRing F.I n) Z.Pk₂.𝒟 F.PG LocalDataAtPrime.deg Z.C Z.𝔟 𝒳B eB (fB : PowerSeries (OE E) →+* PS E 2) MB (.inl ())
    Z.ζ aB hF.fd hirr hI hBo.ex₂.1 hBo.ex₂.2.1 hBo.ex₂.2.2 hBo.x0 hBo.mg hd.1 hd.2 hZ.con hBo.aug
    (GLLines L Rank.r) (Fintype.card (AutomorphicRepresentationsGL.CP L) - 1) (AutomorphicCohomology.middleDegree L - 1) ν M₀ (F.ϖ ^ Z.h * Z.u₀) hu hν hBnd.g0 hfin hM₀ ⟨q₀, hq₀⟩
  refine ⟨c, hc, fun j hcj hjc o Φ hΦ hB => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hB
  subst h1 h3 h4
  have key := hw j hcj hjc (fun _ => MvPolynomial.monomial (centralExponent Rank.r o) 1) (fun _ => MvPolynomial.monomial (TorusCentralAction.inverseCentralMonomial Rank.r o) 1)
    Φ.c₀ (Units.map (algebraMap ℤ_[l] (OE E)).toMonoidHom (Φ.ε (.inl ()))) hΦ.cen
    (fun n N x => TorusCentralAction.centralMonomial_mul_inverse_smul F.Lc F.PG hF.tg (Z.Pk₂.𝒟.F n) N o x)
  unfold GeneralLinearConeNonvanishing PowerSeriesCellFamily.pointOnFirstRing
  rw [CentralHeckeScalar.rho_theta Φ]
  exact key
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq siegel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace WeightComparisonNormFactor
open T FamilyNonvanishingStatements FamilyDegreeWindow PowerSeriesVariableMap
section pk
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} (Z : TwistedFamilyData F)

theorem s2 (n : ℕ) : Z.Pk₂.𝒟.s n = algebraMap (OE E) (F.𝒬₂.WeylInvariantLevelRing F.I n) := by
  refine RingHom.ext fun a => ?_
  have h : InvariantRing.val _ (NormFunctor.WQ (q + q) Rank.r) (Z.Pk₂.𝒟.s n a) = InvariantRing.val _ _ (algebraMap (OE E) (F.𝒬₂.WeylInvariantLevelRing F.I n) a) := by
    rw [Z.Pk₂.hD.hs, Z.Pk₂.hE.s, Z.Pk₂.hC.s]
    rfl
  exact Subtype.val_injective h

theorem st (n : ℕ) : Z.Pkt.𝒟.s n = algebraMap (OE E) (F.𝒬t.WeylInvariantLevelRing F.I n) := by
  refine RingHom.ext fun a => ?_
  have h : InvariantRing.val _ (NormFunctor.WQ q (2 * Rank.r)) (Z.Pkt.𝒟.s n a) = InvariantRing.val _ _ (algebraMap (OE E) (F.𝒬t.WeylInvariantLevelRing F.I n) a) := by
    rw [Z.Pkt.hD.hs, Z.Pkt.hE.s, Z.Pkt.hC.s]
    rfl
  exact Subtype.val_injective h

theorem ideal_eq_span_uniformizer_second : Z.Pk₂.𝒟.I = Ideal.span {F.ϖ} := by rw [Z.Pk₂.hD.I, Z.Pk₂.hE.I, Z.Pk₂.hC.I]

theorem ideal_eq_span_uniformizer_t : Z.Pkt.𝒟.I = Ideal.span {F.ϖ} := by rw [Z.Pkt.hD.I, Z.Pkt.hE.I, Z.Pkt.hC.I]

omit [Rank] in
theorem exists_isExt_bijective_maximalIdeal₂ (eeb : ExtExB) {Γ : Type} [Group Γ] {R₀ : ℕ → Type} [∀ n, CommRing (R₀ n)] [∀ n, Algebra (OE E) (R₀ n)]
    (𝒳₀ : PrimeToPFunctor (OE E) Γ U R₀) [IsLocalRing (PS E 2)] (hs : ∀ n, 𝒳₀.s n = algebraMap (OE E) (R₀ n))
    (hI : 𝒳₀.I.map (algebraMap (OE E) (PS E 2)) ≤ maximalIdeal (PS E 2)) :
    ∃ (𝒳 : PrimeToPFunctor (PS E 2) Γ U fun n => TensorExtensionRing (OE E) (PS E 2) (R₀ n)) (e : _),
      IsExt 𝒳₀ 𝒳 e ∧ (∀ n X, Function.Bijective (e n X)) ∧ 𝒳.I = maximalIdeal (PS E 2) := by
  obtain ⟨𝒳, e, h1, hx, hb⟩ := eeb (OE E) (PS E 2) Γ U R₀ 𝒳₀ (maximalIdeal _) hs hI
  exact ⟨𝒳, e, hx, hb, h1⟩

theorem ext2 (eeb : ExtExB) [IsLocalRing (PS E 2)] (hϖ : Irreducible F.ϖ) :
    ∃ (𝒳 : PrimeToPFunctor (PS E 2) (GLq L Rank.r) U fun n => TensorExtensionRing (OE E) (PS E 2) (F.𝒬₂.WeylInvariantLevelRing F.I n)) (e : _),
      IsExt Z.Pk₂.𝒟 𝒳 e ∧ (∀ n X, Function.Bijective (e n X)) ∧ 𝒳.I = maximalIdeal (PS E 2) :=
  exists_isExt_bijective_maximalIdeal₂ eeb Z.Pk₂.𝒟 (s2 Z) (map_le hϖ _ (ideal_eq_span_uniformizer_second Z))

theorem exists_isExt_bijective_maximalIdeal (eeb : ExtExB) [IsLocalRing (PS E 2)] (hϖ : Irreducible F.ϖ) :
    ∃ (𝒳 : PrimeToPFunctor (PS E 2) (UUq L) U fun n => TensorExtensionRing (OE E) (PS E 2) (F.𝒬t.WeylInvariantLevelRing F.I n)) (e : _),
      IsExt Z.Pkt.𝒟 𝒳 e ∧ (∀ n X, Function.Bijective (e n X)) ∧ 𝒳.I = maximalIdeal (PS E 2) :=
  exists_isExt_bijective_maximalIdeal₂ eeb Z.Pkt.𝒟 (st Z) (map_le hϖ _ (ideal_eq_span_uniformizer_t Z))
end pk

section loc
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field E] [Algebra O E]
  [Algebra ℚ_[p] E] [Algebra ℤ_[p] O] {ϖ : O} {L : LocalDataAtPrime p O E}

omit [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] in
theorem unitaryWeight_position_eq_add {m : ℕ} (o : L.V → Bool) (β : L.dbl.Emb → Fin m → ℤ) (sh : ℤ) (e : L.Emb) (b : Bool) (i : Fin m) :
    wtU L.pl o β sh e (cellBlockPosition m (o (L.pl e)) b i) = β (e, b) i + if o (L.pl e) then (if b then -sh else sh) else 0 := by
  have hi := i.2
  cases ho : o (L.pl e) <;> cases b <;> simp [wtU, cellBlockPosition, posB, ho, hi, sub_eq_add_neg]

omit [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] in
theorem generalLinearWeight_unitaryWeight_cancel {m : ℕ} (o : L.V → Bool) (β : L.dbl.Emb → Fin m → ℤ) (sh : ℤ) : wtG o (wtU L.pl o β sh) sh = β := by
  funext ⟨e, b⟩ i
  simp only [wtG, unitaryWeight_position_eq_add]
  cases o (L.pl e) <;> cases b <;> simp

theorem epsEx (ceb : ConcreteClassicalityStatement) (hO : CoefficientRingConditions p O E ϖ) {m ρ : ℕ} {Γ Γ' σt σ : Type} [Group Γ] [Group Γ'] {π : Γ →* Γ'}
    {s : Γ' →* Γ} {ιP : Γ →* L.Par m} {Pt : HeckeMonoidDatum Γ (L.G (2 * m)) σt} {PG : HeckeMonoidDatum Γ' (L.dbl.G m) σ} {ex a₀ o mm}
    (hc : CeS L m ρ π s ιP Pt PG ex a₀ o mm) {C : ℕ} {β η : L.dbl.Emb → Fin m → ℤ}
    (𝔞 : MonoidActionMatrices (PowerSeries O) Pt.Δ (L.MonomialExponent (2 * m)) (PowerSeries.C ϖ) LocalDataAtPrime.deg C)
    (𝔟 : MonoidActionMatrices (PowerSeries O) PG.Δ (L.dbl.MonomialExponent m) (PowerSeries.C ϖ) LocalDataAtPrime.deg C)
    (ha : LocalDataAtPrime.Pts (wtU L.pl o β m) (wtU L.pl o η 0) 𝔞) (hb : LocalDataAtPrime.Pts β η 𝔟) {h : ℕ}
    (gap : ∀ e i j, β (e, false) i + (h + 1) + m ^ 2 + 2 * m < β (e, true) j) :
    ∃ ε : σt → ℤ_[p]ˣ, ∀ a, ∃ r : ℕ, ((ε a : ℤ_[p]) : ℚ_[p]) * ∏ v ∈ Finset.univ.filter (fun v => o v),
      Algebra.norm ℚ_[p] (L.ϖ v : L.K v) ^ ((m : ℤ) * ∑ i, (ex a v (posB m false i) - ex a v (posB m true i))) =
        (p : ℚ_[p]) ^ r := by
  obtain ⟨ε, ζ, hε, -⟩ := ceb p O E ϖ L hO m ρ Γ Γ' σt σ π s ιP Pt PG ex a₀ o mm C _ _ 𝔞 𝔟 (h + 1) h hc ha
    (by rw [generalLinearWeight_unitaryWeight_cancel, generalLinearWeight_unitaryWeight_cancel]; exact hb) (Nat.lt_succ_self h) (fun e i j => by
      have := gap e i j
      have hm : (0 : ℤ) ≤ m := Int.natCast_nonneg m
      rw [unitaryWeight_position_eq_add, unitaryWeight_position_eq_add]
      cases o (L.pl e) <;> simp <;> omega)
  exact ⟨ε, hε⟩
end loc
end WeightComparisonNormFactor
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq siegel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace FamilyExistenceProof
open T FamilyNonvanishingStatements FamilyDegreeWindow FamilyExistenceStatements
theorem famExR_holds : FamExR := by
  intro ceb eeb bce ma liw pid cf tlaw Rk l _ E L _ _ q U _ _ F Z hF hZ hB hM B hBo o ho hc0
  obtain ⟨c₀, hc₀⟩ := hc0
  obtain ⟨𝒳t, et, hxt, hbt, hIt⟩ := WeightComparisonNormFactor.exists_isExt_bijective_maximalIdeal Z eeb hF.coefficientConditions.irr
  obtain ⟨𝔞, h𝔞⟩ : ∃ 𝔞 : MonoidActionMatrices (PowerSeries (OE E)) F.Pt.Δ (F.Lc.MonomialExponent (2 * Rank.r)) (PowerSeries.C F.ϖ) LocalDataAtPrime.deg Z.C,
      LocalDataAtPrime.Pts (wtU F.Lc.pl o Z.β Rank.r) (wtU F.Lc.pl o Z.η 0) 𝔞 := by
    have := hM o
    rw [← hF.kt.2] at this
    exact this
  obtain ⟨Mt, hMt⟩ := (ma _ (PS E 2) _ _ _ _ _ 𝔞 (B.f : PowerSeries (OE E) →+* PS E 2)
    (by rw [TwoVariableRenaming.fC _ hBo.x0]; exact PowerSeriesVariableMap.goodBase_twoVar_powerSeries hF.fd hF.coefficientConditions.irr)).1
  obtain ⟨ε, hε⟩ := WeightComparisonNormFactor.epsEx ceb hF.coefficientConditions (hB.cellCondition o ho) 𝔞 Z.𝔟 h𝔞 hZ.pts hZ.gap
  exact ⟨⟨𝒳t, et, B.𝒳₂, B.e₂, B.f, B.aug, 𝔞, Mt, B.M, ε, c₀⟩,
    ⟨ho, ⟨hxt, hbt, hIt⟩, hBo.ex₂, hBo.x0, hBo.aug, h𝔞, hMt, hBo.mg, hε, hc₀⟩, rfl, rfl, rfl, rfl⟩
end FamilyExistenceProof

theorem baseEx_holds : FamilyDegreeWindow.BaseEx := by
  intro eeb ma liw pid cf tlaw Rk l _ E L _ _ q U _ _ F Z hF hZ
  obtain ⟨𝒳, e, hx, hb, hI⟩ := WeightComparisonNormFactor.ext2 Z eeb hF.coefficientConditions.irr
  obtain ⟨M, hM⟩ := (ma (PowerSeries (OE E)) (PS E 2) F.PG.Δ (F.Lc.dbl.MonomialExponent Rank.r) (PowerSeries.C F.ϖ) LocalDataAtPrime.deg Z.C Z.𝔟
    ((PowerSeriesVariableMap.mapX E : PowerSeries (OE E) →ₐ[ℤ_[l]] PS E 2) : PowerSeries (OE E) →+* PS E 2) (PowerSeriesVariableMap.mapX_C hF.fd hF.coefficientConditions.irr)).1
  exact ⟨⟨𝒳, e, PowerSeriesVariableMap.mapX E, PowerSeriesVariableMap.constantCoeffAlgHomTwoVar E, M⟩, ⟨⟨hx, hb, hI⟩, PowerSeriesVariableMap.mapX_x0, PowerSeriesVariableMap.constantCoeffAlgHomTwoVar_apply, hM⟩⟩

theorem famEx_holds : FamilyDegreeWindow.FamEx := FamilyExistenceStatements.famEx_of FamilyExistenceProof.famExR_holds CentralMonomialValueUnit.centralMonomialValueUnit_holds

end Classicality
end
end
