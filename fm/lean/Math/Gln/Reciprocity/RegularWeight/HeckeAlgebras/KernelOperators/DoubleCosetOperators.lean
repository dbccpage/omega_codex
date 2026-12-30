import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeValues.FullSymmetricFunctions
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SphericalRelations.Descent
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.AuxiliaryLevel
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.PolynomialTruncation
section

open ChangeOfWeight Filter NumberField CategoryTheory
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open ArithmeticGroupCohomology (GLa)
open NormFunctor (LvJ)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace SatakeDoubleCosetOperators
open UnitTorsionStatements SatakeSubmultiset
section lev
variable {L : Fld} [NumberField L] [IsCMField L] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {𝒬 : GlobalLevelData Λ m (GLa L m)} {J : LvJ L m} {ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool}
  {A : Type} [CommRing A] {J' : Ideal A} {Γ Z : Type} [Group Γ] [MulAction (GLa L m) Z] [MulAction Γ Z] {h : ℕ}
  {η : Fin h → A} {O : Type} [CommRing O] [Algebra O A] {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} (Pk : CochainPackage 𝒬 J' Γ Z η c)

theorem op_eq (hG : GeneralLinearGlobalData 𝒬 J ix) {n : ℕ} {i i' : 𝒬.I n} (hii : ix n i = ix n i') (X : ModuleCat.{0} A)
    (x : ((Pk.𝒞.F n).obj X).V) : 𝒬.op J' n i • x = 𝒬.op J' n i' • x := by
  obtain ⟨o1, -, -⟩ := _root_.NonPolarizableAndCovers.SphericalOperatorLevel.ops_at hG n i (w := (ix n i).1) (k := (ix n i).2.1) (b := (ix n i).2.2) rfl
  obtain ⟨o2, -, -⟩ := _root_.NonPolarizableAndCovers.SphericalOperatorLevel.ops_at hG n i' (w := (ix n i).1) (k := (ix n i).2.1) (b := (ix n i).2.2) hii.symm
  apply Pk.hC.inj n X
  rw [_root_.NonPolarizableAndCovers.SphericalOperatorLevel.e_op, _root_.NonPolarizableAndCovers.SphericalOperatorLevel.e_op, _root_.NonPolarizableAndCovers.HeckeSumVanishing.hs_congr (_root_.NonPolarizableAndCovers.SphericalOperatorLevel.e_inv Pk n X x) o1, _root_.NonPolarizableAndCovers.HeckeSumVanishing.hs_congr (_root_.NonPolarizableAndCovers.SphericalOperatorLevel.e_inv Pk n X x) o2]

theorem val_tW_X_eq_op (n : ℕ) (i : 𝒬.I n) : InvariantRing.val _ _ (𝒬.tW J' n (MvPolynomial.X i)) = 𝒬.op J' n i := rfl
end lev
section pk
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 2)] {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F} {o : F.Lc.V → Bool}

theorem kill_two {Φ : PowerSeriesCellFamily Z o} (hΦ : Φ.Ok) (n : ℕ) (s : F.𝒬₂.WeylInvariantLevelRing F.I n)
    (hs : ∀ X (x : ((Z.Pk₂.𝒞.F n).obj X).V), InvariantRing.val _ _ s • x = 0) (X : ModuleCat.{0} (PS E 2))
    (v : ((Φ.𝒳₂.F n).obj X).V) : TensorExtensionRing.inl (OE E) (PS E 2) _ s • v = 0 := by
  apply (hΦ.ex₂.2.1 n X).1
  rw [hΦ.ex₂.1.lin, map_zero]
  exact _root_.NonPolarizableAndCovers.SphericalOperatorLevel.d_kill Z.Pk₂ n s hs _ _

theorem inf_kill {Φ : PowerSeriesCellFamily Z o} (hΦ : Φ.Ok) (s : ∀ n, F.𝒬₂.WeylInvariantLevelRing F.I n)
    (hs : ∀ n X (x : ((Z.Pk₂.𝒞.F n).obj X).V), InvariantRing.val _ _ (s n) • x = 0) :
    ∀ n X (v : (((Φ.𝒳₂.inf F.Gl.π).F n).obj X).V), TensorExtensionRing.inl (OE E) (PS E 2) _ (s n) • v = 0 :=
  fun n X v => kill_two hΦ n (s n) (hs n) X v

theorem cone_kil_C_inl_of_smul_eq_zero {Φ : PowerSeriesCellFamily Z o} (hΦ : Φ.Ok) (j : ℕ) (s : ∀ n, F.𝒬₂.WeylInvariantLevelRing F.I n)
    (hs : ∀ n X (x : ((Z.Pk₂.𝒞.F n).obj X).V), InvariantRing.val _ _ (s n) • x = 0) :
    ((Φ.SiegelParabolicTower.cy IntegralDuality.InvariantDownwardFamily.all (bdP F.Gl.π)).cone Φ.θP).KillsCohomology₂ U j (fun n => MvPolynomial.C (TensorExtensionRing.inl (OE E) (PS E 2) _ (s n))) :=
  _root_.NonPolarizableAndCovers.ConeAnnihilation.cone_kil_C_of_kills_objects _ _ _ _ _ _ _ (inf_kill hΦ s hs) j

theorem smul_modP_eq_zero_of_annihilates {Φ : PowerSeriesCellFamily Z o} (hΦ : Φ.Ok) (j : ℕ) (s : ∀ n, F.𝒬₂.WeylInvariantLevelRing F.I n)
    (hs : ∀ n X (x : ((Z.Pk₂.𝒞.F n).obj X).V), InvariantRing.val _ _ (s n) • x = 0) (x : ModP Φ j) :
    ((fun n => MvPolynomial.C (TensorExtensionRing.inl (OE E) (PS E 2) _ (s n))) : ConePolynomialRing F) • x = 0 :=
  (Classicality.twLaw_holds _ U).2.2.2.1 _ j _ (cone_kil_C_inl_of_smul_eq_zero hΦ j s hs) x
end pk
end SatakeDoubleCosetOperators
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField CategoryTheory
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace SatakeLabels
open UnitTorsionStatements SatakeSubmultiset

theorem satakeOperatorLabels_holds : SatakeOperatorLabels := by
  intro Rk l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 o Φ hΦ j z' hz i y hy
  have h0 := hz.2 _ (SatakeDoubleCosetOperators.smul_modP_eq_zero_of_annihilates hΦ j (fun n => y n - F.𝒬₂.tW F.I n (MvPolynomial.X (i n))) fun n X x => by
    rw [map_sub, sub_smul]
    rcases hy n with ⟨j', hj, hyn⟩ | ⟨hk, hyn⟩
    · rw [hyn, SatakeDoubleCosetOperators.val_tW_X_eq_op, SatakeDoubleCosetOperators.val_tW_X_eq_op, SatakeDoubleCosetOperators.op_eq Z.Pk₂ hF.generalLinearData hj, sub_self]
    · rw [hyn, map_one, one_smul, SatakeDoubleCosetOperators.val_tW_X_eq_op,
        _root_.NonPolarizableAndCovers.SphericalOperatorLevel.op_zero Z.Pk₂ hF.generalLinearData (Prod.ext rfl (Prod.ext hk rfl)) X x, sub_self])
  have e : ((fun n => MvPolynomial.C (TensorExtensionRing.inl (OE E) (PS E 2) _ (y n - F.𝒬₂.tW F.I n (MvPolynomial.X (i n))))) : ConePolynomialRing F) =
      (fun n => MvPolynomial.C (TensorExtensionRing.inl (OE E) (PS E 2) _ (y n))) -
        fun n => MvPolynomial.C (TensorExtensionRing.inl (OE E) (PS E 2) _ (F.𝒬₂.tW F.I n (MvPolynomial.X (i n)))) := by
    funext n
    simp only [Pi.sub_apply, map_sub]
  rw [e, map_sub, sub_eq_zero] at h0
  exact h0

end SatakeLabels
end Classicality

end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField

noncomputable section
namespace ChangeOfWeight.DegreeCardinalityCount
open ChangeOfWeight.EmbeddingExtensionDegree
variable {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}

theorem card_omg_of_not (m : ℕ) (p : Prop) (hp : ¬ p) : Nat.card (FramedDeformation.Omg m p) = 2 * (m * m) := by
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun x h => absurd h hp))]
  simp [Nat.card_eq_fintype_card]

theorem card_omg_false (m : ℕ) : Nat.card (FramedDeformation.Omg m False) = 2 * (m * m) := card_omg_of_not m False id

theorem sum_subtype_eq_sum_filter_ideals {T : Finset (Ideal Zb)} (p : Ideal Zb → Prop) (f : Ideal Zb → ℕ) :
    ∑ P : {P : T // p P.1}, f P.1.1 = ∑ P ∈ T with p P, f P := by
  rw [← Finset.sum_coe_sort (T.filter p)]
  exact Fintype.sum_equiv
    ⟨fun P => ⟨P.1.1, Finset.mem_filter.2 ⟨P.1.2, P.2⟩⟩, fun P => ⟨⟨P.1, (Finset.mem_filter.1 P.2).1⟩,
      (Finset.mem_filter.1 P.2).2⟩, fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl

theorem sumDeg (I : PatchingInputRecord L n₀ mC l ι E) :
    ∑ P : I.D.PlacesAboveResidueChar₂, PerfectRingCohomology.deg l L P.1.1 = Module.finrank ℚ (PolarisedDeformation.kp L) := by
  have hok := I.top.ok
  have hF := I.top.hF
  have hL := I.top.hL
  have hK : FiniteDimensional ℚ L := hL ▸ hok.cm.fd
  rw [sum_subtype_eq_sum_filter_ideals (fun P => (l : Zb) ∈ P) (PerfectRingCohomology.deg l L)]
  refine degEq hK (hF ▸ hok.reps) (fun P hP _ => ?_) (fun P hm ho => hok.ell P hm (hF ▸ ho))
  have := hok.split P hP
  rw [hF, hL] at this
  exact this

theorem dimension_count_eq (I : PatchingInputRecord L n₀ mC l ι E) (G₀ fr : ℕ)
    (hG : G₀ = Nat.card (FramedDeformation.Omg (n₀ * mC) I.D.pol) + I.q)
    (hf : fr + 1 = Nat.card (FramedDeformation.Omg (n₀ * mC) I.D.pol) * (Nat.card (FramedDeformation.FramedPlace I.D.F I.D.T) + 1)) :
    (fr + (if I.D.pol then 0 else 1) = Nat.card (FramedDeformation.Omg (n₀ * mC) I.D.pol) * (Nat.card (FramedDeformation.FramedPlace I.D.F I.D.T) + 1)) ∧
    (I.q - AutomorphicCohomology.lz L (n₀ * mC)) + fr = I.D.dim I.dp + G₀ := by
  have hp := I.top.polarization_condition
  refine ⟨by rw [if_neg hp]; exact hf, ?_⟩
  have hN : 2 ≤ n₀ * mC := I.one_lt
  have hΩ := card_omg_of_not (n₀ * mC) _ hp
  have hT : Nat.card I.D.T = Nat.card I.D.PlacesAboveResidueChar₂ + Nat.card {P : I.D.T // (l : Zb) ∉ P.1} := by
    rw [← Nat.card_sum]; exact Nat.card_congr (Equiv.sumCompl (fun P : I.D.T => (l : Zb) ∈ P.1)).symm
  have hK₀ : FiniteDimensional ℚ L := I.top.hL ▸ I.top.ok.cm.fd
  have : NumberField I.D.F := @NumberField.mk _ _ inferInstance (I.top.hF ▸ PolarisedDeformation.th2.finiteDimensional_kp₂ hK₀)
  have hP : Nat.card (FramedDeformation.FramedPlace I.D.F I.D.T) =
      Nat.card I.D.PlacesAboveResidueChar₂ + Nat.card {P : I.D.T // (l : Zb) ∉ P.1} + Module.finrank ℚ I.D.F := by
    show Nat.card (I.D.T ⊕ InfinitePlace I.D.F) = _
    rw [Nat.card_sum, hT, I.top.card_infinitePlace₂]
  have hdim : I.D.dim I.dp = I.dp + Nat.card (FramedDeformation.Omg (n₀ * mC) I.D.pol) * Nat.card {P : I.D.T // (l : Zb) ∉ P.1} +
      FramedDeformation.omR (n₀ * mC) I.D.pol * Module.finrank ℚ I.D.F := rfl
  have homR : FramedDeformation.omR (n₀ * mC) I.D.pol = (n₀ * mC) ^ 2 := by simp [FramedDeformation.omR, hp]
  have hdpe := I.top.tangentBound_eq
  rw [card_omg_false] at hdpe
  have he : 2 * ((n₀ * mC) * (n₀ * mC - 1) / 2) = (n₀ * mC) * (n₀ * mC - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
  have hs : ∑ P : I.D.PlacesAboveResidueChar₂, 2 * (PerfectRingCohomology.deg l L P.1.1 * ((n₀ * mC) * (n₀ * mC - 1) / 2)) =
      Module.finrank ℚ (PolarisedDeformation.kp L) * ((n₀ * mC) * (n₀ * mC - 1)) := by
    rw [← sumDeg I, Finset.sum_mul]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [show 2 * (PerfectRingCohomology.deg l L P.1.1 * (n₀ * mC * (n₀ * mC - 1) / 2)) =
      PerfectRingCohomology.deg l L P.1.1 * (2 * (n₀ * mC * (n₀ * mC - 1) / 2)) by ring, he]
  have hfF : Module.finrank ℚ I.D.F = Module.finrank ℚ (PolarisedDeformation.kp L) := by rw [I.top.hF]
  have hcp : Fintype.card (AutomorphicRepresentationsGL.CP L) = Module.finrank ℚ (PolarisedDeformation.kp L) := DerivedPatching.FiniteDetectionOfClasses.card_complexPlaces_eq_finrank_realSubfield
  have hlz : AutomorphicCohomology.lz L (n₀ * mC) = Module.finrank ℚ (PolarisedDeformation.kp L) * (n₀ * mC) - 1 := by
    simp only [AutomorphicCohomology.lz, hcp]
  have hK : FiniteDimensional ℚ L := I.top.hL ▸ I.top.ok.cm.fd
  have hpos : 0 < Module.finrank ℚ (PolarisedDeformation.kp L) := by
    have := PolarisedDeformation.th2.finiteDimensional_kp₂ hK; exact Module.finrank_pos
  have hlq : AutomorphicCohomology.lz L (n₀ * mC) ≤ I.q := I.lq
  rw [hlz] at hlq ⊢
  rw [hdim, hdpe, hs, homR, hΩ, hG, hΩ, hfF]
  rw [hP, hΩ, hfF] at hf
  have h1 : 1 ≤ Module.finrank ℚ (PolarisedDeformation.kp L) * (n₀ * mC) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have h2 : 1 ≤ n₀ * mC := by omega
  zify [h1, hlq, h2] at hf ⊢
  linear_combination hf
end ChangeOfWeight.DegreeCardinalityCount
end
end
