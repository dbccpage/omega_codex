import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.WeightCorrespondence
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.PatchedAnnihilator
import Gln.Reciprocity.RegularWeight.Families.Patching.AutomorphicSide
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.CoefficientFunctor
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.KernelOperators.IwahoriHyperspecialLevels
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ prodGL)
open ChangeOfWeight.PatchingLocalRings

noncomputable section
namespace ChangeOfWeight
namespace LevelComparisonBound
section
variable {L : Fld} [NumberField L] {m : ℕ} {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}

theorem levI_apply_of_not_mem (J : LvJ L m) {w : AdelicSymplecticBasics.Pl L} (hw : w ∉ UnitaryTraceFormula.ovP L l) : PatchingLocalRings.iwahoriLevelAbove l J w = J w := by
  simp [PatchingLocalRings.iwahoriLevelAbove, hw]

theorem levP_levI (J : LvJ L m) : levelAwayFromPrime l (PatchingLocalRings.iwahoriLevelAbove l J) = levelAwayFromPrime l J := by
  unfold levelAwayFromPrime; congr 1; funext w; by_cases hw : w ∈ UnitaryTraceFormula.ovP L l <;> simp [hw, PatchingLocalRings.iwahoriLevelAbove]

theorem generalLinearGlobalData_of_level (𝒬 : GlobalLevelData Λ m (GLa L m)) (J : LvJ L m) (ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool)
    (h : GeneralLinearGlobalData 𝒬 (PatchingLocalRings.iwahoriLevelAbove l J) ix) : GeneralLinearGlobalData 𝒬 J ix where
  K := h.K.trans (levP_levI J)
  proj := h.proj
  emb := h.emb
  inj := h.inj
  off n i := ⟨(h.off n i).1, (levI_apply_of_not_mem J (h.off n i).1).symm.trans (h.off n i).2⟩
  ops n i := by
    obtain ⟨h1, h2, h3⟩ := h.ops n i
    exact ⟨h1, (levI_apply_of_not_mem J h1).symm.trans h2, h3⟩
end

theorem finAt_mono {l : ℕ} [Fact l.Prime] {E : Cf l} {𝒢 Γ : Type} [Group 𝒢] [Group Γ] (ι : Γ →* 𝒢) {d : ℕ}
    (W : Γ →* Matrix (Fin d) (Fin d) (OE E)) (K : Subgroup 𝒢) {D D' : ℕ} (h : FinAt E ι W K D) (hD : D ≤ D') :
    FinAt E ι W K D' := fun j => ⟨(h j).1, fun hj => (h j).2 (lt_of_le_of_lt hD hj)⟩

theorem card_le (L : Fld) [NumberField L] (m : ℕ) :
    Fintype.card (AutomorphicRepresentationsGL.CP L) * m ^ 2 - 1 ≤ m ^ 2 * Module.finrank ℚ L := by
  have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank L
  have : Fintype.card (AutomorphicRepresentationsGL.CP L) ≤ Module.finrank ℚ L := by
    have e : Fintype.card (AutomorphicRepresentationsGL.CP L) = NumberField.InfinitePlace.nrComplexPlaces L := by
      rw [Fintype.card_eq_nat_card, NumberField.InfinitePlace.nrComplexPlaces, Fintype.card_eq_nat_card]
    omega
  calc Fintype.card (AutomorphicRepresentationsGL.CP L) * m ^ 2 - 1 ≤ Fintype.card (AutomorphicRepresentationsGL.CP L) * m ^ 2 := Nat.sub_le _ _
    _ ≤ Module.finrank ℚ L * m ^ 2 := Nat.mul_le_mul_right _ this
    _ = m ^ 2 * Module.finrank ℚ L := Nat.mul_comm _ _
end LevelComparisonBound
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality IsLocalRing Filter MvPolynomial

noncomputable section
namespace ChangeOfWeight
namespace EvaluationAnnihilator
section
variable {R : Type} [CommRing R]

theorem sub_ev (p : MvPolynomial Unit R) :
    ∃ h : MvPolynomial Unit R, p - C (eval (fun _ => (1 : R)) p) = (X () - 1) * h := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp⟩
  | add p p' hp hp' =>
    obtain ⟨h, eh⟩ := hp; obtain ⟨h', eh'⟩ := hp'
    refine ⟨h + h', ?_⟩
    rw [map_add, map_add, mul_add, ← eh, ← eh']; ring
  | mul_X p u hp =>
    obtain ⟨h, eh⟩ := hp
    refine ⟨h * X u + C (eval (fun _ => (1 : R)) p), ?_⟩
    have : u = () := rfl
    subst this
    simp only [map_mul, eval_X, mul_one]
    linear_combination (X () : MvPolynomial Unit R) * eh
end

section
variable {A Δ : Type} [CommRing A] [Monoid Δ] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Unit U) {R : ℕ → Type}
  [∀ n, CommRing (R n)] (φ : ∀ n, MvPolynomial Unit (R n) ≃+* 𝔇.H n) {l : ℕ} [Fact l.Prime] (z₁ : (∀ n, R n) →+* Ql l)

def ev1 : (∀ n, 𝔇.H n) →+* ∀ n, R n :=
  RingHom.pi fun n => ((eval fun _ => (1 : R n)).comp (φ n).symm.toRingHom).comp (Pi.evalRingHom _ n)

def basePointHom : (∀ n, 𝔇.H n) →+* Ql l := z₁.comp (ev1 𝔇 φ)

theorem zz_phi_C (r : ∀ n, R n) : basePointHom 𝔇 φ z₁ (fun n => φ n (C (r n))) = z₁ r := by
  simp only [basePointHom, ev1, RingHom.coe_comp, Function.comp_apply]
  congr 1; funext n; simp

theorem zz_ut_eq_one (hut : ∀ n, 𝔇.ut n () = φ n (X ())) : basePointHom 𝔇 φ z₁ (fun n => 𝔇.ut n ()) = 1 := by
  simp only [basePointHom, ev1, RingHom.coe_comp, Function.comp_apply, hut]
  have : (RingHom.pi fun n => ((eval fun _ => (1 : R n)).comp (φ n).symm.toRingHom).comp (Pi.evalRingHom _ n))
      (fun n => φ n (X ())) = 1 := by funext n; simp
  rw [this, map_one]

theorem ann_le (M : ProfiniteCoefficientModule A Δ) (hut : ∀ n, 𝔇.ut n () = φ n (X ()))
    (hone : (fun n => 𝔇.ut n () - 1) ∈ 𝔇.PatchedCohomologyAnnihilator₂ M)
    (hK : ∀ r : ∀ n, R n, (fun n => φ n (C (r n))) ∈ 𝔇.PatchedCohomologyAnnihilator₂ M → z₁ r = 0) :
    𝔇.PatchedCohomologyAnnihilator₂ M ≤ RingHom.ker (basePointHom 𝔇 φ z₁) := by
  intro f hf
  rw [RingHom.mem_ker]
  choose h eh using fun n => sub_ev ((φ n).symm (f n))
  set g : ∀ n, 𝔇.H n := fun n => φ n (C (eval (fun _ => (1 : R n)) ((φ n).symm (f n)))) with hg
  have e1 : f - g = (fun n => 𝔇.ut n () - 1) * fun n => φ n (h n) := by
    funext n
    simp only [Pi.sub_apply, Pi.mul_apply, hg, hut]
    rw [← map_one (φ n), ← map_sub, ← map_mul, ← eh, map_sub, RingEquiv.apply_symm_apply]
  have hgI : g ∈ 𝔇.PatchedCohomologyAnnihilator₂ M := by
    have : g = f - (f - g) := by abel
    rw [this, e1]
    exact Ideal.sub_mem _ hf (Ideal.mul_mem_right _ _ hone)
  have hz : basePointHom 𝔇 φ z₁ g = 0 := by rw [hg, zz_phi_C]; exact hK _ hgI
  have : f = g + (fun n => 𝔇.ut n () - 1) * fun n => φ n (h n) := by rw [← e1]; abel
  rw [this, map_add, map_mul, hz, zero_add]
  have : (fun n => 𝔇.ut n () - 1 : ∀ n, 𝔇.H n) = (fun n => 𝔇.ut n ()) - 1 := rfl
  rw [this, map_sub, zz_ut_eq_one 𝔇 φ z₁ hut, map_one, sub_self, zero_mul]
end
end EvaluationAnnihilator
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (Level)

noncomputable section
namespace ChangeOfWeight
namespace TwoModuleComparison
open EvaluationAnnihilator
section
variable {l : ℕ} [Fact l.Prime] {A Δ : Type} [CommRing A] [Monoid Δ] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)] (𝔇 : PatchedFunctor A Δ Unit U) (φ : ∀ n, MvPolynomial Unit (R n) ≃+* 𝔇.H n)
  (z₁ : (∀ n, R n) →+* Ql l)

theorem null_eq (V : ProfiniteCoefficientModule A Δ) (hK : ∀ r : ∀ n, R n, (fun n => φ n (C (r n))) ∈ 𝔇.PatchedCohomologyAnnihilator₂ V → z₁ r = 0)
    (hnull : ∀ f : ∀ n, 𝔇.H n, (∀ᶠ n in (U : Filter ℕ), f n = 0) → f ∈ 𝔇.PatchedCohomologyAnnihilator₂ V)
    (y x : ∀ n, R n) (h : ∀ᶠ n in (U : Filter ℕ), y n = x n) : z₁ y = z₁ x := by
  have hm : (fun n => φ n (C ((y - x) n))) ∈ 𝔇.PatchedCohomologyAnnihilator₂ V := by
    apply hnull
    filter_upwards [h] with n hn
    rw [Pi.sub_apply, hn, sub_self, map_zero, map_zero]
  have h0 := hK _ hm
  rw [map_sub] at h0
  exact sub_eq_zero.1 h0

theorem zz_s_eq (s : ∀ n, A →+* R n) (hs : ∀ n x, 𝔇.s n x = φ n (C (s n x))) (x : A) :
    basePointHom 𝔇 φ z₁ (fun n => 𝔇.s n x) = z₁ (fun n => s n x) := by
  have h1 : (fun n => 𝔇.s n x) = fun n => φ n (C (s n x)) := funext fun n => hs n x
  rw [h1, zz_phi_C]

theorem alg_eq (x : A) : 𝔇.alg l x = algebraMap (∀ n, 𝔇.H n) (𝔇.Tr l) (fun n => 𝔇.s n x) := rfl

theorem up_eq {PP : ℕ → Type} [∀ n, CommRing (PP n)] (β : ∀ n, PP n →+* R n) (bb : ∀ n, PP n) :
    upP 𝔇 l φ β bb = algebraMap (∀ n, 𝔇.H n) (𝔇.Tr l) (fun n => φ n (C (β n (bb n)))) := rfl
end

structure ModulePairData {A Δ : Type} [CommRing A] [IsLocalRing A] [Monoid Δ] (V V₀ : ProfiniteCoefficientModule A Δ) {q : ℕ} (η : Fin q → A) : Prop where
  res : Finite (A ⧸ maximalIdeal A)
  cpl : IsAdicComplete (maximalIdeal A) A
  fin : Module.Finite A V.X
  hV : ∀ i, V.F i = maximalIdeal A ^ i • ⊤
  hV₀ : ∀ i, V₀.F i = maximalIdeal A ^ i • ⊤
  reg : RingTheory.Sequence.IsWeaklyRegular V.X (List.ofFn η)
  red : RedBy (Ideal.span (Set.range η)) V V₀

theorem core (hNak : T.PatchedNakayama) (hUp : T.SupportToBaseSystem) {l : ℕ} [Fact l.Prime] {E : Cf l} {A Γ' 𝒢' Δ Y : Type} [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] [Algebra (OE E) A] [Group Γ'] [Group 𝒢'] [Monoid Δ] [MulAction Γ' Y]
    {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] {𝒳 : PrimeToPFunctor A Γ' U R} {P : HeckeMonoidDatum Γ' 𝒢' Unit}
    {𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ' Y} {e : P.Δ ≃* Δ} {𝔇 : PatchedFunctor A Δ Unit U} {φ : ∀ n, MvPolynomial Unit (R n) ≃+* 𝔇.H n}
    {ε : ∀ n (a : FiniteCoefficientModule A Δ) j, (cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a))).X j ≃+ (𝔇.D n a).X j}
    (hP : IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε) (hI : 𝔇.I = maximalIdeal A) {V V₀ : ProfiniteCoefficientModule A Δ} {q : ℕ} {η : Fin q → A}
    (hM : ModulePairData V V₀ η) (z₁ : (∀ n, R n) →+* Ql l)
    (hK : ∀ r : ∀ n, R n, (fun n => φ n (C (r n))) ∈ 𝔇.PatchedCohomologyAnnihilator₂ V → z₁ r = 0)
    (hη : ∀ i, z₁ (fun n => 𝒳.s n (η i)) = 0)
    (ho : ∀ o : OE E, z₁ (fun n => 𝒳.s n (algebraMap (OE E) A o)) = o)
    {𝒢 Γ I₀ : Type} [Group 𝒢] [Group Γ] {K : Subgroup 𝒢}
    {a₀ : (Level.triv (OE E) K).Act (MvPolynomial I₀ (OE E))} {ι : Γ →* 𝒢} {d : ℕ}
    {W : Γ →* Matrix (Fin d) (Fin d) (OE E)} {PP : ℕ → Type} [∀ n, CommRing (PP n)]
    {γ : ∀ n, PP n →+* MvPolynomial I₀ (OE E)} {σ : OE E →+* ∀ n, PP n} {β : ∀ n, PP n →+* R n} {D : ℕ}
    (hfd : FiniteDimensional ℚ_[l] E) (hF : FinAt E ι W K D)
    (hc : ∀ 𝒦 : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule A Δ), IsAnchoredToPlainComplexes 𝔇 l 𝒦 →
      KillerComparison 𝒦 V₀ ((𝔇.alg l).comp (algebraMap (OE E) A)) a₀ ι W U PP γ σ (upP 𝔇 l φ β)) :
    ∃ (j : ℕ) (θ : MvPolynomial I₀ (OE E) →+* Ql l), (∀ o, θ (C o) = o) ∧
      (∀ f, (∀ k, AnnihilatesLatticeCohomology a₀ ι W (IntegersModMaximalPow E k) j f) → θ f = 0) ∧
      ∀ (bb : ∀ n, PP n) t (x : ∀ n, R n), (∀ᶠ n in (U : Filter ℕ), γ n (bb n) = t ∧ β n (bb n) = x n) → θ t = z₁ x := by
  obtain ⟨𝒦, -, hS, hX, hA⟩ := anchoredPlainDeltaFunctor_holds A Δ Unit U 𝔇 l Fact.out
  obtain ⟨hone, hnull⟩ := oneHeckeClassKills_holds 𝒳 P 𝒜 ℬ e 𝔇 φ ε V hP
  have hann := ann_le 𝔇 φ z₁ V (fun n => hP.ut n ()) hone hK
  obtain ⟨z, hz, j, hj⟩ := hNak l A Δ Unit U 𝔇 𝒦 V V₀ q η (basePointHom 𝔇 φ z₁) hM.res hM.cpl hI hA
    (fun a c d h => (hS a c d).2 h) (fun x a c h => (hX x a c h).1) hM.fin hM.hV hM.hV₀ hM.reg hM.red hann
    (fun i => (zz_s_eq 𝔇 φ z₁ 𝒳.s hP.s _).trans (hη i))
  have hzo : ∀ c : OE E, z (((𝔇.alg l).comp (algebraMap (OE E) A)) c) = c := fun c => by
    rw [RingHom.comp_apply, alg_eq, hz, zz_s_eq 𝔇 φ z₁ 𝒳.s hP.s, ho]
  obtain ⟨θ, h1, h2, h3⟩ := hUp 𝒦 V₀ _ a₀ ι W U PP γ σ (upP 𝔇 l φ β) D j z hfd hF (hc 𝒦 hA) hzo hj
  refine ⟨j, θ, h1, h2, fun bb t x h => ?_⟩
  rw [h3 bb t (h.mono fun n hn => hn.1), up_eq, hz, zz_phi_C]
  exact null_eq 𝔇 φ z₁ V hK hnull _ _ (h.mono fun n hn => hn.2)
end TwoModuleComparison
end ChangeOfWeight
end
end
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅)
open ChangeOfWeight.PatchingLocalRings

noncomputable section
namespace ChangeOfWeight
namespace LevelFiniteness

theorem finAt (hTop : NormFunctor.TopFin) {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {m d : ℕ}
    (ι : Ql l ≃+* ℂ) {J : LvJ L m} {S : Finset (AdelicSymplecticBasics.Pl L)} (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E))
    (hfd : FiniteDimensional ℚ_[l] E) (hm : 0 < m) (hJ : IsHyperspecialOutsideLevel l J S) :
    ∀ D ≥ m ^ 2 * Module.finrank ℚ L, FinAt E (arithmeticSubgroupEmbedding l J) W (levelAwayFromPrime l J) D := fun _ hD =>
  LevelComparisonBound.finAt_mono _ _ _ (hTop L m l ι hm J S E d W (levelAwayFromPrime l J) hJ hfd le_rfl ⟨J, hJ.lev, le_rfl⟩)
    ((LevelComparisonBound.card_le L m).trans hD)

theorem mid (hNak : T.PatchedNakayama) (hCmp : T.CmpOf) (hOcc : T.PatchedFibreOccurrence) (hUp : T.SupportToBaseSystem) (hTop : NormFunctor.TopFin)
    {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {m q r d : ℕ}
    [IsLocalRing (PS E (q + r + 1))] [IsNoetherianRing (PS E (q + r + 1))] {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
    {𝒬 : GlobalLevelData Λ m (GLa L m)} {J : LvJ L m} {S : Finset (AdelicSymplecticBasics.Pl L)} {ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool}
    {η : Fin q → PS E (q + r + 1)}
    {Pk : CochainPackage 𝒬 (maximalIdeal (PS E (q + r + 1))) (GLq L m) (AdelicGLBiSet L m) η (cStd (OE E) q m)}
    {𝒢 : Type} [Group 𝒢] {jp : GLa L m →* 𝒢} {P : HeckeMonoidDatum (GLq L m) 𝒢 Unit} {𝔇 : PatchedFunctor (PS E (q + r + 1)) P.Δ Unit U}
    {φ : ∀ n, MvPolynomial Unit (𝒬.WeylInvariantLevelRing (maximalIdeal (PS E (q + r + 1))) n) ≃+* 𝔇.H n} {ε}
    (hP : IsPatchedFunctor (Y := GLLines L m) Pk.𝒟 P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (MulEquiv.refl _) 𝔇 φ ε)
    (hI : 𝔇.I = maximalIdeal (PS E (q + r + 1))) (hAt : GeneralLinearAtP l jp J P) (ι : Ql l ≃+* ℂ)
    (hfd : FiniteDimensional ℚ_[l] E) (hm : 0 < m) (hU : (U : Filter ℕ) ≤ atTop) (hJ : IsHyperspecialOutsideLevel l J S) (hG : GeneralLinearGlobalData 𝒬 J ix)
    (hηX : ∀ i, η i = MvPowerSeries.X (iη q r i))
    (hcp : IsAdicComplete (maximalIdeal (PS E (q + r + 1))) (PS E (q + r + 1)))
    {sc : OE E} {a : Fin r → ℕ} (hsc : ‖(sc : Ql l)‖ < 1) {W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)}
    {V₂ : ProfiniteCoefficientModule (PS E (q + r + 1)) P.Δ} (hV : ∀ i, V₂.F i = maximalIdeal (PS E (q + r + 1)) ^ i • ⊤)
    (hL : ∃ eV : V₂.X ≃ₗ[PS E (q + r + 1)] (Fin d → PS E (q + r + 1) ⧸ patchingVariableIdeal q r sc a true),
      ∀ (γ : levelArithmeticSubgroup l J) (h : jp (rationalToAdelicGL₅ L m γ) ∈ P.Δ) x, eV (V₂.act ⟨_, h⟩ x) =
        ((W γ).map ((algebraMap (PS E (q + r + 1)) (PS E (q + r + 1) ⧸ patchingVariableIdeal q r sc a true)).comp
          (algebraMap (OE E) (PS E (q + r + 1))))).mulVec (eV x))
    {a₀ : (Level.triv (OE E) (levelAwayFromPrime l J)).Act (MvPolynomial (IxS m S) (OE E))} (hsys : IsSys a₀ (sphericalHeckeMultiset m S))
    {β : ∀ n, MvPolynomial (𝒬.I n ⊕ Fin q × Fin m) (OE E) →+* 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E (q + r + 1))) n}
    {dn : ∀ n, 𝒬.I n ⊕ Fin q × Fin m → IxS m S}
    (hβ : ∀ n, (∀ o, InvariantRing.val _ _ (β n (C o)) = 𝒬.o _ n (algebraMap (OE E) (PS E (q + r + 1)) o)) ∧
      (∀ a, β n (X (Sum.inl a)) = 𝒬.tW _ n (X a) ∧
        ix n a = ((dn n (Sum.inl a)).1.1, (dn n (Sum.inl a)).2.val + 1, true)) ∧
      ∀ v : Fin q × Fin m, 𝒬.IsElementarySymmetricInvariant _ n v.1 (v.2.val + 1) (β n (X (Sum.inr v))) ∧
        (dn n (Sum.inr v)).1.1 = Λ.w n v.1 ∧ (dn n (Sum.inr v)).2 = v.2)
    (z₁ : (∀ n, 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E (q + r + 1))) n) →+* Ql l)
    (hK : ∀ x : ∀ n, 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E (q + r + 1))) n, (fun n => φ n (C (x n))) ∈ 𝔇.PatchedCohomologyAnnihilator₂ V₂ → z₁ x = 0)
    (hη : ∀ i, z₁ (fun n => Pk.𝒟.s n (η i)) = 0)
    (ho : ∀ o : OE E, z₁ (fun n => Pk.𝒟.s n (algebraMap (OE E) (PS E (q + r + 1)) o)) = o) :
    ∃ (j : ℕ) (θ : MvPolynomial (IxS m S) (OE E) →+* Ql l), (∀ o, θ (C o) = o) ∧
      (∀ f, (∀ k, AnnihilatesLatticeCohomology a₀ (arithmeticSubgroupEmbedding l J) W (IntegersModMaximalPow E k) j f) → θ f = 0) ∧
      ∀ (i : IxS m S) (c : ∀ n, 𝒬.I n) (x : ∀ n, 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E (q + r + 1))) n),
        (∀ᶠ n in (U : Filter ℕ), ix n (c n) = (i.1.1, i.2.val + 1, true) ∧ x n = 𝒬.tW _ n (X (c n))) →
        θ (X i) = z₁ x := by
  obtain ⟨eV, heV⟩ := hL
  obtain ⟨f, V₀, e₀, hfη, -, -, he₀, hV₀, hres, hfin, hreg, hred, hact⟩ := fibreAtEtaZero_holds q r sc a V₂ eV hfd hsc hV
  have hηe : η = fun i => MvPowerSeries.X (iη q r i) := funext hηX
  have hM : TwoModuleComparison.ModulePairData V₂ V₀ η := ⟨hres, hcp, hfin, hV, hV₀, hηe ▸ hreg, hηe ▸ hred⟩
  have hF := finAt hTop ι W hfd hm hJ
  have hc := fun 𝒦 hA => hCmp hOcc plainLimit_finite_holds l E L m q d (q + r + 1) U Λ 𝒬 J S ix η Pk 𝒢 P.Δ Unit jp P (MulEquiv.refl _)
    𝔇 φ ε W f V₀ e₀ a₀ β dn 𝒦 hfd hm hU hJ hG hAt hP hsys hF (fun i => (congrArg f (hηX i)).trans (hfη i)) he₀ hV₀
    (fun γ h => hact ⟨_, h⟩ (W γ) (heV γ h)) hβ hres hcp hA
  obtain ⟨j, θ, h1, h2, h3⟩ := TwoModuleComparison.core hNak hUp hP hI hM z₁ hK hη ho hfd (hF _ le_rfl) hc
  refine ⟨j, θ, h1, h2, fun i c x h => h3 (fun n => X (Sum.inl (c n))) (X i) x (h.mono fun n hn => ?_)⟩
  obtain ⟨e1, e2⟩ := (hβ n).2.1 (c n)
  refine ⟨?_, e1.trans hn.2.symm⟩
  have e3 := e2.symm.trans hn.1
  have e4 : dn n (Sum.inl (c n)) = i :=
    Prod.ext (Subtype.ext (congrArg Prod.fst e3)) (Fin.ext (Nat.succ_injective (congrArg (fun t => t.2.1) e3)))
  exact (rename_X (dn n) (Sum.inl (c n))).trans (congrArg X e4)
end LevelFiniteness
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)

noncomputable section
namespace ChangeOfWeight
namespace ScalarCompatibility
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ} [IsLocalRing (PS E hA)]
  {O' : Subring E} {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U} (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇)

theorem thR_structure_eq_alg (x : PS E hA) : CharpolyCoefficientIndex.thR W (fun n => W.Pk.𝒟.s n x) = 𝔇.alg l x := by
  have h2 : (fun n => W.φ n (C (W.Pk.𝒟.s n x))) = fun n => 𝔇.s n x := funext fun n => (W.pat.s n x).symm
  show algebraMap (∀ n, 𝔇.H n) (𝔇.Tr l) (fun n => W.φ n (C (W.Pk.𝒟.s n x))) =
    algebraMap (∀ n, 𝔇.H n) (𝔇.Tr l) (fun n => 𝔇.s n x)
  exact congrArg _ h2

theorem z_s (z : 𝔇.Tr l →+* Ql l) (x : PS E hA) (c : Ql l) (h : z (𝔇.alg l x) = c) :
    (z.comp (CharpolyCoefficientIndex.thR W)) (fun n => W.Pk.𝒟.s n x) = c :=
  (RingHom.comp_apply _ _ _).trans ((congrArg z (thR_structure_eq_alg W x)).trans h)
end ScalarCompatibility
end ChangeOfWeight
end
end
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅)
open IwahoriModel (Rank)
open ChangeOfWeight.PatchingLocalRings

noncomputable section
namespace ChangeOfWeight
namespace TwinConstruction

theorem twin (hNak : T.PatchedNakayama) (hCmp : T.CmpOf) (hOcc : T.PatchedFibreOccurrence) (hUp : T.SupportToBaseSystem) (hTop : NormFunctor.TopFin)
    [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q r d : ℕ} {U : Ultrafilter ℕ}
    {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J₀ : LvJ L Rank.r} [IsLocalRing (PS E (q + r + 1))]
    {O' : Subring E} {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E (q + r + 1)) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}
    {W : ConcretePatchedFunctor l E L Λ 𝒬 J₀ (q + r + 1) LB 𝔇} {J : LvJ L Rank.r} {K' : Subgroup (W.LA.G LB.m)} (T : CharpolyCoefficientIndex.AuxiliaryLevelData W J K')
    (hN : IsNoetherianRing (PS E (q + r + 1))) {S : Finset (AdelicSymplecticBasics.Pl L)} {ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool}
    (ι : Ql l ≃+* ℂ) (hfd : FiniteDimensional ℚ_[l] E) (hU : (U : Filter ℕ) ≤ atTop) (hJ : IsHyperspecialOutsideLevel l J S)
    (hG : GeneralLinearGlobalData 𝒬 J ix) (hηX : ∀ i, W.η i = MvPowerSeries.X (iη q r i))
    (hcp : IsAdicComplete (maximalIdeal (PS E (q + r + 1))) (PS E (q + r + 1)))
    {sc : OE E} {a : Fin r → ℕ} (hsc : ‖(sc : Ql l)‖ < 1) {Wm : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)}
    {V₂ : ProfiniteCoefficientModule (PS E (q + r + 1)) T.P.Δ} (hLat : CharpolyCoefficientIndex.IsReducedLattice T (patchingVariableIdeal q r sc a true) Wm V₂)
    {a₀ : (Level.triv (OE E) (levelAwayFromPrime l J)).Act (MvPolynomial (IxS Rank.r S) (OE E))} (hsys : IsSys a₀ (sphericalHeckeMultiset Rank.r S))
    {β : ∀ n, MvPolynomial (𝒬.I n ⊕ Fin q × Fin Rank.r) (OE E) →+* 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E (q + r + 1))) n}
    {dn : ∀ n, 𝒬.I n ⊕ Fin q × Fin Rank.r → IxS Rank.r S}
    (hβ : ∀ n, (∀ o, InvariantRing.val _ _ (β n (C o)) = 𝒬.o _ n (algebraMap (OE E) (PS E (q + r + 1)) o)) ∧
      (∀ a, β n (X (Sum.inl a)) = 𝒬.tW _ n (X a) ∧
        ix n a = ((dn n (Sum.inl a)).1.1, (dn n (Sum.inl a)).2.val + 1, true)) ∧
      ∀ v : Fin q × Fin Rank.r, 𝒬.IsElementarySymmetricInvariant _ n v.1 (v.2.val + 1) (β n (X (Sum.inr v))) ∧
        (dn n (Sum.inr v)).1.1 = Λ.w n v.1 ∧ (dn n (Sum.inr v)).2 = v.2)
    (z : 𝔇.Tr l →+* Ql l) (hK : CharpolyCoefficientIndex.KillsPatchedAnnihilator T V₂ (z.comp (CharpolyCoefficientIndex.thR W)))
    (hη : ∀ i, z (𝔇.alg l (W.η i)) = 0)
    (ho : ∀ o : OE E, z (𝔇.alg l (algebraMap (OE E) (PS E (q + r + 1)) o)) = o) :
    ∃ (j : ℕ) (θ : MvPolynomial (IxS Rank.r S) (OE E) →+* Ql l), (∀ o, θ (C o) = o) ∧
      (∀ f, (∀ k, AnnihilatesLatticeCohomology a₀ (arithmeticSubgroupEmbedding l J) Wm (IntegersModMaximalPow E k) j f) → θ f = 0) ∧
      ∀ (i : IxS Rank.r S) (c : ∀ n, 𝒬.I n) (x : ∀ n, 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E (q + r + 1))) n),
        (∀ᶠ n in (U : Filter ℕ), ix n (c n) = (i.1.1, i.2.val + 1, true) ∧ x n = 𝒬.tW _ n (X (c n))) →
        θ (X i) = z (CharpolyCoefficientIndex.thR W x) := by
  obtain ⟨j, θ, h1, h2, h3⟩ := LevelFiniteness.mid hNak hCmp hOcc hUp hTop T.pat T.hI T.generalLinearAtP₂ ι hfd Rank.pos hU hJ hG hηX hcp hsc
    hLat.1 hLat.2 hsys hβ (z.comp (CharpolyCoefficientIndex.thR W)) hK (fun i => ScalarCompatibility.z_s W z _ _ (hη i))
    (fun o => ScalarCompatibility.z_s W z _ _ (ho o))
  exact ⟨j, θ, h1, h2, fun i c x h => (h3 i c x h).trans (RingHom.comp_apply _ _ _)⟩
end TwinConstruction
end ChangeOfWeight
end
end
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open IwahoriModel (Rank)
open ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps ChangeOfWeight.WeightDictionary

noncomputable section
namespace ChangeOfWeight
namespace T

theorem endOccurrenceAtEtaZero_holds : EndOccurrenceAtEtaZero := by
  intro hNak hCmp hOcc hUp hTop _ l _ E L _ _ q D Q J S r Λp b ι E₀ ϖ iw A₀ R' rad K0 T a d Wm V₂ a₀ z
    hfd hL hA hH hsys hLat hKil hLin hη
  have h1 := fun i => (congrArg (fun t => z (b.𝒜.𝔇.alg l t)) ((hH.eta i).2 0)).symm.trans (hη i 0)
  have hG := LevelComparisonBound.generalLinearGlobalData_of_level b.𝒬 J b.ix hL.generalLinearData.1
  have hβ := @InvariantRingOperators.isE_bt_and_dn_eq _ l _ E L _ _ q D Q J S r Λp b b.kA.lr E₀ hL iw R' rad K0 hH
  exact @TwinConstruction.twin hNak hCmp hOcc hUp hTop _ l _ E L _ _ q r d b.U b.Λ b.𝒬 (iwahoriLevelAbove l J) b.kA.lr b.O' b.LocalRingAtRank b.𝒜.𝔇 b.W J _ T
    b.kA.noeth S b.ix ι hfd hL.free hL.good.1 hG (fun i => (hH.eta i).1) b.kA.complete b.sc a hA.sc Wm V₂ hLat a₀ hsys _ _
    hβ z hKil h1 hLin

end T
end ChangeOfWeight

end
end
