import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.GeneralLemmas

open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL IsLev)
open DerivedPatching (cc)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes CyclotomicTowerGroup BlockMatrix₃ GlobalLiftingData BlockLocalCondition OPt)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace NormFunctor.EigensystemFrobeniusTraces
variable {L : Fld} [NumberField L] [IsCMField L] {m l : ℕ} [Fact l.Prime]

theorem aeval_eq {I : Type} {E : Cf l} (θ : MvPolynomial I (OE E) →+* Ql l) (hθ : ∀ o, θ (C o) = o)
    (f : MvPolynomial I (OE E)) : aeval (fun i => θ (X i)) f = θ f := by
  have : (aeval (fun i => θ (X i)) : MvPolynomial I (OE E) →ₐ[OE E] Ql l).toRingHom = θ := by
    apply MvPolynomial.ringHom_ext
    · intro o; simp [hθ]; rfl
    · intro i; simp
  exact congrArg (fun φ : MvPolynomial I (OE E) →+* Ql l => φ f) this

theorem endStep (hC : NormFunctor.TorsionSystemsToEigenclasses) (h8 : NormFunctor.C.IrreducibleEigenclassIsCuspidal) (hO : AutomorphicCohomology.A2o) (hG : NormFunctor.GalAe) (ι : Ql l ≃+* ℂ) (hm : 0 < m)
    {J : LvJ L m} {S : Finset (Pl L)} {E : Cf l} {d : ℕ} (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E))
    {V : Type} [AddCommGroup V] [Module ℂ V] (ρC : Representation ℂ (GLq L m) V)
    (a₀ : (Level.triv (OE E) (levelAwayFromPrime l J)).Act (MvPolynomial (IxS m S) (OE E)))
    (aC : (Level.triv ℂ (prodGL J)).Act (MvPolynomial (IxS m S) ℂ)) (wt : (L →+* ℂ) → Fin m → ℤ)
    (R₀ : Rep m (Ol l)) (E₀ L₁ : Fld) (c j : ℕ) (θ : MvPolynomial (IxS m S) (OE E) →+* Ql l)
    (hgood : IsHyperspecialOutsideLevel l J S) (fd : FiniteDimensional ℚ_[l] E) (hlat : LatOf ι ρC W) (ha₀ : IsSys a₀ (sphericalHeckeMultiset m S))
    (haC : IsSys aC (sphericalHeckeMultiset m S)) (hsph : ∀ x : IxS m S, AutomorphicCohomology.ActsAsSphericalHeckeOperator aC x.1.1 (x.2.val + 1) (X x))
    (hwt : AutomorphicCohomology.IsWt wt ρC) (hPsi : IsCyclotomicCongruenceField l m c L E₀ L₁) (hR : IsRep (Gal L) R₀) (hirr : Irr (Gal L) (gen R₀))
    (hθC : ∀ o, θ (C o) = o) (hkill : ∀ f, (∀ r, AnnihilatesLatticeCohomology a₀ (arithmeticSubgroupEmbedding l J) W (IntegersModMaximalPow E r) j f) → θ f = 0)
    (hfr : ∀ w ∈ heckeComparisonPlaces₂ l c E₀ L, w ∉ S → ∀ P φ, TameTaylorWilesSystems.Ov w P → IsFrob L P φ →
      ∃ (i : IxS m S) (P' : Ideal Zb), i.2.val = 0 ∧ TameTaylorWilesSystems.Ov i.1.1 P' ∧ IsFrob L P' φ ∧
        (gen R₀ φ⁻¹).val.trace = θ (X i)) :
    (AutomorphicCohomology.cohomologyBottomDegree L m ≤ j ∧ j ≤ AutomorphicCohomology.cohomologyBottomDegree L m + AutomorphicCohomology.lz L m) ∧ ∃ π : Cusp L (Fin m), π.Wt wt ∧ HasLocalFixedVectors π J ∧ IsAttachedHalfExponent π ι (hf m) R₀ := by
  obtain ⟨x, hx0, hx⟩ := (hC L m l ι hm J S E d W V ρC a₀ aC (fun i => θ (X i)) j hgood fd hlat ha₀ haC).1
    (fun f hf => by rw [aeval_eq θ hθC]; exact hkill f hf)
  exact h8 hO hG L m l ι hm wt J S R₀ E₀ L₁ c V ρC aC (fun i => θ (X i)) j x hgood hwt hsph hPsi hR hirr hx0 hx hfr

theorem ne_tw {q : ℕ} (w : Fin q → Pl L) (n : ℕ) (hw : ∀ i, l ^ n ∣ Ideal.absNorm (w i).asIdeal - 1 ∧
    Ideal.absNorm (UnitaryLift.cP (w i)).asIdeal = Ideal.absNorm (w i).asIdeal) (v : Pl L)
    (hv : Ideal.absNorm v.asIdeal ≤ n) : ∀ i, v ≠ w i ∧ v ≠ UnitaryLift.cP (w i) := by
  intro i
  have h1 := IrreducibleSpanTraces.one_lt_norm v
  constructor
  · rintro rfl; exact IrreducibleSpanTraces.ndvd h1 hv (hw i).1
  · intro e
    have := (hw i).1
    rw [← (hw i).2, ← e] at this
    exact IrreducibleSpanTraces.ndvd h1 hv this

end NormFunctor.EigensystemFrobeniusTraces

namespace NormFunctor.CoD
variable {L : Fld} [NumberField L] [IsCMField L] {m l : ℕ} [Fact l.Prime] {J : LvJ L m} {S : Finset (Pl L)}
  {E : Cf l} {q : ℕ} (Y : ∀ n, TaylorWilesLevelData E L m q n (GLa L m) (levelAwayFromPrime l J) (sphericalHeckeMultiset m S))

theorem beta_C (n : ℕ) (a : PS E (q * 1)) : (Y n).β (C a) = C (cc E (q * 1) a) := by
  simp [TaylorWilesLevelData.β]

theorem beta_X (n : ℕ) (a : (Y n).I) : (Y n).β (X (Sum.inl a)) = X ((Y n).inj a) := by
  simp [TaylorWilesLevelData.β]

theorem augPt (U : Ultrafilter ℕ) (θ' : IxS m S → OE E) (y' : (∀ n, (Y n).PP) →+* OE E)
    (ht : ∀ f, Tendsto (fun n => ((aeval θ' ((Y n).β (f n)) : OE E) : Ql l)) (U : Filter ℕ) (nhds (y' f : Ql l))) :
    AugPt (constantLevelPolyPiHom Y) ((OE E).subtype.comp y') := by
  intro a
  have h1 := ht (constantLevelPolyPiHom Y a)
  have e : (fun n => ((aeval θ' ((Y n).β ((constantLevelPolyPiHom Y a) n)) : OE E) : Ql l)) = fun _ => ((cc E (q * 1) a : OE E) : Ql l) := by
    funext n
    rw [show (constantLevelPolyPiHom Y a) n = C a from rfl, beta_C, aeval_C]; rfl
  rw [e] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

def eventualVariableSeq (i : IxS m S) (n : ℕ) : (Y n).PP :=
  if h : i ∈ Set.range (Y n).inj then X (Sum.inl h.choose) else 0

theorem beta_eventualVariableSeq (i : IxS m S) (n : ℕ) (h : i ∈ Set.range (Y n).inj) : (Y n).β (eventualVariableSeq Y i n) = X i := by
  rw [eventualVariableSeq, dif_pos h, beta_X, h.choose_spec]

theorem exists_index_frobenius_outside (hm : 0 < m) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) (c : ℕ) (E₀ : Fld) (R' : Rep m (Ol l))
    (θ' : IxS m S → OE E) (hθ' : ∀ x, IsHeckeEigenvalueOfRep R' x.1.1 (x.2.val + 1) (θ' x : Ql l)) (y' : (∀ n, (Y n).PP) →+* OE E)
    (ht : ∀ f, Tendsto (fun n => ((aeval θ' ((Y n).β (f n)) : OE E) : Ql l)) (U : Filter ℕ) (nhds (y' f : Ql l)))
    (hrng : ∀ n x, x ∈ Set.range (Y n).inj ↔ x.1.1 ∈ placesOverSplitPrimes E₀ L ∧ ∀ i, x.1.1 ≠ (Y n).w i)
    (hnm : ∀ n i, l ^ n ∣ Ideal.absNorm ((Y n).w i).asIdeal - 1 ∧
      Ideal.absNorm (UnitaryLift.cP ((Y n).w i)).asIdeal = Ideal.absNorm ((Y n).w i).asIdeal)
    (θ : MvPolynomial (IxS m S) (OE E) →+* Ql l)
    (hθ : ∀ f t, (∀ᶠ n in (U : Filter ℕ), (Y n).β (f n) = t) → θ t = (OE E).subtype.comp y' f) :
    ∀ w ∈ heckeComparisonPlaces₂ l c E₀ L, w ∉ S → ∀ P φ, TameTaylorWilesSystems.Ov w P → IsFrob L P φ →
      ∃ (i : IxS m S) (P' : Ideal Zb), i.2.val = 0 ∧ TameTaylorWilesSystems.Ov i.1.1 P' ∧ IsFrob L P' φ ∧
        (gen R' φ⁻¹).val.trace = θ (X i) := by
  intro w hw hwS P φ hP hφ
  let i : IxS m S := (⟨w, hwS⟩, ⟨0, hm⟩)
  refine ⟨i, P, rfl, hP, hφ, ?_⟩
  have hr : ∀ n, Ideal.absNorm w.asIdeal ≤ n → i ∈ Set.range (Y n).inj := fun n hn =>
    (hrng n i).2 ⟨hw.1, fun a => (EigensystemFrobeniusTraces.ne_tw (Y n).w n (hnm n) w hn a).1⟩
  have hev : ∀ᶠ n in (U : Filter ℕ), (Y n).β (eventualVariableSeq Y i n) = X i :=
    hU (Filter.eventually_atTop.2 ⟨_, fun n hn => beta_eventualVariableSeq Y i n (hr n hn)⟩)
  rw [hθ (eventualVariableSeq Y i) (X i) hev]
  have h1 := ht (eventualVariableSeq Y i)
  have h2 : Tendsto (fun n => ((aeval θ' ((Y n).β (eventualVariableSeq Y i n)) : OE E) : Ql l)) (U : Filter ℕ) (nhds (θ' i : Ql l)) :=
    tendsto_const_nhds.congr' (hev.mono fun n hn => by simp only [hn, aeval_X])
  rw [← IrreducibleSpanTraces.eq_trace_frobenius_inv_of_tVal hm (hθ' i) hP hφ]
  exact (tendsto_nhds_unique h1 h2).symm

end NormFunctor.CoD

end
