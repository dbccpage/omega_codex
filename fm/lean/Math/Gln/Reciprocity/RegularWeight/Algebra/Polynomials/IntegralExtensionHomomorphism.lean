import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.MultiplierConjugation
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.UniversalLiftingRing
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.SymmetricPairingHomomorphism
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Defs
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingTheorems.TowerPrescribedCompletion
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
section

noncomputable section
namespace FramedDeformation.IntegralHomExtension

theorem extInt {A S K : Type} [CommRing A] [CommRing S] [Field K] [IsAlgClosed K] [Algebra A S]
    [Algebra.IsIntegral A S] (hinj : Function.Injective (algebraMap A S)) (φ : A →+* K) :
    ∃ ψ : S →+* K, ψ.comp (algebraMap A S) = φ := by
  classical
  have hp : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨Q, -, hQp, hQc⟩ := CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker φ) (⊥ : Ideal S)
    (by
      intro a ha
      have : a = 0 := hinj (by simpa using ha)
      simp [this])
  set p := Q.comap (algebraMap A S) with hpdef
  have hpp : p.IsPrime := Ideal.comap_isPrime _ _
  have : IsDomain (A ⧸ p) := Ideal.Quotient.isDomain p
  have : IsDomain (S ⧸ Q) := Ideal.Quotient.isDomain Q
  let φb : A ⧸ p →+* K := Ideal.Quotient.lift p φ (fun a ha => by
    have : a ∈ RingHom.ker φ := by rw [← hQc]; exact ha
    simpa using this)
  have hφb : Function.Injective φb := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    have h1 : φ a = 0 := by simpa [φb] using hz
    have h2 : a ∈ p := by rw [hQc]; simpa using h1
    exact Ideal.Quotient.eq_zero_iff_mem.2 h2
  letI : Algebra (A ⧸ p) K := φb.toAlgebra
  have : Module.IsTorsionFree (A ⧸ p) K :=
    (Module.isTorsionFree_iff_algebraMap_injective).2 hφb
  have : Module.IsTorsionFree (A ⧸ p) (S ⧸ Q) :=
    (Module.isTorsionFree_iff_algebraMap_injective).2 (Ideal.quotientMap_injective)
  have : Algebra.IsAlgebraic (A ⧸ p) (S ⧸ Q) := inferInstance
  let L : S ⧸ Q →ₐ[A ⧸ p] K := IsAlgClosed.lift
  refine ⟨(L : S ⧸ Q →+* K).comp (Ideal.Quotient.mk Q), ?_⟩
  ext a
  have h3 : (Ideal.Quotient.mk Q) (algebraMap A S a) = algebraMap (A ⧸ p) (S ⧸ Q) (Ideal.Quotient.mk p a) := rfl
  simp only [RingHom.comp_apply, RingHom.coe_coe, h3, AlgHom.commutes]
  rfl

end FramedDeformation.IntegralHomExtension
end
end
section

noncomputable section
namespace FramedDeformation.IntegralExtensionDimension

theorem extIntR {A S K : Type} [CommRing A] [CommRing S] [Field K] [IsAlgClosed K] (j : A →+* S)
    (hj : Function.Injective j) (hi : j.IsIntegral) (φ : A →+* K) : ∃ ψ : S →+* K, ψ.comp j = φ := by
  letI := j.toAlgebra
  have : Algebra.IsIntegral A S := ⟨hi⟩
  exact FramedDeformation.IntegralHomExtension.extInt hj φ

theorem intTop {R A S : Type} [CommRing R] [CommRing A] [CommRing S] (f : R →+* A) (j : A →+* S)
    (h : (j.comp f).Finite) : j.IsIntegral := by
  letI := f.toAlgebra
  letI := j.toAlgebra
  letI := (j.comp f).toAlgebra
  have : IsScalarTower R A S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Module.Finite R S := h
  intro s
  exact IsIntegral.tower_top (A := A) (Algebra.IsIntegral.isIntegral (R := R) s)

theorem finOfInj {R A S : Type} [CommRing R] [CommRing A] [CommRing S] [IsNoetherianRing R]
    (f : R →+* A) (j : A →+* S) (hj : Function.Injective j) (h : (j.comp f).Finite) : f.Finite := by
  letI := f.toAlgebra
  letI := j.toAlgebra
  letI := (j.comp f).toAlgebra
  have : IsScalarTower R A S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Module.Finite R S := h
  have : IsNoetherian R S := inferInstance
  have : IsNoetherian R A :=
    isNoetherian_of_injective (IsScalarTower.toAlgHom R A S).toLinearMap hj
  show Module.Finite R A
  infer_instance

theorem dimLe {A S : Type} [CommRing A] [CommRing S] (j : A →+* S) (hi : j.IsIntegral) :
    ringKrullDim S ≤ ringKrullDim A := by
  letI := j.toAlgebra
  have : Algebra.IsIntegral A S := ⟨hi⟩
  refine Order.krullDim_le_of_strictMono (fun P : PrimeSpectrum S => PrimeSpectrum.comap j P) ?_
  intro P Q hPQ
  have : P.asIdeal.IsPrime := P.isPrime
  exact Ideal.IsIntegral.comap_lt_comap (R := A) (A := S) hPQ

theorem iso {O B : Type} [CommRing O] [Nontrivial O] [CommRing B] [Algebra O B] (J : Ideal B)
    [Module.Finite O (B ⧸ J)] (z : B →ₐ[O] O) (P' : Ideal B) [P'.IsPrime] (hz : P' ≤ RingHom.ker z)
    (hJ : J ≤ P') : P' = RingHom.ker z := by
  have : Module.Finite O (B ⧸ P') :=
    Module.Finite.of_surjective (Ideal.Quotient.factorₐ O hJ).toLinearMap
      (Ideal.Quotient.factor_surjective hJ)
  let zb : B ⧸ P' →+* O := Ideal.Quotient.lift P' (z : B →+* O) (fun a ha => hz ha)
  have hc : (RingHom.ker zb).comap (algebraMap O (B ⧸ P')) = ⊥ := by
    ext o
    simp only [Ideal.mem_comap, RingHom.mem_ker, Ideal.mem_bot]
    constructor
    · intro h
      have : zb (algebraMap O (B ⧸ P') o) = z (algebraMap O B o) := rfl
      rwa [this, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at h
    · rintro rfl
      simp
  have hb := Ideal.eq_bot_of_comap_eq_bot hc
  refine le_antisymm hz fun b hb' => ?_
  have : Ideal.Quotient.mk P' b ∈ RingHom.ker zb := by
    rw [RingHom.mem_ker]; exact hb'
  rw [hb, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at this
  exact this

end FramedDeformation.IntegralExtensionDimension
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

noncomputable section
namespace FramedDeformation.EndomorphismDenseSet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem subalgebraCompleteLocalDomain_holds : FramedDeformation.EndomorphismDenseSet.SubalgebraCompleteLocalDomain := by
  intro l _ E h d P _ σ x y Γ gen fd hx hfin hxy hy hgen hd hC
  classical
  have : IsNoetherianRing (OE E) := LocalLiftingRing.noethO fd
  have : IsDomain (P ⧸ x) := Ideal.Quotient.isDomain x
  let e : MvPolynomial Γ (PS E h) →+* P ⧸ x :=
    MvPolynomial.eval₂Hom ((Ideal.Quotient.mk x).comp σ) (fun c => Ideal.Quotient.mk x (gen c))
  let o : Γ → OE E := fun c => (hgen c).choose
  have ho : ∀ c, y (gen c) = (o c : Ql l) := fun c => (hgen c).choose_spec
  let y₁ : MvPolynomial Γ (PS E h) →+* OE E := MvPolynomial.eval₂Hom (DerivedPatching.cc E h) o
  let yb : P ⧸ x →+* Ql l := Ideal.Quotient.lift x y (fun a ha => hxy ha)
  have hy₁ : (OE E).subtype.comp y₁ = yb.comp e := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, y₁, e, yb, MvPolynomial.eval₂Hom_C]
      exact (hy a).symm
    · intro c
      simp only [RingHom.comp_apply, y₁, e, yb, MvPolynomial.eval₂Hom_X']
      exact (ho c).symm
  let C₁ : PS E h →+* MvPolynomial Γ (PS E h) := MvPolynomial.C
  have hx₁ : (RingHom.ker e).IsPrime := RingHom.ker_isPrime e
  have hle : RingHom.ker e ≤ RingHom.ker y₁ := by
    intro p hp
    rw [RingHom.mem_ker] at hp ⊢
    have h1 := congrArg (fun F => F p) hy₁
    simp only [RingHom.comp_apply, hp, map_zero] at h1
    exact Subtype.ext (by simpa using h1)
  have hfin₁ : RingHom.Finite (A := PS E h) (B := MvPolynomial Γ (PS E h) ⧸ RingHom.ker e)
      ((Ideal.Quotient.mk (RingHom.ker e)).comp C₁) := by
    apply FramedDeformation.IntegralExtensionDimension.finOfInj _ (RingHom.kerLift e) (RingHom.kerLift_injective e)
    have h2 : (RingHom.kerLift e).comp ((Ideal.Quotient.mk (RingHom.ker e)).comp C₁) =
        (Ideal.Quotient.mk x).comp σ := RingHom.ext fun a => by simp [e, C₁]
    rw [h2]
    exact hfin
  obtain ⟨B, π, y', hπ, hker, hπC, hy', hfinX⟩ := hC l E h (MvPolynomial Γ (PS E h)) C₁
    (RingHom.ker e) y₁ fd hx₁ hfin₁ hle (fun a => by simp [y₁, C₁])
  let σB : PS E h →ₐ[OE E] B.R :=
    { π.comp C₁ with commutes' := fun a => hπC a }
  let eqv := RingHom.quotientKerEquivOfSurjective hπ
  let ι : B.R →+* P ⧸ x := (Ideal.Quotient.lift (RingHom.ker π) e (fun p hp => by
    rw [hker] at hp
    exact (RingHom.mem_ker).1 hp)).comp eqv.symm.toRingHom
  have hιπ : ∀ p, ι (π p) = e p := by
    intro p
    have h3 : eqv.symm (π p) = Ideal.Quotient.mk _ p :=
      (RingEquiv.symm_apply_eq _).2 (RingHom.quotientKerEquivOfSurjective_apply_mk hπ p).symm
    simp only [ι, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, h3,
      Ideal.Quotient.lift_mk]
  have hιinj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    obtain ⟨p, rfl⟩ := hπ b
    rw [hιπ] at hb
    have h4 : p ∈ RingHom.ker π := by rw [hker]; exact hb
    exact (RingHom.mem_ker).1 h4
  have hισ : ι.comp (σB : PS E h →+* B.R) = (Ideal.Quotient.mk x).comp σ := RingHom.ext fun a => by
    show ι (π (C₁ a)) = _
    rw [hιπ]
    simp [e, C₁]
  have hιint : ι.IsIntegral := FramedDeformation.IntegralExtensionDimension.intTop (σB : PS E h →+* B.R) ι (by rw [hισ]; exact hfin)
  refine ⟨B, σB, fun c => π (MvPolynomial.X c), y', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h5 : (RingHom.ker π).IsPrime := hker ▸ hx₁
    have := Ideal.Quotient.isDomain (RingHom.ker π)
    exact Function.Injective.isDomain eqv.symm.toRingHom eqv.symm.injective
  · show ((d : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (B.R ⧸ (⊥ : Ideal B.R))
    rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot B.R)]
    exact hd.trans (FramedDeformation.IntegralExtensionDimension.dimLe ι hιint)
  · intro c
    rw [hy']
    simp [y₁, ho c]
  · intro a
    show y' (π (C₁ a)) = DerivedPatching.cc E h a
    rw [hy']
    simp [y₁, C₁]
  · intro P' hP' hz hX
    have := hfinX
    exact FramedDeformation.IntegralExtensionDimension.iso (Ideal.span (Set.range fun i => π (C₁ (MvPowerSeries.X i)))) y' P' hz
      (Ideal.span_le.2 (Set.range_subset_iff.2 hX))
  · intro T f w hw
    let ε : MvPolynomial T (PS E h) →+* P ⧸ x := MvPolynomial.eval₂Hom ((Ideal.Quotient.mk x).comp σ)
      (fun c => Ideal.Quotient.mk x (gen (f c)))
    have hε : ε = ι.comp (MvPolynomial.eval₂Hom (σB : PS E h →+* B.R)
        ((fun c => π (MvPolynomial.X c)) ∘ f)) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
        exact (congrArg (fun F => F a) hισ).symm
      · intro c
        rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
        simp only [Function.comp_apply]
        rw [hιπ]
        simp [e]
    have hkw : RingHom.ker ε ≤ RingHom.ker w := by
      intro p hp
      rw [RingHom.mem_ker] at hp ⊢
      apply hw
      apply hιinj
      rw [map_zero]
      rw [hε] at hp
      exact hp
    let φ : MvPolynomial T (PS E h) ⧸ RingHom.ker ε →+* Ql l :=
      Ideal.Quotient.lift _ w (fun p hp => hkw hp)
    let C₂ : PS E h →+* MvPolynomial T (PS E h) := MvPolynomial.C
    let k : MvPolynomial T (PS E h) ⧸ RingHom.ker ε →+* P ⧸ x := RingHom.kerLift ε
    have hint : RingHom.IsIntegral (R := MvPolynomial T (PS E h) ⧸ RingHom.ker ε) (A := P ⧸ x) k := by
      apply FramedDeformation.IntegralExtensionDimension.intTop (R := PS E h) (A := MvPolynomial T (PS E h) ⧸ RingHom.ker ε) (S := P ⧸ x)
        ((Ideal.Quotient.mk (RingHom.ker ε)).comp C₂) k
      have h6 : k.comp ((Ideal.Quotient.mk (RingHom.ker ε)).comp C₂) =
          (Ideal.Quotient.mk x).comp σ := RingHom.ext fun a => by simp [k, ε, C₂]
      rw [h6]
      exact hfin
    obtain ⟨ψ, hψ⟩ := FramedDeformation.IntegralExtensionDimension.extIntR (A := MvPolynomial T (PS E h) ⧸ RingHom.ker ε) (S := P ⧸ x) (K := Ql l)
      k (RingHom.kerLift_injective ε) hint φ
    refine ⟨ψ.comp (Ideal.Quotient.mk x), ?_, ?_, ?_⟩
    · intro a ha
      rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]
    · intro a
      have h7 := congrArg (fun F => F (Ideal.Quotient.mk (RingHom.ker ε) (MvPolynomial.C a))) hψ
      have h9 : φ (Ideal.Quotient.mk (RingHom.ker ε) (MvPolynomial.C a)) = w (MvPolynomial.C a) := rfl
      simp only [RingHom.comp_apply, h9] at h7
      simpa [k, ε] using h7
    · intro c
      have h8 := congrArg (fun F => F (Ideal.Quotient.mk (RingHom.ker ε) (MvPolynomial.X c))) hψ
      have h9 : φ (Ideal.Quotient.mk (RingHom.ker ε) (MvPolynomial.X c)) = w (MvPolynomial.X c) := rfl
      simp only [RingHom.comp_apply, h9] at h8
      simpa [k, ε] using h8

end FramedDeformation.EndomorphismDenseSet

end
end
section

theorem FramedDeformation.DefiniteSystemTruncation.autEnd_of (hD : FramedDeformation.DefiniteSystemTruncation.T.DefSys) (hM : NormFunctor.C.MidA) (hG : NormFunctor.C.GalOf) (hL : FramedDeformation.DefiniteSystemTruncation.T.LG0)
    (hC : FramedDeformation.DefiniteSystemTruncation.T.TorsionConditionClosed) (hN : NormFunctor.C.FiniteDomainCompleteLocal) : FramedDeformation.DefiniteSystemTruncation.T.AutEnd :=
  FramedDeformation.IndexChoiceAssembly.autEnd_asm FramedDeformation.EndomorphismDenseSet.cohomologicalNakayama_holds FramedDeformation.EndomorphismLimit.densityFromApproximation_holds FramedDeformation.EndomorphismDenseSet.subalgebraCompleteLocalDomain_holds FramedDeformation.EndomorphismLimit.endLim
    FramedDeformation.EndomorphismDenseSet.nearbyPointsGalois_holds₂ FramedDeformation.EndomorphismLimit.oClosed hD hM hG hL hC hN

end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing Matrix.GeneralLinearGroup

theorem FramedDeformation.CyclotomicConjugationRationality.rat_holds : FramedDeformation.CyclotomicConjugationRationality.T.Rat := fun l _ n L σ fL hσ hae => by
  obtain ⟨B, hB⟩ := hae
  have hc := cont_of_rep hσ
  let π := fun N => Ideal.Quotient.mk (Ideal.span {(l : Ol l)} ^ N)
  have hs : ∀ N, Sm (Gal L) (push (π N) σ) := fun N => by
    obtain ⟨U, hU, h1⟩ := hc N
    obtain ⟨K, fd, hK⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hU
    exact ⟨K, fd, fun g hg hg' => (cong_mk.1 (show Cong _ (σ g) 1 from h1 g (hK hg') hg)).trans (map_one _)⟩
  obtain ⟨K, fK, hK⟩ := hs 1
  obtain ⟨Γ, hΓ, hgen⟩ := PolarisedDeformation.df2.mazur_condition_of_trivial_on_inertia (Fact.out : l.Prime) L fL B K fK
  let S : Set (Ql l) := Set.range fun p : Γ × Fin n × Fin n => (gen σ p.1).val p.2.1 p.2.2
  let E := IntermediateField.adjoin ℚ_[l] S
  have : Finite S := Set.finite_range _
  have fd : FiniteDimensional ℚ_[l] E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨E, fd, fun g hg i j => ?_⟩
  have hcl : IsClosed (E : Set (Ql l)) :=
    @Submodule.closed_of_finiteDimensional _ _ _ _ _ _ _ _ _ _ E.toSubalgebra.toSubmodule fd
  let Λ := (map (n := Fin n) (algebraMap E (Ql l))).range.comap (map (algebraMap (Ol l) (Ql l)))
  have hL : ∀ γ ∈ Γ, σ γ ∈ Λ := fun γ hγ => by
    let m : Matrix (Fin n) (Fin n) E := fun i j =>
      ⟨(gen σ γ).val i j, IntermediateField.subset_adjoin _ _ ⟨(⟨γ, hγ⟩, i, j), rfl⟩⟩
    have hm : (algebraMap E (Ql l)).mapMatrix m = (gen σ γ).val := rfl
    refine ⟨mkOfDetNeZero m fun h => ?_, Units.ext hm⟩
    refine ((Matrix.isUnit_iff_isUnit_det _).1 (gen σ γ).isUnit).ne_zero ?_
    rw [← hm, ← RingHom.map_det, h, map_zero]
  refine hcl.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (norm_l (l := l))
  have h1 := hgen _ _ (IsHom.push (π N) hσ.1) (hs N)
    (fun P hP hO g hg => by
      show map (π N) (σ g) = 1
      rw [hB P hP hO g hg, map_one])
    (fun g hg hg' => lpow'
      (Ideal.mem_span_singleton_self _) (by
        rw [← pow_one (Ideal.span _), cong_mk, map_one]; exact hK g hg hg') _ Ideal.mk_ker.ge) g hg
  have h2 : Subgroup.closure (push (π N) σ '' Γ) ≤ Λ.map (map (π N)) := by
    rw [Subgroup.closure_le]
    rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨σ γ, hL γ hγ, rfl⟩
  obtain ⟨u, ⟨v, hv⟩, hu⟩ := h2 h1
  refine ⟨v.val i j, (v.val i j).2, ?_⟩
  have h3 : ((v.val i j : E) : Ql l) = u.val i j :=
    congrArg (fun u : GL (Fin n) (Ql l) => u.val i j) hv
  rw [h3, dist_comm, dist_eq_norm]
  exact (mem_span_prime_pow_iff_norm_le.1 (cong_mk.2 hu i j)).trans_lt hN

end
section

theorem FramedDeformation.DefiniteSystemTruncation.conv_holds : FramedDeformation.DefiniteSystemTruncation.T.Conv :=
  FramedDeformation.GradedHomCoefficientField.conv_of FramedDeformation.CyclotomicConjugationRationality.epsConj_holds FramedDeformation.CyclotomicConjugationRationality.rat_holds

end
section

theorem FramedDeformation.DefiniteSystemTruncation.InvUp_holds : FramedDeformation.DefiniteSystemTruncation.T.InvUp :=
  fun _ _ _ C hC => FramedDeformation.IntegralGeneralLinearLift.up_inv True C hC

end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

noncomputable section
namespace FramedDeformation.CoefficientInclusionBlocks
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

def incl (E' : Cf l) : OE E' →+* Ol l where
  toFun o := ⟨(o : Ql l), o.2.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem incl_coe (E' : Cf l) (o : OE E') : algebraMap (Ol l) (Ql l) (incl E' o) = (o : Ql l) := rfl

theorem norm_congr {E' : Cf l} {n : ℕ} (o o' : OE E') (h : NormFunctor.mkT E' n o = NormFunctor.mkT E' n o') :
    ‖(o : Ql l) - o'‖ ≤ ‖(l : Ql l)‖ ^ n := by
  have hm : o - o' ∈ Ideal.span {(l : OE E') ^ n} := Ideal.Quotient.eq.1 h
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hm
  have : (o : Ql l) - o' = (c : Ql l) * (l : Ql l) ^ n := by
    have := congrArg (fun x : OE E' => (x : Ql l)) hc
    simpa using this.symm
  rw [this, norm_mul, norm_pow]
  calc ‖(c : Ql l)‖ * ‖(l : Ql l)‖ ^ n ≤ 1 * ‖(l : Ql l)‖ ^ n := by gcongr; exact nle c
    _ = _ := one_mul _

theorem small_mono {n K : ℕ} (h : n ≤ K) {a b : Type} {X : Matrix a b (Ql l)} (hX : CrystallineBox.Small K X) :
    CrystallineBox.Small n X := fun i j => (hX i j).trans (pow_le_pow_of_le_one (norm_nonneg _) norm_l.le h)

theorem toBlocks11_mul_of_offDiagonal_eq_zero {R : Type} [CommRing R] (A B : BlockMatrix₃ m R) (h1 : A.toBlocks₁₂ = 0) (h2 : B.toBlocks₂₁ = 0) :
    (A * B).toBlocks₁₁ = A.toBlocks₁₁ * B.toBlocks₁₁ := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks A, ← Matrix.fromBlocks_toBlocks B, Matrix.fromBlocks_multiply]
  simp [h1, h2]

theorem toBlocks11_one₃ {R : Type} [CommRing R] : (1 : BlockMatrix₃ m R).toBlocks₁₁ = 1 := by
  ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]

end FramedDeformation.CoefficientInclusionBlocks
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

noncomputable section
namespace FramedDeformation.UpperBlockRepresentation
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem cont11 : Continuous fun M : BlockMatrix₃ m (Ql l) => M.toBlocks₁₁ :=
  continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply (Sum.inl j)).comp (continuous_apply (Sum.inl i))

theorem rep_of (H : Subgroup G) {E' : Cf l} (σ : G → BlockMatrix₃ m (OE E')) (hom : IsHom H σ) (one : σ 1 = 1)
    (bd : ∀ g ∈ H, (σ g).toBlocks₁₂ = 0 ∧ (σ g).toBlocks₂₁ = 0)
    (hc : ContinuousOn (fun g => (σ g).map ((↑) : OE E' → Ql l)) H) :
    ∃ ρ : Rep m (Ol l), IsRep H ρ ∧
      ∀ g ∈ H, (gen ρ g).val = ((σ g).map ((↑) : OE E' → Ql l)).toBlocks₁₁ := by
  set β : G → Matrix (Fin m) (Fin m) (Ol l) := fun g => (σ g).toBlocks₁₁.map (CoefficientInclusionBlocks.incl E') with hβ
  have hmul : ∀ g ∈ H, ∀ h ∈ H, β (g * h) = β g * β h := by
    intro g hg h hh
    simp only [hβ]
    rw [hom g hg h hh, CoefficientInclusionBlocks.toBlocks11_mul_of_offDiagonal_eq_zero _ _ (bd g hg).1 (bd h hh).2, Matrix.map_mul]
  have h1 : β 1 = 1 := by
    simp only [hβ]
    rw [one, CoefficientInclusionBlocks.toBlocks11_one₃]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  let ρ : Rep m (Ol l) := fun g => if hg : g ∈ H then
    ⟨β g, β g⁻¹, by rw [← hmul g hg _ (H.inv_mem hg), mul_inv_cancel, h1],
      by rw [← hmul _ (H.inv_mem hg) g hg, inv_mul_cancel, h1]⟩ else 1
  have hval : ∀ g ∈ H, (ρ g).val = β g := by
    intro g hg
    simp only [ρ, dif_pos hg]
  have hgen : ∀ g ∈ H, (gen ρ g).val = ((σ g).map ((↑) : OE E' → Ql l)).toBlocks₁₁ := by
    intro g hg
    have : (gen ρ g).val = (ρ g).val.map (algebraMap (Ol l) (Ql l)) := rfl
    rw [this, hval g hg]
    ext i j
    rfl
  refine ⟨ρ, ⟨fun a ha b hb => ?_, ?_⟩, hgen⟩
  · apply Units.ext
    rw [Units.val_mul, hval _ (H.mul_mem ha hb), hval a ha, hval b hb, hmul a ha b hb]
  · exact (cont11.comp_continuousOn hc).congr fun g hg => hgen g hg

end FramedDeformation.UpperBlockRepresentation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

noncomputable section
namespace FramedDeformation.UltrametricApproximation

theorem norm_sub_le_pow_of_norm_sub_le {l : ℕ} [Fact l.Prime] {n K : ℕ} (h : n ≤ K) {x y z : Ql l}
    (h1 : ‖z - y‖ ≤ ‖(l : Ql l)‖ ^ K) (h2 : ‖z - x‖ ≤ ‖(l : Ql l)‖ ^ n) : ‖y - x‖ ≤ ‖(l : Ql l)‖ ^ n := by
  have h1' : ‖y - z‖ ≤ ‖(l : Ql l)‖ ^ n := by
    rw [norm_sub_rev]; exact h1.trans (pow_le_pow_of_le_one (norm_nonneg _) norm_l.le h)
  have : y - x = (y - z) + (z - x) := by ring
  rw [this]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1' h2)

end FramedDeformation.UltrametricApproximation

theorem FramedDeformation.DefiniteSystemTruncation.torsionConditionClosed_holds : FramedDeformation.DefiniteSystemTruncation.T.TorsionConditionClosed := by
  intro l _ m C a pol F L b hfd hFL _ hLim P E' σ _ hP hlP hsplit hgh hcont htor
  have hLF : ∀ g ∈ loc L P, g ∈ loc F P := fun g hg =>
    ⟨hg.1, IntermediateField.fixingSubgroup_antitone hFL hg.2⟩
  have hbd : ∀ g ∈ loc L P, (σ g).toBlocks₁₂ = 0 ∧ (σ g).toBlocks₂₁ = 0 := by
    intro g hg
    have h := hgh.ev g (hLF g hg) hg.2
    constructor
    · ext i j; have := congrFun (congrFun h.1 i) j; simpa [Matrix.toBlocks₁₂] using this
    · ext i j; have := congrFun (congrFun h.2 i) j; simpa [Matrix.toBlocks₂₁] using this
  have hom : IsHom (loc L P) σ := by
    intro x hx y hy
    have := hgh.hom x (hLF x hx) y (hLF y hy)
    refine Matrix.map_injective (f := ((↑) : OE E' → Ql l)) Subtype.val_injective ?_
    show (σ (x * y)).map (OE E').subtype = (σ x * σ y).map (OE E').subtype
    rw [Matrix.map_mul]; exact this
  have hone : σ 1 = 1 := by
    refine Matrix.map_injective (f := ((↑) : OE E' → Ql l)) Subtype.val_injective ?_
    show (σ 1).map (OE E').subtype = (1 : BlockMatrix₃ m (OE E')).map (OE E').subtype
    rw [Matrix.map_one _ (map_zero _) (map_one _)]; exact hgh.one
  obtain ⟨ρ, hrep, hgen⟩ := UpperBlockRepresentation.rep_of (loc L P) σ hom hone hbd (hcont.mono fun g hg => hLF g hg)
  refine ⟨ρ, hgen, ?_⟩
  refine hLim L P ρ ((l : Ql l) ^ a) ⟨hfd, hP, hlP⟩ hrep
    (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)) ?_ ?_
  · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) norm_l.le
  intro n
  obtain ⟨K', hK', r, ⟨Δ, iΔ, J, iJ, R, ρ', σ', h1, h2, h3, h4, h5, h6⟩, hcm⟩ := htor n
  refine ⟨Δ, iΔ, J, iJ, R, ρ', σ', h1, ?_, h3, fun x y => CoefficientInclusionBlocks.small_mono hK' (h4 x y), ?_, ?_⟩
  · intro g hg
    obtain ⟨x, hx1, hx2⟩ := h2 g hg
    refine ⟨x, hx1, fun i j => ?_⟩
    obtain ⟨o, ho1, ho2⟩ := hcm g (hLF g hg) (Sum.inl i) (Sum.inl j)
    have e1 := hx2 i j o ho1
    have e2 := CoefficientInclusionBlocks.norm_congr o _ ho2
    rw [Matrix.sub_apply, hgen g hg]
    exact UltrametricApproximation.norm_sub_le_pow_of_norm_sub_le hK' e1 e2
  · intro X hX
    obtain ⟨c, hc1, hc2⟩ := h5 X hX
    exact ⟨c, hc1, CoefficientInclusionBlocks.small_mono hK' hc2⟩
  · intro c hc
    exact (h6 c hc).trans (pow_le_pow_of_le_one (norm_nonneg _) norm_l.le hK')

end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement PolarisedDeformation

noncomputable section
namespace FramedDeformation.DistinctPlacesAbove

theorem not_same_up {K K' : Fld} (h : K ≤ K') {P P' : Ideal Zb} (hs : ¬ AutomorphyLiftingStatement.Same (kp K) P P') :
    ¬ AutomorphyLiftingStatement.Same (kp K') P P' :=
  fun ⟨g, hg, e⟩ => hs ⟨g, CharactersWithLocalConditions.Gal_anti (PolarisedDeformation.ke.maximalReal_le_of_le h) hg, e⟩

end FramedDeformation.DistinctPlacesAbove

theorem FramedDeformation.DefiniteSystemTruncation.bfAscendsTower_holds : FramedDeformation.DefiniteSystemTruncation.T.BfAscendsTower := by
  intro l m _ L L' t h
  have hf := PolarisedDeformation.ke.fieldTower_isUnramifiedCMField_and_le t h.fd
  have fd' : FiniteDimensional ℚ L' := hf.1.1.fd
  refine ⟨hf.1, fun P hP hl => ?_, fun P hP => ?_, ?_⟩
  · obtain ⟨s, P', h1, h2, h3⟩ := h.ell P hP hl
    exact ⟨PolarisedDeformation.ke.spl_of_tower t hf.1 s, P', h1, h2, FramedDeformation.DistinctPlacesAbove.not_same_up hf.2 h3⟩
  · rcases h.q P hP with s | s
    · exact Or.inl (PolarisedDeformation.ke.spl_of_tower t hf.1 s)
    · exact Or.inr (s.trans (AutomorphyLifting.PrescribedCompletionTower.qq_le_qq_of_field_le fd' hf.2 hP))
  · exact h.d.trans (IntermediateField.finrank_le_of_le_right hf.2)

end

end
section

open scoped Matrix Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

noncomputable section
namespace FramedDeformation.UnramifiedSmoothConstituents
open FramedDeformation.DefiniteSystemTruncation
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

def rl {D : GlobalLiftingData l E m} {q : ℕ} {Q : TaylorWilesPrimes q} {C : LocalRepCondition l m} {I : Type} {φ : I → G} (H : DefiniteHeckeModuleLevel E D Q C I φ)
    (j : H.Xc) (g : G) : Matrix (Fin m) (Fin m) (Ql l) := (gen (H.r j) g).val

def ApproxLocalGlobalHypotheses (D : GlobalLiftingData l E m) (C : LocalRepCondition l m) {q : ℕ} (Q : TaylorWilesPrimes q) (n : ℕ) {I : Type} {φ : I → G} (H : DefiniteHeckeModuleLevel E D Q C I φ)
    {E' : Cf l} (hE : E ≤ E') (k b K : ℕ) (x : THk E I q m →+* Trc E' k) (t : Fin q × Fin m → (OE E')ˣ)
    (η : Fin q → OE E') (ε₀ : ℝ) (a e : ℕ) : Prop :=
  FiniteDimensional ℚ_[l] E' ∧ Q.Ok l n D.F D.L D.T ∧ k ≤ n ∧ k ≤ b ∧ K + e * (a + 1) ≤ k ∧
    (∀ p, (∀ v : H.M, ∃ v', H.act p v = (l : OE E) ^ b • v') → x p = 0) ∧
    (∀ o, x (MvPolynomial.C o) = NormFunctor.mkT E' k ⟨o, hE o.2.1, o.2.2⟩) ∧
    (∀ s, x (dI s) = NormFunctor.mkT E' k (1 + η s.1 * ((t s)⁻¹ : (OE E')ˣ))) ∧
    (∀ s : Fin q × Fin m, x (uI s) = NormFunctor.mkT E' k (∏ s' ∈ Finset.univ.filter (· ≤ s.2), (t (s.1, s') : OE E'))) ∧
    (∀ i, HasRepresentativeNear ε₀ (x (X (Sum.inl i))) ((D.R' (φ i)⁻¹).toBlocks₁₁.trace : Ql l)) ∧
    (∀ i s s', s ≠ s' → ‖(l : Ql l)‖ ^ a ≤ ‖((t (i, s) : OE E') : Ql l) - (t (i, s') : OE E')‖)

def Built (D : GlobalLiftingData l E m) (C : LocalRepCondition l m) {q : ℕ} (Q : TaylorWilesPrimes q) {I : Type} {φ : I → G} (H : DefiniteHeckeModuleLevel E D Q C I φ)
    {E' : Cf l} (hE : E ≤ E') (k b K d : ℕ) (x : THk E I q m →+* Trc E' k) (r : G → BlockMatrix₃ m (Trc E' K)) : Prop :=
  ∃ (θ : trA E (Gal D.L) (rl H) →+* Trc E' k) (K₁ : ℕ) (hK : K ≤ K₁) (hk : K₁ ≤ k) (ρ : G → BlockMatrix₃ m (Trc E' K₁)),
    K + d ≤ K₁ ∧ (∀ (o : OE E) y, θ (o • y) = mkT E' k ⟨o, hE o.2.1, o.2.2⟩ * θ y) ∧
    (∀ (g : Gal D.L) p, (∀ v : H.M, ∃ v', H.t g v - H.act p v = (l : OE E) ^ b • v') → θ (trE E _ (rl H) g) = x p) ∧
    (∀ (g : Gal D.L) (N₀ : Fld), FiniteDimensional ℚ N₀ →
      ∃ i, θ (trE E _ (rl H) g) = x (X (Sum.inl i)) ∧ φ i * g ∈ Gal N₀) ∧
    IsBlockInducedHom D.pol D.L (Gal D.F) (fun g => Ideal.Quotient.mk _ ⟨D.a g, hE (D.a g).2.1, (D.a g).2.2⟩) ρ ∧
    (∀ g : Gal D.L, (ρ g).toBlocks₁₁.trace = rdc E' hk (θ (trE E _ (rl H) g))) ∧
    ∀ g, r g = (ρ g).map (rdc E' hK)

namespace T
def Cons : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) (C : LocalRepCondition l m), D.Ok → D.pol →
  (∀ g ∈ Gal D.L, (D.a g : Ql l) * eps l g ^ (m - 1) = 1) →
  ∀ ε > (0 : ℝ), ∃ ε₁ > (0 : ℝ), ∃ e₁ : ℕ, ∀ (a q d : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ) (I : Type) (φ : I → G) (H : DefiniteHeckeModuleLevel E D Q C I φ)
    (E' : Cf l) (hE : E ≤ E') (k b K : ℕ) (x : THk E I q m →+* Trc E' k) (t : Fin q × Fin m → (OE E')ˣ)
    (η : Fin q → OE E') (ε' : ℝ) (e' : ℕ), ε' ≤ ε₁ → e₁ + d ≤ e' → ApproxLocalGlobalHypotheses D C Q n H hE k b K x t η ε' a e' →
    ∃ r : G → BlockMatrix₃ m (Trc E' K), Built D C Q H hE k b K d x r ∧
      IsBlockInducedHom D.pol D.L (Gal D.F) (fun g => Ideal.Quotient.mk _ ⟨D.a g, hE (D.a g).2.1, (D.a g).2.2⟩) r ∧
      (∀ g ∈ Gal D.F, ∀ i j, HasRepresentativeNear ε (r g i j) (D.R' g i j)) ∧
      ∀ (hK : K ≤ k) i, (r (φ i)⁻¹).toBlocks₁₁.trace = DefiniteSystemTruncation.rdc E' hK (x (X (Sum.inl i)))
def UnramifiedSmooth : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) (C : LocalRepCondition l m), D.Ok → D.pol →
  (∀ g ∈ Gal D.L, (D.a g : Ql l) * eps l g ^ (m - 1) = 1) →
  ∃ ε₂ > (0 : ℝ), ∃ e₂ : ℕ, ∀ (a q d : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ) (I : Type) (φ : I → G) (H : DefiniteHeckeModuleLevel E D Q C I φ)
    (E' : Cf l) (hE : E ≤ E') (k b K : ℕ) (x : THk E I q m →+* Trc E' k) (t : Fin q × Fin m → (OE E')ˣ)
    (η : Fin q → OE E') (ε' : ℝ) (e' : ℕ) (r : G → BlockMatrix₃ m (Trc E' K)), ε' ≤ ε₂ → e₂ ≤ d →
    ApproxLocalGlobalHypotheses D C Q n H hE k b K x t η ε' a e' → Built D C Q H hE k b K d x r → UnrO D.F D.T Q.P r ∧ Sm (Gal D.F) r
def TwId : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) (C : LocalRepCondition l m), D.Ok → D.pol →
  (∀ g ∈ Gal D.L, (D.a g : Ql l) * eps l g ^ (m - 1) = 1) →
  ∃ ε₃ > (0 : ℝ), ∀ (a q : ℕ), ∃ e₃ : ℕ, ∀ (d : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ) (I : Type) (φ : I → G) (H : DefiniteHeckeModuleLevel E D Q C I φ)
    (E' : Cf l) (hE : E ≤ E') (k b K : ℕ) (x : THk E I q m →+* Trc E' k) (t : Fin q × Fin m → (OE E')ˣ)
    (η : Fin q → OE E') (ε' : ℝ) (e' : ℕ) (r : G → BlockMatrix₃ m (Trc E' K)), ε' ≤ ε₃ → e₃ ≤ d →
    ApproxLocalGlobalHypotheses D C Q n H hE k b K x t η ε' a e' → Built D C Q H hE k b K d x r →
    (∀ i, (r (Q.φ i)⁻¹).toBlocks₁₁.charpoly = ∏ s, (Polynomial.X - Polynomial.C (NormFunctor.mkT E' K (t (i, s))))) ∧
    ∀ i (j : ℕ), ((r (Q.τ i)).toBlocks₁₁ * (r (Q.φ i)⁻¹).toBlocks₁₁ ^ j).trace =
      ∑ s, NormFunctor.mkT E' K (1 + η (i, s).1 * ((t (i, s))⁻¹ : (OE E')ˣ)) * NormFunctor.mkT E' K (t (i, s)) ^ j
def TorsionBoxCondition : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) (C : LocalRepCondition l m), D.Ok → D.pol →
  (∀ g ∈ Gal D.L, (D.a g : Ql l) * eps l g ^ (m - 1) = 1) →
  ∃ a₀ : ℕ, ∃ ε₄ > (0 : ℝ), ∃ e₄ : ℕ, ∀ (a q d : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ) (I : Type) (φ : I → G) (H : DefiniteHeckeModuleLevel E D Q C I φ)
    (E' : Cf l) (hE : E ≤ E') (k b K : ℕ) (x : THk E I q m →+* Trc E' k) (t : Fin q × Fin m → (OE E')ˣ)
    (η : Fin q → OE E') (ε' : ℝ) (e' : ℕ) (r : G → BlockMatrix₃ m (Trc E' K)), ε' ≤ ε₄ → e₄ ≤ d →
    ApproxLocalGlobalHypotheses D C Q n H hE k b K x t η ε' a e' → Built D C Q H hE k b K d x r → ∀ P ∈ D.T, (l : Zb) ∈ P → tC C a₀ D.L P E' K r
end T
end FramedDeformation.UnramifiedSmoothConstituents
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix

noncomputable section
namespace FramedDeformation.GradedDualHomomorphism
variable {A : Type} [CommRing A] {m : ℕ}

def dl (ρ : G → Matrix (Fin m) (Fin m) A) (a : G → A) (h : G) : Matrix (Fin m) (Fin m) A := a h • (ρ h⁻¹)ᵀ

def grd (L : Fld) (c : G) (ρ : G → Matrix (Fin m) (Fin m) A) (a : G → A) (X Y : Matrix (Fin m) (Fin m) A)
    (g : G) : FramedDeformation.BlockMatrix₃ m A :=
  if g ∈ Gal L then fromBlocks (ρ g) 0 0 (dl ρ a g)
  else fromBlocks 0 (ρ (g * c⁻¹) * X) (dl ρ a (g * c⁻¹) * Y) 0

structure Hyp (F L : Fld) (c : G) (ρ : G → Matrix (Fin m) (Fin m) A) (a : G → A) (X Y : Matrix (Fin m) (Fin m) A) :
    Prop where
  le : Gal L ≤ Gal F
  cF : c ∈ Gal F
  cL : c ∉ Gal L
  cc : c * c = 1
  two : ∀ g ∈ Gal F, ∀ h ∈ Gal F, g ∉ Gal L → h ∉ Gal L → g * h ∈ Gal L
  hom : IsHom (Gal L) ρ
  one : ρ 1 = 1
  characterMapMul : ∀ g ∈ Gal F, ∀ h ∈ Gal F, a (g * h) = a g * a h
  a1 : a 1 = 1
  ac : a c = 1
  xy : X * Y = 1
  yx : Y * X = 1
  xs : Xᵀ = X
  ys : Yᵀ = Y
  intertwinesConjDual : ∀ h ∈ Gal L, ρ (c * h * c⁻¹) * X = X * dl ρ a h

section
variable {F L : Fld} {c : G} {ρ : G → Matrix (Fin m) (Fin m) A} {a : G → A} {X Y : Matrix (Fin m) (Fin m) A}
  (H : Hyp F L c ρ a X Y)
include H

theorem conjugation_inv_eq_self : c⁻¹ = c := by rw [inv_eq_of_mul_eq_one_right H.cc]

theorem nml {h : G} (hh : h ∈ Gal L) : c * h * c⁻¹ ∈ Gal L := by
  by_contra hn
  have h1 : c * h ∉ Gal L := fun e => H.cL (by simpa using mul_mem e (inv_mem hh))
  have := H.two _ (mul_mem H.cF (H.le hh)) _ (inv_mem H.cF) h1 (fun e => H.cL (by simpa using inv_mem e))
  exact hn this

theorem mul_conjugation_inv_mem {g : G} (hg : g ∈ Gal F) (hgL : g ∉ Gal L) : g * c⁻¹ ∈ Gal L :=
  H.two _ hg _ (inv_mem H.cF) hgL (fun e => H.cL (by simpa using inv_mem e))

theorem twistedDual_mul {g h : G} (hg : g ∈ Gal L) (hh : h ∈ Gal L) : dl ρ a (g * h) = dl ρ a g * dl ρ a h := by
  simp only [dl, _root_.mul_inv_rev]
  rw [H.hom _ (inv_mem hh) _ (inv_mem hg), transpose_mul, H.characterMapMul _ (H.le hg) _ (H.le hh), smul_mul_smul_comm]

theorem dual_conj_mul_eq_mul {h : G} (hh : h ∈ Gal L) : dl ρ a (c * h * c⁻¹) * Y = Y * ρ h := by
  have e := H.intertwinesConjDual _ (nml H hh)
  have e2 : c * (c * h * c⁻¹) * c⁻¹ = h := by
    rw [conjugation_inv_eq_self H, show c * (c * h * c) * c = (c * c) * h * (c * c) by group, H.cc]; group
  rw [e2] at e
  calc dl ρ a (c * h * c⁻¹) * Y = Y * (X * dl ρ a (c * h * c⁻¹)) * Y := by
        rw [← Matrix.mul_assoc, H.yx, Matrix.one_mul]
    _ = Y * ρ h := by rw [← e, Matrix.mul_assoc, Matrix.mul_assoc, H.xy, Matrix.mul_one]
end

section
variable {F L : Fld} {c : G} {ρ : G → Matrix (Fin m) (Fin m) A} {a : G → A} {X Y : Matrix (Fin m) (Fin m) A}
  (H : Hyp F L c ρ a X Y)
include H

theorem grd_L {g : G} (hg : g ∈ Gal L) : grd L c ρ a X Y g = fromBlocks (ρ g) 0 0 (dl ρ a g) := if_pos hg
theorem grd_of_notMem {g : G} (hg : g ∉ Gal L) :
    grd L c ρ a X Y g = fromBlocks 0 (ρ (g * c⁻¹) * X) (dl ρ a (g * c⁻¹) * Y) 0 := if_neg hg

theorem mul_dual_mul_eq_conj {h : G} (hh : h ∈ Gal L) : X * dl ρ a h * Y = ρ (c * h * c⁻¹) := by
  rw [← H.intertwinesConjDual h hh, Matrix.mul_assoc, H.xy, Matrix.mul_one]
theorem mul_mul_eq_dual_conj {h : G} (hh : h ∈ Gal L) : Y * ρ h * X = dl ρ a (c * h * c⁻¹) := by
  rw [← dual_conj_mul_eq_mul H hh, Matrix.mul_assoc, H.yx, Matrix.mul_one]

theorem w4 (g h : G) : g * c⁻¹ * (c * (h * c⁻¹) * c⁻¹) = g * h := by
  rw [conjugation_inv_eq_self H]
  calc g * c * (c * (h * c) * c) = g * (c * c) * h * (c * c) := by group
    _ = g * h := by rw [H.cc]; group

theorem grd_hom : IsHom (Gal F) (grd L c ρ a X Y) := by
  intro g hg h hh
  by_cases hgL : g ∈ Gal L <;> by_cases hhL : h ∈ Gal L
  · rw [grd_L H (mul_mem hgL hhL), grd_L H hgL, grd_L H hhL, fromBlocks_multiply]
    simp [H.hom g hgL h hhL, twistedDual_mul H hgL hhL]
  · have hn : g * h ∉ Gal L := fun e => hhL (by simpa using mul_mem (inv_mem hgL) e)
    have hc := mul_conjugation_inv_mem H hh hhL
    rw [grd_of_notMem H hn, grd_L H hgL, grd_of_notMem H hhL, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [mul_assoc g h, H.hom g hgL _ hc, twistedDual_mul H hgL hc, Matrix.mul_assoc, Matrix.mul_assoc]
  · have hn : g * h ∉ Gal L := fun e => hgL (by simpa using mul_mem e (inv_mem hhL))
    have hc := mul_conjugation_inv_mem H hg hgL
    have e1 : g * h * c⁻¹ = g * c⁻¹ * (c * h * c⁻¹) := by group
    rw [grd_of_notMem H hn, grd_of_notMem H hgL, grd_L H hhL, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [e1, H.hom _ hc _ (nml H hhL), twistedDual_mul H hc (nml H hhL), Matrix.mul_assoc, H.intertwinesConjDual h hhL,
      Matrix.mul_assoc, dual_conj_mul_eq_mul H hhL, Matrix.mul_assoc, Matrix.mul_assoc]
  · have hgh : g * h ∈ Gal L := H.two g hg h hh hgL hhL
    have hcg := mul_conjugation_inv_mem H hg hgL
    have hch := mul_conjugation_inv_mem H hh hhL
    rw [grd_L H hgh, grd_of_notMem H hgL, grd_of_notMem H hhL, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    have e1 : ρ (g * c⁻¹) * X * (dl ρ a (h * c⁻¹) * Y) = ρ (g * h) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc X, mul_dual_mul_eq_conj H hch, ← H.hom _ hcg _ (nml H hch), w4 H]
    have e2 : dl ρ a (g * c⁻¹) * Y * (ρ (h * c⁻¹) * X) = dl ρ a (g * h) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Y, mul_mul_eq_dual_conj H hch, ← twistedDual_mul H hcg (nml H hch), w4 H]
    rw [e1, e2]
end

section
variable {F L : Fld} {c : G} {ρ : G → Matrix (Fin m) (Fin m) A} {a : G → A} {X Y : Matrix (Fin m) (Fin m) A}
  (H : Hyp F L c ρ a X Y)
include H

theorem rr {h : G} (hh : h ∈ Gal L) : ρ h * ρ h⁻¹ = 1 := by
  rw [← H.hom h hh _ (inv_mem hh), mul_inv_cancel, H.one]
theorem rr' {h : G} (hh : h ∈ Gal L) : ρ h⁻¹ * ρ h = 1 := by
  rw [← H.hom _ (inv_mem hh) h hh, inv_mul_cancel, H.one]

theorem mul_twistedDual_transpose {h : G} (hh : h ∈ Gal L) : ρ h * (dl ρ a h)ᵀ = a h • 1 ∧ dl ρ a h * (ρ h)ᵀ = a h • 1 := by
  constructor
  · rw [dl, transpose_smul, transpose_transpose, Matrix.mul_smul, rr H hh]
  · rw [dl, Matrix.smul_mul, ← transpose_mul, rr H hh, transpose_one]

theorem gHom_grd (pol : Prop) : FramedDeformation.IsBlockInducedHom pol L (Gal F) a (grd L c ρ a X Y) where
  hom := grd_hom H
  one := by
    rw [grd_L H (one_mem _), dl, inv_one, H.one, H.a1, transpose_one, one_smul, fromBlocks_one]
  ev := fun g _ hgL => by rw [grd_L H hgL]; simp
  od := fun g _ hgL => by rw [grd_of_notMem H hgL]; simp
  orth := fun _ g hg => by
    by_cases hgL : g ∈ Gal L
    · obtain ⟨e1, e2⟩ := mul_twistedDual_transpose H hgL
      rw [grd_L H hgL, FramedDeformation.SplitSymmetricForm, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_smul]
      simp [e1, e2]
    · have hc := mul_conjugation_inv_mem H hg hgL
      obtain ⟨e1, e2⟩ := mul_twistedDual_transpose H hc
      have ha : a g = a (g * c⁻¹) := by
        rw [show a g = a (g * c⁻¹ * c) by group, H.characterMapMul _ (H.le hc) _ H.cF, H.ac, mul_one]
      rw [grd_of_notMem H hgL, FramedDeformation.SplitSymmetricForm, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_smul, ha]
      simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.mul_one, Matrix.zero_mul]
      have f1 : ρ (g * c⁻¹) * X * (dl ρ a (g * c⁻¹) * Y)ᵀ = a (g * c⁻¹) • 1 := by
        rw [transpose_mul, H.ys, Matrix.mul_assoc, ← Matrix.mul_assoc X, H.xy, Matrix.one_mul, e1]
      have f2 : dl ρ a (g * c⁻¹) * Y * (ρ (g * c⁻¹) * X)ᵀ = a (g * c⁻¹) • 1 := by
        rw [transpose_mul, H.xs, Matrix.mul_assoc, ← Matrix.mul_assoc Y, H.yx, Matrix.one_mul, e2]
      rw [transpose_mul] at f1 f2
      simp [f1, f2]
end
end FramedDeformation.GradedDualHomomorphism
end
end
section

open scoped Matrix

noncomputable section
namespace FramedDeformation.GramTraceBound

variable {K : Type} [Field K] {m : ℕ}

theorem eq_zero_of_trace_mul_eq_zero₃ (X : Matrix (Fin m) (Fin m) K) (h : ∀ Y, (X * Y).trace = 0) : X = 0 := by
  ext i j
  have := h (Matrix.single j i 1)
  simpa [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq'] using this

theorem basis_in (S : Set (Matrix (Fin m) (Fin m) K)) (hS : Submodule.span K S = ⊤) :
    ∃ B : Fin m × Fin m → Matrix (Fin m) (Fin m) K, (∀ i, B i ∈ S) ∧ LinearIndependent K B ∧
      Submodule.span K (Set.range B) = ⊤ := by
  obtain ⟨T, hTS, hTsp, hTli⟩ := exists_linearIndependent K S
  rw [hS] at hTsp
  let b := Module.Basis.mk hTli (by rw [Subtype.range_coe, hTsp])
  haveI : Fintype T := FiniteDimensional.fintypeBasisIndex b
  have hc : Fintype.card (Fin m × Fin m) = Fintype.card T := by
    rw [← Module.finrank_eq_card_basis b]; simp [Module.finrank_matrix]
  let e : Fin m × Fin m ≃ T := Fintype.equivOfCardEq hc
  refine ⟨fun i => (e i : Matrix (Fin m) (Fin m) K), fun i => hTS (e i).2, hTli.comp e e.injective, ?_⟩
  have : Set.range (fun i => (e i : Matrix (Fin m) (Fin m) K)) = T := by
    ext y; constructor
    · rintro ⟨i, rfl⟩; exact (e i).2
    · intro hy; exact ⟨e.symm ⟨y, hy⟩, by simp⟩
  rw [this, hTsp]

theorem gram_det (B : Fin m × Fin m → Matrix (Fin m) (Fin m) K) (hli : LinearIndependent K B)
    (hsp : Submodule.span K (Set.range B) = ⊤) :
    (Matrix.of fun i i' => (B i * B i').trace).det ≠ 0 := by
  intro h0
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  apply hc0
  have hX : (∑ i', c i' • B i') = 0 := by
    refine eq_zero_of_trace_mul_eq_zero₃ _ fun Y => ?_
    have hY : Y ∈ Submodule.span K (Set.range B) := hsp ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun Y _ => ((∑ i', c i' • B i') * Y).trace = 0) ?_ ?_ ?_ ?_ hY
    · rintro _ ⟨i, rfl⟩
      have := congrFun hc i
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
      rw [Finset.sum_mul, Matrix.trace_sum]
      simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      rw [← this]; refine Finset.sum_congr rfl fun i' _ => ?_
      rw [Matrix.trace_mul_comm, mul_comm]
    · simp
    · intro y z _ _ hy hz; rw [Matrix.mul_add, Matrix.trace_add, hy, hz, add_zero]
    · intro a y _ hy; rw [Matrix.mul_smul, Matrix.trace_smul, hy, smul_zero]
  exact Fintype.linearIndependent_iff.1 hli c hX |> funext

section seed
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
variable {l : ℕ} [Fact l.Prime] {E : Cf l} (D : GlobalLiftingData l E m)

def R1 (g : G) : Matrix (Fin m) (Fin m) (OE E) := (D.R' g).toBlocks₁₁

theorem R1_mul (hD : D.Ok) {g h : G} (hg : g ∈ Gal D.L) (hh : h ∈ Gal D.L) : R1 D (g * h) = R1 D g * R1 D h := by
  have hF : Gal D.L ≤ Gal D.F := Gal_anti hD.cm.le
  have e := (hD.lift.gh.ev g (hF hg) hg).1
  rw [R1, hD.lift.gh.hom g (hF hg) h (hF hh)]
  ext i j
  have e' : ∀ k, D.R' g (Sum.inl i) (Sum.inr k) = 0 := fun k => congrFun (congrFun e i) k
  simp [R1, Matrix.toBlocks₁₁, Matrix.mul_apply, Fintype.sum_sum_type, e']

theorem R1_map_mul (hD : D.Ok) {g h : G} (hg : g ∈ Gal D.L) (hh : h ∈ Gal D.L) :
    (R1 D (g * h)).map ((↑) : OE E → Ql l) = (R1 D g).map ((↑) : OE E → Ql l) * (R1 D h).map ((↑) : OE E → Ql l) := by
  rw [R1_mul D hD hg hh]; exact Matrix.map_mul (f := (OE E).subtype)

theorem gram_seed (hD : D.Ok) : ∃ g : Fin m × Fin m → G, (∀ i, g i ∈ Gal D.L) ∧
    (Matrix.of fun i i' => ((R1 D (g i * g i')).trace : Ql l)).det ≠ 0 := by
  obtain ⟨B, hBS, hli, hsp⟩ := basis_in _ hD.irr
  choose g hg hgB using hBS
  refine ⟨g, hg, ?_⟩
  have e : (Matrix.of fun i i' => ((R1 D (g i * g i')).trace : Ql l)) = Matrix.of fun i i' => (B i * B i').trace := by
    ext i i'
    rw [Matrix.of_apply, Matrix.of_apply, hgB i, hgB i']
    change _ = ((R1 D (g i)).map ((↑) : OE E → Ql l) * (R1 D (g i')).map ((↑) : OE E → Ql l)).trace
    rw [← R1_map_mul D hD (hg i) (hg i'), Matrix.trace, Matrix.trace]
    simp [Matrix.map_apply]
  rw [e]; exact gram_det B hli hsp
end seed

section disc
open Polynomial
variable {l : ℕ} [Fact l.Prime] {E : LocalLiftingRing.Cf l}

theorem discr_ne {t : Fin m → LocalLiftingRing.OE E} (hm : 0 < m) (ht : Function.Injective t) :
    (∏ i, (X - C (t i))).discr ≠ 0 := by
  set f : (LocalLiftingRing.OE E)[X] := ∏ i, (X - C (t i)) with hf
  have hmon : f.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hdeg : f.natDegree = m := by
    rw [hf, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]; simp
  have hpos : 0 < f.degree := by rw [← natDegree_pos_iff_degree_pos, hdeg]; exact hm
  set φ : LocalLiftingRing.OE E →+* AutomorphyLiftingStatement.Ql l := (LocalLiftingRing.OE E).subtype
  have hφ : Function.Injective φ := Subtype.val_injective
  have hsep : (f.map φ).Separable := by
    rw [hf, Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C]
    exact (separable_prod_X_sub_C_iff').2 fun i _ j _ e => ht (hφ e)
  have hdQ : (f.map φ).derivative.natDegree = m - 1 := by
    rw [natDegree_derivative, natDegree_map_eq_of_injective hφ, hdeg]
  have h1 := resultant_ne_zero (f.map φ) (f.map φ).derivative hsep
  rw [hdQ, natDegree_map_eq_of_injective hφ, hdeg, derivative_map, resultant_map_map] at h1
  intro h0
  apply h1
  rw [← hdeg, resultant_deriv hpos, h0, mul_zero, map_zero]
end disc

section bnd
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
variable {l : ℕ} [Fact l.Prime] {E : LocalLiftingRing.Cf l}

theorem norm_l_lt : ‖(l : Ql l)‖ < 1 := by
  have h1 : ((l : ℕ) : Ql l) = algebraMap ℚ_[l] (Ql l) (l : ℚ_[l]) := by simp
  rw [h1, norm_algebraMap']; exact Padic.norm_p_lt_one

theorem pow_le {x : Ql l} (hx : x ≠ 0) : ∃ a : ℕ, ‖(l : Ql l)‖ ^ a ≤ ‖x‖ := by
  obtain ⟨a, ha⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 hx) (norm_l_lt (l := l))
  exact ⟨a, ha.le⟩

theorem gram_and_regular_element_bounds (D : GlobalLiftingData l E m) (hD : D.Ok) : ∃ a : ℕ,
    (∃ g : Fin m × Fin m → G, (∀ i, g i ∈ Gal D.L) ∧ ‖(l : Ql l)‖ ^ a ≤
      ‖(Matrix.of fun i i' => (((R1 D (g i * g i')).trace : OE E) : Ql l)).det‖) ∧
    (∃ h ∈ Gal D.L, ∃ t : Fin m → OE E, ‖(l : Ql l)‖ ^ a ≤ ‖(((R1 D h).charpoly.discr : OE E) : Ql l)‖ ∧
      (R1 D h).charpoly = ∏ i, (X - C (t i))) := by
  obtain ⟨g, hg, hd⟩ := gram_seed D hD
  obtain ⟨h, hh, t, ht, hc⟩ := hD.reg
  have hc' : (R1 D h).charpoly = ∏ i, (X - C (t i)) := hc
  have hd2 : (((R1 D h).charpoly.discr : OE E) : Ql l) ≠ 0 := by
    rw [hc']; exact fun e => discr_ne hD.pos ht (Subtype.val_injective (e.trans (ZeroMemClass.coe_zero _).symm))
  obtain ⟨a₁, h₁⟩ := pow_le hd
  obtain ⟨a₂, h₂⟩ := pow_le hd2
  have hl0 : 0 ≤ ‖(l : Ql l)‖ := norm_nonneg _
  have hl1 : ‖(l : Ql l)‖ ≤ 1 := (norm_l_lt (l := l)).le
  refine ⟨max a₁ a₂, ⟨g, hg, (pow_le_pow_of_le_one hl0 hl1 (le_max_left _ _)).trans h₁⟩,
    ⟨h, hh, t, (pow_le_pow_of_le_one hl0 hl1 (le_max_right _ _)).trans h₂, hc'⟩⟩
end bnd

end FramedDeformation.GramTraceBound
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Matrix NumberField

noncomputable section
namespace FramedDeformation.GradedBaseRepresentation
open FramedDeformation.GradedDualHomomorphism FramedDeformation.GramTraceBound
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} (D : GlobalLiftingData l E m)

def cc : G := if h : Nonempty (InfinitePlace D.F) then (D.c (Classical.choice h)).1 else 1

def X0 : Matrix (Fin m) (Fin m) (OE E) := (D.R' (cc D)).toBlocks₁₂
def Y0 : Matrix (Fin m) (Fin m) (OE E) := (D.R' (cc D)).toBlocks₂₁
def R2 (g : G) : Matrix (Fin m) (Fin m) (OE E) := (D.R' g).toBlocks₂₂

section
variable {D} (hD : D.Ok)
include hD

theorem nonempty_infinitePlace : Nonempty (InfinitePlace D.F) := by
  haveI : FiniteDimensional ℚ D.F := hD.cm.tr.1
  haveI : NumberField D.F := ⟨⟩
  infer_instance

theorem cc_eq : cc D = (D.c (Classical.choice (nonempty_infinitePlace hD))).1 := dif_pos (nonempty_infinitePlace hD)

theorem cc_F : cc D ∈ Gal D.F := by rw [cc_eq hD]; exact (D.c _).2
theorem cc_sq : cc D * cc D = 1 := by
  obtain ⟨φ, -, hφ⟩ := hD.conj (Classical.choice (nonempty_infinitePlace hD))
  rw [cc_eq hD]
  ext z
  apply φ.injective
  show φ ((D.c _).1 ((D.c _).1 z)) = φ z
  rw [hφ, hφ, Complex.conj_conj]
theorem cc_L : cc D ∉ Gal D.L := by
  obtain ⟨φ, -, hφ⟩ := hD.conj (Classical.choice (nonempty_infinitePlace hD))
  rw [cc_eq hD]
  exact hD.cm.cx _ ⟨φ, hφ⟩
theorem a_cc (hp : D.pol) : D.a (cc D) = 1 := by rw [cc_eq hD]; exact hD.sym hp _
theorem LF : Gal D.L ≤ Gal D.F := Gal_anti hD.cm.le

theorem splitSymmetricForm_inl_inr : (FramedDeformation.SplitSymmetricForm m (OE E)) (Sum.inl ⟨0, hD.pos⟩) (Sum.inr ⟨0, hD.pos⟩) = 1 := by
  simp [FramedDeformation.SplitSymmetricForm]

theorem a_mul (hp : D.pol) {g h : G} (hg : g ∈ Gal D.F) (hh : h ∈ Gal D.F) : D.a (g * h) = D.a g * D.a h := by
  have o := hD.lift.gh.orth hp
  have e : D.a (g * h) • FramedDeformation.SplitSymmetricForm m (OE E) = (D.a g * D.a h) • FramedDeformation.SplitSymmetricForm m (OE E) := by
    calc D.a (g * h) • FramedDeformation.SplitSymmetricForm m (OE E) = D.R' g * (D.R' h * FramedDeformation.SplitSymmetricForm m (OE E) * (D.R' h)ᵀ) * (D.R' g)ᵀ := by
          rw [← o _ (mul_mem hg hh), hD.lift.gh.hom g hg h hh, transpose_mul]; simp only [Matrix.mul_assoc]
      _ = D.a h • (D.R' g * FramedDeformation.SplitSymmetricForm m (OE E) * (D.R' g)ᵀ) := by rw [o h hh, Matrix.mul_smul, Matrix.smul_mul]
      _ = (D.a g * D.a h) • FramedDeformation.SplitSymmetricForm m (OE E) := by rw [o g hg, smul_smul, mul_comm]
  have := congrFun (congrFun e (Sum.inl ⟨0, hD.pos⟩)) (Sum.inr ⟨0, hD.pos⟩)
  simpa [splitSymmetricForm_inl_inr hD] using this

theorem a_one (hp : D.pol) : D.a 1 = 1 := by
  have e := hD.lift.gh.orth hp 1 (one_mem _)
  rw [hD.lift.gh.one, Matrix.one_mul, transpose_one, Matrix.mul_one] at e
  have := congrFun (congrFun e (Sum.inl ⟨0, hD.pos⟩)) (Sum.inr ⟨0, hD.pos⟩)
  simp [splitSymmetricForm_inl_inr hD] at this
  exact this.symm

theorem rep_conjugation_eq_fromBlocks : D.R' (cc D) = fromBlocks 0 (X0 D) (Y0 D) 0 := by
  obtain ⟨h1, h2⟩ := hD.lift.gh.od _ (cc_F hD) (cc_L hD)
  rw [← fromBlocks_toBlocks (D.R' (cc D)), h1, h2]; rfl

theorem eq_fromBlocks_diagonal₂ {h : G} (hh : h ∈ Gal D.L) : D.R' h = fromBlocks (R1 D h) 0 0 (R2 D h) := by
  obtain ⟨h1, h2⟩ := hD.lift.gh.ev _ (LF hD hh) hh
  rw [← fromBlocks_toBlocks (D.R' h), h1, h2]; rfl

theorem offDiagonal_blocks_mul_eq_one : X0 D * Y0 D = 1 ∧ Y0 D * X0 D = 1 := by
  have e := hD.lift.gh.hom _ (cc_F hD) _ (cc_F hD)
  rw [cc_sq hD, hD.lift.gh.one, rep_conjugation_eq_fromBlocks hD, fromBlocks_multiply, ← fromBlocks_one] at e
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero] at e
  obtain ⟨e1, -, -, e4⟩ := fromBlocks_inj.1 e
  exact ⟨e1.symm, e4.symm⟩

theorem XYs (hp : D.pol) : (X0 D)ᵀ = X0 D ∧ (Y0 D)ᵀ = Y0 D := by
  have e := hD.lift.gh.orth hp _ (cc_F hD)
  rw [a_cc hD hp, rep_conjugation_eq_fromBlocks hD, FramedDeformation.SplitSymmetricForm, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, one_smul] at e
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.mul_one, transpose_zero] at e
  obtain ⟨-, e2, e3, -⟩ := fromBlocks_inj.1 e
  obtain ⟨xy, yx⟩ := offDiagonal_blocks_mul_eq_one hD
  constructor
  · calc (X0 D)ᵀ = X0 D * Y0 D * (X0 D)ᵀ := by rw [xy, Matrix.one_mul]
      _ = X0 D := by rw [Matrix.mul_assoc, e3, Matrix.mul_one]
  · calc (Y0 D)ᵀ = Y0 D * X0 D * (Y0 D)ᵀ := by rw [yx, Matrix.one_mul]
      _ = Y0 D := by rw [Matrix.mul_assoc, e2, Matrix.mul_one]
end

section
variable {D} (hD : D.Ok) (hp : D.pol)
include hD hp

theorem R1_one : R1 D 1 = 1 := by
  rw [R1, hD.lift.gh.one]; ext i j; simp [toBlocks₁₁, Matrix.one_apply]

theorem secondBlock_eq_twistedDual {h : G} (hh : h ∈ Gal D.L) : R2 D h = dl (R1 D) D.a h := by
  have e := hD.lift.gh.orth hp h (LF hD hh)
  rw [eq_fromBlocks_diagonal₂ hD hh, FramedDeformation.SplitSymmetricForm, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_smul] at e
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.mul_one, transpose_zero] at e
  obtain ⟨-, e2, -, -⟩ := fromBlocks_inj.1 e
  have e3 : (R2 D h)ᵀ = D.a h • R1 D h⁻¹ := by
    calc (R2 D h)ᵀ = R1 D h⁻¹ * (R1 D h * (R2 D h)ᵀ) := by
          rw [← Matrix.mul_assoc, ← R1_mul D hD (inv_mem hh) hh, inv_mul_cancel, R1_one hD hp, Matrix.one_mul]
      _ = D.a h • R1 D h⁻¹ := by rw [e2, Matrix.mul_smul, Matrix.mul_one]
  rw [dl, ← transpose_smul, ← e3, transpose_transpose]

theorem conjugation_conj_mem_gal {h : G} (hh : h ∈ Gal D.L) : cc D * h * (cc D)⁻¹ ∈ Gal D.L := by
  by_contra hn
  have hc := cc_F hD; have hcL := cc_L hD
  have h1 : cc D * h ∉ Gal D.L := fun e => hcL (by simpa using mul_mem e (inv_mem hh))
  exact hn (hD.cm.two _ (mul_mem hc (LF hD hh)) _ (inv_mem hc) h1 (fun e => hcL (by simpa using inv_mem e)))

theorem R1_conj_mul_X0_eq_X0_mul_dl {h : G} (hh : h ∈ Gal D.L) : R1 D (cc D * h * (cc D)⁻¹) * X0 D = X0 D * dl (R1 D) D.a h := by
  have hc := cc_F hD
  have hn := conjugation_conj_mem_gal hD hp hh
  have e : D.R' (cc D * h * (cc D)⁻¹) * D.R' (cc D) = D.R' (cc D) * D.R' h := by
    rw [← hD.lift.gh.hom _ (LF hD hn) _ hc, ← hD.lift.gh.hom _ hc _ (LF hD hh), inv_mul_cancel_right]
  rw [eq_fromBlocks_diagonal₂ hD hn, eq_fromBlocks_diagonal₂ hD hh, rep_conjugation_eq_fromBlocks hD, fromBlocks_multiply, fromBlocks_multiply] at e
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero] at e
  obtain ⟨-, e2, -, -⟩ := fromBlocks_inj.1 e
  rw [e2, secondBlock_eq_twistedDual hD hp hh]

theorem seed_hyp : Hyp D.F D.L (cc D) (R1 D) D.a (X0 D) (Y0 D) where
  le := LF hD
  cF := cc_F hD
  cL := cc_L hD
  cc := cc_sq hD
  two := hD.cm.two
  hom := fun g hg h hh => R1_mul D hD hg hh
  one := R1_one hD hp
  characterMapMul := fun g hg h hh => a_mul hD hp hg hh
  a1 := a_one hD hp
  ac := a_cc hD hp
  xy := (offDiagonal_blocks_mul_eq_one hD).1
  yx := (offDiagonal_blocks_mul_eq_one hD).2
  xs := (XYs hD hp).1
  ys := (XYs hD hp).2
  intertwinesConjDual := fun h hh => R1_conj_mul_X0_eq_X0_mul_dl hD hp hh

theorem seed_grd {g : G} (hg : g ∈ Gal D.F) : D.R' g = grd D.L (cc D) (R1 D) D.a (X0 D) (Y0 D) g := by
  by_cases hgL : g ∈ Gal D.L
  · rw [grd_L (seed_hyp hD hp) hgL, eq_fromBlocks_diagonal₂ hD hgL, secondBlock_eq_twistedDual hD hp hgL]
  · have hc := mul_conjugation_inv_mem (seed_hyp hD hp) hg hgL
    rw [grd_of_notMem (seed_hyp hD hp) hgL, show g = g * (cc D)⁻¹ * cc D by group,
      hD.lift.gh.hom _ (LF hD hc) _ (cc_F hD), eq_fromBlocks_diagonal₂ hD hc, rep_conjugation_eq_fromBlocks hD, fromBlocks_multiply, secondBlock_eq_twistedDual hD hp hc,
      inv_mul_cancel_right]
    simp
end
end FramedDeformation.GradedBaseRepresentation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace FramedDeformation.ConjugateSpanningFamily
variable {A : Type} [CommRing A] {m : ℕ}

abbrev lc (ρ : G → Matrix (Fin m) (Fin m) A) : (G →₀ A) →ₗ[A] Matrix (Fin m) (Fin m) A := Finsupp.linearCombination A ρ

def Spans {ι : Type} [Fintype ι] (ρ : G → Matrix (Fin m) (Fin m) A) (g : ι → G) (d : A) : Prop :=
  ∀ X : Matrix (Fin m) (Fin m) A, ∃ c : ι → A, d • X = ∑ i, c i • ρ (g i)

theorem tr_single (S : Matrix (Fin m) (Fin m) A) (a b : Fin m) : (S * Matrix.single b a 1).trace = S a b := by
  simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']

theorem tr_lc_mul (ρ : G → Matrix (Fin m) (Fin m) A) (H : Subgroup G) (hρ : IsHom H ρ) (c : G →₀ A)
    (hc : ↑c.support ⊆ (H : Set G)) {h : G} (hh : h ∈ H) :
    (lc ρ c * ρ h).trace = c.sum fun γ a => a * (ρ (γ * h)).trace := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul, Matrix.trace_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hρ γ (hc hγ) h hh]

theorem transfer {ι : Type} [Fintype ι] (ρ σ : G → Matrix (Fin m) (Fin m) A) (H : Subgroup G) (hρ : IsHom H ρ)
    (hσ : IsHom H σ) (htr : ∀ h ∈ H, (ρ h).trace = (σ h).trace) (g : ι → G) (hg : ∀ i, g i ∈ H) (d : A)
    (hsp : Spans σ g d) (c : G →₀ A) (hc : ↑c.support ⊆ (H : Set G)) (h0 : lc ρ c = 0) : d • lc σ c = 0 := by
  have key : ∀ i, (lc σ c * σ (g i)).trace = 0 := fun i => by
    rw [tr_lc_mul σ H hσ c hc (hg i)]
    have := tr_lc_mul ρ H hρ c hc (hg i)
    rw [h0, Matrix.zero_mul, Matrix.trace_zero] at this
    rw [this]
    refine Finsupp.sum_congr fun γ hγ => ?_
    rw [htr _ (mul_mem (hc hγ) (hg i))]
  ext a b
  obtain ⟨c', hc'⟩ := hsp (Matrix.single b a 1)
  have := congrArg (fun Z => (lc σ c * Z).trace) hc'
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, tr_single, Matrix.mul_sum, Matrix.trace_sum,
    key, mul_zero, Finset.sum_const_zero] at this
  simpa [Matrix.smul_apply] using this

section conj
variable {ι : Type} [Fintype ι] (ρ σ : G → Matrix (Fin m) (Fin m) A) (g : ι → G) (d : A)

def cf (hsp : Spans ρ g d) (X : Matrix (Fin m) (Fin m) A) : ι → A := (hsp X).choose

theorem smul_eq_sum_coeff_smul (hsp : Spans ρ g d) (X : Matrix (Fin m) (Fin m) A) : d • X = ∑ i, cf ρ g d hsp X i • ρ (g i) :=
  (hsp X).choose_spec

def psi (hsp : Spans ρ g d) (X : Matrix (Fin m) (Fin m) A) : Matrix (Fin m) (Fin m) A :=
  ∑ i, cf ρ g d hsp X i • σ (g i)

def SpanningIntertwiner (hsp : Spans ρ g d) (o : Fin m) : Matrix (Fin m) (Fin m) A :=
  ∑ k, psi ρ σ g d hsp (Matrix.single k o 1) * Matrix.single o k 1

theorem lc_fam (τ : G → Matrix (Fin m) (Fin m) A) {κ : Type} [Fintype κ] (γ : κ → G) (c : κ → A) :
    lc τ (∑ i, Finsupp.single (γ i) (c i)) = ∑ i, c i • τ (γ i) := by
  simp [map_sum, Finsupp.linearCombination_single]

theorem supp_fam (H : Subgroup G) {κ : Type} [Fintype κ] (γ : κ → G) (hγ : ∀ i, γ i ∈ H) (c : κ → A) :
    ↑(∑ i, Finsupp.single (γ i) (c i)).support ⊆ (H : Set G) := by
  intro x hx
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (Finsupp.support_finset_sum hx)
  have := Finsupp.support_single_subset hi
  rw [Finset.mem_singleton.1 this]; exact hγ i

theorem single_col (M : Matrix (Fin m) (Fin m) A) (k o : Fin m) :
    M * Matrix.single k o 1 = ∑ j, M j k • Matrix.single j o 1 := by
  ext a b
  simp [Matrix.mul_apply, Matrix.single_apply, Matrix.sum_apply, ite_and, eq_comm]

theorem single_row (M : Matrix (Fin m) (Fin m) A) (j o : Fin m) :
    Matrix.single o j 1 * M = ∑ k, M j k • Matrix.single o k 1 := by
  ext a b
  simp [Matrix.mul_apply, Matrix.single_apply, Matrix.sum_apply, ite_and, eq_comm]
end conj

section conj2
variable {ι : Type} [Fintype ι] (ρ σ : G → Matrix (Fin m) (Fin m) A) (g : ι → G) (d : A) (H : Subgroup G)

def TranslatedDiracCombination (h : G) (c : ι → A) : G →₀ A := ∑ i, Finsupp.single (h * g i) (c i)
def WeightedDeltaSum (M : Matrix (Fin m) (Fin m) A) (k : Fin m) (c : Fin m → ι → A) : G →₀ A :=
  ∑ p : Fin m × ι, Finsupp.single (g p.2) (M p.1 k * c p.1 p.2)

theorem lc_translatedDiracCombination (τ : G → Matrix (Fin m) (Fin m) A) (hτ : IsHom H τ) (hg : ∀ i, g i ∈ H) {h : G} (hh : h ∈ H)
    (c : ι → A) : lc τ (TranslatedDiracCombination g h c) = τ h * ∑ i, c i • τ (g i) := by
  rw [TranslatedDiracCombination, lc_fam, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hτ h hh (g i) (hg i), Matrix.mul_smul]

theorem lc_Fb_eq_sum (τ : G → Matrix (Fin m) (Fin m) A) (M : Matrix (Fin m) (Fin m) A) (k : Fin m) (c : Fin m → ι → A) :
    lc τ (WeightedDeltaSum g M k c) = ∑ j, M j k • ∑ i, c j i • τ (g i) := by
  rw [WeightedDeltaSum, lc_fam, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul]

theorem psi_eq (hρ : IsHom H ρ) (hσ : IsHom H σ) (htr : ∀ h ∈ H, (ρ h).trace = (σ h).trace) (hg : ∀ i, g i ∈ H)
    (hspρ : Spans ρ g d) (hspσ : Spans σ g d) {h : G} (hh : h ∈ H) (k o : Fin m) :
    d • (σ h * psi ρ σ g d hspρ (Matrix.single k o 1)) =
      d • ∑ j, ρ h j k • psi ρ σ g d hspρ (Matrix.single j o 1) := by
  have hs : ↑(TranslatedDiracCombination g h (cf ρ g d hspρ (Matrix.single k o 1)) -
      WeightedDeltaSum g (ρ h) k (fun j => cf ρ g d hspρ (Matrix.single j o 1))).support ⊆ (H : Set G) := by
    intro x hx
    rcases Finset.mem_union.1 (Finsupp.support_sub hx) with h1 | h2
    · exact supp_fam H _ (fun i => mul_mem hh (hg i)) _ h1
    · exact supp_fam H (fun p : Fin m × ι => g p.2) (fun p => hg p.2) _ h2
  have h0 : lc ρ (TranslatedDiracCombination g h (cf ρ g d hspρ (Matrix.single k o 1)) -
      WeightedDeltaSum g (ρ h) k (fun j => cf ρ g d hspρ (Matrix.single j o 1))) = 0 := by
    rw [map_sub, lc_translatedDiracCombination g H ρ hρ hg hh, lc_Fb_eq_sum, ← smul_eq_sum_coeff_smul ρ g d hspρ]
    have e : ∀ j, ∑ i, cf ρ g d hspρ (Matrix.single j o 1) i • ρ (g i) = d • Matrix.single j o 1 :=
      fun j => (smul_eq_sum_coeff_smul ρ g d hspρ _).symm
    simp only [e]
    rw [Matrix.mul_smul, single_col, Finset.smul_sum, sub_eq_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_comm]
  have := transfer ρ σ H hρ hσ htr g hg d hspσ _ hs h0
  rw [map_sub, lc_translatedDiracCombination g H σ hσ hg hh, lc_Fb_eq_sum, smul_sub, sub_eq_zero] at this
  exact this

theorem conj (hρ : IsHom H ρ) (hσ : IsHom H σ) (htr : ∀ h ∈ H, (ρ h).trace = (σ h).trace) (hg : ∀ i, g i ∈ H)
    (hspρ : Spans ρ g d) (hspσ : Spans σ g d) (o : Fin m) {h : G} (hh : h ∈ H) :
    d • (σ h * SpanningIntertwiner ρ σ g d hspρ o) = d • (SpanningIntertwiner ρ σ g d hspρ o * ρ h) := by
  have e1 : ∀ k, d • (σ h * psi ρ σ g d hspρ (Matrix.single k o 1) * Matrix.single o k 1) =
      ∑ j, d • (ρ h j k • (psi ρ σ g d hspρ (Matrix.single j o 1) * Matrix.single o k 1)) := fun k => by
    rw [← Matrix.smul_mul, psi_eq ρ σ g d H hρ hσ htr hg hspρ hspσ hh k o, Matrix.smul_mul, Finset.sum_mul,
      Finset.smul_sum]
    simp only [Matrix.smul_mul]
  have e2 : ∀ j, d • (psi ρ σ g d hspρ (Matrix.single j o 1) * Matrix.single o j 1 * ρ h) =
      ∑ k, d • (ρ h j k • (psi ρ σ g d hspρ (Matrix.single j o 1) * Matrix.single o k 1)) := fun j => by
    rw [Matrix.mul_assoc, single_row, Matrix.mul_sum, Finset.smul_sum]
    simp only [Matrix.mul_smul]
  rw [SpanningIntertwiner, Matrix.mul_sum, Finset.sum_mul, Finset.smul_sum, Finset.smul_sum]
  simp only [← Matrix.mul_assoc, e1, e2]
  exact Finset.sum_comm

theorem B_near (hspρ : Spans ρ g d) (o : Fin m) (𝔞 : Ideal A) (hn : ∀ i a b, (σ (g i) - ρ (g i)) a b ∈ 𝔞) :
    ∀ a b, (SpanningIntertwiner ρ σ g d hspρ o - d • 1) a b ∈ 𝔞 := by
  have e : SpanningIntertwiner ρ σ g d hspρ o - d • 1 = ∑ k, (∑ i, cf ρ g d hspρ (Matrix.single k o 1) i • (σ (g i) - ρ (g i))) *
      Matrix.single o k 1 := by
    have h1 : (d • 1 : Matrix (Fin m) (Fin m) A) = ∑ k, (d • Matrix.single k o 1) * Matrix.single o k 1 := by
      simp only [Matrix.smul_mul, ← Finset.smul_sum]
      congr 1
      ext a b
      simp [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply, ite_and, eq_comm]
    rw [h1, SpanningIntertwiner, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Matrix.sub_mul, psi, smul_eq_sum_coeff_smul ρ g d hspρ (Matrix.single k o 1), ← Finset.sum_sub_distrib]
    simp only [smul_sub]
  rw [e]
  intro a b
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.smul_apply]
  refine Ideal.sum_mem _ fun k _ => Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ ?_
  refine Ideal.sum_mem _ fun i _ => ?_
  rw [smul_eq_mul]; exact Ideal.mul_mem_left _ _ (hn i a j)
end conj2
end FramedDeformation.ConjugateSpanningFamily
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.TraceSpanningLift
open FramedDeformation.DefiniteSystemTruncation FramedDeformation.ConjugateSpanningFamily
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem span_top {ι : Type} [Fintype ι] (hc : Fintype.card ι = m * m) (P : ι → Matrix (Fin m) (Fin m) (Ql l))
    (hd : (Matrix.of fun i j => (P i * P j).trace).det ≠ 0) : Submodule.span (Ql l) (Set.range P) = ⊤ := by
  have hli : LinearIndependent (Ql l) P := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have : (Matrix.of fun i j => (P i * P j).trace) *ᵥ a = 0 := by
      ext j
      have := congrArg (fun Z => (P j * Z).trace) ha
      simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
        Matrix.mul_zero, Matrix.trace_zero] at this
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← this]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hd this)
  have hc' : Fintype.card ι = Module.finrank (Ql l) (Matrix (Fin m) (Fin m) (Ql l)) := by
    simp [Module.finrank_matrix, hc]
  exact hli.span_eq_top_of_card_eq_finrank' hc'

theorem zero_of_tr {ι : Type} [Fintype ι] (hc : Fintype.card ι = m * m) (P : ι → Matrix (Fin m) (Fin m) (Ql l))
    (hd : (Matrix.of fun i j => (P i * P j).trace).det ≠ 0) (Y : Matrix (Fin m) (Fin m) (Ql l))
    (h : ∀ j, (P j * Y).trace = 0) : Y = 0 := by
  have hsp := span_top hc P hd
  have : ∀ Z, (Y * Z).trace = 0 := fun Z => by
    have hZ : Z ∈ Submodule.span (Ql l) (Set.range P) := hsp ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun Z _ => (Y * Z).trace = 0) ?_ ?_ ?_ ?_ hZ
    · rintro _ ⟨j, rfl⟩; rw [Matrix.trace_mul_comm]; exact h j
    · simp
    · intro y z _ _ hy hz; rw [Matrix.mul_add, Matrix.trace_add, hy, hz, add_zero]
    · intro a y _ hy; rw [Matrix.mul_smul, Matrix.trace_smul, hy, smul_zero]
  exact FramedDeformation.GramTraceBound.eq_zero_of_trace_mul_eq_zero₃ Y this

theorem spans_lift {E' : Cf l} {K : ℕ} {ι : Type} [Fintype ι] (hc : Fintype.card ι = m * m)
    (ρ : G → Matrix (Fin m) (Fin m) (Trc E' K)) (g : ι → G) (P : ι → Matrix (Fin m) (Fin m) (OE E'))
    (hP : ∀ i, (P i).map (mkT E' K) = ρ (g i))
    (hd : (Matrix.of fun i j => (((P i * P j).trace : OE E') : Ql l)).det ≠ 0) :
    Spans ρ g (mkT E' K (Matrix.of fun i j => (P i * P j).trace).det) := by
  intro X
  set φ : OE E' →+* Ql l := (OE E').subtype
  have hφ : Function.Injective φ := Subtype.val_injective
  let Xl : Matrix (Fin m) (Fin m) (OE E') := Matrix.of fun a b => (Ideal.Quotient.mk_surjective (X a b)).choose
  have hXl : Xl.map (mkT E' K) = X := by
    ext a b; exact (Ideal.Quotient.mk_surjective (X a b)).choose_spec
  set Γ : Matrix ι ι (OE E') := Matrix.of fun i j => (P i * P j).trace with hΓ
  set v : ι → OE E' := fun j => (P j * Xl).trace
  set c : ι → OE E' := Γ.adjugate *ᵥ v
  have key : Γ.det • Xl = ∑ i, c i • P i := by
    rw [← sub_eq_zero]
    set Y := Γ.det • Xl - ∑ i, c i • P i
    have htr : ∀ j, (P j * Y).trace = 0 := fun j => by
      have e1 : (P j * Y).trace = Γ.det * v j - (Γ *ᵥ c) j := by
        simp only [Y, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_sub, Matrix.trace_smul,
          Matrix.trace_sum, smul_eq_mul, Matrix.mulVec, dotProduct, hΓ, Matrix.of_apply, v]
        congr 1
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [e1, show Γ *ᵥ c = Γ.det • v by
        rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]]
      simp
    have hY : Y.map φ = 0 := by
      refine zero_of_tr hc (fun i => (P i).map φ) ?_ _ fun j => ?_
      · convert hd using 2
        ext i j; simp [φ, Matrix.trace, Matrix.mul_apply]
      · rw [← Matrix.map_mul, Matrix.trace, show ∑ i, ((P j * Y).map φ).diag i = φ (P j * Y).trace by
          simp [Matrix.trace, φ]]
        rw [htr j, map_zero]
    ext a b
    have := congrFun (congrFun hY a) b
    simpa [φ] using this
  refine ⟨fun i => mkT E' K (c i), ?_⟩
  rw [← hXl]
  simp only [← hP]
  ext a b
  have := congrArg (fun Z : Matrix (Fin m) (Fin m) (OE E') => mkT E' K (Z a b)) key
  simpa [Matrix.sum_apply, Matrix.smul_apply, map_sum] using this
end FramedDeformation.TraceSpanningLift
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.PrimePowerQuotientVanishing
open FramedDeformation.DefiniteSystemTruncation
variable {l : ℕ} [Fact l.Prime] {E' : Cf l}

theorem norm_coe_prime_pow (a : ℕ) : ‖(((l : OE E') ^ a : OE E') : Ql l)‖ = ‖(l : Ql l)‖ ^ a := by
  simp [norm_pow]

theorem coe_prime_pow_ne_zero₂ (a : ℕ) : (((l : OE E') ^ a : OE E') : Ql l) ≠ 0 := by
  have := (Fact.out : l.Prime).ne_zero
  simp [this]

theorem dvd_l {a : ℕ} {d : OE E'} (h : ‖(l : Ql l)‖ ^ a ≤ ‖(d : Ql l)‖) : d ∣ (l : OE E') ^ a := by
  have hd : (d : Ql l) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h
    exact absurd h (not_le.2 (pow_pos (norm_pos_iff.2 l_ne) _))
  exact dvd_of_norm hd (by rw [norm_coe_prime_pow]; exact h)

theorem dvd_of_le {N : ℕ} {y : OE E'} (h : ‖(y : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ N) : (l : OE E') ^ N ∣ y :=
  dvd_of_norm (coe_prime_pow_ne_zero₂ N) (by rw [norm_coe_prime_pow]; exact h)

theorem mk_eq_zero {K : ℕ} {y : OE E'} : mkT E' K y = 0 ↔ (l : OE E') ^ K ∣ y := by
  rw [mkT, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

theorem kill {K a : ℕ} (ha : a ≤ K) {d : OE E'} (hd : d ∣ (l : OE E') ^ a) (Y : Trc E' K)
    (h : mkT E' K d * Y = 0) : rdc E' (Nat.sub_le K a) Y = 0 := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective Y
  obtain ⟨w, hw⟩ := hd
  have h1 : (l : OE E') ^ K ∣ d * y := by rw [← map_mul] at h; exact mk_eq_zero.1 h
  have h2 : (l : OE E') ^ a * (l : OE E') ^ (K - a) ∣ (l : OE E') ^ a * y := by
    rw [← pow_add, Nat.add_sub_cancel' ha, hw, mul_comm d w, mul_assoc]
    exact dvd_mul_of_dvd_right h1 _
  have hne : (l : OE E') ^ a ≠ 0 := fun e => coe_prime_pow_ne_zero₂ (E' := E') a (by rw [e]; rfl)
  have h3 := (mul_dvd_mul_iff_left hne).1 h2
  show mkT E' (K - a) y = 0
  exact mk_eq_zero.2 h3
end FramedDeformation.PrimePowerQuotientVanishing
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.GramDeterminantCongruence
open FramedDeformation.DefiniteSystemTruncation FramedDeformation.PrimePowerQuotientVanishing FramedDeformation.ConjugateSpanningFamily
variable {l : ℕ} [Fact l.Prime] {E' : Cf l} {m : ℕ}

def incl {E : Cf l} (hE : E ≤ E') : OE E →+* OE E' :=
  Subring.inclusion (inf_le_inf_right _ (fun x hx => hE hx) : OE E ≤ OE E')

@[simp] theorem incl_coe {E : Cf l} (hE : E ≤ E') (x : OE E) : ((incl hE x : OE E') : Ql l) = (x : Ql l) := rfl

theorem mk_eq_of_norm {N : ℕ} {x y : OE E'} (h : ‖(x : Ql l) - y‖ ≤ ‖(l : Ql l)‖ ^ N) : mkT E' N x = mkT E' N y := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero]
  exact dvd_of_le (by simpa using h)

theorem norm_of_mk_eq {N : ℕ} {x y : OE E'} (h : mkT E' N x = mkT E' N y) : ‖(x : Ql l) - y‖ ≤ ‖(l : Ql l)‖ ^ N := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero] at h
  obtain ⟨z, hz⟩ := h
  have : (x : Ql l) - y = (((l : OE E') ^ N * z : OE E') : Ql l) := by rw [← hz]; simp
  rw [this, Subring.coe_mul, norm_mul, norm_coe_prime_pow]
  exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (nle z)

theorem norm_ge {x y : Ql l} {a M : ℕ} (hM : a < M) (hy : ‖(l : Ql l)‖ ^ a ≤ ‖y‖) (h : ‖x - y‖ ≤ ‖(l : Ql l)‖ ^ M) :
    ‖(l : Ql l)‖ ^ a ≤ ‖x‖ := by
  have hl : ‖(l : Ql l)‖ ^ M < ‖(l : Ql l)‖ ^ a :=
    pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.2 l_ne) norm_l hM
  by_contra hx
  push_neg at hx
  have : ‖y‖ ≤ max ‖x‖ ‖y - x‖ := by
    have := IsUltrametricDist.norm_add_le_max x (y - x); simpa using this
  rw [norm_sub_rev] at this
  rcases le_max_iff.1 this with h1 | h1 <;> linarith

theorem spans_mul {A : Type} [CommRing A] {ι : Type} [Fintype ι] {ρ : G → Matrix (Fin m) (Fin m) A} {g : ι → G}
    {d : A} (h : Spans ρ g d) (d' : A) : Spans ρ g (d * d') := by
  intro X
  obtain ⟨c, hc⟩ := h (d' • X)
  exact ⟨c, by rw [← hc, smul_smul, mul_comm]⟩

theorem gram_mk {N : ℕ} {ι : Type} [Fintype ι] (P Q : ι → Matrix (Fin m) (Fin m) (OE E'))
    (h : ∀ i, (P i).map (mkT E' N) = (Q i).map (mkT E' N)) :
    mkT E' N (Matrix.of fun i j => (P i * P j).trace).det = mkT E' N (Matrix.of fun i j => (Q i * Q j).trace).det := by
  rw [RingHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.trace, map_sum, Matrix.diag]
  have e : ∀ Z W : Matrix (Fin m) (Fin m) (OE E'), ∀ k, mkT E' N ((Z * W) k k) = ((Z.map (mkT E' N)) * (W.map (mkT E' N))) k k :=
    fun Z W k => by rw [← Matrix.map_mul]; rfl
  simp only [e, h]

def gdet {ι : Type} [Fintype ι] (P : ι → Matrix (Fin m) (Fin m) (OE E')) : OE E' :=
  (Matrix.of fun i j => (P i * P j).trace).det

theorem coe_gramDet {ι : Type} [Fintype ι] (P : ι → Matrix (Fin m) (Fin m) (OE E')) :
    ((gdet P : OE E') : Ql l) = (Matrix.of fun i j => (((P i * P j).trace : OE E') : Ql l)).det := by
  rw [gdet, show ((Matrix.of fun i j => (P i * P j).trace).det : Ql l) =
    (OE E').subtype (Matrix.of fun i j => (P i * P j).trace).det from rfl, RingHom.map_det]
  rfl

theorem gram_lb {ι : Type} [Fintype ι] {a M : ℕ} (hM : a < M) (P Q : ι → Matrix (Fin m) (Fin m) (OE E'))
    (h : ∀ i, (P i).map (mkT E' M) = (Q i).map (mkT E' M)) (hQ : ‖(l : Ql l)‖ ^ a ≤ ‖((gdet Q : OE E') : Ql l)‖) :
    ‖(l : Ql l)‖ ^ a ≤ ‖((gdet P : OE E') : Ql l)‖ :=
  norm_ge hM hQ (norm_of_mk_eq (gram_mk P Q h))

theorem gramDet_ne_zero_of_le_norm {ι : Type} [Fintype ι] {a : ℕ} (P : ι → Matrix (Fin m) (Fin m) (OE E'))
    (h : ‖(l : Ql l)‖ ^ a ≤ ‖((gdet P : OE E') : Ql l)‖) :
    (Matrix.of fun i j => (((P i * P j).trace : OE E') : Ql l)).det ≠ 0 := by
  rw [← coe_gramDet]
  intro h0; rw [h0, norm_zero] at h
  exact absurd h (not_le.2 (pow_pos (norm_pos_iff.2 l_ne) _))

theorem map_eq_of_near {M : ℕ} (P Q : Matrix (Fin m) (Fin m) (OE E'))
    (h : ∀ i j, ‖(P i j : Ql l) - Q i j‖ ≤ ‖(l : Ql l)‖ ^ M) : P.map (mkT E' M) = Q.map (mkT E' M) := by
  ext i j; exact mk_eq_of_norm (h i j)
end FramedDeformation.GramDeterminantCongruence
end
end
