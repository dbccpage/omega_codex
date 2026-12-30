import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GeneralLinearStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.Families.Classicality.AlgebraicRepresentationLattice
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.PiecesAtDepth
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.PeriodicComplexes.MonomialModules
import Gln.Reciprocity.RegularWeight.Families.Classicality.ChangeOfCoefficients
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.UnitRoots
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SphericalRelations.Descent
section

open ChangeOfWeight IsLocalRing
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace CoefficientChangeMatrices
open ScalarExtensionStatements CoefficientFieldExtension
def ccA (O : Type) [CommRing O] : PowerSeries O →ₐ[O] O :=
  { (PowerSeries.constantCoeff : PowerSeries O →+* O) with commutes' := fun a => PowerSeries.constantCoeff_C a }
theorem constantCoeff_X_eq_mul_zero (O : Type) [CommRing O] (p : ℕ) : ccA O PowerSeries.X = (p : O) * ((0 : ℕ) : O) := by
  rw [Nat.cast_zero, mul_zero]; exact PowerSeries.constantCoeff_X
theorem cc_dvd {O : Type} [CommRing O] {ϖ : O} {r : ℕ} {x : PowerSeries O} (h : PowerSeries.C ϖ ^ r ∣ x) :
    ϖ ^ r ∣ PowerSeries.constantCoeff x := by
  have := map_dvd (PowerSeries.constantCoeff : PowerSeries O →+* O) h
  rwa [map_pow, PowerSeries.constantCoeff_C] at this
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} (hle : E ≤ E')
theorem inc_inj : Function.Injective (coeffIntegersInclusion hle) := Subring.inclusion_injective _
theorem inc_alg (x : OE E) : algebraMap (OE E') E' (coeffIntegersInclusion hle x) = IntermediateField.inclusion hle (algebraMap (OE E) E x) := rfl
variable [IsDiscreteValuationRing (OE E)] [IsDiscreteValuationRing (OE E')] {ϖ : OE E} {ϖ' : OE E'}
theorem dvd_inc (hN : NonunitsStayNonunits) (h : Irreducible ϖ) (h' : Irreducible ϖ') : ϖ' ∣ coeffIntegersInclusion hle ϖ := by
  rw [← Ideal.mem_span_singleton, ← h'.maximalIdeal_eq]
  exact hN l E E' hle ϖ _ rfl h.not_isUnit
theorem dvd_up (hN : NonunitsStayNonunits) (h : Irreducible ϖ) (h' : Irreducible ϖ') {r : ℕ} {x : OE E} (hx : ϖ ^ r ∣ x) : ϖ' ^ r ∣ coeffIntegersInclusion hle x :=
  (pow_dvd_pow_of_dvd (dvd_inc hle hN h h') r).trans (by rw [← map_pow]; exact map_dvd _ hx)
theorem dvd_down (h : Irreducible ϖ) (h' : Irreducible ϖ') (r : ℕ) : ∃ r', ∀ (p : OE E' →+ OE E), (∀ o x, p (coeffIntegersInclusion hle o * x) = o * p x) →
    ∀ x, ϖ' ^ r' ∣ x → ϖ ^ r ∣ p x := by
  have h0 : coeffIntegersInclusion hle (ϖ ^ r) ≠ 0 := fun e => pow_ne_zero r h.ne_zero (inc_inj hle (e.trans (map_zero _).symm))
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h0 h'
  refine ⟨n, fun p hp x hx => ?_⟩
  obtain ⟨y, rfl⟩ := hx
  refine ⟨p (((u⁻¹ : (OE E')ˣ) : OE E') * y), ?_⟩
  rw [← hp, hu]
  congr 1
  rw [mul_comm (u : OE E'), mul_assoc, ← mul_assoc (u : OE E'), Units.mul_inv, one_mul]
section
variable (L : LocalDataAtPrime l (OE E) E) 
  (hϖ : ∀ e (y : OE E'), algebraMap (OE E') E' y = IntermediateField.inclusion hle (L.τ e (L.ϖ (L.pl e))) → ¬ IsUnit y) {N : ℕ}
theorem dec_map {δ : L.G N} {y y' : L.Var N → OE E} {u : L.Emb → Fin N → (OE E)ˣ} (h : LocalDataAtPrime.Dec δ y y' u) :
    @LocalDataAtPrime.Dec l _ (OE E') E' _ _ _ _ (lcExt hle L hϖ) N δ (fun x => coeffIntegersInclusion hle (y x)) (fun x => coeffIntegersInclusion hle (y' x))
      (fun e i => Units.map (coeffIntegersInclusion hle : OE E →* OE E') (u e i)) := by
  intro e
  obtain ⟨b, k, h1, h2, h3⟩ := h e
  let ι : E →+* E' := IntermediateField.inclusion hle
  have hu : ∀ z : {x : Fin N × Fin N // x.1 < x.2} → OE E, (upperUnipotentMatrix fun x => coeffIntegersInclusion hle (z x)).map (algebraMap (OE E') E') =
      ((upperUnipotentMatrix z).map (algebraMap (OE E) E)).map ι := fun z => by
    ext i j
    simp only [upperUnipotentMatrix, Matrix.map_apply, Matrix.of_apply]
    split_ifs
    · rfl
    · simp
    · simp
  refine ⟨b.map ι, k, fun i j hij => by rw [Matrix.map_apply, h1 i j hij, map_zero], fun i => ?_, ?_⟩
  · rw [Matrix.map_apply, h2, map_mul, map_zpow₀]; rfl
  · have := congrArg (fun A : Matrix (Fin N) (Fin N) E => A.map ι) h3
    simp only [Matrix.map_mul] at this
    exact (congrArg₂ (· * ·) rfl (hu fun x => y (e, x))).trans (this.trans (congrArg₂ (· * ·) (hu fun x => y' (e, x)).symm rfl))
theorem matEq (hP : T.PtsId) (hN : NonunitsStayNonunits) (hO : CoefficientRingConditions l (OE E) E ϖ) (hO' : CoefficientRingConditions l (OE E') E' ϖ') {d : ℕ} (e : Fin d → OE E')
    (p : Fin d → OE E' →+ OE E) (hp : ∀ k o x, p k (coeffIntegersInclusion hle o * x) = o * p k x) (he : ∀ x, x = ∑ k, coeffIntegersInclusion hle (p k x) * e k)
    {Δ : Submonoid (L.G N)} {c c' : ℕ} {β η η' : L.Emb → Fin N → ℤ}
    (𝔟 : MonoidActionMatrices (PowerSeries (OE E)) Δ (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg c)
    (𝔟' : MonoidActionMatrices (PowerSeries (OE E')) Δ (L.MonomialExponent N) (PowerSeries.C ϖ') LocalDataAtPrime.deg c') (h : LocalDataAtPrime.Pts β η 𝔟)
    (h' : @LocalDataAtPrime.Pts l _ (OE E') E' _ _ _ _ (lcExt hle L hϖ) N Δ ϖ' c' β η' 𝔟') (δ : Δ) (j m : L.MonomialExponent N) :
    PowerSeries.constantCoeff (𝔟'.a δ j m) = coeffIntegersInclusion hle (PowerSeries.constantCoeff (𝔟.a δ j m)) := by
  let D : L.MonomialExponent N → OE E' := fun m => PowerSeries.constantCoeff (𝔟'.a δ j m) - coeffIntegersInclusion hle (PowerSeries.constantCoeff (𝔟.a δ j m))
  have key : ∀ k m, p k (D m) = 0 := fun k => by
    refine OffPlaceComponent.PointwiseInnerDivisibility.ptsC hP hO 𝔟.fin (fun m => p k (D m)) (fun R => ?_) fun y R => ?_
    · obtain ⟨R', hR⟩ := dvd_down hle hO.irr hO'.irr R
      refine ⟨LocalDataAtPrime.deg j + c * R' + c' * R', fun m hm => ?_⟩
      by_contra hlt
      refine hm (hR _ (hp k) _ (dvd_sub (cc_dvd (𝔟'.bnd δ j m R' (by omega)))
        (dvd_up hle hN hO.irr hO'.irr (cc_dvd (𝔟.bnd δ j m R' (by omega))))))
    · obtain ⟨R', hR⟩ := dvd_down hle hO.irr hO'.irr R
      obtain ⟨y', u, hD, H⟩ := h δ y
      obtain ⟨z', w, hD', H'⟩ := h' δ fun x => coeffIntegersInclusion hle (y x)
      have hinj : Function.Injective (algebraMap (OE E') E') := haveI := hO'.frac; IsFractionRing.injective _ _
      have hu := fun e : L.Emb => OffPlaceComponent.DecompositionUniqueness.dec_uniq (L := lcExt hle L hϖ) (δ := δ.1) (δ' := δ.1) hinj e rfl (fun _ => rfl) hD' (dec_map hle L hϖ hD)
      obtain rfl : z' = fun x => coeffIntegersInclusion hle (y' x) := funext fun x => (hu x.1).1 x.2
      obtain rfl : w = fun e i => Units.map (coeffIntegersInclusion hle : OE E →* OE E') (u e i) := funext fun e => (hu e).2
      refine ⟨(𝔟.fin (LocalDataAtPrime.deg j + c * R' + c' * R')).toFinset, fun S hS => ?_⟩
      have hT : ∀ m, LocalDataAtPrime.deg m ≤ LocalDataAtPrime.deg j + c * R' + c' * R' → m ∈ S := fun m hm => hS (by simpa using hm)
      have d1 := dvd_up hle hN hO.irr hO'.irr (H (ccA _) 0 (constantCoeff_X_eq_mul_zero _ l) j R' S fun m hm => hT m (by omega))
      have d2 : ϖ' ^ R' ∣ ∑ m ∈ S, PowerSeries.constantCoeff (𝔟'.a δ j m) * (m.prod fun x k => coeffIntegersInclusion hle (y x) ^ k) -
          ((∏ e, ∏ i, Units.map (coeffIntegersInclusion hle : OE E →* OE E') (u e i) ^ (β e i + l * (0 : ℕ) * η' e i) : (OE E')ˣ) : OE E') *
            j.prod fun x k => coeffIntegersInclusion hle (y' x) ^ k :=
        H' (ccA _) 0 (constantCoeff_X_eq_mul_zero _ l) j R' S fun m hm => hT m (le_trans hm (by show LocalDataAtPrime.deg j + _ ≤ _; omega))
      have e1 : ∑ m ∈ S, p k (D m) * OffPlaceComponent.PlaceMonomialVanishing.mv y m = p k (∑ m ∈ S, coeffIntegersInclusion hle (OffPlaceComponent.PlaceMonomialVanishing.mv y m) * D m) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun m _ => by rw [hp, mul_comm]
      rw [e1]
      refine hR _ (hp k) _ ?_
      have d3 := dvd_sub d2 d1
      convert d3 using 1
      simp only [D, OffPlaceComponent.PlaceMonomialVanishing.mv, Finsupp.prod, map_sub, map_sum, map_mul, map_prod, map_pow, Nat.cast_zero, mul_zero, zero_mul,
        add_zero, Units.coe_prod, ← map_zpow, Units.coe_map, MonoidHom.coe_coe, mul_sub, Finset.sum_sub_distrib]
      rw [sub_sub_sub_cancel_right]
      congr 1
      · exact Finset.sum_congr rfl fun m _ => mul_comm _ _
      · exact Finset.sum_congr rfl fun m _ => mul_comm _ _
  refine sub_eq_zero.1 ?_
  show D m = 0
  rw [he (D m)]
  simp [key]
end
end CoefficientChangeMatrices
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory IsLocalRing
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace PointExtensionRetraction
theorem ptExt {B B' N N' K : Type} [CommRing B] [CommRing B'] [AddCommGroup N] [Module B N] [AddCommGroup N'] [Module B' N']
    [Field K] [IsAlgClosed K] (ρ : B →+* B') {d : ℕ} (e : Fin d → B') (he : ∀ y, ∃ x : Fin d → B, y = ∑ k, e k * ρ (x k))
    (ι : N →+ N') (hinj : Function.Injective ι) (hι : ∀ (b : B) x, ι (b • x) = ρ b • ι x) (ζ : B →+* K)
    (h : ¬ ZeroAt (RingHom.ker ζ) N) : ∃ ζ' : B' →+* K, ζ'.comp ρ = ζ ∧ ¬ ZeroAt (RingHom.ker ζ') N' := by
  letI := ρ.toAlgebra
  haveI : Module.Finite B B' := Module.Finite.of_surjective (Fintype.linearCombination B e) fun y => by
    obtain ⟨x, hx⟩ := he y
    refine ⟨x, ?_⟩
    rw [hx, Fintype.linearCombination_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [Algebra.smul_def, mul_comm]; rfl
  unfold ZeroAt at h
  push Not at h
  obtain ⟨x, hx⟩ := h
  haveI : (RingHom.ker ζ).IsPrime := RingHom.ker_isPrime ζ
  let I : Ideal B' := LinearMap.ker (LinearMap.toSpanSingleton B' N' (ι x))
  have hI : I.comap (algebraMap B B') ≤ RingHom.ker ζ := fun b hb => by
    by_contra hn
    refine hx b hn (hinj ?_)
    rw [hι, map_zero]
    exact hb
  obtain ⟨Q, hIQ, hQ, hc⟩ := CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker ζ) I hI
  let ζ₀ : B ⧸ Q.comap (algebraMap B B') →+* K := Ideal.Quotient.lift _ ζ fun a ha => by rw [hc] at ha; exact ha
  have h0 : Function.Injective ζ₀ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.Quotient.eq_zero_iff_mem, hc]
    exact ha
  letI := ζ₀.toAlgebra
  haveI : FaithfulSMul (B ⧸ Q.comap (algebraMap B B')) K := (faithfulSMul_iff_algebraMap_injective _ _).2 h0
  haveI : FaithfulSMul (B ⧸ Q.comap (algebraMap B B')) (B' ⧸ Q) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 Ideal.algebraMap_quotient_injective
  haveI : Algebra.IsIntegral (B ⧸ Q.comap (algebraMap B B')) (B' ⧸ Q) := Algebra.IsIntegral.quotient
  haveI : Module.IsTorsionFree (B ⧸ Q.comap (algebraMap B B')) (B' ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 Ideal.algebraMap_quotient_injective
  haveI : Module.IsTorsionFree (B ⧸ Q.comap (algebraMap B B')) K := Module.isTorsionFree_iff_algebraMap_injective.2 h0
  let ψ : (B' ⧸ Q) →ₐ[B ⧸ Q.comap (algebraMap B B')] K := IsAlgClosed.lift
  refine ⟨(ψ : B' ⧸ Q →+* K).comp (Ideal.Quotient.mk Q), RingHom.ext fun b => ?_, fun hz => ?_⟩
  · exact ψ.commutes (Ideal.Quotient.mk _ b)
  · obtain ⟨b, hb, hb0⟩ := hz (ι x)
    apply hb
    have : Ideal.Quotient.mk Q b = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (hIQ hb0)
    show ψ (Ideal.Quotient.mk Q b) = 0
    rw [this, map_zero]

theorem retr (hLaw : T.TwLaw) (hMaps : T.TwMaps) {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ}
    {R : ℕ → Type} [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (M N : ProfiniteCoefficientModule A P.Δ) (f : ProfiniteCoefficientModule.Hom M N)
    (g : ProfiniteCoefficientModule.Hom N M) (c : ∀ n, MvPolynomial σ (R n)) (hfg : ∀ v, f.1 (g.1 v) = v) (j : ℕ) :
    ∃ Ψ : ((𝒳.cy P 𝒜 ℬ N).cone c).L U j →ₗ[∀ n, MvPolynomial σ (R n)] ((𝒳.cy P 𝒜 ℬ M).cone c).L U j, Function.Injective Ψ := by
  let θ : List (∀ n, MvPolynomial σ (R n)) := []
  have hM := hMaps A Γ 𝒢 σ Y U R 𝒳 P 𝒜 ℬ
  have hL := hLaw (fun n => MvPolynomial σ (R n)) U
  obtain ⟨φ, hφ⟩ := hM.2.1 M N f
  obtain ⟨ψ, hψ⟩ := hM.2.1 N M g
  let Φ := KoszulConeHom.kosHom ((φ.cy (𝒜 := 𝒜) (ℬ := ℬ) (fun _ a => a) fun _ _ a => a).cone c) θ
  let Ψ := KoszulConeHom.kosHom ((ψ.cy (𝒜 := 𝒜) (ℬ := ℬ) (fun _ a => a) fun _ _ a => a).cone c) θ
  let Ι := KoszulConeHom.kosHom ((((𝒳.tw P N).idH).cy (𝒜 := 𝒜) (ℬ := ℬ) (fun _ a => a) fun _ _ a => a).cone c) θ
  have hI : ∀ j x, Ι.lm U j x = x := by
    intro j x
    refine (hL.2.1 _ Ι 1 (fun i => ⟨le_refl i, Eventually.of_forall fun n j v => ?_⟩) j x).trans (one_smul _ x)
    rw [Pi.one_apply, one_smul]
    refine (InductionCochainFunctoriality.cohomologyMap_eq_self _ j (fun w => KoszulConeHom.kos_id _ (CofinalKilling.bX_apply_of_eq_id 𝒜 ℬ (𝟙 _) (c n) (fun _ => rfl)) θ j w) v).trans ?_
    exact (InductionCochainFunctoriality.cohomologyMap_eq_self _ j (fun w => (((((𝒳.tw P N).cy 𝒜 ℬ).cone c).kos θ)).tr_id n i j w) v).symm
  have hc : ∀ j x, Φ.lm U j (Ψ.lm U j x) = Ι.lm U j x := by
    refine hL.1 _ _ _ Ψ Φ Ι (fun i => ⟨max (ψ.σ (φ.σ i)) i, le_max_left _ _, le_max_right _ _,
      Eventually.of_forall fun n j v => ?_⟩)
    simp only [cohomologyMap_comp₅]
    refine cohomologyMap_congr₃ _ _ j (fun w => ?_) v
    have key : ∀ w, (KoszulConeHom.kosMap (T := ((𝒳.tw P M).cy 𝒜 ℬ).cone c) (T' := ((𝒳.tw P N).cy 𝒜 ℬ).cone c)
          (CofinalKilling.bX 𝒜 ℬ (φ.f n i) (c n)) θ).f j
        ((KoszulConeHom.kosMap (T := ((𝒳.tw P N).cy 𝒜 ℬ).cone c) (T' := ((𝒳.tw P M).cy 𝒜 ℬ).cone c)
          (CofinalKilling.bX 𝒜 ℬ (ψ.f n (φ.σ i)) (c n)) θ).f j
          ((KoszulConeHom.kosMap (T := ((𝒳.tw P N).cy 𝒜 ℬ).cone c) (T' := ((𝒳.tw P N).cy 𝒜 ℬ).cone c)
            ((((𝒳.tw P N).cy 𝒜 ℬ).cone c).tr n (le_max_left (ψ.σ (φ.σ i)) i)) θ).f j w)) =
        (KoszulConeHom.kosMap (T := ((𝒳.tw P N).cy 𝒜 ℬ).cone c) (T' := ((𝒳.tw P N).cy 𝒜 ℬ).cone c)
          (CofinalKilling.bX 𝒜 ℬ (𝟙 ((𝒳.tw P N).N n i)) (c n)) θ).f j
          ((KoszulConeHom.kosMap (T := ((𝒳.tw P N).cy 𝒜 ℬ).cone c) (T' := ((𝒳.tw P N).cy 𝒜 ℬ).cone c)
            ((((𝒳.tw P N).cy 𝒜 ℬ).cone c).tr n (le_max_right (ψ.σ (φ.σ i)) i)) θ).f j w) := by
      intro w
      rw [KoszulConeHom.kos_comp (T := ((𝒳.tw P N).cy 𝒜 ℬ).cone c) (T' := ((𝒳.tw P N).cy 𝒜 ℬ).cone c)
          (T'' := ((𝒳.tw P M).cy 𝒜 ℬ).cone c)
          ((((𝒳.tw P N).cy 𝒜 ℬ).cone c).tr n (le_max_left (ψ.σ (φ.σ i)) i)) (CofinalKilling.bX 𝒜 ℬ (ψ.f n (φ.σ i)) (c n))
          (CofinalKilling.bX 𝒜 ℬ ((𝒳.tw P N).tr n (le_max_left (ψ.σ (φ.σ i)) i) ≫ ψ.f n (φ.σ i)) (c n))
          (CofinalKilling.bX_apply_bX_of_comp 𝒜 ℬ ((𝒳.tw P N).tr n (le_max_left (ψ.σ (φ.σ i)) i)) (ψ.f n (φ.σ i)) _ (c n) (fun _ => rfl)),
        KoszulConeHom.kos_comp (T := ((𝒳.tw P N).cy 𝒜 ℬ).cone c) (T' := ((𝒳.tw P M).cy 𝒜 ℬ).cone c)
          (T'' := ((𝒳.tw P N).cy 𝒜 ℬ).cone c)
          (CofinalKilling.bX 𝒜 ℬ ((𝒳.tw P N).tr n (le_max_left (ψ.σ (φ.σ i)) i) ≫ ψ.f n (φ.σ i)) (c n))
          (CofinalKilling.bX 𝒜 ℬ (φ.f n i) (c n)) (CofinalKilling.bX 𝒜 ℬ ((𝒳.tw P N).tr n (le_max_right (ψ.σ (φ.σ i)) i)) (c n))
          (CofinalKilling.bX_apply_bX_of_comp 𝒜 ℬ _ _ _ (c n) (fun w => CofinalKilling.rep_key 𝒳 P f g hfg φ ψ hφ hψ n i _ _ _ w)),
        KoszulConeHom.kos_comp (T := ((𝒳.tw P N).cy 𝒜 ℬ).cone c) (T' := ((𝒳.tw P N).cy 𝒜 ℬ).cone c)
          (T'' := ((𝒳.tw P N).cy 𝒜 ℬ).cone c)
          ((((𝒳.tw P N).cy 𝒜 ℬ).cone c).tr n (le_max_right (ψ.σ (φ.σ i)) i)) (CofinalKilling.bX 𝒜 ℬ (𝟙 ((𝒳.tw P N).N n i)) (c n))
          (CofinalKilling.bX 𝒜 ℬ ((𝒳.tw P N).tr n (le_max_right (ψ.σ (φ.σ i)) i)) (c n))
          (CofinalKilling.bX_apply_bX_of_comp 𝒜 ℬ _ _ _ (c n) (fun _ => rfl))]
    have e₁ := KoszulConeHom.tr_kos (((𝒳.tw P N).cy 𝒜 ℬ).cone c) n (le_max_left (ψ.σ (φ.σ i)) i) θ j w
    have e₂ := KoszulConeHom.tr_kos (((𝒳.tw P N).cy 𝒜 ℬ).cone c) n (le_max_right (ψ.σ (φ.σ i)) i) θ j w
    exact (congrArg (fun z => (Φ.f n i).f j ((Ψ.f n (φ.σ i)).f j z)) e₁).trans
      ((key w).trans (congrArg (fun z => (Ι.f n i).f j z) e₂).symm)
  exact ⟨Ψ.lm U j, Function.LeftInverse.injective (g := Φ.lm U j) fun x => (hc j x).trans (hI j x)⟩

section
variable {A A' Δ : Type} [CommRing A] [CommRing A'] [Monoid Δ]
def ResX (f : A →+* A') (M : ProfiniteCoefficientModule A' Δ) : Type := M.X
instance (f : A →+* A') (M : ProfiniteCoefficientModule A' Δ) : AddCommGroup (ResX f M) := inferInstanceAs (AddCommGroup M.X)
instance (f : A →+* A') (M : ProfiniteCoefficientModule A' Δ) : Module A (ResX f M) := Module.compHom M.X f
def resSub (f : A →+* A') (M : ProfiniteCoefficientModule A' Δ) (S : Submodule A' M.X) : Submodule A (ResX f M) where
  carrier := S.carrier
  add_mem' := S.add_mem
  zero_mem' := S.zero_mem
  smul_mem' c x hx := S.smul_mem (f c) hx
def restrictScalarsFiltered (f : A →+* A') (M : ProfiniteCoefficientModule A' Δ) : ProfiniteCoefficientModule A Δ where
  X := ResX f M
  act :=
    { toFun := fun δ => { toFun := M.act δ, map_add' := map_add _, map_smul' := fun c v => (M.act δ).map_smul (f c) v }
      map_one' := LinearMap.ext fun v => LinearMap.congr_fun (map_one M.act) v
      map_mul' := fun x y => LinearMap.ext fun v => LinearMap.congr_fun (map_mul M.act x y) v }
  F i := resSub f M (M.F i)
  anti i j h := fun v hv => M.anti h hv
  stab i δ v hv := M.stab i δ v hv
  fin i := by
    haveI := M.fin i
    refine Finite.of_surjective (fun y : M.X ⧸ M.F i => (Quotient.liftOn' y (fun v : M.X => (Submodule.Quotient.mk v : ResX f M ⧸ resSub f M (M.F i)))
      fun a b h => (Submodule.Quotient.eq _).2 ((Submodule.quotientRel_def _).1 h))) fun y => ?_
    induction y using Submodule.Quotient.induction_on with
    | H v => exact ⟨Submodule.Quotient.mk v, rfl⟩
end
end PointExtensionRetraction
end Classicality
end
end
section

open ChangeOfWeight IsLocalRing
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace MonomialCoefficientMap
abbrev AllMonomials (Mo : Type) : Set Mo := Set.univ
variable {O O' Δ Mo B₀ B₀' : Type} [CommRing O] [IsLocalRing O] [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Monoid Δ]
  [CommRing B₀] [CommRing B₀'] {ϖ : B₀} {ϖ' : B₀'} {deg : Mo → ℕ} {C C' : ℕ}
def IsMonoWithCoords (𝔞 : MonoidActionMatrices B₀ Δ Mo ϖ deg C) (f : B₀ →+* O) (M : ProfiniteCoefficientModule O Δ) (e : M.X ≃ₗ[O] (AllMonomials Mo → O)) : Prop :=
  (∀ i μ, μ ∈ M.F i ↔ ∀ j : (Set.univ : Set Mo), e μ j ∈ maximalIdeal O ^ ((i - deg j) / C)) ∧
    ∀ δ μ (j : (Set.univ : Set Mo)) (r : ℕ) (T : Finset (Set.univ : Set Mo)), (∀ l : (Set.univ : Set Mo), deg l ≤ deg j + C * r → l ∈ T) →
      f ϖ ^ r ∣ e (M.act δ μ) j - ∑ l ∈ T, f (𝔞.a δ j l) * e μ l
def coefficientMap₃ {M : ProfiniteCoefficientModule O Δ} {M' : ProfiniteCoefficientModule O' Δ} (e : M.X ≃ₗ[O] (AllMonomials Mo → O)) (e' : M'.X ≃ₗ[O'] (AllMonomials Mo → O'))
    (φ : O →+ O') : M.X →+ M'.X where
  toFun v := e'.symm fun j => φ (e v j)
  map_zero' := by
    rw [map_zero]
    exact (congrArg e'.symm (funext fun j => map_zero φ)).trans (map_zero _)
  map_add' v w := by
    rw [← map_add, map_add e]
    exact congrArg e'.symm (funext fun j => map_add φ _ _)
theorem coefficientMap_coord_apply {M : ProfiniteCoefficientModule O Δ} {M' : ProfiniteCoefficientModule O' Δ} (e : M.X ≃ₗ[O] (AllMonomials Mo → O))
    (e' : M'.X ≃ₗ[O'] (AllMonomials Mo → O')) (φ : O →+ O') (v : M.X) (j) : e' (coefficientMap₃ e e' φ v) j = φ (e v j) :=
  congrFun (e'.apply_symm_apply _) j
variable {𝔞 : MonoidActionMatrices B₀ Δ Mo ϖ deg C} {𝔞' : MonoidActionMatrices B₀' Δ Mo ϖ' deg C'} {f : B₀ →+* O} {f' : B₀' →+* O'} {M : ProfiniteCoefficientModule O Δ} {M' : ProfiniteCoefficientModule O' Δ}
  {e : M.X ≃ₗ[O] (AllMonomials Mo → O)} {e' : M'.X ≃ₗ[O'] (AllMonomials Mo → O')}
theorem coefficientMap_act (h : IsMonoWithCoords 𝔞 f M e) (h' : IsMonoWithCoords 𝔞' f' M' e') (φ : O →+ O') (hϖ : f' ϖ' ∈ maximalIdeal O')
    (hφ : ∀ δ j l x, φ (f (𝔞.a δ j l) * x) = f' (𝔞'.a δ j l) * φ x) (hc : ∀ r, ∃ r', ∀ x, f ϖ ^ r' ∣ x → f' ϖ' ^ r ∣ φ x)
    (δ : Δ) (v : M.X) : coefficientMap₃ e e' φ (M.act δ v) = M'.act δ (coefficientMap₃ e e' φ v) := by
  apply e'.injective
  funext j
  rw [coefficientMap_coord_apply]
  refine sub_eq_zero.1 (MonomialModuleTwist.sep_zero (f' ϖ') hϖ _ fun r => ?_)
  obtain ⟨r', hr'⟩ := hc r
  let T : Finset (Set.univ : Set Mo) := (𝔞.fin (deg j + C * r' + C' * r)).toFinset.subtype (· ∈ Set.univ)
  have hT : ∀ l : (Set.univ : Set Mo), deg l ≤ deg j + C * r' + C' * r → l ∈ T := fun l hl => by
    simp only [T, Finset.mem_subtype, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    exact hl
  have d1 := hr' _ (h.2 δ v j r' T fun l hl => hT l (by omega))
  have d2 := h'.2 δ (coefficientMap₃ e e' φ v) j r T fun l hl => hT l (by omega)
  simp only [coefficientMap_coord_apply] at d2
  rw [map_sub, map_sum] at d1
  simp only [hφ] at d1
  have := dvd_sub d1 d2
  rwa [sub_sub_sub_cancel_right] at this
theorem coefficientMap_filtration_continuous (h : IsMonoWithCoords 𝔞 f M e) (h' : IsMonoWithCoords 𝔞' f' M' e') (φ : O →+ O')
    (hc : ∀ r, ∃ r', ∀ x ∈ maximalIdeal O ^ r', φ x ∈ maximalIdeal O' ^ r) (i : ℕ) : ∃ k, ∀ v ∈ M.F k, coefficientMap₃ e e' φ v ∈ M'.F i := by
  obtain ⟨r', hr'⟩ := hc i
  refine ⟨i + r' * C, fun v hv => (h'.1 i _).2 fun j => ?_⟩
  rw [coefficientMap_coord_apply]
  by_cases hj : i ≤ deg j
  · rw [Nat.sub_eq_zero_of_le hj, Nat.zero_div, pow_zero, Ideal.one_eq_top]
    trivial
  · have h1 : r' ≤ (i + r' * C - deg j) / C := (Nat.le_div_iff_mul_le 𝔞.pos).2 (by omega)
    have h2 : (i - deg j) / C' ≤ i := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    exact Ideal.pow_le_pow_right h2 (hr' _ (Ideal.pow_le_pow_right h1 ((h.1 _ v).1 hv j)))
end MonomialCoefficientMap
end Classicality
end
end
section

open ChangeOfWeight Filter MvPolynomial IsDedekindDomain NumberField IsLocalRing
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace RetractionAutomorphism
open PointExtensionRetraction MonomialCoefficientMap CoefficientChangeSpanning
section
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ} {ℋ : Type} [Group ℋ]
  {𝒬 : GlobalLevelData Λ m ℋ} {A A' : Type} [CommRing A] [CommRing A'] {J : Ideal A} {J' : Ideal A'}
  {Γ Z : Type} [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] {η : Fin q → A} {η' : Fin q → A'}
theorem mapP_al_eq_al_map {f : A →+* A'} {ρ : ∀ n, 𝒬.WeylInvariantLevelRing J n →+* 𝒬.WeylInvariantLevelRing J' n} (h : 𝒬.IsCoeffBaseChange J J' f ρ) (Pk : CochainPackage 𝒬 J Γ Z η (cStd A q m))
    (Pk' : CochainPackage 𝒬 J' Γ Z η' (cStd A' q m)) (σ : Type) (a : A) : piMvPolynomialMap σ ρ (Pk.𝒟.al σ a) = Pk'.𝒟.al σ (f a) := funext fun n => by
  show MvPolynomial.map (ρ n) (C (Pk.𝒟.s n a)) = C (Pk'.𝒟.s n (f a))
  rw [map_C, bc_s h n _ (cochainPackage_val_s Pk n) _ (cochainPackage_val_s Pk' n)]
theorem map_th {f : A →+* A'} {ρ : ∀ n, 𝒬.WeylInvariantLevelRing J n →+* 𝒬.WeylInvariantLevelRing J' n} (h : 𝒬.IsCoeffBaseChange J J' f ρ) (Pk : CochainPackage 𝒬 J Γ Z η (cStd A q m))
    (Pk' : CochainPackage 𝒬 J' Γ Z η' (cStd A' q m)) {σ : Type} (a : σ) (u : A) : piMvPolynomialMap σ ρ (Pk.𝒟.th a u) = Pk'.𝒟.th a (f u) := by
  unfold PrimeToPFunctor.th
  rw [map_sub, mapP_al_eq_al_map h Pk Pk']
  congr 1
  funext n
  exact map_X _ a
theorem exists_baseChange_cone_limit_equiv (hBC : T.BaseCh) (Pk : CochainPackage 𝒬 J Γ Z η (cStd A q m)) (Pk' : CochainPackage 𝒬 J' Γ Z η' (cStd A' q m)) (f : A →+* A')
    (hη : ∀ i, f (η i) = η' i) (hJ : J ≤ J'.comap f) : ∃ ρ, 𝒬.IsCoeffBaseChange J J' f ρ ∧
    ∀ {𝒢 σ Y : Type} [Group 𝒢] [MulAction Γ Y] (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (M : ProfiniteCoefficientModule A P.Δ) (M' : ProfiniteCoefficientModule A' P.Δ) (e : M.X ≃+ M'.X)
      (a : σ) (u : A) (u' : A') j, f u = u' → IsTopologicallyNilpotentOn J' M' → (∀ x v, e (x • v) = f x • e v) → (∀ δ v, e (M.act δ v) = M'.act δ (e v)) →
      (∀ i v, v ∈ M.F i ↔ e v ∈ M'.F i) →
      ∃ ε : ((Pk.𝒟.cy P 𝒜 ℬ M).cone (Pk.𝒟.th a u)).L U j ≃+ ((Pk'.𝒟.cy P 𝒜 ℬ M').cone (Pk'.𝒟.th a u')).L U j,
        ∀ b x, ε (b • x) = piMvPolynomialMap σ ρ b • ε x := by
  obtain ⟨Q, hQ⟩ := recast (η' := η) (c' := cStd ℤ q m) Pk rfl (p_std η)
  obtain ⟨Q', hQ'⟩ := recast (η' := f.toIntAlgHom ∘ η) (c' := cStd ℤ q m) Pk' (funext hη) (p_std η')
  obtain ⟨ρ, hρ, -, H⟩ := hBC ℤ A Γ F ℋ Z l q m q U Λ 𝒬 J η _ Q A' J' f.toIntAlgHom Q' hJ
  refine ⟨ρ, hρ, ?_⟩
  intro 𝒢 σ Y _ _ P 𝒜 ℬ M M' e a u u' j hu hN h1 h2 h3
  have K := (H 𝒢 σ Y P 𝒜 ℬ M M' e [Pk.𝒟.th a u] j hN h1 h2 h3).2
  rw [hQ, hQ', List.map_singleton, map_th (f := f) hρ Pk Pk', hu] at K
  exact K
end
section
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
theorem mem_maximalIdeal_pow_iff_pow_dvd (h : Irreducible ϖ) (k : ℕ) (x : O) : x ∈ maximalIdeal O ^ k ↔ ϖ ^ k ∣ x := by
  rw [h.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
theorem dvd_aut (h : Irreducible ϖ) (σ : O ≃+* O) (k : ℕ) (x : O) (hx : ϖ ^ k ∣ x) : ϖ ^ k ∣ σ x := by
  have h1 : ϖ ∣ σ ϖ := (IsDiscreteValuationRing.associated_of_irreducible O h ((MulEquiv.irreducible_iff σ.toMulEquiv).2 h)).dvd
  exact (pow_dvd_pow_of_dvd h1 k).trans (by rw [← map_pow]; exact map_dvd σ hx)
end
section
variable {O O' Δ Mo : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
  [Monoid Δ] {ϖ : O} {ϖ' : O'} {deg : Mo → ℕ} {c c' : ℕ} {𝔟 : MonoidActionMatrices (PowerSeries O) Δ Mo (PowerSeries.C ϖ) deg c}
  {𝔟' : MonoidActionMatrices (PowerSeries O') Δ Mo (PowerSeries.C ϖ') deg c'} {M : ProfiniteCoefficientModule O Δ} {M' : ProfiniteCoefficientModule O' Δ}
theorem cmap_equivariant_and_continuous (h : Irreducible ϖ) (h' : Irreducible ϖ') {e e'} (hM : IsMonoWithCoords 𝔟 PowerSeries.constantCoeff M e)
    (hM' : IsMonoWithCoords 𝔟' PowerSeries.constantCoeff M' e') (φ : O →+ O')
    (hφ : ∀ δ j l x, φ (PowerSeries.constantCoeff (𝔟.a δ j l) * x) = PowerSeries.constantCoeff (𝔟'.a δ j l) * φ x)
    (hc : ∀ r, ∃ r', ∀ x, ϖ ^ r' ∣ x → ϖ' ^ r ∣ φ x) : (∀ δ v, coefficientMap₃ e e' φ (M.act δ v) = M'.act δ (coefficientMap₃ e e' φ v)) ∧
      ∀ i, ∃ k, ∀ v ∈ M.F k, coefficientMap₃ e e' φ v ∈ M'.F i :=
  ⟨coefficientMap_act hM hM' φ (by rw [PowerSeries.constantCoeff_C]; exact h'.not_isUnit) hφ
      (by simpa only [PowerSeries.constantCoeff_C] using hc),
    coefficientMap_filtration_continuous hM hM' φ (by simpa only [mem_maximalIdeal_pow_iff_pow_dvd h, mem_maximalIdeal_pow_iff_pow_dvd h'] using hc)⟩
theorem exists_retraction_of_restrictScalars (h : Irreducible ϖ) (h' : Irreducible ϖ') (hM : IsMono 𝔟 PowerSeries.constantCoeff Set.univ M)
    (hM' : IsMono 𝔟' PowerSeries.constantCoeff Set.univ M') (f : O →+* O') (r : O' →+ O) (hr : ∀ o x, r (f o * x) = o * r x) (hr1 : r 1 = 1)
    (hm : ∀ δ j l, PowerSeries.constantCoeff (𝔟'.a δ j l) = f (PowerSeries.constantCoeff (𝔟.a δ j l)))
    (up : ∀ k x, ϖ ^ k ∣ x → ϖ' ^ k ∣ f x) (down : ∀ k, ∃ k', ∀ x, ϖ' ^ k' ∣ x → ϖ ^ k ∣ r x) :
    ∃ (φ : ProfiniteCoefficientModule.Hom (restrictScalarsFiltered f M') M) (ψ : ProfiniteCoefficientModule.Hom M (restrictScalarsFiltered f M')), ∀ v, φ.1 (ψ.1 v) = v := by
  obtain ⟨e, he⟩ := hM
  obtain ⟨e', he'⟩ := hM'
  have a := cmap_equivariant_and_continuous h h' he he' f.toAddMonoidHom (fun δ j l x => by rw [hm]; exact map_mul f _ _) fun k => ⟨k, up k⟩
  have b := cmap_equivariant_and_continuous h' h he' he r (fun δ j l x => by rw [hm, hr]) down
  let ψ : M.X →ₗ[O] ResX f M' :=
    { toFun := coefficientMap₃ e e' f.toAddMonoidHom, map_add' := map_add _
      map_smul' := fun o v => e'.injective (funext fun j => by
        show e' (coefficientMap₃ e e' f.toAddMonoidHom (o • v)) j = e' (f o • coefficientMap₃ e e' f.toAddMonoidHom v) j
        rw [coefficientMap_coord_apply, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, coefficientMap_coord_apply]
        exact map_mul f _ _) }
  let φ : ResX f M' →ₗ[O] M.X :=
    { toFun := coefficientMap₃ e' e r, map_add' := map_add _
      map_smul' := fun o (v : M'.X) => e.injective (funext fun j => by
        show e (coefficientMap₃ e' e r (f o • v)) j = e (o • coefficientMap₃ e' e r v) j
        rw [coefficientMap_coord_apply, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, coefficientMap_coord_apply]
        exact hr _ _) }
  refine ⟨⟨φ, b⟩, ⟨ψ, a⟩, fun v => e.injective (funext fun j => ?_)⟩
  show e (coefficientMap₃ e' e r (coefficientMap₃ e e' f.toAddMonoidHom v)) j = _
  rw [coefficientMap_coord_apply, coefficientMap_coord_apply]
  have := hr (e v j) 1
  rwa [mul_one, hr1, mul_one] at this
theorem exists_semilinear_addEquiv_of_fixes_matrices (h : Irreducible ϖ) (hM : IsMono 𝔟 PowerSeries.constantCoeff Set.univ M) (σ : O ≃+* O)
    (hm : ∀ δ j l, σ (PowerSeries.constantCoeff (𝔟.a δ j l)) = PowerSeries.constantCoeff (𝔟.a δ j l)) :
    ∃ ε : M.X ≃+ M.X, (∀ x v, ε (x • v) = σ x • ε v) ∧ (∀ δ v, ε (M.act δ v) = M.act δ (ε v)) ∧ ∀ i v, v ∈ M.F i ↔ ε v ∈ M.F i := by
  obtain ⟨e, he⟩ := hM
  have a := cmap_equivariant_and_continuous h h he he (σ : O →+* O).toAddMonoidHom (fun δ j l x => (map_mul σ _ _).trans (by rw [hm]; rfl))
    fun k => ⟨k, dvd_aut h σ k⟩
  let ε : M.X ≃+ M.X :=
    { toFun := coefficientMap₃ e e (σ : O →+* O).toAddMonoidHom, invFun := coefficientMap₃ e e (σ.symm : O →+* O).toAddMonoidHom, map_add' := map_add _
      left_inv := fun v => e.injective (funext fun j => by rw [coefficientMap_coord_apply, coefficientMap_coord_apply]; exact σ.symm_apply_apply _)
      right_inv := fun v => e.injective (funext fun j => by rw [coefficientMap_coord_apply, coefficientMap_coord_apply]; exact σ.apply_symm_apply _) }
  have hε : ∀ v j, e (ε v) j = σ (e v j) := fun v j => coefficientMap_coord_apply e e _ v j
  refine ⟨ε, fun x v => e.injective (funext fun j => ?_), a.1, fun i v => ?_⟩
  · rw [hε, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, hε]
    exact map_mul σ _ _
  · rw [he.1, he.1]
    refine forall_congr' fun j => ?_
    rw [hε, mem_maximalIdeal_pow_iff_pow_dvd h, mem_maximalIdeal_pow_iff_pow_dvd h]
    exact ⟨dvd_aut h σ _ _, fun hx => by simpa using dvd_aut h σ.symm _ _ hx⟩
end
end RetractionAutomorphism
end Classicality
end
end
section

open ChangeOfWeight Filter MvPolynomial IsDedekindDomain NumberField IsLocalRing
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace PolynomialMapComposition
open PointExtensionRetraction MonomialCoefficientMap CoefficientChangeSpanning RetractionAutomorphism
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ} {ℋ : Type} [Group ℋ]
  {𝒬 : GlobalLevelData Λ m ℋ} {O O' : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing O'] [IsDomain O']
  [IsDiscreteValuationRing O'] {ϖ : O} {ϖ' : O'} {Γ Z : Type} [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] {η : Fin q → O} {η' : Fin q → O'}
theorem mapP_comp (σ : Type) {R R' R'' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)] [∀ n, CommRing (R'' n)]
    (ρ : ∀ n, R n →+* R' n) (ρ' : ∀ n, R' n →+* R'' n) (b) : piMvPolynomialMap σ ρ' (piMvPolynomialMap σ ρ b) = piMvPolynomialMap σ (fun n => (ρ' n).comp (ρ n)) b :=
  funext fun n => MvPolynomial.map_map _ _ _
theorem core (hBC : T.BaseCh) (hLaw : T.TwLaw) (hMaps : T.TwMaps) (h : Irreducible ϖ) (h' : Irreducible ϖ')
    (Pk : CochainPackage 𝒬 (Ideal.span {ϖ}) Γ Z η (cStd O q m)) (Pk' : CochainPackage 𝒬 (Ideal.span {ϖ'}) Γ Z η' (cStd O' q m)) (f : O →+* O')
    (hη : ∀ i, f (η i) = η' i) {d : ℕ} {e : Fin d → O'} (he : Spn f e) (r : O' →+ O) (hr : ∀ o x, r (f o * x) = o * r x) (hr1 : r 1 = 1)
    (up : ∀ k x, ϖ ^ k ∣ x → ϖ' ^ k ∣ f x) (down : ∀ k, ∃ k', ∀ x, ϖ' ^ k' ∣ x → ϖ ^ k ∣ r x)
    {K : Type} [Field K] [IsAlgClosed K] (ι : O' →+* K)
    (hG : ∀ s : O' →+* K, (∀ o, s (f o) = ι (f o)) → ∃ τ : O' ≃+* O', (∀ x, s (τ x) = ι x) ∧ ∀ o, τ (f o) = f o)
    {𝒢 σ Y Mo : Type} [Group 𝒢] [MulAction Γ Y] (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) {deg : Mo → ℕ} {c c' : ℕ}
    {𝔟 : MonoidActionMatrices (PowerSeries O) P.Δ Mo (PowerSeries.C ϖ) deg c} {𝔟' : MonoidActionMatrices (PowerSeries O') P.Δ Mo (PowerSeries.C ϖ') deg c'}
    {M : ProfiniteCoefficientModule O P.Δ} {M' : ProfiniteCoefficientModule O' P.Δ} (hM : IsMono 𝔟 PowerSeries.constantCoeff Set.univ M)
    (hM' : IsMono 𝔟' PowerSeries.constantCoeff Set.univ M') (hN : IsTopologicallyNilpotentOn (Ideal.span {ϖ'}) M')
    (hm : ∀ δ j l, PowerSeries.constantCoeff (𝔟'.a δ j l) = f (PowerSeries.constantCoeff (𝔟.a δ j l)))
    (ζ : (∀ n, MvPolynomial σ (𝒬.WeylInvariantLevelRing (Ideal.span {ϖ}) n)) →+* K) (hc : ∀ o, ζ (Pk.𝒟.al σ o) = ι (f o)) (a : σ) (u : O) (u' : O')
    (hu : f u = u') (j : ℕ) (hz : ¬ ZeroAt (RingHom.ker ζ) (((Pk.𝒟.cy P 𝒜 ℬ M).cone (Pk.𝒟.th a u)).L U j)) :
    ∃ (ρ : _) (ζ' : (∀ n, MvPolynomial σ (𝒬.WeylInvariantLevelRing (Ideal.span {ϖ'}) n)) →+* K), 𝒬.IsCoeffBaseChange (Ideal.span {ϖ}) (Ideal.span {ϖ'}) f ρ ∧
      (∀ b, ζ' (piMvPolynomialMap σ ρ b) = ζ b) ∧ (∀ o, ζ' (Pk'.𝒟.al σ o) = ι o) ∧
      (∀ y, ∃ x : Fin d → _, ζ' y = ∑ k, ι (e k) * ζ (x k)) ∧
      ¬ ZeroAt (RingHom.ker ζ') (((Pk'.𝒟.cy P 𝒜 ℬ M').cone (Pk'.𝒟.th a u')).L U j) := by
  have hJ : Ideal.span {ϖ} ≤ (Ideal.span {ϖ'}).comap f := fun x hx => by
    have := up 1 x (by rw [pow_one]; exact Ideal.mem_span_singleton.1 hx)
    rw [pow_one] at this
    exact Ideal.mem_span_singleton.2 this
  obtain ⟨ρ, hρ, H⟩ := exists_baseChange_cone_limit_equiv hBC Pk Pk' f hη hJ
  obtain ⟨φ, ψ, hφψ⟩ := exists_retraction_of_restrictScalars h h' hM hM' f r hr hr1 hm up down
  obtain ⟨Ψ, hΨ⟩ := retr hLaw hMaps Pk.𝒟 P 𝒜 ℬ (restrictScalarsFiltered f M') M φ ψ (Pk.𝒟.th a u) hφψ j
  obtain ⟨ε, hε⟩ := H P 𝒜 ℬ (restrictScalarsFiltered f M') M' (AddEquiv.refl M'.X) a u u' j hu hN (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => Iff.rfl
  have hS : Spn (piMvPolynomialMap σ ρ) fun k => Pk'.𝒟.al σ (e k) :=
    spanning_mapP σ ρ (fun n k => Pk'.𝒟.s n (e k)) fun n => spn_baseChange_of_spn hJ hρ he n _ (cochainPackage_val_s Pk' n)
  obtain ⟨ζ₃, h3, hz3⟩ := ptExt (piMvPolynomialMap σ ρ) _ hS (ε.toAddMonoidHom.comp Ψ.toAddMonoidHom) (ε.injective.comp hΨ)
    (fun b x => (congrArg ε (Ψ.map_smul b x)).trans (hε b _)) ζ hz
  have h3' : ∀ b, ζ₃ (piMvPolynomialMap σ ρ b) = ζ b := fun b => RingHom.congr_fun h3 b
  obtain ⟨τ, hτ, hτf⟩ := hG (ζ₃.comp (Pk'.𝒟.al σ)) fun o => by
    rw [RingHom.comp_apply, ← mapP_al_eq_al_map hρ Pk Pk', h3', hc]
  have hJ' : Ideal.span {ϖ'} ≤ (Ideal.span {ϖ'}).comap (τ : O' →+* O') := fun x hx => by
    have := dvd_aut h' τ 1 x (by rw [pow_one]; exact Ideal.mem_span_singleton.1 hx)
    rw [pow_one] at this
    exact Ideal.mem_span_singleton.2 this
  obtain ⟨ρ', hρ', H'⟩ := exists_baseChange_cone_limit_equiv hBC Pk' Pk' (τ : O' →+* O') (fun i => by rw [← hη]; exact hτf _) hJ'
  obtain ⟨e₂, a1, a2, a3⟩ := exists_semilinear_addEquiv_of_fixes_matrices h' hM' τ fun δ j l => by rw [hm, hτf]
  obtain ⟨ε₂, hε₂⟩ := H' P 𝒜 ℬ M' M' e₂ a u' u' j (by rw [← hu]; exact hτf _) hN a1 a2 a3
  have hcomp : (fun n => (ρ' n).comp (ρ n)) = ρ := by
    have k := isCoeffBaseChange_comp hρ hρ'
    rw [show (τ : O' →+* O').comp f = f from RingHom.ext hτf] at k
    exact isCoeffBaseChange_unique k hρ
  have b1 : ∀ b, (ζ₃.comp (piMvPolynomialMap σ ρ')) (piMvPolynomialMap σ ρ b) = ζ b := fun b => by
    rw [RingHom.comp_apply, mapP_comp, hcomp, h3']
  have b2 : ∀ o, (ζ₃.comp (piMvPolynomialMap σ ρ')) (Pk'.𝒟.al σ o) = ι o := fun o => by
    rw [RingHom.comp_apply, mapP_al_eq_al_map hρ' Pk' Pk']
    exact hτ o
  refine ⟨ρ, ζ₃.comp (piMvPolynomialMap σ ρ'), hρ, b1, b2, fun y => ?_, fun hz' => hz3 fun x => ?_⟩
  · obtain ⟨x, rfl⟩ := hS y
    refine ⟨x, ?_⟩
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_mul, b1, b2]
  · obtain ⟨b, hb, hb0⟩ := hz' (ε₂.symm x)
    refine ⟨piMvPolynomialMap σ ρ' b, hb, ?_⟩
    rw [← ε₂.apply_symm_apply x, ← hε₂, hb0, map_zero]
end PolynomialMapComposition
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open NormFunctor (LvJ)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace UnitPointStatements
def ExtraPlacesInjectiveIndex : Prop := ∀ (l q : ℕ) [Fact l.Prime], T.ForallGLmLevelData l q fun {_} E L _ _ U _ Λ 𝒬 X J S ix =>
  ∃ (E0 : Cf l) (𝒬' : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (ix' : ∀ n, 𝒬'.I n → Pl L × ℕ × Bool) (X' : GLmLevelInput l E L Λ 𝒬') (eV : _) (eE : _),
    FiniteDimensional ℚ_[l] E0 ∧ X'.Ok J ∧ (∀ b, X'.ζ b ∈ OE E0) ∧ GeneralLinearGlobalData 𝒬' J ix' ∧
    (∀ n i, (ix' n i).1 ∉ S ∧ cP (ix' n i).1 ≠ (ix' n i).1) ∧ IsLevelInputExtension X X' ix ix' eV eE ∧
    (∀ n w k b, w ∉ S → cP w ≠ w → (∀ a, w ≠ Λ.w n a) → k ≤ Rank.r → ∃ i, ix' n i = (w, k, b)) ∧
    ∀ n, Function.Injective (ix' n)
def HeckeValuesMutuallyInverse : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) [IsDiscreteValuationRing (OE E)] (L : Fld) [NumberField L] [IsCMField L] (q : ℕ) (U : Ultrafilter ℕ)
  (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (X : GLmLevelInput l E L Λ 𝒬) (J : LvJ L Rank.r) (ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool)
  (w : ℕ → Pl L) (i i' : ∀ n, 𝒬.I n), X.Ok J → GeneralLinearGlobalData 𝒬 J ix → (∀ n, ix n (i n) = (w n, Rank.r, true)) →
  (∀ n, ix n (i' n) = (w n, Rank.r, false)) → X.vT i * X.vT i' = 1
def PointOverMoreOperators : Prop := ∀ (l q : ℕ) [Fact l.Prime], T.ForallGLmLevelData l q fun {_} E L _ _ U _ Λ 𝒬 X J S ix =>
  ∀ (𝒬' : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (ix' : ∀ n, 𝒬'.I n → Pl L × ℕ × Bool), GeneralLinearGlobalData 𝒬' J ix' → (∀ n, Function.Injective (ix' n)) →
    (∀ n i, (ix' n i).1 ∉ S ∧ cP (ix' n i).1 ≠ (ix' n i).1) → (∀ n i, ∃ j, ix' n j = ix n i) →
    ∃ (E0 : Cf l) (X' : GLmLevelInput l E L Λ 𝒬') (eV : _) (eE : _), FiniteDimensional ℚ_[l] E0 ∧ X'.Ok J ∧ (∀ b, X'.ζ b ∈ OE E0) ∧
      IsLevelInputExtension X X' ix ix' eV eE
end UnitPointStatements
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory NumberField
open CharactersWithLocalConditions (Fld)
open AdelicSymplecticBasics (Pl Fv)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (Level dbl localToAdelicGL GLa)
open IwahoriModel (Rank)
open NormFunctor (LvJ)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace GlobalOperatorUnits
open NonPolarizableAndCovers.HeckeSumVanishing NonPolarizableAndCovers.SphericalOperatorLevel

section pk
variable {L : Fld} [NumberField L] [IsCMField L] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {𝒬 : GlobalLevelData Λ m (GLa L m)} {J : LvJ L m} {ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool}
  {A : Type} [CommRing A] {J' : Ideal A} {Γ Z : Type} [Group Γ] [MulAction (GLa L m) Z] [MulAction Γ Z] {h : ℕ}
  {η : Fin h → A} {O : Type} [CommRing O] [Algebra O A] {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} (Pk : CochainPackage 𝒬 J' Γ Z η c)

theorem glob_unit {G : Type} [Group G] (w : Pl L) (j : GL (Fin m) (Fv L w) →* G) (K' : Subgroup G)
    (hj : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m), j k ∈ K') :
    dbl ℤ j (SymplecticTransfer.IntegralGLSubgroup w (Fin m)) (UnitaryTraceFormula.tk w m m)⁻¹ * dbl ℤ j (SymplecticTransfer.IntegralGLSubgroup w (Fin m)) (UnitaryTraceFormula.tk w m m) - 1 ∈
      (Level.triv ℤ K').ideal := by
  have hr := glob_rel w j K' hj (le_refl m)
  have hz := glob_zero w j K' hj true
  simp only [↓reduceIte] at hz
  rw [Nat.sub_self] at hr
  have := add_mem hr hz
  rwa [sub_add_sub_cancel] at this

theorem op_unit (hG : GeneralLinearGlobalData 𝒬 J ix) {n : ℕ} {i i' : 𝒬.I n} {w : Pl L} (h1 : ix n i = (w, m, true))
    (h2 : ix n i' = (w, m, false)) (X : ModuleCat.{0} A) (x : ((Pk.𝒞.F n).obj X).V) :
    𝒬.op J' n i • 𝒬.op J' n i' • x = x := by
  rw [← mul_smul, mul_comm, mul_smul]
  obtain ⟨o1, hl, hk⟩ := ops_at hG n i' h2
  obtain ⟨o2, -, -⟩ := ops_at hG n i h1
  simp only [Bool.false_eq_true, ↓reduceIte] at o1 o2
  apply Pk.hC.inj n X
  rw [e_op Pk n X i', hs_congr (e_inv Pk n X _) o1, e_op Pk n X i x, hs_congr (e_inv Pk n X x) o2,
    ← Module.End.mul_apply, ← map_mul, hs_congr (e_inv Pk n X x) (glob_unit w (localToAdelicGL w) _ hl), map_one]
  rfl
end pk
end GlobalOperatorUnits

theorem zUnit_holds : UnitPointStatements.HeckeValuesMutuallyInverse := by
  intro Rk l _ E _ L _ _ q U Λ 𝒬 X J ix w i i' hX hG h1 h2
  have hz := NonPolarizableAndCovers.SphericalOperatorRelation.zeta_C X hX (fun n => 𝒬.tW X.I n (MvPolynomial.X (i n)) * 𝒬.tW X.I n (MvPolynomial.X (i' n)) - 1)
    fun n Y v => by
      rw [map_sub, map_mul, map_one, sub_smul, mul_smul, one_smul, NonPolarizableAndCovers.SphericalOperatorRelation.val_eval_X_eq_op, NonPolarizableAndCovers.SphericalOperatorRelation.val_eval_X_eq_op,
        GlobalOperatorUnits.op_unit X.Pk hG (h1 n) (h2 n), sub_self]
  rw [NonPolarizableAndCovers.SphericalOperatorRelation.map_C_sub_one, sub_eq_zero] at hz
  rw [GLmLevelInput.vT, GLmLevelInput.vT, ← map_mul]
  convert hz using 2
  funext n
  simp only [Pi.mul_apply, map_mul]
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open NormFunctor (LvJ)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CoefficientSequence
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)}

def ccSeq (X : GLmLevelInput l E L Λ 𝒬) (ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool) (i : Fin q) (k : ℕ) : Ql l :=
  if k = 0 then 1 else
    if h : ∃ j : ∀ n, 𝒬.I n, ∀ n, ix n (j n) = (cP (Λ.w n i), k, true) then X.vT h.choose else 0

theorem ccSeq_eq (X : GLmLevelInput l E L Λ 𝒬) (ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool) (hi : ∀ n, Function.Injective (ix n))
    (i : Fin q) (k : ℕ) (j : ∀ n, 𝒬.I n) (hk : 0 < k) (hj : ∀ n, ix n (j n) = (cP (Λ.w n i), k, true)) :
    X.vT j = ccSeq X ix i k := by
  have h : ∃ j : ∀ n, 𝒬.I n, ∀ n, ix n (j n) = (cP (Λ.w n i), k, true) := ⟨j, hj⟩
  have hc : h.choose = j := funext fun n => hi n ((h.choose_spec n).trans (hj n).symm)
  rw [ccSeq, if_neg (Nat.pos_iff_ne_zero.mp hk), dif_pos h, hc]

theorem ccSeq_gt (X : GLmLevelInput l E L Λ 𝒬) (J : LvJ L Rank.r) (ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool) (hG : GeneralLinearGlobalData 𝒬 J ix)
    (i : Fin q) (k : ℕ) (hk : Rank.r < k) : ccSeq X ix i k = 0 := by
  have h : ¬ ∃ j : ∀ n, 𝒬.I n, ∀ n, ix n (j n) = (cP (Λ.w n i), k, true) := by
    rintro ⟨j, hj⟩
    have := (hG.ops 0 (j 0)).2.2.2.1
    rw [hj 0] at this
    exact absurd this (not_le.mpr hk)
  rw [ccSeq, if_neg (by omega), dif_neg h]

theorem ccSeq_mem (X : GLmLevelInput l E L Λ 𝒬) (ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool) (E0 : Cf l) (hv : ∀ b, X.ζ b ∈ OE E0)
    (i : Fin q) (k : ℕ) : ccSeq X ix i k ∈ OE E0 := by
  unfold ccSeq
  split_ifs with h1 h2
  · exact (OE E0).one_mem
  · exact hv _
  · exact (OE E0).zero_mem

end CoefficientSequence

namespace CoefficientSequence
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)}

theorem coefficientSequence_isUnitPolyCoeffSeq [IsDiscreteValuationRing (OE E)] (hu : UnitPointStatements.HeckeValuesMutuallyInverse) (X : GLmLevelInput l E L Λ 𝒬) (J : LvJ L Rank.r) (S : Finset (Pl L))
    (ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool) (E0 : Cf l) (hG : GeneralLinearGlobalData 𝒬 J ix) (hok : X.Ok J) (hi : ∀ n, Function.Injective (ix n))
    (hv : ∀ b, X.ζ b ∈ OE E0) (hr : 0 < Rank.r)
    (hall : ∀ n w k b, w ∉ S → cP w ≠ w → (∀ a, w ≠ Λ.w n a) → k ≤ Rank.r → ∃ i, ix n i = (w, k, b))
    (hS : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) (hΛ : ∀ n i, Λ.w n i ∉ S ∧ ∀ j, cP (Λ.w n i) ≠ Λ.w n j) (i : Fin q) :
    UnitPolynomialStatements.IsUnitPolyCoeffSeq E0 Rank.r (CoefficientSequence.ccSeq X ix i) := by
  refine ⟨by rw [CoefficientSequence.ccSeq, if_pos rfl], fun k hk => CoefficientSequence.ccSeq_gt X J ix hG i k hk,
    CoefficientSequence.ccSeq_mem X ix E0 hv i, ?_⟩
  have hw : ∀ n, cP (Λ.w n i) ∉ S ∧ cP (cP (Λ.w n i)) ≠ cP (Λ.w n i) ∧ ∀ a, cP (Λ.w n i) ≠ Λ.w n a := fun n =>
    ⟨fun h => (hΛ n i).1 (by simpa [UnitaryLift.conjPlace_conjPlace₆] using (hS _ h).2),
      by rw [UnitaryLift.conjPlace_conjPlace₆]; exact fun h => (hΛ n i).2 i h.symm, (hΛ n i).2⟩
  choose jp hjp using fun n => hall n _ Rank.r true (hw n).1 (hw n).2.1 (hw n).2.2 le_rfl
  choose jm hjm using fun n => hall n _ Rank.r false (hw n).1 (hw n).2.1 (hw n).2.2 le_rfl
  have e1 := CoefficientSequence.ccSeq_eq X ix hi i Rank.r jp hr hjp
  have hm := hu l E L q U Λ 𝒬 X J ix (fun n => cP (Λ.w n i)) jp jm hok hG hjp hjm
  have mp : X.vT jp ∈ OE E0 := hv _
  have mm : X.vT jm ∈ OE E0 := hv _
  refine ⟨⟨⟨X.vT jp, mp⟩, ⟨X.vT jm, mm⟩, Subtype.ext hm, Subtype.ext (by rw [mul_comm] at hm; exact hm)⟩, e1⟩

end CoefficientSequence

namespace CoefficientSequence
variable [Rank]

theorem idx_ex (hQ : T.AuxiliaryLevelDataExists) {l : ℕ} [Fact l.Prime] {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
    (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (J : LvJ L Rank.r) (S : Finset (Pl L))
    (ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool) (hG : GeneralLinearGlobalData 𝒬 J ix) (hJ : NormFunctor.IsHyperspecialOutsideLevel l J S)
    (hΛ : ∀ n i, Λ.w n i ∉ S ∧ ∀ j, cP (Λ.w n i) ≠ Λ.w n j) (hix : ∀ n i, (ix n i).1 ∉ S ∧ cP (ix n i).1 ≠ (ix n i).1) :
    ∃ (𝒬' : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (ix' : ∀ n, 𝒬'.I n → Pl L × ℕ × Bool), GeneralLinearGlobalData 𝒬' J ix' ∧
      (∀ n i, (ix' n i).1 ∉ S ∧ cP (ix' n i).1 ≠ (ix' n i).1) ∧
      (∀ n w k b, w ∉ S → cP w ≠ w → (∀ a, w ≠ Λ.w n a) → k ≤ Rank.r → ∃ i, ix' n i = (w, k, b)) ∧
      (∀ n, Function.Injective (ix' n)) ∧ ∀ n i, ∃ j, ix' n j = ix n i := by
  let Sn : ℕ → Finset (Pl L) := fun n => S ∪ Finset.univ.image (Λ.w n)
  have hSn : ∀ n, S ⊆ Sn n ∧ ∀ i, Λ.w n i ∈ Sn n := fun n =>
    ⟨Finset.subset_union_left, fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  obtain ⟨𝒬', e, hG'⟩ := (hQ.1 L Rank.r l q U Λ J S hJ (fun n => ⟨hG.inj n, fun i => (hΛ n i).1⟩)).1 Sn hSn
  have hall : ∀ n w k b, w ∉ S → cP w ≠ w → (∀ a, w ≠ Λ.w n a) → k ≤ Rank.r →
      ∃ i, ((e n i).1.1, (e n i).2.1.val, (e n i).2.2) = (w, k, b) := by
    intro n w k b h1 h2 h3 h4
    have hw : w ∉ Sn n := by
      simp only [Sn, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
      exact ⟨h1, fun a h => h3 a h.symm⟩
    refine ⟨(e n).symm (⟨w, hw, h2⟩, ⟨k, Nat.lt_succ_of_le h4⟩, b), ?_⟩
    simp
  refine ⟨𝒬', fun n i => ((e n i).1.1, (e n i).2.1.val, (e n i).2.2), hG', ?_, hall, ?_, ?_⟩
  · intro n i
    exact ⟨fun h => (e n i).1.2.1 (Finset.mem_union_left _ h), (e n i).1.2.2⟩
  · intro n i j h
    apply (e n).injective
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    exact Prod.ext (Subtype.ext h1) (Prod.ext (Fin.ext h2) h3)
  · intro n i
    obtain ⟨j, hj⟩ := hall n (ix n i).1 (ix n i).2.1 (ix n i).2.2 (hix n i).1 (hix n i).2 (hG.ops n i).2.2.1
      (hG.ops n i).2.2.2.1
    exact ⟨j, hj⟩

end CoefficientSequence

namespace CoefficientSequence

theorem extraPlacesInjectiveIndex_of (hQ : T.AuxiliaryLevelDataExists) (hP : UnitPointStatements.PointOverMoreOperators) : UnitPointStatements.ExtraPlacesInjectiveIndex := by
  intro l q _
  obtain ⟨n₀, h⟩ := hP l q
  refine ⟨n₀, ?_⟩
  intro _ E L _ _ U _ Λ 𝒬 X J S ix s1 s2 s3 s4 s5 s6 s7 s8
  obtain ⟨𝒬', ix', g1, g2, g3, g4, g5⟩ := CoefficientSequence.idx_ex hQ Λ 𝒬 J S ix s4 s5 s7 s8
  obtain ⟨E0, X', eV, eE, a1, a2, a3, a4⟩ := h E L U Λ 𝒬 X J S ix s1 s2 s3 s4 s5 s6 s7 s8 𝒬' ix' g1 g4 g2 g5
  exact ⟨E0, 𝒬', ix', X', eV, eE, a1, a2, a3, g1, g2, a4, g3, g4⟩

end CoefficientSequence
end Classicality
end
end
