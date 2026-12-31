import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.Statements
import Gln.Reciprocity.RegularWeight.Valuations.Determinants.DeterminantValuation
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.Defs
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HodgeBundleFrames
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
section
noncomputable section
namespace UnitaryVanishing.FiniteAlgebraLocalPoints
open IsLocalRing
variable {κ : Type} [Field κ] {B : Type} [CommRing B] [Algebra κ B]
theorem desc {L V : Type} [AddCommGroup L] [Module κ L] [AddCommGroup V] [Module κ V] (π : B →ₗ[κ] L)
    (hπ : Function.Surjective π) (f : B →ₗ[κ] V) (h : ∀ a, π a = 0 → f a = 0) :
    ∃ g : L →ₗ[κ] V, ∀ b, g (π b) = f b := by
  have hle : LinearMap.ker π ≤ LinearMap.ker f := fun a ha => h a ha
  refine ⟨(LinearMap.ker π).liftQ f hle ∘ₗ (π.quotKerEquivOfSurjective hπ).symm.toLinearMap, fun b => ?_⟩
  have : (π.quotKerEquivOfSurjective hπ).symm (π b) = Submodule.Quotient.mk b := by
    rw [LinearEquiv.symm_apply_eq, LinearMap.quotKerEquivOfSurjective_apply_mk]
  simp [this]
set_option linter.unusedSectionVars false
variable [Module.Finite κ B]
abbrev LocalizationAtPrimeIdeal (P : Ideal B) [P.IsPrime] := Localization.AtPrime P
abbrev locMap (P : Ideal B) [P.IsPrime] : B →ₗ[κ] LocalizationAtPrimeIdeal P := (IsScalarTower.toAlgHom κ B (LocalizationAtPrimeIdeal P)).toLinearMap
theorem locMap_apply (P : Ideal B) [P.IsPrime] (b : B) : locMap (κ := κ) P b = algebraMap B (LocalizationAtPrimeIdeal P) b := rfl
theorem locMap_surjective (P : Ideal B) [P.IsPrime] : Function.Surjective (locMap (κ := κ) P) := by
  have : IsArtinianRing B := IsArtinianRing.of_finite κ B
  exact IsArtinianRing.localization_surjective P.primeCompl _
instance finL (P : Ideal B) [P.IsPrime] : Module.Finite κ (LocalizationAtPrimeIdeal P) :=
  Module.Finite.of_surjective (locMap (κ := κ) P) (locMap_surjective (κ := κ) P)
theorem der_loc (P : Ideal B) [P.IsPrime] (D : Derivation κ B B) :
    ∃ D' : Derivation κ (LocalizationAtPrimeIdeal P) (LocalizationAtPrimeIdeal P), ∀ b, D' (algebraMap B _ b) = algebraMap B _ (D b) := by
  have hk : ∀ a, locMap (κ := κ) P a = 0 → (locMap P ∘ₗ D.toLinearMap) a = 0 := by
    intro a ha
    rw [locMap_apply, IsLocalization.map_eq_zero_iff P.primeCompl] at ha
    obtain ⟨m, hm⟩ := ha
    rw [LinearMap.comp_apply, locMap_apply, IsLocalization.map_eq_zero_iff P.primeCompl]
    refine ⟨m * m, ?_⟩
    have h1 : D ((m : B) * a) = 0 := by rw [hm, map_zero]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
    have : (m : B) * (m * D a + a * D m) = 0 := by rw [h1, mul_zero]
    simp only [Submonoid.coe_mul]
    linear_combination this - D m * hm
  obtain ⟨g, hg⟩ := desc (locMap P) (locMap_surjective P) _ hk
  refine ⟨Derivation.mk' g (fun x y => ?_), fun b => hg b⟩
  obtain ⟨a, rfl⟩ := locMap_surjective (κ := κ) P x
  obtain ⟨b, rfl⟩ := locMap_surjective (κ := κ) P y
  simp only [locMap_apply]
  rw [← map_mul]
  have e1 := hg (a * b); have e2 := hg a; have e3 := hg b
  simp only [locMap_apply, LinearMap.comp_apply, Derivation.coeFn_coe] at e1 e2 e3
  rw [e1, e2, e3, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
theorem func_ex {W : Submodule κ B} {x : B} (hx : x ∉ W) : ∃ μ : B →ₗ[κ] κ, μ x ≠ 0 ∧ ∀ w ∈ W, μ w = 0 := by
  obtain ⟨f, h1, h2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  refine ⟨f, h1, fun w hw => ?_⟩
  have := Submodule.mem_map_of_mem (f := f) hw
  rw [h2] at this; simpa using this
theorem not_mem_W (e : B →ₐ[κ] κ) (I : Ideal B) (hI : I ≤ RingHom.ker e) (x : B) (hx : x ∈ RingHom.ker e)
    (hxI : x ∉ I) : x ∉ Submodule.span κ {(1 : B)} ⊔ I.restrictScalars κ := by
  intro h
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 h
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have hz' : e z = 0 := hI hz
  have hc : c = 0 := by
    have := hx; rw [RingHom.mem_ker] at this
    simpa [hz', Algebra.smul_def] using this
  apply hxI; simpa [hc] using hz

instance kerPrime (e : B →ₐ[κ] κ) : (RingHom.ker e).IsPrime := RingHom.ker_isPrime e
def epsL (e : B →ₐ[κ] κ) : LocalizationAtPrimeIdeal (RingHom.ker e) →ₐ[κ] κ :=
  IsLocalization.liftAlgHom (M := (RingHom.ker e).primeCompl) (f := e)
    (fun y => isUnit_iff_ne_zero.2 (fun h => y.2 (RingHom.mem_ker.2 h)))
theorem epsL_algebraMap (e : B →ₐ[κ] κ) (b : B) : epsL e (algebraMap B _ b) = e b := IsLocalization.lift_eq _ _
theorem eps_max (e : B →ₐ[κ] κ) (x : LocalizationAtPrimeIdeal (RingHom.ker e)) (hx : x ∈ maximalIdeal (LocalizationAtPrimeIdeal (RingHom.ker e))) :
    epsL e x = 0 := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal] at hx
  have : Ideal.map (algebraMap B (LocalizationAtPrimeIdeal (RingHom.ker e))) (RingHom.ker e) ≤ RingHom.ker (epsL e) :=
    Ideal.map_le_iff_le_comap.2 fun b hb => by
      rw [Ideal.mem_comap, RingHom.mem_ker, epsL_algebraMap]; exact RingHom.mem_ker.1 hb
  exact RingHom.mem_ker.1 (this hx)
theorem caseB1 (l : ℕ) [CharP κ l] (e : B →ₐ[κ] κ) (hc : Module.finrank κ (LocalizationAtPrimeIdeal (RingHom.ker e)) ≤ l) (φ : B)
    (hφ : e φ = 0) (t : B) (ht : e t = 0) (hB1 : RingHom.ker e ≤ Ideal.span {t} ⊔ RingHom.ker e ^ 2)
    (D : Derivation κ B B) (hDφ : D φ = 0) (hDt : e (D t) ≠ 0) : ∃ s, e s ≠ 0 ∧ s * φ = 0 := by
  obtain ⟨D', hD'⟩ := der_loc (κ := κ) (RingHom.ker e) D
  have : IsArtinianRing (LocalizationAtPrimeIdeal (RingHom.ker e)) := IsArtinianRing.of_finite κ _
  have hmax : maximalIdeal (LocalizationAtPrimeIdeal (RingHom.ker e)) = Ideal.span {algebraMap B (LocalizationAtPrimeIdeal (RingHom.ker e)) t} := by
    refine le_antisymm ?_ ?_
    · refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
        (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge ?_
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      calc _ ≤ Ideal.map (algebraMap B (LocalizationAtPrimeIdeal (RingHom.ker e))) (Ideal.span {t} ⊔ RingHom.ker e ^ 2) := Ideal.map_mono hB1
        _ = _ := by simp only [Ideal.map_sup, Ideal.map_span, Set.image_singleton, Ideal.smul_eq_mul, pow_two, Ideal.map_mul]
    · rw [Ideal.span_le, Set.singleton_subset_iff, ← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ (RingHom.mem_ker.2 ht)
  have hunit : IsUnit (D' (algebraMap B _ t)) := by
    by_contra h
    have := eps_max e _ ((IsLocalRing.mem_maximalIdeal _).2 h)
    rw [hD', epsL_algebraMap] at this; exact hDt this
  have htl : (algebraMap B (LocalizationAtPrimeIdeal (RingHom.ker e)) t) ^ l = 0 :=
    pow_eq_zero_of_le hc (DerivationVanishingRank.pow_rank _ (by rw [hmax]; exact Ideal.mem_span_singleton_self _))
  have hz := DerivationVanishingRank.der_zero l _ hmax htl D' hunit (algebraMap B _ φ)
    (by rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.mem_map_of_mem _ (RingHom.mem_ker.2 hφ))
    (by rw [hD', hDφ, map_zero])
  obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff (RingHom.ker e).primeCompl _ φ).1 hz
  exact ⟨s, fun h => s.2 (RingHom.mem_ker.2 h), hs⟩
theorem caseB2 (l : ℕ) [CharP κ l] (hl : 2 ≤ l) (e : B →ₐ[κ] κ) (hc : Module.finrank κ (LocalizationAtPrimeIdeal (RingHom.ker e)) ≤ l)
    (t s : B) (μ₁ μ₂ : B →ₗ[κ] κ) (D₁ D₂ : Derivation κ B B) (h₁ : ∀ b, e (D₁ b) = μ₁ b) (h₂ : ∀ b, e (D₂ b) = μ₂ b)
    (ht1 : μ₁ t ≠ 0) (ht2 : μ₂ t = 0) (hs2 : μ₂ s ≠ 0) : False := by
  obtain ⟨D₁', hD₁⟩ := der_loc (κ := κ) (RingHom.ker e) D₁
  obtain ⟨D₂', hD₂⟩ := der_loc (κ := κ) (RingHom.ker e) D₂
  have hind : LinearIndependent κ (fun i : Fin 2 => (epsL e).toLinearMap ∘ₗ (![D₁', D₂'] i).toLinearMap) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have key : ∀ b, g 0 * μ₁ b + g 1 * μ₂ b = 0 := fun b => by
      have := LinearMap.congr_fun hg (algebraMap B _ b)
      simpa [Fin.sum_univ_two, hD₁, hD₂, epsL_algebraMap, h₁, h₂] using this
    have a0 : g 0 = 0 := by
      have := key t; rw [ht2, mul_zero, add_zero] at this; exact (mul_eq_zero.1 this).resolve_right ht1
    have a1 : g 1 = 0 := by
      have := key s; rw [a0, zero_mul, zero_add] at this; exact (mul_eq_zero.1 this).resolve_right hs2
    intro i; fin_cases i <;> simp [a0, a1]
  have := DerivedPatching.DerivationMonomials.lower_alg (p := l) (epsL e) ![D₁', D₂'] hind
  simp only [Fintype.card_fin] at this
  nlinarith

theorem local_zero (l : ℕ) [CharP κ l] (hl : 2 ≤ l) (e : B →ₐ[κ] κ) (hc : Module.finrank κ (LocalizationAtPrimeIdeal (RingHom.ker e)) ≤ l)
    (φ : B) (hφ : e φ = 0)
    (hder : ∀ μ : B →ₗ[κ] κ, μ 1 = 0 → (∀ a b, e a = 0 → e b = 0 → μ (a * b) = 0) →
      ∃ D : Derivation κ B B, D φ = 0 ∧ ∀ b, e (D b) = μ b) :
    ∃ s, e s ≠ 0 ∧ s * φ = 0 := by
  have : IsArtinianRing B := IsArtinianRing.of_finite κ B
  have htan : ∀ (I : Ideal B), RingHom.ker e ^ 2 ≤ I → ∀ μ : B →ₗ[κ] κ,
      (∀ w ∈ Submodule.span κ {(1 : B)} ⊔ I.restrictScalars κ, μ w = 0) →
      μ 1 = 0 ∧ ∀ a b, e a = 0 → e b = 0 → μ (a * b) = 0 := fun I hI μ hμ =>
    ⟨hμ 1 (Submodule.mem_sup_left (Submodule.mem_span_singleton_self 1)), fun a b ha hb =>
      hμ _ (Submodule.mem_sup_right (show a * b ∈ I from hI (by
        rw [pow_two]; exact Ideal.mul_mem_mul (RingHom.mem_ker.2 ha) (RingHom.mem_ker.2 hb))))⟩
  have hsq : RingHom.ker e ^ 2 ≤ RingHom.ker e := Ideal.pow_le_self two_ne_zero
  by_cases hA : RingHom.ker e ≤ RingHom.ker e ^ 2
  · have hid : IsIdempotentElem (RingHom.ker e) := by
      show RingHom.ker e * RingHom.ker e = RingHom.ker e
      rw [← pow_two]; exact le_antisymm hsq hA
    obtain ⟨f, hf, hfe⟩ := (Ideal.isIdempotentElem_iff_of_fg _ (IsNoetherian.noetherian _)).1 hid
    have hf0 : e f = 0 := by
      have : f ∈ RingHom.ker e := by rw [hfe]; exact Submodule.mem_span_singleton_self f
      exact RingHom.mem_ker.1 this
    have hφm : φ ∈ RingHom.ker e := RingHom.mem_ker.2 hφ
    rw [hfe] at hφm
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hφm
    refine ⟨1 - f, by simp [hf0], ?_⟩
    rw [← hc, smul_eq_mul]
    have : f * f = f := hf
    linear_combination (-c) * this
  · obtain ⟨t, ht, htn⟩ := SetLike.not_le_iff_exists.1 hA
    obtain ⟨μ₁, h1t, h1W⟩ := func_ex (not_mem_W e _ hsq t ht htn)
    obtain ⟨p1, p2⟩ := htan _ le_rfl μ₁ h1W
    obtain ⟨D₁, hD₁φ, hD₁⟩ := hder μ₁ p1 p2
    by_cases hB1 : RingHom.ker e ≤ Ideal.span {t} ⊔ RingHom.ker e ^ 2
    · exact caseB1 l e hc φ hφ t (RingHom.mem_ker.1 ht) hB1 D₁ hD₁φ (by rw [hD₁]; exact h1t)
    · obtain ⟨s, hs, hsn⟩ := SetLike.not_le_iff_exists.1 hB1
      have hle : Ideal.span {t} ⊔ RingHom.ker e ^ 2 ≤ RingHom.ker e :=
        sup_le (by rw [Ideal.span_le, Set.singleton_subset_iff]; exact ht) hsq
      obtain ⟨μ₂, h2s, h2W⟩ := func_ex (not_mem_W e _ hle s hs hsn)
      obtain ⟨q1, q2⟩ := htan _ le_sup_right μ₂ h2W
      obtain ⟨D₂, -, hD₂⟩ := hder μ₂ q1 q2
      exact (caseB2 l hl e hc t s μ₁ μ₂ D₁ D₂ hD₁ hD₂ h1t (h2W t (Submodule.mem_sup_right
        (show t ∈ Ideal.span {t} ⊔ RingHom.ker e ^ 2 from Ideal.mem_sup_left (Ideal.mem_span_singleton_self t)))) h2s).elim

theorem loc_dim_le (e q : B →ₐ[κ] κ) (T : B →ₐ[κ] B) (hT : Function.Injective T) (hq : e.comp T = q) :
    Module.finrank κ (LocalizationAtPrimeIdeal (RingHom.ker e)) ≤ Module.finrank κ (LocalizationAtPrimeIdeal (RingHom.ker q)) := by
  have hrn : ∀ (P : Ideal B) [P.IsPrime],
      Module.finrank κ (LocalizationAtPrimeIdeal P) + Module.finrank κ (LinearMap.ker (locMap (κ := κ) P)) = Module.finrank κ B := by
    intro P _
    have := LinearMap.finrank_range_add_finrank_ker (locMap (κ := κ) P)
    rwa [LinearMap.range_eq_top.2 (locMap_surjective P), finrank_top] at this
  have hsub : (LinearMap.ker (locMap (κ := κ) (RingHom.ker q))).map T.toLinearMap ≤
      LinearMap.ker (locMap (κ := κ) (RingHom.ker e)) := by
    rintro _ ⟨b, hb, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, locMap_apply, IsLocalization.map_eq_zero_iff (RingHom.ker q).primeCompl] at hb
    obtain ⟨s, hs⟩ := hb
    rw [LinearMap.mem_ker, locMap_apply, IsLocalization.map_eq_zero_iff (RingHom.ker e).primeCompl]
    refine ⟨⟨T s, fun h => s.2 ?_⟩, ?_⟩
    · have h' : e (T s) = 0 := h
      have h'' : q s = 0 := by
        have := congrArg (fun f : B →ₐ[κ] κ => f s) hq
        simp only [AlgHom.comp_apply] at this
        rw [← this]; exact h'
      exact RingHom.mem_ker.2 h''
    · show T s * T b = 0
      rw [← map_mul, hs, map_zero]
  have h1 := Submodule.finrank_mono hsub
  have h2 := (Submodule.equivMapOfInjective T.toLinearMap hT (LinearMap.ker (locMap (κ := κ) (RingHom.ker q)))).finrank_eq
  have h3 := hrn (RingHom.ker e)
  have h4 := hrn (RingHom.ker q)
  omega
theorem sum_dim (S : Finset (B →ₐ[κ] κ)) (c : ℕ) (hS : ∀ q ∈ S, c ≤ Module.finrank κ (LocalizationAtPrimeIdeal (RingHom.ker q))) :
    S.card * c ≤ Module.finrank κ B := by
  classical
  have : IsArtinianRing B := IsArtinianRing.of_finite κ B
  have : Fintype (PrimeSpectrum B) := Fintype.ofFinite _
  have hbij := (PrimeSpectrum.discreteTopology_iff_toPiLocalization_bijective (R := B)).mp inferInstance
  let E : B ≃ₗ[κ] PrimeSpectrum.PiLocalization B :=
    LinearEquiv.ofBijective (IsScalarTower.toAlgHom κ B (PrimeSpectrum.PiLocalization B)).toLinearMap hbij
  rw [E.finrank_eq, Module.finrank_pi_fintype]
  let F : (B →ₐ[κ] κ) → PrimeSpectrum B := fun q => ⟨RingHom.ker q, inferInstance⟩
  have hF : Function.Injective F := by
    intro q q' h
    have h2 := congrArg PrimeSpectrum.asIdeal h
    refine AlgHom.ext fun b => ?_
    have hm : b - algebraMap κ B (q b) ∈ RingHom.ker q' := by
      change _ ∈ (F q').asIdeal
      rw [← h2]; exact RingHom.mem_ker.2 (by simp)
    rw [RingHom.mem_ker] at hm
    simp only [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at hm
    exact (sub_eq_zero.1 hm).symm
  calc S.card * c = ∑ q ∈ S, c := by simp [mul_comm]
    _ ≤ ∑ q ∈ S, Module.finrank κ (LocalizationAtPrimeIdeal (RingHom.ker q)) := Finset.sum_le_sum hS
    _ = ∑ p ∈ S.image F, Module.finrank κ (Localization.AtPrime p.asIdeal) :=
      (Finset.sum_image (f := fun p : PrimeSpectrum B => Module.finrank κ (Localization.AtPrime p.asIdeal))
        (fun x _ y _ h => hF h)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
theorem max_pt [IsAlgClosed κ] (M : Ideal B) [M.IsMaximal] : ∃ q : B →ₐ[κ] κ, M ≤ RingHom.ker q := by
  let _ := Ideal.Quotient.field M
  have hb := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := κ) (K := B ⧸ M)
  let E := AlgEquiv.ofBijective (Algebra.ofId κ (B ⧸ M)) hb
  refine ⟨E.symm.toAlgHom.comp (Ideal.Quotient.mkₐ κ M), fun b hb => ?_⟩
  rw [RingHom.mem_ker]
  simp [Ideal.Quotient.eq_zero_iff_mem.2 hb]

theorem pts_finite : Finite (B →ₐ[κ] κ) := by
  have : IsArtinianRing B := IsArtinianRing.of_finite κ B
  refine Finite.of_injective (fun q : B →ₐ[κ] κ => (⟨RingHom.ker q, inferInstance⟩ : PrimeSpectrum B)) ?_
  intro q q' h
  have h2 := congrArg PrimeSpectrum.asIdeal h
  refine AlgHom.ext fun b => ?_
  have hm : b - algebraMap κ B (q b) ∈ RingHom.ker q' := by
    change _ ∈ (⟨RingHom.ker q', inferInstance⟩ : PrimeSpectrum B).asIdeal
    rw [← h2]; exact RingHom.mem_ker.2 (by simp)
  rw [RingHom.mem_ker] at hm
  simp only [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at hm
  exact (sub_eq_zero.1 hm).symm
end UnitaryVanishing.FiniteAlgebraLocalPoints
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace FiniteAlgebraTangentBound
theorem tan_of {κ B : Type} [Field κ] [CommRing B] [Algebra κ B] (e : B →ₐ[κ] κ) (μ : B →ₗ[κ] κ) (h1 : μ 1 = 0)
    (h2 : ∀ a b, e a = 0 → e b = 0 → μ (a * b) = 0) :
    ∃ t : B →ₐ[κ] DualNumber κ, ∀ b, (t b).fst = e b ∧ (t b).snd = μ b := by
  have hmul : ∀ a b, μ (a * b) = e a * μ b + e b * μ a := by
    intro a b
    have := h2 (a - algebraMap κ B (e a)) (b - algebraMap κ B (e b)) (by simp) (by simp)
    have ex : (a - algebraMap κ B (e a)) * (b - algebraMap κ B (e b)) =
        a * b - (e a) • b - (e b) • a + (e a * e b) • (1 : B) := by
      simp only [Algebra.smul_def, mul_one, map_mul]; ring
    rw [ex, map_add, map_sub, map_sub, map_smul, map_smul, map_smul, h1, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, mul_zero, add_zero] at this
    linear_combination this
  refine ⟨{ toFun := (fun b => TrivSqZeroExt.inl (e b) + TrivSqZeroExt.inr (μ b))
            map_one' := ?_
            map_mul' := ?_
            map_zero' := ?_
            map_add' := ?_
            commutes' := ?_ }, fun b => ⟨by simp, by simp⟩⟩
  · ext <;> simp [h1]
  · intro a b; ext
    · simp
    · simp [hmul]; ring
  · ext <;> simp
  · intro a b; ext <;> simp
  · intro c; ext
    · simp [TrivSqZeroExt.algebraMap_eq_inl]
    · simp [Algebra.algebraMap_eq_smul_one, h1]

theorem algCore_holds : TranslationInvariantDerivation.AlgCore := by
  intro κ _ _ l hp hl g r Y G hG hN B _ _ u hfin hfree hrk hrep φ htan hadd
  have : CharP κ l := (CharP.charP_iff_prime_eq_zero hp).2 hl
  have hl2 : 2 ≤ l := hp.two_le
  obtain ⟨e, he⟩ := (hrep κ 0).1.1 (hG κ).1
  have htr := fun p => TranslationInvariantDerivation.trans_fix hG u hrep φ htan hadd p
  have hcomp : ∀ (a : B →ₐ[κ] κ) (T : B →ₐ[κ] B) (p : B →ₐ[κ] κ),
      P.map Y T u = u + P.map Y ((Algebra.ofId κ B).comp p) u → P.map Y (a.comp T) u = P.map Y a u + P.map Y p u := by
    intro a T p hT
    rw [← UnitaryShimuraModels.FiniteSubgroupOrder.pmap_comp, hT, map_add, UnitaryShimuraModels.FiniteSubgroupOrder.pmap_comp]
    rw [show a.comp ((Algebra.ofId κ B).comp p) = p from AlgHom.ext fun b => by simp]
  have hneg : ∀ q : B →ₐ[κ] κ, ∃ p : B →ₐ[κ] κ, P.map Y p u = -(P.map Y q u) := fun q => by
    have hq : G κ (P.map Y q u) := (hrep κ _).1.2 ⟨q, rfl⟩
    have := (hG κ).2 _ _ (hG κ).1 hq
    rw [zero_sub] at this
    exact (hrep κ _).1.1 this
  have hback : ∀ q : B →ₐ[κ] κ, ∃ T : B →ₐ[κ] B, T φ = φ ∧ q.comp T = e := fun q => by
    obtain ⟨p, hp'⟩ := hneg q
    obtain ⟨-, T, hT, hTφ⟩ := htr p
    refine ⟨T, hTφ, (hrep κ 0).2 _ _ ?_⟩
    rw [hcomp q T p hT, hp', add_neg_cancel, he]
  have hfwd : ∀ q : B →ₐ[κ] κ, ∃ T : B →ₐ[κ] B, Function.Injective T ∧ e.comp T = q := fun q => by
    obtain ⟨p, hp'⟩ := hneg q
    obtain ⟨-, T, hT, -⟩ := htr q
    obtain ⟨-, T', hT', -⟩ := htr p
    refine ⟨T, ?_, (hrep κ 0).2 _ _ ?_⟩
    · have hid : T'.comp T = AlgHom.id κ B := by
        refine (hrep B u).2 _ _ ?_
        rw [TranslationInvariantDerivation.points_map_id, ← UnitaryShimuraModels.FiniteSubgroupOrder.pmap_comp, hT, map_add, hT', UnitaryShimuraModels.FiniteSubgroupOrder.pmap_comp,
          show T'.comp ((Algebra.ofId κ B).comp q) = (Algebra.ofId κ B).comp q from AlgHom.ext fun b => by simp,
          ← UnitaryShimuraModels.FiniteSubgroupOrder.pmap_comp, ← UnitaryShimuraModels.FiniteSubgroupOrder.pmap_comp, add_assoc, ← map_add, hp', neg_add_cancel, map_zero, add_zero]
      exact Function.LeftInverse.injective (g := T') (fun b => by
        simpa using congrArg (fun f : B →ₐ[κ] B => f b) hid)
    · rw [hcomp e T q hT, he, zero_add]
  have : Module.Finite κ B := hfin
  have : Finite (B →ₐ[κ] κ) := FiniteAlgebraLocalPoints.pts_finite
  have : Fintype (B →ₐ[κ] κ) := Fintype.ofFinite _
  have hcard : l ^ (r - 1) ≤ Fintype.card (B →ₐ[κ] κ) := by
    rw [← Nat.card_eq_fintype_card]
    refine le_trans hN (Nat.card_le_card_of_injective (fun x => Classical.choose ((hrep κ x.1).1.1 x.2)) ?_)
    intro x y hxy
    apply Subtype.ext
    rw [← Classical.choose_spec ((hrep κ x.1).1.1 x.2), ← Classical.choose_spec ((hrep κ y.1).1.1 y.2)]
    exact congrArg (fun h => P.map Y h u) hxy
  have hc : Module.finrank κ (FiniteAlgebraLocalPoints.LocalizationAtPrimeIdeal (RingHom.ker e)) ≤ l := by
    have h1 := FiniteAlgebraLocalPoints.sum_dim (κ := κ) Finset.univ (Module.finrank κ (FiniteAlgebraLocalPoints.LocalizationAtPrimeIdeal (RingHom.ker e)))
      (fun q _ => by obtain ⟨T, hT, hq⟩ := hfwd q; exact FiniteAlgebraLocalPoints.loc_dim_le e q T hT hq)
    rw [Finset.card_univ, hrk] at h1
    by_contra hlt'
    have hlt := not_le.1 hlt'
    have h3 : l ^ (r - 1) * (l + 1) ≤ l ^ r := le_trans (Nat.mul_le_mul hcard hlt) h1
    rcases r with _ | r
    · simp at h3; omega
    · simp only [Nat.add_sub_cancel, pow_succ] at h3
      nlinarith [pow_pos hp.pos r]
  have hφe : e φ = 0 := (htr e).1
  obtain ⟨s, hs0, hs⟩ := FiniteAlgebraLocalPoints.local_zero l hl2 e hc φ hφe (fun μ h1 h2 => by
    obtain ⟨t, ht⟩ := tan_of e μ h1 h2
    obtain ⟨D, hD, hDe⟩ := TranslationInvariantDerivation.inv_der hG u hrep φ htan hadd e he t (fun b => (ht b).1)
    exact ⟨D, hD, fun b => by rw [hDe, (ht b).2]⟩)
  by_contra hne
  have hI : LinearMap.ker (LinearMap.mulRight B φ) ≠ ⊤ := fun h => hne (by
    have h1 : (1 : B) ∈ LinearMap.ker (LinearMap.mulRight B φ) := h ▸ Submodule.mem_top
    simpa using h1)
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal _ hI
  obtain ⟨q, hq⟩ := FiniteAlgebraLocalPoints.max_pt (κ := κ) M
  obtain ⟨T, hTφ, hqT⟩ := hback q
  have hmem : T s ∈ LinearMap.ker (LinearMap.mulRight B φ) := by
    rw [LinearMap.mem_ker, LinearMap.mulRight_apply, ← hTφ, ← map_mul, hs, map_zero]
  have h5 := hq (hIM hmem)
  rw [RingHom.mem_ker] at h5
  have h' : (q.comp T) s = e s := by rw [hqT]
  exact hs0 (by rw [← h']; exact h5)
end FiniteAlgebraTangentBound
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryVanishing
namespace DeformationMap
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
section ring
variable {κ : Type} [Field κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M]
theorem noeth [Module.Finite κ M] : IsNoetherianRing (TrivSqZeroExt κ M) := by
  haveI : Module.Finite κ (TrivSqZeroExt κ M) := Module.Finite.prod
  exact isNoetherian_of_tower κ inferInstance
theorem pow_l {l : ℕ} (hl : (l : κ) = 0) (y : TrivSqZeroExt κ M) :
    y ^ l = inT κ M ((fsT κ M y) ^ l) := by
  ext
  · simp only [TrivSqZeroExt.fst_pow]; rfl
  · have : ∀ m : M, l • m = 0 := fun m => by rw [← Nat.cast_smul_eq_nsmul κ, hl, zero_smul]
    simp [TrivSqZeroExt.snd_pow, TrivSqZeroExt.algebraMap_eq_inl, this]
theorem fs_in : (fsT κ M).comp (inT κ M) = RingHom.id κ := RingHom.ext fun x => by
  simp [TrivSqZeroExt.algebraMap_eq_inl]
theorem spm_fsT_comp_spm_inT : spm (fsT κ M) ≫ spm (inT κ M) = 𝟙 _ := by
  rw [← specMap_comp₂₈, fs_in, specMap_id₁₀]
theorem char_S {l : ℕ} (hl : (l : κ) = 0) : (l : TrivSqZeroExt κ M) = 0 := by
  rw [← map_natCast (inT κ M), hl, map_zero]
theorem mono_fs : Mono (spm (fsT κ M)) := by
  haveI : IsSplitMono (spm (fsT κ M)) := IsSplitMono.mk' ⟨spm (inT κ M), spm_fsT_comp_spm_inT⟩
  infer_instance
end ring
section dfm
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M]
  [IsCentralScalar κ M] [Module.Finite κ M]
theorem nonempty_squareZeroDeformation (K : IwahoriModel.LocalIsogenyCalculus) (hl : (L.l : κ) = 0) (X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g) : Nonempty (SquareZeroDeformation L X) := by
  haveI := noeth (κ := κ) (M := M)
  obtain ⟨X₀, e₀, bc₀⟩ := (K.bc O W L g _ κ (fsT κ M)).1 X
  obtain ⟨X₀', ⟨τ₀⟩⟩ := (K.tw O W L g κ hl).1 1 X₀
  obtain ⟨X', k, isBaseChange₂⟩ := (K.bc O W L g κ _ (inT κ M)).1 X₀'
  have hS : (L.l : TrivSqZeroExt κ M) = 0 := char_S hl
  let σ : TrivSqZeroExt κ M →+* TrivSqZeroExt κ M := (inT κ M).comp (τ₀.σ.comp (fsT κ M))
  have hσ : ∀ y, σ y = y ^ L.l ^ 1 := fun y => by
    rw [pow_one, pow_l hl]; simp only [σ, RingHom.comp_apply, τ₀.hσ, pow_one]
  have hb : IsBC σ X.X X'.X (k ≫ τ₀.gA ≫ e₀) := (bc₀.bc.comp τ₀.bc).comp isBaseChange₂.bc
  obtain ⟨F, k1, -, ⟨V, k2⟩, -⟩ := frob_holds _ L.l 1 g σ X.X X'.X _ L.prime hS hσ hb
  let τ : L.FrobeniusTwistData₃ 1 X X' := ⟨σ, hσ, _, hb, fun b => by
    rw [reassoc_of% (isBaseChange₂.lin b), reassoc_of% (τ₀.lin b), bc₀.lin b]; simp only [Category.assoc], F, V, k1, k2⟩
  obtain ⟨Y₀, b₀, hb₀⟩ := (K.bc O W L g _ κ (fsT κ M)).1 X'
  obtain ⟨s, baseChangeStatement₂, hs1, -, hs3⟩ := (K.bc O W L g _ κ (fsT κ M)).2 X X' X X₀ Y₀ X₀ e₀ b₀ e₀ bc₀ hb₀ bc₀ |>.2.1 hS 1 τ X₀' τ₀
  have me : Mono e₀ := by
    haveI := mono_fs (κ := κ) (M := M)
    exact bc₀.bc.pb.mono_fst_of_mono
  have sk : s ≫ k = 𝟙 _ := by
    refine τ₀.bc.pb.hom_ext ?_ ?_
    · rw [← cancel_mono e₀]
      simp only [Category.assoc, Category.id_comp]
      exact hs1
    · rw [Category.assoc, isBaseChange₂.bc.pb.w, ← Category.assoc, baseChangeStatement₂.bc.pb.w, Category.assoc, spm_fsT_comp_spm_inT,
        Category.comp_id, Category.id_comp]
  exact ⟨⟨X₀, e₀, bc₀, X₀', τ₀, X', τ, k, isBaseChange₂, rfl, s, baseChangeStatement₂, sk, hs3.symm⟩⟩
theorem exists_squareZeroDeformation_map (K : IwahoriModel.LocalIsogenyCalculus) (hl : (L.l : κ) = 0) {X Y : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} (D : SquareZeroDeformation L X) (D' : SquareZeroDeformation L Y)
    (f : Hom X.X Y.X) : ∃ (f₀ : Hom D.X₀.X D'.X₀.X) (f₀' : Hom D.X₀'.X D'.X₀'.X) (f' : Hom D.X'.X D'.X'.X),
      Hom.m f₀ ≫ D'.e₀ = D.e₀ ≫ Hom.m f ∧ D.τ₀.Map D'.τ₀ f₀ f₀' ∧ D.τ.Map D'.τ f f' ∧
      Hom.m f' ≫ D'.k = D.k ≫ Hom.m f₀' := by
  obtain ⟨f₀, h0⟩ := DivisibilityAtPlaceDescent.exists_baseChange_hom D.bc₀.bc D'.bc₀.bc f
  obtain ⟨f₀', h1⟩ := ((K.tw O W L g κ hl).2.2 1 D.X₀ D.X₀' D.τ₀).2.2.2.2.2.2.2 D'.X₀ D'.X₀' D'.τ₀ |>.1 f₀
  obtain ⟨f', h2⟩ := DivisibilityAtPlaceDescent.exists_baseChange_hom D.isBaseChange₂.bc D'.isBaseChange₂.bc f₀'
  refine ⟨f₀, f₀', f', h0, h1, ?_, h2⟩
  show Hom.m f' ≫ D'.τ.gA = D.τ.gA ≫ Hom.m f
  rw [D'.gA, D.gA, reassoc_of% h2]
  have h1' : Hom.m f₀' ≫ D'.τ₀.gA = D.τ₀.gA ≫ Hom.m f₀ := h1
  simp only [Category.assoc]
  rw [reassoc_of% h1', h0]
end dfm
end DeformationMap
open IwahoriModel (Rank)
variable [Rank]
theorem deformationDataExists_holds (K : IwahoriModel.LocalIsogenyCalculus) : DeformationDataExists := by
  intro O _ _ _ _ _ W _ L g κ _ _ M _ _ _ _ _ hl
  exact ⟨fun X => DeformationMap.nonempty_squareZeroDeformation L K hl X, fun X Y D D' f => DeformationMap.exists_squareZeroDeformation_map L K hl D D' f⟩
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryVanishing
namespace NilpotentKernelHomExt
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
section rig
variable {κ : Type} [Field κ]
theorem nil_ker : IsNilpotent (RingHom.ker (fsT κ κ)) := by
  have hI : RingHom.ker (fsT κ κ) * RingHom.ker (fsT κ κ) = ⊥ := by
    rw [eq_bot_iff]
    refine Ideal.mul_le.2 fun x hx y hy => ?_
    have hx' : x.fst = 0 := hx
    have hy' : y.fst = 0 := hy
    rw [Ideal.mem_bot]
    ext <;> simp [hx', hy']
  have h2 : RingHom.ker (fsT κ κ) ^ 2 = ⊥ := by rw [pow_two]; exact hI
  exact ⟨2, h2⟩
theorem surj_fs : Function.Surjective (fsT κ κ) := fun x => ⟨TrivSqZeroExt.inl x, rfl⟩
theorem hom_eq {g g' : ℕ} {X : AbS (DualNumber κ) g} {X₀ : AbS κ g} {Y : AbS (DualNumber κ) g'} {a : X₀.A ⟶ X.A}
    (hb : IsBC (fsT κ κ) X X₀ a) {v w : Hom X Y} (h : a ≫ Hom.m v = a ≫ Hom.m w) : v = w := by
  haveI := DeformationMap.noeth (κ := κ) (M := κ)
  rw [← sub_eq_zero]
  refine (rigid_holds₂.1 _ κ (fsT κ κ) g g' X X₀ a Y (v - w) hb (Or.inl ⟨surj_fs, nil_ker⟩) ?_)
  have e : Pt.res Y a rfl v.1 = Pt.res Y a rfl w.1 := Subtype.ext h
  have e2 : Pt.res Y a (rfl : a ≫ X.f = a ≫ X.f) (v - w).1 = Pt.res Y a rfl (0 : Hom X Y).1 := by
    rw [AddSubgroup.coe_sub, map_sub, e, sub_self, ZeroMemClass.coe_zero, map_zero]
  exact congrArg Subtype.val e2
end rig
section constant_trivialization_natural
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M]
  [IsCentralScalar κ M]
include L
theorem constant_trivialization_natural (K : IwahoriModel.LocalIsogenyCalculus) (l : M →ₗ[κ] κ) {X Y : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} {c : Cl.Pic X.X.A} {c' : Cl.Pic Y.X.A}
    (f : Hom X.X Y.X) {X₁ X₂ Y₁ Y₂ : AbelianSchemeWithAction O (DualNumber κ) g} {e₁ : X₁.X.A ⟶ X.X.A} {e₂ : X₂.X.A ⟶ X.X.A}
    {e₁' : Y₁.X.A ⟶ Y.X.A} {e₂' : Y₂.X.A ⟶ Y.X.A} {θ : Hom X₁.X X₂.X} {θ' : Hom Y₁.X Y₂.X} {f₁ : Hom X₁.X Y₁.X}
    {f₂ : Hom X₂.X Y₂.X} (h2' : IsActionBaseChange (alT (0 : M →ₗ[κ] κ)) Y Y₂ e₂') (hθ : CstBy c e₁ e₂ θ) (hθ' : CstBy c' e₁' e₂' θ')
    (hf1 : Hom.m f₁ ≫ e₁' = e₁ ≫ Hom.m f) (hf2 : Hom.m f₂ ≫ e₂' = e₂ ≫ Hom.m f) :
    Hom.comp θ' f₁ = Hom.comp f₂ θ := by
  haveI := DeformationMap.noeth (κ := κ) (M := κ)
  obtain ⟨X₀, a, ha⟩ := (K.bc O W L g (DualNumber κ) κ (fsT κ κ)).1 X₁
  obtain ⟨Y₀, a', ha'⟩ := (K.bc O W L g (DualNumber κ) κ (fsT κ κ)).1 Y₁
  obtain ⟨f₀, hf₀⟩ := DivisibilityAtPlaceDescent.exists_baseChange_hom ha.bc ha'.bc f₁
  have c4 : a ≫ Hom.m θ ≫ e₂ = a ≫ e₁ := hθ.2.2.2.1 X₀ a ha
  have c4' : a' ≫ Hom.m θ' ≫ e₂' = a' ≫ e₁' := hθ'.2.2.2.1 Y₀ a' ha'
  refine hom_eq ha.bc ?_
  simp only [Hom.comp_m]
  refine h2'.bc.pb.hom_ext ?_ ?_
  · simp only [Category.assoc]
    rw [hf2, reassoc_of% c4, ← reassoc_of% hf₀, c4', reassoc_of% hf₀, hf1]
  · simp only [Category.assoc, Hom.over]
end constant_trivialization_natural
end NilpotentKernelHomExt
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryVanishing
namespace DualNumberFactorization
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
section lift
variable {κ : Type} [Field κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M]
theorem lift_ex (l : M →ₗ[κ] κ) (A : Type) [CommRing A] [Algebra (TrivSqZeroExt κ M) A] [Algebra κ A]
    [IsScalarTower κ (TrivSqZeroExt κ M) A] (h : linearFormKerIdeal l ≤ RingHom.ker (algebraMap (TrivSqZeroExt κ M) A)) :
    ∃ ψ : DualNumber κ →+* A, ψ.comp (alT l) = algebraMap (TrivSqZeroExt κ M) A := by
  by_cases hl : l = 0
  · subst hl
    refine ⟨(algebraMap κ A).comp (fsT κ κ), RingHom.ext fun y => ?_⟩
    have hm : y - inT κ M y.fst ∈ linearFormKerIdeal (0 : M →ₗ[κ] κ) := by
      show alT 0 (y - inT κ M y.fst) = 0
      ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
    have h2 := h hm
    rw [RingHom.mem_ker, map_sub, sub_eq_zero] at h2
    rw [h2, ← IsScalarTower.algebraMap_apply]
    simp
  · obtain ⟨v, hv⟩ : ∃ v, l v ≠ 0 := by
      by_contra hc; push_neg at hc; exact hl (LinearMap.ext hc)
    have hs : Function.Surjective (alT l) := fun z => ⟨TrivSqZeroExt.inl z.fst + TrivSqZeroExt.inr ((l v)⁻¹ • z.snd • v), by
      ext
      · simp
      · simp only [alT, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, TrivSqZeroExt.snd_map, TrivSqZeroExt.snd_add,
          TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, map_smul, smul_eq_mul]
        field_simp⟩
    exact ⟨RingHom.liftOfSurjective (alT l) hs ⟨_, h⟩, RingHom.liftOfRightInverse_comp _ _ _ _⟩
end lift
end DualNumberFactorization
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryVanishing
namespace ZeroDirectionBaseChange
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
theorem zero_val {R : Type} [CommRing R] {g : ℕ} (X : AbS R g) {T : SmallScheme₄} {t t' : T ⟶ Sp R} (h : t = t') :
    (0 : X.Pt t).1 = (0 : X.Pt t').1 := by subst h; rfl
theorem zero_comp_baseChange₂ {R R' : Type} [CommRing R] [CommRing R'] {φ : R →+* R'} {g : ℕ} {X : AbS R g} {X' : AbS R' g}
    {gA : X'.A ⟶ X.A} (h : IsBC φ X X' gA) {T : SmallScheme₄} (t' : T ⟶ Sp R') :
    (0 : X'.Pt t').1 ≫ gA = (0 : X.Pt (t' ≫ spm φ)).1 :=
  congrArg Subtype.val ((UnitaryAlgebraSetting.toB h t').map_zero)
section killC_kerI_of_cst
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M]
  [IsCentralScalar κ M] [Module.Finite κ M]
include L
theorem alT_comp_inT₂ (l : M →ₗ[κ] κ) : (alT l).comp (inT κ M) = algebraMap κ (DualNumber κ) :=
  RingHom.ext fun a => by ext <;> simp [alT, TrivSqZeroExt.algebraMap_eq_inl]
theorem fsT_comp_alT (l : M →ₗ[κ] κ) : (fsT κ κ).comp (alT l) = fsT κ M := RingHom.ext fun y => by simp [alT]
theorem killC_kerI_of_cst (K : IwahoriModel.LocalIsogenyCalculus) (l : M →ₗ[κ] κ) (X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g) (c : Cl.Pic X.X.A)
    (D : SquareZeroDeformation L X) (u : W) (hC : Cst X c l) : D.KillsConstantKernel₂ u (linearFormKerIdeal l) := by
  haveI := DeformationMap.noeth (κ := κ) (M := M)
  haveI := DeformationMap.noeth (κ := κ) (M := κ)
  intro A _ _ _ _ x x₀ hker hx₀ hKW
  obtain ⟨ψ, hψ⟩ := DualNumberFactorization.lift_ex l A hker
  obtain ⟨X₁, e₁, h₁⟩ := (K.bc O W L g _ (DualNumber κ) (alT l)).1 X
  obtain ⟨X₂, e₂, h₂⟩ := (K.bc O W L g _ (DualNumber κ) (alT 0)).1 X
  obtain ⟨θ, hθ⟩ := hC X₁ X₂ e₁ e₂ h₁ h₂
  obtain ⟨Z, zk, hZ⟩ := bcEx_holds κ (DualNumber κ) (algebraMap κ (DualNumber κ)) g D.X₀'.X
  have mk : ∀ φ : TrivSqZeroExt κ M →+* DualNumber κ, φ.comp (inT κ M) = algebraMap κ (DualNumber κ) →
      ∃ z : Z.A ⟶ D.X'.X.A, z ≫ D.k = zk ∧ IsBC φ D.X'.X Z z ∧ z ≫ D.X'.X.f = Z.f ≫ spm φ := by
    intro φ hφ
    have w : zk ≫ D.X₀'.X.f = (Z.f ≫ spm φ) ≫ spm (inT κ M) := by
      rw [hZ.pb.w, Category.assoc, ← specMap_comp₂₈, hφ]
    refine ⟨D.isBaseChange₂.bc.pb.lift zk (Z.f ≫ spm φ) w, D.isBaseChange₂.bc.pb.lift_fst _ _ _, ?_, D.isBaseChange₂.bc.pb.lift_snd _ _ _⟩
    exact IsBC.cancel D.isBaseChange₂.bc (by rw [D.isBaseChange₂.bc.pb.lift_fst, hφ]; exact hZ) (D.isBaseChange₂.bc.pb.lift_snd _ _ _)
  obtain ⟨z₁, hz1k, hz1, hz1f⟩ := mk (alT l) (alT_comp_inT₂ L l)
  obtain ⟨z₂, hz2k, hz2, hz2f⟩ := mk (alT 0) (alT_comp_inT₂ L 0)
  obtain ⟨V₁, hV₁⟩ := DivisibilityAtPlaceDescent.exists_baseChange_hom hz1 h₁.bc D.τ.V
  obtain ⟨V₂, hV₂⟩ := DivisibilityAtPlaceDescent.exists_baseChange_hom hz2 h₂.bc D.τ.V
  have key : Hom.comp θ V₁ = V₂ := by
    obtain ⟨Z₀, b, hb⟩ := bcEx_holds (DualNumber κ) κ (fsT κ κ) g Z
    obtain ⟨X₁₀, a, ha⟩ := (K.bc O W L g (DualNumber κ) κ (fsT κ κ)).1 X₁
    obtain ⟨V₀, hV₀⟩ := DivisibilityAtPlaceDescent.exists_baseChange_hom hb ha.bc V₁
    have c4 : a ≫ Hom.m θ ≫ e₂ = a ≫ e₁ := hθ.2.2.2.1 X₁₀ a ha
    have hbz : b ≫ z₁ = b ≫ z₂ := by
      refine D.isBaseChange₂.bc.pb.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, hz1k, hz2k]
      · rw [Category.assoc, Category.assoc, hz1f, hz2f, reassoc_of% hb.pb.w, reassoc_of% hb.pb.w, ← specMap_comp₂₈,
          ← specMap_comp₂₈, fsT_comp_alT L l, fsT_comp_alT L 0]
    refine NilpotentKernelHomExt.hom_eq hb ?_
    simp only [Hom.comp_m]
    refine h₂.bc.pb.hom_ext ?_ ?_
    · simp only [Category.assoc]
      rw [hV₂, ← reassoc_of% hV₀, c4, reassoc_of% hV₀, hV₁, reassoc_of% hbz]
    · simp only [Category.assoc, Hom.over]
  have hxw : x.1 ≫ D.X'.X.f = spm ψ ≫ spm (alT l) := by rw [x.2, ← specMap_comp₂₈, hψ]
  let xZ : Z.Pt (spm ψ) := ⟨hz1.pb.lift x.1 (spm ψ) hxw, hz1.pb.lift_snd _ _ _⟩
  have hxZ1 : xZ.1 ≫ z₁ = x.1 := hz1.pb.lift_fst _ _ _
  have hψ0 : ψ.comp (alT 0) = (algebraMap κ A).comp (fsT κ M) := RingHom.ext fun y => by
    have e1 : alT 0 y = alT l (inT κ M y.fst) := by ext <;> simp [alT, TrivSqZeroExt.algebraMap_eq_inl]
    rw [RingHom.comp_apply, e1, ← RingHom.comp_apply ψ, hψ, RingHom.comp_apply,
      ← IsScalarTower.algebraMap_apply]
    rfl
  have hxZ2 : xZ.1 ≫ z₂ = x₀.1 ≫ D.s := by
    refine D.isBaseChange₂.bc.pb.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, hz2k, D.sk, Category.comp_id, ← hz1k, ← Category.assoc, hxZ1]
      exact hx₀.symm
    · rw [Category.assoc, Category.assoc, hz2f, D.baseChangeStatement₂.bc.pb.w, ← Category.assoc, ← Category.assoc, xZ.2, x₀.2,
        ← specMap_comp₂₈, ← specMap_comp₂₈, hψ0]
  have hV2z : xZ.1 ≫ Hom.m V₂ = (0 : X₂.X.Pt (spm ψ)).1 := by
    refine h₂.bc.pb.hom_ext ?_ ?_
    · rw [Category.assoc, hV₂, ← Category.assoc, hxZ2, Category.assoc, D.sV, ← Category.assoc]
      have e0 : x₀.1 ≫ Hom.m D.τ₀.V = (0 : D.X₀.X.Pt _).1 := congrArg Subtype.val hKW.1
      rw [e0, zero_comp_baseChange₂ D.bc₀.bc, zero_comp_baseChange₂ h₂.bc]
      exact zero_val _ (by rw [← specMap_comp₂₈, ← specMap_comp₂₈, hψ0])
    · rw [Category.assoc, Hom.over, xZ.2]
      exact (0 : X₂.X.Pt (spm ψ)).2.symm
  have hV1z : xZ.1 ≫ Hom.m V₁ = (0 : X₁.X.Pt (spm ψ)).1 := by
    haveI := hθ.1
    rw [← cancel_mono (Hom.m θ)]
    have e : xZ.1 ≫ Hom.m V₁ ≫ Hom.m θ = xZ.1 ≫ Hom.m V₂ := by
      rw [← Hom.comp_m, key]
    rw [Category.assoc, e, hV2z]
    exact ((Hom.app_val θ (spm ψ) 0).symm.trans (congrArg Subtype.val (map_zero (Hom.app θ (spm ψ))))).symm
  apply Subtype.ext
  rw [Hom.app_val, ← hxZ1, Category.assoc, ← hV₁, ← Category.assoc, hV1z, zero_comp_baseChange₂ h₁.bc]
  exact zero_val _ (by rw [← specMap_comp₂₈, hψ])
end killC_kerI_of_cst
end ZeroDirectionBaseChange
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace UniversalMapAdditivity
open SquareZeroUniversalAlgebra TangentTensorEquiv TangentMapAdditive
section
variable {κ : Type} [Field κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M] {m : ℕ}
  (Φ : M →ₗ[κ] (Fin m → κ)) {A B : Type} [CommRing A] [Algebra κ A] [CommRing B] [Algebra κ B]
theorem fst_umap (h : A →ₐ[κ] B) (u : SquareZeroFreeExtension Φ A) :
    TrivSqZeroExt.fst (umap Φ h u : TrivSqZeroExt B (Fin m → B)) = h (TrivSqZeroExt.fst (u : TrivSqZeroExt A (Fin m → A))) := by
  conv_lhs => rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq (u : TrivSqZeroExt A (Fin m → A))]
  rw [map_add, show (TrivSqZeroExt.inl u.fst : TrivSqZeroExt A (Fin m → A)) = squareZeroFreeInl Φ A u.fst from rfl, umap_inlA, umap_inr_eq_inr_map]
  simp [squareZeroFreeInl]
theorem snd_umap (h : A →ₐ[κ] B) (u : SquareZeroFreeExtension Φ A) (j : Fin m) :
    TrivSqZeroExt.snd (umap Φ h u : TrivSqZeroExt B (Fin m → B)) j = h (TrivSqZeroExt.snd (u : TrivSqZeroExt A (Fin m → A)) j) := by
  conv_lhs => rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq (u : TrivSqZeroExt A (Fin m → A))]
  rw [map_add, show (TrivSqZeroExt.inl u.fst : TrivSqZeroExt A (Fin m → A)) = squareZeroFreeInl Φ A u.fst from rfl, umap_inlA, umap_inr_eq_inr_map]
  simp [squareZeroFreeInl]
def squareZeroIdealMap (h : A →ₐ[κ] B) : SquareZeroFreeIdeal Φ A →ₗ[TrivSqZeroExt κ M] SquareZeroFreeIdeal Φ B where
  toFun a := ⟨umap Φ h a, (mem_squareZeroFreeIdeal Φ B _).2 (by rw [fst_umap, (mem_squareZeroFreeIdeal Φ A _).1 a.2, map_zero])⟩
  map_add' a b := Subtype.ext (map_add (umap Φ h) a.1 b.1)
  map_smul' c a := Subtype.ext (map_smul (umap Φ h) c a.1)
end
section
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ}
  {κ : Type} [Field κ] [IsAlgClosed κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M]
  {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} (D : SquareZeroDeformation L X) (w : W) {m : ℕ} (Φ : M →ₗ[κ] (Fin m → κ)) (d : X.X.Lie)
  {ι : Type} [DecidableEq ι] (bV : Module.Basis ι (TrivSqZeroExt κ M) d.V)
theorem tau_xi (A : Type) [CommRing A] [Algebra κ A] (y : D.X₀'.X.P A) (hy : L.KernelAtPlace w D.τ₀.V A y) :
    d.τ (SquareZeroFreeExtension Φ A) (SquareZeroFreeIdeal Φ A) (squareZeroFreeIdeal_mul_self Φ A) (xi D Φ d A y) = vx D Φ A y := Function.invFun_eq (exists_tau_eq_vx D w Φ d A y hy)
theorem xi_eq (A : Type) [CommRing A] [Algebra κ A] (y : D.X₀'.X.P A) (hy : L.KernelAtPlace w D.τ₀.V A y) (ξ)
    (h : d.τ (SquareZeroFreeExtension Φ A) (SquareZeroFreeIdeal Φ A) (squareZeroFreeIdeal_mul_self Φ A) ξ = vx D Φ A y) : xi D Φ d A y = ξ :=
  d.inj _ _ _ ((tau_xi D w Φ d A y hy).trans h.symm)
theorem add_mem_verschiebung_kernel (A : Type) [CommRing A] [Algebra κ A] (y₁ y₂ : D.X₀'.X.P A) (h₁ : L.KernelAtPlace w D.τ₀.V A y₁)
    (h₂ : L.KernelAtPlace w D.τ₀.V A y₂) : L.KernelAtPlace w D.τ₀.V A (y₁ + y₂) := by
  have hg := IwahoriModel.ModuliPoints.OrdinaryEtalePointCount.isGrp_kernelAt L w D.τ₀.V A
  have := hg.2 y₁ (0 - y₂) h₁ (hg.2 0 y₂ hg.1 h₂)
  rwa [show y₁ - (0 - y₂) = y₁ + y₂ by abel] at this
theorem co_add (i : ι) (j : Fin m) (A : Type) [CommRing A] [Algebra κ A] (y₁ y₂ : D.X₀'.X.P A)
    (h₁ : L.KernelAtPlace w D.τ₀.V A y₁) (h₂ : L.KernelAtPlace w D.τ₀.V A y₂) :
    co D Φ d bV i j A (y₁ + y₂) = co D Φ d bV i j A y₁ + co D Φ d bV i j A y₂ := by
  have hx : xi D Φ d A (y₁ + y₂) = xi D Φ d A y₁ + xi D Φ d A y₂ :=
    xi_eq D w Φ d A _ (add_mem_verschiebung_kernel D w A y₁ y₂ h₁ h₂) _ (by
      rw [map_add, tau_xi D w Φ d A y₁ h₁, tau_xi D w Φ d A y₂ h₂, auxiliaryPointMap_add])
  rw [co, co, co, hx, map_add, Finsupp.add_apply, Submodule.coe_add, TrivSqZeroExt.snd_add, Pi.add_apply]
theorem map_umap_xl {A B : Type} [CommRing A] [Algebra κ A] [CommRing B] [Algebra κ B] (h : A →ₐ[κ] B)
    (y : D.X₀'.X.P A) : P.map D.X'.X (umap Φ h) (xl D Φ A y) = xl D Φ B (P.map D.X₀'.X h y) := by
  apply injective_kE D
  rw [kE_map_algHom, kE_xl_eq_yU, kE_xl_eq_yU, yU, yU, ← TangentAnnihilationCoordinates.map_comp, ← TangentAnnihilationCoordinates.map_comp,
    show ((umap Φ h).restrictScalars κ).comp (squareZeroFreeInl Φ A) = (squareZeroFreeInl Φ B).comp h from AlgHom.ext fun a => umap_inlA Φ h a]
theorem map_umap_vx {A B : Type} [CommRing A] [Algebra κ A] [CommRing B] [Algebra κ B] (h : A →ₐ[κ] B)
    (y : D.X₀'.X.P A) : P.map X.X (umap Φ h) (vx D Φ A y) = vx D Φ B (P.map D.X₀'.X h y) := by
  rw [vx, vx, ← map_umap_xl, TangentAnnihilationCoordinates.app_map]
set_option maxSynthPendingDepth 3 in
theorem co_map (i : ι) (j : Fin m) {A B : Type} [CommRing A] [Algebra κ A] [CommRing B] [Algebra κ B]
    (h : A →ₐ[κ] B) (y : D.X₀'.X.P A) (hy : L.KernelAtPlace w D.τ₀.V A y) :
    co D Φ d bV i j B (P.map D.X₀'.X h y) = h (co D Φ d bV i j A y) := by
  have hx : xi D Φ d B (P.map D.X₀'.X h y) = (UniversalMapAdditivity.squareZeroIdealMap Φ h).rTensor d.V (xi D Φ d A y) :=
    xi_eq D w Φ d B _ (kernelAt_map D.τ₀.V w h y hy) _ (by
      rw [← tau_nat d (umap Φ h) (SquareZeroFreeIdeal Φ A) (SquareZeroFreeIdeal Φ B) (squareZeroFreeIdeal_mul_self Φ A) (squareZeroFreeIdeal_mul_self Φ B) (UniversalMapAdditivity.squareZeroIdealMap Φ h) (fun a => rfl), tau_xi D w Φ d A y hy, map_umap_vx])
  rw [co, co, hx, equiv_rTensor]
  exact UniversalMapAdditivity.snd_umap Φ h _ j
end
section
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ}
  {κ : Type} [Field κ] [IsAlgClosed κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M]
  {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} (D : SquareZeroDeformation L X) (w : W) {m : ℕ} (Φ : M →ₗ[κ] (Fin m → κ)) (d : X.X.Lie)
  {ι : Type} [DecidableEq ι] (bV : Module.Basis ι (TrivSqZeroExt κ M) d.V)
theorem co_tan (I : Ideal (TrivSqZeroExt κ M)) (hT : D.KillsTangentKernel w I)
    (hIU : ∀ (A : Type) [CommRing A] [Algebra κ A], I ≤ RingHom.ker (algebraMap (TrivSqZeroExt κ M) (SquareZeroFreeExtension Φ A)))
    (i : ι) (j : Fin m) (y : D.X₀'.X.P (DualNumber κ)) (hy : L.KernelAtPlace w D.τ₀.V _ y) :
    co D Φ d bV i j (DualNumber κ) y = 0 := by
  have hv : vx D Φ (DualNumber κ) y = 0 :=
    hT (SquareZeroFreeExtension Φ (DualNumber κ)) (xl D Φ _ y) y (squareZeroFreeInl Φ _) (hIU _) (by rw [← val_kE, kE_xl_eq_yU]; rfl) hy
  have h0 : xi D Φ d (DualNumber κ) y = 0 := xi_eq D w Φ d _ y hy 0 (by rw [AddMonoidHom.map_zero, hv])
  rw [co, h0, LinearEquiv.map_zero]
  rfl
def AddCoreK : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (l : ℕ), l.Prime → (l : κ) = 0 → ∀ (g r : ℕ) (Y : AbS κ g)
  (G : PointSubfunctor Y), G.IsGrp → Ord Y G (l ^ r) → l ^ (r - 1) ≤ Nat.card {x : Y.P κ // G κ x} →
  ∀ (f : ∀ (A : Type) [CommRing A] [Algebra κ A], Y.P A → A),
  (∀ (A A' : Type) [CommRing A] [Algebra κ A] [CommRing A'] [Algebra κ A'] (h : A →ₐ[κ] A') (x : Y.P A), G A x →
    f A' (P.map Y h x) = h (f A x)) →
  (∀ (A : Type) [CommRing A] [Algebra κ A] (x y : Y.P A), G A x → G A y → f A (x + y) = f A x + f A y) →
  (∀ x : Y.P (DualNumber κ), G _ x → f _ x = 0) →
  ∀ (A : Type) [CommRing A] [Algebra κ A] (x : Y.P A), G A x → f A x = 0
include d bV in
theorem vx_eq_zero_of_mem_kernel (hc : AddCoreK) (hl : (L.l : κ) = 0) (ho : Ord D.X₀'.X (L.KernelAtPlace w D.τ₀.V) (L.l ^ Rank.r))
    (hp : L.l ^ (Rank.r - 1) ≤ Nat.card {y : D.X₀'.X.P κ // L.KernelAtPlace w D.τ₀.V κ y})
    (I : Ideal (TrivSqZeroExt κ M)) (hT : D.KillsTangentKernel w I)
    (hIU : ∀ (A : Type) [CommRing A] [Algebra κ A], I ≤ RingHom.ker (algebraMap (TrivSqZeroExt κ M) (SquareZeroFreeExtension Φ A)))
    (A : Type) [CommRing A] [Algebra κ A] (y : D.X₀'.X.P A) (hy : L.KernelAtPlace w D.τ₀.V A y) : vx D Φ A y = 0 := by
  have hco : ∀ i j, co D Φ d bV i j A y = 0 := fun i j =>
    hc κ L.l L.prime hl g Rank.r D.X₀'.X (L.KernelAtPlace w D.τ₀.V) (IwahoriModel.ModuliPoints.OrdinaryEtalePointCount.isGrp_kernelAt L w D.τ₀.V) ho hp
      (fun A _ _ y => co D Φ d bV i j A y) (fun A A' _ _ _ _ h x hx => co_map D w Φ d bV i j h x hx)
      (fun A _ _ x y hx hy => co_add D w Φ d bV i j A x y hx hy) (fun x hx => co_tan D w Φ d bV I hT hIU i j x hx) A y hy
  have hxi : xi D Φ d A y = 0 := by
    apply (TensorProduct.equivFinsuppOfBasisRight bV).injective
    rw [LinearEquiv.map_zero]
    refine Finsupp.ext fun i => ?_
    apply Subtype.ext
    apply TrivSqZeroExt.ext
    · exact ((mem_squareZeroFreeIdeal Φ A _).1 (TensorProduct.equivFinsuppOfBasisRight bV (xi D Φ d A y) i).2).trans rfl
    · funext j; exact (hco i j).trans rfl
  rw [← tau_xi D w Φ d A y hy, hxi, AddMonoidHom.map_zero]
end
end UniversalMapAdditivity
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace UnitaryVanishing
namespace TorsionBaseChange
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
section places
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
theorem w_ne (L : SplitPlaceIdempotents O W) : Nonempty W := by
  by_contra hW
  rw [not_nonempty_iff] at hW
  obtain ⟨b, hb⟩ := L.e_sum
  rw [Finset.univ_eq_empty, Finset.sum_empty] at hb
  have h1 : ∀ y : O, y = ((L.l : ℤ)) • (y * -b) := fun y => by
    rw [zsmul_eq_mul, Int.cast_natCast]; linear_combination (-y) * hb
  let B := Module.Free.chooseBasis ℤ O
  obtain ⟨i, hi⟩ : ∃ i, B.repr 1 i ≠ 0 := by
    by_contra hc; push Not at hc
    have : B.repr 1 = 0 := Finsupp.ext hc
    exact one_ne_zero (B.repr.injective (this.trans (map_zero _).symm))
  have h2 := congrArg (fun y => B.repr y i) (h1 (B i))
  simp only [Module.Basis.repr_self, Finsupp.single_eq_same, map_zsmul, Finsupp.smul_apply, smul_eq_mul] at h2
  have h3 : ((L.l : ℤ)) ∣ 1 := ⟨_, h2⟩
  have h4 := Int.eq_one_of_dvd_one (by positivity) h3
  exact L.prime.one_lt.ne' (by exact_mod_cast h4)
end places
section geo
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M]
  [IsCentralScalar κ M] {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} (D : SquareZeroDeformation L X)
theorem mk_z {Z : AbelianSchemeWithAction O (DualNumber κ) g} {zk : Z.X.A ⟶ D.X₀'.X.A} (hZ : IsActionBaseChange (algebraMap κ (DualNumber κ)) D.X₀' Z zk)
    (φ : TrivSqZeroExt κ M →+* DualNumber κ) (hφ : φ.comp (inT κ M) = algebraMap κ (DualNumber κ)) :
    ∃ z : Z.X.A ⟶ D.X'.X.A, z ≫ D.k = zk ∧ IsActionBaseChange φ D.X' Z z ∧ z ≫ D.X'.X.f = Z.X.f ≫ spm φ := by
  have w : zk ≫ D.X₀'.X.f = (Z.X.f ≫ spm φ) ≫ spm (inT κ M) := by
    rw [hZ.bc.pb.w, Category.assoc, ← specMap_comp₂₈, hφ]
  refine ⟨D.isBaseChange₂.bc.pb.lift zk (Z.X.f ≫ spm φ) w, D.isBaseChange₂.bc.pb.lift_fst _ _ _, ⟨?_, fun b => ?_⟩,
    D.isBaseChange₂.bc.pb.lift_snd _ _ _⟩
  · exact IsBC.cancel D.isBaseChange₂.bc (by rw [D.isBaseChange₂.bc.pb.lift_fst, hφ]; exact hZ.bc) (D.isBaseChange₂.bc.pb.lift_snd _ _ _)
  · refine D.isBaseChange₂.bc.pb.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, D.isBaseChange₂.bc.pb.lift_fst, D.isBaseChange₂.lin b, ← Category.assoc,
        D.isBaseChange₂.bc.pb.lift_fst, hZ.lin b]
    · rw [Category.assoc, Category.assoc, D.isBaseChange₂.bc.pb.lift_snd, Hom.over, ← Category.assoc, Hom.over,
        D.isBaseChange₂.bc.pb.lift_snd]
theorem red_x (φ : TrivSqZeroExt κ M →+* DualNumber κ) (hφ : (fsT κ κ).comp φ = fsT κ M) {X₁ : AbelianSchemeWithAction O (DualNumber κ) g}
    {e₁ : X₁.X.A ⟶ X.X.A} (h₁ : IsActionBaseChange φ X X₁ e₁) : ∃ a, IsActionBaseChange (fsT κ κ) X₁ D.X₀ a ∧ a ≫ e₁ = D.e₀ := by
  have w : D.e₀ ≫ X.X.f = (D.X₀.X.f ≫ spm (fsT κ κ)) ≫ spm φ := by
    rw [D.bc₀.bc.pb.w, Category.assoc, ← specMap_comp₂₈, hφ]
  refine ⟨h₁.bc.pb.lift D.e₀ (D.X₀.X.f ≫ spm (fsT κ κ)) w, ⟨?_, fun b => ?_⟩, h₁.bc.pb.lift_fst _ _ _⟩
  · exact IsBC.cancel h₁.bc (by rw [h₁.bc.pb.lift_fst, hφ]; exact D.bc₀.bc) (h₁.bc.pb.lift_snd _ _ _)
  · refine h₁.bc.pb.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, h₁.bc.pb.lift_fst, h₁.lin b, ← Category.assoc,
        h₁.bc.pb.lift_fst, D.bc₀.lin b]
    · rw [Category.assoc, Category.assoc, h₁.bc.pb.lift_snd, Hom.over, ← Category.assoc, Hom.over,
        h₁.bc.pb.lift_snd]
theorem mono_e₀ : Mono D.e₀ := by
  haveI := DeformationMap.mono_fs (κ := κ) (M := M)
  exact D.bc₀.bc.pb.mono_fst_of_mono
end geo
section kill
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M]
  [IsCentralScalar κ M] {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} (D : SquareZeroDeformation L X)
theorem alT_zero : alT (0 : M →ₗ[κ] κ) = (algebraMap κ (DualNumber κ)).comp (fsT κ M) :=
  RingHom.ext fun y => by ext <;> simp [alT, TrivSqZeroExt.algebraMap_eq_inl]
theorem alT_comp_inT (l : M →ₗ[κ] κ) : (alT l).comp (inT κ M) = algebraMap κ (DualNumber κ) :=
  RingHom.ext fun a => by ext <;> simp [alT, TrivSqZeroExt.algebraMap_eq_inl]
theorem kill_le (l : M →ₗ[κ] κ) {X₁ X₂ : AbelianSchemeWithAction O (DualNumber κ) g} {e₁ : X₁.X.A ⟶ X.X.A} {e₂ : X₂.X.A ⟶ X.X.A}
    (h₁ : IsActionBaseChange (alT l) X X₁ e₁) (h₂ : IsActionBaseChange (alT 0) X X₂ e₂) {Z : AbelianSchemeWithAction O (DualNumber κ) g} {zk : Z.X.A ⟶ D.X₀'.X.A}
    (hZ : IsActionBaseChange (algebraMap κ (DualNumber κ)) D.X₀' Z zk) {z₁ : Z.X.A ⟶ D.X'.X.A} (hz1k : z₁ ≫ D.k = zk)
    (hz1f : z₁ ≫ D.X'.X.f = Z.X.f ≫ spm (alT l)) {V₁ : Hom Z.X X₁.X} {V₂ : Hom Z.X X₂.X}
    (hV₁ : Hom.m V₁ ≫ e₁ = z₁ ≫ Hom.m D.τ.V) (hV₂ : Hom.m V₂ ≫ e₂ = zk ≫ D.s ≫ Hom.m D.τ.V) (w : W)
    (hk : D.KillsConstantKernel₂ w (linearFormKerIdeal l)) : (L.KernelAtPlace w V₂).le (L.KernelAtPlace w V₁) := by
  intro T _ _ y hy
  refine ⟨?_, hy.2⟩
  letI i1 : Algebra (TrivSqZeroExt κ M) T := ((algebraMap (DualNumber κ) T).comp (alT l)).toAlgebra
  letI i2 : Algebra κ T := ((algebraMap (DualNumber κ) T).comp (algebraMap κ (DualNumber κ))).toAlgebra
  haveI t1 : IsScalarTower κ (TrivSqZeroExt κ M) T := IsScalarTower.of_algebraMap_eq fun a => by
    show _ = algebraMap (DualNumber κ) T (alT l (algebraMap κ _ a))
    rw [← RingHom.comp_apply (alT l), alT_comp_inT l]; rfl
  haveI t2 : IsScalarTower κ (DualNumber κ) T := by
    convert IsScalarTower.of_algebraMap_eq (R := κ) (S := DualNumber κ) (A := T) fun a => rfl
  have hker : linearFormKerIdeal l ≤ RingHom.ker (algebraMap (TrivSqZeroExt κ M) T) := fun m hm => by
    have hm' : alT l m = 0 := hm
    refine RingHom.mem_ker.2 ?_
    show algebraMap (DualNumber κ) T (alT l m) = 0
    rw [hm', map_zero]
  have hxw : (y.1 ≫ z₁) ≫ D.X'.X.f = spm (algebraMap (TrivSqZeroExt κ M) T) := by
    rw [Category.assoc, hz1f, ← Category.assoc, y.2, ← specMap_comp₂₈]
  let x : D.X'.X.P T := ⟨y.1 ≫ z₁, hxw⟩
  let x₀ : D.X₀'.X.P T := FiniteSubgroupOrder.bx bcPt_holds hZ.bc T y
  have hx₀ : x₀.1 = y.1 ≫ zk := FiniteSubgroupOrder.algebraPointBaseChange_val bcPt_holds hZ.bc T y
  haveI := TorsionBaseChange.mono_e₀ D
  have hP : L.IsPrimaryPoint D.X₀' w x₀ := (DivisibilityAtPlaceDescent.primaryAt_iff_primaryAt_baseChange L w hZ.bc hZ.lin T y).1 hy.2
  have hV0 : Hom.app D.τ₀.V _ x₀ = 0 := by
    apply Subtype.ext
    apply (cancel_mono D.e₀).1
    have e : y.1 ≫ Hom.m V₂ = (0 : X₂.X.P T).1 := congrArg Subtype.val hy.1
    rw [Hom.app_val, hx₀, Category.assoc, Category.assoc, ← D.sV, ← hV₂, ← Category.assoc, e,
      ZeroDirectionBaseChange.zero_comp_baseChange₂ h₂.bc, ZeroDirectionBaseChange.zero_comp_baseChange₂ D.bc₀.bc]
    exact ZeroDirectionBaseChange.zero_val _ (by rw [← specMap_comp₂₈, ← specMap_comp₂₈, alT_zero])
  have hx₀' : x₀.1 = x.1 ≫ D.k := by rw [hx₀, ← hz1k]; exact (Category.assoc _ _ _).symm
  have hx : Hom.app D.τ.V _ x = 0 := hk T x x₀ hker hx₀' ⟨hV0, hP⟩
  apply Subtype.ext
  refine h₁.bc.pb.hom_ext ?_ ?_
  · have e := congrArg Subtype.val hx
    rw [Hom.app_val, Category.assoc, hV₁, ZeroDirectionBaseChange.zero_comp_baseChange₂ h₁.bc, ← Category.assoc]
    refine e.trans (ZeroDirectionBaseChange.zero_val _ ?_)
    rw [← specMap_comp₂₈]
  · exact (Hom.app V₁ _ y).2.trans (0 : X₁.X.P T).2.symm
end kill
section main
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M]
  [IsCentralScalar κ M] [Module.Finite κ M]
theorem main (K : IwahoriModel.LocalIsogenyCalculus) (hl : (L.l : κ) = 0) (l : M →ₗ[κ] κ) (X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g)
    (c : Cl.Pic X.X.A) (t : ℕ) (D : SquareZeroDeformation L X) (ht : ¬ L.l ∣ t) (hc : IsPol X c t)
    (hk : ∀ u, D.KillsConstantKernel₂ u (linearFormKerIdeal l) ∨ D.KillsConstantKernel₂ (L.c u) (linearFormKerIdeal l)) {X₁ X₂ : AbelianSchemeWithAction O (DualNumber κ) g}
    {e₁ : X₁.X.A ⟶ X.X.A} {e₂ : X₂.X.A ⟶ X.X.A} (h₁ : IsActionBaseChange (alT l) X X₁ e₁) (h₂ : IsActionBaseChange (alT 0) X X₂ e₂) :
    ∃ θ : Hom X₁.X X₂.X, IsIso (Hom.m θ) ∧ IsOrderLinearHom X₁.i X₂.i θ ∧ Mult (Cl.pbc e₁ c) (Cl.pbc e₂ c) θ 1 ∧
      ∀ (X₀ : AbelianSchemeWithAction O κ g) (a : X₀.X.A ⟶ X₁.X.A), IsActionBaseChange (fsT κ κ) X₁ X₀ a → a ≫ Hom.m θ ≫ e₂ = a ≫ e₁ := by
  haveI := DeformationMap.noeth (κ := κ) (M := M)
  haveI := DeformationMap.noeth (κ := κ) (M := κ)
  haveI := TorsionBaseChange.mono_e₀ D
  have hS : (L.l : TrivSqZeroExt κ M) = 0 := DeformationMap.char_S hl
  obtain ⟨Z, zk, hZ⟩ := (K.bc O W L g κ (DualNumber κ) (algebraMap κ (DualNumber κ))).1 D.X₀'
  obtain ⟨z₁, hz1k, hz1, hz1f⟩ := TorsionBaseChange.mk_z D hZ (alT l) (TorsionBaseChange.alT_comp_inT l)
  obtain ⟨z₂, hz2k, hz2, hz2f⟩ := TorsionBaseChange.mk_z D hZ (alT 0) (TorsionBaseChange.alT_comp_inT 0)
  have hz2s : z₂ = zk ≫ D.s := D.isBaseChange₂.bc.pb.hom_ext (by rw [hz2k, Category.assoc, D.sk, Category.comp_id])
    (by rw [hz2f, Category.assoc, D.baseChangeStatement₂.bc.pb.w, ← Category.assoc, hZ.bc.pb.w, Category.assoc, ← specMap_comp₂₈,
      ← TorsionBaseChange.alT_zero])
  obtain ⟨V₁, hV₁⟩ := DivisibilityAtPlaceDescent.exists_baseChange_hom hz1.bc h₁.bc D.τ.V
  obtain ⟨V₂, hV₂⟩ := DivisibilityAtPlaceDescent.exists_baseChange_hom hz2.bc h₂.bc D.τ.V
  obtain ⟨F₁, hF₁⟩ := DivisibilityAtPlaceDescent.exists_baseChange_hom h₁.bc hz1.bc D.τ.F
  obtain ⟨F₂, hF₂⟩ := DivisibilityAtPlaceDescent.exists_baseChange_hom h₂.bc hz2.bc D.τ.F
  have tw := (K.tw O W L g _ hS).2.2 1 X D.X' D.τ
  have FV₁ : Hom.comp F₁ V₁ = L.mul Z 1 := DivisibilityAtPlaceDescent.baseChange_hom_unique hz1.bc
    ((DivisibilityAtPlaceDescent.baseChange_hom_comp hV₁ hF₁).trans (by rw [tw.2.2.1])) (DivisibilityAtPlaceDescent.mul_primePow_commute_baseChange L hz1 1)
  have FV₂ : Hom.comp F₂ V₂ = L.mul Z 1 := DivisibilityAtPlaceDescent.baseChange_hom_unique hz2.bc
    ((DivisibilityAtPlaceDescent.baseChange_hom_comp hV₂ hF₂).trans (by rw [tw.2.2.1])) (DivisibilityAtPlaceDescent.mul_primePow_commute_baseChange L hz2 1)
  have mV : Mult (Cl.pbc D.τ.gA c) c D.τ.V (L.l ^ 1) :=
    ((K.adj _ g X.X D.X'.X c (Cl.pbc D.τ.gA c)).1 D.τ.F D.τ.V (L.l ^ 1) (pow_pos L.prime.pos 1)
      (tw.2.2.2.1 c).1 D.τ.VF).2
  have hc1 : Cl.pbc z₁ (Cl.pbc D.τ.gA c) = Cl.pbc (zk ≫ D.τ₀.gA ≫ D.e₀) c := by
    rw [Cl.picPullback_comp, D.gA, ← Category.assoc, hz1k]
  have hc2 : Cl.pbc z₂ (Cl.pbc D.τ.gA c) = Cl.pbc (zk ≫ D.τ₀.gA ≫ D.e₀) c := by
    rw [Cl.picPullback_comp, D.gA, ← Category.assoc, hz2k]
  have mV₁ := DivisibilityAtPlaceDescent.multiplier_baseChange hz1.bc h₁.bc hV₁ mV
  have mV₂ := DivisibilityAtPlaceDescent.multiplier_baseChange hz2.bc h₂.bc hV₂ mV
  rw [hc1] at mV₁
  rw [hc2] at mV₂
  have q₁ := DivisibilityAtPlaceDescent.isLinearQuasiInvertible_baseChange hz1 h₁ hV₁ tw.2.1
  have q₂ := DivisibilityAtPlaceDescent.isLinearQuasiInvertible_baseChange hz2 h₂ hV₂ tw.2.1
  obtain ⟨Z₀, b, hb⟩ := (K.bc O W L g (DualNumber κ) κ (fsT κ κ)).1 Z
  obtain ⟨a₁, ha₁, ha₁e⟩ := TorsionBaseChange.red_x D (alT l) (ZeroDirectionBaseChange.fsT_comp_alT L l) h₁
  obtain ⟨a₂, ha₂, ha₂e⟩ := TorsionBaseChange.red_x D (alT 0) (ZeroDirectionBaseChange.fsT_comp_alT L 0) h₂
  have hbz : b ≫ z₁ = b ≫ z₂ := by
    refine D.isBaseChange₂.bc.pb.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, hz1k, hz2k]
    · rw [Category.assoc, Category.assoc, hz1f, hz2f, reassoc_of% hb.bc.pb.w, reassoc_of% hb.bc.pb.w, ← specMap_comp₂₈,
        ← specMap_comp₂₈, ZeroDirectionBaseChange.fsT_comp_alT L l, ZeroDirectionBaseChange.fsT_comp_alT L 0]
  have hcomp2 : b ≫ Hom.m V₁ ≫ e₁ = b ≫ Hom.m V₂ ≫ e₂ := by rw [hV₁, hV₂, reassoc_of% hbz]
  obtain ⟨V₁₀, hV₁₀⟩ := DivisibilityAtPlaceDescent.exists_baseChange_hom hb.bc ha₁.bc V₁
  obtain ⟨V₂₀, hV₂₀⟩ := DivisibilityAtPlaceDescent.exists_baseChange_hom hb.bc ha₂.bc V₂
  have e10 : V₁₀ = V₂₀ := Hom.ext' ((cancel_mono D.e₀).1 (by
    conv_lhs => rw [← ha₁e]
    conv_rhs => rw [← ha₂e]
    rw [reassoc_of% hV₁₀, reassoc_of% hV₂₀, hcomp2]))
  have q₁₀ := DivisibilityAtPlaceDescent.isLinearQuasiInvertible_baseChange hb ha₁ hV₁₀ q₁
  have hdeg : ∀ w d d', L.HasKernelDegreeAtPlace w V₁ d → L.HasKernelDegreeAtPlace w V₂ d' → d = d' := fun w d d' hd hd' => by
    have h1 := DivisibilityAtPlaceDescent.degree_baseChange L w hb ha₁ hV₁₀ hd
    have h2 := DivisibilityAtPlaceDescent.degree_baseChange L w hb ha₂ hV₂₀ hd'
    rw [← e10] at h2
    exact (K.dg O W L g κ w Z₀ D.X₀ D.X₀ V₁₀ q₁₀).2.1 d d' h1 h2
  have key : ∀ w, D.KillsConstantKernel₂ w (linearFormKerIdeal l) → L.Eqv w V₁ V₂ := fun w hkw => by
    have hle := TorsionBaseChange.kill_le D l h₁ h₂ hZ hz1k hz1f hV₁ (by rw [hV₂, hz2s, Category.assoc]) w hkw
    have dv21 : L.DividesAtPlace w V₂ V₁ :=
      ((K.dv O W L g (DualNumber κ)).2.2.2.2.2 w Z X₂ X₁ V₂ V₁ q₂ q₁.1).1.2 hle
    obtain ⟨d₂, hd₂⟩ := (K.dg O W L g (DualNumber κ) w Z X₂ X₁ V₂ q₂).1
    obtain ⟨d₁, hd₁⟩ := (K.dg O W L g (DualNumber κ) w Z X₁ X₂ V₁ q₁).1
    have := (K.dg O W L g (DualNumber κ) w Z X₂ X₁ V₂ q₂).2.2.2.1 V₁ d₂ d₁ q₁ hd₂ hd₁ dv21
    exact ⟨this.2 (hdeg w d₁ d₂ hd₁ hd₂).symm, dv21⟩
  obtain ⟨w₀⟩ := TorsionBaseChange.w_ne L
  obtain ⟨θ, hiso, hlin, hmult, hθ⟩ := ((K.fw O W L g (DualNumber κ) w₀ 1 t Z X₁ X₂ _ _ _ V₁ V₂ ht
    (DivisibilityAtPlaceDescent.isPolarisation_baseChange h₁ hc) (DivisibilityAtPlaceDescent.isPolarisation_baseChange h₂ hc)).1 F₁ F₂ q₁.1 q₂.1 FV₁ FV₂ mV₁ mV₂).2
    (fun u => (hk u).imp (key u) (key (L.c u)))
  refine ⟨θ, hiso, hlin, hmult, fun X₀ a ha => ?_⟩
  obtain ⟨θ₀, hθ₀⟩ := DivisibilityAtPlaceDescent.exists_baseChange_hom ha.bc ha₂.bc θ
  obtain ⟨ι, hι⟩ := DivisibilityAtPlaceDescent.exists_baseChange_hom ha.bc ha₁.bc (Hom.id X₁.X)
  obtain ⟨V₀, hV₀⟩ := DivisibilityAtPlaceDescent.exists_baseChange_hom hb.bc ha.bc V₁
  have q₀ := DivisibilityAtPlaceDescent.isLinearQuasiInvertible_baseChange hb ha hV₀ q₁
  have hθV : Hom.m V₁ ≫ Hom.m θ = Hom.m V₂ := by rw [← Hom.comp_m, hθ]
  have hce : Hom.comp θ₀ V₀ = Hom.comp ι V₀ := Hom.ext' ((cancel_mono D.e₀).1 (by
    simp only [Hom.comp_m, Category.assoc]
    conv_lhs => rw [← ha₂e]
    conv_rhs => rw [← ha₁e]
    rw [reassoc_of% hθ₀, reassoc_of% hι, reassoc_of% hV₀, Hom.m_id, Category.id_comp,
      reassoc_of% hV₀, reassoc_of% hθV, hcomp2]))
  have hθι : θ₀ = ι := ((K.dv O W L g κ).2.2.2.2.1 Z₀ X₀ D.X₀ V₀ θ₀ ι q₀).1 hce
  rw [← reassoc_of% hθ₀, ha₂e, hθι, ← ha₁e, reassoc_of% hι, Hom.m_id, Category.id_comp]
end main
section tors
variable {g : ℕ}
theorem tors_gen {R K : Type} [CommRing R] [CommRing K] {Y : AbS R g} (f : R →+* K) (hs : Function.Surjective f)
    (hI : RingHom.ker f * RingHom.ker f = ⊥) (N : ℕ) (hN : IsUnit (N : R)) (y : Y.Pt (𝟙 _)) (hy : N • y = 0)
    (hr : spm f ≫ y.1 = spm f ≫ (0 : Y.Pt (𝟙 _)).1) : y = 0 := by
  obtain ⟨d⟩ := (lieEx_holds R g Y).1
  have e0 : 𝟙 (Sp R) ≫ 𝟙 _ = spm (algebraMap R R) := by
    rw [Category.id_comp, Algebra.algebraMap_self, specMap_id₁₀]
  let res := Pt.res Y (𝟙 _) e0
  have hres : ∀ z, (res z).1 = z.1 := fun z => Category.id_comp _
  suffices h : res y = 0 by
    apply Subtype.ext
    rw [← hres y, h, ← map_zero res, hres]
  let I := RingHom.ker f
  let eq := RingHom.quotientKerEquivOfSurjective hs
  have hmk : (Ideal.Quotient.mkₐ R I).toRingHom = (eq.symm : K →+* _).comp f :=
    RingHom.ext fun x => by
      apply eq.injective
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Ideal.Quotient.mkₐ_eq_mk, RingHom.coe_comp,
        Function.comp_apply, RingEquiv.apply_symm_apply, eq]
      rfl
  have hred : P.map Y (Ideal.Quotient.mkₐ R I) (res y) = 0 := by
    rw [← map_zero (P.map Y (Ideal.Quotient.mkₐ R I)), ← map_zero res]
    apply Subtype.ext
    show spm _ ≫ (res y).1 = spm _ ≫ (res 0).1
    rw [hres, hres, hmk, specMap_comp₂₈, Category.assoc, Category.assoc, hr]
  obtain ⟨v, hv⟩ := (d.range R I hI (res y)).2 hred
  have hNv : N • v = 0 := d.inj R I hI (by rw [map_nsmul, hv, ← map_nsmul, hy, map_zero, map_zero])
  have hv0 : v = 0 := by
    rw [← Nat.cast_smul_eq_nsmul R] at hNv
    exact (hN.smul_left_cancel).1 (hNv.trans (smul_zero _).symm)
  rw [← hv, hv0, map_zero]
theorem sq_ker {κ : Type} [Field κ] : RingHom.ker (fsT κ κ) * RingHom.ker (fsT κ κ) = ⊥ := by
  rw [eq_bot_iff]
  refine Ideal.mul_le.2 fun x hx y hy => ?_
  have hx' : x.fst = 0 := hx
  have hy' : y.fst = 0 := hy
  rw [Ideal.mem_bot]
  ext <;> simp [hx', hy']
end tors
section fin
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M]
  [IsCentralScalar κ M] [Module.Finite κ M]
theorem nsmul_eq_zero_of_baseChange {R R' : Type} [CommRing R] [CommRing R'] {φ : R →+* R'} {X : AbS R g} {X' : AbS R' g}
    {a : X'.A ⟶ X.A} (h : IsBC φ X X' a) (x' : X'.Pt (𝟙 _)) (x : X.Pt (𝟙 _)) (hx : x'.1 ≫ a = spm φ ≫ x.1)
    (N : ℕ) (hN : N • x = 0) : N • x' = 0 := by
  have e1 : UnitaryAlgebraSetting.toB h (𝟙 _) x' = Pt.res X (spm φ) (by rw [Category.id_comp, Category.comp_id]) x := Subtype.ext hx
  have e2 : UnitaryAlgebraSetting.toB h (𝟙 _) (N • x') = UnitaryAlgebraSetting.toB h (𝟙 _) 0 := by
    rw [map_nsmul, e1, ← map_nsmul, hN, map_zero, map_zero]
  apply Subtype.ext
  refine h.pb.hom_ext (congrArg Subtype.val e2) ?_
  exact (N • x').2.trans (0 : X'.Pt (𝟙 _)).2.symm
theorem deformation_constant_of_killC (K : IwahoriModel.LocalIsogenyCalculus) (hl : (L.l : κ) = 0) (l : M →ₗ[κ] κ) (X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g)
    (c : Cl.Pic X.X.A) (t : ℕ) (D : SquareZeroDeformation L X) (ht : ¬ L.l ∣ t) (hc : IsPol X c t)
    (hk : ∀ u, D.KillsConstantKernel₂ u (linearFormKerIdeal l) ∨ D.KillsConstantKernel₂ (L.c u) (linearFormKerIdeal l)) : Cst X c l := by
  haveI := DeformationMap.noeth (κ := κ) (M := κ)
  intro X₁ X₂ e₁ e₂ h₁ h₂
  obtain ⟨θ, hiso, hlin, hmult, h4⟩ := TorsionBaseChange.main L K hl l X c t D ht hc hk h₁ h₂
  refine ⟨θ, hiso, hlin, hmult, h4, fun N x x₁ x₂ hN hNx hx1 hx2 => ?_⟩
  have f1 : x₁.1 ≫ e₁ ≫ X.X.f = spm (alT l) := by rw [h₁.bc.pb.w, ← Category.assoc, x₁.2, Category.id_comp]
  have f2 : x₂.1 ≫ e₂ ≫ X.X.f = spm (alT 0) := by rw [h₂.bc.pb.w, ← Category.assoc, x₂.2, Category.id_comp]
  rw [f1] at hx1
  rw [f2] at hx2
  obtain ⟨X₀, a, ha⟩ := (K.bc O W L g (DualNumber κ) κ (fsT κ κ)).1 X₁
  have wp : (spm (fsT κ κ) ≫ x₁.1) ≫ X₁.X.f = 𝟙 _ ≫ spm (fsT κ κ) := by
    rw [Category.assoc, x₁.2, Category.comp_id, Category.id_comp]
  have hp := ha.bc.pb.lift_fst (spm (fsT κ κ) ≫ x₁.1) (𝟙 _) wp
  let res := Pt.res X₂.X (spm (fsT κ κ)) (rfl : spm (fsT κ κ) ≫ 𝟙 _ = _)
  have hres : res (Hom.app θ _ x₁) = res x₂ := by
    apply Subtype.ext
    refine h₂.bc.pb.hom_ext ?_ ?_
    · show (spm (fsT κ κ) ≫ x₁.1 ≫ Hom.m θ) ≫ e₂ = (spm (fsT κ κ) ≫ x₂.1) ≫ e₂
      simp only [Category.assoc]
      rw [← reassoc_of% hp, h4 X₀ a ha, reassoc_of% hp, hx1, hx2, ← Category.assoc, ← Category.assoc, ← specMap_comp₂₈,
        ← specMap_comp₂₈, ZeroDirectionBaseChange.fsT_comp_alT L l, ZeroDirectionBaseChange.fsT_comp_alT L 0]
    · exact (res (Hom.app θ _ x₁)).2.trans (res x₂).2.symm
  have hu : IsUnit (N : DualNumber κ) := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    exact (isUnit_iff_ne_zero).2 (by simpa using hN)
  have hN1 := nsmul_eq_zero_of_baseChange h₁.bc x₁ x hx1 N hNx
  have hN2 := nsmul_eq_zero_of_baseChange h₂.bc x₂ x hx2 N hNx
  have hy : N • (Hom.app θ _ x₁ - x₂) = 0 := by rw [nsmul_sub, ← map_nsmul, hN1, hN2, map_zero, sub_zero]
  have hr0 : res (Hom.app θ _ x₁ - x₂) = 0 := by rw [map_sub, hres, sub_self]
  have hr : spm (fsT κ κ) ≫ (Hom.app θ _ x₁ - x₂).1 = spm (fsT κ κ) ≫ (0 : X₂.X.Pt (𝟙 _)).1 :=
    (congrArg Subtype.val hr0).trans (congrArg Subtype.val (map_zero res)).symm
  exact sub_eq_zero.1 (tors_gen (fsT κ κ) (fun z => ⟨TrivSqZeroExt.inl z, rfl⟩) sq_ker N hu _ hy hr)
end fin
end TorsionBaseChange
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryVanishing
namespace DeformationConstancy
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
section deformation_constant_of_killC
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M]
  [IsCentralScalar κ M] [Module.Finite κ M]
theorem deformation_constant_of_killC (K : IwahoriModel.LocalIsogenyCalculus) (hl : (L.l : κ) = 0) (hD : DeformationDataExists) (l : M →ₗ[κ] κ) (X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g)
    (c : Cl.Pic X.X.A) (t : ℕ) (D : SquareZeroDeformation L X) (ht : ¬ L.l ∣ t) (hc : IsPol X c t)
    (hk : ∀ u, D.KillsConstantKernel₂ u (linearFormKerIdeal l) ∨ D.KillsConstantKernel₂ (L.c u) (linearFormKerIdeal l)) : Cst X c l :=
  TorsionBaseChange.deformation_constant_of_killC L K hl l X c t D ht hc hk
end deformation_constant_of_killC
end DeformationConstancy
open IwahoriModel (Rank)
variable [Rank]
theorem smC (K : IwahoriModel.LocalIsogenyCalculus) (hD : DeformationDataExists) : SmC := by
  intro O _ _ _ _ _ W _ L g κ _ _ M _ _ _ _ _ hl l X c
  refine ⟨fun t D ht hc hk => DeformationConstancy.deformation_constant_of_killC L K hl hD l X c t D ht hc hk, fun D u hC => ZeroDirectionBaseChange.killC_kerI_of_cst L K l X c D u hC, ?_⟩
  intro Y c' f X₁ X₂ Y₁ Y₂ e₁ e₂ e₁' e₂' θ θ' f₁ f₂ _ _ _ h2' hθ hθ' hf1 hf2
  exact NilpotentKernelHomExt.constant_trivialization_natural L K l f h2' hθ hθ' hf1 hf2
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace AdditivityReduction
open SquareZeroUniversalAlgebra TangentTensorEquiv TangentMapAdditive UniversalMapAdditivity
theorem smK_of_addCoreK (K : LocalIsogenyCalculus) (rk : RkCalc) (hc : AddCoreK) : SmK := by
  intro O _ _ _ _ _ W _ L g κ _ _ M _ _ _ _ _ hl X D w I hR he hT A _ _ _ _ x x₀ hI hx hK
  by_cases hItop : I = ⊤
  · have h1 : (1 : A) = 0 := by
      have := hI (show (1 : TrivSqZeroExt κ M) ∈ I by rw [hItop]; exact Submodule.mem_top)
      rwa [RingHom.mem_ker, map_one] at this
    have : Subsingleton A := subsingleton_of_zero_eq_one h1.symm
    have : IsEmpty (Spec (CommRingCat.of A)) := ⟨fun p => p.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
      (by rw [show (1 : A) = 0 from Subsingleton.elim _ _]; exact p.asIdeal.zero_mem))⟩
    exact Subtype.ext (isInitialOfIsEmpty.hom_ext _ _)
  obtain ⟨m, Φ, e, hIΦ, hE⟩ := coord_ex I hItop
  obtain ⟨d⟩ := (UnitaryShimuraModels.lieEx_holds (TrivSqZeroExt κ M) g X.X).1
  have := isLocalRing_trivSqZeroExt₂ (κ := κ) (M := M)
  have : Module.Free (TrivSqZeroExt κ M) d.V := Module.free_of_flat_of_isLocalRing
  classical
  have ho : Ord D.X₀'.X (L.KernelAtPlace w D.τ₀.V) (L.l ^ Rank.r) := by
    have h := (((rk O W L g κ hl D.X₀).2 hR).2.2 w 1 D.X₀' D.τ₀).2.1
    rw [mul_one] at h
    exact h
  have hp : L.l ^ (Rank.r - 1) ≤ Nat.card {y : D.X₀'.X.P κ // L.KernelAtPlace w D.τ₀.V κ y} := by
    rw [← IwahoriModel.ModuliPoints.OrdinaryEtalePointCount.card_V L K hl D.τ₀]
    exact he
  have hv := vx_eq_zero_of_mem_kernel D w Φ d (Module.Free.chooseBasis (TrivSqZeroExt κ M) d.V) hc hl ho hp I hT
    (fun B _ _ => sig_kill Φ I hIΦ B) A x₀ hK
  let ψ := psi Φ I hI e hE
  have hid : (ψ.restrictScalars κ).comp (squareZeroFreeInl Φ A) = AlgHom.id κ A := AlgHom.ext fun a => psi_inl Φ I hI e hE a
  have hx' : P.map D.X'.X ψ (xl D Φ A x₀) = x := by
    apply injective_kE D A
    apply Subtype.ext
    rw [kE_map_algHom, kE_xl_eq_yU, yU, ← TangentAnnihilationCoordinates.map_comp, hid, val_kE, ← hx]
    show spm ((AlgHom.id κ A).toRingHom) ≫ x₀.1 = x₀.1
    rw [show spm ((AlgHom.id κ A).toRingHom) = 𝟙 _ by simp [spm], Category.id_comp]
  rw [← hx', TangentAnnihilationCoordinates.app_map]
  show P.map X.X ψ (vx D Φ A x₀) = 0
  rw [hv, map_zero]
end AdditivityReduction
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace TranslationInvariantDerivation
section
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M]
  [IsCentralScalar κ M] {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g}
theorem order_verschiebung_kernel (rk : RkCalc) (hl : (L.l : κ) = 0) (D : SquareZeroDeformation L X) (w : W) (hR : L.HasHeightAndDimension D.X₀) :
    Ord D.X₀'.X (L.KernelAtPlace w D.τ₀.V) (L.l ^ Rank.r) := by
  have h := (((rk O W L g κ hl D.X₀).2 hR).2.2 w 1 D.X₀' D.τ₀).2.1
  rw [mul_one] at h
  exact h
theorem pow_le_card_verschiebung_kernel (K : LocalIsogenyCalculus) (hl : (L.l : κ) = 0) (D : SquareZeroDeformation L X) (w : W) (he : L.l ^ (Rank.r - 1) ≤ primaryTorsionPointCard L w D.X₀ κ) :
    L.l ^ (Rank.r - 1) ≤ Nat.card {y : D.X₀'.X.P κ // L.KernelAtPlace w D.τ₀.V κ y} := by
  rw [← IwahoriModel.ModuliPoints.OrdinaryEtalePointCount.card_V L K hl D.τ₀]
  exact he
theorem lift_pt (D : SquareZeroDeformation L X) (A : Type) [CommRing A] [Algebra (TrivSqZeroExt κ M) A] [Algebra κ A]
    [IsScalarTower κ (TrivSqZeroExt κ M) A] (x₀ : D.X₀'.X.P A) :
    ∃ x : D.X'.X.P A, x₀.1 = x.1 ≫ D.k ∧ ∀ x' : D.X'.X.P A, x₀.1 = x'.1 ≫ D.k → x' = x := by
  obtain ⟨e, he⟩ := UnitaryShimuraModels.bcPt_holds κ (TrivSqZeroExt κ M) (inT κ M) g D.X₀'.X D.X'.X D.k D.isBaseChange₂.bc (Sp A)
    (spm (algebraMap (TrivSqZeroExt κ M) A))
  have ht : spm (algebraMap (TrivSqZeroExt κ M) A) ≫ spm (inT κ M) = spm (algebraMap κ A) := by
    rw [spm, spm, spm, ← Spec.map_comp, ← CommRingCat.ofHom_comp, IsScalarTower.algebraMap_eq κ (TrivSqZeroExt κ M) A]
  let y : D.X₀'.X.Pt (spm (algebraMap (TrivSqZeroExt κ M) A) ≫ spm (inT κ M)) := ⟨x₀.1, by rw [ht]; exact x₀.2⟩
  refine ⟨e.symm y, ?_, fun x' hx' => ?_⟩
  · rw [← he, AddEquiv.apply_symm_apply]
  · apply e.injective
    rw [AddEquiv.apply_symm_apply]
    exact Subtype.ext (by rw [he]; exact hx'.symm)
theorem zero_val {R : Type} [CommRing R] {g' : ℕ} (Z : AbS R g') {T : SmallScheme₄} {t₁ t₂ : T ⟶ Sp R} (h : t₁ = t₂) :
    (0 : Z.Pt t₁).1 = (0 : Z.Pt t₂).1 := by subst h; rfl
theorem verschiebung_app_eq_zero_of_mem_kernel (D : SquareZeroDeformation L X) (w : W) (Ab : Type) [CommRing Ab] [Algebra (TrivSqZeroExt κ M) Ab] [Algebra κ Ab]
    [IsScalarTower κ (TrivSqZeroExt κ M) Ab] (hM : ∀ m : M, algebraMap (TrivSqZeroExt κ M) Ab (TrivSqZeroExt.inr m) = 0)
    (y : D.X'.X.P Ab) (y₀ : D.X₀'.X.P Ab) (hy : y₀.1 = y.1 ≫ D.k) (hK : L.KernelAtPlace w D.τ₀.V Ab y₀) :
    Hom.app D.τ.V _ y = 0 := by
  have hfac : algebraMap (TrivSqZeroExt κ M) Ab = (algebraMap κ Ab).comp (fsT κ M) := by
    refine RingHom.ext fun z => ?_
    rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq z, map_add, hM, add_zero, RingHom.comp_apply, map_add,
      IsScalarTower.algebraMap_apply κ (TrivSqZeroExt κ M) Ab, TrivSqZeroExt.algebraMap_eq_inl]
    simp
  have hsp : spm (algebraMap κ Ab) ≫ spm (fsT κ M) = spm (algebraMap (TrivSqZeroExt κ M) Ab) := by
    rw [hfac, spm, spm, spm, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hts : y.1 ≫ D.X'.X.f = spm (algebraMap κ Ab) ≫ spm (fsT κ M) := by rw [y.2, hsp]
  have hz := D.baseChangeStatement₂.bc.pb.lift_fst y.1 (spm (algebraMap κ Ab)) hts
  have hz0 : D.baseChangeStatement₂.bc.pb.lift y.1 (spm (algebraMap κ Ab)) hts = y₀.1 := by
    have h2 := congrArg (· ≫ D.k) hz
    simp only [Category.assoc, D.sk, Category.comp_id] at h2
    rw [hy]; exact h2
  rw [hz0] at hz
  obtain ⟨e, he⟩ := UnitaryShimuraModels.bcPt_holds (TrivSqZeroExt κ M) κ (fsT κ M) g X.X D.X₀.X D.e₀ D.bc₀.bc (Sp Ab) (spm (algebraMap κ Ab))
  refine Subtype.ext ?_
  rw [Hom.app_val, ← hz, Category.assoc, D.sV, ← Category.assoc]
  have h1 : y₀.1 ≫ Hom.m D.τ₀.V = (Hom.app D.τ₀.V _ y₀).1 := rfl
  rw [h1, hK.1, ← he, map_zero]
  exact zero_val X.X hsp
end
def AddCore : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (l : ℕ), l.Prime → (l : κ) = 0 → ∀ (g r : ℕ) (Y : AbS κ g)
  (G : PointSubfunctor Y), G.IsGrp → Ord Y G (l ^ r) → l ^ (r - 1) ≤ Nat.card {x : Y.P κ // G κ x} →
  ∀ (f : ∀ (A : Type) [CommRing A] [Algebra κ A], Y.P A → A),
  (∀ (A A' : Type) [CommRing A] [Algebra κ A] [CommRing A'] [Algebra κ A'] (h : A →ₐ[κ] A') (x : Y.P A), G A x →
    f A' (P.map Y h x) = h (f A x)) →
  (∀ (A : Type) [CommRing A] [Algebra κ A] (x y : Y.P A), G A x → G A y → f A (x + y) = f A x + f A y) →
  (∀ x : Y.P (DualNumber κ), G _ x → f _ x = 0) →
  ∀ (A : Type) [CommRing A] [Algebra κ A] (x : Y.P A), G A x → f A x = 0
theorem algCore : AlgCore := FiniteAlgebraTangentBound.algCore_holds
theorem addCore_of (hc : AlgCore) : AddCore := by
  intro κ _ _ l hp hl g r Y G hG hO hN f hnat hadd htan A _ _ x hx
  obtain ⟨B, _, _, u, hfin, hfree, hrk, hrep⟩ := hO
  have hu : G B u := (hrep B u).1.2 ⟨AlgHom.id κ B, by
    show P.map Y (AlgHom.id κ B) u = u
    refine Subtype.ext ?_
    change spm ((AlgHom.id κ B).toRingHom) ≫ u.1 = u.1
    have e : spm ((AlgHom.id κ B).toRingHom) = 𝟙 _ := by
      simp [spm]
    rw [e, Category.id_comp]⟩
  have h0 : f B u = 0 := by
    refine hc κ l hp hl g r Y G hG hN B u hfin hfree hrk hrep (f B u) (fun h => ?_) (fun A _ _ h₁ h₂ h₃ e => ?_)
    · rw [← hnat B _ h u hu]; exact htan _ ((hrep _ _).1.2 ⟨h, rfl⟩)
    · rw [← hnat B A h₁ u hu, ← hnat B A h₂ u hu, ← hnat B A h₃ u hu, e]
      exact hadd A _ _ ((hrep _ _).1.2 ⟨h₁, rfl⟩) ((hrep _ _).1.2 ⟨h₂, rfl⟩)
  obtain ⟨h, rfl⟩ := (hrep A x).1.1 hx
  rw [hnat B A h u hu, h0, map_zero]
theorem addCore : AddCore := addCore_of algCore
theorem red (K : LocalIsogenyCalculus) (rk : RkCalc) (hc : AddCore) : SmK := AdditivityReduction.smK_of_addCoreK K rk hc
end TranslationInvariantDerivation
theorem smK (K : IwahoriModel.LocalIsogenyCalculus) (rk : IwahoriModel.RkCalc) : SmK := TranslationInvariantDerivation.red K rk TranslationInvariantDerivation.addCore
end UnitaryVanishing
end
end
