import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineClasses.DivisibilityPieces
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineClasses.Statement
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineClasses.LinearFormProducts
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.GradedRings.HomogeneousPrimeAvoidance
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineComparison.Main
section
namespace EichlerShimuraIwahori.MatchingIdempotentVanishing
open EichlerShimuraIwahori.IdempotentPieceDecomposition EichlerShimuraIwahori.GoodPiecePowerLift
variable {A : Type} [CommRing A] {b : ℕ} {S S' : Type} [Fintype S] [Fintype S']
theorem linearFormProductsAgreeModulo_one_of_mvPolynomial {u : A} {l : S → Fin b → A} {l' : S' → Fin b → A}
    (h : (MvPolynomial.C u : MvPolynomial (Option (Fin b)) A) ∣
      ∏ s, (MvPolynomial.X none - ∑ i, MvPolynomial.C (l s i) * MvPolynomial.X (some i)) -
      ∏ s, (MvPolynomial.X none - ∑ i, MvPolynomial.C (l' s i) * MvPolynomial.X (some i))) :
    LinearFormProductsAgreeModulo 1 u l l' := by
  intro B _ f fu _ z t
  obtain ⟨q, hq⟩ := h
  have e := congrArg (MvPolynomial.eval₂Hom f fun o : Option (Fin b) => o.elim z t) hq
  rw [map_sub, map_mul] at e
  simp only [map_prod, map_sub, map_sum, map_mul, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C,
    MvPolynomial.eval₂_X, Option.elim_none, Option.elim_some, fu, zero_mul] at e
  exact sub_eq_zero.1 e
theorem idem_zero {w u e : A} {N : ℕ} (t : PerfectRingCohomology.IsAdicTotallyDisconnectedClosed w) (hN : w ∣ u ^ N)
    (he : IsIdempotentElem e) (hd : u ∣ e) : e = 0 := by
  have := t.cpl
  have hwj : w ∈ (⊥ : Ideal A).jacobson :=
    IsAdicComplete.le_jacobson_bot (Ideal.span {w}) (Ideal.mem_span_singleton_self w)
  have hu : u ∈ (⊥ : Ideal A).jacobson :=
    (Ideal.isRadical_jacobson ⊥) ⟨N, Ideal.mem_of_dvd _ hN hwj⟩
  obtain ⟨v, rfl⟩ := hd
  obtain ⟨y, hy⟩ := (Ideal.mem_jacobson_bot.1 hu (-v)).exists_right_inv
  have e2 : u * v * (u * v) = u * v := he
  linear_combination (-(u * v)) * hy - y * e2
end EichlerShimuraIwahori.MatchingIdempotentVanishing
namespace EichlerShimuraIwahori
open EichlerShimuraIwahori.IdempotentPieceDecomposition EichlerShimuraIwahori.GoodPiecePowerLift EichlerShimuraIwahori.MatchingIdempotentVanishing
theorem matchT : Match := fun b d => ⟨(d + 1) ^ d, fun A _ w u N S S' _ _ l l' t hw hN hS hS' hd => by
  obtain ⟨k, e, o, g⟩ := (EichlerShimuraIwahori.MatchingCardinality.main t.td t.aic d (Fintype.card S) S S' l l' 1 u 1 rfl hS'
    IsIdempotentElem.one (by simpa using hw) (linearFormProductsAgreeModulo_one_of_mvPolynomial hd)).exists_completeOrthogonalIdempotents_of_piece
  refine ⟨k, e, o, fun r => ?_⟩
  rcases g r with c | ⟨σ, c⟩
  · exact .inl (idem_zero t hN (o.idem r) c)
  · exact .inr ⟨σ, fun s i => (c s i).trans (mul_dvd_mul_left _ (pow_dvd_pow _
      (Nat.pow_le_pow_right (by omega) hS)))⟩⟩
end EichlerShimuraIwahori
end
section
open CategoryTheory AlgebraicGeometry CharactersWithLocalConditions NumberField IsDedekindDomain UnitarySimilitudeShimura
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.DominantMapLocalisationInjective
variable {k : Fld} [NumberField k] (w : HeightOneSpectrum (𝓞 k))

instance isDiscreteValuationRing_integers : IsDiscreteValuationRing (LocalizedIntegers w) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 k) w.ne_bot (LocalizedIntegers w)

def localRingFractionAlgebra : Algebra (LocalizedIntegers w) k := (LocalizedIntegers.toK w).toAlgebra

theorem toK_algebraMap₃ (a : 𝓞 k) : LocalizedIntegers.toK w (algebraMap _ _ a) = algebraMap (𝓞 k) k a := IsLocalization.lift_eq _ _

theorem away (ϖ : LocalizedIntegers w) (hϖ : Irreducible ϖ) : @IsLocalization.Away (LocalizedIntegers w) _ ϖ k _ (localRingFractionAlgebra w) := by
  letI := localRingFractionAlgebra w
  haveI : IsScalarTower (𝓞 k) (LocalizedIntegers w) k := IsScalarTower.of_algebraMap_eq fun a => (toK_algebraMap₃ w a).symm
  haveI : IsFractionRing (LocalizedIntegers w) k :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization w.asIdeal.primeCompl (LocalizedIntegers w) k
  have inj : Function.Injective (algebraMap (LocalizedIntegers w) k) := IsFractionRing.injective (LocalizedIntegers w) k
  refine ⟨fun ⟨_, n, rfl⟩ => ?_, fun z => ?_, fun {x y} h => ⟨1, by rw [inj h]⟩⟩
  · refine IsUnit.mk0 _ fun h => ?_
    exact pow_ne_zero n hϖ.ne_zero (inj (h.trans (map_zero _).symm))
  · obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := LocalizedIntegers w) z
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (nonZeroDivisors.ne_zero hb) hϖ
    refine ⟨⟨a * ↑u⁻¹, ⟨ϖ ^ n, n, rfl⟩⟩, ?_⟩
    have hu : algebraMap (LocalizedIntegers w) k u ≠ 0 := fun h => u.ne_zero (inj (h.trans (map_zero _).symm))
    have hn : algebraMap (LocalizedIntegers w) k (ϖ ^ n) ≠ 0 := fun h =>
      pow_ne_zero n hϖ.ne_zero (inj (h.trans (map_zero _).symm))
    have hu' : algebraMap (LocalizedIntegers w) k u * algebraMap (LocalizedIntegers w) k ↑u⁻¹ = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    simp only [map_mul]
    rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hu hn)]
    linear_combination (-(algebraMap (LocalizedIntegers w) k a) * algebraMap (LocalizedIntegers w) k (ϖ ^ n)) * hu'

theorem isOpenImmersion_genericPoint : IsOpenImmersion (spectrumMap₂ (LocalizedIntegers.toK w)) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (LocalizedIntegers w)
  letI := localRingFractionAlgebra w
  haveI := away w ϖ hϖ
  exact IsOpenImmersion.of_isLocalization (S := k) ϖ

theorem mono_genericPoint : Mono (spectrumMap₂ (LocalizedIntegers.toK w)) := by haveI := isOpenImmersion_genericPoint w; infer_instance

theorem isOpenImmersion_jX {X : SmallScheme₃} {f : X ⟶ Sp (LocalizedIntegers w)} (D : Dat f) : IsOpenImmersion D.jX := by
  haveI := isOpenImmersion_genericPoint w
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) D.pbX.flip inferInstance

theorem isAffineHom_jX {X : SmallScheme₃} {f : X ⟶ Sp (LocalizedIntegers w)} (D : Dat f) : IsAffineHom D.jX :=
  MorphismProperty.of_isPullback (P := @IsAffineHom) D.pbX.flip inferInstance

theorem one_lt_q : 1 < qw w := by
  haveI := w.isMaximal
  haveI : Finite (𝓞 k ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  letI : Field (𝓞 k ⧸ w.asIdeal) := Ideal.Quotient.field _
  exact Finite.one_lt_card

theorem pow_q (e : ℕ) (r : LocalizedIntegers w) : r ^ qw w ^ e - r ∈ IsLocalRing.maximalIdeal (LocalizedIntegers w) := by
  haveI := w.isMaximal
  haveI : Finite (𝓞 k ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  letI : Field (𝓞 k ⧸ w.asIdeal) := Ideal.Quotient.field _
  letI := Fintype.ofFinite (𝓞 k ⧸ w.asIdeal)
  let eq := IsLocalization.AtPrime.equivQuotMaximalIdeal w.asIdeal (LocalizedIntegers w)
  have h1 : ∀ x : LocalizedIntegers w ⧸ IsLocalRing.maximalIdeal (LocalizedIntegers w), x ^ qw w = x := fun x => by
    obtain ⟨y, rfl⟩ := eq.surjective x
    rw [← map_pow, qw, Nat.card_eq_fintype_card, FiniteField.pow_card]
  have h2 : ∀ x : LocalizedIntegers w ⧸ IsLocalRing.maximalIdeal (LocalizedIntegers w), x ^ qw w ^ e = x := fun x => by
    induction e with
    | zero => simp
    | succ e ih => rw [pow_succ, pow_mul, ih, h1]
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, h2, sub_self]

theorem valuationProduct_red {A : Type} [CommRing A] {u : A} (h : PerfectRingCohomology.IsAdicTotallyDisconnectedClosed u) : IsReduced A := by
  have step : ∀ y : A, y ^ 2 = 0 → u ∣ y := fun y hy => by
    obtain ⟨e, he, h1, ⟨c, hc⟩⟩ := h.td.2 y u 1 (by rw [pow_one])
    have h3 : u * (u * (1 - e)) = 0 := by
      have : (1 - e) * u ^ 2 = 0 := by
        have e2 : (1 - e) ^ 2 = 1 - e := by rw [sq, (he.one_sub).eq]
        calc (1 - e) * u ^ 2 = ((1 - e) * u) ^ 2 := by rw [mul_pow, e2]
          _ = y ^ 2 * c ^ 2 := by rw [hc]; ring
          _ = 0 := by rw [hy, zero_mul]
      linear_combination this
    have h4 := h.td.1 _ (h.td.1 _ h3)
    have : e = 1 := by linear_combination -h4
    rw [this, one_mul] at h1; exact h1
  have hn : ∀ x : A, x ^ 2 = 0 → ∀ n, u ^ n ∣ x := fun x hx n => by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨z, rfl⟩ := ih
      have hz : z ^ 2 = 0 := EichlerShimuraIwahori.IntegralClosureLocalization.pow_cancel h.td.1 (2 * n) _ (by rw [← hx]; ring)
      obtain ⟨t, rfl⟩ := step z hz
      exact ⟨t, by ring⟩
  refine (isReduced_iff_pow_one_lt 2 (by norm_num)).2 fun x hx => ?_
  refine IsHausdorff.haus h.cpl.toIsHausdorff x fun n => ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact hn x hx n

theorem domMap {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (h : Function.Injective φ) :
    IsDominant (spectrumMap₂ φ) := by
  refine ⟨?_⟩
  change DenseRange (PrimeSpectrum.comap φ)
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical]
  intro x hx
  rw [RingHom.mem_ker] at hx
  rw [h (hx.trans (map_zero _).symm)]
  exact zero_mem _

theorem loc_inj {A : Type} [CommRing A] {u : A} (h : ∀ x : A, u * x = 0 → x = 0) :
    Function.Injective (algebraMap A (Localization.Away u)) :=
  IsLocalization.injective _ (M := Submonoid.powers u) (by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_iff.2 ⟨fun z hz => EichlerShimuraIwahori.IntegralClosureLocalization.pow_cancel h n z (by simpa [mul_comm] using hz),
      fun z hz => EichlerShimuraIwahori.IntegralClosureLocalization.pow_cancel h n z (by simpa [mul_comm] using hz)⟩)
end EichlerShimuraIwahori.DominantMapLocalisationInjective
end
end
section
open CategoryTheory AlgebraicGeometry CharactersWithLocalConditions NumberField IsDedekindDomain UnitarySimilitudeShimura
set_option linter.style.haveILetI false
noncomputable section
namespace EichlerShimuraIwahori.AffineOpenChartCover
variable {k : Fld} {w : HeightOneSpectrum (𝓞 k)} {X : SmallScheme₃} {f : X ⟶ Sp (LocalizedIntegers w)}

theorem aff_fin (hP : IsProj f) (F : Set X) (hF : F.Finite) : ∃ U : X.Opens, IsAffineOpen U ∧ F ⊆ U := by
  classical
  obtain ⟨M, i, hi, -⟩ := hP
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) (LocalizedIntegers w)) := MvPolynomial.gradedAlgebra
  let S : Finset (Proj (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) (LocalizedIntegers w))) := (hF.image i.base).toFinset
  obtain ⟨n, g, hn, hgn, -, hg⟩ := HomogeneousIdeal.exists_homogeneous_pos_mem_forall_notMem
    (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) (LocalizedIntegers w))) le_rfl
    (S.image fun x => x.asHomogeneousIdeal)
    (fun p hp => by obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hp; exact x.isPrime)
    (fun p hp => by obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hp; exact x.not_irrelevant_le)
  refine ⟨i ⁻¹ᵁ Proj.basicOpen _ g, (Proj.isAffineOpen_basicOpen _ g hgn hn).preimage i, fun z hz => ?_⟩
  show i.base z ∈ Proj.basicOpen _ g
  rw [Proj.mem_basicOpen]
  exact hg _ (Finset.mem_image_of_mem _ (by simpa [S] using ⟨z, hz, rfl⟩))

structure AffineOpenChart (D : Dat f) where
  U' : X.Opens
  U : X.Opens
  h' : IsAffineOpen U'
  h : IsAffineOpen U
  le : ∀ a, (D.c a).c₂ ⁻¹ᵁ U' ≤ (D.c a).c₁ ⁻¹ᵁ U

theorem exists_affineOpenChart_mem (hP : IsProj f) (D : Dat f) (z : X) : ∃ O : AffineOpenChart D, z ∈ O.U' := by
  classical
  haveI := fun a => (D.c a).fin
  let F : Set X := ⋃ a, (D.c a).c₁.base '' ((D.c a).c₂.base ⁻¹' {z})
  have hF : F.Finite := Set.finite_iUnion fun a => ((D.c a).c₂.finite_preimage_singleton z).image _
  obtain ⟨U, hU, hFU⟩ := aff_fin hP F hF
  let K : Set X := ⋃ a, (D.c a).c₂.base '' ((D.c a).c₁.base ⁻¹' (U : Set X)ᶜ)
  have hK : IsClosed K := isClosed_iUnion_of_finite fun a =>
    (D.c a).c₂.isClosedMap _ (U.isOpen.isClosed_compl.preimage (D.c a).c₁.continuous)
  have hzK : z ∉ K := by
    simp only [K, Set.mem_iUnion, Set.mem_image, Set.mem_preimage, Set.mem_compl_iff, not_exists, not_and]
    intro a y hy e
    exact hy (hFU (Set.mem_iUnion.2 ⟨a, y, e, rfl⟩))
  obtain ⟨U', hU', hz, hsub⟩ := exists_isAffineOpen_mem_and_subset (U := ⟨Kᶜ, hK.isOpen_compl⟩) hzK
  refine ⟨⟨U', U, hU', hU, fun a y hy => ?_⟩, hz⟩
  by_contra hy'
  exact hsub hy (Set.mem_iUnion.2 ⟨a, y, hy', rfl⟩)

theorem exists_finite_affineOpenChart_cover {d : ℕ} (hf : SP d f) (D : Dat f) : ∃ (n : ℕ) (C : Fin n → AffineOpenChart D), ∀ z : X, ∃ i, z ∈ (C i).U' := by
  classical
  obtain ⟨M, i, hi, hπ⟩ := hf.2
  haveI : QuasiCompact f := by rw [← hπ]; infer_instance
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  choose O hO using exists_affineOpenChart_mem hf.2 D
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun z => ((O z).U' : Set X)) (fun z => (O z).U'.isOpen)
    fun z _ => Set.mem_iUnion.2 ⟨z, hO z⟩
  refine ⟨t.card, fun j => O (t.equivFin.symm j), fun z => ?_⟩
  obtain ⟨y, hy, hzy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ z))
  exact ⟨t.equivFin ⟨y, hy⟩, by simpa using hzy⟩
end EichlerShimuraIwahori.AffineOpenChartCover
end
end
section
open CategoryTheory AlgebraicGeometry CharactersWithLocalConditions NumberField IsDedekindDomain UnitarySimilitudeShimura
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.SpecMapSmoothLift
open EichlerShimuraIwahori.AffineOpenChartCover

theorem specMap_comp₃ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (φ : B →+* C) (ψ : A →+* B) :
    spectrumMap₂ (φ.comp ψ) = spectrumMap₂ φ ≫ spectrumMap₂ ψ := by
  rw [spectrumMap₂, spectrumMap₂, spectrumMap₂, CommRingCat.ofHom_comp, Spec.map_comp]

theorem specMap_injective {A B : Type} [CommRing A] [CommRing B] {φ ψ : A →+* B} (h : spectrumMap₂ φ = spectrumMap₂ ψ) : φ = ψ := by
  have := Spec.map_inj.1 h
  exact congrArg CommRingCat.Hom.hom this

theorem appLE_congr {X Y : SmallScheme₃} {g₁ g₂ : X ⟶ Y} (h : g₁ = g₂) (U : Y.Opens) (V : X.Opens) (e₁ : V ≤ g₁ ⁻¹ᵁ U)
    (e₂ : V ≤ g₂ ⁻¹ᵁ U) : g₁.appLE U V e₁ = g₂.appLE U V e₂ := by subst h; rfl

theorem spec_hom {A B : Type} [CommRing A] [CommRing B] (g : Sp A ⟶ Sp B) : ∃ φ : B →+* A, g = spectrumMap₂ φ :=
  ⟨(Spec.preimage g).hom, by rw [spectrumMap₂, CommRingCat.ofHom_hom, Spec.map_preimage]⟩

variable {k : Fld} [NumberField k] {w : HeightOneSpectrum (𝓞 k)} {X : SmallScheme₃} {f : X ⟶ Sp (LocalizedIntegers w)} (D : Dat f)
  (O : AffineOpenChart D)

def PreimageOpenOverChart : D.S.Opens := (D.b ≫ D.jX) ⁻¹ᵁ O.U'

theorem isAffineHom_cover_comp_inclusion : IsAffineHom (D.b ≫ D.jX) := by
  haveI := D.fe.1
  haveI := DominantMapLocalisationInjective.isAffineHom_jX w D
  infer_instance

theorem isAffineOpen_preimageOpenOverChart : IsAffineOpen (PreimageOpenOverChart D O) := by haveI := isAffineHom_cover_comp_inclusion D; exact O.h'.preimage _

def chartSectionsMap : Γ(X, O.U') ⟶ Γ(D.S, PreimageOpenOverChart D O) := (D.b ≫ D.jX).appLE O.U' (PreimageOpenOverChart D O) le_rfl

theorem fromSpec_comp_chartSectionsMap : (isAffineOpen_preimageOpenOverChart D O).fromSpec ≫ D.b ≫ D.jX = spectrumMap₂ (chartSectionsMap D O).hom ≫ O.h'.fromSpec := by
  rw [spectrumMap₂, CommRingCat.ofHom_hom]; exact (IsAffineOpen.SpecMap_appLE_fromSpec _ O.h' (isAffineOpen_preimageOpenOverChart D O) _).symm

theorem le_j (a : D.J) : PreimageOpenOverChart D O ≤ D.j a ⁻¹ᵁ ((D.c a).c₂ ⁻¹ᵁ O.U') := fun p hp => by
  show (D.c a).c₂ ((D.j a) p) ∈ O.U'
  have e : (D.c a).c₂ ((D.j a) p) = D.jX (D.b p) := by
    rw [← Scheme.Hom.comp_apply, D.ov a, Scheme.Hom.comp_apply]
  rw [e]; exact hp

theorem le_c (a : D.J) : PreimageOpenOverChart D O ≤ (D.j a ≫ (D.c a).c₁) ⁻¹ᵁ O.U := fun p hp => O.le a (le_j D O a hp)

def chartPullbackSections (a : D.J) : Γ(X, O.U) ⟶ Γ(D.S, PreimageOpenOverChart D O) := (D.j a ≫ (D.c a).c₁).appLE O.U (PreimageOpenOverChart D O) (le_c D O a)

theorem fromSpec_comp_leg_eq (a : D.J) : (isAffineOpen_preimageOpenOverChart D O).fromSpec ≫ D.j a ≫ (D.c a).c₁ = spectrumMap₂ (chartPullbackSections D O a).hom ≫ O.h.fromSpec := by
  rw [spectrumMap₂, CommRingCat.ofHom_hom]; exact (IsAffineOpen.SpecMap_appLE_fromSpec _ O.h (isAffineOpen_preimageOpenOverChart D O) _).symm

theorem integ (a : D.J) (x : Γ(X, O.U)) : (chartSectionsMap D O).hom.IsIntegralElem ((chartPullbackSections D O a).hom x) := by
  haveI := (D.c a).fin
  let V := (D.c a).c₂ ⁻¹ᵁ O.U'
  have hV : IsAffineOpen V := O.h'.preimage _
  let g := (D.j a).appLE V (PreimageOpenOverChart D O) (le_j D O a)
  have e1 : chartPullbackSections D O a = (D.c a).c₁.appLE O.U V (O.le a) ≫ g := by
    rw [Scheme.Hom.appLE_comp_appLE]; rfl
  have e2 : chartSectionsMap D O = (D.c a).c₂.appLE O.U' V le_rfl ≫ g := by
    rw [Scheme.Hom.appLE_comp_appLE, chartSectionsMap]; exact appLE_congr (D.ov a).symm _ _ _ _
  have fin : ((D.c a).c₂.appLE O.U' V le_rfl).hom.Finite := by
    have := (D.c a).c₂.finite_app O.U' O.h'
    rwa [Scheme.Hom.app_eq_appLE] at this
  obtain ⟨p, hp, hpe⟩ := fin.to_isIntegral ((D.c a).c₁.appLE O.U V (O.le a) x)
  refine ⟨p, hp, ?_⟩
  have := congrArg g.hom hpe
  rw [Polynomial.hom_eval₂, map_zero] at this
  rw [e1, e2]; exact this

theorem etale : (chartSectionsMap D O).hom.Etale := by
  haveI := D.fe.2
  haveI := DominantMapLocalisationInjective.isOpenImmersion_jX w D
  exact HasRingHomProperty.appLE @Etale (D.b ≫ D.jX) inferInstance ⟨O.U', O.h'⟩ ⟨PreimageOpenOverChart D O, isAffineOpen_preimageOpenOverChart D O⟩ le_rfl

theorem smooth_of {d : ℕ} (hf : SP d f) {U : X.Opens} (hU : IsAffineOpen U) (s : LocalizedIntegers w →+* Γ(X, U))
    (hs : hU.fromSpec ≫ f = spectrumMap₂ s) : s.Smooth := by
  haveI := hf.1
  haveI : Smooth f := SmoothOfRelativeDimension.smooth d f
  have : Smooth (hU.fromSpec ≫ f) := inferInstance
  rw [hs, spectrumMap₂] at this
  exact HasRingHomProperty.Spec_iff.1 this

theorem lift {T : Type} [CommRing T] (y : Sp T ⟶ D.S) (ρ : Γ(X, O.U') →+* T)
    (h : y ≫ D.b ≫ D.jX = spectrumMap₂ ρ ≫ O.h'.fromSpec) :
    ∃ τ : Γ(D.S, PreimageOpenOverChart D O) →+* T, y = spectrumMap₂ τ ≫ (isAffineOpen_preimageOpenOverChart D O).fromSpec ∧ τ.comp (chartSectionsMap D O).hom = ρ := by
  have hr : Set.range y.base ⊆ Set.range (isAffineOpen_preimageOpenOverChart D O).fromSpec.base := by
    rw [IsAffineOpen.range_fromSpec]
    rintro _ ⟨p, rfl⟩
    show (D.b ≫ D.jX) (y p) ∈ O.U'
    have e : (D.b ≫ D.jX) (y p) = O.h'.fromSpec (spectrumMap₂ ρ p) := by
      rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]
    rw [e]; show _ ∈ (O.U' : Set X); rw [← IsAffineOpen.range_fromSpec O.h']; exact ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ := spec_hom (IsOpenImmersion.lift (isAffineOpen_preimageOpenOverChart D O).fromSpec y hr)
  have fac : y = spectrumMap₂ τ ≫ (isAffineOpen_preimageOpenOverChart D O).fromSpec := by rw [← hτ, IsOpenImmersion.lift_fac]
  refine ⟨τ, fac, specMap_injective ?_⟩
  rw [← cancel_mono O.h'.fromSpec, specMap_comp₃, Category.assoc, ← fromSpec_comp_chartSectionsMap, ← Category.assoc, ← fac, h]
end EichlerShimuraIwahori.SpecMapSmoothLift
end
end
section
open CategoryTheory AlgebraicGeometry CharactersWithLocalConditions NumberField IsDedekindDomain UnitarySimilitudeShimura
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.ChartPointSurjectivity
open EichlerShimuraIwahori.AffineOpenChartCover EichlerShimuraIwahori.SpecMapSmoothLift
variable {k : Fld} [NumberField k] {w : HeightOneSpectrum (𝓞 k)} {X : SmallScheme₃} {f : X ⟶ Sp (LocalizedIntegers w)} (D : Dat f)
  (O : AffineOpenChart D) (sR : LocalizedIntegers w →+* Γ(X, O.U')) (hsR : O.h'.fromSpec ≫ f = spectrumMap₂ sR)
include hsR

theorem chart_point_over_algebraMap (φ : Γ(D.S, PreimageOpenOverChart D O) →+* Qb) (hφ : (φ.comp (chartSectionsMap D O).hom).comp sR = LocalizedIntegers.toQ w) :
    (spectrumMap₂ φ ≫ (isAffineOpen_preimageOpenOverChart D O).fromSpec) ≫ D.b ≫ D.fK = spectrumMap₂ (algebraMap k Qb) := by
  haveI := DominantMapLocalisationInjective.mono_genericPoint w
  rw [← cancel_mono (spectrumMap₂ (LocalizedIntegers.toK w))]
  simp only [Category.assoc]
  rw [← D.pbX.w, ← Category.assoc (D.b), ← Category.assoc (isAffineOpen_preimageOpenOverChart D O).fromSpec, fromSpec_comp_chartSectionsMap, Category.assoc, hsR,
    ← specMap_comp₃, ← specMap_comp₃, ← specMap_comp₃, ← RingHom.comp_assoc, hφ, LocalizedIntegers.toQ]

theorem chart_point_base_eq (φ φ' : Γ(D.S, PreimageOpenOverChart D O) →+* Qb) (h : φ.comp (chartSectionsMap D O).hom = φ'.comp (chartSectionsMap D O).hom) :
    (spectrumMap₂ φ ≫ (isAffineOpen_preimageOpenOverChart D O).fromSpec) ≫ D.b = (spectrumMap₂ φ' ≫ (isAffineOpen_preimageOpenOverChart D O).fromSpec) ≫ D.b := by
  haveI := DominantMapLocalisationInjective.isOpenImmersion_jX w D
  rw [← cancel_mono D.jX]
  simp only [Category.assoc]
  rw [fromSpec_comp_chartSectionsMap, ← Category.assoc, ← Category.assoc (spectrumMap₂ φ'), ← specMap_comp₃, ← specMap_comp₃, h]

theorem exists_lift_point_chartSectionsMap (ψ : Γ(X, O.U') →+* Qb) (hψ : ψ.comp sR = LocalizedIntegers.toQ w) :
    ∃ φ : Γ(D.S, PreimageOpenOverChart D O) →+* Qb, φ.comp (chartSectionsMap D O).hom = ψ := by
  let x := spectrumMap₂ ψ ≫ O.h'.fromSpec
  have hx : x ≫ f = spectrumMap₂ (algebraMap k Qb) ≫ spectrumMap₂ (LocalizedIntegers.toK w) := by
    simp only [x, Category.assoc, hsR]
    rw [← specMap_comp₃, ← specMap_comp₃, hψ, LocalizedIntegers.toQ]
  let xK : Pts D.fK (algebraMap k Qb) := ⟨D.pbX.lift x _ hx, D.pbX.lift_snd _ _ _⟩
  obtain ⟨y, hy⟩ := D.surj xK
  have e : y.1 ≫ D.b ≫ D.jX = spectrumMap₂ ψ ≫ O.h'.fromSpec := by
    rw [← Category.assoc, hy]; exact D.pbX.lift_fst _ _ _
  obtain ⟨τ, -, hτ⟩ := lift D O y.1 ψ e
  exact ⟨τ, hτ⟩

theorem chartPullbackSections_comp_structure (sB : LocalizedIntegers w →+* Γ(X, O.U)) (hsB : O.h.fromSpec ≫ f = spectrumMap₂ sB) (a : D.J) :
    (chartPullbackSections D O a).hom.comp sB = (chartSectionsMap D O).hom.comp sR := by
  apply specMap_injective
  rw [specMap_comp₃, specMap_comp₃, ← hsB, ← hsR, ← Category.assoc, ← fromSpec_comp_leg_eq, ← Category.assoc (spectrumMap₂ _), ← fromSpec_comp_chartSectionsMap]
  simp only [Category.assoc]
  rw [(D.c a).h₁, ← (D.c a).h₂, ← Category.assoc (D.j a), D.ov a, Category.assoc]
end EichlerShimuraIwahori.ChartPointSurjectivity
end
end
section
open CategoryTheory AlgebraicGeometry CharactersWithLocalConditions UnitarySimilitudeShimura
set_option linter.style.haveILetI false
noncomputable section
namespace EichlerShimuraIwahori.FrobeniusPointCongruence
open EichlerShimuraIwahori.SpecMapSmoothLift
variable {A' : Type} [CommRing A'] {p : ℕ} [Fact p.Prime]

theorem existsF (K : ℕ) : ∃ σ : A' →+* A' ⧸ Ideal.span {(p : A')},
    ∀ t, σ t = Ideal.Quotient.mk _ (t ^ p ^ K) := by
  rcases subsingleton_or_nontrivial (A' ⧸ Ideal.span {(p : A')}) with h | h
  · exact ⟨Ideal.Quotient.mk _, fun _ => Subsingleton.elim _ _⟩
  · haveI : CharP (A' ⧸ Ideal.span {(p : A')}) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by
      rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl)
    exact ⟨(iterateFrobenius _ p K).comp (Ideal.Quotient.mk _), fun t => by
      rw [RingHom.comp_apply, iterateFrobenius_def, map_pow]⟩

theorem eq_mod (n : ℕ) (x y : A') (h : (p : A') ∣ (x - y) ^ p ^ n) :
    Ideal.Quotient.mk (Ideal.span {(p : A')}) (x ^ p ^ n) = Ideal.Quotient.mk _ (y ^ p ^ n) := by
  rcases subsingleton_or_nontrivial (A' ⧸ Ideal.span {(p : A')}) with hs | hs
  · exact Subsingleton.elim _ _
  · haveI : CharP (A' ⧸ Ideal.span {(p : A')}) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by
      rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl)
    have : Ideal.Quotient.mk (Ideal.span {(p : A')}) ((x - y) ^ p ^ n) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton.2 h
    rw [map_pow, map_sub, sub_pow_char_pow, sub_eq_zero, ← map_pow, ← map_pow] at this
    exact this

variable {O B : Type} [CommRing O] [CommRing B] (sB : O →+* B) {b : ℕ} (gens : Fin b → B)
  (hext : ∀ {T : Type} [CommRing T] (φ₁ φ₂ : B →+* T), φ₁.comp sB = φ₂.comp sB → (∀ i, φ₁ (gens i) = φ₂ (gens i)) →
    φ₁ = φ₂)
include hext

theorem frobeniusPoint_iff_of_congruent_coords {X : SmallScheme₃} (ι : Sp B ⟶ X) (κ κ' : B →+* A') (q e e' f₀ s : ℕ) (hq : q = p ^ f₀)
    (hO : ∀ r, (p : A') ∣ ((κ (sB r)) ^ q ^ e - (κ' (sB r)) ^ q ^ e') ^ p ^ (f₀ * s))
    (hg : ∀ i, (p : A') ∣ ((κ (gens i)) ^ q ^ e - (κ' (gens i)) ^ q ^ e') ^ p ^ (f₀ * s))
    (z : Sp (A' ⧸ Ideal.span {(p : A')}) ⟶ X) :
    FrPt p (f₀ * e + f₀ * s) (spectrumMap₂ κ ≫ ι) z ↔ FrPt p (f₀ * e' + f₀ * s) (spectrumMap₂ κ' ≫ ι) z := by
  have pw : ∀ (t : A') (e : ℕ), t ^ p ^ (f₀ * e + f₀ * s) = (t ^ q ^ e) ^ p ^ (f₀ * s) := fun t e => by
    rw [← pow_mul, hq, ← pow_mul, ← pow_add]
  have key : ∀ σ σ' : A' →+* A' ⧸ Ideal.span {(p : A')}, (∀ t, σ t = Ideal.Quotient.mk _ (t ^ p ^ (f₀ * e + f₀ * s))) →
      (∀ t, σ' t = Ideal.Quotient.mk _ (t ^ p ^ (f₀ * e' + f₀ * s))) → σ.comp κ = σ'.comp κ' := fun σ σ' h h' =>
    hext _ _ (RingHom.ext fun r => by
      simp only [RingHom.comp_apply, h, h', pw]; exact eq_mod _ _ _ (hO r))
      (fun i => by simp only [RingHom.comp_apply, h, h', pw]; exact eq_mod _ _ _ (hg i))
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨σ', hσ'⟩ := existsF (A' := A') (p := p) (f₀ * e' + f₀ * s)
    exact ⟨σ', hσ', by rw [← Category.assoc, ← Category.assoc, ← specMap_comp₃, ← specMap_comp₃, key σ σ' hσ hσ']⟩
  · rintro ⟨σ', hσ', rfl⟩
    obtain ⟨σ, hσ⟩ := existsF (A' := A') (p := p) (f₀ * e + f₀ * s)
    exact ⟨σ, hσ, by rw [← Category.assoc, ← Category.assoc, ← specMap_comp₃, ← specMap_comp₃, key σ σ' hσ hσ']⟩

open Classical in
theorem sum_zero {X : SmallScheme₃} (ι : Sp B ⟶ X) {J : Type} [Fintype J] (m : J → ℤ) (e : J → ℕ) (κ : J → (B →+* A'))
    (q f₀ s : ℕ) (hq : q = p ^ f₀) (σ : (Σ a, Fin (m a).toNat) ≃ (Σ a, Fin (-m a).toNat))
    (hO : ∀ a a' r, (p : A') ∣ ((κ a (sB r)) ^ q ^ e a - (κ a' (sB r)) ^ q ^ e a') ^ p ^ (f₀ * s))
    (hg : ∀ t i, (p : A') ∣ ((κ t.1 (gens i)) ^ q ^ e t.1 - (κ (σ t).1 (gens i)) ^ q ^ e (σ t).1) ^ p ^ (f₀ * s))
    (z : Sp (A' ⧸ Ideal.span {(p : A')}) ⟶ X) :
    ∑ a, (if FrPt p (f₀ * e a + f₀ * s) (spectrumMap₂ (κ a) ≫ ι) z then m a else 0) = 0 := by
  classical
  exact LinearFormProductCount.count m (fun a => FrPt p (f₀ * e a + f₀ * s) (spectrumMap₂ (κ a) ≫ ι) z) σ fun t =>
    (frobeniusPoint_iff_of_congruent_coords sB gens hext ι (κ t.1) (κ (σ t).1) q (e t.1) (e (σ t).1) f₀ s hq (hO _ _) (hg t) z).symm
end EichlerShimuraIwahori.FrobeniusPointCongruence
end
end
section
open CategoryTheory AlgebraicGeometry CharactersWithLocalConditions NumberField IsDedekindDomain UnitarySimilitudeShimura
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.UniformiserPowerDivisibility
open EichlerShimuraIwahori.AffineOpenChartCover EichlerShimuraIwahori.SpecMapSmoothLift
variable {k : Fld} [NumberField k] {w : HeightOneSpectrum (𝓞 k)} {X : SmallScheme₃} {f : X ⟶ Sp (LocalizedIntegers w)}

theorem gens_of {d : ℕ} (hf : SP d f) {U : X.Opens} (hU : IsAffineOpen U) :
    ∃ (sB : LocalizedIntegers w →+* Γ(X, U)) (_ : hU.fromSpec ≫ f = spectrumMap₂ sB) (b : ℕ) (g : Fin b → Γ(X, U)),
      ∀ {T : Type} [CommRing T] (φ₁ φ₂ : Γ(X, U) →+* T), φ₁.comp sB = φ₂.comp sB → (∀ i, φ₁ (g i) = φ₂ (g i)) →
        φ₁ = φ₂ := by
  obtain ⟨sB, hsB⟩ := spec_hom (hU.fromSpec ≫ f)
  have hs : sB.Smooth := smooth_of hf hU sB hsB
  letI : Algebra (LocalizedIntegers w) Γ(X, U) := sB.toAlgebra
  haveI : Algebra.Smooth (LocalizedIntegers w) Γ(X, U) := hs
  obtain ⟨t, ht⟩ := (inferInstance : Algebra.FiniteType (LocalizedIntegers w) Γ(X, U)).out
  refine ⟨sB, hsB, t.card, fun i => (t.equivFin.symm i).1, fun φ₁ φ₂ h1 h2 => RingHom.ext fun x => ?_⟩
  have hx : x ∈ Algebra.adjoin (LocalizedIntegers w) (t : Set Γ(X, U)) := by rw [ht]; exact Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    have := h2 (t.equivFin ⟨x, hx⟩)
    simpa using this
  | algebraMap r => exact RingHom.congr_fun h1 r
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

theorem p_mem {v : Over k w} {p : ℕ} (hp : (p : Zb) ∈ v.P) : (p : LocalizedIntegers w) ∈ IsLocalRing.maximalIdeal (LocalizedIntegers w) := by
  have h1 : (p : 𝓞 k) ∈ w.asIdeal := by
    rw [v.ov, Ideal.mem_comap, map_natCast]; exact hp
  have := (IsLocalization.AtPrime.to_map_mem_maximal_iff (LocalizedIntegers w) w.asIdeal (p : 𝓞 k)).2 h1
  simpa using this

theorem p_ne {p : ℕ} [Fact p.Prime] : (p : LocalizedIntegers w) ≠ 0 := by
  intro h
  have := congrArg (LocalizedIntegers.toK w) h
  rw [map_natCast, map_zero] at this
  exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast this)

theorem pNpow {v : Over k w} {p : ℕ} [Fact p.Prime] (hp : (p : Zb) ∈ v.P) (ϖ : LocalizedIntegers w) (hϖ : Irreducible ϖ) :
    ∃ (N : ℕ) (u : (LocalizedIntegers w)ˣ), 1 ≤ N ∧ (p : LocalizedIntegers w) = u * ϖ ^ N := by
  obtain ⟨N, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (p_ne (w := w) (p := p)) hϖ
  refine ⟨N, u, Nat.one_le_iff_ne_zero.2 fun h0 => ?_, hu⟩
  have := p_mem (w := w) hp
  rw [hu, h0, pow_zero, mul_one] at this
  exact (IsLocalRing.mem_maximalIdeal _).1 this u.isUnit

theorem dvd_pow (ϖ : LocalizedIntegers w) (hϖ : Irreducible ϖ) (e e' : ℕ) (r : LocalizedIntegers w) : ϖ ∣ r ^ qw w ^ e - r ^ qw w ^ e' := by
  have hm := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  have h1 := DominantMapLocalisationInjective.pow_q w e r
  have h2 := DominantMapLocalisationInjective.pow_q w e' r
  rw [hm, Ideal.mem_span_singleton] at h1 h2
  have := dvd_sub h1 h2
  rwa [sub_sub_sub_cancel_right] at this
end EichlerShimuraIwahori.UniformiserPowerDivisibility
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain UnitarySimilitudeShimura PadicHodge
open scoped TensorProduct Matrix Classical
noncomputable section
namespace EichlerShimuraIwahori.CrystallineComparisonLimit
variable {l : ℕ} [Fact l.Prime] {W : Coh l} (hC : WeilCoh W) (hW : PerfectRingCohomology.EtIn W)
  {k : Fld} [NumberField k] {w : HeightOneSpectrum (𝓞 k)} (v : Over k w)
  {j : Qb →+* Qp l} (hj : Ind j v.P) {X : SmallScheme₃} (f : X ⟶ Sp (LocalizedIntegers w)) {d : ℕ} (hf : SP d f)
include hC hW hj hf in
theorem crisMat (i : ℕ) (hi : i ≤ d + d) {r : ℕ} (b : Module.Basis (Fin r) ℚ_[l] (W.H (bc f (LocalizedIntegers.toQ w)) i)) :
    PerfectRingCohomology.IsCrystallineWithWeights (localGaloisComap j k v.P) (PerfectRingCohomology.Z.mat b fun g => W.gal f (LocalizedIntegers.toQ w) i (res j g)) (Set.Ici 0) :=
  PerfectRingCohomology.Z.isCrystallineWithWeights_Ici_zero hC hW PerfectRingCohomology.EtaleSheafToFunctor.alpha_isCompatibleComparison (PerfectRingCohomology.etaTop l PerfectRingCohomology.topClassNotTorsion_holds _ PerfectRingCohomology.EtaleSheafToFunctor.alpha_char) v hj f hf
    (PerfectRingCohomology.pc3 l (PerfectRingCohomology.almostFiniteness_holds l)) (PerfectRingCohomology.Z.cr l) (PerfectRingCohomology.asm1 l) i hi b
variable {i : ℕ}
def comparisonOnLimit (i n : ℕ) : PerfectRingCohomology.EtaleCohomologyLimit l (bc f (LocalizedIntegers.toQ w)) i →ₗ[ℤ_[l]] PerfectRingCohomology.ZModPowCohomology (PerfectRingCohomology.Z.io v hj) f i n :=
  PerfectRingCohomology.EtaleSheafToFunctor.alpha f (PerfectRingCohomology.Z.emb v hj) i n ∘ₗ LinearMap.proj n ∘ₗ (PerfectRingCohomology.EtaleCohomologyLimit l _ i).subtype
include hW hf in
theorem tors (q : PerfectRingCohomology.EtaleCohomologyLimit l (bc f (LocalizedIntegers.toQ w)) i →ₛₗ[algebraMap ℤ_[l] ℚ_[l]] W.H (bc f (LocalizedIntegers.toQ w)) i)
    (hq : ∀ x, q x = 0 → ∃ k : ℕ, (l : ℤ_[l]) ^ k • x = 0) (hi : i ≤ d + d) (x) :
    q x = 0 ↔ ∃ k : ℕ, ∀ n, (l : ℤ_[l]) ^ k • comparisonOnLimit v hj f i n x = 0 := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := hq x h
    exact ⟨s, fun n => by rw [← map_smul, hs, map_zero]⟩
  · rintro ⟨s, hx⟩
    obtain ⟨c, hc⟩ := PerfectRingCohomology.Z.ker_all hW PerfectRingCohomology.EtaleSheafToFunctor.alpha_isCompatibleComparison (PerfectRingCohomology.etaTop l PerfectRingCohomology.topClassNotTorsion_holds _ PerfectRingCohomology.EtaleSheafToFunctor.alpha_char) v hj f hf
    have h0 : ((l : ℤ_[l]) ^ c * l ^ s) • x = 0 := Subtype.ext (funext fun n => by
      change ((l : ℤ_[l]) ^ c * l ^ s) • x.1 n = 0
      rw [mul_smul]
      exact hc i hi n _ ((map_smul _ _ _).trans (hx n)))
    have h1 := congrArg q h0
    rw [map_smulₛₗ, map_zero] at h1
    refine (smul_eq_zero.1 h1).resolve_left ?_
    simp [(Fact.out : l.Prime).ne_zero]
end EichlerShimuraIwahori.CrystallineComparisonLimit
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
noncomputable section
namespace EichlerShimuraIwahori.ComparisonCancellation
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicHodge.PadicComplexIntegers₃ p) {X : Scheme.{0}}
  (f : X ⟶ UnitarySimilitudeShimura.Sp R₀) {h' : PerfectRingCohomology.PerfectTestObject p ⥤ Type} {J : Type} [Fintype J]
theorem frobenius_points_cancellation (η₀ : h' ⟶ PerfectRingCohomology.pt ι f) (η : J → (h' ⟶ PerfectRingCohomology.pt ι f)) (m : J → ℤ) (k : J → ℕ) (S : Scheme.{0})
    (b₀ : S ⟶ X) (bj : J → (S ⟶ X))
    (hgeo : ∀ c y, ∃ y' : UnitarySimilitudeShimura.Sp (Localization.Away (p : c.A)) ⟶ S,
      UnitarySimilitudeShimura.spectrumMap₂ (algebraMap c.A _) ≫ (η₀.app c y).1 = y' ≫ b₀ ∧
      ∀ a, UnitarySimilitudeShimura.spectrumMap₂ (algebraMap c.A _) ≫ ((η a).app c y).1 = y' ≫ bj a)
    (hspr : ∀ (A : Type) [CommRing A] (y : UnitarySimilitudeShimura.Sp (Localization.Away (p : A)) ⟶ S) (x₀ : UnitarySimilitudeShimura.Sp A ⟶ X)
      (x : J → (UnitarySimilitudeShimura.Sp A ⟶ X)), PerfectRingCohomology.IsAdicTotallyDisconnectedClosed (p : A) → UnitarySimilitudeShimura.spectrumMap₂ (algebraMap A _) ≫ x₀ = y ≫ b₀ →
      (∀ a, UnitarySimilitudeShimura.spectrumMap₂ (algebraMap A _) ≫ x a = y ≫ bj a) →
      ∃ (r : ℕ) (e : Fin r → A), CompleteOrthogonalIdempotents e ∧ ∀ i (A' : Type) [CommRing A'] (g : A →+* A'),
        g (e i) = 1 → ∀ z, ∑ a, (if FrPt p (k a) (UnitarySimilitudeShimura.spectrumMap₂ g ≫ x a) z then m a else 0) = 0) :
    FrobeniusPointRelation ι f η m k := by
  intro c y
  obtain ⟨y', h0, ha⟩ := hgeo c y
  obtain ⟨r, e, he, hz⟩ := hspr c.A y' (η₀.app c y).1 (fun a => ((η a).app c y).1) (PerfectRingCohomology.basic c).tz h0 ha
  refine ⟨r, e, he, fun i c' v hv z => ?_⟩
  have e1 : ∀ a, ((η a).app c' (h'.map v y)).1 = UnitarySimilitudeShimura.spectrumMap₂ v.g ≫ ((η a).app c y).1 := fun a => by
    rw [NatTrans.naturality_apply]; rfl
  simp only [e1]
  exact hz i c'.A v.g hv z
end EichlerShimuraIwahori.ComparisonCancellation
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
noncomputable section
namespace EichlerShimuraIwahori.PullbackRelation
variable {l : ℕ} [Fact l.Prime] {W : UnitarySimilitudeShimura.Coh l} {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicHodge.PadicComplexIntegers₃ l} {X Y : Scheme.{0}}
  (f : X ⟶ UnitarySimilitudeShimura.Sp R₀) (g : Y ⟶ UnitarySimilitudeShimura.Sp R₀) {φ₀ : R₀ →+* CharactersWithLocalConditions.Qb} (J : PerfectRingCohomology.EtaleSheafToFunctor.Emb ι φ₀) {Jt : Type} [Fintype Jt]
theorem pullRel (hN : EichlerShimuraIwahori.Nat l) (q : ∀ X i, PerfectRingCohomology.EtaleCohomologyLimit l X i →ₛₗ[algebraMap ℤ_[l] ℚ_[l]] W.H X i)
    (hq0 : ∀ X i x, q X i x = 0 → ∃ k : ℕ, (l : ℤ_[l]) ^ k • x = 0)
    (hq1 : ∀ {X Y : UnitarySimilitudeShimura.SmallScheme₃} (a : X ⟶ Y) i (y : PerfectRingCohomology.EtaleCohomologyLimit l Y i), ∃ x : PerfectRingCohomology.EtaleCohomologyLimit l X i,
      (∀ n, x.1 n = PerfectRingCohomology.EtaleCohomologyModPower.pb a (y.1 n)) ∧ q X i x = W.pull a i (q Y i y))
    (P : PerfectRingCohomology.T.Prim ι f) (hP : ∀ i n x, P.u i n x = (PerfectRingCohomology.Q.uD (PerfectRingCohomology.pt ι f)).U i n x)
    (β : UnitarySimilitudeShimura.bc g φ₀ ⟶ UnitarySimilitudeShimura.bc f φ₀) (γ : Jt → (UnitarySimilitudeShimura.bc g φ₀ ⟶ UnitarySimilitudeShimura.bc f φ₀)) (η₀ : PerfectRingCohomology.pt ι g ⟶ PerfectRingCohomology.pt ι f)
    (η : Jt → (PerfectRingCohomology.pt ι g ⟶ PerfectRingCohomology.pt ι f)) (h₀ : Lies J η₀ β) (hη : ∀ a, Lies J (η a) (γ a)) (i : ℕ)
    (T : Module.End ℚ_[l] (W.H (UnitarySimilitudeShimura.bc f φ₀) i)) (m' : Jt → ℤ)
    (hT : W.pull β i ∘ₗ T = ∑ a, m' a • W.pull (γ a) i) (x x' : PerfectRingCohomology.EtaleCohomologyLimit l (UnitarySimilitudeShimura.bc f φ₀) i) (k : ℕ)
    (hx : q _ i x' = (l : ℚ_[l]) ^ k • T (q _ i x)) :
    ∃ k' : ℕ, ∀ n, l ^ k' • pbM η₀ i n (P.u i n (PerfectRingCohomology.EtaleSheafToFunctor.alpha f J i n (x'.1 n))) =
      l ^ (k' + k) • ∑ a, m' a • pbM (η a) i n (P.u i n (PerfectRingCohomology.EtaleSheafToFunctor.alpha f J i n (x.1 n))) := by
  obtain ⟨xb, hb1, hb2⟩ := hq1 β i x'
  choose xa ha1 ha2 using fun a => hq1 (γ a) i x
  have hz : q _ i (xb - l ^ k • ∑ a, m' a • xa a) = 0 := by
    have e1 := LinearMap.congr_fun hT (q _ i x)
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply] at e1
    rw [map_sub, map_nsmul, map_sum, hb2, hx]
    simp only [map_zsmul, ha2]
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, map_nsmul, e1, sub_self]
  obtain ⟨K, hK⟩ := hq0 _ i _ hz
  refine ⟨K, fun n => ?_⟩
  have hK' : l ^ K • (xb - l ^ k • ∑ a, m' a • xa a) = 0 := by
    rw [← Nat.cast_smul_eq_nsmul ℤ_[l], Nat.cast_pow]; exact hK
  have hn : l ^ K • (xb.1 n - l ^ k • ∑ a, m' a • (xa a).1 n) = 0 := by
    have := congrArg (fun t : PerfectRingCohomology.EtaleCohomologyLimit l _ i => t.1 n) hK'
    simpa using this
  rw [hb1] at hn
  simp only [ha1] at hn
  have hal : ∀ a i n y, PerfectRingCohomology.EtaleSheafToFunctor.alpha g J i n (PerfectRingCohomology.EtaleCohomologyModPower.pb (γ a) y) = pbL (η a) i n (PerfectRingCohomology.EtaleSheafToFunctor.alpha f J i n y) :=
    fun a => hN.al f g J (η a) (γ a) (hη a)
  have h2 := congrArg (fun t => (PerfectRingCohomology.Q.uD (PerfectRingCohomology.pt ι g)).U i n (PerfectRingCohomology.EtaleSheafToFunctor.alpha g J i n t)) hn
  simp only [map_nsmul, map_sub, map_sum, map_zsmul, map_zero, hN.al f g J η₀ β h₀, hal,
    ← hN.u_pullback] at h2
  simp only [hP]
  rw [smul_sub, sub_eq_zero, smul_smul, ← pow_add] at h2
  exact h2
end EichlerShimuraIwahori.PullbackRelation
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain UnitarySimilitudeShimura PadicHodge
open scoped TensorProduct Matrix Classical
noncomputable section
namespace EichlerShimuraIwahori.KilledMatrixRelation
variable {l : ℕ} [Fact l.Prime] {W : Coh l}
theorem killed_matrix_of_pull_relation (hSpr : RelationSpreadsOut) (hGeo : Geo) (hInj : Inj l) (hCRG : CrystallineClassesSatisfyRelations l) (hN : EichlerShimuraIwahori.Nat l) (hK : CrystallineRelationsToDcris l)
    (hC : WeilCoh W) (hW : PerfectRingCohomology.EtIn W) (hE : EtT W)
    {k : Fld} [NumberField k] {w : HeightOneSpectrum (𝓞 k)} (v : Over k w) {X : SmallScheme₃} (f : X ⟶ Sp (LocalizedIntegers w))
    (d : ℕ) (D : Dat f) (hf : SP d f) (hp : (l : Zb) ∈ v.P) (hR : D.Rel v) (i E : ℕ)
    (κ : bc D.c₀.g (LocalizedIntegers.toQ w) ⟶ D.S) (γ : D.J → (bc D.c₀.g (LocalizedIntegers.toQ w) ⟶ bc f (LocalizedIntegers.toQ w)))
    (T : ℕ → Module.End ℚ_[l] (W.H (bc f (LocalizedIntegers.toQ w)) i)) (hκ : κ ≫ D.j₀ = pullback.fst _ _)
    (hγ : ∀ a, γ a ≫ pullback.fst _ _ = κ ≫ D.j a ≫ (D.c a).c₁ ∧ γ a ≫ pullback.snd _ _ = pullback.snd _ _)
    (hEa : ∀ a, D.e a < E)
    (hT : ∀ e < E, W.pull (bcMap (LocalizedIntegers.toQ w) D.c₀.c₂ D.c₀.h₂) i ∘ₗ T e =
      ∑ a, (if D.e a = e then D.m a else 0) • W.pull (γ a) i)
    (hi : i ≤ d + d) (j : Qb →+* Qp l) (hj : Ind j v.P) (f₀ : ℕ) (hq : qw w = l ^ f₀)
    (hRD : ResidueFieldDegreeDivides (localGaloisComap j k v.P) f₀) {r : ℕ} (b : Module.Basis (Fin r) ℚ_[l] (W.H (bc f (LocalizedIntegers.toQ w)) i)) :
    MatrixFrobeniusSumKills (localGaloisComap j k v.P) (PerfectRingCohomology.Z.mat b fun g => W.gal f (LocalizedIntegers.toQ w) i (res j g)) f₀ E
      fun e => (LinearMap.toMatrix b b (T e)).map (algebraMap _ _) := by
  obtain ⟨s₀, hs₀⟩ := hSpr l k w v X f d D hf hp hR f₀ hq
  obtain ⟨η₀, η, τ, hτ1, hτ2, hsurj, exists_place_above₆, hL0, hLa, hpts⟩ := hGeo l k w v X f d D hf hp j hj
  obtain ⟨P, hP⟩ := hN.prim (PerfectRingCohomology.Z.io v hj) f d (PerfectRingCohomology.Z.base v hj) hf
  have e := PerfectRingCohomology.Z.fix_eq v hj
  have hRD' : ResidueFieldDegreeDivides (PerfectRingCohomology.Fix (PerfectRingCohomology.Z.io v hj)) f₀ := e ▸ hRD
  obtain ⟨q, hq1, hq0, hq2⟩ := hE
  choose ν hν hν' using fun (g : PerfectRingCohomology.Fix (PerfectRingCohomology.Z.io v hj)) y =>
    hq2 (galMap f (LocalizedIntegers.toQ w) (res j g.1 : Qb →+* Qb)) i y
  have hcanc := ComparisonCancellation.frobenius_points_cancellation (PerfectRingCohomology.Z.io v hj) f η₀ η D.m (fun a => f₀ * D.e a + f₀ * s₀) D.S (D.b ≫ D.jX)
    (fun a => D.j a ≫ (D.c a).c₁) hpts hs₀
  rw [← e]
  exact hK (PerfectRingCohomology.Z.io v hj) f i f₀ P (fun n => phM (PerfectRingCohomology.pt _ f) i n) (fun i n => Gd (PerfectRingCohomology.Z.io v hj) f f₀)
    (PerfectRingCohomology.Z.base v hj) hRD' (hCRG _ f d f₀ (PerfectRingCohomology.Z.base v hj) hf hRD')
    (fun n x => by rw [hP]; exact hN.frobenius_u _ i n _) (fun n a x => hN.frobeniusSmul _ i n a x) _ r b
    (fun g => W.gal f (LocalizedIntegers.toQ w) i (res j g)) (PerfectRingCohomology.Z.mat b fun g => W.gal f (LocalizedIntegers.toQ w) i (res j g))
    (PerfectRingCohomology.EtaleCohomologyLimit l _ i) (q _ i) ν (CrystallineComparisonLimit.comparisonOnLimit v hj f i)
    (fun g hg => PerfectRingCohomology.Z.mat_val b _ (PerfectRingCohomology.Z.unit_gal hC v hj f i (e ▸ hg))) (hq1 _ i) hν'
    (fun n m h x => (PerfectRingCohomology.EtaleSheafToFunctor.alpha_isCompatibleComparison.red f _ i n m h _).trans (congrArg _ (x.2 n m h)))
    (fun g n x => (congrArg _ (hν g x n)).trans
      (PerfectRingCohomology.EtaleSheafToFunctor.alpha_isCompatibleComparison.eqv f _ g _ (PerfectRingCohomology.Z.fix_res v hj (e ▸ g.2)) (PerfectRingCohomology.Z.jO_comp_res_eq_locG_comp_jO j g.1) i n _))
    (CrystallineComparisonLimit.tors hW v hj f hf (q _ i) (hq0 _ i) hi)
    (fun n => MHh (PerfectRingCohomology.pt (PerfectRingCohomology.Z.io v hj) D.c₀.g) i n) D.J (fun n => pbM η₀ i n) (fun a n => pbM (η a) i n)
    D.m D.e E (f₀ * s₀) (Fintype.card D.Δ) T Fintype.card_ne_zero hEa
    (fun n y hy => hInj _ _ η₀ D.Δ τ hτ1 hτ2 hsurj exists_place_above₆ i n y hy)
    (fun n y hy => hy (PerfectRingCohomology.pt _ D.c₀.g) D.J η D.m (fun a => f₀ * D.e a + f₀ * s₀)
      (fun a => ⟨D.e a + s₀, by ring⟩) hcanc)
    (fun e he x x' kk hx => PullbackRelation.pullRel f D.c₀.g (PerfectRingCohomology.Z.emb v hj) hN q hq0 hq2 P hP
      (bcMap (LocalizedIntegers.toQ w) D.c₀.c₂ D.c₀.h₂) γ η₀ η hL0 (fun a => hLa κ a (γ a) hκ (hγ a).1 (hγ a).2) i (T e) _
      (hT e he) x x' kk hx)
end EichlerShimuraIwahori.KilledMatrixRelation
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain UnitarySimilitudeShimura PadicHodge
open scoped TensorProduct Matrix Classical
noncomputable section
namespace EichlerShimuraIwahori
namespace CoordinateOperatorTransfer
variable {l : ℕ} [Fact l.Prime] {V : Type} [AddCommGroup V] [Module ℚ_[l] V] {r : ℕ}
  (b : Module.Basis (Fin r) ℚ_[l] V)
def coordT : TensorProduct ℚ_[l] (Ql l) V ≃ₗ[Ql l] (Fin r → Ql l) := (Algebra.TensorProduct.basis (Ql l) b).equivFun
def subCoord (A : Submodule (Ql l) (TensorProduct ℚ_[l] (Ql l) V)) : Submodule (Ql l) (Fin r → Ql l) :=
  A.map (coordT b).toLinearMap
def projCoord (A : Submodule (Ql l) (TensorProduct ℚ_[l] (Ql l) V)) {m : ℕ} (π : A →ₗ[Ql l] (Fin m → Ql l)) :
    subCoord b A →ₗ[Ql l] (Fin m → Ql l) := π ∘ₗ ((coordT b).submoduleMap A).symm.toLinearMap
theorem projCoord_surj (A : Submodule (Ql l) (TensorProduct ℚ_[l] (Ql l) V)) {m : ℕ} (π : A →ₗ[Ql l] (Fin m → Ql l))
    (hπ : Function.Surjective π) : Function.Surjective (projCoord b A π) :=
  hπ.comp ((coordT b).submoduleMap A).symm.surjective
theorem transferOp (A : Submodule (Ql l) (TensorProduct ℚ_[l] (Ql l) V)) {m : ℕ} (π : A →ₗ[Ql l] (Fin m → Ql l))
    (F : Module.End ℚ_[l] V) (M : Matrix (Fin m) (Fin m) (Ql l))
    (h : ∀ x : A, ∃ hx : F.baseChange (Ql l) x ∈ A, π ⟨_, hx⟩ = M *ᵥ π x)
    (N : Matrix (Fin r) (Fin r) (Qp l)) (hN : N = (LinearMap.toMatrix b b F).map (algebraMap _ _)) :
    ∀ x : subCoord b A, ∃ h : N *ᵥ x ∈ subCoord b A, projCoord b A π ⟨_, h⟩ = M *ᵥ projCoord b A π x := by
  have key : ∀ x, N *ᵥ coordT b x = coordT b (F.baseChange (Ql l) x) := fun x => by
    rw [hN, ← LinearMap.toMatrix_baseChange]
    exact LinearMap.toMatrix_mulVec_repr _ _ _ _
  intro x
  obtain ⟨x, rfl⟩ := ((coordT b).submoduleMap A).surjective x
  obtain ⟨h1, h2⟩ := h x
  refine ⟨by rw [LinearEquiv.submoduleMap_apply, key]; exact Submodule.mem_map_of_mem h1, ?_⟩
  have e2 : projCoord b A π ((coordT b).submoduleMap A x) = π x := congrArg π (LinearEquiv.symm_apply_apply _ _)
  rw [e2]
  refine (congrArg π ?_).trans h2
  show ((coordT b).submoduleMap A).symm ⟨_, _⟩ = _
  rw [LinearEquiv.symm_apply_eq]
  exact Subtype.ext (key x)
end CoordinateOperatorTransfer
theorem crystallineRelationsImplication_holds : CrystallineRelationsImplication := by
  intro hSpr hGeo hRDw l _ W hInj hCRG hN hK hSQ hC hW hE k _ w v X f d D hf hp hR i E κ γ T hκ hγ hEa hT
    n r Tm hsub j hj f₀ hq
  obtain ⟨A, π, -, hπ, hG, hTm⟩ := hsub
  have hRD := ((hRDw l k w v hp).2 j hj f₀ hq).1
  have hf' := PerfectRingCohomology.T.smooth_projective_base_change _ _ _ _ d (IsPullback.of_hasPullback f (spectrumMap₂ (LocalizedIntegers.toQ w))) hf
  rcases le_or_gt i (d + d) with hi | hi
  · have := (hC.fin _ d hf').1 i
    let b := Module.finBasis ℚ_[l] (W.H (bc f (LocalizedIntegers.toQ w)) i)
    exact hSQ _ n (localGaloisComap j k v.P) (PerfectRingCohomology.Z.mat b fun g => W.gal f (LocalizedIntegers.toQ w) i (res j g)) (fun g => r (res j g))
      f₀ E (fun e => (LinearMap.toMatrix b b (T e)).map (algebraMap _ _)) Tm (CoordinateOperatorTransfer.subCoord b A)
      (CoordinateOperatorTransfer.projCoord b A π) hRD (CoordinateOperatorTransfer.projCoord_surj b A π hπ)
      (fun g hg => CoordinateOperatorTransfer.transferOp b A π _ _ (hG (res j g) hg) _ (PerfectRingCohomology.Z.mat_val b _ (PerfectRingCohomology.Z.unit_gal hC v hj f i hg)))
      (fun e he => CoordinateOperatorTransfer.transferOp b A π _ _ (hTm e he) _ rfl)
      (CrystallineComparisonLimit.crisMat hC hW v hj f hf i hi b).1
      (KilledMatrixRelation.killed_matrix_of_pull_relation hSpr hGeo hInj hCRG hN hK hC hW hE v f d D hf hp hR i E κ γ T hκ hγ hEa hT hi j hj f₀ hq
        hRD b)
  · have hs := hW.van _ d hf' i hi
    have hz : ∀ t : TensorProduct ℚ_[l] (Ql l) (W.H (bc f (LocalizedIntegers.toQ w)) i), t = 0 := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => rfl
      | tmul a u => rw [Subsingleton.elim u 0, TensorProduct.tmul_zero]
      | add s t hs ht => rw [hs, ht, add_zero]
    have hn : IsEmpty (Fin n) := ⟨fun t => by
      obtain ⟨x, hx⟩ := hπ (Pi.single t 1)
      have h0 : x = 0 := Subtype.ext (hz _)
      rw [h0, map_zero] at hx
      simpa using congrFun hx t⟩
    intro x _
    funext t
    exact hn.elim t
end EichlerShimuraIwahori
end
end
