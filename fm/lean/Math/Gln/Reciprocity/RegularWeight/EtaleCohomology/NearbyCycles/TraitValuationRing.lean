import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ModelsAndPoints
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.ModificationProperties
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.Statements
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.RelativeModifications
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.DirectSystems
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.MixedExtensions
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.ArrowCategory
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace AffineModelIntegralRoots
variable {O K : Type} [CommRing O] [Field K] [Algebra O K]

theorem dense_aux (A : Type) [CommRing A] [IsDomain A] [Algebra O A]
    (hA : Function.Injective (algebraMap O A)) (hK : Function.Injective (algebraMap O K)) :
    Dense (specMapOfRingHom₂ (algebraMap O A) ⁻¹' Set.range (specMapOfRingHom₂ (algebraMap O K)) : Set (Sp A)) := by
  let η : PrimeSpectrum A := ⟨⊥, Ideal.isPrime_bot⟩
  have hη : (η : Sp A) ∈ specMapOfRingHom₂ (algebraMap O A) ⁻¹' Set.range (specMapOfRingHom₂ (algebraMap O K)) := by
    refine ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K), ?_⟩
    apply PrimeSpectrum.ext
    change Ideal.comap (algebraMap O K) ⊥ = Ideal.comap (algebraMap O A) ⊥
    rw [Ideal.comap_bot_of_injective _ hK, Ideal.comap_bot_of_injective _ hA]
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro p
  apply closure_mono (Set.singleton_subset_iff.2 hη)
  change p ∈ closure ({η} : Set (PrimeSpectrum A))
  rw [PrimeSpectrum.closure_singleton]
  intro a ha
  rw [SetLike.mem_coe, Ideal.mem_bot] at ha
  subst ha
  exact p.asIdeal.zero_mem

def affineModel₃ (A : Type) [CommRing A] [IsDomain A] [Algebra O A] [Algebra.FiniteType O A]
    (hA : Function.Injective (algebraMap O A)) (hK : Function.Injective (algebraMap O K)) : IntegralModel₂ O K where
  M := Sp A
  f := specMapOfRingHom₂ (algebraMap O A)
  qs := ⟨inferInstance, inferInstance⟩
  lft := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  G := pullback (specMapOfRingHom₂ (algebraMap O A)) (specMapOfRingHom₂ (algebraMap O K))
  g := pullback.fst _ _
  fG := pullback.snd _ _
  sq := IsPullback.of_hasPullback _ _
  dense := by
    rw [Scheme.Pullback.range_fst]
    exact dense_aux A hA hK

section
variable [Trait O K] (A : Type) [CommRing A] [IsDomain A] [Algebra O A] [Algebra.FiniteType O A]
    (hA : Function.Injective (algebraMap O A)) (hK : Function.Injective (algebraMap O K))

def specialPointOfResidueHom (ψ : A →+* ResidueField O) (h : ψ.comp (algebraMap O A) = residue O) : (affineModel₃ (K := K) A hA hK).SpecialFibrePoints₂ :=
  ⟨specMapOfRingHom₂ ψ, by
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h]⟩

omit [Trait O K] in
theorem affPt (y : (affineModel₃ (K := K) A hA hK).Pt) :
    ∃ σ : A →+* O, σ.comp (algebraMap O A) = RingHom.id O ∧ specMapOfRingHom₂ σ = y.1 := by
  obtain ⟨y, h⟩ := y
  let z : Spec (.of O) ⟶ Spec (.of A) := y
  have h' : z ≫ Spec.map (CommRingCat.ofHom (algebraMap O A)) = 𝟙 _ := h
  refine ⟨(Spec.preimage z).hom, ?_, ?_⟩
  swap
  · change Spec.map (CommRingCat.ofHom (Spec.preimage z).hom) = z
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  rw [← Spec.map_preimage z, ← Spec.map_comp, ← Spec.map_id] at h'
  have := Spec.map_injective h'
  exact congrArg CommRingCat.Hom.hom this
end

section
variable [Trait O K]

theorem lift_red (hL : LiftP O K) (A : Type) [CommRing A] [IsDomain A] [Algebra O A] [Algebra.FiniteType O A]
    (hA : Function.Injective (algebraMap O A)) (hK : Function.Injective (algebraMap O K))
    (ψ : A →+* ResidueField O) (h : ψ.comp (algebraMap O A) = residue O) (U : (Sp A).Opens)
    (hU : Dense (U : Set (Sp A))) :
    ∃ σ : A →+* O, σ.comp (algebraMap O A) = RingHom.id O ∧ (residue O).comp σ = ψ ∧
      (specMapOfRingHom₂ (algebraMap O K) ≫ specMapOfRingHom₂ σ) (closedPoint K) ∈ U := by
  obtain ⟨y, hy, hyU⟩ := hL (affineModel₃ A hA hK) (specialPointOfResidueHom A hA hK ψ h) U hU
  obtain ⟨σ, hσ, e⟩ := affPt A hA hK y
  refine ⟨σ, hσ, ?_, ?_⟩
  · have h1 := congrArg Subtype.val hy
    change specMapOfRingHom₂ (residue O) ≫ y.1 = specMapOfRingHom₂ ψ at h1
    rw [← e] at h1
    change Spec.map _ ≫ Spec.map _ = Spec.map _ at h1
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp] at h1
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h1)
  · rw [e]
    exact hyU

theorem exists_root (z : K) (B : ValuationSubring K) (hB : ∀ a, algebraMap O K a ∈ B.toSubring)
    (hl : IsLocalHom ((algebraMap O K).codRestrict B.toSubring hB)) (hz : z ∈ B) :
    ∃ t : ResidueField O, ∀ f ∈ RingHom.ker (Polynomial.aeval (R := O) z).toRingHom,
      (f.map (residue O)).eval t = 0 := by
  have : IsAlgClosed (ResidueField O) := Trait.cl' (O := O) (K := K)
  let j := (algebraMap O K).codRestrict B.toSubring hB
  have : IsLocalRing B.toSubring := inferInstanceAs (IsLocalRing B)
  let zB : B.toSubring := ⟨z, hz⟩
  let hh := Polynomial.eval₂RingHom (ResidueField.map j) (residue B.toSubring zB)
  have key : ∀ f ∈ RingHom.ker (Polynomial.aeval (R := O) z).toRingHom,
      f.map (residue O) ∈ RingHom.ker hh := by
    intro f hf
    rw [RingHom.mem_ker] at hf ⊢
    have h0 : f.eval₂ j zB = 0 := by
      apply Subtype.val_injective
      rw [ZeroMemClass.coe_zero]
      have := Polynomial.hom_eval₂ f j B.toSubring.subtype zB
      rw [Subring.coe_subtype] at this
      rw [this]
      exact hf
    change (f.map (residue O)).eval₂ (ResidueField.map j) (residue B.toSubring zB) = 0
    rw [Polynomial.eval₂_map]
    have hc : (ResidueField.map j).comp (residue O) = (residue B.toSubring).comp j := by
      ext a; exact ResidueField.map_residue j a
    rw [hc, ← Polynomial.hom_eval₂, h0, map_zero]
  let P := RingHom.ker hh
  have hP : P ≠ ⊤ := by
    intro hP
    have : (1 : Polynomial (ResidueField O)) ∈ P := hP ▸ Submodule.mem_top
    rw [RingHom.mem_ker, map_one] at this
    exact one_ne_zero this
  let g := Submodule.IsPrincipal.generator P
  have hg : Ideal.span {g} = P := Ideal.span_singleton_generator P
  have hgu : ¬ IsUnit g := by
    intro hu
    apply hP
    rw [← hg, Ideal.span_singleton_eq_top]
    exact hu
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root g (by rwa [Ne, ← Polynomial.isUnit_iff_degree_eq_zero])
  refine ⟨t, fun f hf => ?_⟩
  have hm : f.map (residue O) ∈ P := key f hf
  rw [← hg, Ideal.mem_span_singleton] at hm
  exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hm ht


theorem int_of_root (hL : LiftP O K) (z : K) (hex : ∃ t : ResidueField O,
    ∀ f ∈ RingHom.ker (Polynomial.aeval (R := O) z).toRingHom, (f.map (residue O)).eval t = 0) :
    IsLocalization.IsInteger O z := by
  have : IsDomain O := Trait.dom (O := O) (K := K)
  have : IsFractionRing O K := Trait.fr
  obtain ⟨t, ht⟩ := hex
  let I := RingHom.ker (Polynomial.aeval (R := O) z).toRingHom
  have : I.IsPrime := RingHom.ker_isPrime _
  let ι : (Polynomial O ⧸ I) →+* K := Ideal.Quotient.lift I (Polynomial.aeval (R := O) z).toRingHom
    (fun a ha => ha)
  have hK := IsFractionRing.injective O K
  have hmk : ∀ a, algebraMap O (Polynomial O ⧸ I) a = Ideal.Quotient.mk I (Polynomial.C a) := fun a => rfl
  have hA : Function.Injective (algebraMap O (Polynomial O ⧸ I)) := by
    intro a b hab
    apply hK
    have := congrArg ι hab
    rw [hmk, hmk] at this
    simpa only [ι, Ideal.Quotient.lift_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C]
      using this
  let ψ : (Polynomial O ⧸ I) →+* ResidueField O := Ideal.Quotient.lift I
    (Polynomial.eval₂RingHom (residue O) t)
    (fun f hf => by rw [Polynomial.coe_eval₂RingHom, ← Polynomial.eval_map]; exact ht f hf)
  have hψ : ψ.comp (algebraMap O (Polynomial O ⧸ I)) = residue O := by
    ext a
    rw [RingHom.comp_apply, hmk]
    simp only [ψ, Ideal.Quotient.lift_mk, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  obtain ⟨σ, hσ, -, -⟩ := lift_red hL (Polynomial O ⧸ I) hA hK ψ hψ ⊤
    (by rw [TopologicalSpace.Opens.coe_top]; exact dense_univ)
  obtain ⟨p, q, hq, e⟩ := IsFractionRing.div_surjective (A := O) z
  have hq' : algebraMap O K q ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq
  refine ⟨σ (Ideal.Quotient.mk I Polynomial.X), ?_⟩
  have hmem : Polynomial.C q * Polynomial.X - Polynomial.C p ∈ I := by
    rw [RingHom.mem_ker]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_mul, Polynomial.aeval_C,
      Polynomial.aeval_X]
    rw [← e, mul_div_cancel₀ _ hq', sub_self]
  have h2 : σ (Ideal.Quotient.mk I (Polynomial.C q * Polynomial.X - Polynomial.C p)) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hmem, map_zero]
  have hC : ∀ a, σ (Ideal.Quotient.mk I (Polynomial.C a)) = a := fun a => RingHom.congr_fun hσ a
  rw [map_sub, map_mul, map_sub, map_mul, hC, hC, sub_eq_zero] at h2
  rw [← e, eq_div_iff hq', ← map_mul, mul_comm, h2]
end
end AffineModelIntegralRoots

variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem valRing (hL : LiftP O K) : @ValuationRing O _ (Trait.dom (K := K)) := by
  have : IsDomain O := Trait.dom (O := O) (K := K)
  have : IsFractionRing O K := Trait.fr
  rw [ValuationRing.iff_isInteger_or_isInteger O K]
  intro x
  obtain ⟨B, hB, hl⟩ := IsLocalRing.exists_factor_valuationRing (algebraMap O K)
  rcases B.mem_or_inv_mem x with h | h
  · exact Or.inl (AffineModelIntegralRoots.int_of_root hL x (AffineModelIntegralRoots.exists_root x B hB hl h))
  · exact Or.inr (AffineModelIntegralRoots.int_of_root hL x⁻¹ (AffineModelIntegralRoots.exists_root x⁻¹ B hB hl h))

theorem notField (hL : LiftP O K) : ¬ IsField O := by
  intro hF
  have : IsDomain O := Trait.dom (O := O) (K := K)
  have : IsFractionRing O K := Trait.fr
  have hK := IsFractionRing.injective O K
  have hA : Function.Injective (algebraMap O (Polynomial O)) := Polynomial.C_injective
  let ψ : Polynomial O →+* ResidueField O := Polynomial.eval₂RingHom (residue O) 0
  have hψ : ψ.comp (algebraMap O (Polynomial O)) = residue O := by ext a; simp [ψ]
  have hsurj : Function.Surjective ψ := by
    intro c
    obtain ⟨a, rfl⟩ := residue_surjective c
    exact ⟨Polynomial.C a, by simp [ψ]⟩
  let p : PrimeSpectrum (Polynomial O) := ⟨RingHom.ker ψ, RingHom.ker_isPrime ψ⟩
  have hcl : IsClosed ({p} : Set (PrimeSpectrum (Polynomial O))) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).2 (RingHom.ker_isMaximal_of_surjective ψ hsurj)
  let U : (Sp (Polynomial O)).Opens := ⟨({p}ᶜ : Set (PrimeSpectrum (Polynomial O))), hcl.isOpen_compl⟩
  have hU : Dense (U : Set (Sp (Polynomial O))) := by
    change Dense ({p}ᶜ : Set (PrimeSpectrum (Polynomial O)))
    rw [dense_compl_singleton_iff_not_open]
    intro ho
    let η : PrimeSpectrum (Polynomial O) := ⟨⊥, Ideal.isPrime_bot⟩
    have hpη : p ∈ closure ({η} : Set (PrimeSpectrum (Polynomial O))) := by
      rw [PrimeSpectrum.closure_singleton]
      intro a ha
      rw [SetLike.mem_coe, Ideal.mem_bot] at ha
      subst ha
      exact p.asIdeal.zero_mem
    obtain ⟨r, hr1, hr2⟩ := mem_closure_iff.1 hpη {p} ho rfl
    have hpe : p = η := (Set.mem_singleton_iff.1 hr1).symm.trans (Set.mem_singleton_iff.1 hr2)
    have hX : (Polynomial.X : Polynomial O) ∈ p.asIdeal := by
      change Polynomial.X ∈ RingHom.ker ψ
      simp [ψ]
    rw [hpe] at hX
    exact Polynomial.X_ne_zero (Ideal.mem_bot.1 hX)
  obtain ⟨σ, -, hres, hpt⟩ := AffineModelIntegralRoots.lift_red hL (Polynomial O) hA hK ψ hψ U hU
  apply hpt
  apply PrimeSpectrum.ext
  change Ideal.comap σ (Ideal.comap (algebraMap O K) (maximalIdeal K)) = RingHom.ker ψ
  rw [← hres, ← RingHom.comap_ker, IsLocalRing.ker_residue,
    (IsLocalRing.isField_iff_maximalIdeal_eq).1 hF, Ideal.eq_bot_of_prime (maximalIdeal K),
    Ideal.comap_bot_of_injective _ hK]
end NearbyCycles
end
end
section
open IsLocalRing ValuationRing EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace NormalisedRealValuation
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [IsDomain O] [ValuationRing O] [IsFractionRing O K]

theorem val_le_one (c : O) : valuation O K (algebraMap O K c) ≤ 1 :=
  (Valuation.mem_integer_iff _ _).1 ((mem_integer_iff O K _).2 ⟨c, rfl⟩)

theorem val_ne_zero {a : O} (ha : a ≠ 0) : valuation O K (algebraMap O K a) ≠ 0 := by
  rw [Ne, Valuation.zero_iff]
  exact (map_ne_zero_iff _ (IsFractionRing.injective O K)).2 ha

theorem dvd_iff_valuation_le₂ {a : O} (b : O) (ha : a ≠ 0) :
    a ∣ b ↔ valuation O K (algebraMap O K b) ≤ valuation O K (algebraMap O K a) := by
  constructor
  · rintro ⟨c, rfl⟩
    rw [map_mul, map_mul]
    exact mul_le_of_le_one_right' (val_le_one c)
  · intro h
    have ha' : algebraMap O K a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O K)).2 ha
    have h1 : valuation O K (algebraMap O K b / algebraMap O K a) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (val_ne_zero ha))]
      exact h
    obtain ⟨c, hc⟩ := (mem_integer_iff O K _).1 ((Valuation.mem_integer_iff _ _).2 h1)
    refine ⟨c, IsFractionRing.injective O K ?_⟩
    rw [map_mul, hc, mul_div_cancel₀ _ ha']

theorem pow_dvd (htwo : ∀ P : Ideal O, P.IsPrime → P = ⊥ ∨ P = maximalIdeal O) {q b : O} (hq : q ≠ 0)
    (hb : b ∈ maximalIdeal O) : ∃ n : ℕ, q ∣ b ^ n := by
  have : b ∈ (Ideal.span {q}).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro J ⟨hJ, hJp⟩
    rcases htwo J hJp with rfl | rfl
    · exact absurd (Ideal.mem_bot.1 (hJ (Ideal.subset_span rfl))) hq
    · exact hb
  obtain ⟨n, hn⟩ := this
  exact ⟨n, Ideal.mem_span_singleton.1 hn⟩

theorem arch (htwo : ∀ P : Ideal O, P.IsPrime → P = ⊥ ∨ P = maximalIdeal O) :
    Archimedean (Additive (ValueGroup O K)ˣ) := by
  refine ⟨fun x y hy => ?_⟩
  have hy1 : (1 : ValueGroup O K) < ((Additive.toMul y : (ValueGroup O K)ˣ) : ValueGroup O K) := by
    rw [← Units.val_one, Units.val_lt_val]
    exact hy
  obtain ⟨kx, hkx⟩ := Quotient.mk''_surjective ((Additive.toMul x : (ValueGroup O K)ˣ) : ValueGroup O K)
  obtain ⟨ky, hky⟩ := Quotient.mk''_surjective ((Additive.toMul y : (ValueGroup O K)ˣ) : ValueGroup O K)
  change valuation O K kx = _ at hkx
  change valuation O K ky = _ at hky
  have hky0 : ky ≠ 0 := by
    rintro rfl
    rw [map_zero] at hky
    exact (Additive.toMul y).ne_zero hky.symm
  have hinv : valuation O K ky⁻¹ ≤ 1 := by
    rw [map_inv₀, hky]
    exact (inv_lt_one₀ (zero_lt_one.trans hy1)).2 hy1 |>.le
  obtain ⟨b, hb⟩ := (mem_integer_iff O K _).1 ((Valuation.mem_integer_iff _ _).2 hinv)
  have hbm : b ∈ maximalIdeal O := by
    intro hu
    have h1 := (dvd_iff_valuation_le₂ (K := K) 1 (hu.ne_zero)).1 (hu.dvd)
    rw [map_one, map_one, hb, map_inv₀, hky] at h1
    exact absurd (one_le_inv₀ (zero_lt_one.trans hy1) |>.1 h1) (not_le.2 hy1)
  obtain ⟨p, q, hq, e⟩ := IsFractionRing.div_surjective (A := O) kx
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have hq' : algebraMap O K q ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq
  obtain ⟨n, c, hc⟩ := pow_dvd htwo hq0 hbm
  refine ⟨n, ?_⟩
  change Additive.toMul x ≤ Additive.toMul y ^ n
  rw [← Units.val_le_val, Units.val_pow_eq_pow_val, ← hkx, ← hky, ← map_pow]
  have hk : kx = algebraMap O K (p * c) * ky ^ n := by
    have hb' : algebraMap O K b * ky = 1 := by rw [hb, inv_mul_cancel₀ hky0]
    rw [map_mul, ← e]
    have : algebraMap O K c = algebraMap O K b ^ n / algebraMap O K q := by
      rw [← map_pow, hc, map_mul, mul_div_cancel_left₀ _ hq']
    rw [this]
    field_simp
    rw [mul_assoc, ← mul_pow, hb', one_pow, mul_one]
  rw [hk, map_mul]
  exact mul_le_of_le_one_left' (val_le_one _)

section
variable (f : Additive (ValueGroup O K)ˣ →+o ℝ)

def realVal (s : ℝ) (a : O) : ℝ :=
  if h : valuation O K (algebraMap O K a) = 0 then 0 else -f (Additive.ofMul (Units.mk0 _ h)) / s

theorem realVal_eq (s : ℝ) (a : O) (u : (ValueGroup O K)ˣ)
    (hu : (u : ValueGroup O K) = valuation O K (algebraMap O K a)) : realVal f s a = -f (Additive.ofMul u) / s := by
  have h : valuation O K (algebraMap O K a) ≠ 0 := hu ▸ u.ne_zero
  have hm : Units.mk0 _ h = u := Units.ext (by rw [Units.val_mk0, hu])
  rw [realVal, dif_neg h, hm]

theorem realVal_mul (s : ℝ) {a b : O} (ha : a ≠ 0) (hb : b ≠ 0) : realVal f s (a * b) = realVal f s a + realVal f s b := by
  rw [realVal_eq f s a (Units.mk0 _ (val_ne_zero (K := K) ha)) rfl, realVal_eq f s b (Units.mk0 _ (val_ne_zero (K := K) hb)) rfl,
    realVal_eq f s (a * b) (Units.mk0 _ (val_ne_zero (K := K) ha) * Units.mk0 _ (val_ne_zero (K := K) hb))
      (by rw [Units.val_mul, Units.val_mk0, Units.val_mk0, map_mul, map_mul]),
    ofMul_mul, map_add]
  ring

theorem realVal_pow (s : ℝ) {a : O} (ha : a ≠ 0) (n : ℕ) : realVal f s (a ^ n) = n * realVal f s a := by
  induction n with
  | zero =>
    rw [pow_zero, realVal_eq f s 1 1 (by rw [Units.val_one, map_one, map_one]), ofMul_one, map_zero]
    simp
  | succ n ih =>
    rw [pow_succ, realVal_mul f s (pow_ne_zero n ha) ha, ih]
    push_cast
    ring

variable (hf : Function.Injective f)
include hf

theorem fmono : StrictMono (⇑f) := f.monotone'.strictMono_of_injective hf

theorem realVal_dvd {s : ℝ} (hs : 0 < s) {a b : O} (ha : a ≠ 0) (hb : b ≠ 0) : a ∣ b ↔ realVal f s a ≤ realVal f s b := by
  rw [dvd_iff_valuation_le₂ (K := K) b ha, realVal_eq f s a (Units.mk0 _ (val_ne_zero (K := K) ha)) rfl, realVal_eq f s b (Units.mk0 _ (val_ne_zero (K := K) hb)) rfl,
    div_le_div_iff_of_pos_right hs, neg_le_neg_iff, (fmono f hf).le_iff_le,
    Additive.ofMul_le, ← Units.val_le_val, Units.val_mk0, Units.val_mk0]

theorem spos {π : O} (hπ0 : π ≠ 0) (hπm : π ∈ maximalIdeal O) :
    0 < -f (Additive.ofMul (Units.mk0 _ (val_ne_zero (K := K) hπ0))) := by
  have hlt : Units.mk0 _ (val_ne_zero (K := K) hπ0) < 1 := by
    rw [← Units.val_lt_val, Units.val_mk0, Units.val_one]
    refine lt_of_not_ge fun h => hπm ?_
    have h' : valuation O K (algebraMap O K 1) ≤ valuation O K (algebraMap O K π) := by
      rw [map_one, map_one]; exact h
    exact isUnit_of_dvd_one ((dvd_iff_valuation_le₂ 1 hπ0).2 h')
  have h2 := fmono f hf (Additive.ofMul_lt.2 hlt)
  have h3 : f (Additive.ofMul (Units.mk0 _ (val_ne_zero (K := K) hπ0))) < f (Additive.ofMul 1) := h2
  rw [ofMul_one, map_zero] at h3
  linarith

def traitValuationNormalisedAtNonunit [IsIntegrallyClosed O] [IsAlgClosed K] {π : O} (hπ0 : π ≠ 0) (hπm : π ∈ maximalIdeal O) : TraitValuation O where
  v := realVal f (-f (Additive.ofMul (Units.mk0 _ (val_ne_zero (K := K) hπ0))))
  mul a b ha hb := realVal_mul f _ ha hb
  dvd a b ha hb := realVal_dvd f hf (spos f hf hπ0 hπm) ha hb
  sur r hr := by
    have hs := spos f hf hπ0 hπm
    set s := -f (Additive.ofMul (Units.mk0 _ (val_ne_zero (K := K) hπ0)))
    have hv1 : realVal f s π = 1 := by
      rw [realVal_eq f s π (Units.mk0 _ (val_ne_zero (K := K) hπ0)) rfl]
      exact div_self hs.ne'
    have hnum : 0 ≤ r.num := Rat.num_nonneg.2 hr
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap O K (π ^ r.num.toNat)) r.den_pos
    have hint : IsIntegral O c := by
      refine ⟨Polynomial.X ^ r.den - Polynomial.C (π ^ r.num.toNat),
        Polynomial.monic_X_pow_sub_C _ r.den_pos.ne', ?_⟩
      simp [Polynomial.eval₂_sub, hc]
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
    have hpow : a ^ r.den = π ^ r.num.toNat := by
      apply IsFractionRing.injective O K
      rw [map_pow, ha, hc]
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_pow r.den_pos.ne'] at hpow
      exact pow_ne_zero _ hπ0 hpow.symm
    refine ⟨a, ha0, ?_⟩
    have h2 := congrArg (realVal f s) hpow
    rw [realVal_pow f s ha0, realVal_pow f s hπ0, hv1, mul_one] at h2
    have hden : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
    rw [Rat.cast_def, eq_div_iff hden.ne', mul_comm, h2]
    have : ((r.num.toNat : ℕ) : ℤ) = r.num := Int.toNat_of_nonneg hnum
    exact_mod_cast this
end
end NormalisedRealValuation

theorem vluEx (l : ℕ) : TraitHasRealValuation l := by
  unfold TraitHasRealValuation ForallTraits
  intro O K _ _ _ _ _ _ hL
  have : IsDomain O := Trait.dom (O := O) (K := K)
  have : IsFractionRing O K := Trait.fr
  have : ValuationRing O := valRing hL
  have : IsIntegrallyClosed O := Trait.icl (O := O) (K := K)
  have : IsAlgClosed K := Trait.cl (O := O)
  have : Archimedean (Additive (ValueGroup O K)ˣ) := NormalisedRealValuation.arch (Trait.two (K := K))
  obtain ⟨f, hf⟩ := Archimedean.exists_orderAddMonoidHom_real_injective (Additive (ValueGroup O K)ˣ)
  have hm : maximalIdeal O ≠ ⊥ := fun h => notField hL (IsLocalRing.isField_iff_maximalIdeal_eq.2 h)
  obtain ⟨π, hπm, hπ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
  exact ⟨NormalisedRealValuation.traitValuationNormalisedAtNonunit f hf hπ0 hπm⟩
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace DiagonalOperatorPolynomial

theorem poly_nat {Λ : Type} [CommRing Λ] {I M N : Type*} [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N]
    (φ : M →ₗ[Λ] N) (ρ : MvPolynomial I ℤ →+* Module.End Λ M) (σ : MvPolynomial I ℤ →+* Module.End Λ N)
    (h : ∀ g, φ ∘ₗ ρ (MvPolynomial.X g) = σ (MvPolynomial.X g) ∘ₗ φ) (p : MvPolynomial I ℤ) :
    φ ∘ₗ ρ p = σ p ∘ₗ φ := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [eq_intCast MvPolynomial.C a, map_intCast, map_intCast]
    ext x
    simp [Module.End.intCast_apply]
  | add p q hp hq =>
    rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hp, hq]
  | mul_X p g hp =>
    rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, hp,
      LinearMap.comp_assoc, h g, ← LinearMap.comp_assoc]

theorem mvPolynomial_action_mul_apply {Λ : Type} [CommRing Λ] {I M : Type*} [AddCommGroup M] [Module Λ M]
    (ρ : MvPolynomial I ℤ →+* Module.End Λ M) (p q : MvPolynomial I ℤ) (z : M) : ρ (p * q) z = ρ p (ρ q z) := by
  rw [map_mul, Module.End.mul_apply]

variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem sub_of {B : IntegralModel₂ O K}
    (hB : ∀ T : Set B.M, IsLocallyClosed T → T ⊆ B.sp → T.Nonempty → ∃ y : B.Pt, y.red.pt ∈ T)
    {E W : Set B.M} (hE : E ⊆ B.sp) (hc : IsLocallyClosed (E \ W))
    (h : ∀ y : B.Pt, y.red.pt ∈ E → y.red.pt ∈ W) : E ⊆ W := by
  intro x hx
  by_contra hw
  obtain ⟨y, hy⟩ := hB _ hc (fun z hz => hE hz.1) ⟨x, hx, hw⟩
  exact hy.2 (h y hy.1)

theorem mem_L {A : IntegralModel₂ O K} {μ : ModelModification Λ A} {s : TruncationPiece μ.B.M} {a : AbstractPiece A.Pt} (h : μ.Reps s a) (y : μ.B.Pt) :
    y.red.pt ∈ s.L ↔ y.map μ.a μ.ov ∈ a.L := by
  have hY := h.2.1.2.2 y
  have hT := h.2.2.1.2.2 y
  have hT' := h.2.2.2.2.2 y
  simp only [TruncationPiece.L, AbstractPiece.L, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_compl_iff] at hY hT hT' ⊢
  tauto

theorem L_lc {X : SmallScheme₂} (s : TruncationPiece X) : IsLocallyClosed s.L :=
  s.Y.isOpen.isLocallyClosed.inter (by rw [Set.sdiff_eq]; exact s.t.cT.isLocallyClosed.inter s.t.cT'.isOpen_compl.isLocallyClosed)

theorem L_sub {A : IntegralModel₂ O K} {μ : ModelModification Λ A}
    (hB : ∀ T : Set μ.B.M, IsLocallyClosed T → T ⊆ μ.B.sp → T.Nonempty → ∃ y : μ.B.Pt, y.red.pt ∈ T)
    {s s' : TruncationPiece μ.B.M} {a a' : AbstractPiece A.Pt} (h : μ.Reps s a) (h' : μ.Reps s' a') (hL : a.L ⊆ a'.L) : s.L ⊆ s'.L := by
  have hsp : s.L ⊆ μ.B.sp := fun x hx => h.2.2.1.2.1 hx.2.1
  have t : ∀ y : μ.B.Pt, y.red.pt ∈ s.L → y.red.pt ∈ s'.L := fun y hy => (mem_L h' y).2 (hL ((mem_L h y).1 hy))
  have h1 : s.L ⊆ (s'.Y : Set μ.B.M) := sub_of hB hsp
    (by rw [Set.sdiff_eq]; exact (L_lc s).inter s'.Y.isOpen.isClosed_compl.isLocallyClosed) fun y hy => (t y hy).1
  have h2 : s.L ⊆ s'.t.T := sub_of hB hsp
    (by rw [Set.sdiff_eq]; exact (L_lc s).inter s'.t.cT.isOpen_compl.isLocallyClosed) fun y hy => (t y hy).2.1
  have h3 : s.L ⊆ s'.t.T'ᶜ := sub_of hB hsp
    (by rw [Set.sdiff_eq, compl_compl]; exact (L_lc s).inter s'.t.cT'.isLocallyClosed) fun y hy => (t y hy).2.2
  exact fun x hx => ⟨h1 hx, h2 hx, h3 hx⟩

theorem rep_eq {A : IntegralModel₂ O K} {μ : ModelModification Λ A}
    (h3 : ∀ T T' S S', μ.Rep T S → μ.Rep T' S' → (T ⊆ T' ↔ S ⊆ S'))
    {T T' : Set μ.B.M} {S : Set A.Pt} (h : μ.Rep T S) (h' : μ.Rep T' S) : T = T' :=
  (((h3 _ _ _ _ h h').2 subset_rfl).antisymm ((h3 _ _ _ _ h' h).2 subset_rfl))

theorem le_self' {X : SmallScheme₂} (s : TruncationPiece X) : s.TruncationPieceLeOver (𝟙 X) s := fun _ => ⟨id, fun h _ => ⟨h, id, id⟩⟩

omit [Trait O K] in
theorem dgo_self (hpc : PieceCalculus Λ) (A : IntegralModel₂ O K) (hB : Bdd (A.Ψ Λ)) (s : TruncationPiece A.M) (b : ℤ) :
    dgo Λ A s s b = LinearMap.id := by
  ext c
  show (TruncationPiece.lo s s (DerivedArrowOver.id (A.Ψ Λ))).act c b = c
  rw [hpc.id s hB]
  exact DerivedArrowOver.id_act_c3 c

omit [Trait O K] in
theorem dgo_bij {A : IntegralModel₂ O K} {s s' : TruncationPiece A.M} (h : (TruncationPiece.lo s' s (DerivedArrowOver.id (A.Ψ Λ))).IsCartesianOfDegree) (b : ℤ) :
    Function.Bijective (dgo Λ A s s' b) :=
  acyc_of_isCartesianOfDegree h b b (by omega)

end DiagonalOperatorPolynomial
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace DiagonalOperatorNaturality
variable {Λ : Type} [CommRing Λ] {l : ℕ} {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K]

theorem dgo_nat (h : NearbyCycleOperatorFacts Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) {A : IntegralModel₂ O K} (hA : A.HasProperBaseChange Λ)
    (hB : Bdd (A.Ψ Λ)) (G : WeightedCorrespondence A A) {s s' : TruncationPiece A.M} (hle : s'.TruncationPieceLeOver (𝟙 _) s) (hG : G.Adm s s) (hG' : G.Adm s' s')
    (b : ℤ) : dgo Λ A s s' b ∘ₗ G.op Λ s s b = G.op Λ s' s' b ∘ₗ dgo Λ A s s' b := by
  obtain ⟨-, h2, -⟩ := h.og O K hl hL
  have e1 := (h2 A A G hA s s s s' (DiagonalOperatorPolynomial.le_self' s) hG hle).2 b
  have e2 := (h2 A A G hA s s' s' s' hle hG' (DiagonalOperatorPolynomial.le_self' s')).2 b
  rw [DiagonalOperatorPolynomial.dgo_self h.pc A hB s b, LinearMap.comp_id] at e1
  rw [DiagonalOperatorPolynomial.dgo_self h.pc A hB s' b, LinearMap.id_comp] at e2
  exact e1.symm.trans e2

theorem act_nat (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) {A : IntegralModel₂ O K} {I : Type}
    {U : I → ModelCorrespondence A A} (μ : ModelModification Λ A) {s s' : TruncationPiece μ.B.M} {b b' : ℤ} {ρ : MvPolynomial I ℤ →+* Module.End Λ (HS Λ μ.B s b)}
    {ρ' : MvPolynomial I ℤ →+* Module.End Λ (HS Λ μ.B s' b')} (hρ : IsAct U μ s b ρ) (hρ' : IsAct U μ s' b' ρ')
    (φ : HS Λ μ.B s b →ₗ[Λ] HS Λ μ.B s' b')
    (hφ : ∀ G : WeightedCorrespondence μ.B μ.B, (∀ (t : TruncationPiece μ.B.M) (c : AbstractPiece A.Pt), μ.Reps t c → c.IsStablePiece U → G.Adm t t) →
      φ ∘ₗ G.op Λ s s b = G.op Λ s' s' b' ∘ₗ φ) (p : MvPolynomial I ℤ) :
    φ ∘ₗ ρ p = ρ' p ∘ₗ φ := by
  refine DiagonalOperatorPolynomial.poly_nat φ ρ ρ' (fun g => ?_) p
  obtain ⟨G, g1, g2, g3, -⟩ := (h.gc O K hl hL).1 A A (U g) μ μ
  have hG : IsLift (U g) μ μ G := ⟨g1, g2, g3⟩
  obtain ⟨-, -, -, -, -, -, -, -, i9, -⟩ := h1 O K hl hL A
  have adm : ∀ (t : TruncationPiece μ.B.M) (c : AbstractPiece A.Pt), μ.Reps t c → c.IsStablePiece U → G.Adm t t := fun t c ht hc =>
    i9 A μ μ G t t c c ht ht (U g).Rel (fun y' y hr => (g1 y' y).1 hr) (hc g)
  rw [hρ g G hG, hρ' g G hG]
  exact hφ G adm

theorem eq_cut {X : SmallScheme₂} (s : TruncationPiece X) (hF : s.F = ∅) (hY : s.Y = ⊤) : s = TruncationPiece.cut s.t := by
  obtain ⟨F, cF, Y, dj, t⟩ := s
  dsimp only at hF hY
  subst hF hY
  rfl

end DiagonalOperatorNaturality
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)

theorem annihilation_transfer (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) : AnnihilationTransfer Λ l := by
  intro O K _ _ _ _ _ hl hL A I U hU u f g b
  obtain ⟨-, i2, i3, i4, -, -, i7, i8, -, i10⟩ := h1 O K hl hL A
  obtain ⟨j1, -, j3, -⟩ := i10 I U hU
  obtain ⟨-, -, ⟨del, hex, hdn⟩⟩ := h.og O K hl hL
  have md := h.md O K hl hL
  have hPB : ∀ μ : ModelModification Λ A, μ.B.HasProperBaseChange Λ := fun μ => (md.2.2.1 A μ).1 hU.pb
  have hBd : ∀ μ : ModelModification Λ A, Bdd (μ.B.Ψ Λ) := fun μ => ⟨0, (md.1 μ.B).2.2.1⟩
  have hlift : ∀ μ : ModelModification Λ A, ∀ T : Set μ.B.M, IsLocallyClosed T → T ⊆ μ.B.sp → T.Nonempty →
      ∃ y : μ.B.Pt, y.red.pt ∈ T := fun μ => (md.1 μ.B).2.2.2.2.2.2.2.2
  have hle : ∀ (μ : ModelModification Λ A) s s' a a', μ.Reps s a → μ.Reps s' a' → a.HasPieceMap a' → s'.TruncationPieceLeOver (𝟙 _) s :=
    fun μ s s' a a' hs hs' ht => i7 μ μ ⟨𝟙 _, Category.id_comp _, universalPushforwardBaseChange_integral _, 𝟙 _, by simp⟩ s s' a a' hs hs' ht
  have dnat : ∀ (μ : ModelModification Λ A) (s s' : TruncationPiece μ.B.M) (a a' : AbstractPiece A.Pt) (b' : ℤ)
      (ρ : MvPolynomial I ℤ →+* Module.End Λ (HS Λ μ.B s b'))
      (ρ' : MvPolynomial I ℤ →+* Module.End Λ (HS Λ μ.B s' b')), μ.Reps s a → μ.Reps s' a' → a.HasPieceMap a' →
      a.IsStablePiece U → a'.IsStablePiece U → IsAct U μ s b' ρ → IsAct U μ s' b' ρ' → ∀ p z, dgo Λ μ.B s s' b' (ρ p z) = ρ' p (dgo Λ μ.B s s' b' z) := by
    intro μ s s' a a' b' ρ ρ' hs hs' ht ha ha' hρ hρ' p z
    have := DiagonalOperatorNaturality.act_nat h h1 hl hL μ hρ hρ' (dgo Λ μ.B s s' b')
      (fun G hG => DiagonalOperatorNaturality.dgo_nat h hl hL (hPB μ) (hBd μ) G (hle μ s s' a a' hs hs' ht) (hG s a hs ha)
        (hG s' a' hs' ha') b') p
    exact LinearMap.congr_fun this z
  refine ⟨?_, ?_, ?_⟩
  · intro a₁ a₂ a₃ ht hs1 hs2 hs3 ⟨μ₀, s₁, s₂, s₃, r₁, r₂, r₃⟩
    have to12 : a₁.HasPieceMap a₂ := by
      rintro y _ rfl
      rw [ht.F₁, ht.N₁, ht.a]
      exact ⟨id, fun hN _ => ⟨hN, id, fun hy => ht.le₁ hy⟩⟩
    have to23 : a₂.HasPieceMap a₃ := by
      rintro y _ rfl
      rw [ht.F₃, ht.N₃, ht.c, ht.b]
      exact ⟨id, fun hN _ => ⟨hN, fun hy => ht.le₂ hy, id⟩⟩
    refine ⟨fun k1 k3 => ?_, fun k3 μ t₁ t₂ ρ q₁ q₂ hρ z hz => ?_⟩
    · obtain ⟨ρ₁, hρ₁, -⟩ := j1 μ₀ s₁ a₁ b r₁ hs1
      obtain ⟨ρ₂, hρ₂, -⟩ := j1 μ₀ s₂ a₂ b r₂ hs2
      obtain ⟨ρ₃, hρ₃, -⟩ := j1 μ₀ s₃ a₃ b r₃ hs3
      refine j3 μ₀ s₂ a₂ b ρ₂ u (f * g) r₂ hs2 hρ₂ fun z => ?_
      have T := i8 μ₀ s₁ s₂ s₃ a₁ a₂ a₃ r₁ r₂ r₃ ht
      have e12 := dnat μ₀ s₁ s₂ a₁ a₂ b ρ₁ ρ₂ r₁ r₂ to12 hs1 hs2 hρ₁ hρ₂
      have e23 := dnat μ₀ s₂ s₃ a₂ a₃ b ρ₂ ρ₃ r₂ r₃ to23 hs2 hs3 hρ₂ hρ₃
      obtain ⟨m, hm⟩ := k3 μ₀ s₃ ρ₃ r₃ hρ₃ (dgo Λ μ₀.B s₂ s₃ b z)
      have hz : dgo Λ μ₀.B s₂ s₃ b (ρ₂ (u ^ m * g) z) = 0 := by rw [e23, hm]
      obtain ⟨w, hw⟩ := ((hex μ₀.B s₁ s₂ s₃ T b).1 _).1 hz
      obtain ⟨m', hm'⟩ := k1 μ₀ s₁ ρ₁ r₁ hρ₁ w
      refine ⟨m + m', ?_⟩
      have e : u ^ (m + m') * (f * g) = (u ^ m' * f) * (u ^ m * g) := by ring
      rw [e, DiagonalOperatorPolynomial.mvPolynomial_action_mul_apply, ← hw, ← e12, hm', map_zero]
    · obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by ring⟩
      rw [show c + 1 - 1 = c by ring] at k3
      obtain ⟨t₃, q₃⟩ := i2 μ a₃ ⟨t₂.F, by rw [ht.F₃]; exact q₂.1⟩ ⟨_, by rw [ht.N₃]; exact q₂.2.1⟩
        ⟨t₁.t.T', by rw [ht.c]; exact q₁.2.2.2⟩ ⟨t₂.t.T', by rw [ht.b]; exact q₂.2.2.2⟩
      have T := i8 μ t₁ t₂ t₃ a₁ a₂ a₃ q₁ q₂ q₃ ht
      obtain ⟨ρ₃, hρ₃, -⟩ := j1 μ t₃ a₃ c q₃ hs3
      have dl : ∀ p w, del μ.B t₃ t₁ c (ρ₃ p w) = ρ p (del μ.B t₃ t₁ c w) := fun p w =>
        LinearMap.congr_fun (DiagonalOperatorNaturality.act_nat h h1 hl hL μ hρ₃ hρ (del μ.B t₃ t₁ c)
          (fun G hG => hdn μ.B μ.B G (hPB μ) t₁ t₂ t₃ t₁ t₂ t₃ T T (hG t₁ a₁ q₁ hs1) (hG t₂ a₂ q₂ hs2)
            (hG t₃ a₃ q₃ hs3) c) p) w
      obtain ⟨w, hw⟩ := ((hex μ.B t₁ t₂ t₃ T c).2.2 z).1 hz
      obtain ⟨m, hm⟩ := k3 μ t₃ ρ₃ q₃ hρ₃ w
      exact ⟨m, by rw [← hw, ← dl, hm, map_zero]⟩
  · intro a a' hto hcase
    have bij : ∀ (μ : ModelModification Λ A) s s', μ.Reps s a → μ.Reps s' a' → Function.Bijective (dgo Λ μ.B s s' b) := by
      intro μ s s' hs hs'
      have hle' := hle μ s s' a a' hs hs' hto
      have E : ∀ {T T' : Set μ.B.M} {S : Set A.Pt}, μ.Rep T S → μ.Rep T' S → T = T' :=
        fun hT hT' => DiagonalOperatorPolynomial.rep_eq (fun T T' S S' a b => (i3 μ T T' S S' a b).1) hT hT'
      apply DiagonalOperatorPolynomial.dgo_bij
      rcases hcase with ⟨hF, hN, hLL⟩ | ⟨hNF, hF', hN', hT, hT'⟩ | ⟨hF, hN, hNT, hLL⟩
      · have eF : s'.F = s.F := E hs'.1 (by rw [hF]; exact hs.1)
        have eY : s'.Y = s.Y :=
          TopologicalSpace.Opens.ext (compl_injective (E hs'.2.1 (by rw [hN]; exact hs.2.1)))
        have eL : s'.L = s.L := (DiagonalOperatorPolynomial.L_sub (hlift μ) hs' hs hLL.subset).antisymm
          (DiagonalOperatorPolynomial.L_sub (hlift μ) hs hs' hLL.symm.subset)
        exact h.pc.isoL Set.univ hle' (hBd μ) eF eY (fun x hx => (hx (Set.mem_univ _)).elim)
          (by rw [Set.inter_univ, Set.inter_univ, eL])
      · have hYF : (s.Y : Set μ.B.M) = s.Fᶜ := by
          have hc : (s.Y : Set μ.B.M)ᶜ = s.F := E hs.2.1 (by rw [hNF]; exact hs.1)
          rw [← hc, compl_compl]
        have eF : s'.F = ∅ := E hs'.1 (by rw [hF']; exact (i4 μ).1)
        have eY : s'.Y = ⊤ := TopologicalSpace.Opens.ext (by
          rw [TopologicalSpace.Opens.coe_top]
          exact Set.compl_empty_iff.mp (E hs'.2.1 (by rw [hN']; exact (i4 μ).1)))
        have eT : s'.t.T = s.t.T := E hs'.2.2.1 (by rw [hT]; exact hs.2.2.1)
        have eT' : s'.t.T' = s.t.T' ∪ s.F := E hs'.2.2.2 (by rw [hT']; exact (i3 μ _ _ _ _ hs.2.2.2 hs.1).2.1)
        rw [DiagonalOperatorNaturality.eq_cut s' eF eY]
        exact (h.pc.isoF s s'.t (hBd μ) hYF eT eT').2
      · have eF : s'.F = s.F := E hs'.1 (by rw [hF]; exact hs.1)
        have eY : s'.Y ≤ s.Y :=
          SetLike.coe_subset_coe.mp (Set.compl_subset_compl.mp ((i3 μ _ _ _ _ hs.2.1 hs'.2.1).1.2 hN))
        have eL : s'.L = s.L := (DiagonalOperatorPolynomial.L_sub (hlift μ) hs' hs hLL.subset).antisymm
          (DiagonalOperatorPolynomial.L_sub (hlift μ) hs hs' hLL.symm.subset)
        have hYT : (s.Y : Set μ.B.M) ∩ s.t.T ⊆ s'.Y := by
          refine DiagonalOperatorPolynomial.sub_of (hlift μ) (fun x hx => hs.2.2.1.2.1 hx.2) (by
            rw [Set.sdiff_eq]
            exact (s.Y.isOpen.isLocallyClosed.inter s.t.cT.isLocallyClosed).inter
              s'.Y.isOpen.isClosed_compl.isLocallyClosed) fun y hy => ?_
          have hY := hs.2.1.2.2 y
          have hY' := hs'.2.1.2.2 y
          have hTy := hs.2.2.1.2.2 y
          by_contra hc
          exact hNT ⟨fun hn => hY.2 hn hy.1, hTy.1 hy.2⟩ (hY'.1 hc)
        exact h.pc.isoY hle' (hBd μ) eF eY hYT eL
    refine ⟨bij, fun ha ha' ⟨μ, s, s', hs, hs'⟩ => ?_⟩
    obtain ⟨ρ, hρ, -⟩ := j1 μ s a b hs ha
    obtain ⟨ρ', hρ', -⟩ := j1 μ s' a' b hs' ha'
    have e := dnat μ s s' a a' b ρ ρ' hs hs' hto ha ha' hρ hρ'
    have hb := bij μ s s' hs hs'
    constructor
    · intro k
      refine j3 μ s' a' b ρ' u f hs' ha' hρ' fun z' => ?_
      obtain ⟨z, rfl⟩ := hb.2 z'
      obtain ⟨m, hm⟩ := k μ s ρ hs hρ z
      exact ⟨m, by rw [← e, hm, map_zero]⟩
    · intro k
      refine j3 μ s a b ρ u f hs ha hρ fun z => ?_
      obtain ⟨m, hm⟩ := k μ s' ρ' hs' hρ' (dgo Λ μ.B s s' b z)
      exact ⟨m, hb.1 (by rw [e, hm, map_zero])⟩
  · intro a k μ s ρ hs hρ z
    obtain ⟨m, hm⟩ := k μ s ρ hs hρ z
    refine ⟨m, ?_⟩
    rw [show u ^ m * (f * g) = g * (u ^ m * f) by ring, DiagonalOperatorPolynomial.mvPolynomial_action_mul_apply, hm, map_zero]
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace HeckeActionFunctoriality
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ]
theorem act_u_id {X : SmallScheme₂} (b : ℤ) (y : EtaleHypercohomology (done Λ X) b) : (DerivedArrowOver.u (𝟙 X)).act y b = y := by
  rw [DerivedArrowOver.u, DerivedArrowOver.cst_id, DerivedArrowOver.act_id_map _ _ (zero_add b), DerivedArrowOver.id_comp]
theorem act_u_comp {W X Y : SmallScheme₂} (f : W ⟶ X) (g : X ⟶ Y) (b : ℤ) (y : EtaleHypercohomology (done Λ Y) b) :
    (DerivedArrowOver.u f).act ((DerivedArrowOver.u g).act y b) b = (DerivedArrowOver.u (f ≫ g)).act y b := by
  rw [DerivedArrowOver.act_act (DerivedArrowOver.u f) (DerivedArrowOver.u g) y rfl (zero_add b) (zero_add b) (zero_add 0), DerivedArrowOver.u, DerivedArrowOver.u, DerivedArrowOver.cst_comp]
theorem isTr_iso {C C' X : SmallScheme₂} (ε : C' ⟶ C) [IsIso ε] {c : C ⟶ X} {P : D Λ X} {φ : DerivedArrowOver c 0 (done Λ C) P}
    {τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P} (h : IsTr φ τ) : IsTr ((DerivedArrowOver.u ε).comp φ (ε ≫ c) 0) τ := by
  intro T X' g g' c' P' φ' χ hb ι _ a ha hu τ' hτ' n w
  have sq₀ : IsPullback ε (ε ≫ c) c (𝟙 X) := IsPullback.of_horiz_isIso ⟨by simp⟩
  have sq : IsPullback (g' ≫ ε) c' c g := by
    have := hb.sq.paste_horiz sq₀
    simpa using this
  have key : ∀ (F : X' ⟶ X) (hF : g' ≫ ε ≫ c = F) h1 h2, φ'.comp χ F 0 h1 =
      (DerivedArrowOver.u (g' ≫ ε)).comp φ F 0 h2 := by
    rintro F rfl h1 h2
    rw [hb.w, ← DerivedArrowOver.comp_assoc (DerivedArrowOver.u g') (DerivedArrowOver.u ε) φ rfl rfl (Category.assoc _ _ _) (zero_add 0) (zero_add 0) (zero_add 0), DerivedArrowOver.u, DerivedArrowOver.u,
      DerivedArrowOver.cst_comp]
  have hbc : IsBC φ' φ (DerivedArrowOver.u (g' ≫ ε)) χ := ⟨sq, DerivedArrowOver.cst_isCartesianOfDegree _, hb.c₂, key _ (Category.assoc _ _ _).symm _ _⟩
  exact h φ' χ hbc ι a ha hu τ' hτ' n w
theorem isHk_comp_isIso {C C' X' X : SmallScheme₂} (ε : C' ⟶ C) [IsIso ε] {d₁ : C ⟶ X'} {d₂ : C ⟶ X} {b : ℤ}
    {T : EtaleHypercohomology (done Λ X') b →ₗ[Λ] EtaleHypercohomology (done Λ X) b} (h : IsPullPushOperator Λ d₁ d₂ b T) : IsPullPushOperator Λ (ε ≫ d₁) (ε ≫ d₂) b T := by
  obtain ⟨P, φ, hφ, τ, hτ, rfl⟩ := h
  have hφ' : ((DerivedArrowOver.u ε).comp φ (ε ≫ d₂) 0).IsPush :=
    DerivedArrowOver.IsPush.comp ((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 (DerivedArrowOver.cst_isCartesianOfDegree _)) hφ rfl (zero_add 0)
  refine ⟨P, _, hφ', τ, isTr_iso ε hτ, ?_⟩
  refine LinearMap.ext fun y => ?_
  simp only [LinearMap.comp_apply, trL]
  congr 1
  obtain ⟨Y, hY⟩ := (hφ.acyc b b (zero_add b)).2 (puL Λ d₁ b y)
  have hY' : ((DerivedArrowOver.u ε).comp φ (ε ≫ d₂) 0).act Y b = puL Λ (ε ≫ d₁) b y := by
    rw [← DerivedArrowOver.act_act (DerivedArrowOver.u ε) φ _ rfl (zero_add b) (zero_add b) (zero_add 0)]
    exact (congrArg (fun z => (DerivedArrowOver.u ε).act z b) hY).trans (act_u_comp ε d₁ b y)
  have e1 : (LinearEquiv.ofBijective (φ.actLinearMap b b) (hφ.acyc b b (zero_add b))).symm (puL Λ d₁ b y) = Y :=
    (LinearEquiv.symm_apply_eq _).2 hY.symm
  have e2 : (LinearEquiv.ofBijective (((DerivedArrowOver.u ε).comp φ (ε ≫ d₂) 0).actLinearMap b b) (hφ'.acyc b b (zero_add b))).symm
      (puL Λ (ε ≫ d₁) b y) = Y := (LinearEquiv.symm_apply_eq _).2 hY'.symm
  exact e1.trans e2.symm
theorem isPullPushOperator_id_trace {C X : SmallScheme₂} {c : C ⟶ X} {P : D Λ X} {φ : DerivedArrowOver c 0 (done Λ C) P} (hφ : φ.IsPush)
    {τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P} (hτ : IsTr φ τ) (b : ℤ) : IsPullPushOperator Λ (𝟙 C) c b (trL hφ τ b) := by
  refine ⟨P, φ, hφ, τ, hτ, LinearMap.ext fun y => ?_⟩
  rw [LinearMap.comp_apply, puL]
  exact congrArg (trL hφ τ b) (act_u_id b y).symm
end HeckeActionFunctoriality
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace HeckeIntertwiningCuts
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ]
theorem intertwine {I M N : Type*} [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N]
    (ψ : MvPolynomial I ℤ →+* Module.End Λ M) (ρ : MvPolynomial I ℤ →+* Module.End Λ N) (Φ : M →ₗ[Λ] N)
    (h : ∀ i x, Φ (ψ (MvPolynomial.X i) x) = ρ (MvPolynomial.X i) (Φ x)) (f : MvPolynomial I ℤ) (x : M) :
    Φ (ψ f x) = ρ f (Φ x) := by
  induction f using MvPolynomial.induction_on generalizing x with
  | C a =>
    have h1 : ψ.comp MvPolynomial.C = Int.castRingHom _ := RingHom.ext_int _ _
    have h2 : ρ.comp MvPolynomial.C = Int.castRingHom _ := RingHom.ext_int _ _
    have e1 : ψ (MvPolynomial.C a) = (a : Module.End Λ M) := by
      rw [← RingHom.comp_apply, h1, eq_intCast]
    have e2 : ρ (MvPolynomial.C a) = (a : Module.End Λ N) := by
      rw [← RingHom.comp_apply, h2, eq_intCast]
    rw [e1, e2, Module.End.intCast_apply, Module.End.intCast_apply, map_zsmul]
  | add p q hp hq => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hp, h]
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
omit [Trait O K] in
theorem map_id {A : IntegralModel₂ O K} (y : A.Pt) (h : 𝟙 A.M ≫ A.f = A.f) : y.map (𝟙 A.M) h = y :=
  Subtype.ext (Category.comp_id _)
theorem exists_cl {ν : TraitValuation O} {n q B r : ℕ} (S : Sys (K := K) ν n q B r) (y : S.X.Pt) : ∃ d, d ∈ S.Cl := by
  refine ⟨fun j => ⌈S.Δ.deg j y - 1 / 2⌉₊, S.rounding₂ y _ fun j => ?_⟩
  have h0 : (0 : ℝ) ≤ S.Δ.deg j y := le_trans (Nat.cast_nonneg _) (S.lo₀ y j)
  have h1 := Nat.le_ceil (S.Δ.deg j y - 1 / 2)
  refine ⟨?_, by linarith⟩
  rcases le_or_gt 0 (S.Δ.deg j y - 1 / 2) with h | h
  · have := Nat.ceil_lt_add_one h
    linarith
  · rw [Nat.ceil_eq_zero.2 h.le, Nat.cast_zero]
    linarith
omit [Trait O K] in
theorem smooth_genericFibre_of_range_subset {n : ℕ} (A : IntegralModel₂ O K) (Y : A.M.Opens) (hs : SmoothOfRelativeDimension n (Y.ι ≫ A.f))
    (hg : Set.range A.g ⊆ Y) : SmoothOfRelativeDimension n A.fG := by
  have H : Set.range A.g ⊆ Set.range Y.ι := by rw [Scheme.Opens.range_ι]; exact hg
  have sq := (IsOpenImmersion.isPullback_lift_id A.g Y.ι H).paste_vert A.sq
  rw [Category.id_comp] at sq
  have := smoothOfRelativeDimension_isStableUnderBaseChange (n := n)
  exact MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension n) sq hs
theorem le_all_all (X : SmallScheme₂) : (TruncationPiece.all X).TruncationPieceLeOver (𝟙 X) (TruncationPiece.all X) := by
  intro y; simp [TruncationPiece.all, ClosedPair.univ]
theorem le_cut_all (A : IntegralModel₂ O K) : (TruncationPiece.cut (spP A)).TruncationPieceLeOver (𝟙 _) (TruncationPiece.all _) := by
  intro y; simp [TruncationPiece.all, TruncationPiece.cut, ClosedPair.univ, spP, ClosedPair.cl]
theorem le_cut_cut (A : IntegralModel₂ O K) : (TruncationPiece.cut (spP A)).TruncationPieceLeOver (𝟙 _) (TruncationPiece.cut (spP A)) := by
  intro y; simp [TruncationPiece.cut, spP, ClosedPair.cl]
omit [Trait O K] in
theorem dgo_self (hp : PieceCalculus Λ) (A : IntegralModel₂ O K) (hB : Bdd (A.Ψ Λ)) (s : TruncationPiece A.M) (b : ℤ) (x : HS Λ A s b) :
    dgo Λ A s s b x = x := by
  unfold dgo
  rw [hp.id s hB]
  exact (DerivedArrowOver.act_id_map _ _ _).trans (DerivedArrowOver.id_comp _)
end HeckeIntertwiningCuts
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace LimitCellLowDegrees
open IntegralModel₂ MiddleDegreeVanishing HeckeIntertwiningCuts
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
theorem op_dgo (hp : PieceCalculus Λ) {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) (hB' : Bdd (A'.Ψ Λ)) (hB : Bdd (A.Ψ Λ))
    (H : ∀ s₁' s' s s₁, s'.TruncationPieceLeOver (𝟙 _) s₁' → γ.Adm s' s → s₁.TruncationPieceLeOver (𝟙 _) s →
      γ.Adm s₁' s₁ ∧ ∀ b, γ.op Λ s₁' s₁ b = dgo Λ A s s₁ b ∘ₗ γ.op Λ s' s b ∘ₗ dgo Λ A' s₁' s' b)
    (h1 : γ.Adm (TruncationPiece.all _) (TruncationPiece.all _)) (h2 : γ.Adm (TruncationPiece.cut (spP A')) (TruncationPiece.cut (spP A))) (b : ℤ)
    (x : HS Λ A' (TruncationPiece.all _) b) :
    dgo Λ A (TruncationPiece.all _) (TruncationPiece.cut (spP A)) b (γ.op Λ (TruncationPiece.all _) (TruncationPiece.all _) b x) =
      γ.op Λ (TruncationPiece.cut (spP A')) (TruncationPiece.cut (spP A)) b (dgo Λ A' (TruncationPiece.all _) (TruncationPiece.cut (spP A')) b x) := by
  have e1 := (H (TruncationPiece.all _) (TruncationPiece.all _) (TruncationPiece.all _) (TruncationPiece.cut (spP A)) (le_all_all _) h1 (le_cut_all A)).2 b
  have e2 := (H (TruncationPiece.all _) (TruncationPiece.cut (spP A')) (TruncationPiece.cut (spP A)) (TruncationPiece.cut (spP A)) (le_cut_all A') h2
    (le_cut_cut A)).2 b
  have := congrArg (fun T => T x) (e1.symm.trans e2)
  simp only [LinearMap.comp_apply, dgo_self hp A' hB', dgo_self hp A hB] at this
  exact this
variable [CharZero K] {l : ℕ}
theorem adm_cut (hg : GcEx Λ l) (h1 : StA1 Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) {A' A : IntegralModel₂ O K}
    (γ : WeightedCorrespondence A' A) : γ.Adm (TruncationPiece.cut (spP A')) (TruncationPiece.cut (spP A)) := by
  have hsp : ∀ y' : A'.Pt, y'.red.pt ∈ A'.sp := fun y' =>
    (((h1 O K hl hL A').2.2.2.1 (ModelModification.refl Λ A')).2.2.2 y').2 trivial
  refine (hg O K hl hL).2.2.1 A' A γ _ _ (by simp [TruncationPiece.cut]) (by simp [TruncationPiece.cut]) (by simp [TruncationPiece.cut])
    (by simp [TruncationPiece.cut, spP, ClosedPair.cl]) (by simp [TruncationPiece.cut, spP, ClosedPair.cl]) fun y' y _ => ⟨fun h => h.elim, fun _ _ =>
      ⟨by simp [TruncationPiece.cut], fun _ => hsp y', fun h => h.elim⟩⟩
omit [CharZero K] in
theorem limitCell_stable {ν : TraitValuation O} {n q B r : ℕ} (S : Sys (K := K) ν n q B r) (d : S.J → ℕ) : (S.cell₃ d).IsStablePiece S.U := by
  intro g y' y hR
  have hm := fun j => S.mono g j y' y hR
  refine ⟨fun ⟨j, hj⟩ => ⟨j, lt_of_lt_of_le hj (hm j)⟩, fun hN hF => ⟨?_, fun _ => trivial, fun h => h.elim⟩⟩
  rintro ⟨j, hj⟩
  have e1 : S.Δ.deg j y = d j := by
    by_contra hc
    exact hN ⟨j, hc⟩
  have e2 : S.Δ.deg j y' ≤ (d j : ℝ) + ((0 : ℚ) : ℝ) := by
    by_contra hc
    exact hF ⟨j, lt_of_not_ge hc⟩
  rw [Rat.cast_zero, add_zero] at e2
  exact hj (le_antisymm e2 (e1 ▸ hm j))
theorem limitCell_zero_below_degree (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) {ν : TraitValuation O} {n q B r : ℕ}
    (S : Sys (K := K) ν n q B r) (hd : S.d₀ ∈ S.Cl) (hE : ExtensionByZeroVanishingBelow Λ n S.X (S.Y S.d₀)) (b : ℤ) (hb : b < n)
    (f : MvPolynomial S.Gn ℤ) : KlA Λ S.U S.u f (S.cell₃ S.d₀) b := by
  have hlim := S.lim _ hd
  have hPB : S.X.HasProperBaseChange Λ := (h.md O K hl hL).2.1 S.X S.qp
  obtain ⟨-, -, -, c4, -, -, -, -, -, c10⟩ := h1 O K hl hL S.X
  obtain ⟨c10a, -, c10c, -⟩ := c10 _ S.U ⟨hPB, S.comm⟩
  have key : ∀ y : S.X.Pt, y.red.pt ∈ ((S.Y S.d₀ : Set S.X.M)ᶜ) ↔ ∃ j, S.Δ.deg j y ≠ S.d₀ j := by
    intro y
    rw [Set.mem_compl_iff, SetLike.mem_coe, hlim.mem y, not_forall]
  have key' : ∀ y : S.X.Pt, (∃ j, S.Δ.deg j y ≠ S.d₀ j) ↔ y ∈ S.upp S.d₀ 0 := by
    intro y
    simp only [Sys.upp, Set.mem_ofPred_eq, Rat.cast_zero, add_zero]
    exact exists_congr fun j => ⟨fun h' => lt_of_le_of_ne (S.lo₀ y j) h'.symm, fun h' => h'.ne'⟩
  let s : TruncationPiece (ModelModification.refl Λ S.X).B.M := ⟨(S.Y S.d₀ : Set S.X.M)ᶜ, (S.Y S.d₀).isOpen.isClosed_compl, S.Y S.d₀,
    disjoint_compl_left, spP S.X⟩
  have hy : ∀ y : (ModelModification.refl Λ S.X).B.Pt, y.map (ModelModification.refl Λ S.X).a (ModelModification.refl Λ S.X).ov = y := fun y =>
    map_id (A := S.X) y _
  have hsub : (S.Y S.d₀ : Set S.X.M)ᶜ ⊆ S.X.sp := Set.compl_subset_compl.2 hlim.gen
  have hrep : (ModelModification.refl Λ S.X).Reps s (S.cell₃ S.d₀) := by
    refine ⟨⟨(S.Y S.d₀).isOpen.isClosed_compl, hsub, fun y => ?_⟩,
      ⟨(S.Y S.d₀).isOpen.isClosed_compl, hsub, fun y => ?_⟩, (c4 _).2, (c4 _).1⟩
    · refine (key y).trans ((key' y).trans ?_)
      rw [hy y]
      rfl
    · refine (key y).trans ?_
      rw [hy y]
      rfl
  have hstb := limitCell_stable S S.d₀
  obtain ⟨ρ, hρ, -⟩ := c10a (ModelModification.refl Λ S.X) s _ b hrep hstb
  refine c10c _ s _ b ρ S.u f hrep hstb hρ fun z => ⟨0, ?_⟩
  have hsm : SmoothOfRelativeDimension n (s.Y.ι ≫ S.X.f) := hlim.sm
  have : Smooth (s.Y.ι ≫ S.X.f) := SmoothOfRelativeDimension.smooth n _
  have c3 := (h.gn O K hl hL).2.2
  have : Subsingleton (HS Λ (ModelModification.refl Λ S.X).B s b) := @c3 S.X n s this
    (by rw [IntegralModel₂.sp, compl_compl]; exact hlim.gen) rfl rfl hE b hb
  exact Subsingleton.elim _ _
end LimitCellLowDegrees
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace LimitCellAnnihilation
open IntegralModel₂ MiddleDegreeVanishing HeckeIntertwiningCuts LimitCellLowDegrees
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K]
  {l : ℕ}
theorem limitCell_killed_by_pow (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (h2 : AnnihilationTransfer Λ l) (h6 : CornerAnnihilation Λ l) (h8 : SwapAnnihilation Λ l)
    (hl : IsUnit (l : O)) (hL : LiftP O K) {ν : TraitValuation O} {n q B r : ℕ} (S : Sys (K := K) ν n q B r)
    (hs : SmoothOfRelativeDimension n S.X.fG) (hq : ¬ l ∣ q) (hE : ExtensionByZeroVanishingBelow Λ n S.X (S.Y S.d₀)) (b : ℤ) (hb : b < n) :
    ∀ d ∈ S.Cl, KlA Λ S.U S.u (S.Q ^ (2 * S.rk d)) (S.cell₃ d) b := by
  have hPB : S.X.HasProperBaseChange Λ := (h.md O K hl hL).2.1 S.X S.qp
  have mul : ∀ f g a, KlA Λ S.U S.u f a b → KlA Λ S.U S.u (f * g) a b := fun f g a =>
    (h2 O K hl hL S.X S.Gn S.U ⟨hPB, S.comm⟩ S.u f g b).2.2 a
  suffices H : ∀ k, ∀ d ∈ S.Cl, S.rk d = k → KlA Λ S.U S.u (S.Q ^ (2 * S.rk d)) (S.cell₃ d) b from
    fun d hd => H _ d hd rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro d hd hk
    by_cases h0 : d = S.d₀
    · subst h0
      exact limitCell_zero_below_degree h h1 hl hL S hd hE b hb _
    · obtain ⟨d', hd', i, rfl, hlt, ⟨w⟩⟩ := S.swp d hd h0
      have H := ih (S.rk d') (hk ▸ hlt) d' hd' rfl
      have H6 := h6 O K hl hL ν n q B r S hs hq d' i _ b w.lo H
      have H8 := h8 O K hl hL ν n q B r S hs hq d' i hd' hd w (2 * S.rk d') b H6
      have H' := mul _ (S.Q ^ (2 * S.rk (fun j => d' j + if j = i then 1 else 0) - (2 * S.rk d' + 2))) _ H8
      rwa [← pow_add, Nat.add_sub_cancel' (by omega)] at H'
theorem specialFibre_cut_annihilated_pow (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (h2 : AnnihilationTransfer Λ l) (h4 : LimitCellToThickCell Λ l) (h5 : AnnihilationFiltration Λ l) (h6 : CornerAnnihilation Λ l)
    (h8 : SwapAnnihilation Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) {ν : TraitValuation O} {n q B r : ℕ} (S : Sys (K := K) ν n q B r)
    (hs : SmoothOfRelativeDimension n S.X.fG) (hq : ¬ l ∣ q) (hE : ExtensionByZeroVanishingBelow Λ n S.X (S.Y S.d₀)) (b : ℤ) (hb : b < n) :
    KlA Λ S.U S.u (S.Q ^ (2 * r * B)) (AbstractPiece.cut Set.univ ∅) b := by
  have hPB : S.X.HasProperBaseChange Λ := (h.md O K hl hL).2.1 S.X S.qp
  have mul : ∀ f g a, KlA Λ S.U S.u f a b → KlA Λ S.U S.u (f * g) a b := fun f g a =>
    (h2 O K hl hL S.X S.Gn S.U ⟨hPB, S.comm⟩ S.u f g b).2.2 a
  have H : ∀ d ∈ S.Cl, KlA Λ S.U S.u (S.Q ^ (2 * r)) (S.thickCell d) b := by
    intro d hd
    have c := mul _ (S.Q ^ (2 * r - 2 * S.rk d)) _ (limitCell_killed_by_pow h h1 h2 h6 h8 hl hL S hs hq hE b hb d hd)
    rw [← pow_add, Nat.add_sub_cancel' (by have := S.rk_le d hd; omega)] at c
    have c4 := h4 O K hl hL ν n q B r S hs hq d (S.Q ^ (2 * r)) b
    exact c4.2 (c4.1 (1 / 2) (by norm_num) (by norm_num) c)
  have H5 := h5 O K hl hL ν n q B r S hs hq (S.Q ^ (2 * r)) b H
  rwa [← pow_mul] at H5
end LimitCellAnnihilation
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing HeckeActionFunctoriality HeckeIntertwiningCuts LimitCellLowDegrees LimitCellAnnihilation
variable (Λ : Type) [CommRing Λ] (l : ℕ)
theorem stA9 (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (h2 : AnnihilationTransfer Λ l) : UniformVanishingAssembly Λ l := by
  intro h4 h5 h6 h8 O K _ _ _ _ _ ν n q B r S A p hl hq hL hAqp hAsm hSpc hE b hb R _ ρ t hT P φ hφ τ hτ z
  have hB : ∀ A' : IntegralModel₂ O K, Bdd (A'.Ψ Λ) := fun A' => ⟨0, ((h.md O K hl hL).1 A').2.2.1⟩
  have hPBX : S.X.HasProperBaseChange Λ := (h.md O K hl hL).2.1 S.X S.qp
  obtain ⟨e, he⟩ := (h.gn O K hl hL).1
  obtain ⟨γ, -, -, eγ, hγ1, hγ2⟩ := (h.gc O K hl hL).2.1 S.X A p
  obtain ⟨G, -, -, -, hGw, eG, hG1, hG2⟩ := (h.gc O K hl hL).1 A S.X γ (ModelModification.refl Λ A) (ModelModification.refl Λ S.X)
  let Gp : WeightedCorrespondence S.X A := G.flip
  have hk : IsPullPushOperator Λ (Gp.e ≫ Gp.d₁) (Gp.e ≫ Gp.d₂) b (trL hφ τ b) := by
    have k0 := isHk_comp_isIso (eG.hom ≫ eγ.hom) (isPullPushOperator_id_trace hφ hτ b)
    rw [Category.comp_id] at k0
    have e1 : eG.hom ≫ eγ.hom = Gp.e ≫ Gp.d₁ := by
      rw [← hγ2]
      have := hG2
      simp only [ModelModification.refl, Category.comp_id] at this
      exact this.symm
    have e2 : (eG.hom ≫ eγ.hom) ≫ p.d = Gp.e ≫ Gp.d₂ := by
      rw [Category.assoc, ← hγ1]
      have := hG1
      simp only [ModelModification.refl, Category.comp_id] at this
      exact this.symm
    rw [e2, e1] at k0
    exact k0
  let sc : TruncationPiece (ModelModification.refl Λ S.X).B.M := TruncationPiece.cut (spP S.X)
  let Φ : EtaleHypercohomology (done Λ S.X.G) b →ₗ[Λ] HS Λ (ModelModification.refl Λ S.X).B sc b :=
    (dgo Λ S.X (TruncationPiece.all _) (TruncationPiece.cut (spP S.X)) b).comp (e S.X b).toLinearMap
  have push : ∀ x, dgo Λ A (TruncationPiece.all _) (TruncationPiece.cut (spP A)) b (e A b (trL hφ τ b x)) =
      Gp.op Λ (TruncationPiece.cut (spP S.X)) (TruncationPiece.cut (spP A)) b (Φ x) := by
    intro x
    rw [← (he S.X A Gp hPBX hGw).2 b _ hk x]
    exact op_dgo h.pc Gp (hB _) (hB _) ((h.og O K hl hL).2.1 S.X A Gp hPBX) (he S.X A Gp hPBX hGw).1
      (adm_cut h.gc h1 hl hL Gp) b _
  have hinj : ∀ x, dgo Λ A (TruncationPiece.all _) (TruncationPiece.cut (spP A)) b (e A b x) = 0 → x = 0 := by
    intro x hx
    have : Smooth A.f := SmoothOfRelativeDimension.smooth n _
    have hi := (h.gn O K hl hL).2.1 A hSpc b
    rw [← map_zero (dgo Λ A (TruncationPiece.all _) (TruncationPiece.cut (spP A)) b)] at hx
    exact (e A b).map_eq_zero_iff.1 (hi hx)
  by_cases hne : Nonempty S.X.Pt
  swap
  · have : IsEmpty S.X.Pt := not_nonempty_iff.1 hne
    have : Unique (S.X.Pt →₀ ℤ) := Finsupp.uniqueOfLeft
    have hk0 : Gp.hk = 0 := LinearMap.ext fun _ => Subsingleton.elim _ _
    have hz := (h.oz O K hl hL) S.X A Gp hPBX hk0 _ _ (adm_cut h.gc h1 hl hL Gp) subset_rfl b
    refine ⟨0, fun f => hinj _ ?_⟩
    rw [push, hz]
    rfl
  obtain ⟨y⟩ := hne
  obtain ⟨d, hd⟩ := exists_cl S y
  have hsm := smooth_genericFibre_of_range_subset S.X (S.Y d) (S.lim d hd).sm (S.lim d hd).gen
  obtain ⟨-, -, -, c4, -, -, -, -, -, c10⟩ := h1 O K hl hL S.X
  obtain ⟨c10a, -, -, -⟩ := c10 _ S.U ⟨hPBX, S.comm⟩
  have hrep : (ModelModification.refl Λ S.X).Reps sc (AbstractPiece.cut Set.univ ∅) := by
    have hc : ((⊤ : (ModelModification.refl Λ S.X).B.M.Opens) : Set (ModelModification.refl Λ S.X).B.M)ᶜ = ∅ := by simp
    refine ⟨(c4 _).1, ?_, (c4 _).2, (c4 _).1⟩
    show (ModelModification.refl Λ S.X).Rep ((⊤ : (ModelModification.refl Λ S.X).B.M.Opens) : Set (ModelModification.refl Λ S.X).B.M)ᶜ ∅
    rw [hc]
    exact (c4 _).1
  have hstb : (AbstractPiece.cut (Set.univ : Set S.X.Pt) ∅).IsStablePiece S.U := fun g y' y _ => by simp [AbstractPiece.cut]
  obtain ⟨ρc, hρc, -⟩ := c10a (ModelModification.refl Λ S.X) sc _ b hrep hstb
  have hkil := specialFibre_cut_annihilated_pow h h1 h2 h4 h5 h6 h8 hl hL S hsm hq hE b hb (ModelModification.refl Λ S.X) sc ρc hrep hρc
  let ψ : MvPolynomial S.Gn ℤ →+* Module.End Λ (EtaleHypercohomology (done Λ S.X.G) b) := ρ.comp (MvPolynomial.aeval t).toRingHom
  have hgen : ∀ g x, Φ (ψ (MvPolynomial.X g) x) = ρc (MvPolynomial.X g) (Φ x) := by
    intro g x
    obtain ⟨Gg, hr, hh, hkh, hw, eg, hg1, hg2⟩ :=
      (h.gc O K hl hL).1 S.X S.X (S.U g) (ModelModification.refl Λ S.X) (ModelModification.refl Λ S.X)
    have hIs : IsPullPushOperator Λ (Gg.e ≫ Gg.d₁) (Gg.e ≫ Gg.d₂) b (ρ (t g)) := by
      have k := isHk_comp_isIso eg.hom (hT g)
      have e1 : eg.hom ≫ (S.U g).d₁ = Gg.e ≫ Gg.d₁ := by
        have := hg1
        simp only [ModelModification.refl, Category.comp_id] at this
        exact this.symm
      have e2 : eg.hom ≫ (S.U g).d₂ = Gg.e ≫ Gg.d₂ := by
        have := hg2
        simp only [ModelModification.refl, Category.comp_id] at this
        exact this.symm
      rw [e1, e2] at k
      exact k
    rw [hρc g Gg ⟨hr, hh, hkh⟩]
    have e0 : ψ (MvPolynomial.X g) = ρ (t g) := by simp [ψ]
    rw [e0]
    show dgo Λ S.X _ _ b (e S.X b (ρ (t g) x)) = _
    rw [← (he S.X S.X Gg hPBX hw).2 b _ hIs x]
    exact op_dgo h.pc Gg (hB _) (hB _) ((h.og O K hl hL).2.1 S.X S.X Gg hPBX) (he S.X S.X Gg hPBX hw).1
      (adm_cut h.gc h1 hl hL Gg) b _
  obtain ⟨m, hm⟩ := hkil (Φ z)
  refine ⟨m, fun f => hinj _ ?_⟩
  have hF : ρ (MvPolynomial.aeval t f * (∏ g, t g) ^ m * MvPolynomial.aeval t S.Q ^ (2 * r * B)) =
      ψ (f * (S.u ^ m * S.Q ^ (2 * r * B))) := by
    simp [ψ, Sys.u, map_prod, mul_assoc]
  rw [push, hF, intertwine ψ ρc Φ hgen, map_mul, Module.End.mul_apply, hm, map_zero]
  exact map_zero _
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace OpenPullbackFunctions
set_option linter.unusedSectionVars false
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {Λ : Type} [CommRing Λ]

theorem fn_comp' {X Y Z : SmallScheme₂} (a : X ⟶ Y) (b : Y ⟶ Z) (s : Γ(Z, ⊤)) : fn a (fn b s) = fn (a ≫ b) s := by
  simp only [fn, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

theorem pullback_globalConstant {X Y : SmallScheme₂} (a : X ⟶ Y) (f : Y ⟶ Sp O) (t : O) : fn a (globalConstant f t) = globalConstant (a ≫ f) t := fn_comp' a f _

theorem globalConstant_mul {X : SmallScheme₂} (f : X ⟶ Sp O) (a b : O) : globalConstant f (a * b) = globalConstant f a * globalConstant f b := by
  simp [globalConstant]

theorem ev_top {A : IntegralModel₂ O K} (y : A.Pt) (h) (s : Γ(A.M, ⊤)) :
    y.ev (W := ⊤) h s = (Scheme.ΓSpecIso (.of O)).hom (fn y.1 s) := by
  unfold Pt.ev
  congr 2

theorem res_fn {T T' : SmallScheme₂} (g : T' ⟶ T) (V : T.Opens) (s : Γ(T, ⊤)) :
    T'.presheaf.map (homOfLE (le_top : g ⁻¹ᵁ V ≤ ⊤)).op (fn g s) = g.app V (T.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s) := by
  have := g.naturality (homOfLE (le_top : V ≤ ⊤)).op
  exact (congr(($this) s)).symm

theorem locallyDvdComparable_pullback {T T' : SmallScheme₂} (g : T' ⟶ T) {f : T ⟶ Sp O} {s : Γ(T, ⊤)} {t : O} (h : LocallyDvdComparable f s t) :
    LocallyDvdComparable (g ≫ f) (fn g s) t := fun x => by
  obtain ⟨V, hx, hd⟩ := h (g x)
  refine ⟨g ⁻¹ᵁ V, hx, ?_⟩
  rw [← pullback_globalConstant, res_fn, res_fn]
  exact hd.imp (map_dvd (g.app V).hom) (map_dvd (g.app V).hom)

theorem divL_of_dvd_of_dvd {T : SmallScheme₂} {f : T ⟶ Sp O} {s : Γ(T, ⊤)} {t t' : O} (h : LocallyDvdComparable f s t) (d : t ∣ t') (d' : t' ∣ t) :
    LocallyDvdComparable f s t' := fun x => by
  obtain ⟨V, hx, hd⟩ := h x
  have k : ∀ {a b : O}, a ∣ b → T.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (globalConstant f a) ∣
      T.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (globalConstant f b) := by
    rintro a _ ⟨c, rfl⟩
    rw [globalConstant_mul, map_mul]
    exact dvd_mul_right _ _
  exact ⟨V, hx, hd.imp (k d').trans fun e => e.trans (k d)⟩

theorem properBaseChange_of_comp {B B' X : SmallScheme₂} (q : B ⟶ B') (a : B' ⟶ X) [IsSeparated a] [IsProper (q ≫ a)] (h : UniversalPushforwardBaseChange Λ (q ≫ a)) : UniversalPushforwardBaseChange Λ q := by
  let γ : B ⟶ pullback (q ≫ a) a := pullback.lift (𝟙 _) q (by simp)
  have e : γ ≫ pullback.fst _ _ = 𝟙 _ := pullback.lift_fst _ _ _
  have : IsClosedImmersion (γ ≫ pullback.fst (q ≫ a) a) := by rw [e]; infer_instance
  have : IsClosedImmersion γ := IsClosedImmersion.of_comp γ (pullback.fst (q ≫ a) a)
  have := (universalPushforwardBaseChange_integral (Λ := Λ) γ).comp (h.bc (IsPullback.of_hasPullback (q ≫ a) a))
  rwa [show γ ≫ pullback.snd (q ≫ a) a = q from pullback.lift_snd _ _ _] at this

theorem isPullback_id_opens_inclusion {G X : SmallScheme₂} (g : G ⟶ X) (V : X.Opens) (g' : G ⟶ V) (w : g' ≫ V.ι = g) : IsPullback g' (𝟙 G) V.ι g :=
  ⟨⟨by simp [w]⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.snd) (fun s => by
    rw [← cancel_mono V.ι, Category.assoc, w, s.condition]) (fun s => by simp) (fun s m _ h => by simpa using h)⟩⟩

theorem quasiSeparated_open {X : SmallScheme₂} [IsQuasiCompactSeparated X] (hN : TopologicalSpace.NoetherianSpace X) (V : X.Opens) : IsQuasiCompactSeparated V where
  qc := isCompact_iff_compactSpace.1 (TopologicalSpace.NoetherianSpace.isCompact (V : Set X))
  sep := ⟨by rw [← terminal.comp_from V.ι]; infer_instance⟩
end OpenPullbackFunctions
open OpenPullbackFunctions in
theorem stepAf (Λ : Type) [CommRing Λ] (l : ℕ) (N : ModuleCat.{0} Λ) (hD : ArrowVanishingFormalProperties Λ) (hC : AffineGlobalFunctionCase Λ l N) (hF : FlatModificationQuotientFunction Λ l)
    (hB : AffineBlowupFlatPart Λ l) (hA : ModelProperties Λ l) : AffineModelVanishingStep Λ l N := by
  intro O K _ _ _ _ _ hl hL ν U _ n _ σ t₀ h0 hσ e₁ p₁
  have hd : IsDomain O := (inferInstance : Trait O K).dom
  obtain ⟨a1, -, -, a4, -⟩ := hA O K hl hL
  have pT := fun B : IntegralModel₂ O K => (a1 B).2.2.2.2.2.2.2.2
  obtain ⟨s₁, s10, s1v⟩ := ν.sur e₁ p₁.le
  obtain ⟨β, -, univ, -, O', m, hsp, hm, -, hpt⟩ := hB O K hl hL ν U σ s₁ t₀ s10 h0 hσ
  have aff : IsAffine (O' : SmallScheme₂) := isAffine_of_isAffineHom m
  have rg : Set.range β.B.g ⊆ Set.range O'.ι := by
    rw [Scheme.Opens.range_ι]
    exact fun x hx => hsp (fun c => c hx)
  let gO : β.B.G ⟶ O' := IsOpenImmersion.lift O'.ι β.B.g rg
  have wO : gO ≫ O'.ι = β.B.g := IsOpenImmersion.lift_fac _ _ _
  let Φ : Fib O K (O'.ι ≫ β.B.f) :=
    { G := β.B.G, g := gO, fG := β.B.fG,
      sqG := by simpa using ((isPullback_id_opens_inclusion β.B.g O' gO wO).paste_vert β.B.sq),
      S := pullback (O'.ι ≫ β.B.f) (specMapOfRingHom₂ (residue O)), i := pullback.fst _ _, fS := pullback.snd _ _,
      sqS := IsPullback.of_hasPullback _ _ }
  have sm : SmoothOfRelativeDimension n Φ.fG := by
    have := (inferInstance : Trait O K).op
    have e : β.B.fG = β.d ≫ U.fG := by
      rw [← cancel_mono (specMapOfRingHom₂ (algebraMap O K)), Category.assoc, ← U.sq.w, ← Category.assoc, β.w, Category.assoc, β.ov, β.B.sq.w]
    have : SmoothOfRelativeDimension (0 + n) (β.d ≫ U.fG) := inferInstance
    rw [zero_add, ← e] at this
    exact this
  obtain ⟨t, t0, tm, H⟩ := hC O K hl hL (valRing hL).toPreValuationRing (notField hL) (O'.ι ≫ β.B.f) Φ n
    (fn (O'.ι ≫ β.a) σ) t₀ h0 (by
      have := map_dvd (O'.ι ≫ β.a).appTop.hom hσ
      rwa [show (O'.ι ≫ β.a).appTop.hom (globalConstant U.f t₀) = globalConstant (O'.ι ≫ β.B.f) t₀ from
        (pullback_globalConstant _ _ _).trans (by rw [Category.assoc, β.ov])] at this)
  obtain ⟨c, c0, cv⟩ := exists_rat_btwn (ValuationEvaluation.v_pos ν t0 tm)
  refine ⟨min e₁ c, lt_min p₁ (by exact_mod_cast c0), min_le_left _ _, ?_⟩
  intro μ _ e t₁ t₂ e0 he t10 t20 v1 v2 d1 d2 T₁ T₂ r₁ r₂ K' φ hφ
  obtain ⟨q, hq, -⟩ := univ μ.B.M μ.a (by rw [μ.ov]; infer_instance) (by
    rw [μ.ov]
    exact divL_of_dvd_of_dvd d1 ((ν.dvd _ _ t10 s10).2 (by rw [v1, s1v])) ((ν.dvd _ _ s10 t10).2 (by rw [v1, s1v])))
  have qo : q ≫ β.B.f = μ.B.f := by rw [← β.ov, ← Category.assoc, hq, μ.ov]
  have pq : UniversalPushforwardBaseChange Λ q := by
    have : IsProper (q ≫ β.a) := by rw [hq]; infer_instance
    exact properBaseChange_of_comp q β.a (hq ▸ μ.pbc)
  have sβ := ((a4 β.B U β.a β.d β.w).2 β.ov).1
  let d : μ.B.G ⟶ β.B.G := sβ.lift (μ.B.g ≫ q) μ.d (by rw [Category.assoc, hq, μ.w])
  have wd : d ≫ β.B.g = μ.B.g ≫ q := sβ.lift_fst _ _ _
  have : IsIso (d ≫ β.d) := by rw [show d ≫ β.d = μ.d from sβ.lift_snd _ _ _]; infer_instance
  have : IsIso d := IsIso.of_isIso_comp_right d β.d
  obtain ⟨sq, hsp'⟩ := (a4 μ.B β.B q d wd).2 qo
  have rZ : μ.Rep (q ⁻¹' (O' : Set β.B.M)ᶜ) {y | (e₁ : ℝ) < ν.v (y.ev (W := ⊤) (by simp) σ)} := by
    refine ⟨O'.isOpen.isClosed_compl.preimage q.continuous, fun x hx => ?_, fun y => ?_⟩
    · rw [← hsp']
      by_contra c
      exact hx (hsp c)
    · have e1 : q y.red.pt = (y.map q qo).red.pt := by
        simp [SpecialFibrePoints₂.pt, Pt.red, Pt.map]
        rfl
      have e2 : (y.map q qo).map β.a β.ov = y.map μ.a μ.ov := Subtype.ext (by simp [Pt.map, hq])
      have := hpt (y.map q qo)
      rw [e2, s1v] at this
      rw [Set.mem_preimage, e1, Set.mem_compl_iff]
      exact (not_congr this).trans not_le
  have eT : T₁ = q ⁻¹' (O' : Set β.B.M)ᶜ :=
    (RepresentativeChain.rep_mono r₁ rZ subset_rfl (pT _)).antisymm (RepresentativeChain.rep_mono rZ r₁ subset_rfl (pT _))
  have i12 : T₁ ⊆ T₂ := RepresentativeChain.rep_mono r₁ r₂ (fun y hy => by
    have : (e : ℝ) ≤ e₁ := by exact_mod_cast he.trans (min_le_left _ _)
    exact this.trans_lt hy) (pT _)
  have qs := quasiSeparated_open (a1 μ.B).1 (q ⁻¹ᵁ O')
  have rg' : Set.range (inv d ≫ μ.B.g) ⊆ Set.range (q ⁻¹ᵁ O').ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    show q ((inv d ≫ μ.B.g) x) ∈ O'
    rw [← Scheme.Hom.comp_apply, Category.assoc, ← wd, IsIso.inv_hom_id_assoc]
    exact hsp fun c => c ⟨x, rfl⟩
  let g' : β.B.G ⟶ q ⁻¹ᵁ O' := IsOpenImmersion.lift _ (inv d ≫ μ.B.g) rg'
  have wg : g' ≫ (q ⁻¹ᵁ O').ι = inv d ≫ μ.B.g := IsOpenImmersion.lift_fac _ _ _
  have big : IsPullback (g' ≫ (q ⁻¹ᵁ O').ι) (𝟙 _) q (gO ≫ O'.ι) := by
    rw [wg, wO]
    simpa using (IsPullback.of_horiz_isIso (fst := inv d) (snd := 𝟙 β.B.G) (f := d) (g := 𝟙 _) ⟨by simp⟩).paste_horiz sq
  have sq' : IsPullback g' (𝟙 _) (q ∣_ O') gO := IsPullback.of_right big (by
    rw [← cancel_mono O'.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, big.w, Category.assoc])
    (isPullback_morphismRestrict q O').flip
  let V₂ : μ.B.M.Opens := ⟨T₂ᶜ, r₂.1.isOpen_compl⟩
  obtain ⟨τ, hτ⟩ := (hF O K hl hL ν μ.B).2.2 V₂ (fn V₂.ι (fn μ.a σ)) t₂ t₀ t20 h0 (by
      have := map_dvd (V₂.ι ≫ μ.a).appTop.hom hσ
      rwa [show (V₂.ι ≫ μ.a).appTop.hom (globalConstant U.f t₀) = globalConstant (V₂.ι ≫ μ.B.f) t₀ from
        (pullback_globalConstant _ _ _).trans (by rw [Category.assoc, μ.ov]), show (V₂.ι ≫ μ.a).appTop.hom σ = fn V₂.ι (fn μ.a σ) from
        (fn_comp' _ _ _).symm] at this) (locallyDvdComparable_pullback V₂.ι d2) V₂ le_rfl (fun y y' hy hy' => by
      have := (not_congr (r₂.2.2 y)).1 hy'
      rw [Set.mem_ofPred_eq, not_lt] at this
      rw [fn_comp', hy, fn_comp', v2]
      exact (congrArg ν.v (ev_top (y.map μ.a μ.ov) _ σ)).symm.trans_le this)
  obtain ⟨u, hu⟩ := (ν.dvd t₂ t t20 t0).2 (by
    have : (e : ℝ) ≤ c := by exact_mod_cast he.trans (min_le_right _ _)
    rw [v2]
    exact this.trans cv.le)
  have sqK : IsPullback (inv d) g' μ.B.g (q ⁻¹ᵁ O').ι :=
    (isPullback_id_opens_inclusion μ.B.g (q ⁻¹ᵁ O') (d ≫ g') (by rw [Category.assoc, wg, IsIso.hom_inv_id_assoc])).flip.of_iso (asIso d) (Iso.refl _)
      (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)
  have nt := (a1 μ.B).1
  obtain ⟨φ', hbc⟩ := exists_isBC sqK φ (DerivedArrowOver.cst (inv d) N) (DerivedArrowOver.cartesianArrow (q ⁻¹ᵁ O').ι K') (DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hφ' : φ'.IsPush := baseChangeAlong_etale _ _ φ' φ _ _ hbc (bounded_single₂ _) hφ
  have bK : Bdd K' := hφ.bdd (bounded_single₂ _)
  have G := H (q ∣_ O') g' (pq.bc (isPullback_morphismRestrict q O').flip) sq' ((q ⁻¹ᵁ O').ι ⁻¹ᵁ V₂)
    (fn ((q ⁻¹ᵁ O').ι ∣_ V₂) (τ * globalConstant (V₂.ι ≫ μ.B.f) u))
    (((q ⁻¹ᵁ O').ι.isOpenEmbedding.isInducing.noetherianSpace).isCompact _) (by
      rintro _ ⟨x, rfl⟩
      show (q ⁻¹ᵁ O').ι (g' x) ∈ T₂ᶜ
      rw [← Scheme.Hom.comp_apply, wg, Scheme.Hom.comp_apply]
      exact fun c => r₂.2.1 c ⟨_, rfl⟩) (by
      have k : ((q ⁻¹ᵁ O').ι ⁻¹ᵁ V₂).ι ≫ q ∣_ O' ≫ O'.ι = ((q ⁻¹ᵁ O').ι ∣_ V₂) ≫ V₂.ι ≫ q := by
        rw [morphismRestrict_ι, ← Category.assoc, ← Category.assoc, morphismRestrict_ι]
      have k1 : fn (((q ⁻¹ᵁ O').ι ⁻¹ᵁ V₂).ι ≫ q ∣_ O') (fn (O'.ι ≫ β.a) σ) = fn ((q ⁻¹ᵁ O').ι ∣_ V₂) (fn V₂.ι (fn μ.a σ)) := by
        rw [fn_comp', fn_comp', fn_comp', ← hq]
        congr 1
        simpa using congr($k ≫ β.a)
      have k2 : ((q ⁻¹ᵁ O').ι ⁻¹ᵁ V₂).ι ≫ q ∣_ O' ≫ O'.ι ≫ β.B.f = ((q ⁻¹ᵁ O').ι ∣_ V₂) ≫ V₂.ι ≫ μ.B.f := by
        rw [← qo]
        simpa using congr($k ≫ β.B.f)
      rw [Scheme.homOfLE_rfl] at hτ
      have hτ' : τ * fn V₂.ι (fn μ.a σ) = globalConstant (V₂.ι ≫ μ.B.f) t₂ := by simpa [fn] using hτ
      rw [k1, k2, ← pullback_globalConstant ((q ⁻¹ᵁ O').ι ∣_ V₂) (V₂.ι ≫ μ.B.f) t, hu, globalConstant_mul, ← hτ', ← map_mul]
      congr 1
      ring) φ' hφ'
  have cW : IsClosed (β.a ⁻¹' SectionZeroSet σ) := (U.M.basicOpen σ).isOpen.isClosed_compl.preimage β.a.continuous
  have G₁ := hD.on (q ⁻¹ᵁ O').ι O'.ι (q ∣_ O') q (DerivedArrowOver.cartesianArrow _ K') (β.a ⁻¹' SectionZeroSet σ) ∅ T₂ (isPullback_morphismRestrict q O').flip bK
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) cW isClosed_empty r₂.1 (Set.empty_subset _) (by
      have e1 : O'.ι ⁻¹' (β.a ⁻¹' SectionZeroSet σ) = SectionZeroSet (fn (O'.ι ≫ β.a) σ) := by
        have := Scheme.preimage_basicOpen_top (O'.ι ≫ β.a) σ
        ext x
        show ¬ β.a (O'.ι x) ∈ U.M.basicOpen σ ↔ ¬ x ∈ (O' : SmallScheme₂).basicOpen ((O'.ι ≫ β.a).appTop σ)
        rw [← this, ← Scheme.Hom.comp_apply]
        rfl
      have e2 : (q ⁻¹ᵁ O').ι ⁻¹' T₂ = (((q ⁻¹ᵁ O').ι ⁻¹ᵁ V₂ : (q ⁻¹ᵁ O' : SmallScheme₂).Opens) : Set (q ⁻¹ᵁ O' : SmallScheme₂))ᶜ := by
        ext x
        exact not_not.symm
      rw [e1, e2]
      exact G)
  have G₂ := hD.ext (q ⁻¹ᵁ O').ι q K' _ (O' : Set β.B.M)ᶜ T₂ pq bK cW O'.isOpen.isClosed_compl r₂.1 (eT ▸ i12)
    (by rw [Scheme.Opens.range_ι, Set.preimage_compl, compl_compl]; rfl) G₁
  rw [eT, ← hq]
  exact hD.comp q β.a K' _ _ _ bK G₂
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
def IsUniversalDivisionChart {Y X : SmallScheme₂} (p : Y ⟶ X) (τ : Γ(Y, ⊤)) (σ c : Γ(X, ⊤)) : Prop := τ * fn p σ = fn p c ∧
  ∀ ⦃Z : SmallScheme₂⦄ (a : Z ⟶ X) (τ' : Γ(Z, ⊤)), τ' * fn a σ = fn a c → ∃! q : Z ⟶ Y, q ≫ p = a ∧ fn q τ = τ'
variable (Λ : Type) [CommRing Λ] (l : ℕ)
def ChartPushforwardStalkColimit : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (ν : TraitValuation O) ⦃X : SmallScheme₂⦄ [IsQuasiCompactSeparated X] (f : X ⟶ Sp O) (σ : Γ(X, ⊤))
  (t u : ℕ → O), (∀ m, t m = u m * t (m + 1)) → (∀ m, t m ≠ 0) → (∀ a : O, a ≠ 0 → 0 < ν.v a → ∃ m, ν.v (t m) < ν.v a) →
  ∀ (Y : ℕ → SmallScheme₂) [∀ m, IsQuasiCompactSeparated (Y m)] (p : ∀ m, Y m ⟶ X) (τ : ∀ m, Γ(Y m, ⊤)), (∀ m, IsUniversalDivisionChart (p m) (τ m) σ (globalConstant f (t m))) →
  ∀ (tr : ∀ m m', m ≤ m' → (Y m' ⟶ Y m)) (htr : ∀ m m' h, tr m m' h ≫ p m = p m')
    (lam : ∀ m, (X.basicOpen σ : SmallScheme₂) ⟶ Y m) (hlam : ∀ m, lam m ≫ p m = (X.basicOpen σ).ι)
    (J : D Λ X), Bdd J → VanOn J (f ⁻¹' {closedPoint O}) →
  ∀ (V : ℕ → D Λ X) (φ : ∀ m, DerivedArrowOver (p m) 0 ((derivedEtalePullback Λ (p m)).obj J) (V m))
    (V₀ : D Λ X) (φ₀ : DerivedArrowOver (X.basicOpen σ).ι 0 ((derivedEtalePullback Λ (X.basicOpen σ).ι).obj J) V₀)
    (ρ : ∀ m m', m ≤ m' → DerivedArrowOver (𝟙 X) 0 (V m') (V m)) (β : ∀ m, DerivedArrowOver (𝟙 X) 0 V₀ (V m)),
  (∀ m, (φ m).IsPush) → φ₀.IsPush →
  (∀ m m' h, (φ m').comp (ρ m m' h) (p m') 0 = (DerivedArrowOver.tr J (tr m m' h) _ _ (htr m m' h)).comp (φ m) (p m') 0 (htr m m' h)) →
  (∀ m, φ₀.comp (β m) (X.basicOpen σ).ι 0 = (DerivedArrowOver.tr J (lam m) _ _ (hlam m)).comp (φ m) (X.basicOpen σ).ι 0 (hlam m)) →
  ∀ w : GPt X, IsCohomologyColimitAt Λ V V₀ ρ β w.x
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
namespace ChartPullbackRestriction
open EtaleDuality.FunctionPullbackUnits EtaleDuality.ProjStandardCharts

theorem exists_isPullback_of_isCh {Y X Y' T : SmallScheme₂} {p : Y ⟶ X} {τ : Γ(Y, ⊤)} {σ c : Γ(X, ⊤)} (h : IsUniversalDivisionChart p τ σ c) (s : T ⟶ X) {p' : Y' ⟶ T}
    {τ' : Γ(Y', ⊤)} (h' : IsUniversalDivisionChart p' τ' (fn s σ) (fn s c)) : ∃ q : Y' ⟶ Y, IsPullback q p' p s := by
  obtain ⟨q, ⟨hq, hτ⟩, -⟩ := h.2 (p' ≫ s) τ' (by rw [_root_.EtaleDuality.FunctionPullbackUnits.fn_comp, _root_.EtaleDuality.FunctionPullbackUnits.fn_comp]; exact h'.1)
  have ex : ∀ (c₀ : PullbackCone p s), fn c₀.fst τ * fn c₀.snd (fn s σ) = fn c₀.snd (fn s c) := fun c₀ => by
    rw [← _root_.EtaleDuality.FunctionPullbackUnits.fn_comp, ← _root_.EtaleDuality.FunctionPullbackUnits.fn_comp, ← c₀.condition, _root_.EtaleDuality.FunctionPullbackUnits.fn_comp, _root_.EtaleDuality.FunctionPullbackUnits.fn_comp, ← _root_.EtaleDuality.FunctionPullbackUnits.fn_mul, h.1]
  refine ⟨q, ⟨hq⟩, ⟨PullbackCone.IsLimit.mk _ (fun c₀ => (h'.2 c₀.snd _ (ex c₀)).choose) (fun c₀ => ?_)
    (fun c₀ => (h'.2 c₀.snd _ (ex c₀)).choose_spec.1.1) fun c₀ m h₁ h₂ => ?_⟩⟩
  · have sp := (h'.2 c₀.snd _ (ex c₀)).choose_spec.1
    refine (h.2 (c₀.fst ≫ p) (fn c₀.fst τ) (by rw [_root_.EtaleDuality.FunctionPullbackUnits.fn_comp, _root_.EtaleDuality.FunctionPullbackUnits.fn_comp, ← _root_.EtaleDuality.FunctionPullbackUnits.fn_mul, h.1])).unique ⟨?_, ?_⟩ ⟨rfl, rfl⟩
    · rw [Category.assoc, hq, ← Category.assoc, sp.1, c₀.condition]
    · rw [_root_.EtaleDuality.FunctionPullbackUnits.fn_comp, hτ, sp.2]
  · refine (h'.2 c₀.snd _ (ex c₀)).choose_spec.2 m ⟨h₂, ?_⟩
    rw [← hτ, ← _root_.EtaleDuality.FunctionPullbackUnits.fn_comp, h₁]

theorem isCh_naiveChartFamily {O A : Type} [CommRing O] [CommRing A] [Algebra O A] (σ : A) (t : O) :
    IsUniversalDivisionChart (specMapOfRingHom₂ (algebraMap A (NaiveChartFamily A (fun _ : Fin 1 => σ) t))) (gf (Ideal.Quotient.mk _ (MvPolynomial.X 0))) (gf σ)
      (gf (algebraMap O A t)) := by
  have rel : (Ideal.Quotient.mk _ (MvPolynomial.X 0) : NaiveChartFamily A (fun _ : Fin 1 => σ) t) * algebraMap A _ σ =
      algebraMap A _ (algebraMap O A t) := by
    rw [mul_comm, ← sub_eq_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨0, rfl⟩)
  refine ⟨?_, fun Z a τ' hτ => ?_⟩
  · rw [fn_specMap, fn_specMap, ← map_mul]
    exact congrArg _ rel
  · let b : A →+* Γ(Z, ⊤) := a.appTop.hom.comp (Scheme.ΓSpecIso (.of A)).inv.hom
    let φ : NaiveChartFamily A (fun _ : Fin 1 => σ) t →+* Γ(Z, ⊤) := _root_.Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom b fun _ => τ') (by
      intro x hx
      refine (Ideal.span_le (I := RingHom.ker _)).2 ?_ hx
      rintro _ ⟨j, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
      rw [mul_comm, sub_eq_zero]
      exact hτ)
    have φC : ∀ r : A, φ (algebraMap A _ r) = b r := fun r => MvPolynomial.eval₂Hom_C b (fun _ => τ') r
    have φX : φ (Ideal.Quotient.mk _ (MvPolynomial.X 0)) = τ' := MvPolynomial.eval₂Hom_X' b (fun _ => τ') 0
    refine ⟨Z.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ), ⟨hom_spec_ext_of_sections fun r => ?_, (fn_toSpecΓ φ _).trans φX⟩, ?_⟩
    · rw [_root_.EtaleDuality.FunctionPullbackUnits.fn_comp, fn_specMap]
      exact (fn_toSpecΓ φ _).trans (φC r)
    · rintro q ⟨hq, hq'⟩
      refine hom_spec_ext_of_sections fun r => ?_
      rw [fn_toSpecΓ]
      let ψ : NaiveChartFamily A (fun _ : Fin 1 => σ) t →+* Γ(Z, ⊤) := q.appTop.hom.comp (Scheme.ΓSpecIso (.of _)).inv.hom
      have : ψ = φ := Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun r => by
        refine Eq.trans ?_ (φC r).symm
        show fn q (gf (algebraMap A _ r)) = fn a (gf r)
        rw [← hq, _root_.EtaleDuality.FunctionPullbackUnits.fn_comp, fn_specMap]
        rfl) fun j => by
        rw [Subsingleton.elim j 0]
        exact hq'.trans φX.symm)
      exact congr($this r)

variable {Λ : Type} [CommRing Λ]
structure Bc {X T Y Y' : SmallScheme₂} (J : D Λ X) (s : T ⟶ X) {p : Y ⟶ X} (p' : Y' ⟶ T) (q : Y' ⟶ Y) {V : D Λ X}
    (φ : DerivedArrowOver p 0 ((derivedEtalePullback Λ p).obj J) V) where
  ψ : DerivedArrowOver q 0 ((derivedEtalePullback Λ p').obj ((derivedEtalePullback Λ s).obj J)) ((derivedEtalePullback Λ p).obj J)
  φ' : DerivedArrowOver p' 0 ((derivedEtalePullback Λ p').obj ((derivedEtalePullback Λ s).obj J)) ((derivedEtalePullback Λ s).obj V)
  hψ : ψ.ce ≫ (DerivedArrowOver.cartesianArrow p J).ce = (DerivedArrowOver.cartesianArrow p' _).ce ≫ (DerivedArrowOver.cartesianArrow s J).ce
  w : φ'.ce ≫ (DerivedArrowOver.cartesianArrow s V).ce = ψ.ce ≫ φ.ce
  push : φ'.IsPush

theorem nonempty_baseChangedDirectImage {X T Y Y' : SmallScheme₂} (J : D Λ X) (hJ : Bdd J) (s : T ⟶ X) {p : Y ⟶ X} {p' : Y' ⟶ T} {q : Y' ⟶ Y}
    (sq : IsPullback q p' p s) (hb : BCAlong Λ p s) {V : D Λ X} (φ : DerivedArrowOver p 0 ((derivedEtalePullback Λ p).obj J) V) (hφ : φ.IsPush) :
    Nonempty (Bc J s p' q φ) := by
  obtain ⟨ψ, hψ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree p J).bij q (q ≫ p) rfl 0 0 (add_zero 0) _).2
    ((DerivedArrowOver.cartesianArrow p' _).comp (DerivedArrowOver.cartesianArrow s J) (q ≫ p) 0 sq.w.symm)
  have cψ : ψ.IsCartesianOfDegree := _root_.EtaleCohomologyTheory.DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := q ≫ p) (k := 0) rfl (add_zero 0)
    (by simp only at hψ; rw [hψ]; exact (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _) (DerivedArrowOver.cart_isCartesianOfDegree p J)
  obtain ⟨φ', hbc⟩ := exists_isBC sq φ ψ (DerivedArrowOver.cartesianArrow s V) cψ (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  exact ⟨⟨ψ, φ', by simpa only [DerivedArrowOver.comp_ce] using congrArg DerivedArrowOver.ce hψ, by simpa only [DerivedArrowOver.comp_ce] using congrArg DerivedArrowOver.ce hbc.w,
    hb φ' φ ψ _ hbc ((DerivedArrowOver.cart_isCartesianOfDegree p J).bdd hJ) hφ⟩⟩

theorem baseChangedDirectImage_naturality {X T Y₁ Y₁' Y₂ Y₂' : SmallScheme₂} {J : D Λ X} {s : T ⟶ X} {p₁ : Y₁ ⟶ X} {p₁' : Y₁' ⟶ T} {q₁ : Y₁' ⟶ Y₁} {V₁ : D Λ X}
    {φ₁ : DerivedArrowOver p₁ 0 ((derivedEtalePullback Λ p₁).obj J) V₁} {p₂ : Y₂ ⟶ X} {p₂' : Y₂' ⟶ T} {q₂ : Y₂' ⟶ Y₂} {V₂ : D Λ X}
    {φ₂ : DerivedArrowOver p₂ 0 ((derivedEtalePullback Λ p₂).obj J) V₂} (b₁ : Bc J s p₁' q₁ φ₁) (b₂ : Bc J s p₂' q₂ φ₂) (c : Y₂ ⟶ Y₁) (hc : c ≫ p₁ = p₂)
    (c' : Y₂' ⟶ Y₁') (hc' : c' ≫ p₁' = p₂') (hq : c' ≫ q₁ = q₂ ≫ c) (α : DerivedArrowOver (𝟙 X) 0 V₂ V₁)
    (hα : φ₂.comp α p₂ 0 = (_root_.EtaleCohomologyTheory.DerivedArrowOver.tr J c _ _ hc).comp φ₁ p₂ 0 hc) (n : ℤ) (y : PullbackHypercohomologyAlong V₁ s n) :
    b₂.φ'.act ((auxTermNine Λ α s).act y n) n = PullbackHypercohomologyAlong.res (b₁.φ'.act y n) c' p₂' hc' := by
  have e1 : b₂.ψ.comp (_root_.EtaleCohomologyTheory.DerivedArrowOver.tr J c _ _ hc) (q₂ ≫ c) 0 = (_root_.EtaleCohomologyTheory.DerivedArrowOver.tr _ c' _ _ hc').comp b₁.ψ (q₂ ≫ c) 0 hq := by
    refine (DerivedArrowOver.cart_isCartesianOfDegree p₁ J).cancel ?_
    have t1 := congrArg DerivedArrowOver.ce (DerivedArrowOver.tr_comp_cart_eq_cart J c p₁ p₂ hc)
    have t2 := congrArg DerivedArrowOver.ce (DerivedArrowOver.tr_comp_cart_eq_cart ((derivedEtalePullback Λ s).obj J) c' p₁' p₂' hc')
    simp only [DerivedArrowOver.comp_ce] at t1 t2 ⊢
    rw [Category.assoc, t1, b₂.hψ, Category.assoc, b₁.hψ, ← Category.assoc, t2]
  have e2 : b₂.φ'.comp (auxTermNine Λ α s) p₂' 0 = (_root_.EtaleCohomologyTheory.DerivedArrowOver.tr _ c' _ _ hc').comp b₁.φ' p₂' 0 hc' := by
    refine (DerivedArrowOver.cart_isCartesianOfDegree s V₁).cancel ?_
    have t1 := congrArg DerivedArrowOver.ce (AbelianDirectSystem.apb_comp_cart₂ α s)
    have t2 := congrArg DerivedArrowOver.ce hα
    have t3 := congrArg DerivedArrowOver.ce e1
    simp only [DerivedArrowOver.comp_ce] at t1 t2 t3 ⊢
    rw [Category.assoc, t1, ← Category.assoc, b₂.w, Category.assoc, t2, ← Category.assoc, t3, Category.assoc, Category.assoc, b₁.w]
  rw [DerivedArrowOver.act_act _ _ _ (Category.comp_id _) (zero_add n) (zero_add n) (add_zero 0), e2,
    ← DerivedArrowOver.act_act _ _ _ hc' (zero_add n) (zero_add n) (add_zero 0)]
  rfl

theorem apb_act_res {X T T' : SmallScheme₂} {V₁ V₂ : D Λ X} (α : DerivedArrowOver (𝟙 X) 0 V₂ V₁) (s : T ⟶ X) (z : T' ⟶ T) (w : T' ⟶ X) (h : z ≫ s = w)
    (n : ℤ) (y : PullbackHypercohomologyAlong V₁ s n) : (auxTermNine Λ α w).act (y.res z w h) n = PullbackHypercohomologyAlong.res ((auxTermNine Λ α s).act y n) z w h := by
  have e : (auxTermNine Λ α w).comp (_root_.EtaleCohomologyTheory.DerivedArrowOver.tr V₁ z s w h) z 0 = (_root_.EtaleCohomologyTheory.DerivedArrowOver.tr V₂ z s w h).comp (auxTermNine Λ α s) z 0 := by
    refine (DerivedArrowOver.cart_isCartesianOfDegree s V₁).cancel ?_
    have t1 := congrArg DerivedArrowOver.ce (AbelianDirectSystem.apb_comp_cart₂ α s)
    have t2 := congrArg DerivedArrowOver.ce (AbelianDirectSystem.apb_comp_cart₂ α w)
    have t3 := congrArg DerivedArrowOver.ce (DerivedArrowOver.tr_comp_cart_eq_cart V₁ z s w h)
    have t4 := congrArg DerivedArrowOver.ce (DerivedArrowOver.tr_comp_cart_eq_cart V₂ z s w h)
    simp only [DerivedArrowOver.comp_ce] at t1 t2 t3 t4 ⊢
    rw [Category.assoc, t3, t2, Category.assoc, t1, ← Category.assoc, t4]
  unfold PullbackHypercohomologyAlong.res
  rw [DerivedArrowOver.act_act _ _ _ (Category.id_comp _) (zero_add n) (zero_add n) (add_zero 0), e,
    ← DerivedArrowOver.act_act _ _ _ (Category.comp_id _) (zero_add n) (zero_add n) (add_zero 0)]

theorem res_bij {X T T' : SmallScheme₂} {V : D Λ X} (hV : Bdd V) (s : T ⟶ X) {z : T' ⟶ T} (hz : AcycMap Λ z) (w : T' ⟶ X) (h : z ≫ s = w)
    (n : ℤ) : Function.Bijective fun y : PullbackHypercohomologyAlong V s n => y.res z w h :=
  hz.acyc (DerivedArrowOver.tr_isCartesianOfDegree V z s w h) ((DerivedArrowOver.cart_isCartesianOfDegree s V).bdd hV) n n (zero_add n)
end ChartPullbackRestriction
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
open ChartPullbackRestriction EtaleDuality.FunctionPullbackUnits EtaleDuality.ProjStandardCharts in
theorem chartPushforwardStalkColimit_of_localProperty (Λ : Type) [CommRing Λ] (l : ℕ) (hK : NaiveChartFamilyLocalProperty Λ l) : ChartPushforwardStalkColimit Λ l := by
  intro O K _ _ _ _ _ hl hL ν X _ f σ t u ht ht0 hv Y _ p τ hch tr htr lam hlam J hJ hvan V φ V₀ φ₀ ρ β hφ hφ₀ hρ hβ w n
  obtain ⟨A, _, _, s, r, hs, hw, -⟩ := exists_strLoc w
  have hz := acycMap_sh (Λ := Λ) A r
  let _ : Algebra O A := (Spec.preimage (s ≫ f)).hom.toAlgebra
  have hsf : s ≫ f = specMapOfRingHom₂ (algebraMap O A) := (Spec.map_preimage _).symm
  let σA : A := (Scheme.ΓSpecIso (.of A)).hom (fn s σ)
  have eσ : fn s σ = gf σA := by simp [σA, gf]
  have ec : ∀ a : O, fn s (globalConstant f a) = gf (algebraMap O A a) := fun a => by
    show fn s (fn f _) = _
    rw [← _root_.EtaleDuality.FunctionPullbackUnits.fn_comp, hsf]
    exact fn_specMap _ _
  have pb : ∀ m, ∃ q : Sp (NaiveChartFamily A (fun _ : Fin 1 => σA) (t m)) ⟶ Y m, IsPullback q (specMapOfRingHom₂ (algebraMap A _)) (p m) s := fun m =>
    exists_isPullback_of_isCh (hch m) s (by rw [eσ, ec]; exact isCh_naiveChartFamily σA (t m))
  choose q hq using pb
  let L := Localization.Away (∏ _j : Fin 1, σA)
  have rk : (specMapOfRingHom₂ (algebraMap A L)).opensRange = s ⁻¹ᵁ X.basicOpen σ := by
    rw [Scheme.preimage_basicOpen_top]
    ext1
    show Set.range (specMapOfRingHom₂ (algebraMap A L)) = ((Sp A).basicOpen (fn s σ) : Set (Sp A))
    rw [eσ, gf, basicOpen_eq_of_affine]
    have := PrimeSpectrum.localization_away_comap_range L (∏ _j : Fin 1, σA)
    exact this.trans (by rw [Fin.prod_univ_one]; rfl)
  have rg : Set.range (specMapOfRingHom₂ (algebraMap A L) ≫ s) ⊆ Set.range (X.basicOpen σ).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact rk.le ⟨x, rfl⟩
  let q₀ : Sp L ⟶ X.basicOpen σ := _root_.AlgebraicGeometry.IsOpenImmersion.lift _ _ rg
  have w₀ : q₀ ≫ (X.basicOpen σ).ι = specMapOfRingHom₂ (algebraMap A L) ≫ s := IsOpenImmersion.lift_fac _ _ _
  have sq₀ : IsPullback q₀ (specMapOfRingHom₂ (algebraMap A L)) (X.basicOpen σ).ι s :=
    IsOpenImmersion.isPullback q₀ _ _ s w₀.symm (by rw [rk, Scheme.Opens.opensRange_ι])
  have b := fun m => (nonempty_baseChangedDirectImage J hJ s (hq m) (bcAlong_of_isProEt (p m) s hs) (φ m) (hφ m)).some
  have : QuasiCompact (X.basicOpen σ).ι := inferInstance
  have : IsQuasiCompactSeparated (X.basicOpen σ) := ⟨QuasiCompact.compactSpace_of_compactSpace (X.basicOpen σ).ι,
    ⟨by rw [← terminal.comp_from (X.basicOpen σ).ι]; infer_instance⟩⟩
  obtain ⟨b₀⟩ := nonempty_baseChangedDirectImage J hJ s sq₀ (bcAlong_of_isProEt _ s hs) φ₀ hφ₀
  let lm : ∀ m, Sp L ⟶ Sp (NaiveChartFamily A (fun _ : Fin 1 => σA) (t m)) := fun m =>
    (hq m).lift (q₀ ≫ lam m) (specMapOfRingHom₂ (algebraMap A L)) (by rw [Category.assoc, hlam, w₀])
  have lm1 : ∀ m, lm m ≫ q m = q₀ ≫ lam m := fun m => (hq m).lift_fst _ _ _
  have lm2 : ∀ m, lm m ≫ specMapOfRingHom₂ (algebraMap A _) = specMapOfRingHom₂ (algebraMap A L) := fun m => (hq m).lift_snd _ _ _
  have alg : ∀ {B C : Type} [CommRing B] [CommRing C] [Algebra A B] [Algebra A C] (a : Sp C ⟶ Sp B),
      a ≫ specMapOfRingHom₂ (algebraMap A B) = specMapOfRingHom₂ (algebraMap A C) → ∃ g : B →+* C, specMapOfRingHom₂ g = a ∧ g.comp (algebraMap A B) = algebraMap A C := by
    intro B C _ _ _ _ a ha
    refine ⟨(Spec.preimage a).hom, Spec.map_preimage a, ?_⟩
    rw [← Spec.map_preimage a, ← Spec.map_comp] at ha
    exact congrArg _root_.CommRingCat.Hom.hom (Spec.map_injective ha)
  choose g hg hg' using fun m => alg (lm m) (lm2 m)
  have van : VanOn ((derivedEtalePullback Λ s).obj J) (PrimeSpectrum.zeroLocus ((maximalIdeal O).map (algebraMap O A))) := by
    refine fun x hx => VanOn.pull (DerivedArrowOver.cart_isCartesianOfDegree s J) hvan x ?_
    show f (s x.pt) = closedPoint O
    rw [← Scheme.Hom.comp_apply, hsf]
    refine PrimeSpectrum.ext ((IsLocalRing.maximalIdeal.isMaximal O).eq_of_le (PrimeSpectrum.isPrime _).ne_top ?_).symm
    exact Ideal.map_le_iff_le_comap.1 hx
  obtain ⟨k1, k2⟩ := hK O K hl hL ν A 1 (fun _ => σA) t u ht0 ht hv g hg' _ ((DerivedArrowOver.cart_isCartesianOfDegree s J).bdd hJ) van n
  have bV : ∀ m, Bdd (V m) := fun m => (hφ m).bdd ((DerivedArrowOver.cart_isCartesianOfDegree _ J).bdd hJ)
  have bV₀ : Bdd V₀ := hφ₀.bdd ((DerivedArrowOver.cart_isCartesianOfDegree _ J).bdd hJ)
  have nβ : ∀ m (y : PullbackHypercohomologyAlong (V m) s n), b₀.φ'.act ((auxTermNine Λ (β m) s).act y n) n = PullbackHypercohomologyAlong.res ((b m).φ'.act y n) (specMapOfRingHom₂ (g m)) _
      (by rw [hg, lm2]) := fun m y => baseChangedDirectImage_naturality (b m) b₀ (lam m) (hlam m) _ _ (by rw [hg, lm1]) (β m) (hβ m) n y
  have z0 : ∀ {T T' : SmallScheme₂} {a : T ⟶ T'} {P : D Λ T} {Q : D Λ T'} (γ : DerivedArrowOver a 0 P Q), γ.act (0 : EtaleHypercohomology Q n) n = 0 :=
    fun γ => (γ.actLinearMap n n (zero_add n)).map_zero
  refine ⟨fun z => ?_, fun m y hy => ?_⟩
  · obtain ⟨z₁, rfl⟩ := (_root_.NearbyCycles.ChartPullbackRestriction.res_bij bV₀ s hz w.x hw n).2 z
    obtain ⟨m, y, hy⟩ := k1 (b₀.φ'.act z₁ n)
    obtain ⟨y₁, rfl⟩ := ((b m).push.acyc n n (zero_add n)).2 y
    refine ⟨m, PullbackHypercohomologyAlong.res y₁ _ w.x hw, ?_⟩
    rw [apb_act_res]
    congr 1
    exact (b₀.push.acyc n n (zero_add n)).1 ((nβ m y₁).trans hy)
  · obtain ⟨y₁, rfl⟩ := (_root_.NearbyCycles.ChartPullbackRestriction.res_bij (bV m) s hz w.x hw n).2 y
    simp only at hy
    rw [apb_act_res] at hy
    have h0 : (auxTermNine Λ (β m) s).act y₁ n = 0 := (_root_.NearbyCycles.ChartPullbackRestriction.res_bij bV₀ s hz w.x hw n).1 (hy.trans (z0 _).symm)
    obtain ⟨m', hm, H⟩ := k2 m ((b m).φ'.act y₁ n) (by rw [← nβ, h0, z0])
    refine ⟨m', hm, ?_⟩
    let c' := (hq m).lift (q m' ≫ tr m m' hm) (specMapOfRingHom₂ (algebraMap A _)) (by rw [Category.assoc, htr, (hq m').w])
    obtain ⟨γ, hγ, hγ'⟩ := alg c' ((hq m).lift_snd _ _ _)
    have e := baseChangedDirectImage_naturality (b m) (b m') (tr m m' hm) (htr m m' hm) (specMapOfRingHom₂ γ) (by rw [hγ]; exact (hq m).lift_snd _ _ _)
      (by rw [hγ]; exact (hq m).lift_fst _ _ _) (ρ m m' hm) (hρ m m' hm) n y₁
    have h1 : (auxTermNine Λ (ρ m m' hm) s).act y₁ n = 0 :=
      ((b m').push.acyc n n (zero_add n)).1 ((e.trans (H γ hγ')).trans (z0 _).symm)
    simp only
    rw [apb_act_res, h1]
    exact z0 _
end NearbyCycles
end
end
