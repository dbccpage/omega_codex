import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
import Gln.ForMathlib.Compatibility.Statements
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.TrivSqZeroExt
import Mathlib
import Mathlib.Algebra.TrivSqZeroExt.Basic
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing
open _root_.UnitaryShimuraModels
def SmoothOfTangentBound : Prop := ∀ (O K k : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field K] [Algebra O K] [IsFractionRing O K] [Field k] [IsAlgClosed k]
  (ρ : O →+* k) [IsLocalHom ρ] (n : ℕ) (X S : SmallScheme₄) (f : X ⟶ Sp O) [Flat f] [LocallyOfFiniteType f] (fS : S ⟶ Sp K)
  [SmoothOfRelativeDimension n fS] (j : S ⟶ X) (U : X.Opens), IsPullback j fS f (spm (algebraMap O K)) →
  (∀ (M : Type) [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M] [Module.Finite k M]
    (x : Sp (TrivSqZeroExt k M) ⟶ X), x ≫ f = spm ((algebraMap k _).comp ρ) → ⊤ ≤ x ⁻¹ᵁ U → n < Module.finrank k M →
    ∃ l : M →ₗ[k] k, l ≠ 0 ∧ spm (TrivSqZeroExt.map l).toRingHom ≫ x =
      spm (TrivSqZeroExt.map (0 : M →ₗ[k] k)).toRingHom ≫ x) →
  SmoothOfRelativeDimension n (U.ι ≫ f)
def TanEx : Prop := ∀ (O k : Type) [CommRing O] [Field k] (ρ : O →+* k) (n : ℕ) (X : SmallScheme₄) (f : X ⟶ Sp O) (U : X.Opens)
  [SmoothOfRelativeDimension n (U.ι ≫ f)] (x₀ : Sp k ⟶ X), x₀ ≫ f = spm ρ → ⊤ ≤ x₀ ⁻¹ᵁ U →
  ∃ x : Sp (TrivSqZeroExt k (Fin n → k)) ⟶ X, x ≫ f = spm ((algebraMap k _).comp ρ) ∧
    spm (TrivSqZeroExt.fstHom k k (Fin n → k)).toRingHom ≫ x = x₀ ∧
    ∀ l : (Fin n → k) →ₗ[k] k, spm (TrivSqZeroExt.map l).toRingHom ≫ x =
      spm (TrivSqZeroExt.map (0 : (Fin n → k) →ₗ[k] k)).toRingHom ≫ x → l = 0
def EtCrit : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (n : ℕ) (Y X : SmallScheme₄) (f : X ⟶ Sp k) (π : Y ⟶ X)
  [SmoothOfRelativeDimension n f] [SmoothOfRelativeDimension n (π ≫ f)],
  (∀ z : Sp (TrivSqZeroExt k k) ⟶ Y, z ≫ π ≫ f = spm (algebraMap k _) →
    spm (TrivSqZeroExt.map (0 : k →ₗ[k] k)).toRingHom ≫ z ≫ π = z ≫ π →
    spm (TrivSqZeroExt.map (0 : k →ₗ[k] k)).toRingHom ≫ z = z) → Etale π
def AssociatedOfValuation : Prop := ∀ (O Ω : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Ω]
  [IsAlgClosed Ω] [CharZero Ω] [Algebra O Ω] [FaithfulSMul O Ω] [Algebra.IsAlgebraic O Ω]
  (𝒪 : ValuationSubring Ω) (ι : O →+* 𝒪) [IsLocalHom ι], 𝒪.subtype.comp ι = algebraMap O Ω →
  ∀ (X : SmallScheme₄) (f : X ⟶ Sp O) (U : X.Opens) [Smooth (U.ι ≫ f)] (δ : Γ(X, U)) (t t₀ : O), t ≠ 0 → t₀ ≠ 0 →
  δ ∣ f.appLE ⊤ U le_top ((Scheme.ΓSpecIso (.of O)).inv t) →
  (∀ (y : Sp 𝒪 ⟶ X) (h : ⊤ ≤ y ⁻¹ᵁ U), y ≫ f = spm ι →
    Associated ((Scheme.ΓSpecIso (.of 𝒪)).hom (y.appLE U ⊤ h δ)) (ι t₀)) →
  Associated δ (f.appLE ⊤ U le_top ((Scheme.ΓSpecIso (.of O)).inv t₀))
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open Polynomial
noncomputable section
namespace UnitaryVanishing
namespace AssociatedOfTorsionEquiv
variable {T : Type} [CommRing T] {M : Type} [AddCommGroup M] [Module T M] [Module Tᵐᵒᵖ M] [IsCentralScalar T M]

theorem aeval_inr (P : T[X]) (a : M) :
    aeval (TrivSqZeroExt.inr a : TrivSqZeroExt T M) P =
      TrivSqZeroExt.inl (P.coeff 0) + TrivSqZeroExt.inr (P.coeff 1 • a) := by
  have hx : (TrivSqZeroExt.inr a : TrivSqZeroExt T M) * TrivSqZeroExt.inr a = 0 := TrivSqZeroExt.inr_mul_inr _ _ _
  conv_lhs => rw [← X_mul_divX_add P, ← X_mul_divX_add (divX P)]
  simp only [map_add, map_mul, aeval_X, aeval_C, coeff_divX, zero_add]
  rw [mul_add, ← mul_assoc, hx, zero_mul, zero_add]
  simp only [TrivSqZeroExt.algebraMap_eq_inl]
  rw [TrivSqZeroExt.inr_mul_inl, add_comm]
  congr 2
  exact op_smul_eq_smul _ _

theorem sqPts (P : T[X]) (h0 : P.coeff 0 = 0) (a : M) :
    (∃ h : AdjoinRoot P →ₐ[T] TrivSqZeroExt T M, h (AdjoinRoot.root P) = TrivSqZeroExt.inr a) ↔ P.coeff 1 • a = 0 := by
  have key : aeval (TrivSqZeroExt.inr a : TrivSqZeroExt T M) P = 0 ↔ P.coeff 1 • a = 0 := by
    rw [aeval_inr, h0]
    constructor
    · intro h; simpa using congrArg TrivSqZeroExt.snd h
    · intro h; ext <;> simp [h]
  rw [← key]
  constructor
  · rintro ⟨h, hh⟩
    rw [← hh, aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  · intro h
    exact ⟨AdjoinRoot.liftAlgHom P (Algebra.ofId T (TrivSqZeroExt T M)) (TrivSqZeroExt.inr a) (by rwa [aeval_def] at h),
      AdjoinRoot.liftAlgHom_root _ _ _ _⟩
theorem dvd_of_ker (x y : T)
    (e : LinearMap.ker (x • LinearMap.id : (T ⧸ Ideal.span {x}) →ₗ[T] (T ⧸ Ideal.span {x})) ≃ₗ[T]
      LinearMap.ker (y • LinearMap.id : (T ⧸ Ideal.span {x}) →ₗ[T] (T ⧸ Ideal.span {x}))) : x ∣ y := by
  have h1 : (Ideal.Quotient.mk (Ideal.span {x}) 1) ∈
      LinearMap.ker (x • LinearMap.id : (T ⧸ Ideal.span {x}) →ₗ[T] (T ⧸ Ideal.span {x})) := by
    rw [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply, Algebra.smul_def, map_one, mul_one]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self x)
  set u : LinearMap.ker (x • LinearMap.id : (T ⧸ Ideal.span {x}) →ₗ[T] (T ⧸ Ideal.span {x})) := ⟨_, h1⟩
  have hy : y • e u = 0 := Subtype.ext (by
    have := (e u).2
    rw [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply] at this
    exact this)
  rw [← map_smul, map_eq_zero_iff _ e.injective] at hy
  have := congrArg Subtype.val hy
  simp only [SetLike.val_smul, Submodule.coe_zero, u, Algebra.smul_def, map_one, mul_one] at this
  exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 this)

theorem assoc_of_ker [IsDomain T] (x y : T)
    (h : ∀ J : Ideal T, (J = Ideal.span {x} ∨ J = Ideal.span {y}) →
      Nonempty (LinearMap.ker (x • LinearMap.id : (T ⧸ J) →ₗ[T] (T ⧸ J)) ≃ₗ[T]
        LinearMap.ker (y • LinearMap.id : (T ⧸ J) →ₗ[T] (T ⧸ J)))) : Associated x y :=
  associated_of_dvd_dvd (dvd_of_ker x y (h _ (Or.inl rfl)).some)
    (dvd_of_ker y x (h _ (Or.inr rfl)).some.symm)
end AssociatedOfTorsionEquiv
end UnitaryVanishing
end
end
section
open Polynomial IsLocalRing
noncomputable section
namespace UnitaryVanishing
namespace AugmentedRootAdjunction
variable {T : Type} [CommRing T]

def adjoinRootAugmentation (P : T[X]) (h0 : P.coeff 0 = 0) : AdjoinRoot P →ₐ[T] T :=
  AdjoinRoot.liftAlgHom P (AlgHom.id T T) 0 (by rw [eval₂_at_zero, h0, map_zero])

theorem adjoinRootAugmentation_root (P : T[X]) (h0 : P.coeff 0 = 0) : adjoinRootAugmentation P h0 (AdjoinRoot.root P) = 0 := by
  simp [adjoinRootAugmentation]

theorem mem_span_root_of_augmentation_eq_zero (P : T[X]) (h0 : P.coeff 0 = 0) (y : AdjoinRoot P) (hy : adjoinRootAugmentation P h0 y = 0) :
    y ∈ Ideal.span {AdjoinRoot.root P} := by
  induction y using AdjoinRoot.induction_on with
  | ih q =>
    have e : adjoinRootAugmentation P h0 (AdjoinRoot.mk P q) = q.coeff 0 := by
      rw [adjoinRootAugmentation, AdjoinRoot.liftAlgHom_mk, eval₂_at_zero]; rfl
    rw [e] at hy
    have hq : q = X * q.divX + C (q.coeff 0) := (X_mul_divX_add q).symm
    rw [Ideal.mem_span_singleton']
    refine ⟨AdjoinRoot.mk P q.divX, ?_⟩
    conv_rhs => rw [hq]
    rw [hy, map_zero, add_zero, map_mul, AdjoinRoot.mk_X, mul_comm]

theorem root_ne_zero [IsDomain T] (P : T[X]) (_hm : P.Monic) (h2 : 2 ≤ P.natDegree) : AdjoinRoot.root P ≠ 0 := by
  intro h
  rw [← AdjoinRoot.mk_X, AdjoinRoot.mk_eq_zero] at h
  have := natDegree_le_of_dvd h X_ne_zero
  rw [natDegree_X] at this
  omega

theorem root_mem_jac [IsLocalRing T] (P : T[X]) (hm : P.Monic)
    (hlow : ∀ i < P.natDegree, P.coeff i ∈ maximalIdeal T) :
    AdjoinRoot.root P ∈ (⊥ : Ideal (AdjoinRoot P)).jacobson := by
  have : Module.Finite T (AdjoinRoot P) := (AdjoinRoot.powerBasis' hm).finite
  have : Algebra.IsIntegral T (AdjoinRoot P) := Algebra.IsIntegral.of_finite T _
  rw [Ideal.jacobson, Submodule.mem_sInf]
  rintro M ⟨-, hM⟩
  have := hM
  have hc : Ideal.comap (algebraMap T (AdjoinRoot P)) M = maximalIdeal T :=
    IsLocalRing.eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := T) M)
  have hP : aeval (AdjoinRoot.root P) P = 0 := AdjoinRoot.aeval_eq P ▸ AdjoinRoot.mk_self
  have hP2 : aeval (AdjoinRoot.root P) (X ^ P.natDegree + ∑ i ∈ Finset.range P.natDegree, C (P.coeff i) * X ^ i) = 0 := by
    rw [← hm.as_sum]; exact hP
  rw [map_add, map_pow, aeval_X] at hP2
  have hsum : aeval (AdjoinRoot.root P) (∑ i ∈ Finset.range P.natDegree, C (P.coeff i) * X ^ i) ∈ M := by
    rw [map_sum]
    refine Ideal.sum_mem _ fun i hi => ?_
    rw [map_mul, aeval_C]
    refine Ideal.mul_mem_right _ _ ?_
    have : P.coeff i ∈ Ideal.comap (algebraMap T (AdjoinRoot P)) M := hc ▸ hlow i (Finset.mem_range.mp hi)
    exact this
  have hpow : AdjoinRoot.root P ^ P.natDegree ∈ M := by
    have : AdjoinRoot.root P ^ P.natDegree = -(aeval (AdjoinRoot.root P)
      (∑ i ∈ Finset.range P.natDegree, C (P.coeff i) * X ^ i)) := eq_neg_of_add_eq_zero_left hP2
    rw [this]; exact M.neg_mem hsum
  exact hM.isPrime.mem_of_pow_mem _ hpow

end AugmentedRootAdjunction
end UnitaryVanishing
end
end
section
open Polynomial IsLocalRing
noncomputable section
namespace UnitaryVanishing
namespace AugmentationIdealImageZero
open AugmentedRootAdjunction
variable {T : Type} [CommRing T]

theorem core [IsDomain T] [IsLocalRing T] [IsNoetherianRing T] (l : ℕ) (hl0 : (l : T) ≠ 0) (hl2 : 2 ≤ l)
    (P : T[X]) (hm : P.Monic) (h0 : P.coeff 0 = 0) (hlow : ∀ i < P.natDegree, P.coeff i ∈ maximalIdeal T)
    {A : Type} [CommRing A] [Algebra T A] (ε : A →ₐ[T] T) (π : A →ₐ[T] AdjoinRoot P) (μ μ' lam : A →ₐ[T] A)
    (h h' : AdjoinRoot P →ₐ[T] AdjoinRoot P)
    (tf : ∀ u ∈ RingHom.ker ε, (l : A) * u ∈ RingHom.ker ε ^ 2 → u ∈ RingHom.ker ε ^ 2)
    (hεμ : ∀ a, ε (μ a) = ε a) (hεμ' : ∀ a, ε (μ' a) = ε a) (hεl : ∀ a, ε (lam a) = ε a)
    (hlie : ∀ c ∈ RingHom.ker ε, lam c - (l : A) * μ c ∈ RingHom.ker ε ^ 2)
    (hfrob : ∀ c ∈ RingHom.ker ε, ∃ u j, lam c = (l : A) * u + j ∧
      j ∈ Ideal.span ((fun f => f ^ l) '' (RingHom.ker π : Set A)))
    (hπl : ∀ c ∈ RingHom.ker ε, π (lam c) = 0)
    (hJ : ∀ a, adjoinRootAugmentation P h0 (π a) = ε a)
    (hh : ∀ a, h (π a) = π (μ a)) (hh' : ∀ a, h' (π a) = π (μ' a)) (hinv : ∀ y, h' (h y) = y) :
    ∀ c ∈ RingHom.ker ε, π c = 0 := by
  have : Module.Free T (AdjoinRoot P) := Module.Free.of_basis (AdjoinRoot.powerBasis' hm).basis
  have : Module.Finite T (AdjoinRoot P) := (AdjoinRoot.powerBasis' hm).finite
  have : IsNoetherianRing (AdjoinRoot P) := isNoetherian_of_tower T inferInstance
  set I := RingHom.ker ε with hIdef
  set I' : Ideal (AdjoinRoot P) := Ideal.map π I with hI'def
  have hJI : ∀ f, π f = 0 → f ∈ I := fun f hf => by
    rw [RingHom.mem_ker, ← hJ, hf, map_zero]
  have step : ∀ c ∈ I, π (μ c) ∈ I' ^ 2 := by
    intro c hc
    obtain ⟨u, j, hlu, hj⟩ := hfrob c hc
    have hjJ : j ∈ RingHom.ker π := by
      refine (Ideal.span_le.mpr ?_) hj
      rintro _ ⟨f, hf, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker] at hf
      show π (f ^ l) = 0
      rw [map_pow, hf, zero_pow (by omega)]
    have hjI2 : j ∈ I ^ 2 := by
      refine (Ideal.span_le.mpr ?_) hj
      rintro _ ⟨f, hf, rfl⟩
      have hfI : f ∈ I := hJI f (RingHom.mem_ker.mp hf)
      have e : f ^ l = f ^ 2 * f ^ (l - 2) := by rw [← pow_add]; congr 1; omega
      show f ^ l ∈ I ^ 2
      rw [e]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hfI 2)
    have hj0 : π j = 0 := hjJ
    have huI : u ∈ I := by
      have e1 : ε (lam c) = 0 := by rw [hεl]; exact hc
      have e2 : ε j = 0 := hJI j hj0
      rw [hlu, map_add, map_mul, map_natCast, e2, add_zero] at e1
      exact (mul_eq_zero.mp e1).resolve_left hl0
    have hμc : μ c ∈ I := by rw [RingHom.mem_ker, hεμ]; exact hc
    have hd : u - μ c ∈ I ^ 2 := by
      refine tf _ (sub_mem huI hμc) ?_
      have e : (l : A) * (u - μ c) = (lam c - l * μ c) - j := by rw [hlu]; ring
      rw [e]; exact sub_mem (hlie c hc) hjI2
    have hπu : π u = 0 := by
      have e := hπl c hc
      rw [hlu, map_add, hj0, add_zero, map_mul, map_natCast,
        ← map_natCast (algebraMap T (AdjoinRoot P)), ← Algebra.smul_def] at e
      exact (smul_eq_zero.mp e).resolve_left hl0
    have e3 : π (μ c) = - π (u - μ c) := by rw [map_sub, hπu]; ring
    rw [e3]; refine neg_mem ?_
    rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hd
  have hmap' : Ideal.map h' I' ≤ I' := by
    rw [Ideal.map_le_iff_le_comap, hI'def, Ideal.map_le_iff_le_comap]
    intro c hc
    show h' (π c) ∈ I'
    rw [hh']; exact Ideal.mem_map_of_mem _ (by rw [RingHom.mem_ker, hεμ']; exact hc)
  have hsq : I' ≤ I' * I' := by
    rw [hI'def, Ideal.map_le_iff_le_comap]
    intro c hc
    show π c ∈ Ideal.map π I * Ideal.map π I
    rw [← hinv (π c), hh, ← pow_two]
    have := Ideal.mem_map_of_mem h' (step c hc)
    rw [Ideal.map_pow] at this
    exact Ideal.pow_right_mono hmap' 2 this
  have hjac : I' ≤ (⊥ : Ideal (AdjoinRoot P)).jacobson := by
    rw [hI'def, Ideal.map_le_iff_le_comap]
    intro c hc
    show π c ∈ (⊥ : Ideal (AdjoinRoot P)).jacobson
    have hr : Ideal.span {AdjoinRoot.root P} ≤ (⊥ : Ideal (AdjoinRoot P)).jacobson := by
      rw [Ideal.span_le, Set.singleton_subset_iff]; exact root_mem_jac P hm hlow
    exact hr (mem_span_root_of_augmentation_eq_zero P h0 _ (by rw [hJ]; exact hc))
  have hbot : I' = ⊥ := by
    refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I' I' (IsNoetherian.noetherian I') ?_ hjac
    rw [Ideal.smul_eq_mul]; exact hsq
  intro c hc
  have : π c ∈ I' := Ideal.mem_map_of_mem _ hc
  rw [hbot] at this
  exact this

end AugmentationIdealImageZero
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing
namespace LocalRingAtOrigin

section Geo
variable {Z : Scheme.{0}} {U : Z.Opens} (hU : IsAffineOpen U) (p : U)

abbrev primeIdealAtPoint : Ideal Γ(Z, U) := (hU.primeIdealOf p).asIdeal
abbrev Loc : Type := Localization.AtPrime (primeIdealAtPoint hU p)
abbrev ιL : Γ(Z, U) →+* Loc hU p := algebraMap _ _
def xs : Spec (CommRingCat.of (Loc hU p)) ⟶ Z := Spec.map (CommRingCat.ofHom (ιL hU p)) ≫ hU.fromSpec

theorem mono_ring {D : Type} [CommRing D] (h h' : Loc hU p →+* D)
    (e : Spec.map (CommRingCat.ofHom h) ≫ xs hU p = Spec.map (CommRingCat.ofHom h') ≫ xs hU p) : h = h' := by
  unfold xs at e
  rw [← Category.assoc, ← Category.assoc, cancel_mono, ← Spec.map_comp, ← Spec.map_comp,
    Spec.map_injective.eq_iff, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp] at e
  have e' := congrArg CommRingCat.Hom.hom e
  exact IsLocalization.ringHom_ext (primeIdealAtPoint hU p).primeCompl e'

theorem fac_ring {D : Type} [CommRing D] (y : Spec (CommRingCat.of D) ⟶ Z)
    (hy : ∀ M : Ideal D, ∀ hM : M.IsMaximal, y (⟨M, hM.isPrime⟩ : PrimeSpectrum D) = p.1) :
    ∃ h : Loc hU p →+* D, Spec.map (CommRingCat.ofHom h) ≫ xs hU p = y := by
  have hr : Set.range y ⊆ Set.range hU.fromSpec := by
    rw [hU.range_fromSpec]
    rintro _ ⟨z, rfl⟩
    obtain ⟨M, hM, hzM⟩ := Ideal.exists_le_maximal _ (z : PrimeSpectrum D).isPrime.ne_top
    have hs : (z : PrimeSpectrum D) ⤳ (⟨M, hM.isPrime⟩ : PrimeSpectrum D) :=
      (PrimeSpectrum.le_iff_specializes _ _).mp hzM
    have h2 := hs.map y.continuous
    rw [hy M hM] at h2
    exact h2.mem_open U.isOpen p.2
  set l := IsOpenImmersion.lift hU.fromSpec y hr
  set φ := Spec.preimage l
  have hl : Spec.map φ ≫ hU.fromSpec = y := by rw [Spec.map_preimage, IsOpenImmersion.lift_fac]
  have hu : ∀ c : (primeIdealAtPoint hU p).primeCompl, IsUnit (φ.hom c) := by
    rintro ⟨c, hc⟩
    by_contra hn
    obtain ⟨M, hM, hcM⟩ := exists_max_ideal_of_mem_nonunits hn
    apply hc
    let z : Spec (CommRingCat.of D) := (⟨M, hM.isPrime⟩ : PrimeSpectrum D)
    have e1 : (Spec.map φ ≫ hU.fromSpec) z = hU.fromSpec (hU.primeIdealOf p) := by
      rw [hl, hU.fromSpec_primeIdealOf]; exact hy M hM
    rw [Scheme.Hom.comp_apply] at e1
    have e2 := hU.fromSpec.isOpenEmbedding.injective e1
    have e3 : primeIdealAtPoint hU p = Ideal.comap φ.hom M := by rw [primeIdealAtPoint, ← e2]; rfl
    rw [e3]; exact hcM
  refine ⟨IsLocalization.lift hu, ?_⟩
  rw [xs, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, IsLocalization.lift_comp,
    CommRingCat.ofHom_hom, hl]

end Geo

section Ab
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
variable {T : Type} [CommRing T] {g : ℕ} (Y : AbS T g)

def e0 : Sp T ⟶ Y.A := (0 : Y.P T).1

theorem zero_val (D : Type) [CommRing D] [Algebra T D] : (0 : Y.P D).1 = spm (algebraMap T D) ≫ e0 Y := by
  have h := congrArg Subtype.val (map_zero (P.map Y (Algebra.ofId T D)))
  exact h.symm

theorem e0_over : e0 Y ≫ Y.f = 𝟙 _ := by
  rw [e0, (0 : Y.P T).2, spm, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]

variable [IsLocalRing T]
def pt0 : Y.A := e0 Y (closedPoint T)

variable {U : Y.A.Opens} (hU : IsAffineOpen U) (hp : pt0 Y ∈ U)

def βU : T →+* Γ(Y.A, U) := (Spec.preimage (hU.fromSpec ≫ Y.f)).hom

theorem βU_spec : spm (βU Y hU) = hU.fromSpec ≫ Y.f := by
  rw [spm, βU, CommRingCat.ofHom_hom, Spec.map_preimage]

theorem e0_range (hp : pt0 Y ∈ U) : Set.range (e0 Y) ⊆ Set.range hU.fromSpec := by
  rw [hU.range_fromSpec]
  rintro _ ⟨z, rfl⟩
  have hs : (z : PrimeSpectrum T) ⤳ closedPoint T := (PrimeSpectrum.le_iff_specializes _ _).mp
    (show (z : PrimeSpectrum T).asIdeal ≤ maximalIdeal T from le_maximalIdeal (z : PrimeSpectrum T).isPrime.ne_top)
  have h2 := hs.map (e0 Y).continuous
  exact h2.mem_open U.isOpen hp

def ψU : Γ(Y.A, U) →+* T := (Spec.preimage (IsOpenImmersion.lift hU.fromSpec (e0 Y) (e0_range Y hU hp))).hom

theorem ψU_spec : spm (ψU Y hU hp) ≫ hU.fromSpec = e0 Y := by
  rw [spm, ψU, CommRingCat.ofHom_hom, Spec.map_preimage, IsOpenImmersion.lift_fac]

theorem specMap_comp₇ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (h : B →+* C) :
    spm (h.comp f) = spm h ≫ spm f := by
  rw [spm, spm, spm, CommRingCat.ofHom_comp, Spec.map_comp]

theorem βψ : (ψU Y hU hp).comp (βU Y hU) = RingHom.id T := by
  apply_fun spm using fun a b h => by
    have h' := Spec.map_injective h
    exact congrArg CommRingCat.Hom.hom h'
  rw [specMap_comp₇, βU_spec, ← Category.assoc, ψU_spec, e0_over, spm, CommRingCat.ofHom_id, Spec.map_id]

theorem q_eq : primeIdealAtPoint hU ⟨pt0 Y, hp⟩ = Ideal.comap (ψU Y hU hp) (maximalIdeal T) := by
  let c : Sp T := closedPoint T
  have e1 : hU.fromSpec (hU.primeIdealOf ⟨pt0 Y, hp⟩) = (spm (ψU Y hU hp) ≫ hU.fromSpec) c := by
    rw [hU.fromSpec_primeIdealOf, ψU_spec]; rfl
  rw [Scheme.Hom.comp_apply] at e1
  have e2 := hU.fromSpec.isOpenEmbedding.injective e1
  rw [primeIdealAtPoint, e2]; rfl

end Ab
end LocalRingAtOrigin
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing
namespace IdentityChartExistence
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS UnitaryVanishing.LocalRingAtOrigin
variable {T : Type} [CommRing T] [IsLocalRing T] {g : ℕ} (Y : AbS T g)

def ClosedPointsOverOrigin {D : Type} [CommRing D] [Algebra T D] (y : Y.P D) : Prop :=
  ∀ M : Ideal D, M.IsMaximal → maximalIdeal T ≤ Ideal.comap (algebraMap T D) M ∧
    P.map Y (Ideal.Quotient.mkₐ T M) y = 0

theorem specMap_injective₃ {A B : Type} [CommRing A] [CommRing B] : Function.Injective (spm : (A →+* B) → _) :=
  fun _ _ h => congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem near_pt {D : Type} [CommRing D] [Algebra T D] (y : Y.P D) (hy : ClosedPointsOverOrigin Y y) (M : Ideal D)
    (hM : M.IsMaximal) : y.1 (⟨M, hM.isPrime⟩ : PrimeSpectrum D) = pt0 Y := by
  have := hM
  have h2 := congrArg Subtype.val (hy M hM).2
  rw [zero_val] at h2
  change spm (Ideal.Quotient.mkₐ T M).toRingHom ≫ y.1 = _ at h2
  let z : Sp (D ⧸ M) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (D ⧸ M))
  have h3 : (spm (Ideal.Quotient.mkₐ T M).toRingHom ≫ y.1) z = (spm (algebraMap T (D ⧸ M)) ≫ e0 Y) z := by
    rw [h2]
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h3
  have e1 : (spm (Ideal.Quotient.mkₐ T M).toRingHom) z = (⟨M, hM.isPrime⟩ : PrimeSpectrum D) := by
    apply PrimeSpectrum.ext
    show Ideal.comap (Ideal.Quotient.mk M) ⊥ = M
    rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  have e2 : (spm (algebraMap T (D ⧸ M))) z = closedPoint T := by
    apply PrimeSpectrum.ext
    show Ideal.comap (algebraMap T (D ⧸ M)) ⊥ = maximalIdeal T
    have hle : maximalIdeal T ≤ Ideal.comap (algebraMap T (D ⧸ M)) ⊥ := by
      rw [IsScalarTower.algebraMap_eq T D (D ⧸ M), Ideal.Quotient.algebraMap_eq, ← Ideal.comap_comap, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
      exact (hy M hM).1
    have hne := (inferInstance : (Ideal.comap (algebraMap T (D ⧸ M)) ⊥).IsPrime).ne_top
    exact ((maximalIdeal.isMaximal T).eq_of_le hne hle).symm
  rw [e1, e2] at h3
  exact h3


theorem chartEx : ∃ (A : Type) (_ : CommRing A) (_ : Algebra T A) (x : Y.P A),
    (∀ (D : Type) [CommRing D] [Algebra T D] (h h' : A →ₐ[T] D), P.map Y h x = P.map Y h' x → h = h') ∧
    (∀ (D : Type) [CommRing D] [Algebra T D] (y : Y.P D), ClosedPointsOverOrigin Y y → ∃ h : A →ₐ[T] D, P.map Y h x = y) ∧
    ClosedPointsOverOrigin Y x := by
  obtain ⟨_, ⟨U, hU0, rfl⟩, hp, -⟩ :=
    Y.A.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (pt0 Y)) isOpen_univ
  have hU : IsAffineOpen (U : Y.A.Opens) := hU0
  let p : U := ⟨pt0 Y, hp⟩
  letI : Algebra T (Loc hU p) := ((ιL hU p).comp (βU Y hU)).toAlgebra
  have hx : xs hU p ≫ Y.f = spm (algebraMap T (Loc hU p)) := by
    rw [RingHom.algebraMap_toAlgebra, specMap_comp₇, βU_spec, xs, Category.assoc]
  refine ⟨Loc hU p, inferInstance, inferInstance, ⟨xs hU p, hx⟩, ?_, ?_, ?_⟩
  · intro D _ _ h h' e
    have e' := congrArg Subtype.val e
    exact AlgHom.coe_ringHom_injective (mono_ring hU p _ _ e')
  · intro D _ _ y hy
    obtain ⟨h, hh⟩ := fac_ring hU p y.1 (fun M hM => near_pt Y y hy M hM)
    have hc : h.comp (algebraMap T (Loc hU p)) = algebraMap T D := by
      apply specMap_injective₃
      rw [specMap_comp₇, ← hx, ← Category.assoc]
      exact (congrArg (· ≫ Y.f) hh).trans y.2
    exact ⟨{ h with commutes' := fun t => congrArg (· t) hc }, Subtype.ext hh⟩
  · intro M hM
    obtain rfl := IsLocalRing.eq_maximalIdeal hM
    have hq : Ideal.comap (ιL hU p) (maximalIdeal (Loc hU p)) = Ideal.comap (ψU Y hU hp) (maximalIdeal T) := by
      rw [← q_eq Y hU hp]; exact Localization.AtPrime.under_maximalIdeal
    have hb := βψ Y hU hp
    constructor
    · rw [RingHom.algebraMap_toAlgebra, ← Ideal.comap_comap, hq, Ideal.comap_comap, hb, Ideal.comap_id]
    · apply Subtype.ext
      rw [zero_val, ← ψU_spec Y hU hp]
      change spm (Ideal.Quotient.mkₐ T _).toRingHom ≫ (spm (ιL hU p) ≫ hU.fromSpec) = _
      rw [← Category.assoc, ← Category.assoc, ← specMap_comp₇, ← specMap_comp₇]
      suffices hr : (Ideal.Quotient.mkₐ T (maximalIdeal (Loc hU p))).toRingHom.comp (ιL hU p) =
          (algebraMap T (Loc hU p ⧸ maximalIdeal (Loc hU p))).comp (ψU Y hU hp) by rw [hr]
      refine RingHom.ext fun c => ?_
      rw [RingHom.comp_apply, RingHom.comp_apply, IsScalarTower.algebraMap_eq T (Loc hU p),
        Ideal.Quotient.algebraMap_eq, RingHom.comp_apply, RingHom.algebraMap_toAlgebra, RingHom.comp_apply]
      change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _
      rw [Ideal.Quotient.eq, ← map_sub, ← Ideal.mem_comap, hq, Ideal.mem_comap, map_sub]
      have hc : (ψU Y hU hp) (βU Y hU (ψU Y hU hp c)) = ψU Y hU hp c := by
        rw [← RingHom.comp_apply, hb, RingHom.id_apply]
      rw [hc, sub_self]; exact zero_mem _

end IdentityChartExistence
end UnitaryVanishing
end
end
section
set_option linter.unusedVariables false
open IsLocalRing
noncomputable section
namespace UnitaryVanishing
namespace FrobeniusLift₂
theorem frobLift {R : Type} [CommRing R] [IsLocalRing R] {l : ℕ} (hp : l.Prime) (hR : (l : R) = 0)
    (σ : R →+* R) (hσ : ∀ y, σ y = y ^ l) (B : Type) [CommRing B] [Algebra R B] [Module.Free R B]
    [Module.Finite R B] (K : Type) [Field K] [Algebra R K] (hK : ∀ r ∈ maximalIdeal R, algebraMap R K r = 0)
    (χ : Fin (Module.finrank R B) → (B →ₐ[R] K)) (hχ : Function.Injective χ)
    (A : Type) [CommRing A] [Algebra R A] (h : B →+* A) (hh : ∀ r, h (algebraMap R B r) = algebraMap R A (σ r)) :
    ∃ y : B →ₐ[R] A, ∀ b, y b ^ l = h b := by
  classical
  rcases subsingleton_or_nontrivial B with hB | hB
  · have hA : Subsingleton A := subsingleton_of_zero_eq_one (by
      rw [← map_zero h, ← map_one h, Subsingleton.elim (0 : B) 1])
    exact ⟨AlgHom.ofLinearMap 0 (Subsingleton.elim _ _) (fun _ _ => Subsingleton.elim _ _),
      fun _ => Subsingleton.elim _ _⟩
  haveI := Fact.mk hp
  have hlB : (l : B) = 0 := by rw [← map_natCast (algebraMap R B), hR, map_zero]
  haveI : CharP B l := (CharP.charP_iff_prime_eq_zero hp).2 hlB
  have hlK : (l : K) = 0 := by rw [← map_natCast (algebraMap R K), hR, map_zero]
  haveI : CharP K l := (CharP.charP_iff_prime_eq_zero hp).2 hlK
  obtain ⟨b⟩ : Nonempty (Module.Basis (Fin (Module.finrank R B)) R B) := ⟨Module.finBasis R B⟩
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Fin (Module.finrank R B)) (Fin (Module.finrank R B)) K, ∀ a j, P a j = χ a (b j) :=
    ⟨Matrix.of fun a j => χ a (b j), fun _ _ => rfl⟩
  have hexp : ∀ a (x : B), χ a x = ∑ i, algebraMap R K (b.repr x i) * χ a (b i) := fun a x => by
    conv_lhs => rw [← b.sum_repr x]
    simp [map_sum, Algebra.smul_def]
  have hPN : P.map (fun t => t ^ l) = P * (b.toMatrix fun i => b i ^ l).map (algebraMap R K) := by
    ext a j
    simp only [Matrix.map_apply, Matrix.mul_apply, Module.Basis.toMatrix_apply, hP]
    rw [← map_pow, hexp a (b j ^ l)]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hdP : P.det ≠ 0 := by
    intro h0
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    have hli := (linearIndependent_monoidHom B K).comp (fun a => ((χ a : B →ₐ[R] K) : B →* K))
      (fun a a' e => hχ (AlgHom.ext fun x => DFunLike.congr_fun e x))
    have key := Fintype.linearIndependent_iff.1 hli c (by
      funext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Function.comp_apply]
      have e : ∀ a, ((χ a : B →* K) : B → K) x = χ a x := fun a => rfl
      simp only [e, hexp _ x, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have h5 := congrFun hc i
      simp only [Matrix.vecMul, dotProduct, hP, Pi.zero_apply] at h5
      calc ∑ a, c a * (algebraMap R K (b.repr x i) * χ a (b i))
          = algebraMap R K (b.repr x i) * ∑ a, c a * χ a (b i) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
        _ = 0 := by rw [h5, mul_zero])
    exact hc0 (funext key)
  have hdl : (P.map fun t => t ^ l).det = P.det ^ l := by
    rw [← frobenius_def (R := K) (p := l) P.det, RingHom.map_det]
    congr 1
  have hdN : ((b.toMatrix fun i => b i ^ l).map (algebraMap R K)).det ≠ 0 := by
    intro h0
    have e1 := congrArg Matrix.det hPN
    rw [hdl, Matrix.det_mul, h0, mul_zero] at e1
    exact hdP ((pow_eq_zero_iff hp.ne_zero).1 e1)
  have hdu : IsUnit (b.toMatrix fun i => b i ^ l).det := by
    by_contra hn
    apply hdN
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hK _ ((mem_maximalIdeal _).2 (mem_nonunits_iff.2 hn))
  obtain ⟨hli, hsp⟩ := (Module.Basis.is_basis_iff_det b).2 (by rw [Module.Basis.det_apply]; exact hdu)
  obtain ⟨b', hb'v⟩ : ∃ b' : Module.Basis (Fin (Module.finrank R B)) R B, ∀ i, b' i = b i ^ l :=
    ⟨Module.Basis.mk hli hsp.ge, fun i => Module.Basis.mk_apply _ _ _⟩
  obtain ⟨yL, hyL⟩ : ∃ yL : B →ₗ[R] A, ∀ i, yL (b' i) = h (b i) :=
    ⟨b'.constr R fun i => h (b i), fun i => b'.constr_basis _ _ _⟩
  have h3 : ∀ x : B, yL (x ^ l) = h x := by
    intro x
    conv_rhs => rw [← b.sum_repr x]
    conv_lhs => rw [← b.sum_repr x]
    rw [sum_pow_char, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_pow, ← hb'v i, ← hσ, map_smul, hyL, Algebra.smul_def, Algebra.smul_def, map_mul, hh]
  have hmul : ∀ x x' : B, yL (x * x') = yL x * yL x' := by
    have e : (LinearMap.mul R B).compr₂ yL = (LinearMap.mul R A).compl₁₂ yL yL := by
      refine b'.ext fun i => b'.ext fun j => ?_
      simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply']
      rw [hb'v, hb'v, ← mul_pow, h3, map_mul, h3, h3]
    intro x x'
    exact LinearMap.congr_fun₂ e x x'
  have h1 : yL 1 = 1 := by have := h3 1; rwa [one_pow, h.map_one] at this
  refine ⟨AlgHom.ofLinearMap yL h1 hmul, fun x => ?_⟩
  rw [AlgHom.ofLinearMap_apply]
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  have hlA : (l : A) = 0 := by rw [← map_natCast (algebraMap R A), hR, map_zero]
  haveI : CharP A l := (CharP.charP_iff_prime_eq_zero hp).2 hlA
  let F1 : B →ₛₗ[σ] A :=
    { toFun := fun x => yL x ^ l
      map_add' := fun x x' => by simp only [map_add, add_pow_char]
      map_smul' := fun r x => by simp only [map_smul, smul_pow, hσ] }
  let F2 : B →ₛₗ[σ] A :=
    { toFun := h
      map_add' := h.map_add
      map_smul' := fun r x => by simp only [Algebra.smul_def, map_mul, hh] }
  have e : F1 = F2 := b'.ext fun i => by
    show yL (b' i) ^ l = h (b' i)
    rw [hyL, hb'v, map_pow]
  exact LinearMap.congr_fun e x
end FrobeniusLift₂
end UnitaryVanishing
end
end
section
noncomputable section
namespace UnitaryVanishing
namespace CyclicChainProduct
open Matrix
variable {κ : Type} [Field κ] {N : Type} [AddCommGroup N] [Module κ N] {r : ℕ}
def mvN (d : Matrix (Fin r) (Fin r) κ) (x : Fin r → N) : Fin r → N := fun k => ∑ i, d k i • x i
def covectorApply (ρ : Fin r → κ) (x : Fin r → N) : N := ∑ i, ρ i • x i
theorem mulVecModule_mul (A B : Matrix (Fin r) (Fin r) κ) (x : Fin r → N) : mvN A (mvN B x) = mvN (A * B) x := by
  funext k
  simp only [mvN, Matrix.mul_apply, Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]
theorem mulVecModule_one (x : Fin r → N) : mvN (1 : Matrix (Fin r) (Fin r) κ) x = x := by
  funext k
  simp [mvN, Matrix.one_apply]
theorem mulVecModule_zero (x : Fin r → N) : mvN (0 : Matrix (Fin r) (Fin r) κ) x = 0 := by
  funext k
  simp [mvN]
theorem mulVecModule_add (d : Matrix (Fin r) (Fin r) κ) (x y : Fin r → N) : mvN d (x + y) = mvN d x + mvN d y := by
  funext k
  simp [mvN, smul_add, Finset.sum_add_distrib]
theorem dual_mulVecModule (φ : Module.Dual κ N) (d : Matrix (Fin r) (Fin r) κ) (x : Fin r → N) :
    (fun k => φ (mvN d x k)) = d *ᵥ (fun i => φ (x i)) := by
  funext k
  simp [mvN, Matrix.mulVec, dotProduct, map_sum]
theorem dual_covectorApply (φ : Module.Dual κ N) (ρ : Fin r → κ) (x : Fin r → N) :
    φ (covectorApply ρ x) = ρ ⬝ᵥ (fun i => φ (x i)) := by
  simp [covectorApply, dotProduct, map_sum]
theorem inj_N (d : Matrix (Fin r) (Fin r) κ) (ρ : Fin r → κ) (hd : ∀ z, d *ᵥ z = 0 → ρ ⬝ᵥ z = 0 → z = 0)
    (x : Fin r → N) (h1 : mvN d x = 0) (h2 : covectorApply ρ x = 0) : x = 0 := by
  funext i
  refine (Module.forall_dual_apply_eq_zero_iff κ (x i)).1 fun φ => ?_
  have := hd (fun i => φ (x i)) (by rw [← dual_mulVecModule, h1]; funext k; simp) (by rw [← dual_covectorApply, h2]; simp)
  exact congrFun this i
theorem inj_N' (d : Matrix (Fin r) (Fin r) κ) (hd : ∀ z, d *ᵥ z = 0 → z = 0) (x : Fin r → N) (h1 : mvN d x = 0) :
    x = 0 :=
  inj_N d 0 (fun z h _ => hd z h) x h1 (by simp [covectorApply])
theorem exists_cov (d : Matrix (Fin r) (Fin r) κ) (hk : Module.finrank κ (LinearMap.ker d.mulVecLin) ≤ 1) :
    ∃ ρ : Fin r → κ, ∀ z, d *ᵥ z = 0 → ρ ⬝ᵥ z = 0 → z = 0 := by
  obtain ⟨v, hv⟩ := finrank_le_one_iff.1 hk
  by_cases h0 : (v : Fin r → κ) = 0
  · refine ⟨0, fun z hz _ => ?_⟩
    obtain ⟨c, hc⟩ := hv ⟨z, by simpa using hz⟩
    have := congrArg Subtype.val hc
    simp only [SetLike.val_smul, h0, smul_zero] at this
    exact this.symm
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
    refine ⟨Pi.single i 1, fun z hz hρ => ?_⟩
    obtain ⟨c, hc⟩ := hv ⟨z, by simpa using hz⟩
    have hz' : c • (v : Fin r → κ) = z := congrArg Subtype.val hc
    have : z i = 0 := by simpa [dotProduct, Pi.single_apply] using hρ
    rw [← hz'] at this ⊢
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this hi
    rcases mul_eq_zero.1 this with h | h
    · simp [h]
    · exact absurd h hi
theorem exists_kill [FiniteDimensional κ N] (s : Finset N) (hs : s.card < Module.finrank κ N) :
    ∃ l : N →ₗ[κ] κ, l ≠ 0 ∧ ∀ m ∈ s, l m = 0 := by
  have h1 : Module.finrank κ (Submodule.span κ (s : Set N)) < Module.finrank κ N :=
    lt_of_le_of_lt (finrank_span_finset_le_card s) hs
  have h2 : Submodule.span κ (s : Set N) < ⊤ := by
    refine lt_top_iff_ne_top.2 fun h => ?_
    rw [h, finrank_top] at h1
    exact lt_irrefl _ h1
  obtain ⟨l, hl, hle⟩ := Submodule.exists_le_ker_of_lt_top _ h2
  exact ⟨l, hl, fun m hm => hle (Submodule.subset_span hm)⟩
def pd (d : ℕ → Matrix (Fin r) (Fin r) κ) : ℕ → Matrix (Fin r) (Fin r) κ
  | 0 => 1
  | a + 1 => d a * pd d a
theorem chain_eq_mulVecModule_partialProduct (d : ℕ → Matrix (Fin r) (Fin r) κ) (x : ℕ → Fin r → N) (h : ℕ)
    (hs : ∀ a < h, x (a + 1) = mvN (d a) (x a)) : ∀ a ≤ h, x a = mvN (pd d a) (x 0) := by
  intro a ha
  induction a with
  | zero => simp [pd, mulVecModule_one]
  | succ a ih => rw [hs a (by omega), ih (by omega), mulVecModule_mul]; rfl
theorem cycle (d : ℕ → Matrix (Fin r) (Fin r) κ) (ρ : ℕ → Fin r → κ) (μ : Matrix (Fin r) (Fin r) κ)
    (x : ℕ → Fin r → N) (h : ℕ) (hs : ∀ a < h, x (a + 1) = mvN (d a) (x a))
    (hρ : ∀ a < h, ∀ z, d a *ᵥ z = 0 → ρ a ⬝ᵥ z = 0 → z = 0) (hv : ∀ a < h, covectorApply (ρ a) (x a) = 0)
    (hμ : ∀ z, μ *ᵥ z = 0 → z = 0) (hc : x 0 = mvN μ (x h)) (hz : μ * pd d h = 0) : ∀ a ≤ h, x a = 0 := by
  have h0 : x 0 = 0 := by
    rw [hc, chain_eq_mulVecModule_partialProduct d x h hs h le_rfl, mulVecModule_mul, hz, mulVecModule_zero]
  have push : ∀ a ≤ h, ∀ b, a + b ≤ h → x (a + b) = 0 → x a = 0 := by
    intro a ha b
    induction b with
    | zero => simp
    | succ b ih =>
      intro hb hx
      refine ih (by omega) ?_
      refine inj_N (d (a + b)) (ρ (a + b)) (hρ _ (by omega)) _ ?_ (hv _ (by omega))
      rw [← hs _ (by omega)]; simpa [Nat.add_assoc] using hx
  intro a ha
  refine push a ha (h - a) (by omega) ?_
  rw [show a + (h - a) = h by omega]
  exact inj_N' μ hμ _ (by rw [← hc, h0])
end CyclicChainProduct
end UnitaryVanishing
end
end
section
noncomputable section
namespace UnitaryVanishing
namespace CyclicProductLinearAlgebra
open Matrix CyclicChainProduct
variable {κ : Type} [Field κ] {N : Type} [AddCommGroup N] [Module κ N] {r : ℕ}
theorem back_zero (d : ℕ → Matrix (Fin r) (Fin r) κ) (ρ : ℕ → Fin r → κ) (x : ℕ → Fin r → N) (h : ℕ)
    (hs : ∀ a < h, x (a + 1) = mvN (d a) (x a))
    (hρ : ∀ a < h, ∀ z, d a *ᵥ z = 0 → ρ a ⬝ᵥ z = 0 → z = 0) (hv : ∀ a < h, covectorApply (ρ a) (x a) = 0)
    (hz : pd d h = 0) : x 0 = 0 := by
  have hh : x h = 0 := by rw [chain_eq_mulVecModule_partialProduct d x h hs h le_rfl, hz, mulVecModule_zero]
  have push : ∀ b a, a + b = h → x a = 0 := by
    intro b
    induction b with
    | zero => intro a ha; rw [show a = h by omega]; exact hh
    | succ b ih =>
      intro a ha
      refine inj_N (d a) (ρ a) (hρ a (by omega)) _ ?_ (hv a (by omega))
      rw [← hs a (by omega)]
      exact ih (a + 1) (by omega)
  exact push h 0 (by omega)
def cyclicMatrixProduct (d : ℕ → Matrix (Fin r) (Fin r) κ) (h b : ℕ) : ℕ → Matrix (Fin r) (Fin r) κ
  | 0 => 1
  | k + 1 => d ((b + k) % h) * cyclicMatrixProduct d h b k
theorem cyclicMatrixProduct_eq_pd (d : ℕ → Matrix (Fin r) (Fin r) κ) (h b : ℕ) :
    ∀ k, cyclicMatrixProduct d h b k = pd (fun k => d ((b + k) % h)) k
  | 0 => rfl
  | k + 1 => by rw [cyclicMatrixProduct, pd, cyclicMatrixProduct_eq_pd d h b k]
theorem cyc_zero (h : ℕ) (G : ℕ → Type) [∀ b, AddCommGroup (G b)] (φ : ∀ b, G b →+ G ((b + 1) % h))
    (ξ : ∀ b, G b →+ (Fin r → N)) (d : ℕ → Matrix (Fin r) (Fin r) κ) (ρ : ℕ → Fin r → κ)
    (hs : ∀ b < h, ∀ y, ξ ((b + 1) % h) (φ b y) = mvN (d b) (ξ b y))
    (hρ : ∀ b < h, ∀ z, d b *ᵥ z = 0 → ρ b ⬝ᵥ z = 0 → z = 0) (hv : ∀ b < h, ∀ y, covectorApply (ρ b) (ξ b y) = 0)
    (hz : ∀ b < h, cyclicMatrixProduct d h b h = 0) : ∀ b < h, ∀ y, ξ b y = 0 := by
  intro b hb y
  let o : ℕ → Σ c, G c := fun k => Nat.rec ⟨b, y⟩ (fun _ p => ⟨(p.1 + 1) % h, φ p.1 p.2⟩) k
  have o0 : o 0 = ⟨b, y⟩ := rfl
  have oS : ∀ k, o (k + 1) = ⟨((o k).1 + 1) % h, φ (o k).1 (o k).2⟩ := fun k => rfl
  have o1 : ∀ k, (o k).1 = (b + k) % h := by
    intro k
    induction k with
    | zero => rw [o0, Nat.add_zero, Nat.mod_eq_of_lt hb]
    | succ k ih =>
      show ((o k).1 + 1) % h = _
      rw [ih, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  have hpos : 0 < h := by omega
  have olt : ∀ k, (o k).1 < h := fun k => by rw [o1]; exact Nat.mod_lt _ hpos
  let x : ℕ → Fin r → N := fun k => ξ (o k).1 (o k).2
  have h0 := back_zero (fun k => d ((b + k) % h)) (fun k => ρ ((b + k) % h)) x h
    (fun k _ => by
      show ξ (o (k + 1)).1 (o (k + 1)).2 = _
      rw [oS]
      simp only
      rw [hs _ (olt k)]
      exact congrArg (fun D => mvN (d D) (x k)) (o1 k))
    (fun k _ => hρ _ (Nat.mod_lt _ hpos))
    (fun k _ => by
      show covectorApply _ (ξ (o k).1 (o k).2) = 0
      rw [show ρ ((b + k) % h) = ρ (o k).1 from congrArg ρ (o1 k).symm]
      exact hv _ (olt k) _)
    (by rw [← cyclicMatrixProduct_eq_pd]; exact hz b hb)
  exact h0
theorem mulVecModule_eq_mulVec (d : Matrix (Fin r) (Fin r) κ) (z : Fin r → κ) : mvN d z = d *ᵥ z := by
  funext k
  simp [mvN, Matrix.mulVec, dotProduct]
theorem covectorApply_eq_dotProduct (ρ : Fin r → κ) (z : Fin r → κ) : covectorApply ρ z = ρ ⬝ᵥ z := by
  simp [covectorApply, dotProduct]
def cvL (ρ : Fin r → κ) : (Fin r → N) →ₗ[κ] N := ∑ i, ρ i • LinearMap.proj i
theorem cvL_eq_covectorApply (ρ : Fin r → κ) (x : Fin r → N) : cvL ρ x = covectorApply ρ x := by
  simp [cvL, covectorApply]
theorem par_alg (h : ℕ) (G : ℕ → Type) [∀ b, AddCommGroup (G b)] (φ : ∀ b, G b →+ G ((b + 1) % h))
    (ξ : ∀ b, G b →+ (Fin r → N)) (d : ℕ → Matrix (Fin r) (Fin r) κ)
    (hs : ∀ b < h, ∀ y, ξ ((b + 1) % h) (φ b y) = mvN (d b) (ξ b y)) (hz : ∀ b < h, cyclicMatrixProduct d h b h = 0)
    (hk : ∀ b < h, Module.finrank κ (LinearMap.ker (d b).mulVecLin) ≤ 1) (K : Finset ℕ)
    (hK : ∀ b < h, b ∉ K → ∀ z, d b *ᵥ z = 0 → z = 0) (hKc : K.card ≤ r) (gen : ∀ b, Finset (G b))
    (hg : ∀ b ∈ K, (gen b).card ≤ r) (hsp : ∀ b ∈ K, b < h → ∀ y, ξ b y ∈ Submodule.span κ (ξ b '' (gen b : Set (G b)))) :
    ∃ s : Finset N, s.card ≤ r * r ∧ ∀ l : N →ₗ[κ] κ, (∀ m ∈ s, l m = 0) → ∀ b < h, ∀ y i, l (ξ b y i) = 0 := by
  classical
  have hc : ∀ b, ∃ ρ : Fin r → κ, b ∈ K → b < h → ∀ z, d b *ᵥ z = 0 → ρ ⬝ᵥ z = 0 → z = 0 := by
    intro b
    by_cases hb : b < h
    · obtain ⟨ρ, hρ⟩ := exists_cov (d b) (hk b hb)
      exact ⟨ρ, fun _ _ => hρ⟩
    · exact ⟨0, fun _ hb' => absurd hb' hb⟩
  choose ρ₀ hρ₀ using hc
  let ρ : ℕ → Fin r → κ := fun b => if b ∈ K then ρ₀ b else 0
  let s : Finset N := K.biUnion fun b => (gen b).image fun y => covectorApply (ρ b) (ξ b y)
  refine ⟨s, ?_, fun l hl b hb y i => ?_⟩
  · calc s.card ≤ ∑ b ∈ K, ((gen b).image fun y => covectorApply (ρ b) (ξ b y)).card := Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ K, r := Finset.sum_le_sum fun b hb => Finset.card_image_le.trans (hg b hb)
      _ = K.card * r := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ r * r := Nat.mul_le_mul_right r hKc
  let ξ' : ∀ b, G b →+ (Fin r → κ) := fun b => (l.toAddMonoidHom.compLeft (Fin r)).comp (ξ b)
  have hξ' : ∀ b y, ξ' b y = fun i => l (ξ b y i) := fun b y => rfl
  have key := cyc_zero h G φ ξ' d ρ
    (fun b hb y => by rw [hξ', hξ', hs b hb, mulVecModule_eq_mulVec]; exact dual_mulVecModule l (d b) _)
    (fun b hb z hz1 hz2 => by
      by_cases hK' : b ∈ K
      · exact hρ₀ b hK' hb z hz1 (by simpa [ρ, hK'] using hz2)
      · exact hK b hb hK' z hz1)
    (fun b hb y => by
      rw [covectorApply_eq_dotProduct, hξ', ← dual_covectorApply]
      by_cases hK' : b ∈ K
      · have hmem := hsp b hK' hb y
        have h2 : cvL (N := N) (ρ b) (ξ b y) ∈ Submodule.span κ (cvL (ρ b) '' (ξ b '' (gen b : Set (G b)))) := by
          rw [← Submodule.map_span]; exact Submodule.mem_map_of_mem hmem
        rw [← cvL_eq_covectorApply]
        refine (Submodule.span_le (p := LinearMap.ker l)).2 ?_ h2
        rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, cvL_eq_covectorApply]
        exact hl _ (Finset.mem_biUnion.2 ⟨b, hK', Finset.mem_image.2 ⟨z, hz, rfl⟩⟩)
      · simp [ρ, hK', covectorApply])
    hz b hb y
  exact congrFun key i
end CyclicProductLinearAlgebra
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
namespace ParametrizationGenerators
open CyclicChainProduct CyclicProductLinearAlgebra
section
variable {κ : Type} [Field κ] {N : Type} [AddCommGroup N] [Module κ N] {r : ℕ}
theorem par_gen (h : ℕ) (G : ℕ → Type) [∀ b, AddCommGroup (G b)] (φ : ∀ b, G b →+ G ((b + 1) % h))
    (ξ : ∀ b, G b →+ (Fin r → N)) (d : ℕ → Matrix (Fin r) (Fin r) κ)
    (hs : ∀ b < h, ∀ y, ξ ((b + 1) % h) (φ b y) = mvN (d b) (ξ b y)) (hz : ∀ b < h, cyclicMatrixProduct d h b h = 0)
    (ρ : ℕ → Fin r → κ) (hρ : ∀ b < h, ∀ z, d b *ᵥ z = 0 → ρ b ⬝ᵥ z = 0 → z = 0) (s : Set N)
    (hsp : ∀ b < h, ∀ y, covectorApply (ρ b) (ξ b y) ∈ Submodule.span κ s) (l : N →ₗ[κ] κ) (hl : ∀ m ∈ s, l m = 0) :
    ∀ b < h, ∀ y i, l (ξ b y i) = 0 := by
  intro b hb y i
  let ξ' : ∀ b, G b →+ (Fin r → κ) := fun b => (l.toAddMonoidHom.compLeft (Fin r)).comp (ξ b)
  have hξ' : ∀ b y, ξ' b y = fun i => l (ξ b y i) := fun b y => rfl
  have key := cyc_zero h G φ ξ' d ρ
    (fun b hb y => by rw [hξ', hξ', hs b hb, mulVecModule_eq_mulVec]; exact dual_mulVecModule l (d b) _) hρ
    (fun b hb y => by
      rw [covectorApply_eq_dotProduct, hξ', ← dual_covectorApply]
      exact (Submodule.span_le (p := LinearMap.ker l)).2 (fun m hm => hl m hm) (hsp b hb y))
    hz b hb y
  exact congrFun key i
theorem mem_span_closure {P : Type} [AddCommGroup P] (S : AddSubgroup P) (f : S →+ N) (G : Finset P) (hG : ∀ y ∈ G, y ∈ S)
    (hc : ∀ y ∈ S, y ∈ AddSubgroup.closure (G : Set P)) :
    ∃ s : Finset N, s.card ≤ G.card ∧ ∀ y : S, f y ∈ Submodule.span κ (s : Set N) := by
  classical
  refine ⟨G.attach.image fun y => f ⟨y.1, hG y.1 y.2⟩, Finset.card_image_le.trans (by simp), fun y => ?_⟩
  have key : ∀ x ∈ AddSubgroup.closure (G : Set P), ∃ hx : x ∈ S, f ⟨x, hx⟩ ∈
      Submodule.span κ ((G.attach.image fun y => f ⟨y.1, hG y.1 y.2⟩ : Finset N) : Set N) := by
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx => exact ⟨hG x hx, Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩))⟩
    | zero => exact ⟨S.zero_mem, by rw [show (⟨0, S.zero_mem⟩ : S) = 0 from rfl, map_zero]; exact Submodule.zero_mem _⟩
    | add x y _ _ hx hy =>
      obtain ⟨h1, e1⟩ := hx
      obtain ⟨h2, e2⟩ := hy
      exact ⟨S.add_mem h1 h2, by
        rw [show (⟨x + y, S.add_mem h1 h2⟩ : S) = ⟨x, h1⟩ + ⟨y, h2⟩ from rfl, map_add]; exact Submodule.add_mem _ e1 e2⟩
    | neg x _ hx =>
      obtain ⟨h1, e1⟩ := hx
      exact ⟨S.neg_mem h1, by
        rw [show (⟨-x, S.neg_mem h1⟩ : S) = -⟨x, h1⟩ from rfl, map_neg]; exact Submodule.neg_mem _ e1⟩
  obtain ⟨_, e⟩ := key y.1 (hc y.1 y.2)
  exact e
theorem mem_span_sub {V : Type} [AddCommGroup V] [Module κ V] [Module.Finite κ V] (f : V →ₗ[κ] N) :
    ∃ s : Finset N, s.card ≤ Module.finrank κ V ∧ ∀ z, f z ∈ Submodule.span κ (s : Set N) := by
  classical
  refine ⟨Finset.univ.image fun j => f (Module.finBasis κ V j), Finset.card_image_le.trans (by simp), fun z => ?_⟩
  rw [← (Module.finBasis κ V).sum_repr z, map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩)))
end
section
variable {κ : Type} [Field κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M] {r : ℕ}
def xiL (B : Matrix (Fin r) (Fin r) (TrivSqZeroExt κ M)) : (Fin r → κ) →ₗ[κ] (Fin r → M) where
  toFun z := fun k => ∑ i, z i • (B k i).snd
  map_add' z z' := by funext k; simp [add_smul, Finset.sum_add_distrib]
  map_smul' c z := by funext k; simp [Finset.smul_sum, smul_smul]
theorem xiL_apply_eq_sum_snd (B : Matrix (Fin r) (Fin r) (TrivSqZeroExt κ M)) (z : Fin r → κ) (k : Fin r) :
    xiL B z k = ∑ i, z i • (B k i).snd := rfl
theorem step_fst (D B B' : Matrix (Fin r) (Fin r) (TrivSqZeroExt κ M)) (e : Matrix (Fin r) (Fin r) κ)
    (h : D * B = B' * e.map (algebraMap κ (TrivSqZeroExt κ M))) :
    D.map TrivSqZeroExt.fst * B.map TrivSqZeroExt.fst = B'.map TrivSqZeroExt.fst * e := by
  ext k i
  have := congrArg TrivSqZeroExt.fst (congrFun (congrFun h k) i)
  simpa [Matrix.mul_apply, TrivSqZeroExt.fst_sum, TrivSqZeroExt.algebraMap_eq_inl] using this
theorem step_snd (D B B' : Matrix (Fin r) (Fin r) (TrivSqZeroExt κ M)) (e : Matrix (Fin r) (Fin r) κ)
    (h : D * B = B' * e.map (algebraMap κ (TrivSqZeroExt κ M))) (z : Fin r → κ) (hz : B.map TrivSqZeroExt.fst *ᵥ z = 0) :
    xiL B' (e *ᵥ z) = mvN (D.map TrivSqZeroExt.fst) (xiL B z) := by
  funext k
  have h1 : ∀ i, ∑ j, ((D k j).fst • (B j i).snd + (B j i).fst • (D k j).snd) = ∑ j, e j i • (B' k j).snd := by
    intro i
    have := congrArg TrivSqZeroExt.snd (congrFun (congrFun h k) i)
    simpa [Matrix.mul_apply, TrivSqZeroExt.snd_sum, TrivSqZeroExt.algebraMap_eq_inl, op_smul_eq_smul] using this
  have h2 : ∀ j, ∑ i, z i * (B j i).fst = 0 := by
    intro j
    have := congrFun hz j
    simpa [Matrix.mulVec, dotProduct, mul_comm] using this
  have h3 : ∑ i, z i • ∑ j, (B j i).fst • (D k j).snd = 0 := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_smul, h2 j, zero_smul]
  calc xiL B' (e *ᵥ z) k = ∑ i, z i • ∑ j, e j i • (B' k j).snd := by
        simp only [xiL_apply_eq_sum_snd, Matrix.mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
    _ = ∑ i, z i • ∑ j, (D k j).fst • (B j i).snd := by
        simp only [← h1, Finset.sum_add_distrib, smul_add]
        rw [h3, add_zero]
    _ = mvN (D.map TrivSqZeroExt.fst) (xiL B z) k := by
        simp only [mvN, xiL_apply_eq_sum_snd, Matrix.map_apply, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
end
theorem frob_inj {κ : Type} [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] [PerfectRing κ p] {r : ℕ}
    (d : Matrix (Fin r) (Fin r) κ) (hd : ∀ z, d *ᵥ z = 0 → z = 0) (x : Fin r → κ) (hx : d.map (frobenius κ p) *ᵥ x = 0) :
    x = 0 := by
  choose y hy using fun i => (bijective_frobenius κ p).2 (x i)
  have e : x = frobenius κ p ∘ y := funext fun i => (hy i).symm
  have h0 : d *ᵥ y = 0 := by
    funext k
    apply (bijective_frobenius κ p).1
    rw [RingHom.map_mulVec, ← e, hx]
    simp
  rw [e, hd y h0]
  funext i
  simp
end ParametrizationGenerators
end UnitaryVanishing
end
end
