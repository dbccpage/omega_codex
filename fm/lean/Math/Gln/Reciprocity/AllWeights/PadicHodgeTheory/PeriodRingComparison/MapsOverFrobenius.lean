import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.Tilt
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.Defs
import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.Operators

set_option maxHeartbeats 300000

noncomputable section

open WittVector PeriodRingTheory Filter Topology FontaineMazurTheory.Local.Periods
open scoped Nat

namespace ReciprocityAllWeights.LocalGlobalCompatibility.Ring

variable {ℓ : ℕ} [Fact ℓ.Prime]

local notation "𝒪" => FontaineMazurTheory.DeRham.Kummer.PadicAlgClosureIntegers₄ ℓ
local notation "𝐂" => PadicComplexCompletion ℓ
local notation "𝐁" => Bmax ℓ
local notation "ι" => ιb ℓ (FontaineMazurTheory.DeRham.Kummer.PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ)
local notation "♯" => sharp ℓ (FontaineMazurTheory.DeRham.Kummer.PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ)
local notation "㏒" => lg ℓ (FontaineMazurTheory.DeRham.Kummer.PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ)

local notation "𝕜" => PadicAlgCl ℓ
local notation "𝕋" => FontaineRing ℓ

open Polynomial TensorProduct FontaineMazurTheory.Local.Parameters.AtEll FontaineMazurTheory.Local.Periods.Range

theorem der_lift {A S P k : Type} [CommRing A] [CommRing S] [CommRing P] [CommRing k] [Algebra A S] [Algebra k P] (M : Submonoid A)
    [IsLocalization M S] (f : S →+* P) (D : P →ₗ[k] P) (leibniz : ∀ a b, D (a * b) = D a * b + a * D b)
    (const : ∀ a, D (f (algebraMap A S a)) = 0) (y : S) : D (f y) = 0 := by
  obtain ⟨⟨a, s⟩, e⟩ := IsLocalization.surj M y
  have := congrArg (fun y => D (f y)) e
  simp only [map_mul, leibniz, const, mul_zero, add_zero] at this
  exact ((IsLocalization.map_units S s).map f).mul_left_eq_zero.1 this

variable (ℓ) in
def ofB : PadicHodge.Bst ℓ →+* 𝕋 := (Algebra.TensorProduct.includeRight (R := ℤ_[ℓ]) (A := 𝕜) (B := PadicHodge.Bst ℓ)).toRingHom
variable (ℓ) in
def ofCris : PadicHodge.Acris ℓ →+* 𝕋 := (ofB ℓ).comp (C.comp (algebraMap _ (PadicHodge.Bcris ℓ)))

variable (ℓ) in
def ofT : FontaineMazurTheory.Local.Parameters.AtEll.Bst ℓ →+* PeriodRing ℓ :=
  (Algebra.TensorProduct.includeRight (R := ℚ_[ℓ]) (A := 𝕜) (B := FontaineMazurTheory.Local.Parameters.AtEll.Bst ℓ)).toRingHom
theorem ofSt_eq (y) : ofSt y = ofT ℓ y := (one_smul 𝕜 _).symm.trans (smul_ofSt 1 y)
variable (ℓ) in
theorem unit_T : IsUnit (ℓ : 𝕋) := PadicHodge.W.p_unit_T

theorem σS_C (g : PadicHodge.Γ ℓ) (z) : PadicHodge.σS g (C (algebraMap _ (PadicHodge.Bcris ℓ) z)) = C (algebraMap _ _ (PadicHodge.extA (PadicHodge.good_σ g) z)) :=
  (eval₂_C _ _).trans (congrArg C (PadicHodge.W.extendBcris_acrisToBcris (PadicHodge.good_σ g) z))
theorem φS_C (z : PadicHodge.Acris ℓ) : PadicHodge.φS (C (algebraMap _ (PadicHodge.Bcris ℓ) z)) = C (algebraMap _ _ (PadicHodge.extA PadicHodge.good_φ z)) :=
  (eval₂_C _ _).trans (congrArg C (PadicHodge.W.extendBcris_acrisToBcris PadicHodge.good_φ z))
theorem σ_ofCris (g : PadicHodge.Γ ℓ) (z) : PadicHodge.algClosureTensorMap (PadicHodge.σS g) (ofCris ℓ z) = ofCris ℓ (PadicHodge.extA (PadicHodge.good_σ g) z) := congrArg (ofB ℓ) (σS_C g z)
theorem φ_ofCris (z) : PadicHodge.algClosureTensorMap PadicHodge.φS (ofCris ℓ z) = ofCris ℓ (PadicHodge.extA PadicHodge.good_φ z) := congrArg (ofB ℓ) (φS_C z)
theorem σ_X (g : PadicHodge.Γ ℓ) : PadicHodge.algClosureTensorMap (PadicHodge.σS g) (ofB ℓ X) = ofB ℓ X + ofCris ℓ (PadicHodge.logT (PadicHodge.kummerCocycle₃ g)) :=
  (congrArg (ofB ℓ) (eval₂_X _ _ : PadicHodge.σS g X = _)).trans (map_add ..)
theorem φ_X : PadicHodge.algClosureTensorMap PadicHodge.φS (ofB ℓ X) = ℓ * ofB ℓ X :=
  (congrArg (ofB ℓ) (eval₂_X _ _ : PadicHodge.φS X = _)).trans (by rw [map_mul, map_natCast])
theorem act_X (g : PadicHodge.Γ ℓ) : act g (ofPoly ℓ X) = ofPoly ℓ X + ofMax ℓ (cocycle g) := by rw [act_ofPoly, polynomialGaloisAction_X, map_add]; rfl
theorem frob_X : frob ℓ (ofPoly ℓ X) = ℓ * ofPoly ℓ X := by
  rw [ofPoly_apply, frob_ofSt, frobSt_incl, polynomialFrobenius_X₂, ← ofPoly_apply, ← ofPoly_apply, pow_one, map_mul, map_natCast, map_natCast]
theorem ofCris_int (c : ℤ_[ℓ]) : ofCris ℓ (algebraMap (PadicHodge.Ainf ℓ) _ (algebraMap _ _ c)) = algebraMap 𝕜 𝕋 (algebraMap _ _ c) :=
  (Algebra.TensorProduct.includeRight (R := ℤ_[ℓ]) (A := 𝕜) (B := PadicHodge.Bst ℓ)).commutes c
theorem der_ofCris (z) : ((derivative (R := PadicHodge.Bcris ℓ)).restrictScalars ℤ_[ℓ]).baseChange 𝕜 (ofCris ℓ z) = 0 :=
  (congrArg (ofB ℓ) derivative_C).trans (map_zero _)
theorem monodromy_baseChange_eq_neg_derivative (x : 𝕋) : PadicHodge.BstMonodromy.baseChange 𝕜 x = -((derivative (R := PadicHodge.Bcris ℓ)).restrictScalars ℤ_[ℓ]).baseChange 𝕜 x := by
  rw [PadicHodge.BstMonodromy, LinearMap.baseChange_neg]; rfl

variable {v : PadicHodge.Fl ℓ →+* PreTilt (PadicAlgClosureIntegers₄ ℓ) ℓ}

theorem map_int (c : ℤ_[ℓ]) : ι (WittVector.map v (algebraMap _ (PadicHodge.Ainf ℓ) c)) = algebraMap ℚ_[ℓ] 𝐁 c :=
  (congrArg _ (PadicHodge.wittVector_map_padicInt v c)).trans (algebraMap_int c).symm

namespace IsTilt

variable (h : IsTilt v)
include h

theorem exists_cocycle : ∃ e : PadicHodge.Fl ℓ, e.untilt = 1 ∧ ∀ g : PadicHodge.Γ ℓ, ∃ k : PadicHodge.Fl ℓ, k.untilt = 1 ∧ ㏒ (v k) = cocycle g ∧
    PadicHodge.logT k + PadicHodge.extA (PadicHodge.good_σ g) (PadicHodge.logT e) = PadicHodge.logT (PadicHodge.kummerCocycle₃ g) + PadicHodge.logT e := by
  obtain ⟨η, one, eq⟩ := exists_mul_of_sharp_eq 𝐂 (h.sharp_primeFlat.trans (sharp_pFlat₂ ℓ ℤ_[ℓ] ℚ_[ℓ]).symm) (by rw [sharp_pFlat₂]; exact NeZero.ne _)
  obtain ⟨e, rfl⟩ := h.bij.2 η
  obtain ⟨ϖ, hϖ⟩ := h.bij.2 (pFlat₂ ℓ ℤ_[ℓ] ℚ_[ℓ])
  have he := h.sharp_iff.1 one
  refine ⟨e, he, fun g => ?_⟩
  obtain ⟨k, hk⟩ := h.bij.2 (kummerCocycle₄ (pFlat₂ ℓ ℤ_[ℓ] ℚ_[ℓ]) g)
  have hk' := h.sharp_iff.1 (hk ▸ sharp_kummerCocycle_pflat g)
  have pb : PadicHodge.pb ℓ = ϖ * e := h.bij.1 (by rw [map_mul, hϖ, eq])
  have move : PadicHodge.σF g ϖ = k * ϖ := h.bij.1 (by rw [h.act, map_mul, hϖ, hk]; exact smul_eq_kummerCocycle_mul _ g)
  have ne : ϖ ≠ 0 := left_ne_zero_of_mul (pb ▸ PadicHodge.pFlat_ne_zero₇)
  have key := (PadicHodge.galois_pb_eq_kum_mul_and_untilt_kum g).1
  rw [pb, map_mul, move] at key
  refine ⟨k, hk', by rw [hk]; rfl, ?_⟩
  rw [PadicHodge.galois_logTeichmuller g he, ← PadicHodge.logTeichmuller_mul hk' (by rw [PadicHodge.untilt_σF, he, map_one]), ← PadicHodge.logTeichmuller_mul (PadicHodge.galois_pb_eq_kum_mul_and_untilt_kum g).2 he]
  exact congrArg _ (mul_left_cancel₀ ne (by linear_combination key))

theorem exists_cyclotomicPeriod_eq_log : ∃ e : PadicHodge.Fl ℓ, e.untilt = 1 ∧ e ≠ 1 ∧ tB ℓ 𝒪 𝐂 = ㏒ (v e) ∧ Associated (tB ℓ 𝒪 𝐂) (ι (WittVector.map v (PadicHodge.tm e - 1))) := by
  obtain ⟨ε, -, eq, prim, -, -, -, -, -, assoc⟩ := (PeriodRingTheory.exists_cyclotomicPeriod_associated ℓ 𝒪 𝐂).choose_spec
  obtain ⟨e, he⟩ := h.bij.2 (ε ^ ℓ)
  have assoc : Associated (tB ℓ 𝒪 𝐂) (ι (WittVector.map v (PadicHodge.tm e - 1))) := by
    rw [map_sub, map_one, map_teichmuller, he, map_pow]; exact assoc
  refine ⟨e, h.sharp_iff.1 (by rw [he, map_pow, prim.pow_eq_one]), ?_, he ▸ eq, assoc⟩
  rintro rfl
  exact period_tB_ne_zero (assoc.eq_zero_iff.2 (by rw [PadicHodge.tiltTeichmuller_one, sub_self, map_zero, map_zero]))

theorem exists_from : ∃ β, IsFromFontaine (ℓ := ℓ) β := by
  obtain ⟨b, le, hb⟩ := h.exists_beta
  have int (c : ℤ_[ℓ]) : ofMax ℓ (b (algebraMap (PadicHodge.Ainf ℓ) _ (algebraMap _ _ c))) = algebraMap 𝕜 _ (algebraMap _ _ c) := by
    rw [hb, AlgHom.commutes, map_int, Algebra.algebraMap_eq_smul_one, ofMax_smul, map_one, ← Algebra.algebraMap_eq_smul_one]; rfl
  have tC : IsUnit (ofMax ℓ (b (PadicHodge.tC ℓ))) := by
    obtain ⟨e, he, -, eq, -⟩ := h.exists_cyclotomicPeriod_eq_log
    obtain ⟨a, ha⟩ := PadicHodge.exists_padicInt_untilt_rt_eq_ep_pow e he
    have := h.beta_log le hb he
    rw [← eq, PadicHodge.logTeichmuller_eq_padicInt_mul_t a ha, map_mul] at this
    exact isUnit_of_dvd_unit (map_dvd (ofMax ℓ) (((isUnit_ell (ℓ := ℓ)).dvd_mul_left.1 (Dvd.intro_left _ this)).trans (associated_twoPiI (ℓ := ℓ)).symm.dvd)) (isUnit_tt (ℓ := ℓ))
  have units (y : PadicHodge.muMon ℓ) : IsUnit (((ofMax ℓ).comp b) y) := by
    obtain ⟨_, y, hy, rfl⟩ := y
    refine (Submonoid.closure_le (S := (IsUnit.submonoid _).comap (((ofMax ℓ).comp b).comp (algebraMap (PadicHodge.Ainf ℓ) _)))).2 ?_ hy
    rintro _ ⟨e, he, ne, rfl⟩
    obtain ⟨a, ha⟩ := PadicHodge.exists_padicInt_untilt_rt_eq_ep_pow e he
    have a0 : a ≠ 0 := by
      rintro rfl
      have := PadicHodge.tilt_isAdicComplete_span_pb (p := ℓ)
      exact ne (sub_eq_zero.1 (PadicHodge.haus_dvd (PadicHodge.pb ℓ) fun k => by simpa using PadicHodge.pFlat_pow_dvd_sub_of_untilt_root_eq (ha k)))
    have dvd : b (algebraMap _ _ (PadicHodge.tm e - 1)) ∣ b (PadicHodge.logT e) := by
      rw [h.beta_log le hb he, hb, map_sub, map_sub, map_sub, map_one, map_one, map_one, PadicHodge.frobenius_teichmuller_ainf₂, map_teichmuller, map_pow, map_pow, map_pow]
      refine .mul_left ((isClosed_dvd _).mem_of_tendsto (tendsto_teichmullerLog (norm_sharp_sub_one (h.sharp_iff.2 he)))
        ((eventually_ge_atTop 1).mono fun n hn => Dvd.dvd.mul_left ?_ _)) _
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [pow_succ', pow_mul]
      exact sub_one_dvd_pow_sub_one _ _
    refine isUnit_of_dvd_unit (map_dvd (ofMax ℓ) dvd) ?_
    rw [PadicHodge.logTeichmuller_eq_padicInt_mul_t a ha, map_mul, map_mul, int]
    exact (((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℤ_[ℓ] 𝕜)).2 a0).isUnit.map _).mul tC
  obtain ⟨f, hf⟩ : ∃ f : PadicHodge.Bcris ℓ →+* PeriodRing ℓ, ∀ z, f (algebraMap _ _ z) = ofMax ℓ (b z) := ⟨_, IsLocalization.lift_eq units⟩
  obtain ⟨e, he, cocyc⟩ := h.exists_cocycle
  obtain ⟨β, const, var⟩ := NormOfPrime.exists_poly (R := ℤ_[ℓ]) (k := 𝕜) f (fun c => (hf _).trans (int c)) (ℓ * ofPoly ℓ X + ofMax ℓ (b (PadicHodge.logT e)))
  have cris (z) : β (ofCris ℓ z) = ofMax ℓ (b z) := (const _).trans (hf z)
  replace var : β (ofB ℓ X) = _ := var
  have ext {F G : 𝕋 →ₐ[𝕜] PeriodRing ℓ} (c : ∀ z, F (ofCris ℓ z) = G (ofCris ℓ z)) (x : F (ofB ℓ X) = G (ofB ℓ X)) : ∀ z, F z = G z :=
    NormOfPrime.poly_ext (RingHom.congr_fun (IsLocalization.ringHom_ext (PadicHodge.muMon ℓ) (j := F.toRingHom.comp ((ofB ℓ).comp C))
      (k := G.toRingHom.comp ((ofB ℓ).comp C)) (RingHom.ext c))) x
  refine ⟨β, fun g => ext (F := β.comp (PadicHodge.algClosureTensorMap (PadicHodge.σS g))) (G := (FontaineMazurTheory.Local.Parameters.AtEll.act g).comp β) (fun z => ?_) ?_,
    ext (F := β.comp (PadicHodge.algClosureTensorMap PadicHodge.φS)) (G := (frob ℓ).comp β) (fun z => ?_) ?_, fun x => ?_⟩
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, σ_ofCris, cris, cris, act_ofMax, h.beta_act le hb]
  · obtain ⟨k, hk, eq, sum⟩ := cocyc g
    have := congrArg (fun z => ofMax ℓ (b z)) sum
    simp only [map_add, h.beta_act le hb, h.beta_log le hb hk, eq, map_mul, map_natCast] at this
    rw [AlgHom.comp_apply, AlgHom.comp_apply, σ_X, map_add, cris, var, map_add, map_mul, map_natCast, act_X, act_ofMax]
    linear_combination -this
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, φ_ofCris, cris, cris, frob_ofMax, beta_frob le hb]
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, φ_X, map_mul, map_natCast, var, map_add, map_mul, map_natCast, frob_X, frob_ofMax, ← beta_frob le hb,
      PadicHodge.frobenius_logTeichmuller he, map_mul, map_mul, map_natCast, map_natCast, mul_add]
  · rw [monodromy_baseChange_eq_neg_derivative, map_neg, neg_smul_neg]
    refine NormOfPrime.poly_der β (der ℓ) (der_mul (ℓ := ℓ)) ℓ (fun y => ?_) ?_ x
    · rw [const]
      exact der_lift (PadicHodge.muMon ℓ) f (der ℓ) (der_mul (ℓ := ℓ)) (fun z => by rw [hf, der_ofMax]) y
    · refine (congrArg _ var).trans ?_
      rw [map_add, der_ofMax, add_zero, ← nsmul_eq_mul, map_nsmul, ofPoly_apply, der_ofSt, derSt_incl, derivative_X, map_one, map_one,
        Nat.cast_smul_eq_nsmul]

theorem small (x) (k : ℕ) (hx : ‖ι (WittVector.map v x)‖ ≤ ‖(ℓ : 𝐁)‖ ^ k) : (ℓ : PadicHodge.Acris ℓ) ^ k ∣ algebraMap _ _ (PadicHodge.φA x) := by
  obtain ⟨f, back⟩ : ∃ f : Ainf ℓ 𝒪 →+* PadicHodge.Acris ℓ, ∀ x, f (WittVector.map v x) = algebraMap _ _ (PadicHodge.φA x) := by
    let u := RingEquiv.ofBijective (WittVector.map (p := ℓ) v) ⟨WittVector.map_injective v h.bij.1, WittVector.map_surjective v h.bij.2⟩
    exact ⟨((algebraMap _ _).comp PadicHodge.φA.toRingHom).comp u.symm.toRingHom,
      fun x => congrArg (fun y => algebraMap _ (PadicHodge.Acris ℓ) (PadicHodge.φA y)) (u.symm_apply_apply x)⟩
  have mem := mem_pow_of_norm_le h.sharp_primeFlat hx
  have le : Ideal.span {(ℓ : Ainf ℓ 𝒪)} ⊔ Ideal.span {teichmuller ℓ (v (PadicHodge.pb ℓ))} ≤ (Ideal.span {(ℓ : PadicHodge.Acris ℓ)}).comap f := by
    refine sup_le ?_ ?_ <;> rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, Ideal.mem_span_singleton]
    · rw [map_natCast]
    · rw [← map_teichmuller, back]
      exact PadicHodge.W.φJ (PadicHodge.tm_pb_mem_J0 (p := ℓ))
  rw [← back x]
  exact PadicHodge.mem_span_singleton_pow_iff_pow_dvd.1 (Ideal.mem_comap.1 (Ideal.le_comap_pow f k (Ideal.pow_right_mono le k mem)))

theorem near (y : 𝐁) (k : ℕ) : ∃ (l : ℕ) (z : 𝐁) (x : PadicHodge.Ainf ℓ), ℓ ^ l * z = ι (WittVector.map v x) ∧ ‖y - z‖ ≤ ‖(ℓ : 𝐁)‖ ^ k := by
  obtain ⟨l, z, x, eq⟩ := exists_pow_mul_near y k
  obtain ⟨x', e⟩ := WittVector.map_surjective v h.bij.2 x
  exact ⟨l, z, x', by rw [e]; exact eq⟩

theorem exists_ringHom_over_frobenius : ∃ a : 𝐁 →+* 𝕋, (∀ x, a (ι (WittVector.map v x)) = ofCris ℓ (algebraMap _ _ (PadicHodge.φA x))) ∧
    (∀ y, ∃ (n : ℕ) (z : PadicHodge.Acris ℓ), ℓ ^ n * a y = ofCris ℓ z) ∧
    (∀ (s : 𝐁 →+* 𝐁) (t : PadicHodge.Ainf ℓ → PadicHodge.Ainf ℓ) (e : PadicHodge.Acris ℓ →+* PadicHodge.Acris ℓ) (τ : 𝕋 →+* 𝕋), (∀ y, ‖s y‖ ≤ ‖y‖) →
      (∀ x, s (ι (WittVector.map v x)) = ι (WittVector.map v (t x))) → (∀ x, algebraMap _ _ (PadicHodge.φA (t x)) = e (algebraMap _ _ (PadicHodge.φA x))) →
      (∀ z, τ (ofCris ℓ z) = ofCris ℓ (e z)) → ∀ y, a (s y) = τ (a y)) ∧
    ∀ b : PadicHodge.Acris ℓ →+* 𝐁, (∀ z, ‖b z‖ ≤ 1) → ∃ c : PadicHodge.Acris ℓ →+* PadicHodge.Acris ℓ, (∀ z, a (b z) = ofCris ℓ (c z)) ∧
      ∀ z x, b z = ι (WittVector.map v x) → c z = algebraMap _ _ (PadicHodge.φA x) := by
  have := PadicHodge.acris_isAdicComplete_span_p (p := ℓ)
  obtain ⟨j, hj⟩ : ∃ j : PadicHodge.Ainf ℓ →+* 𝐁, ∀ x, ι (WittVector.map v x) = j x := ⟨(ι).comp (WittVector.map v), fun _ => rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : PadicHodge.Ainf ℓ →+* PadicHodge.Acris ℓ, ∀ x, algebraMap _ _ (PadicHodge.φA x) = f x := ⟨(algebraMap _ _).comp PadicHodge.φA.toRingHom, fun _ => rfl⟩
  have small := h.small
  have near := h.near
  have le (x) : ‖j x‖ ≤ 1 := by rw [← hj]; exact norm_ιb_le _
  simp only [hj, hf] at small near ⊢
  exact NormOfPrime.exists_from_ball (B := 𝐁) (p := ℓ) (isUnit_ell (ℓ := ℓ)) (ell_lt ℓ) (PadicHodge.W.acris_eq_zero_of_p_mul_eq_zero₂ (p := ℓ)) (fun _ => PadicHodge.C_haus) (PadicHodge.prec_dvd _)
    j le near f small (ofCris ℓ) (unit_T ℓ)

theorem exists_alpha : ∃ a : 𝐁 →+* 𝕋, (∀ x, a (ι (WittVector.map v x)) = ofCris ℓ (algebraMap _ _ (PadicHodge.φA x))) ∧
    (∀ (g : PadicHodge.Γ ℓ) y, a (g • y) = PadicHodge.algClosureTensorMap (PadicHodge.σS g) (a y)) ∧ (∀ y, a (fr y) = PadicHodge.algClosureTensorMap PadicHodge.φS (a y)) ∧
    (∀ y, ((derivative (R := PadicHodge.Bcris ℓ)).restrictScalars ℤ_[ℓ]).baseChange 𝕜 (a y) = 0) ∧
    ∀ e : PadicHodge.Fl ℓ, e.untilt = 1 → a (㏒ (v e)) = ℓ * ofCris ℓ (PadicHodge.logT e) := by
  obtain ⟨a, base, onto, comm, bounded⟩ := h.exists_ringHom_over_frobenius
  refine ⟨a, base, fun g y => ?_, fun y => ?_, fun y => ?_, fun e he => ?_⟩
  · obtain ⟨s, hs⟩ : ∃ s : 𝐁 →+* 𝐁, ∀ y, s y = g • y := ⟨MulSemiringAction.toRingHom _ 𝐁 g, fun _ => rfl⟩
    rw [← hs]
    exact comm s (PadicHodge.σA g) (PadicHodge.extA (PadicHodge.good_σ g)) (PadicHodge.algClosureTensorMap (PadicHodge.σS g)).toRingHom (fun y => by rw [hs, norm_smul_tiltCompletion])
      (fun x => by rw [hs, h.smul_map]) (fun x => by rw [PadicHodge.ainfExtension_algebraMap_of_good, φ_σ]) (fun z => σ_ofCris g z) y
  · exact comm (fr : 𝐁 →+* 𝐁) PadicHodge.φA (PadicHodge.extA PadicHodge.good_φ) (PadicHodge.algClosureTensorMap PadicHodge.φS).toRingHom (fun y => norm_fr_le y) (fun x => fr_map x)
      (fun x => by rw [PadicHodge.ainfExtension_algebraMap_of_good]) (fun z => φ_ofCris z) y
  · obtain ⟨n, z, e⟩ := onto y
    have zero := der_ofCris z
    rw [← e, ← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, Nat.cast_pow] at zero
    exact ((unit_T ℓ).pow n).mul_right_eq_zero.1 zero
  obtain ⟨b, le, hb⟩ := h.exists_beta
  obtain ⟨c, hc, hc'⟩ := bounded b le
  have square := NormOfPrime.ext (PadicHodge.W.acris_eq_zero_of_p_mul_eq_zero₂ (p := ℓ)) (fun _ => PadicHodge.C_haus) (dense_cris (ℓ := ℓ)) (F := c) (G := (PadicHodge.extA PadicHodge.good_φ).comp (PadicHodge.extA PadicHodge.good_φ))
    (fun x => by
      rw [RingHom.comp_apply, PadicHodge.ainfExtension_algebraMap_of_good, PadicHodge.ainfExtension_algebraMap_of_good]
      exact hc' _ (PadicHodge.φA x) (hb x)) (PadicHodge.logT e)
  have key := hc (PadicHodge.logT e)
  rw [square, h.beta_log le hb he, RingHom.comp_apply, PadicHodge.frobenius_logTeichmuller he, map_mul, map_mul, map_natCast, map_natCast, PadicHodge.frobenius_logTeichmuller he, map_mul, map_mul,
    map_natCast] at key
  exact (unit_T ℓ).mul_left_cancel key

set_option backward.isDefEq.respectTransparency false in
theorem exists_to : ∃ α, IsToFontaine (ℓ := ℓ) α := by
  obtain ⟨a, base, aact, afr, ader, alog⟩ := h.exists_alpha
  have unit : IsUnit (a (twoPiI ℓ)) := by
    obtain ⟨e, he, ne, -, assoc⟩ := h.exists_cyclotomicPeriod_eq_log
    refine isUnit_of_dvd_unit (map_dvd a ((associated_twoPiI (ℓ := ℓ)).trans assoc).dvd) ?_
    rw [base]
    exact (PadicHodge.W.mu_unit (PadicHodge.good_φ.mu _ ⟨e, he, ne, rfl⟩)).map ((ofB ℓ).comp C)
  obtain ⟨f, hf⟩ : ∃ f : FontaineMazurTheory.Local.Parameters.AtEll.Bcris ℓ →+* 𝕋, ∀ y, f (algebraMap _ _ y) = a y := ⟨_, IsLocalization.Away.lift_eq (twoPiI ℓ) unit⟩
  have rat : ∀ c : ℚ_[ℓ], a (algebraMap _ _ c) = algebraMap 𝕜 𝕋 (algebraMap _ _ c) :=
    RingHom.congr_fun (IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[ℓ]) (j := a.comp (algebraMap ℚ_[ℓ] _))
      (k := (algebraMap 𝕜 𝕋).comp (algebraMap ℚ_[ℓ] _)) (RingHom.ext fun c =>
        (congrArg a (map_int (v := v) c).symm).trans ((base _).trans (by rw [AlgHom.commutes]; exact ofCris_int c))))
  obtain ⟨e, he, cocyc⟩ := h.exists_cocycle
  obtain ⟨α₀, const, var₀⟩ := NormOfPrime.exists_poly (R := ℚ_[ℓ]) (k := 𝕜) f (fun c => (hf _).trans (rat c)) (ℓ * (ofB ℓ X - ofCris ℓ (PadicHodge.logT e)))
  let α : PeriodRing ℓ →ₐ[𝕜] 𝕋 := α₀
  have isC (y) : ofMax ℓ y = ofT ℓ (C (algebraMap _ _ y)) := (congrArg ofSt (incl_C ℓ y)).trans (ofSt_eq _)
  have isX : ofPoly ℓ X = ofT ℓ X := (congrArg ofSt (incl_X (ℓ := ℓ))).trans (ofSt_eq _)
  have max (y) : α (ofMax ℓ y) = a y := (congrArg α (isC y)).trans ((const _).trans (hf y))
  have var : α (ofPoly ℓ X) = _ := (congrArg α isX).trans var₀
  have ext {F G : PeriodRing ℓ →ₐ[𝕜] 𝕋} (c : ∀ z, F (ofMax ℓ z) = G (ofMax ℓ z)) (x : F (ofPoly ℓ X) = G (ofPoly ℓ X)) : ∀ z, F z = G z :=
    NormOfPrime.poly_ext (R := ℚ_[ℓ]) (F := F) (G := G) (RingHom.congr_fun (IsLocalization.ringHom_ext (.powers (twoPiI ℓ))
      (j := F.toRingHom.comp ((ofT ℓ).comp C)) (k := G.toRingHom.comp ((ofT ℓ).comp C))
      (RingHom.ext fun z => (congrArg F (isC z).symm).trans ((c z).trans (congrArg G (isC z))))))
      ((congrArg F isX.symm).trans (x.trans (congrArg G isX)))
  refine ⟨α, fun g => ext (F := α.comp (FontaineMazurTheory.Local.Parameters.AtEll.act g)) (G := (PadicHodge.algClosureTensorMap (PadicHodge.σS g)).comp α) (fun z => ?_) ?_,
    ext (F := α.comp (frob ℓ)) (G := (PadicHodge.algClosureTensorMap PadicHodge.φS).comp α) (fun z => ?_) ?_, fun x => ?_⟩
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, act_ofMax, max, max, aact]
  · obtain ⟨k, hk, eq, sum⟩ := cocyc g
    have := congrArg (ofCris ℓ) sum
    rw [map_add, map_add] at this
    rw [AlgHom.comp_apply, AlgHom.comp_apply, act_X, map_add, max, var, ← eq, alog k hk, map_mul, map_natCast, map_sub, σ_X, σ_ofCris]
    linear_combination (ℓ : 𝕋) * this
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, frob_ofMax, max, max, afr]
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, frob_X, map_mul, map_natCast, var, map_mul, map_natCast, map_sub, φ_X, φ_ofCris, PadicHodge.frobenius_logTeichmuller he,
      map_mul, map_natCast, mul_sub (ℓ : 𝕋) (ofB ℓ X)]
  · rw [monodromy_baseChange_eq_neg_derivative, neg_smul]
    refine congrArg Neg.neg (NormOfPrime.poly_der α₀ _ NormOfPrime.leibniz_baseChange ℓ (fun y => ?_) ?_ x)
    · rw [const]
      exact der_lift (.powers (twoPiI ℓ)) f _ NormOfPrime.leibniz_baseChange (fun z => by rw [hf, ader]) y
    · have one : ((derivative (R := PadicHodge.Bcris ℓ)).restrictScalars ℤ_[ℓ]).baseChange 𝕜 (ofB ℓ X) = 1 := (congrArg (ofB ℓ) derivative_X).trans (map_one _)
      rw [var₀, ← nsmul_eq_mul, map_nsmul, map_sub, one, der_ofCris, sub_zero, Nat.cast_smul_eq_nsmul]

end IsTilt

end ReciprocityAllWeights.LocalGlobalCompatibility.Ring
