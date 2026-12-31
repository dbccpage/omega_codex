import Gln.Results.Clauses.PadicHodgeTheory.PeriodRingComparison.ImagesInDeRham

set_option autoImplicit false

noncomputable section

open WittVector PeriodRingTheory Filter Topology FontaineMazurTheory.Local.Periods ReciprocityAllWeights.LocalGlobalCompatibility.Ring
open scoped Nat

namespace MainClauses.ArithmeticGeometry.Ring

variable {ℓ : ℕ} [Fact ℓ.Prime]

local notation "𝒪" => FontaineMazurTheory.DeRham.Kummer.PadicAlgClosureIntegers₄ ℓ
local notation "𝐂" => PadicComplexCompletion ℓ
local notation "𝐁" => Bmax ℓ
local notation "ι" => ιb ℓ (FontaineMazurTheory.DeRham.Kummer.PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ)
local notation "㏒" => lg ℓ (FontaineMazurTheory.DeRham.Kummer.PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ)
local notation "𝐃" => PeriodRingTheory.DeRhamPeriodRingPlus₂ ℓ (FontaineMazurTheory.DeRham.Kummer.PadicAlgClosureIntegers₄ ℓ)
local notation "𝐅" => PeriodRingTheory.fil ℓ (FontaineMazurTheory.DeRham.Kummer.PadicAlgClosureIntegers₄ ℓ)

namespace SemistableInsideMax

open GaussRingLogarithms RingImages Polynomial FontaineMazurTheory.Local.Parameters FontaineMazurTheory.Local.Periods.Range

local notation "𝐑" => Polynomial (PadicHodge.Z.B1 ℓ)

variable (ℓ)

def maxToDeRham : 𝐑 →+* PadicHodge.BdR ℓ := eval₂RingHom PadicHodge.Z.κT.toRingHom (algebraMap (PadicHodge.BdRPlus ℓ) _ (logPFlatDivP ℓ))
def maxPhi : 𝐑 →+* 𝐑 := eval₂RingHom (C.comp PadicHodge.Z.φT.toRingHom) ((ℓ : 𝐑) * X)
def stToMax : PadicHodge.Bst ℓ →+* 𝐑 := mapRingHom (PadicHodge.W.βT ℤ_[ℓ]).toRingHom

variable {ℓ}

theorem maxToDeRham_C (y) : maxToDeRham ℓ (C y) = PadicHodge.Z.κT y := eval₂_C _ _
theorem maxPhi_C (y) : maxPhi ℓ (C y) = C (PadicHodge.Z.φT y) := eval₂_C _ _
theorem maxPhi_X : maxPhi ℓ X = (ℓ : 𝐑) * X := eval₂_X _ _
theorem stToMax_C (y) : stToMax ℓ (C y) = C (PadicHodge.W.βT _ y) := map_C _
theorem stToMax_X : stToMax ℓ X = X := map_X _
theorem semistableToDeRham_eq_maxToDeRham (x) : semistableRingToDeRhamRing ℓ x = maxToDeRham ℓ (stToMax ℓ x) := by
  refine RingHom.congr_fun (ringHom_ext (f := (semistableRingToDeRhamRing ℓ).toRingHom) (g := (maxToDeRham ℓ).comp (stToMax ℓ)) (fun y => ?_) ?_) x <;>
    rw [RingHom.comp_apply]
  · rw [stToMax_C, maxToDeRham_C]; exact eval₂_C _ _
  · rw [stToMax_X]; exact (eval₂_X _ _).trans (eval₂_X _ _).symm

theorem stToMax_phi (x) : stToMax ℓ (PadicHodge.φS x) = maxPhi ℓ (stToMax ℓ x) := by
  refine RingHom.congr_fun (ringHom_ext (f := (stToMax ℓ).comp PadicHodge.φS.toRingHom) (g := (maxPhi ℓ).comp (stToMax ℓ)) (fun y => ?_) ?_) x <;>
    change stToMax ℓ (PadicHodge.φS _) = maxPhi ℓ (stToMax ℓ _)
  · rw [PadicHodge.W.φS_C, stToMax_C, stToMax_C, maxPhi_C, PadicHodge.Z.βT_φ]
  · rw [PadicHodge.W.φS_X, map_mul, map_natCast, stToMax_X, maxPhi_X]

theorem maxToDeRham_injective (t : St_transcendental ℓ) : Function.Injective (maxToDeRham ℓ) := (injective_iff_map_eq_zero _).2 fun P zero => by
  have e := IsLocalization.integerNormalization_eval₂_eq_zero (.powers (PadicHodge.tB ℓ ℤ_[ℓ])) _ P zero
  rw [show PadicHodge.Z.κT.toRingHom.comp (algebraMap _ _) = (PadicHodge.W.dD ℓ).comp PadicHodge.Z.ιp from RingHom.ext PadicHodge.Z.κT_b, ← hom_eval₂,
    map_eq_zero_iff _ PadicHodge.W.dD_injective, ← eval_map] at e
  exact (IsLocalization.integerNormalization_eq_zero_iff (powers_le_nonZeroDivisors_of_noZeroDivisors PadicHodge.Z.tBmax_ne_zero) P).1
    ((Polynomial.map_eq_zero_iff PadicHodge.Z.ιp_inj).1 (t.2 _ (fun i => by rw [coeff_map]; exact t.1 _) e))

theorem maxPhi_mem (b : Base ℓ) (r) : maxPhi ℓ r ∈ (stToMax ℓ).range := by
  refine poly_mem (maxPhi ℓ) (T := (stToMax ℓ).range) (fun y => ?_) ⟨(ℓ : PadicHodge.Bst ℓ) * X, by rw [map_mul, map_natCast, stToMax_X, maxPhi_X]⟩ r
  obtain ⟨ψ, -, hψ⟩ := b.cris.max.2
  obtain ⟨d, w, hw⟩ := PadicHodge.Z.T_rep y
  obtain ⟨n, z, hz⟩ := PadicHodge.exists_p_pow_mul_eq_mB w
  have := b.laws.away.1
  obtain ⟨x, hx⟩ := mem_of_mul (f := (PadicHodge.W.βT ℤ_[ℓ]).toRingHom) (x := PadicHodge.Z.φT y)
    ((b.laws.away.2.pow n).mul ((b.laws.away.2.mul (IsLocalization.Away.algebraMap_isUnit (PadicHodge.tC ℓ))).pow d)) ⟨PadicHodge.W.cB (ψ z), by
      have t : (PadicHodge.W.βT ℤ_[ℓ]).toRingHom (algebraMap _ _ (PadicHodge.tC ℓ)) = PadicHodge.W.bT ℓ _ (PadicHodge.tB ℓ _) := PadicHodge.W.βT_c _
      refine (PadicHodge.W.βT_c _).trans ?_
      rw [hψ, ← PadicHodge.Mor.B_alg, ← hz, ← PadicHodge.Z.φT_b]
      simp only [map_mul, map_pow, map_natCast, hw, t, PadicHodge.Z.φT_b, PadicHodge.t_phi, mul_assoc]⟩
  exact ⟨C x, by rw [stToMax_C, maxPhi_C]; exact congrArg C hx⟩

theorem unit_t : IsUnit (AtEll.incl ℓ (C (ℓ * tB ℓ 𝒪 𝐂))) := by
  have dvd : (ℓ : 𝐁) * tB ℓ 𝒪 𝐂 ∣ twoPiI ℓ := (isUnit_ell (ℓ := ℓ)).mul_left_dvd.2 (associated_twoPiI (ℓ := ℓ)).symm.dvd
  exact isUnit_of_dvd_unit (_root_.map_dvd (AtEll.incl ℓ) (_root_.map_dvd (C : 𝐁 →+* _) dvd)) (AtEll.isUnit_incl ℓ)

theorem shift_injective {A : Type} [CommRing A] (a : A) {P Q : A[X]} (e : P.comp (X - C a) = Q.comp (X - C a)) : P = Q := by
  have back (P : A[X]) : (P.comp (X - C a)).comp (X + C a) = P := by
    rw [Polynomial.comp_assoc, sub_comp, X_comp, C_comp, add_sub_cancel_right, comp_X]
  rw [← back P, e, back]

theorem gauss_ext {T : Type} [CommRing T] {f g : AtEll.Bst ℓ →+* T} (c : ∀ y, f (AtEll.incl ℓ (C y)) = g (AtEll.incl ℓ (C y)))
    (x : f (AtEll.incl ℓ X) = g (AtEll.incl ℓ X)) (y) : f y = g y := by
  simp only [AtEll.incl_C, AtEll.incl_X] at c x
  exact RingHom.congr_fun (ringHom_ext (RingHom.congr_fun (IsLocalization.ringHom_ext (.powers (twoPiI ℓ)) (j := f.comp C) (k := g.comp C)
    (RingHom.ext c))) x) y

variable {v : PadicHodge.Fl ℓ →+* PreTilt (PadicAlgClosureIntegers₄ ℓ) ℓ} {F : PadicHodge.BdRPlus ℓ ≃+* PeriodRingTheory.DeRhamPeriodRingPlus₂ ℓ (PadicAlgClosureIntegers₄ ℓ)} (h : IsPlus v F)
include h

theorem exists_cocycle {e : PadicHodge.Fl ℓ} (he : e.untilt = 1) (eq : v (PadicHodge.pb ℓ) = pFlat₂ ℓ ℤ_[ℓ] ℚ_[ℓ] * v e) (g : PadicHodge.Γ ℓ) :
    ∃ k : PadicHodge.Fl ℓ, k.untilt = 1 ∧ ㏒ (v k) = cocycle g ∧
      PadicHodge.logT k + PadicHodge.extA (PadicHodge.good_σ g) (PadicHodge.logT e) = PadicHodge.logT (PadicHodge.kummerCocycle₃ g) + PadicHodge.logT e := by
  obtain ⟨ϖ, hϖ⟩ := h.tilt.bij.2 (pFlat₂ ℓ ℤ_[ℓ] ℚ_[ℓ])
  obtain ⟨k, hk⟩ := h.tilt.bij.2 (kummerCocycle₄ (pFlat₂ ℓ ℤ_[ℓ] ℚ_[ℓ]) g)
  have hk' := h.tilt.sharp_iff.1 (hk ▸ sharp_kummerCocycle_pflat g)
  have pb : PadicHodge.pb ℓ = ϖ * e := h.tilt.bij.1 (by rw [map_mul, hϖ, eq])
  have move : PadicHodge.σF g ϖ = k * ϖ := h.tilt.bij.1 (by rw [h.tilt.act, map_mul, hϖ, hk]; exact smul_eq_kummerCocycle_mul _ g)
  have ne : ϖ ≠ 0 := left_ne_zero_of_mul (pb ▸ PadicHodge.pFlat_ne_zero₇)
  have key := (PadicHodge.galois_pb_eq_kum_mul_and_untilt_kum g).1
  rw [pb, map_mul, move] at key
  refine ⟨k, hk', by rw [hk]; rfl, ?_⟩
  rw [PadicHodge.galois_logTeichmuller g he, ← PadicHodge.logTeichmuller_mul hk' (by rw [PadicHodge.untilt_σF, he, map_one]), ← PadicHodge.logTeichmuller_mul (PadicHodge.galois_pb_eq_kum_mul_and_untilt_kum g).2 he]
  exact congrArg _ (mul_left_cancel₀ ne (by linear_combination key))

theorem exists_toMax (b : Base ℓ) {e : PadicHodge.Fl ℓ} (he : e.untilt = 1) : ∃ G : AtEll.Bst ℓ →+* 𝐑, Function.Injective G ∧
    (∀ y, maxToDeRham ℓ (G (AtEll.incl ℓ (C y))) = algebraMap _ _ (F.symm (jB ℓ 𝒪 𝐂 y))) ∧
    G (AtEll.incl ℓ X) = stToMax ℓ (X - C (algebraMap _ _ (PadicHodge.logT e))) ∧
    (∀ y, G (AtEll.frobSt ℓ y) = maxPhi ℓ (G y)) ∧ ∀ y, G (AtEll.derSt ℓ y) = derivative (G y) := by
  obtain ⟨γ, value, frob⟩ := h.exists_gamma b.cris.base.2
  have unit : IsUnit (((PadicHodge.W.bT ℓ _).comp γ) (twoPiI ℓ)) := by
    obtain ⟨e, he, ne, eq, -⟩ := h.tilt.exists_cyclotomicPeriod_eq_log
    have : γ (㏒ (v e)) = PadicHodge.mB ℓ _ (PadicHodge.cM ℓ _ (PadicHodge.logT e)) := PadicHodge.Z.ιp_inj (F.injective ((value _).trans (h.jB_log_eq_crisPlus_logT he)))
    refine isUnit_of_dvd_unit (map_dvd _ (associated_twoPiI (ℓ := ℓ)).dvd) ?_
    rw [eq, RingHom.comp_apply, this, ← PadicHodge.W.βT_c]
    exact (isUnit_logT b.laws he ne).map _
  obtain ⟨c, hc⟩ : ∃ c : AtEll.Bcris ℓ →+* PadicHodge.Z.B1 ℓ, ∀ y, c (algebraMap _ _ y) = PadicHodge.W.bT ℓ _ (γ y) :=
    ⟨_, IsLocalization.Away.lift_eq (twoPiI ℓ) unit⟩
  have inj : Function.Injective c := (injective_iff_map_eq_zero c).2 fun x zero => by
    obtain ⟨n, y, e⟩ := IsLocalization.Away.surj (twoPiI ℓ) x
    have := congrArg c e
    rw [map_mul, zero, zero_mul, hc, eq_comm, _root_.map_eq_zero_iff _ (PadicHodge.W.bT_injective PadicHodge.G.coef_padicInt₂)] at this
    obtain rfl : y = 0 := toDeRham_injective₂ (by rw [← value, this, map_zero, map_zero, map_zero])
    exact ((IsLocalization.Away.algebraMap_isUnit (twoPiI ℓ)).pow n).mul_left_eq_zero.1 (e.trans (map_zero _))
  obtain ⟨L, hL⟩ : ∃ L, L = PadicHodge.W.βT ℤ_[ℓ] (algebraMap _ (PadicHodge.Bcris ℓ) (PadicHodge.logT e)) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : AtEll.Bst ℓ →+* 𝐑, ∀ y, G y = (y.map c).comp (X - C L) := ⟨(compRingHom _).comp (mapRingHom c), fun _ => rfl⟩
  have const (y) : G (AtEll.incl ℓ (C y)) = C (PadicHodge.W.bT ℓ _ (γ y)) := by rw [hG, AtEll.incl_C, map_C, C_comp, hc]
  have var : G (AtEll.incl ℓ X) = stToMax ℓ (X - C (algebraMap _ _ (PadicHodge.logT e))) := by
    rw [hG, AtEll.incl_X, map_X, X_comp, map_sub, stToMax_X, stToMax_C, hL]
  refine ⟨G, fun x y e => map_injective c inj ?_, fun y => ?_, var,
    gauss_ext (f := G.comp (AtEll.frobSt ℓ).toRingHom) (g := (maxPhi ℓ).comp G) (fun y => ?_) ?_, fun y => ?_⟩
  · exact shift_injective L ((hG x).symm.trans (e.trans (hG y)))
  · rw [const, maxToDeRham_C, PadicHodge.Z.κT_b, ← value, F.symm_apply_apply]
  · change G (AtEll.frobSt ℓ _) = maxPhi ℓ (G _)
    rw [AtEll.frobSt_incl, polynomialFrobenius_C₂, const, const, maxPhi_C, PadicHodge.Z.φT_b, ← frob]; rfl
  · change G (AtEll.frobSt ℓ _) = maxPhi ℓ (G _)
    rw [AtEll.frobSt_incl, polynomialFrobenius_X₂, pow_one, map_mul, map_mul, map_natCast, map_natCast, map_natCast, var, ← stToMax_phi, map_sub PadicHodge.φS, PadicHodge.W.φS_X,
      φS_C, PadicHodge.frobenius_logTeichmuller he, map_mul, map_mul, map_natCast, map_natCast, ← mul_sub, map_mul, map_natCast]
  · rw [hG, hG, derivative_comp, derivative_map, derivative_X_sub_C, one_mul]; rfl

theorem exists_field (b : Base ℓ) : ∃ f : PadicHodge.BdR ℓ ≃+* FontaineMazurTheory.DeRhamPeriods ℓ, (∀ x, f (algebraMap _ _ x) = toB ℓ 𝒪 (F x)) ∧
    ∀ (g : PadicHodge.Γ ℓ) x, f (PadicHodge.σD g x) = PeriodRingTheory.act ℓ 𝒪 g (f x) := by
  have := b.laws.deRham.2.2.1
  obtain ⟨f, eq⟩ : ∃ f : PadicHodge.BdR ℓ ≃+* FontaineMazurTheory.DeRhamPeriods ℓ, ∀ x, f (algebraMap _ _ x) = toB ℓ 𝒪 (F x) :=
    ⟨IsFractionRing.ringEquivOfRingEquiv F, IsFractionRing.ringEquivOfRingEquiv_algebraMap _⟩
  refine ⟨f, eq, fun g => RingHom.congr_fun (IsLocalization.ringHom_ext (PadicHodge.deRhamSubmonoid ℓ) (j := f.toRingHom.comp (PadicHodge.σD g).toRingHom)
    (k := (PeriodRingTheory.act ℓ 𝒪 g).toRingHom.comp f.toRingHom) (RingHom.ext fun x => ?_))⟩
  change f (PadicHodge.σD g (algebraMap _ _ x)) = PeriodRingTheory.act ℓ 𝒪 g (f (algebraMap _ _ x))
  rw [PadicHodge.W.sD_d, eq, eq, h.moves, act_toB]

theorem filtration {f : PadicHodge.BdR ℓ ≃+* FontaineMazurTheory.DeRhamPeriods ℓ} (hf : ∀ x, f (algebraMap _ _ x) = toB ℓ 𝒪 (F x)) (m : ℕ) :
    f '' deRhamFiltration ℓ m = toB ℓ 𝒪 '' 𝐅 m := by
  have pow (y : PadicHodge.BdRPlus ℓ) : (PadicHodge.W.tU ℓ ^ (m : ℤ)).val * algebraMap _ _ y = algebraMap _ _ (PadicHodge.W.tD ℓ ^ m * y) := by
    rw [zpow_natCast, Units.val_pow_eq_pow_val, PadicHodge.W.tUnit_bdR_val, map_mul, map_pow]
  have assoc := (PadicHodge.W.tBdRPlus_associated_xi (p := ℓ)).pow_pow (n := m)
  refine Set.ext fun y => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨_, h.mem_fil.2 (assoc.symm.dvd.mul_right y), by rw [pow, hf]⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨y, rfl⟩ := F.surjective y
    obtain ⟨y, rfl⟩ := assoc.dvd.trans (h.mem_fil.1 hy)
    exact ⟨_, ⟨y, rfl⟩, by rw [pow, hf]⟩

variable (b : Base ℓ) {e : PadicHodge.Fl ℓ} (he : e.untilt = 1) {j : AtEll.Bst ℓ →+* PadicHodge.BdR ℓ}
  (const : ∀ y, j (AtEll.incl ℓ (C y)) = algebraMap _ _ (F.symm (jB ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ) y)))
  (var : j (AtEll.incl ℓ X) = semistableRingToDeRhamRing ℓ (X - C (algebraMap _ _ (PadicHodge.logT e))))
include b const

omit h in
theorem same {y z} (eq : jB ℓ 𝒪 𝐂 y = F (crisPlus ℓ z)) : j (AtEll.incl ℓ (C y)) = semistableRingToDeRhamRing ℓ (C (algebraMap _ _ z)) := by
  rw [const, eq, F.symm_apply_apply, ← b.laws.toDeRham_cris.1]
  exact (eval₂_C _ _).symm

omit b in
theorem rat (c : ℚ_[ℓ]) : j (algebraMap _ _ c) = PadicHodge.W.fZ ℓ (algebraMap _ _ c) := by
  refine RingHom.congr_fun (IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[ℓ]) (j := j.comp (algebraMap ℚ_[ℓ] _))
    (k := (PadicHodge.W.fZ ℓ).toRingHom.comp (algebraMap ℚ_[ℓ] _)) (RingHom.ext fun c => ?_)) c
  refine (congrArg j (AtEll.incl_C ℓ (algebraMap ℚ_[ℓ] 𝐁 c)).symm).trans (.trans ?_ ((PadicHodge.W.fZ ℓ).commutes c).symm)
  rw [const, ← map_int (v := v), toDeRham_apply_Ainf, ← h.value, F.symm_apply_apply]
  rfl

include he var

theorem act_comm (eq : v (PadicHodge.pb ℓ) = pFlat₂ ℓ ℤ_[ℓ] ℚ_[ℓ] * v e) (g : PadicHodge.Γ ℓ) (y) : j (AtEll.actSt ℓ g y) = PadicHodge.σD g (j y) := by
  refine gauss_ext (f := j.comp (AtEll.actSt ℓ g).toRingHom) (g := (PadicHodge.σD g).toRingHom.comp j) (fun y => ?_) ?_ y <;>
    change j (AtEll.actSt ℓ g _) = PadicHodge.σD g (j _)
  · rw [AtEll.actSt_incl, polynomialGaloisAction_C, const, const, PadicHodge.W.sD_d]
    refine congrArg _ (F.symm_apply_eq.2 ?_)
    rw [h.moves, F.apply_symm_apply]
    exact toDeRham_smul₂ g y
  · obtain ⟨k, hk, log, sum⟩ := exists_cocycle h he eq g
    rw [AtEll.actSt_incl, polynomialGaloisAction_X, map_add, map_add, ← log, same b const (h.jB_log_eq_crisPlus_logT hk), var, ← b.laws.toDeRham_act, ← map_add, map_sub (PadicHodge.σS g),
      PadicHodge.W.galois_bst_X, σS_C]
    refine congrArg _ ?_
    have := congrArg (fun z => (C (algebraMap _ (PadicHodge.Bcris ℓ) z) : PadicHodge.Bst ℓ)) sum
    simp only [map_add] at this
    change _ = X + C (algebraMap _ _ _) - _
    linear_combination this

theorem phi_mem (x) : semistableRingToDeRhamRing ℓ (PadicHodge.φS x) ∈ j.range := by
  refine poly_mem ((semistableRingToDeRhamRing ℓ).comp PadicHodge.φS).toRingHom (fun x => ?_) ?_ x <;> change semistableRingToDeRhamRing ℓ (PadicHodge.φS _) ∈ _
  · obtain ⟨ε, hε, -, eq, -⟩ := h.tilt.exists_cyclotomicPeriod_eq_log
    obtain ⟨a, ha⟩ := PadicHodge.exists_padicInt_untilt_rt_eq_ep_pow ε hε
    obtain ⟨w, hw⟩ : ∃ w, PadicHodge.logT ε = w * PadicHodge.tC ℓ := ⟨_, PadicHodge.logTeichmuller_eq_padicInt_mul_t a ha⟩
    have := b.laws.away.1
    obtain ⟨n, z, hz⟩ := IsLocalization.Away.surj (PadicHodge.tC ℓ) x
    obtain ⟨y, hy⟩ := h.exists_beta b.cris.base.2 (w ^ n * z)
    have one : j (AtEll.incl ℓ (C (ℓ * tB ℓ 𝒪 𝐂))) = semistableRingToDeRhamRing ℓ (PadicHodge.φS (C (algebraMap _ _ (PadicHodge.logT ε)))) := by
      rw [φS_C]
      refine same b const ?_
      rw [PadicHodge.frobenius_logTeichmuller hε, map_mul (jB ℓ 𝒪 𝐂), map_mul (crisPlus ℓ), map_mul F, map_natCast, map_natCast, map_natCast, eq, h.jB_log_eq_crisPlus_logT hε]
    refine mem_of_mul (unit_t.pow n) ⟨_, (same b const hy).trans ?_⟩
    rw [← φS_C, map_pow j, one, hw]
    simp only [map_mul, map_pow, ← hz]
    ring
  · refine ⟨(ℓ : AtEll.Bst ℓ) * (AtEll.incl ℓ X + AtEll.incl ℓ (C (㏒ (v e)))), ?_⟩
    rw [map_mul, map_add, var, same b const (h.jB_log_eq_crisPlus_logT he), ← map_add, sub_add_cancel, PadicHodge.W.φS_X, map_mul, map_natCast, map_natCast]

end SemistableInsideMax

end MainClauses.ArithmeticGeometry.Ring
