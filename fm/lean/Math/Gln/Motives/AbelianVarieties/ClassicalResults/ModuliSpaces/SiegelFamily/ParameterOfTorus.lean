import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open ShtukaTheory.Abelian Matrix Complex Filter Topology
open AppellHumbert₂ (E Period lat Theta Principal fac)
open scoped Real

namespace EmbeddedTorusParameter
variable {g n d : ℕ}

def periodRealLinearMap (τ : sym g) : (HomologyBasisIndex g → ℝ) →ₗ[ℝ] Fin g → ℂ where
  toFun := pos τ
  map_add' a b := funext fun i => by
    simp only [pos, Pi.add_apply, ofReal_add, mul_add, Finset.sum_add_distrib]; ring
  map_smul' c a := funext fun i => by
    simp only [pos, Pi.smul_apply, smul_eq_mul, ofReal_mul, RingHom.id_apply, real_smul, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

def gen (τ : sym g) (k : HomologyBasisIndex g) : Fin g → ℂ := pos τ (Pi.single k 1)

theorem gen_inl (τ : sym g) (j : Fin g) : gen τ (.inl j) = τ.1 j := by
  funext i
  rw [τ.2 j i]
  simp [gen, pos, Pi.single_apply, apply_ite ((↑) : ℝ → ℂ)]

theorem gen_inr (τ : sym g) (j : Fin g) : gen τ (.inr j) = Pi.single j 1 := by
  funext i
  simp [gen, pos, Pi.single_apply, apply_ite ((↑) : ℝ → ℂ)]

def lin (d : ℕ) (k : HomologyBasisIndex g) (z : Fin g → ℂ) : ℂ := k.elim (fun j => -(2 * π * I * d * z j)) fun _ => 0

theorem lin_diff (k : HomologyBasisIndex g) : Differentiable ℂ (lin d k) := by
  rcases k with j | j
  · change Differentiable ℂ fun z : Fin g → ℂ => -(2 * π * I * d * z j)
    fun_prop
  · exact differentiable_const _

theorem lin_zero (k : HomologyBasisIndex g) : lin d k 0 = 0 := by rcases k with j | j <;> simp [lin]

theorem lin_gen (τ : sym g) (k l : HomologyBasisIndex g) :
    lin d k (gen τ l) - lin d l (gen τ k) = 2 * π * I * d * (J (Fin g) ℝ k l : ℝ) := by
  rcases k with i | i <;> rcases l with j | j
  · simp [lin, gen_inl, J, τ.2 i j]
  · by_cases h : i = j <;> simp [lin, gen_inr, J, h]
  · by_cases h : i = j
    · simp [lin, gen_inr, J, h]
    · simp [lin, gen_inr, J, h, Ne.symm h]
  · simp [lin, J]

variable {m : Par g n d}

theorem differentiable_Pz (h : ∀ c, IsClassicalThetaFunction d m.1 m.2.1 fun z => classicalThetaSeries d c m.1 (z + m.2.1)) : Differentiable ℂ (ProjectiveMapComplex m) :=
  differentiable_pi.2 fun _ => Differentiable.fun_sum fun c _ => (h c).diff.const_mul _

theorem Pz_add_gen (h : ∀ c, IsClassicalThetaFunction d m.1 m.2.1 fun z => classicalThetaSeries d c m.1 (z + m.2.1)) (k : HomologyBasisIndex g) :
    ∃ p : ℂ, ∀ z, ProjectiveMapComplex m (z + gen m.1 k) = (p * exp (lin d k z)) • ProjectiveMapComplex m z := by
  rcases k with j | j
  · refine ⟨exp (-(π * I * d * m.1.1 j j) - 2 * π * I * d * m.2.1 j), fun z => funext fun i => ?_⟩
    simp only [gen_inl, ProjectiveMapComplex, (h _).tau j z, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, lin, Sum.elim_inl, ← Complex.exp_add]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_left_comm]
    congr 2
    ring
  · refine ⟨1, fun z => funext fun i => ?_⟩
    simp only [gen_inr, ProjectiveMapComplex, (h _).one j z, lin, Sum.elim_inr, Complex.exp_zero, one_mul, one_smul]

def periods {ι : Type} (P : (Fin g → ℂ) → ι → ℂ) (hP : ∀ z, P z ≠ 0) : AddSubgroup (Fin g → ℂ) where
  carrier := {v | ∀ z, ∃ c : ℂ, P (z + v) = c • P z}
  zero_mem' z := ⟨1, by simp⟩
  add_mem' {a b} ha hb z := by
    obtain ⟨c, hc⟩ := ha z
    obtain ⟨c', hc'⟩ := hb (z + a)
    exact ⟨c' * c, by rw [← add_assoc, hc', hc, smul_smul]⟩
  neg_mem' {a} ha z := by
    obtain ⟨c, hc⟩ := ha (z + -a)
    rw [neg_add_cancel_right] at hc
    have h : c ≠ 0 := by rintro rfl; exact hP z (by rw [hc, zero_smul])
    exact ⟨c⁻¹, by rw [hc, inv_smul_smul₀ h]⟩

theorem pos_int (τ : sym g) (a : HomologyBasisIndex g → ℤ) : pos τ (fun i => a i) = ∑ k, a k • gen τ k := by
  have h : (fun i => (a i : ℝ)) = ∑ k, a k • (Pi.single k 1 : HomologyBasisIndex g → ℝ) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  change periodRealLinearMap τ (fun i => a i) = ∑ k, a k • periodRealLinearMap τ (Pi.single k 1)
  rw [h, map_sum]
  simp only [map_zsmul]

theorem ratio_diff {ι : Type} {P Q : (Fin g → ℂ) → ι → ℂ} {r : (Fin g → ℂ) → ℂ}
    (hP : ∀ i, Differentiable ℂ fun z => P z i) (hQ : ∀ i, Differentiable ℂ fun z => Q z i) (h0 : ∀ z, Q z ≠ 0)
    (h : ∀ z, P z = r z • Q z) : Differentiable ℂ r := by
  intro z
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h0 z)
  refine (((hP i) z).mul (((hQ i) z).inv hi)).congr_of_eventuallyEq ?_
  filter_upwards [(hQ i).continuous.continuousAt.eventually_ne hi] with w hw
  simp only [Pi.mul_apply, Pi.inv_apply, h w, Pi.smul_apply, smul_eq_mul]
  rw [mul_inv_cancel_right₀ hw]

theorem const_of_exp {h : (Fin g → ℂ) → ℂ} {c : ℂ} (hd : Differentiable ℂ h) (hc : ∀ z, exp (h z) = c) (z w) :
    h z = h w := by
  refine is_const_of_fderiv_eq_zero hd (fun x => ?_) z w
  have h1 := (hd x).hasFDerivAt.cexp
  rw [funext hc] at h1
  exact (smul_eq_zero.1 (h1.unique (hasFDerivAt_const c x))).resolve_left (Complex.exp_ne_zero _)

theorem symm_of_factor (hlog : AppellHumbert₂.StLog) {κ : Type} {r : (Fin g → ℂ) → ℂ} (hr : Differentiable ℂ r) (h0 : ∀ z, r z ≠ 0)
    {v : κ → Fin g → ℂ} {l : κ → (Fin g → ℂ) → ℂ} (hl : ∀ k, Differentiable ℂ (l k)) (hl0 : ∀ k, l k 0 = 0)
    (h : ∀ k, ∃ c, ∀ z, r (z + v k) = c * exp (l k z) * r z) (j k : κ) : l j (v k) = l k (v j) := by
  obtain ⟨f, hf, hrf⟩ := hlog g (r ∘ EuclideanSpace.equiv (Fin g) ℂ)
    (hr.comp (EuclideanSpace.equiv (Fin g) ℂ).differentiable) fun _ => h0 _
  obtain ⟨q, hq, hrq⟩ : ∃ q : (Fin g → ℂ) → ℂ, Differentiable ℂ q ∧ ∀ z, exp (q z) = r z :=
    ⟨f ∘ (EuclideanSpace.equiv (Fin g) ℂ).symm, hf.comp (EuclideanSpace.equiv (Fin g) ℂ).symm.differentiable,
      fun z => (hrf _).symm⟩
  have key (k z) : q (z + v k) - q z - l k z = q (0 + v k) - q 0 - l k 0 := by
    obtain ⟨c, hc⟩ := h k
    have := hl k
    refine const_of_exp (h := fun z => q (z + v k) - q z - l k z) (c := c) (by fun_prop) (fun z => ?_) z 0
    have h1 := h0 z
    have h2 := Complex.exp_ne_zero (l k z)
    rw [Complex.exp_sub, Complex.exp_sub, hrq, hrq, hc]
    field_simp
  have h1 := key j (v k)
  have h2 := key k (v j)
  rw [zero_add, hl0] at h1 h2
  rw [add_comm] at h1
  linear_combination h2 - h1

theorem theta_shift (F : Frame g n d) (a : HomologyBasisIndex g → ℤ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z, F.θ (z + lat F.Ω a) = (c * exp (π * d * inner ℂ (lat F.Ω a) z)) • F.θ z := by
  have h : ∀ x : E g, ((d : ℂ) • (1 : E g →L[ℂ] E g)) x = (d : ℂ) • x := fun _ => rfl
  refine ⟨F.χ a * exp (π / 2 * (d * inner ℂ (lat F.Ω a) (lat F.Ω a))),
    mul_ne_zero (norm_ne_zero_iff.1 (by rw [F.norm]; exact one_ne_zero)) (Complex.exp_ne_zero _),
    fun z => funext fun i => ?_⟩
  rw [(F.theta i).shift a z, fac, h, h, inner_smul_right, inner_smul_right, Complex.exp_add, mul_assoc (π : ℂ)]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem std_of_basis {Ω : Period g} (hΩ : Principal Ω) {T : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ}
    (h : ∀ k l, (inner ℂ (chg Ω T (Pi.single k 1)) (chg Ω T (Pi.single l 1))).im = J (Fin g) ℝ k l) :
    IsUnit T ∧ Std (chg Ω T) := by
  obtain ⟨ψ, -, hψ⟩ := hΩ
  have h1 (a b) : (inner ℂ (chg Ω T a) (chg Ω T b)).im = a ⬝ᵥ intMat ℝ (Tᵀ * ψ * T) *ᵥ b := by
    have e1 : intMat ℝ (Tᵀ * ψ * T) = (intMat ℝ T)ᵀ * intMat ℝ ψ * intMat ℝ T := by
      ext i j
      simp [Matrix.mul_apply]
    rw [chg, chg, hψ, e1, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]
  have h2 : intMat ℝ (Tᵀ * ψ * T) = J (Fin g) ℝ := by
    ext k l
    rw [← h, h1]
    simp
  have h3 : Tᵀ * ψ * T = J (Fin g) ℤ := by
    rw [← map_J (Fin g) (Int.castRingHom ℝ)] at h2
    exact Matrix.map_injective Int.cast_injective h2
  refine ⟨?_, fun a b => by rw [h1, h2]⟩
  have h4 := isUnit_det_J (Fin g) ℤ
  rw [← h3, det_mul] at h4
  exact (isUnit_iff_isUnit_det T).2 (isUnit_of_mul_isUnit_right h4)

end EmbeddedTorusParameter
open EmbeddedTorusParameter

theorem hom : AppellHumbertInputs → StSeries → StLift → StHom := by
  rintro ⟨-, hlog, -⟩ hS hL g n d F m hd hm him h0
  have hcl : ∀ c, IsClassicalThetaFunction d m.1 m.2.1 fun z => classicalThetaSeries d c m.1 (z + m.2.1) :=
    fun c => (((hS g).2.2 d c hd).2 m.1 hm.1).2 _
  have hb : Function.Bijective (pos m.1) := (((hS g).2.2 d (fun _ => ⟨0, hd⟩) hd).2 m.1 hm.1).1
  have him' (z) : ∃ w, Same (ProjectiveMapComplex m z) (F.θ w) := by
    obtain ⟨a, rfl⟩ := hb.2 z
    exact him a
  have hne (z) : ProjectiveMapComplex m z ≠ 0 := (him' z).choose_spec.1
  have hp0 : pos m.1 0 = 0 := (periodRealLinearMap m.1).map_zero
  choose p hp using Pz_add_gen hcl
  obtain ⟨L, hLz⟩ := hL g n d F m.1 (ProjectiveMapComplex m) hb (differentiable_Pz hcl) (fun a z => ⟨hne _, by
    have : pos m.1 (fun i => a i) ∈ periods (ProjectiveMapComplex m) hne := by
      rw [pos_int]
      exact sum_mem fun k _ => zsmul_mem (show gen m.1 k ∈ periods (ProjectiveMapComplex m) hne from fun z => ⟨_, hp k z⟩) _
    exact this z⟩) him' (by rwa [Pt, hp0] at h0)
  choose r hr using fun z => (hLz z).2
  have hr0 (z) : r z ≠ 0 := fun h => hne z (by rw [hr, h, zero_smul])
  have hrd : Differentiable ℂ r := ratio_diff (Q := fun z => F.θ (L z)) (differentiable_pi.1 (differentiable_Pz hcl))
    (fun i => (F.theta i).diff.comp L.differentiable) (fun _ => F.ne _) hr
  have hint (k) : ∃ t : HomologyBasisIndex g → ℤ, L (gen m.1 k) = lat F.Ω t := by
    have h1 := hp k 0
    rw [zero_add, hr, hr 0, map_zero, smul_smul] at h1
    choose t ht using F.inj (F.Ω.symm (L (gen m.1 k))) 0 ⟨F.ne _, (r (gen m.1 k))⁻¹ * _, by
      rw [LinearEquiv.apply_symm_apply, map_zero, mul_smul, ← h1, inv_smul_smul₀ (hr0 _)]⟩
    refine ⟨t, ?_⟩
    rw [lat, ← LinearEquiv.symm_apply_eq]
    exact funext fun i => by simpa using ht i
  choose t ht using hint
  let T : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ := Matrix.of fun i k => t k i
  have hT1 (k) : chg F.Ω T (Pi.single k 1) = L (gen m.1 k) := by
    rw [ht, chg, lat, mulVec_single_one]
    rfl
  have hT (a) : chg F.Ω T a = L (pos m.1 a) := by
    have : F.Ω.toLinearMap ∘ₗ (intMat ℝ T).mulVecLin = (L.toLinearMap.restrictScalars ℝ) ∘ₗ periodRealLinearMap m.1 :=
      (Pi.basisFun ℝ (HomologyBasisIndex g)).ext fun k => by rw [Pi.basisFun_apply]; exact hT1 k
    exact LinearMap.congr_fun this a
  have hsym := symm_of_factor hlog hrd hr0 (v := gen m.1)
    (l := fun k z => lin d k z - π * d * inner ℂ (L (gen m.1 k)) (L z))
    (fun k => (lin_diff k).sub (((innerSL ℂ (L (gen m.1 k))).differentiable.comp L.differentiable).const_mul _))
    (fun k => by simp [lin_zero]) fun k => by
      obtain ⟨c, hc, hθ⟩ := theta_shift F (t k)
      refine ⟨p k / c, fun z => ?_⟩
      have h1 := hp k z
      rw [hr, hr z, map_add, ht, hθ, smul_smul, smul_smul, ← ht] at h1
      have h2 := smul_left_injective ℂ (F.ne (L z)) h1
      have h3 := Complex.exp_ne_zero (π * d * inner ℂ (L (gen m.1 k)) (L z))
      rw [Complex.exp_sub]
      field_simp
      linear_combination h2
  obtain ⟨hu, hstd⟩ := std_of_basis F.principal (T := T) fun k l => by
    have h1 := hsym k l
    have h2 := lin_gen (d := d) m.1 k l
    have h3 := Complex.sub_conj (inner ℂ (L (gen m.1 k)) (L (gen m.1 l)))
    rw [inner_conj_symm] at h3
    have h4 : (2 * π * I * d : ℂ) ≠ 0 := mul_ne_zero Complex.two_pi_I_ne_zero (Nat.cast_ne_zero.2 hd.ne')
    rw [hT1, hT1]
    refine Complex.ofReal_injective (mul_left_cancel₀ h4 ?_)
    push_cast at h3
    linear_combination h2 - h1 - π * d * h3
  have hinj : Function.Injective L.toLinearMap := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := hb.2 x
    obtain ⟨b, rfl⟩ := hb.2 y
    have h1 : chg F.Ω T a = chg F.Ω T b := (hT a).trans (hxy.trans (hT b).symm)
    rw [mulVec_injective_iff_isUnit.2 (hu.map (Int.castRingHom ℝ).mapMatrix) (F.Ω.injective h1)]
  refine ⟨T, hm, hu, ⟨hstd, (LinearMap.linearEquivOfInjective _ hinj (by simp)).toContinuousLinearEquiv, hT⟩, fun a => ?_⟩
  rw [hT]
  exact hLz _

end AbelianMotives.ClassicalResults₂.SiegelFamily
