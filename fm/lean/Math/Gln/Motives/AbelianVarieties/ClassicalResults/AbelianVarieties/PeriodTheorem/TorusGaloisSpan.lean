import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.PeriodTheorem.GaloisSpanStatements

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.PeriodTheorem
open ShtukaTheory.Abelian Matrix
open AppellHumbert₂ (E Period lat Theta Principal)
open SiegelFamily (Frame chg)
open CanonicalThetaHeight (CanonicalThetaHeightLE shift val)
open scoped Real
open MumfordTateComplexity (IsNormalThetaFunction Dom Compat CommEnd Cong Quartic Tr Pol RationalEndomorphisms zq qr om cs nsq ee zv)

namespace TorusGaloisSpan
variable {g : ℕ} (Ω : Period g)

theorem period_complexStructure_mulVec (x : HomologyBasisIndex g → ℝ) : Ω (jm Ω *ᵥ x) = Complex.I • Ω x := by
  have h : jm Ω = LinearMap.toMatrix' (Ω.symm.toLinearMap ∘ₗ (Complex.I • Ω.toLinearMap)) := by
    ext i j; simp [jm, LinearMap.toMatrix'_apply]
  rw [h, LinearMap.toMatrix'_mulVec]; simp

theorem map_cs (t : ℂ) (w : HomologyBasisIndex g → ℝ) : Ω (cs (jm Ω) t w) = t • Ω w := by
  rw [cs, map_add, map_smul, map_smul, period_complexStructure_mulVec, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul,
    Complex.re_add_im]

theorem matrix_ext_of_period {A B : Mx g ℝ} (h : ∀ x, Ω (A *ᵥ x) = Ω (B *ᵥ x)) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun x => Ω.injective (by simpa using h x))

theorem qr_zq_eq_intMat (f : Mx g ℤ) : qr (zq f) = intMat ℝ f := by
  ext i j; simp [qr, zq]

theorem mem_ends (f : Mx g ℤ) : f ∈ ends Ω ↔ zq f ∈ RationalEndomorphisms (jm Ω) := by
  change _ ↔ jm Ω * qr (zq f) = qr (zq f) * jm Ω
  rw [qr_zq_eq_intMat]
  constructor
  · rintro ⟨L, hL⟩
    refine matrix_ext_of_period Ω fun x => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, period_complexStructure_mulVec, ← hL, ← hL, period_complexStructure_mulVec, map_smul]
  · intro h
    let L : E g →ₗ[ℂ] E g :=
      { toFun z := Ω (intMat ℝ f *ᵥ Ω.symm z)
        map_add' a b := by rw [map_add, mulVec_add, map_add]
        map_smul' c z := by
          obtain ⟨w, rfl⟩ := Ω.surjective z
          rw [RingHom.id_apply, ← map_cs, ← map_cs, Ω.symm_apply_apply, Ω.symm_apply_apply, cs, cs, mulVec_add, mulVec_smul,
            mulVec_smul, mulVec_mulVec, mulVec_mulVec, h] }
    exact ⟨LinearMap.toContinuousLinearMap L, fun a => by
      change Ω (intMat ℝ f *ᵥ Ω.symm (Ω a)) = _
      rw [Ω.symm_apply_apply]⟩

theorem std : MumfordTateComplexity.Std (-J (Fin g) ℤ) := by
  refine ⟨by rw [neg_mul_neg, J_squared], ?_⟩
  rintro (i | i) (j | j) <;> simp [J, one_apply] <;> split_ifs <;> simp

theorem realCoordinateForm_smul (c : ℂ) (φ : E g → ℂ) : un Ω (c • φ) = c • un Ω φ := by
  funext x; simp [un, mul_assoc]

theorem shift_lat {χ : (HomologyBasisIndex g → ℤ) → ℂ} {φ : E g → ℂ} (h : Theta Ω 1 χ φ) (a : HomologyBasisIndex g → ℤ) : shift 1 (lat Ω a) φ = χ a • φ := by
  funext z
  have ne : AppellHumbert₂.fac 1 (lat Ω a) z ≠ 0 := Complex.exp_ne_zero _
  rw [shift, h.shift, Nat.cast_one, one_smul, Pi.smul_apply, smul_eq_mul]
  field_simp

theorem val_eq (φ : E g → ℂ) (N : ℕ) (a : HomologyBasisIndex g → ℤ) : (val Ω 1 φ fun i => a i / N) = un Ω φ (MumfordTateComplexity.fr N a) := by
  have h : (CanonicalThetaHeight.rat Ω fun i => a i / N) = Ω (MumfordTateComplexity.fr N a) := by
    rw [CanonicalThetaHeight.rat]; congr 1; funext i; simp [MumfordTateComplexity.fr]
  rw [val, h, un, Nat.cast_one, mul_one]

variable {Ω} (hΩ : SiegelFamily.Std Ω)
include hΩ

theorem om_eq_neg_im_inner (x y : HomologyBasisIndex g → ℝ) : om (-J (Fin g) ℤ) x y = -(inner ℂ (Ω x) (Ω y)).im := by
  have h : (-J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = -J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [om, h, hΩ, neg_mulVec, dotProduct_neg]

theorem symplectic_complexStructure_eq_re_inner (x y : HomologyBasisIndex g → ℝ) : om (-J (Fin g) ℤ) (jm Ω *ᵥ x) y = (inner ℂ (Ω x) (Ω y)).re := by
  rw [om_eq_neg_im_inner hΩ, period_complexStructure_mulVec, inner_smul_left]; simp

theorem nsq_eq_norm_sq (x : HomologyBasisIndex g → ℝ) : nsq (-J (Fin g) ℤ) (jm Ω) x = ‖Ω x‖ ^ 2 := by
  rw [nsq, symplectic_complexStructure_eq_re_inner hΩ]; exact inner_self_eq_norm_sq (𝕜 := ℂ) _

theorem exp_half_symplecticForm_eq_inv (x y : HomologyBasisIndex g → ℝ) :
    ee (om (-J (Fin g) ℤ) x y / 2) = (Complex.exp (π * Complex.I * (inner ℂ (Ω x) (Ω y)).im))⁻¹ := by
  rw [om_eq_neg_im_inner hΩ, ee, ← Complex.exp_neg]; congr 1; push_cast; ring

theorem abs_complexStructure_entry_le_sq (Y : ℝ) (h : ∀ j, ‖lat Ω (Pi.single j 1)‖ ≤ Y) (i j : HomologyBasisIndex g) : |jm Ω i j| ≤ Y ^ 2 := by
  have h' : ∀ j, ‖Ω (Pi.single j 1)‖ ≤ Y := fun j => by
    have := h j
    rw [lat] at this
    convert this using 3
    funext i; simp [Pi.single_apply]
  have key : ∀ k, |(J (Fin g) ℝ *ᵥ jm Ω *ᵥ Pi.single j 1) k| ≤ Y ^ 2 := fun k => by
    have e := hΩ (Pi.single k 1) (jm Ω *ᵥ Pi.single j 1)
    rw [single_one_dotProduct] at e
    rw [← e, period_complexStructure_mulVec]
    refine (Complex.abs_im_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [norm_smul, Complex.norm_I, one_mul, sq]
    exact mul_le_mul (h' k) (h' j) (norm_nonneg _) ((norm_nonneg _).trans (h' k))
  rw [mulVec_single_one, J, fromBlocks_mulVec] at key
  rcases i with i | i
  · simpa using key (.inr i)
  · simpa [neg_mulVec] using key (.inl i)

theorem canonicalTranslation_eq_twistedTranslation (φ : E g → ℂ) (y : HomologyBasisIndex g → ℝ) : un Ω (shift 1 (Ω y) φ) = Tr (-J (Fin g) ℤ) y (un Ω φ) := by
  funext x
  have n : ‖Ω x + Ω y‖ ^ 2 = ‖Ω y‖ ^ 2 + 2 * (inner ℂ (Ω y) (Ω x)).re + ‖Ω x‖ ^ 2 := by
    rw [add_comm]; exact norm_add_sq (𝕜 := ℂ) _ _
  have s : inner ℂ (Ω y) (Ω y) = ((‖Ω y‖ : ℝ) : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K _
  rw [Tr, exp_half_symplecticForm_eq_inv hΩ, un, un, shift, AppellHumbert₂.fac, map_add, n, Nat.cast_one, one_smul, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.one_apply, s, Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_neg, ← Complex.exp_neg,
    mul_right_comm, ← Complex.exp_add, mul_left_comm, ← Complex.exp_add, mul_comm]
  congr 2
  push_cast
  linear_combination (π : ℂ) * Complex.re_add_im (inner ℂ (Ω y) (Ω x))

theorem pol : Pol (-J (Fin g) ℤ) (jm Ω) where
  skew := by rw [transpose_neg, J_transpose]
  uni := (isUnit_iff_isUnit_det _).1 ((isUnit_iff_isUnit_det _).2 (isUnit_det_J _ _)).neg
  sq := matrix_ext_of_period Ω fun x => by
    rw [← mulVec_mulVec, period_complexStructure_mulVec, period_complexStructure_mulVec, smul_smul, Complex.I_mul_I, neg_mulVec, one_mulVec, map_neg, neg_one_smul]
  sym x y := by rw [symplectic_complexStructure_eq_re_inner hΩ, symplectic_complexStructure_eq_re_inner hΩ, ← inner_conj_symm, Complex.conj_re]
  pos x hx := by
    rw [nsq_eq_norm_sq hΩ]
    exact pow_pos (norm_pos_iff.2 ((map_ne_zero_iff Ω Ω.injective).2 hx)) 2

theorem hol {φ : E g → ℂ} (h : Differentiable ℂ φ) : MumfordTateComplexity.Hol (-J (Fin g) ℤ) (jm Ω) (un Ω φ) where
  cont := by
    have c : Continuous Ω := Ω.toLinearMap.continuous_of_finiteDimensional
    exact (h.continuous.comp c).mul (by fun_prop)
  ent q w := by
    have e : (fun t : ℂ => Tr (-J (Fin g) ℤ) q (un Ω φ) (cs (jm Ω) t w) *
        Complex.exp ((π * ‖t‖ ^ 2 * nsq (-J (Fin g) ℤ) (jm Ω) w / 2 : ℝ) : ℂ)) =
        fun t : ℂ => Complex.exp (-(π * (t * inner ℂ (Ω q) (Ω w)) + π / 2 * inner ℂ (Ω q) (Ω q))) * φ (t • Ω w + Ω q) := by
      funext t
      rw [← canonicalTranslation_eq_twistedTranslation hΩ, un, map_cs, nsq_eq_norm_sq hΩ, norm_smul, mul_assoc, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Real.exp_add,
        mul_pow, mul_assoc π, neg_add_cancel, Real.exp_zero, Complex.ofReal_one, mul_one, shift, AppellHumbert₂.fac, Nat.cast_one, one_smul,
        ContinuousLinearMap.one_apply, ContinuousLinearMap.one_apply, inner_smul_right, Complex.exp_neg]
    rw [e]
    fun_prop

theorem th {χ : (HomologyBasisIndex g → ℤ) → ℂ} {φ : E g → ℂ} (h : Even Ω χ φ) : IsNormalThetaFunction (-J (Fin g) ℤ) (jm Ω) (un Ω φ) where
  pol := pol hΩ
  hol := hol hΩ h.theta.diff
  per a := by
    have e : Tr (-J (Fin g) ℤ) (zv a) (un Ω φ) = χ a • un Ω φ := by
      rw [← canonicalTranslation_eq_twistedTranslation hΩ, ← realCoordinateForm_smul, ← shift_lat Ω h.theta]; rfl
    rw [e]
    rcases mul_self_eq_one_iff.1 ((sq _).symm.trans (h.sq a)) with k | k <;> simp [k]
  even x := by rw [un, un, map_neg, h.even, norm_neg]
  ne e := h.ne (funext fun z => by
    obtain ⟨x, rfl⟩ := Ω.surjective z
    exact (mul_eq_zero.1 (congrFun e x)).resolve_right (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)))

end TorusGaloisSpan

theorem dict : StandardPeriodDictionary := fun _ => ⟨TorusGaloisSpan.std, fun Ω h =>
  ⟨TorusGaloisSpan.abs_complexStructure_entry_le_sq h, TorusGaloisSpan.mem_ends Ω, TorusGaloisSpan.canonicalTranslation_eq_twistedTranslation h, TorusGaloisSpan.om_eq_neg_im_inner h, fun _ _ => TorusGaloisSpan.th h⟩⟩

namespace TorusGaloisSpan

theorem compatible_smul {ι : Type} [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {θ : (ι → ℝ) → ℂ} {N : ℕ} {σ : Aut} {u : Matrix ι ι ℤ}
    {s : ℂ} (hs : s ≠ 0) (h : Compat E θ N σ u) : Compat E (s • θ) N σ u := by
  obtain ⟨⟨κ, e, h₁⟩, h₂⟩ := h
  refine ⟨⟨κ * σ s / s, e, fun a => ?_⟩, h₂⟩
  rw [Pi.smul_apply, smul_eq_mul, map_mul, h₁, Tr, Tr, Pi.smul_apply, smul_eq_mul]
  field_simp

theorem bound (m : ℕ) {D η Y : ℝ} (hD : 0 ≤ D) (hη : 0 ≤ η) (hY : 0 ≤ Y) : D + (η + m) + Y ^ 2 + 2 ≤ (D + η + Y + 2) ^ (m + 4) := by
  obtain ⟨p, hp⟩ : ∃ p, p = D + η + Y + 2 := ⟨_, rfl⟩
  have two : 2 ≤ p := by linarith
  have h₁ : (m : ℝ) ≤ p ^ m := le_trans (by exact_mod_cast m.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two two m)
  have one : 1 ≤ p := by linarith
  have h₂ : p ^ m ≤ p ^ (m + 2) := pow_le_pow_right₀ one (by omega)
  have h₃ : p ^ 2 ≤ p ^ (m + 2) := pow_le_pow_right₀ one (by omega)
  have h₄ : p ^ 1 ≤ p ^ (m + 2) := pow_le_pow_right₀ one (by omega)
  have h₅ : Y ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ hY (by linarith) 2
  have h₆ : p ^ (m + 2) * 3 ≤ p ^ (m + 2) * p ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  rw [pow_one] at h₄
  rw [← hp, pow_add p (m + 2) 2]
  linarith

end TorusGaloisSpan

theorem coreOf : GaloisSpanPeriodTheoremOfGenerators := by
  intro d2 d0 d3 hA hV hC hD hL g
  obtain ⟨κ, hκ⟩ := hL (HomologyBasisIndex g)
  refine ⟨(g + Fintype.card (HomologyBasisIndex g) + 4) * κ, fun n d k F τ χ φ s η Y fin ov hΩ sy pd ev hτ hI h4 s0 η0 hs Y0 hY => ?_⟩
  obtain ⟨st, hD⟩ := hD g
  obtain ⟨le, en, sh, -, th⟩ := hD F.Ω hΩ
  obtain ⟨-, -, a1, a2, a3, a4, -⟩ := hA g n d k F ov
  have t0 : (2 : ℂ) ^ g ≠ 0 := pow_ne_zero _ two_ne_zero
  have q : Quartic g (-J (Fin g) ℤ) (un F.Ω φ) := hτ ▸ d2 g τ ⟨sy, pd⟩
  obtain ⟨s1, s2, -⟩ := d0 (HomologyBasisIndex g) (-J (Fin g) ℤ) (jm F.Ω) (un F.Ω φ) s s0
  have t1 := s1 (th χ φ ev)
  obtain ⟨c, c1, c2, c3⟩ := hκ _ _ _ k _ (Y ^ 2) (Acts F) fin ((d0 _ _ _ _ _ t0).1 t1) (d3 _ _ _ _ g k η t1 (s2 g q) hI η0 hs) st
    (sq_nonneg Y) (le Y hY)
    (fun σ N fx N0 => by
      obtain ⟨u, au, ⟨μ, e, v1⟩, v2⟩ := hV g n d k F ov χ φ σ N ev.sq ev.ne ev.theta fx N0
      refine ⟨u, TorusGaloisSpan.compatible_smul t0 (TorusGaloisSpan.compatible_smul s0 ⟨⟨μ, e, fun a => ?_⟩, fun a b => ?_⟩), au⟩
      · rw [← sh, ← TorusGaloisSpan.val_eq, ← TorusGaloisSpan.val_eq]; exact v1 a
      · rw [TorusGaloisSpan.exp_half_symplecticForm_eq_inv hΩ, TorusGaloisSpan.exp_half_symplecticForm_eq_inv hΩ, map_inv₀]; exact congrArg _ (v2 a b))
    a1 (fun σ N u u' N0 au cg => (a2 σ N u u' N0 au).2 cg) a3 a4
    (fun σ N u fx N0 au ψ hψ => hC g n d k F ov χ φ σ hΩ ev fx (h4 σ fx) N u N0 au ψ ((en ψ).2 hψ))
  refine ⟨c, fun p i j => (c1 p i j).trans ?_, c2, Set.ext fun f => (en f).trans (c3 f)⟩
  rw [pow_mul, add_assoc η, ← Nat.cast_add]
  exact pow_le_pow_left₀ (by positivity) (TorusGaloisSpan.bound _ (Nat.cast_nonneg _) η0 Y0) κ

end AbelianMotives.ClassicalResults₂.PeriodTheorem
