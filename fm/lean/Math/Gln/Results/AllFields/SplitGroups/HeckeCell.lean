import Gln.GaussianModel.ArthurParameters.Spectrum.Induction.InducedSpectrum

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SectionsAndComplements.Close.SplitReductiveGroups
open MeasureTheory ArthurParameters.Spectrum ArthurParameters.Spectrum.Induce
open scoped ENNReal NNReal
variable {A ι : Type} [Group A] {J R : Subgroup A} {t : (ι → ℤ) → A} {iw : A → ι → ℤ} {f : A → ℂ} {ℓ : (A → ℂ) → ℂ}

theorem exists_part (W : IsIwasawaMultiplicative J R t iw f) (left : ∀ u ∈ R, ∀ x, f (u * x) = f x) (h : IsHecke J ℓ) (μ : ι → ℤ) {good : (ι → ℤ) → Prop}
    (deep : ∀ s : Finset A, (∀ u ∈ s, u ∈ R) → ∃ κ, good κ ∧ ∀ u ∈ s, t κ * u * (t κ)⁻¹ ∈ J) :
    ∃ κ s, good κ ∧ ℓ (cut J R (cell J R (t μ)) f) = f (t μ) * s ∧
      ∀ x : A, (x : A ⧸ J) ∈ (fun k => ((k * t κ : A) : A ⧸ J)) '' (R ⊓ J : Subgroup A) →
        ℓ (fun y => ((fun k => ((k * t (κ + μ) : A) : A ⧸ J)) '' (R ⊓ J : Subgroup A)).indicator 1 ((x * y : A) : A ⧸ J)) = s := by
  classical
  have split (x : A) : ∃ u ∈ R, cell J R x = cell J R (t μ) → ∃ k ∈ J, x = u * t μ * k := by
    by_cases e : cell J R x = cell J R (t μ)
    · obtain ⟨u, p, k, q, e⟩ := (DoubleCoset.eq ..).1 e.symm
      exact ⟨u, p, fun _ => ⟨k, q, e⟩⟩
    · exact ⟨1, one_mem _, fun p => (e p).elim⟩
  choose u mem split using split
  obtain ⟨I, _, z, y, e⟩ := h.1
  obtain ⟨κ, g, near⟩ := deep (Finset.univ.image fun i => u (y i)) (Finset.forall_mem_image.2 fun i _ => mem _)
  refine ⟨κ, ℓ (cut J R (cell J R (t μ)) fun _ => 1), g, ?_, ?_⟩
  · rw [← h.1.map_mul]
    refine congrArg ℓ (funext fun x => ?_)
    unfold cut
    split_ifs with p
    · obtain ⟨k, q, r⟩ := split x p
      rw [mul_one, r, W.right _ k q, left _ (mem x)]
    · simp
  rintro x ⟨a, ha, r⟩
  set P := (fun k => ((k * t (κ + μ) : A) : A ⧸ J)) '' (R ⊓ J : Subgroup A) with hP
  have inv : RightInv J fun y : A => P.indicator (1 : A ⧸ J → ℂ) (y : A ⧸ J) := fun y k q => by
    simp only [QuotientGroup.mk_mul_of_mem y q]
  have := h.rightInv inv (a * t κ) _ (QuotientGroup.eq.1 r)
  rw [mul_inv_cancel_left] at this
  refine Eq.trans this ?_
  rw [conv, e, e]
  refine Finset.sum_congr rfl fun i _ => congrArg (z i * ·) ?_
  unfold cut
  split_ifs with p
  · obtain ⟨k, q, r⟩ := split _ p
    refine Set.indicator_of_mem (s := P) (a := ((a * t κ * y i : A) : A ⧸ J)) ⟨a * (t κ * u (y i) * (t κ)⁻¹),
      mul_mem ha ⟨W.normal κ _ (mem _), near _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩, ?_⟩ _
    generalize u (y i) = b at r
    beta_reduce
    rw [r, ← mul_assoc _ _ k, QuotientGroup.mk_mul_of_mem _ q, W.add]
    simp [mul_assoc]
  · refine Set.indicator_of_notMem (a := ((a * t κ * y i : A) : A ⧸ J)) ?_ _
    rintro ⟨b, hb, r⟩
    refine p ((W.cls_mul κ).1 ?_)
    have := cls_right (R := R) (QuotientGroup.eq.1 r) (b * t (κ + μ))
    rwa [mul_inv_cancel_left, mul_assoc, cls_left ha.1, cls_left hb.1, W.add] at this

variable {H X : Type} [Group H] [MulAction H X] {π : A →* H} [MeasurableSpace X] {m : Measure X} [MeasurableConstSMul H X]
  [SMulInvariantMeasure H X m]

theorem exists_unit (fin : ∀ x : A ⧸ J, (MulAction.orbit J x).Finite) (one : f 1 = 1)
    (eigen : ∀ x, conv (cosetSum J x) f = (cosetSum J x f * f ·))
    (bound : ∀ ℓ (c : ℝ≥0), IsHecke J ℓ → NormLe J π m ℓ c → ‖ℓ f‖ ≤ c) (S : Finset A) (ε : ℝ≥0∞) (pos : 0 < ε) :
    ∃ ψ : X → ℂ, Measurable ψ ∧ eLpNorm ψ 2 m = 1 ∧ (∀ k ∈ J, ∀ ω, ψ (π k • ω) = ψ ω) ∧
      ∀ x ∈ S, eLpNorm (fun ω => cosetSum J x (fun y => ψ (π y⁻¹ • ω)) - cosetSum J x f * ψ ω) 2 m < ε := by
  obtain ⟨δ, pos, lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 pos
  obtain ⟨φ, p, l, near⟩ := exists_approx fin one eigen bound S (pow_pos (show (0 : ℝ) < δ from mod_cast pos) 2)
  have ne : eLpNorm φ 2 m ≠ 0 := fun e => near.not_ge (.trans (by simp [e]) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  obtain ⟨c, e⟩ : ∃ c : ℂ, ‖c‖ₑ = (eLpNorm φ 2 m)⁻¹ :=
    ⟨(eLpNorm φ 2 m)⁻¹.toReal, by rw [← ofReal_norm, Complex.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (by simpa)]⟩
  refine ⟨c • φ, p.1.const_smul c, by rw [eLpNorm_const_smul, e, ENNReal.inv_mul_cancel ne l.eLpNorm_ne_top],
    fun k h ω => congrArg (c * ·) (p.2 k h ω), fun x q => ?_⟩
  have k := (isHecke_cosetSum fin x).sub (IsHecke.one.mul (cosetSum J x f))
  have : (fun ω => cosetSum J x (fun y => (c • φ) (π y⁻¹ • ω)) - cosetSum J x f * (c • φ) ω) =
      c • act π (fun F => cosetSum J x F - cosetSum J x f * F 1) φ := by
    ext ω
    simp only [act, Pi.smul_apply, smul_eq_mul, (isHecke_cosetSum fin x).1.map_mul, inv_one, map_one, one_smul]
    ring
  rw [this, eLpNorm_const_smul, e, ← ENNReal.div_eq_inv_mul]
  refine ENNReal.div_lt_of_lt_mul (((ENNReal.toReal_lt_toReal (k.1.memLp (π := π) l).eLpNorm_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top l.eLpNorm_ne_top)).1 ?_).trans_le (mul_le_mul' lt.le le_rfl))
  rw [← mul_pow] at near
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (near.trans_le' (le_trans (by rfl) (Finset.single_le_sum (fun _ _ => sq_nonneg _) q)))

theorem norm_le_of_counts {s z : ℂ} {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 < a) (hb : 0 < b) (one : ‖z‖ = 1)
    (h : ‖s‖ ^ 2 * a ^ 2 ≤ c ^ 2 * (a * b) ^ 2) : ‖z / (b : ℝ) * s‖ ≤ c := by
  have : ‖s‖ * a ≤ c * b * a := le_of_sq_le_sq (by nlinarith) (by positivity)
  rw [norm_mul, norm_div, one, Complex.norm_of_nonneg hb.le, one_div, inv_mul_le_iff₀ hb, mul_comm]
  exact le_of_mul_le_mul_right this ha

end SectionsAndComplements.Close.SplitReductiveGroups
