import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.GlobalEquation.GlobalTestFunction

noncomputable section

namespace SteinbergRankThree.Analysis.Standard.Whole

open NumberField GaussianFoundations.Ideles Filter Topology ComplexConjugate
open MeasureTheory hiding integral
open Euler hiding part coords_part
open Statement (Eigenform)
open Automorphic.Tate (psi)

variable [Datum] (f : Eigenform E D) (χ : Global)

def form : AdelicAlgebraˣ → ℂ := f.φ

def centre : Idele E →* AdelicAlgebraˣ := Units.map (algebraMap (Adele E) AdelicAlgebra).toMonoidHom

theorem centre_comm (a g) : g * centre a = centre a * g := Units.ext (Algebra.commutes ..).symm
theorem val_centre_mul (a g) : (centre a * g).1 = a.1 • g.1 := (Algebra.smul_def ..).symm
theorem form_centre (a g) : form f (centre a * g) = f.ω a * form f g := f.central a g
theorem size_centre (a) : size (centre a) = inorm a ^ 3 := (congrArg inorm (Units.ext (reducedNorm_algebraMap₄ _))).trans (map_pow ..)

theorem part_of_pieces {P k p} (h : pieces P k = 1) (m : p ∈ P) : part p k = 1 := congrArg Units.val (congrFun h ⟨p, m⟩)

theorem mul_glue {P} (g k) (h : pieces P k = 1) : k * glue P g = glue P g * k := Units.ext <| by
  apply ext_parts P <;> intro p <;> rw [Units.val_mul, Units.val_mul, map_mul, map_mul]
  · rw [part_of_pieces h p.2, one_mul, mul_one]
  · intro m; rw [part_glue_out m, one_mul, mul_one]

theorem exists_core_integral : ∃ c ≠ (0 : ℂ), ∀ H : AdelicAlgebraˣ → ℂ, (∀ g, ∀ k ∈ far f, H (g * k) = H g) →
    ∫ g in core f, H g = (∫ g, H (glue (placesWithInfinite f.S) g)) * c := by
  obtain ⟨ν, _, s⟩ := exists_mul_split volume (.pi fun _ => volume) (pieces (placesWithInfinite f.S)) (glue _) continuous_pieces continuous_glue pieces_glue mul_glue
  let U : Set (pieces (placesWithInfinite f.S)).ker := Subtype.val ⁻¹' core f
  have o : IsOpen U := (isOpen_core f).preimage continuous_subtype_val
  have c : IsCompact U := Subtype.isCompact_iff.2 (by convert isCompact_far f; ext; simp [U, far])
  refine ⟨ν.real U, by exact_mod_cast (ENNReal.toReal_pos (o.measure_ne_zero ν ⟨1, (core f).one_mem⟩) c.measure_ne_top).ne', fun H h => ?_⟩
  rw [← integral_indicator (isOpen_core f).measurableSet, s _ (fun g => H (glue _ g)) (U.indicator fun _ => 1),
    integral_indicator_const _ o.measurableSet, Complex.real_smul, mul_one]; rfl
  intro g k
  by_cases m : k ∈ U
  · rw [Set.indicator_of_mem m, Set.indicator_of_mem ((core f).mul_mem (glue_mem f g) m), h _ _ ⟨m, k.2⟩, mul_one]
  · rw [Set.indicator_of_notMem m, Set.indicator_of_notMem (mt ((core f).mul_mem_cancel_left (glue_mem f g)).1 m), mul_zero]

def farVolume : ℂ := (exists_core_integral f).choose

variable (x : AdelicAlgebraˣ) (y : ∀ p : placesWithInfinite f.S, (loc p).G)

def twistedTranslate₂ (g : AdelicAlgebraˣ) : ℂ := form f (x * g * glue _ y) * χ (det g)

def near (u : ∀ p : placesWithInfinite f.S, (loc p).G → ℂ) : ℂ := ∫ g, (∏ p, u p (g p)) * form f (x * glue _ g * glue _ y)

theorem outside_inv (g) (h : g ∈ core f) : outside f χ g⁻¹.1 = conj (outside f χ g) := by
  rw [← Complex.inv_eq_conj (norm_outside χ h)]
  exact eq_inv_of_mul_eq_one_right (by rw [← outside_core_mul h, Units.mul_inv, outside_one])

theorem integral_core (u : ∀ p : placesWithInfinite f.S, (loc p).G → ℂ) (s : ℂ) :
    ∫ g in core f, (∏ p, u p (pieces _ g p)) * conj (outside f χ (g : AdelicAlgebraˣ)) * twistedTranslate₂ f χ x y g * (size g : ℂ) ^ s =
      near f x y (fun p g => u p g * weight ((loc p).comp χ) s g) * farVolume f := by
  rw [(exists_core_integral f).choose_spec.2]
  · refine congrArg (· * _) (congrArg _ (funext fun g => ?_))
    rw [pieces_glue, outside_congr f χ (y := 1) fun v h => by rw [mat_glue _ h, map_one], outside_one, map_one, Finset.prod_mul_distrib,
      prod_weight, twistedTranslate₂]; ring
  intro g k h
  have e : form f (x * (g * k) * glue _ y) = form f (x * g * glue _ y) := by
    rw [← mul_assoc, mul_assoc, mul_glue _ _ h.2, ← mul_assoc]; exact form_far h _
  have n := Complex.mul_conj' (χ (det k : Idele E))
  rw [Circle.norm_coe] at n
  rw [map_mul, h.2, mul_one, map_mul size, size_far h, mul_one, Units.val_mul, outside_mul_core h.1, outside_far χ h, map_mul, twistedTranslate₂, twistedTranslate₂, e, map_mul det,
    QuotientGroup.mk_mul, map_mul, Circle.coe_mul]
  push_cast at n; grind

variable [HasTheta] {f}

theorem integrable_twistedTranslate {Φ} (r : IsRapid Φ) {s : ℂ} (l : 5 < s.re) {j : AdelicAlgebraˣ → AdelicAlgebraˣ} (c : Continuous j) :
    Integrable fun g : AdelicAlgebraˣ => Φ g * twistedTranslate₂ f χ x y (j g) * (size g : ℂ) ^ (s + 1) := by
  obtain ⟨C, b⟩ : ∃ C, ∀ g, ‖form f g‖ ≤ C := HasTheta.bounded f
  have : Continuous Φ := by simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using r.continuous.comp Alg.coords.continuous
  have w : Continuous (twistedTranslate₂ f χ x y) := (Continuous.comp (g := form f) f.continuous (by fun_prop)).mul
    (continuous_subtype_val.comp (χ.continuous.comp (QuotientGroup.continuous_mk.comp continuous_det)))
  refine ((HasTheta.integrable r (σ := s.re + 1) (by linarith)).mul_const C).mono' (Continuous.aestronglyMeasurable (.mul (by fun_prop)
    (Continuous.cpow (by fun_prop) continuous_const fun g => Complex.ofReal_mem_slitPlane.2 (size_pos g)))) (.of_forall fun g => ?_)
  rw [twistedTranslate₂, norm_mul, norm_mul, norm_mul, Circle.norm_coe, mul_one, Complex.norm_cpow_eq_rpow_re_of_pos (size_pos g), mul_right_comm]
  exact mul_le_mul_of_nonneg_left (b _) (by have := size_pos g; positivity)

variable [HasEuler] {Φ : ∀ p : placesWithInfinite f.S, Alg (loc p).K → ℂ} {s : ℂ}

theorem zeta_direct (t : ∀ p : placesWithInfinite f.S, (loc p).IsTest (Φ p)) (l : 5 < s.re) : zeta (test f χ Φ) (twistedTranslate₂ f χ x y) s =
    product f χ s * (near f x y (fun p => direct ((loc p).comp χ) s (Φ p)) * farVolume f) :=
  (HasEuler.direct χ x _ l (inside_tensor f Φ) (fun _ h => mat_glue _ h y) (integrable_twistedTranslate χ x y (isBruhat_test χ t).rapid l continuous_id)).trans
    (congrArg _ (integral_core f χ x y (fun p g => Φ p g) _))

variable (f) in
theorem zeta_dual : ∃ c, ∀ x y Φ (s : ℂ), (∀ p : placesWithInfinite f.S, (loc p).IsTest (Φ p)) → 5 < s.re →
    zeta (transform psi (test f χ Φ)) (fun g => twistedTranslate₂ f χ x y g⁻¹) s = c * (size (centre (diff f.S * period f χ)⁻¹) : ℂ) ^ (s + 1) *
      (conj (product f χ (conj s)) * (near f x y (fun p => dual (loc p).e ((loc p).comp χ) (1 - s) (Φ p)) * farVolume f)) := by
  obtain ⟨c, e⟩ := transform_test f χ
  have o (p) (h : p ∈ placesWithInfinite f.S) : val p (diff f.S * period f χ)⁻¹.1 = 1 := by
    rw [map_units_inv, Units.val_mul, map_mul, val_diff h, val_period f χ h, mul_one, inv_one]
  generalize diff f.S * period f χ = a at e o
  refine ⟨c * f.ω a * χ (det (centre a)), fun x y Φ s t l => ?_⟩
  have i := (integrable_twistedTranslate χ x y (HasTheta.rapid (isBruhat_test χ t)) l continuous_inv).comp_mul_left (centre a⁻¹)
  rw [zeta, ← integral_mul_left_eq_self _ (centre a⁻¹)]
  set Ψ := fun p : placesWithInfinite f.S => transform (loc p).e (Φ p)
  have k (g) : transform psi (test f χ Φ) (centre a⁻¹ * g : AdelicAlgebraˣ) * twistedTranslate₂ f χ x y (centre a⁻¹ * g)⁻¹ * (size (centre a⁻¹ * g) : ℂ) ^ (s + 1) =
      c * f.ω a * χ (det (centre a)) * (size (centre a⁻¹) : ℂ) ^ (s + 1) * (tensor Ψ g * outside f χ g * twistedTranslate₂ f χ x y g⁻¹ * (size g : ℂ) ^ (s + 1)) := by
    rw [e, val_centre_mul, smul_smul, Units.mul_inv, one_smul, tensor_congr (y := g) fun p h => by rw [part_smul, o p h, one_smul], map_mul size,
      Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (size_pos _).le (size_pos _).le, mul_inv_rev, ← map_inv centre, inv_inv, twistedTranslate₂, twistedTranslate₂,
      ← mul_assoc x, centre_comm, mul_assoc (centre a), form_centre, map_mul det, QuotientGroup.mk_mul, map_mul, Circle.coe_mul]
    ring
  simp only [k] at i ⊢
  rw [integral_const_mul]
  refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun n => ?_)
  refine (HasEuler.dual χ x _ l (inside_tensor f Ψ) (fun _ h => mat_glue _ h y) ((integrable_const_mul_iff (Ne.isUnit n) _).1 i)).trans (congrArg _ ?_)
  refine Eq.trans ?_ (integral_core f χ x y (fun p g => Ψ p g⁻¹.1) _)
  rw [← integral_indicator (isOpen_core f).measurableSet, ← integral_indicator (isOpen_core f).measurableSet, ← integral_inv_eq_self]
  refine congrArg _ (funext fun g => ?_)
  by_cases m : g ∈ core f
  swap; · rw [Set.indicator_of_notMem m, Set.indicator_of_notMem (mt (core f).inv_mem_iff.1 m)]
  rw [Set.indicator_of_mem m, Set.indicator_of_mem ((core f).inv_mem m), inv_inv, outside_inv f χ g m, map_inv size, Complex.ofReal_inv,
    Complex.inv_cpow_ofReal_nonneg (size_pos g).le, ← Complex.cpow_neg, show -(s + 1) = 1 - s - 2 by ring]
  rfl

end SteinbergRankThree.Analysis.Standard.Whole
