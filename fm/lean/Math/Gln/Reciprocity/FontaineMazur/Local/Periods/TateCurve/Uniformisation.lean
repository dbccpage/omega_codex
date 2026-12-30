import Gln.Reciprocity.FontaineMazur.ClassicalTheorems.EllipticCurves
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.EllipticCurves.TateCurve.WeierstrassEquation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.EllipticCurves.TateCurve.XCoordinateInverse
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Parts.TateCurvePoint
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.EllipticCurves.TateCurve.XCoordinatePeriodicPowers
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.EllipticCurves.TateCurve.YCoordinatePeriodicPowers
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.EllipticCurves.TateCurve.NormDiscriminant
import Gln.Reciprocity.FontaineMazur.Local.Periods.TateCurve.Basis

noncomputable section

open TateCurve WeierstrassCurve WeierstrassCurve.Affine Topology
open scoped Classical

namespace FontaineMazurTheory.Local.Periods.Tate

section Complete

variable {K : Type} [NontriviallyNormedField K] {q u v w : K}

theorem map_mul_of_annulus {M : Type} [AddCommGroup M] {f : K → M} (q0 : q ≠ 0) (q1 : ‖q‖ < 1)
    (periodic : ∀ (n : ℤ) u, f (q ^ n * u) = f u) (inv : ∀ u ≠ 0, f u⁻¹ = -f u)
    (add : ∀ v w, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → ‖q‖ < ‖v * w‖ → f (v * w) = f v + f w) (v0 : v ≠ 0) (w0 : w ≠ 0) :
    f (v * w) = f v + f w := by
  have normal {u : K} (h : u ≠ 0) : ∃ (n : ℤ) (u' : K), u = q ^ n * u' ∧ ‖q‖ < ‖u'‖ ∧ ‖u'‖ ≤ 1 := by
    have pos := norm_pos_iff.2 q0
    obtain ⟨n, lo, hi⟩ := exists_mem_Ioc_zpow (norm_pos_iff.2 h) ((one_lt_inv₀ pos).2 q1)
    rw [inv_zpow'] at lo hi
    refine ⟨-(n + 1), u / q ^ (-(n + 1)), (mul_div_cancel₀ _ (zpow_ne_zero _ q0)).symm, ?_⟩
    rw [norm_div, norm_zpow, lt_div_iff₀' (by positivity), div_le_one (by positivity), ← zpow_add_one₀ pos.ne']
    exact ⟨by convert lo using 2; ring, hi⟩
  obtain ⟨m, v, rfl, v1, v2⟩ := normal v0
  obtain ⟨n, w, rfl, w1, w2⟩ := normal w0
  replace v0 := right_ne_zero_of_mul v0
  replace w0 := right_ne_zero_of_mul w0
  rw [mul_mul_mul_comm, mul_assoc]
  simp only [periodic]
  have one u : f (q * u) = f u := by simpa using periodic 1 u
  have div {u} (h : u ≠ 0) : f (q / u) = -f u := by rw [div_eq_mul_inv, one, inv u h]
  have le {u : K} (h : ‖q‖ ≤ ‖u‖) : ‖q / u‖ ≤ 1 := norm_div q u ▸ div_le_one_of_le₀ h (norm_nonneg _)
  have vw := mul_ne_zero v0 w0
  obtain h | h | h := lt_trichotomy ‖q‖ ‖v * w‖
  · exact add v w v2 w2 h
  · have := add _ v (le h.le) v2 (by rwa [norm_mul, norm_div, ← h, div_self (norm_ne_zero_iff.2 q0), one_mul])
    rw [show q / (v * w) * v = q / w by field_simp, div w0, div vw] at this
    linear_combination (norm := module) this
  · have := add _ _ (le v1.le) (le w1.le)
    rw [div_mul_div_comm, mul_div_assoc, one, div v0, div w0, div vw, norm_mul, norm_div] at this
    linear_combination (norm := module)
      -this (lt_mul_of_one_lt_right (norm_pos_iff.2 q0) ((one_lt_div (norm_pos_iff.2 vw)).2 h))

variable (q u) in
def IsOff : Prop := ∀ n : ℤ, q ^ n * u ≠ 1

theorem not_isOff (q0 : q ≠ 0) : ¬IsOff q u ↔ ∃ m : ℤ, u = q ^ m := by
  simp only [IsOff, not_forall, not_not]
  exact ⟨fun ⟨n, h⟩ => ⟨-n, by rw [zpow_neg, eq_inv_of_mul_eq_one_right h]⟩,
    fun ⟨m, h⟩ => ⟨-m, by rw [h, zpow_neg_mul_zpow_self _ q0]⟩⟩

theorem isOff_of_norm (q0 : q ≠ 0) (lo : ‖q‖ < ‖u‖) (hi : ‖u‖ ≤ 1) (ne : u ≠ 1) : IsOff q u := by
  by_contra h
  obtain ⟨m, rfl⟩ := (not_isOff q0).1 h
  have anti := zpow_right_strictAnti₀ (norm_pos_iff.2 q0) (lo.trans_le hi)
  have : m < 1 := anti.lt_iff_gt.1 (by simpa using lo)
  have : 0 ≤ m := anti.le_iff_ge.1 (by simpa using hi)
  exact ne (by rw [show m = 0 by omega, zpow_zero])

variable (q) in
def AddsOnAnnulus : Prop := ∀ v w : K, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → ‖q‖ < ‖v * w‖ → v ≠ 1 → w ≠ 1 → v * w ≠ 1 → ∀ h₁ h₂ h₃,
  (.some (pointX q (v * w)) (pointY q (v * w)) h₁ : (curve q).toAffine.Point) =
    .some (pointX q v) (pointY q v) h₂ + .some (pointX q w) (pointY q w) h₃

theorem AddsOnAnnulus.exists_hom [IsUltrametricDist K] [CompleteSpace K] [CharZero K] (adds : AddsOnAnnulus q)
    (q0 : q ≠ 0) (q1 : ‖q‖ < 1) {V : Affine K} (hV : V = curve q) :
    ∃ f : K → V.Point, (∀ u ≠ 0, ∀ v ≠ 0, f (u * v) = f u + f v) ∧ (∀ u, ¬IsOff q u → f u = 0) ∧
      ∀ u ≠ 0, IsOff q u → ∃ h, f u = .some (pointX q u) (pointY q u) h := by
  subst hV
  have ns {u} (h : u ≠ 0 ∧ IsOff q u) : (curve q).toAffine.Nonsingular (pointX q u) (pointY q u) := by
    rw [← equation_iff_nonsingular_of_Δ_ne_zero (nnnorm_ne_zero_iff.1 ((nnnorm_Delta q0 q1).trans_ne (by simpa))),
      equation_iff]
    simpa [curve] using equation_pointX_pointY q0 q1 h.1 h.2
  let f u : (curve q).toAffine.Point := if h : u ≠ 0 ∧ IsOff q u then .some _ _ (ns h) else 0
  have zero u (h : ¬IsOff q u) : f u = 0 := dif_neg fun k => h k.2
  have some {u} (u0 : u ≠ 0) (h : IsOff q u) : f u = .some _ _ (ns ⟨u0, h⟩) := dif_pos ⟨u0, h⟩
  have one : f 1 = 0 := zero _ fun h => h 0 (by simp)
  have offInv {u} (h : IsOff q u) : IsOff q u⁻¹ := fun n e => h (-n) (inv_injective (by simpa [mul_comm] using e))
  have inv u (u0 : u ≠ 0) : f u⁻¹ = -f u := by
    by_cases h : IsOff q u
    · rw [some u0 h, some (inv_ne_zero u0) (offInv h), Point.neg_some]
      congr 1
      · exact pointX_inv q0 u0 h
      · simp [pointY_inv q0 q1 u0 h, curve]
    · rw [zero u h, zero _ fun k => h (inv_inv u ▸ offInv k), neg_zero]
  refine ⟨f, fun u u0 v v0 => map_mul_of_annulus q0 q1 (fun n u => ?_) inv (fun v w hv hw lt => ?_) u0 v0, zero,
    fun u u0 h => ⟨_, some u0 h⟩⟩
  · have : IsOff q (q ^ n * u) ↔ IsOff q u := (Equiv.addRight n).forall_congr (by simp [zpow_add₀ q0, mul_assoc])
    simp only [f, this, pointX_zpow_mul q0, pointY_zpow_mul q0, mul_ne_zero_iff_left (zpow_ne_zero n q0)]
  · have vw : v * w ≠ 0 := norm_pos_iff.1 ((norm_nonneg q).trans_lt lt)
    obtain ⟨v0, w0⟩ := mul_ne_zero_iff.1 vw
    by_cases v1 : v = 1; · rw [v1, one_mul, one, zero_add]
    by_cases w1 : w = 1; · rw [w1, mul_one, one, add_zero]
    by_cases e : v * w = 1; · rw [e, one, eq_inv_of_mul_eq_one_right e, inv v v0, add_neg_cancel]
    have le : ‖v * w‖ ≤ ‖v‖ := by grw [norm_mul, hw, mul_one]
    rw [some vw (isOff_of_norm q0 lt (le.trans hv) e), some v0 (isOff_of_norm q0 (lt.trans_le le) hv v1),
      some w0 (isOff_of_norm q0 (lt.trans_le (by grw [norm_mul, hv, one_mul])) hw w1)]
    exact adds v w hv hw lt v1 w1 e ..

theorem map_series {K' : Type} [NontriviallyNormedField K'] (j : K →+* K') (h : IsClosedEmbedding j) (q u : K) :
    (curve q).map j = curve (j q) ∧ j (pointX q u) = pointX (j q) (j u) ∧ j (pointY q u) = pointY (j q) (j u) := by
  have sum {ι : Type} (f : ι → K) : j (∑' i, f i) = ∑' i, j (f i) := h.map_tsum f
  simp [curve, WeierstrassCurve.map, TateCurve.a₄, TateCurve.a₆, pointX, pointY, s₁, coeffSum, term, xTerm, yTerm, tateXTerm, yfun,
    sum, map_ofNat]

end Complete

variable {p : ℕ} [Fact p.Prime] {a : ℚ_[p]}

theorem exists_coordinates {F : Type} [NormedField F] [NormedAlgebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F] (a : ℚ_[p]) (u : F) :
    ∃ x y : F, ∀ j : F →ₐ[ℚ_[p]] ℂ_[p], j x = pointX (algebraMap _ _ a) (j u) ∧ j y = pointY (algebraMap _ _ a) (j u) := by
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm ℚ_[p]
  let _ : NontriviallyNormedField F := ⟨⟨algebraMap _ _ c, by simpa⟩⟩
  refine ⟨pointX (algebraMap _ _ a) u, pointY (algebraMap _ _ a) u, fun j => ?_⟩
  rw [← j.commutes]
  exact (map_series j.toRingHom (j.toLinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.2 j.injective)) _ u).2

open IntermediateField in
theorem AddsOnAnnulus.exists_algebraic (adds : AddsOnAnnulus (algebraMap _ ℂ_[p] a)) (a0 : a ≠ 0) (a1 : ‖a‖ < 1) :
    ∃ φ : PadicAlgCl p → Affine.Point ((curve a).toAffine.baseChange (PadicAlgCl p)),
      (∀ u ≠ 0, ∀ v ≠ 0, φ (u * v) = φ u + φ v) ∧ (∀ u ≠ 0, φ u = 0 ↔ ∃ m : ℤ, u = algebraMap _ _ a ^ m) ∧
      ∀ g : Gal(PadicAlgCl p/ℚ_[p]), ∀ u ≠ 0, Point.map g.toAlgHom (φ u) = φ (g u) := by
  obtain ⟨f, mul, zero, some⟩ := adds.exists_hom (V := (curve a).toAffine.baseChange ℂ_[p]) ((_root_.map_ne_zero _).2 a0)
    (by rwa [norm_algebraMap']) (map_series _ (algebraMap_isometry ℚ_[p] ℂ_[p]).isClosedEmbedding a 1).1
  have ι : PadicAlgCl p →ₐ[ℚ_[p]] ℂ_[p] := IsScalarTower.toAlgHom ..
  have off (j : PadicAlgCl p →ₐ[ℚ_[p]] ℂ_[p]) u : IsOff (algebraMap _ _ a) (j u) ↔ IsOff (algebraMap _ _ a) u :=
    forall_congr' fun n => by rw [← j.commutes, ← map_zpow₀, ← map_mul, map_ne_one_iff j j.injective]
  have each (u : PadicAlgCl p) (u0 : u ≠ 0) : ∃ P : Affine.Point ((curve a).toAffine.baseChange (PadicAlgCl p)),
      (P = 0 ↔ ¬IsOff (algebraMap _ _ a) u) ∧ ∀ j : PadicAlgCl p →ₐ[ℚ_[p]] ℂ_[p], Point.map j P = f (j u) := by
    by_cases h : IsOff (algebraMap _ _ a) u
    swap; exact ⟨0, iff_of_true rfl h, fun j => (zero _ (by rwa [off])).symm⟩
    have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) u)
    obtain ⟨x, y, e⟩ := exists_coordinates a (AdjoinSimple.gen ℚ_[p] u)
    replace e (j : PadicAlgCl p →ₐ[ℚ_[p]] ℂ_[p]) : j x = pointX _ (j u) ∧ j y = pointY _ (j u) := e (j.comp (val _))
    choose ns eq using fun j : PadicAlgCl p →ₐ[ℚ_[p]] ℂ_[p] => some (j u) ((_root_.map_ne_zero j).2 u0) ((off j u).2 h)
    refine ⟨.some x y (((curve a).toAffine.baseChange_nonsingular (f := ι) ι.injective ..).1
      (by simpa only [e] using ns ι)), by simpa, fun j => ?_⟩
    simp only [eq, Point.map_some, e]
  choose! φ ker hφ using each
  refine ⟨φ, fun u u0 v v0 => Point.map_injective ι ?_, fun u u0 => (ker u u0).trans (not_isOff (by simpa)),
    fun g u u0 => Point.map_injective ι ?_⟩
  · rw [map_add, hφ u u0, hφ v v0, hφ _ (mul_ne_zero u0 v0), map_mul, mul _ (by simpa) _ (by simpa)]
  · rw [Point.map_map, hφ u u0, hφ _ (by simpa)]; rfl

variable (p) in
theorem exists_points_equiv (W : WeierstrassCurve ℤ) :
    ∃ ψ : Affine.Point ((W.map (Int.castRingHom ℚ_[p])).toAffine.baseChange (PadicAlgCl p)) ≃+ Inputs.Points W (PadicAlgCl p),
      ∀ (g : Gal(PadicAlgCl p/ℚ_[p])) P, Inputs.mapPoints W (g : PadicAlgCl p →+* PadicAlgCl p) (ψ P) = ψ (Point.map g.toAlgHom P) := by
  have cast (V V' : Affine (PadicAlgCl p)) (e : V = V') :
      ∃ ψ : V.Point ≃+ V'.Point, ∀ x y h, ψ (.some x y h) = .some x y (e ▸ h) := by
    subst e; exact ⟨.refl _, fun _ _ _ => rfl⟩
  obtain ⟨ψ, hψ⟩ := cast ((W.map (Int.castRingHom ℚ_[p])).toAffine.baseChange _)
    ((W.map (Int.castRingHom ℚ)).toAffine.baseChange _)
    (congrArg W.map (RingHom.ext_int ((algebraMap ℚ_[p] _).comp (Int.castRingHom _)) ((algebraMap ℚ _).comp (Int.castRingHom _))))
  refine ⟨ψ, fun g P => ?_⟩
  obtain _ | ⟨x, y, h⟩ := P
  · simp only [← Point.zero_def, _root_.map_zero]
  · rw [Point.map_some, hψ, hψ]; rfl

theorem map_ne_neg (a1 : ‖a‖ < 1) {W : WeierstrassCurve ℤ} (split : IsSquare (-(W.c₄ * W.c₆) : ℚ_[p]))
    {C : VariableChange (PadicAlgCl p)}
    (hC : C • (W.map (Int.castRingHom ℚ_[p])).map (algebraMap _ (PadicAlgCl p)) = (curve a).map (algebraMap _ _))
    (g : Gal(PadicAlgCl p/ℚ_[p])) : C.map g.toAlgHom.toRingHom ≠ ⟨-1, 0, -1, 0⟩ * C := by
  obtain ⟨x, ex, hx⟩ : ∃ x : ℤ_[p], x = TateCurve.a₄ a ∧ ‖x‖ < 1 :=
    have : ‖TateCurve.a₄ a‖ < 1 := lt_of_le_of_lt (nnnorm_a₄_le (q := a) a1) a1
    ⟨⟨_, this.le⟩, rfl, this⟩
  obtain ⟨y, ey, hy⟩ : ∃ y : ℤ_[p], y = TateCurve.a₆ a ∧ ‖y‖ < 1 :=
    have : ‖TateCurve.a₆ a‖ < 1 := lt_of_le_of_lt (nnnorm_a₆_le (q := a) a1) a1
    ⟨⟨_, this.le⟩, rfl, this⟩
  obtain ⟨z, hz, ez⟩ : ∃ z : ℤ_[p], ‖z‖ < 1 ∧ 1 + 4 * (z : ℚ_[p]) = -((curve a).c₄ * (curve a).c₆) :=
    ⟨((864 : ℕ) * x - (30 : ℕ)) * x + ((216 : ℕ) - (10368 : ℕ) * x) * y,
      PadicInt.norm_lt_one_add (PadicInt.norm_lt_one_mul hx) (PadicInt.norm_lt_one_mul hy), by
      simp only [PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_sub, PadicInt.coe_natCast, ex, ey, c₄, c₆, b₂, b₄, b₆, curve]
      ring⟩
  obtain ⟨t, ht⟩ := isSquare_one_add (x := (z : ℚ_[p])) hz
  obtain ⟨r, hr⟩ := split
  have t0 : t ≠ 0 := by
    rintro rfl
    have : ‖(4 * z : ℚ_[p])‖ < 1 := PadicInt.norm_lt_one_mul (z1 := 4) hz
    simp [show (4 * z : ℚ_[p]) = -1 by linear_combination ht] at this
  have e : (algebraMap _ (PadicAlgCl p) t) ^ 2 = ((C.u : PadicAlgCl p)⁻¹ ^ 5 * algebraMap _ _ r) ^ 2 := by
    rw [mul_pow, ← map_pow, ← map_pow, sq t, sq r, ← ht, ← hr, ez, _root_.map_neg, map_mul, ← map_c₄, ← map_c₆, ← hC,
      variableChange_c₄, variableChange_c₆]
    simp only [map_c₄, map_c₆, eq_intCast, _root_.map_neg, map_mul, Units.val_inv_eq_inv_val]
    ring
  intro h
  have neg : g C.u = -C.u := by simpa [VariableChange.mul_def] using congrArg (fun C => (C.u : PadicAlgCl p)) h
  refine (_root_.map_ne_zero (algebraMap _ (PadicAlgCl p))).2 t0 ?_
  obtain e | e := sq_eq_sq_iff_eq_or_eq_neg.1 e
  all_goals
    have e' := congrArg g e
    simp only [_root_.map_neg, map_mul, map_pow, map_inv₀, neg, g.commutes, inv_neg] at e'
    linear_combination (e + e') / 2

theorem AddsOnAnnulus.uniformisation (adds : AddsOnAnnulus (algebraMap _ ℂ_[p] a)) (a0 : a ≠ 0) (a1 : ‖a‖ < 1)
    {W : WeierstrassCurve ℤ}
    (θ : Affine.Point ((W.map (Int.castRingHom ℚ_[p])).toAffine.baseChange (PadicAlgCl p)) ≃+
      Affine.Point ((curve a).toAffine.baseChange (PadicAlgCl p)))
    (hθ : ∀ g : Gal(PadicAlgCl p/ℚ_[p]), ∀ P, θ (Point.map g.toAlgHom P) = Point.map g.toAlgHom (θ P)) :
    ∃ φ : PadicAlgCl p → Inputs.Points W (PadicAlgCl p), a ≠ 0 ∧ ‖a‖ < 1 ∧
      (∀ u ≠ 0, ∀ v ≠ 0, φ (u * v) = φ u + φ v) ∧ (∀ u ≠ 0, φ u = 0 ↔ ∃ m : ℤ, u = algebraMap _ _ a ^ m) ∧
      ∀ g : Gal(PadicAlgCl p/ℚ_[p]), ∀ u ≠ 0, Inputs.mapPoints W (g : PadicAlgCl p →+* PadicAlgCl p) (φ u) = φ (g u) := by
  obtain ⟨φ, mul, ker, equiv⟩ := adds.exists_algebraic a0 a1
  obtain ⟨ψ, hψ⟩ := exists_points_equiv p W
  refine ⟨fun u => ψ (θ.symm (φ u)), a0, a1, fun u u0 v v0 => by simp [mul u u0 v v0], by simpa using ker,
    fun g u u0 => (hψ ..).trans (congrArg ψ (θ.eq_symm_apply.2 ?_))⟩
  rw [hθ g, θ.apply_symm_apply, equiv g u u0]

end FontaineMazurTheory.Local.Periods.Tate
