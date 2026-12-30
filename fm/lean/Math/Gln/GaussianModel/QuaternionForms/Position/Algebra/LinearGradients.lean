import Gln.GaussianModel.QuaternionForms.Position.Charts

noncomputable section
namespace QuaternionForms.Position
open Set Function Filter Topology MeasureTheory Walls Quaternion
open scoped ENNReal
set_option linter.unusedSectionVars false

theorem mem_of_functionals {M : Submodule ℝ ℍ} {q : ℍ} (h : ∀ Λ : ℍ →L[ℝ] ℝ, (∀ c ∈ M, Λ c = 0) → Λ q = 0) : q ∈ M :=
  M.orthogonal_orthogonal ▸ fun w m => h (innerSL ℝ w) ((M.mem_orthogonal' w).1 m)

section
variable {D C X : Type} [TopologicalSpace C] [MeasurableSpace C] [Layered C] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
  [SigmaCompactSpace X] {H : Set (X → ℝ≥0∞)} [Boxed H] {V : Set X} {Y : Cut H V} {G : Y.Gradient} {π : X → C} {φ f g : C → ℝ} {u w : C → ℍ} {K : Set ℝ}

theorem Covers.testOn (c : Covers G π) (a : Continuous φ) (k : IsCompact K) (s : Supp K φ) : TestOn (V.indicator fun x => φ (π x)) V := by
  have t : tsupport (V.indicator fun x => φ (π x)) ⊆ shell V π K :=
    closure_minimal (fun x n => (indicator_apply_ne_zero.1 n).imp_right fun n => by_contra fun z => n (s _ z)) (c.isCompact k).isClosed
  exact ⟨.of_continuous (continuous_of_tsupport fun x n => ((a.comp_continuousOn c.continuousOn).congr eqOn_indicator).continuousAt
    (Y.isRegion.isOpen.mem_nhds (t n).1)) ((c.isCompact k).of_isClosed_subset isClosed_closure t), fun _ n => (t n).1⟩

theorem Covers.form (c : Covers G π) (a : Continuous φ) (k : IsCompact K) (s : Supp K φ) (p : Has G π f u) (q : Has G π g w) :
    Integrable (fun a => φ a • Real.exp (-level a) • (star (u a) * w a)) (vol C) ∧
      Y.Ω (V.indicator fun x => φ (π x)) (fun x => f (π x)) (fun x => g (π x)) = ∫ a, φ a • Real.exp (-level a) • (star (u a) * w a) ∂vol C := by
  have i : Integrable (fun a => φ a • Real.exp (-level a) • (star (u a) * w a)) (vol C) := by
    have := p.2; have := q.2; exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (s.compact k).smul_right
  have t := c.testOn a k s
  rw [G.Ω_eq t (fun x n => p.smooth x (t.subset n)) fun x n => q.smooth x (t.subset n), ← c.integral i.1]
  refine ⟨i, integral_congr_ae ?_⟩
  filter_upwards [G.ae_mem, p.eq, q.eq] with x m p q
  simp only [indicator_of_mem m, p, q, herm_op_smul, op_smul_herm, herm_self_smul, mul_smul_comm, smul_mul_assoc, mul_one, Real.exp_neg]
  match_scalars; field_simp

theorem Has.mem [SecondCountableTopology C] (h : Has G π f u) (c : Covers G π) (s : ∀ i, Sm H V π fun a => part i (u a)) {M : Submodule ℝ ℍ} (m : ∀ φ f g, Y.Ω φ f g ∈ M) (a) : u a ∈ M := by
  refine mem_of_functionals fun Λ z => c.eq_zero (φ := fun a => Λ (u a)) ?_ univ_mem fun φ K p k t _ => ?_
  · have s (i) := (s i).mul (.const (Λ (unit i)))
    convert (((s 0).add (s 1)).add (s 2)).add (s 3) with a
    simpa [Fin.sum_univ_four] using congrArg Λ (sum_part (u a)).symm
  obtain ⟨i, e⟩ := c.form p.1 k t (c.rad contDiff_id) h
  simpa using (Λ.integral_comp_comm i).trans (e ▸ z _ (m ..))

variable [Calculus C] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Cylinder D C] [Solves D C] {o o' : C} {ray : C → S3}

theorem shape_conj {g} (h : RotatesRayTo o o' g) : shape D o' = (shape D o).conj g := by
  ext ⟨σ, q⟩
  obtain ⟨p, k⟩ := exists_at D o (σ • o)
  rw [Shape.mem_conj, mem_shape, mem_shape]
  refine ⟨fun m Y => ?_, fun m Y => by simpa [← h.hat] using h.smul m Y⟩
  have := (h.hat ..).trans ((m (act g⁻¹ Y)).trans (h.smul k _).symm)
  rw [← k Y]; simpa [hat_apply, ← act_mul] using this

theorem exists_hat_re (z : (shape D o).H = ⊥) (w : ℍ) : ∃ Y, ∀ q, hat o Y q = (q.1 * w).re := by
  let Λ (w : ℍ) : ℍ →L[ℝ] ℝ := part 0 ∘L (ContinuousLinearMap.mul ℝ ℍ) w
  have re : Continuous fun q : S3 => q.1.re := continuous_re.comp continuous_subtype_val
  have pos := (re.mul re).integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := haarOn ⊤) (x := 1) (.of_compactSpace _) (fun _ => mul_self_nonneg _) (by simp)
  obtain ⟨Y, near⟩ := exists_near (hat o) re (fun _ _ => eq_of_hat (D := D) (F := fun q => q.1.re) (by simp [z])) (half_pos pos)
  let u := ∫ q, hat o Y q • (q⁻¹).1 ∂haarOn ⊤
  have val (b : S3) : (b.1 * u).re = ∫ q, q.1.re * hat o Y (q * b) ∂haarOn ⊤ := by
    refine ((Λ b).integral_comp_comm (integrable_haarOn ((hat o Y).continuous.smul continuous_inv.subtype_val))).symm.trans ?_
    rw [← integral_mul_right_eq_self _ b]; congr with q
    simp [Λ, part_apply, ne_zero_of_mem_unit_sphere, GaussianFoundations.Lie.S3.inv_eq q, mul_comm]
  have ne : u ≠ 0 := fun e => by
    have d := dist_integral_le (integrable_haarOn (H := ⊤) (re.mul (hat o Y).continuous)) (integrable_haarOn (re.mul re)) fun q => by
      simp only [Pi.mul_apply, ← mul_sub, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ((sq_le_one_iff_abs_le_one _).1 (by nlinarith [GaussianFoundations.Lie.S3.sum_sq q]))).trans (near q).le
    have := val 1
    simp only [e, mul_zero, re_zero, mul_one] at this
    simp only [Pi.mul_apply, ← this, dist_zero_left, Real.norm_eq_abs] at d pos
    linarith [le_of_abs_le d]
  obtain ⟨W, f, m⟩ := (isOrbit_act Y).finite
  have := Module.Finite.iff_fg.2 f
  have : FiniteDimensional ℝ (W.comap (harm C).val.toLinearMap) :=
    .of_injective ((harm C).val.toLinearMap.restrict (q := W) fun _ => id) fun _ _ e => Subtype.ext (Subtype.ext (congrArg Subtype.val e :))
  obtain ⟨X, -, e⟩ := integral_mem_submodule ((W.comap (harm C).val.toLinearMap).map (hat o).toLinearMap).closed_of_finiteDimensional
    (f := fun q : S3 => q.1.re • hat o (act q Y)) (fun q => Submodule.smul_mem _ _ ⟨_, m q, rfl⟩) (haarOn ⊤)
  have c : Continuous fun q => hat o (act q Y) := ContinuousMap.continuous_of_continuous_uncurry _ <|
    ((hat o Y).continuous.comp continuous_mul).congr fun _ => by simp [uncurry, hat_apply, act_mul]
  have e (b) : hat o X b = (b.1 * u).re :=
    congr($e b).trans ((ContinuousMap.integral_apply (integrable_haarOn (re.smul c)) b).trans (by rw [val]; simp [hat_apply, act_mul]))
  obtain ⟨p, k⟩ := Spin.exists_polar (u⁻¹ * w)
  refine ⟨‖u⁻¹ * w‖ • act p X, fun q => ?_⟩
  rw [map_smul, ContinuousMap.smul_apply, hat_apply, ← act_mul, ← hat_apply, e]
  conv_rhs => rw [(inv_mul_eq_iff_eq_mul₀ ne).1 k]
  generalize ‖u⁻¹ * w‖ = t; simp; left; ring

theorem has_linear (c : Covers G π) (h : ∀ f : El C, Has G π f fun a => ⟨R f a, J 0 f a, J 1 f a, J 2 f a⟩) (z : (shape D o).H = ⊥) (r : ∀ a, RotatesRayTo o a (ray a))
    (w : ℍ) : Has G π (fun a => (place (level a) (ray a) * w).re) fun a => (-2⁻¹ : ℝ) • (place (level a) (ray a) * w) := by
  obtain ⟨Y, e⟩ := exists_hat_re z w
  have j (s a) : J s Y.1 a = 2⁻¹ * (Spin.e s * (ray a * w)).re := (r a (spinOp s Y)).symm.trans <| (hasDerivAt_hat Y o s _).unique <| by
    simpa [e, comp_def, part_apply, mul_assoc, -re_mul] using (part 0).hasFDerivAt.comp_hasDerivAt _ ((Spin.hasDerivAt_turn s 0).mul_const (ray a * w))
  convert (c.rad (α := fun τ => Real.exp (-τ / 2)) (by fun_prop)).mul (h Y) using 2 with a a
  · simp only [← r a Y, e, place, smul_mul_assoc, re_smul, smul_eq_mul]
  simp only [j, R_harm Y.2, ← r a Y, e, ((hasDerivAt_neg' _).div_const 2).exp.deriv, place, smul_mul_assoc, El.zero_apply]
  generalize (ray a).1 * w = q
  generalize k : (⟨_, _, _, _⟩ : ℍ) = n
  obtain rfl : n = (2⁻¹ : ℝ) • (q.re - q) := by rw [← k]; ext <;> simp <;> simp [Spin.e]
  ext <;> simp [-coe_mul, -coe_div] <;> ring

theorem integral_ray (z : (shape D o).H = ⊥) (r : ∀ a, RotatesRayTo o a (ray a)) {χ} (k : Cutoff χ) {F : S3 → ℍ} (c : Continuous F) :
    ∫ a, χ (level a) • F (ray a) ∂vol C = (∫ τ, χ τ) • ∫ q, F q ∂haarOn ⊤ := by
  have u (i) := continuous_ray (D := D) (F := fun q => part i (F q)) r (by simp [z]) (by fun_prop)
  have v : Continuous fun a => F (ray a) := by simpa only [sum_part] using continuous_finsetSum .univ fun i _ => (u i).fun_smul (continuous_const (y := unit i))
  rw [← sum_part (∫ a, _ ∂vol C), ← sum_part (_ • _)]
  refine Finset.sum_congr rfl fun i _ => congrArg (· • _) ?_
  rw [map_smul, ← (part i).integral_comp_comm (integrable_haarOn c), ← (part i).integral_comp_comm
    ((continuous_level_smul k.continuous fun _ _ => v.continuousAt).integrable_of_hasCompactSupport (hasCompactSupport_level k.compact).smul_right)]
  simp [integral_level_mul (u i) k, mean_ray (D := D) (F := fun q => part i (F q)) r (by simp [z]) (by fun_prop), integral_mul_const]

theorem eq_top_of_dependent {n : Fin 3 → ℝ} (ne : n ≠ 0) (h : ∀ Y ∈ harm C, ∑ s, n s • J s Y = 0) : (shape D o).H = ⊤ := by
  have z (Y : harm C) (s) : J s Y.1 = 0 := by
    ext a
    have p (s) := congr($(Calculus.nahmEquation s) Y.1 a)
    have q (s) := congr(J s $(h _ Y.2) a - $(h _ (J_harm Y.2 s)) a)
    have r := congr($(h _ Y.2) a)
    have : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 ≠ 0 := fun e => ne (dotProduct_self_eq_zero.1 (by simpa [dotProduct, Fin.sum_univ_three, sq] using e))
    simp [R_harm Y.2, R_harm (J_harm Y.2 _), Fin.sum_univ_three, Fin.forall_fin_succ] at p q r
    refine mul_left_cancel₀ this ?_
    fin_cases s <;> simp only [El.zero_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · linear_combination n 0 * r - n 2 * q.2.1 + n 1 * q.2.2 - (n 1 ^ 2 + n 2 ^ 2) * p.1 + n 0 * n 1 * p.2.1 + n 0 * n 2 * p.2.2
    · linear_combination n 1 * r - n 0 * q.2.2 + n 2 * q.1 - (n 2 ^ 2 + n 0 ^ 2) * p.2.1 + n 1 * n 2 * p.2.2 + n 1 * n 0 * p.1
    · linear_combination n 2 * r - n 1 * q.1 + n 0 * q.2.1 - (n 0 ^ 2 + n 1 ^ 2) * p.2.2 + n 2 * n 0 * p.1 + n 2 * n 1 * p.2.1
  refine top_unique fun q _ Y => ?_
  rw [hat_apply, (isOrbit_act Y).unique (G := fun _ => Y.1) ⟨⟨_, Submodule.fg_span_singleton _, fun _ => Submodule.mem_span_singleton_self _⟩,
    by simp [z, hasDerivAt_const]⟩ (by simp)]
  simp

end

variable {F D B : Type} [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [NRing B] [HasConst B]
  {c : Const F →ᵣ B} {S : Scaling F D} {Δ : Disc S} {Z : Shape D} {y : Pt B}

theorem _root_.QuaternionForms.PreDisc.Obeys.algebra_eq_top (h : Δ.Obeys Z) (n : Z.H ≠ ⊤) (Γ : Ground Δ) {m : Γ.ι → Point c} (e : conf y m = Γ.pt) : y.algebra = ⊤ := by
  have := Ground.anchored e
  obtain ⟨Y, G, _, _, ω, l, has⟩ := exists_calculus (Vars.tensor c) e
  refine top_unique fun q _ => mem_of_functionals (M := y.algebra.toSubmodule) fun Λ z => by_contra fun ne => ?_
  have one : Λ (unit 0) = 0 := z 1 y.algebra.one_mem
  have sum (q) : Λ q = ∑ s : Fin 3, Λ (unit s.succ) * part s.succ q := by
    conv_lhs => rw [← sum_part q, Fin.sum_univ_succ]
    simp [one, mul_comm]
  refine n ((obeys_shape (Γ.member Γ.nonempty.some)).top h (eq_top_of_dependent (n := fun s => Λ (unit s.succ))
    (fun e => ne (by simp [sum q, funext_iff.1 e])) fun f _ => El.ext fun a => ?_))
  refine .trans ?_ (((sum _).symm.trans (z _ ((has f).mem l.toCovers (fun i => ?_) (fun _ _ _ => ω ▸ Variety.Ω_mem _) a))).trans (El.zero_apply a).symm)
  · simp [Fin.sum_univ_three]; rfl
  · fin_cases i; exacts [(has (R f)).1, (has (J 0 f)).1, (has (J 1 f)).1, (has (J 2 f)).1]

end QuaternionForms.Position
