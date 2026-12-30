import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.OrdinaryConstructions.StandardConditionLevels

namespace FormsAsCovers.Summit.Products.Spans
open CategoryTheory Limits RamanujanBound RamanujanBound.Slicing RamanujanBound.Axes RamanujanBound.Axes.Large Filter Topology Grand FormsAsCovers.Hall.Angles FormsAsCovers.Hall.Angles.Regular FormsAsCovers.Hall.Angles.Ordinary
variable {r : ℕ}

theorem exists_base [NeZero r] (moment : ∀ s : Scale r, 0 < ∑ n, (s.coef n).im * n.1) {δ : ℝ} (pos : 0 < δ) (E : Finset ℚ) (E0 : ∀ e ∈ E, 0 < e) :
    ∃ z, dist z (charge r 1) < δ ∧ Admissible z ∧ ∃ K > 0, ∃ W ≥ 0,
    ∀ {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {𝔸 : Axes 𝒜 r} (l : Levels 𝔸), l.g = 1 →
    ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], ∃ σ : Stability (l.divisible.setting R one_pos).D, Regular.Good σ z K ∧ ∀ e ∈ E, Sees σ e W h₀ := by
  obtain ⟨v₀, std⟩ := Grand.GradedComplexes.exists_standard r 1
  let s : Scale r := ⟨1 / 10, by simp, le_rfl, 0, v₀ + 1⟩
  have v : 1 ≤ s.v := by simp [s]
  specialize moment s
  have N0 := Shear.sum_re_coef_pos s; have C1 := s.one_le_C
  obtain ⟨m₀, far⟩ := eventually_atTop.1 ((Finset.Icc (-(0 : ℕ) : ℤ) (0 : ℕ)).eventually_all.2 fun n _ =>
    ((tendsto_arg (r := r) (s.point - n)).eventually_lt_const one_half_pos).and ((tendsto_arg (r := r) (starRingEnd ℂ (1 + n - s.point))).eventually_lt_const one_half_pos))
  obtain ⟨L, L0, near, hm⟩ : ∃ L > (0 : ℚ), dist (scaled s (L : ℝ)⁻¹) (charge r 1) < δ ∧ ∀ e ∈ E, ∃ m ≥ m₀, L * e = m := by
    obtain ⟨n, a, b⟩ := ((factorial_tendsto_atTop.eventually (Metric.tendsto_nhds.1 ((tendsto_scaled s).comp tendsto_inv_atTop_nhds_zero_nat) δ pos)).and
      (E.eventually_all.2 fun e _ => eventually_ge_atTop (e.den * (m₀ + 1)))).exists
    refine ⟨n.factorial, by positivity, by simpa using a, fun e m => ?_⟩
    obtain ⟨k, h⟩ := Nat.dvd_factorial (by positivity) (b e m)
    have p := Rat.num_pos.2 (E0 e m); have q := e.mul_den_eq_num
    lift e.num to ℕ using p.le with a
    exact ⟨(m₀ + 1) * (k * a), m₀.le_succ.trans (Nat.le_mul_of_pos_right _ (mul_pos (Nat.pos_of_mul_pos_left (h ▸ n.factorial_pos)) (by omega))),
      by rw [h]; push_cast at q ⊢; rw [← q]; ring⟩
  choose! m big hm using hm
  obtain ⟨K₀, K0, good⟩ := good_standard s v L0
  obtain ⟨W, W0, hW⟩ := ((eventually_ge_atTop (0 : ℝ)).and (E.eventually_all.2 fun e _ =>
    (eventually_ge_atTop (rowBound r (-m e) : ℝ)).and (eventually_ge_atTop (rowBound r (m e) : ℝ)))).exists
  refine ⟨_, near, admissible_scaled moment L0, K₀, K0, 2 * W * s.C * ∑ n, (s.coef n).re, by positivity, ?_⟩
  intro G B S _ _ _ _ _ 𝒜 _ 𝔸 l one R _ _ _
  obtain ⟨𝔸', deg, no, no', reg⟩ := l.axes L⁻¹ (inv_pos.2 L0)
  let d : Divisible 𝔸' := ⟨l.deg.comp (.mulLeft L⁻¹), by simp [deg], fun a p =>
    (l.divisible.sections _ (mul_pos (inv_pos.2 L0) p)).imp fun _ k => ⟨k.1, fun i => pow_mem_of_noZero (𝔸'.central i) (no' i) k.2⟩⟩
  have same (a) : d.deg (L * a) = l.divisible.deg (1 * a) := congrArg l.deg (by simp [L0.ne'])
  obtain ⟨σ, st⟩ := std s v₀.le_succ 𝔸' (one ▸ reg) R
  obtain ⟨F, _, _, _, hl, tw⟩ := exists_equivalence R no no'
  refine ⟨(σ.scale _ (inv_pos.2 N0)).comap F, (good_comap (s := l.divisible.setting R one_pos) (good d st) F (fun a X => ?_) fun X => ?_), fun e mem Y => ?_⟩
  · exact ⟨(tw _ X).some ≪≫ F.mapIso (ObjectProperty.isoMk _ (eqToIso (congrArg (fun g => (𝔸.twist R g).obj X.obj) (same a))))⟩
  · refine congrArg (jet r) (eq_of_eval_intCast_eq fun n => ?_)
    rw [← Rat.cast_intCast]
    simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ← Rat.cast_mul, ← (d.exists_poly _).choose_spec.2,
      ← (l.divisible.exists_poly _).choose_spec.2]
    simp only [chi, hl, same]
  · have c (a θ g) (k : l.divisible.deg (1 * a) = g) := have c := cuts_twist (l.divisible.setting R one_pos) ((σ.scale _ (inv_pos.2 N0)).comap F) a θ Y
      show σ.Cuts θ _ ((FinPart.map (𝔸'.twist R g)).obj (F.obj Y)) _ from ⟨k ▸ (c.1.map F).iso₂ (tw _ Y).some.symm, c.2, c.3⟩
    have k : l.divisible.deg (1 * e) = m e • 𝔸'.h := by rw [← same, hm e mem, ← d.one, ← map_nsmul, nsmul_one]
    have le := stray_le st (far _ (big e mem)) (c e _ _ k) (c (-e) _ _ (by rw [mul_neg, map_neg, k]))
    have chi : (l.divisible.setting R one_pos).χ Y 0 = (F.obj Y).obj.chi 0 := by simpa [Regular.move, chi, hl] using l.divisible.move_χ one_pos Y 0
    refine (total_stray (F.obj Y)).mono (fun j => by rw [chi, hl]; exact (congrArg (|· - _|) (h₀_shift Y j)).le) ?_
    simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, zero_sub, zero_add] at le
    simp only [Stability.mass_comap, σ.mass_scale, ← mul_add, mul_assoc, mul_inv_cancel_left₀ N0.ne']
    rw [mul_add, mul_add]
    exact mul_le_mul_of_nonneg_left (le.trans (add_le_add (mul_le_mul (hW e mem).1 (st.norm_le _) (by simp) W0) (mul_le_mul (hW e mem).2 (st.norm_le _) (by simp) W0)))
      zero_le_two

end FormsAsCovers.Summit.Products.Spans
