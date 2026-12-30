import Gln.GaussianModel.SteinbergRankThree.GaussPoints.ParabolicStabiliser.CentralFrobenius

noncomputable section
namespace SteinbergRankThree.Gauss.Parabolic
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Hodge Fibre
open scoped ENNReal NNReal

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {x : Place W σ} {𝓢 : Setting 𝓜 x}
  {O : Set G} {A : 𝓢.F.Sub Unit} {δ d : ℝ} {Δ : Cell 𝓢.F} {ψ : Profile 𝔾}

theorem Degree.contract (h : Degree 𝓢.v Δ.letters d) (n : ℕ) : Degree 𝓢.v (Δ.map (𝓢.act (contraction x ^ n))).letters (thickness x n * d) :=
  exp_contraction (x := x) n ▸ h.map (𝓢.carries _)

theorem exists_cut (valid : Δ.Valid 𝓢.V.toPolarised) (van : Δ.Vanishes 𝓢.v ψ) (small : 𝓢.S.nhd ∈ 𝓝ˢ (tsupport ψ)) (deg : Degree 𝓢.v Δ.letters d)
    (n : ℕ → ℕ) (m i : ℕ) : ∃ Γ : Cell 𝓢.F, Γ.Valid 𝓢.V.toPolarised ∧ Γ.Vanishes 𝓢.v ((thickness x m : ℝ) • ψ) ∧
      Degree 𝓢.v Γ.letters ((i + 1) * (thickness x m * d)) ∧ ∀ (y : 𝓢.B.Rat) (w), Γ.order y w ≤ (Δ.map (𝓢.act (contraction x ^ m))).order y w ∧
        (Γ.order y w ≠ 0 → ∀ j < i, (Δ.map (𝓢.act (contraction x ^ n j))).order y w ≠ 0) := by
  have moved (n : ℕ) := van.map (𝓢.carries (contraction x ^ n)) small
  simp only [app_central (contraction_central _), exp_contraction] at moved
  induction i with
  | zero => exact ⟨_, valid.map (𝓢.carries _), moved m, (deg.contract m).mono (by simp), fun _ _ => ⟨le_rfl, by simp⟩⟩
  | succ i ih =>
    obtain ⟨Γ, a, b, c, h⟩ := ih
    have pos : (0 : ℝ) < thickness x (n i) := thickness_pos _
    refine ⟨_, ?_, b.inf (((moved (n i)).smul (thickness x m / thickness x (n i))).mono fun u => ?_),
      (c.add ((deg.contract (n i)).smul _)).mono (le_of_eq (by push_cast; field_simp)), fun y w => ⟨inf_le_left.trans (h y w).1, fun z => ?_⟩⟩
    · exact ⟨a, valid.map (𝓢.carries _)⟩
    · change max _ 0 * ψ u ≤ max _ 0 * (max _ 0 * ψ u)
      simp only [max_eq_left (NNReal.coe_nonneg _)]; rw [← mul_assoc, NNReal.coe_div, div_mul_cancel₀ _ pos.ne']
    · obtain ⟨p, q⟩ := lt_min_iff.1 z.bot_lt
      exact Nat.forall_lt_succ_right.2 ⟨(h y w).2 p.ne', right_ne_zero_of_smul (M := ℝ≥0) q.ne'⟩

theorem Test.exists_finite (M : Multiplicity 𝓢.V) (t : Test 𝓢) {ε : ℝ} (e : 0 < ε) : ∃ T, 𝓢.V.Finite (sys ⊤ T) ∧ ∀ (n : ℕ) (y : CMPoint),
    y.Ordinary x.𝒟.emb x.s → |t.eval (share 𝓢 (G.toGt (slopeAt x.s ^ n) • y)) -
      (𝓢.cm y).type (𝓢.act (contraction x ^ n) T, 𝓢.B.c (𝓢.act (contraction x ^ n) t.1.2))| ≤ ε := by
  obtain ⟨T, fin, near⟩ := (𝓢.hasCells M).dense.exists_dist_lt t.1.1 e
  refine ⟨T, fin, fun n y o => ?_⟩
  rw [share_slope o, t.eval_smul, Test.eval_share _ (.of_ordinary o)]
  exact ((𝓢.cm y).toPt.abs_type_sub ..).trans (by simpa [Test.act] using near.le)

theorem Zeros.bezout (h : Zeros 𝓢 O A δ) (M : Multiplicity 𝓢.V) (δ₀ : 0 < δ) (t : Test 𝓢) : Bezout x.s x.𝒟.emb O fun y => t.eval (share 𝓢 y) := by
  classical
  intro V v c c₀ r r' lt n mono many
  obtain ⟨a₀, C, fa, h⟩ := h
  obtain ⟨c', c₁, h⟩ := h V v
  obtain ⟨i₀, h⟩ := eventually_atTop.1 h
  obtain ⟨ε, e, e₁, e₂⟩ : ∃ ε > 0, 2 * ε ≤ δ ∧ r + 5 * ε ≤ r' :=
    ⟨min (δ / 2) ((r' - r) / 5), lt_min (half_pos δ₀) (by linarith), by grw [min_le_left]; linarith, by grw [min_le_right]; linarith⟩
  obtain ⟨T, fin, near⟩ := t.exists_finite M e
  obtain ⟨ψ, Δ, pos, -, small, valid, van, fol⟩ := exists_follows 𝓢.field_eq {A, T} e univ_mem
  replace fol (X m) (n : ℕ) := (fol X m).act (𝓢 := 𝓢) (contraction x ^ n)
  obtain ⟨E, vE, top, -, fills⟩ := Cell.exists_fills 𝓢.v 𝓢.field_eq (subset_of_mem_nhdsSet small) one_half_pos
  have ordinary {n y} : y ∈ periodic x.s x.𝒟.emb O n → y.Ordinary x.𝒟.emb x.s := fun ⟨z, _, _, e⟩ => e ▸ z.ordinary
  obtain ⟨y₀, mem, -, big⟩ := (many 1).nonempty (mul_pos c₀ (pow_pos (Nat.cast_pos.2 x.prime.out.pos) _))
  have test : (Cell.piece ⊤ T t.1.2 (r + 3 * ε)).Valid 𝓢.V.toPolarised := by
    refine ⟨by in_class, le_top, le_top, ?_, fin⟩
    have le (φ Y) : (𝓢.cm y₀).type (𝓢.act φ T, Y) ≤ exc ⊤ T := (excess_mono₃ le_top le_rfl).trans (by simp [excess_of_ge₂])
    have := (abs_le.1 (near (n 0) y₀ (ordinary mem))).2.trans' (sub_le_sub (big 0 one_pos) (le ..))
    linarith
  obtain ⟨d₁, p₁, D₁⟩ := Degree.of_finite valid.finite_letters
  obtain ⟨d₂, p₂, D₂⟩ := Degree.of_finite vE.finite_letters
  obtain ⟨d₃, p₃, D₃⟩ := Degree.of_finite test.finite_letters
  have area : 0 < ψ.area := Divisor.area_pos.2 (by rintro rfl; exact pos.false)
  refine not_triangular M (B := 𝓢.B) (I := CMPoint) (d := d₁ + d₂ + d₃ + |C|) (m := c' * c * (ψ.area / 2)) fa (by positivity)
    (fun i w => w.ord (r + 3 * ε) (𝓢.act (contraction x ^ n (i₀ + i)) T) (𝓢.B.c (𝓢.act (contraction x ^ n (i₀ + i)) t.1.2))) fun i => ?_
  have late : i₀ + i ≤ n (i₀ + i) := mono.le_apply
  obtain ⟨s, sub, card, -, a, b, D₄, fb, iso⟩ := h (n (i₀ + i)) (by omega) _ (Set.sep_subset ..) _ (many _)
  obtain ⟨Γ, vΓ, van, D, cut⟩ := exists_cut valid van small D₁ (fun j => n (i₀ + j)) (n (i₀ + i)) i
  have vl : (Γ.inf (.smul (thickness x (n (i₀ + i))) E)).Valid 𝓢.V.toPolarised := ⟨vΓ, vE⟩
  refine ⟨_, b, s, fun y => (Γ.inf (.smul (thickness x (n (i₀ + i))) E)).order (𝓢.cm y),
    ((D.add (D₂.smul (thickness x (n (i₀ + i))))).add ((D₃.contract (n (i₀ + i))).add D₄)).mono ?_, fb, .mono ?_ (le_add_left le_self_add), ?_,
    fun y m => ⟨(vl.isOrder _).mono le_self_add, fun w => ?_, fun j l w z => ?_⟩, fun a f l => ?_⟩
  · have two : (i + 1 : ℝ) ≤ 2 ^ i := mod_cast i.lt_two_pow_self
    have one : (2 ^ i * 2 ^ i : ℝ)⁻¹ ≤ (2 ^ i)⁻¹ := inv_anti₀ (by positivity) (le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two))
    nth_grw 1 [le_abs_self C]; grw [thickness_le (i := i) (by omega), two, ← mul_assoc, mul_inv, mul_inv_cancel_left₀ (by positivity), ← mul_inv, one]
    exact le_of_eq (by ring)
  · rw [← (𝓢.cm y₀).const ((𝓢.carries _).const (𝓢.const_eq.ge (by simpa using t.2.2)))]
    exact (test.map (𝓢.carries _)).isOrder (𝓢.cm y₀)
  · obtain ⟨e', G, o, k⟩ := iso
    exact isolated_mono ⟨e', G, o.mono (add_le_add le_rfl (le_add_left le_add_self)), k⟩ fun y _ w =>
      inf_le_left.trans ((cut _ w).1.trans ((fol A (by simp) _).le_ord e (by simpa [Rat.type] using e₁)))
  · refine inf_le_left.trans ((cut _ w).1.trans ((fol T (by simp) _).le_ord e ?_))
    linarith [(abs_le.1 (near (n (i₀ + i)) y (ordinary (sub m).1))).1, (sub m).2.1]
  · have gap := (w.centre.abs_type_sub_gap (𝓢.cm y) _ (𝓢.B.c (𝓢.act (contraction x ^ n (i₀ + j)) t.1.2))).trans
      ((fol T (by simp) _).gap ((cut _ w).2 (z.bot_lt.trans_le inf_le_left).ne' j l))
    refine Arc.ord_eq_zero.2 ?_
    linarith [(abs_le.1 gap).1, (abs_le.1 (near (n (i₀ + j)) y (ordinary (sub m).1))).2, (sub m).2.2 (i₀ + j) (by omega)]
  · refine le_trans ?_ (Finset.sum_le_sum fun y _ => fills M (thickness_pos _) vΓ van _ (𝓢.cm y) a f (le_self_add.trans l))
    rw [Finset.sum_const, nsmul_eq_mul, sub_half]; grw [← card]
    exact le_of_eq (by linear_combination -(c' * c * ψ.area / 2) * sq_thickness (x := x) (n (i₀ + i)))

end SteinbergRankThree.Gauss.Parabolic
