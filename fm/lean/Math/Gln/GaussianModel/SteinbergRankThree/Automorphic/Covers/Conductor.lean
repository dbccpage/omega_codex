import Gln.GaussianModel.SteinbergRankThree.Automorphic.Defs
import Gln.GaussianModel.RankTwo.Automorphic.Covers.Conductor.Basic
import Gln.GaussianModel.RankTwo.Automorphic.Covers.LocalFactors.Main
import Gln.GaussianModel.RankTwo.Automorphic.Twists.GammaFactors

noncomputable section

namespace SteinbergRankThree.Analysis.Covers

open NumberField Filter Topology Finset Real MeasureTheory Module Automorphic Automorphic.Conductor Automorphic.Local Automorphic.Twists

variable {F G : Type} [Field F] [NumberField F] [Group G] [TopologicalSpace G] [MeasurableSpace G] (W : Weil F G) {d : ℕ} {f χ χ' : G → ℂ} {ψ φ : Hecke F} {δ : ℝ}

theorem one_le_archSize (ψ : Hecke F) (t) : 1 ≤ archSize ψ t :=
  one_le_prod₀ fun v _ => one_le_pow₀ (by split_ifs <;> linarith [abs_nonneg (t - ψ.t v / v.mult), abs_nonneg (ψ.n v : ℝ)])

theorem one_le_cond (ψ : Hecke F) : 1 ≤ cond ψ := one_le_mul_of_one_le_of_one_le (one_le_absNorm ψ.ne_bot) (one_le_archSize ψ 0)

theorem digamma_le (Γ : LogGamma) {μ : ℂ} (p : 0 ≤ μ.re) : (Γ.D (4 + μ)).re ≤ log (2 + ‖μ‖) / 2 + ((Γ.D 4).re + Γ.C) := by
  have up (n : ℕ) : (Γ.D (4 + μ)).re ≤ (Γ.D (4 + μ + 2 * n)).re := by
    induction n with
    | zero => simp
    | succ n ih =>
      have q : 0 < (4 + μ + 2 * n).re := by simp; positivity
      rw [Nat.cast_succ, mul_add_one, ← add_assoc, Γ.step q, Complex.add_re, Complex.inv_re]
      exact le_add_of_le_of_nonneg ih (div_nonneg q.le (Complex.normSq_nonneg _))
  have down (n : ℕ) : (Γ.D (4 + 2 * n)).re ≤ (Γ.D 4).re + log (n + 1) / 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, mul_add_one, ← add_assoc, Γ.step (by simp; positivity), Complex.add_re,
        show (4 + 2 * n : ℂ)⁻¹ = ((4 + 2 * n)⁻¹ : ℝ) by simp, Complex.ofReal_re, Nat.cast_succ]
      have := log_le_sub_one_of_pos (x := (n + 1) / (n + 1 + 1)) (by positivity)
      rw [log_div (by positivity) (by positivity), show (n + 1 : ℝ) / (n + 1 + 1) - 1 = -2 * (4 + 2 * n : ℝ)⁻¹ by field_simp; ring] at this
      linarith
  have near := (Complex.re_le_norm _).trans (Γ.sub (z := 4 + 2 * ⌈‖μ‖⌉₊) (w := 4 + μ + 2 * ⌈‖μ‖⌉₊) (x := 1 + ‖μ‖) (by positivity)
    (by simp; linarith [Nat.le_ceil ‖μ‖, norm_nonneg μ]) (by simp; linarith [Nat.le_ceil ‖μ‖, norm_nonneg μ]))
  have : Γ.C / (1 + ‖μ‖) * ‖μ‖ ≤ Γ.C := by field_simp; gcongr; simp
  simp only [Complex.sub_re, add_sub_add_right_eq_sub, add_sub_cancel_left] at near
  linarith [up ⌈‖μ‖⌉₊, down ⌈‖μ‖⌉₊, log_le_log (by positivity) (by linarith [Nat.ceil_lt_add_one (norm_nonneg μ)] : (⌈‖μ‖⌉₊ + 1 : ℝ) ≤ 2 + ‖μ‖)]

variable (F) in
theorem gamma_le : ∃ C, ∀ ψ : Hecke F, (logDeriv ψ.gamma 4).re ≤ log (archSize ψ 0) / 2 + C := by
  classical
  obtain ⟨Γ⟩ : Nonempty LogGamma := inferInstance
  refine ⟨∑ v : InfinitePlace F, v.mult * (log 2 / 2 + ((Γ.D 4).re + Γ.C)), fun ψ => ?_⟩
  have re (v) (i : ℕ) : 0 ≤ (ψ.shift v + i).re := add_nonneg (ψ.shift_re v) i.cast_nonneg
  have eq : ψ.gamma =ᶠ[𝓝 4] fun s => Complex.exp (∑ v : InfinitePlace F, ∑ i ∈ range v.mult, Γ.g (s + (ψ.shift v + i))) := by
    filter_upwards [(GaussianFoundations.Zeros.LFun.isOpen_re 0).eventually_mem (x := 4) (by simp)] with s (p : 0 < s.re)
    simp only [Complex.exp_sum]
    exact prod_congr rfl fun v _ => prod_congr rfl fun i _ => Γ.eq (add_pos_of_pos_of_nonneg p (re v i))
  rw [logDeriv_apply, eq.deriv_eq, eq.eq_of_nhds, (HasDerivAt.fun_sum fun v _ => HasDerivAt.fun_sum fun i _ =>
    (Γ.deriv (z := 4 + _) (add_pos_of_pos_of_nonneg four_pos (re v i))).comp_add_const).cexp.deriv, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _),
    archSize, log_prod fun v _ => by positivity, sum_div, ← sum_add_distrib, Complex.re_sum]
  refine sum_le_sum fun v _ => ?_
  rw [Complex.re_sum, log_pow, mul_div_assoc, ← mul_add, ← nsmul_eq_mul]
  refine (sum_le_card_nsmul _ _ _ fun i m => ?_).trans_eq (by rw [card_range])
  grw [digamma_le Γ (re v i), ← add_assoc _ (log 2 / 2), ← add_div, ← log_mul (by positivity) two_ne_zero]
  gcongr
  have hi : (i : ℝ) ≤ 1 := mod_cast Nat.le_of_lt_succ ((mem_range.1 m).trans_le (by unfold InfinitePlace.mult; split_ifs <;> simp))
  have ho : (ψ.order v : ℝ) / v.mult ≤ 1 + if v.IsReal then 0 else |(ψ.n v : ℝ)| := by
    grw [div_le_self (by simp) v.one_le_mult, ← Int.cast_abs, ← Nat.cast_natAbs, GaussianFoundations.Statement.Hecke.order]; split_ifs <;> norm_cast <;> omega
  have : 0 ≤ |ψ.t v| / v.mult + if v.IsReal then 0 else |(ψ.n v : ℝ)| := by positivity
  grw [norm_add_le, GaussianFoundations.Statement.Hecke.shift, sub_div, norm_sub_le]
  simp [abs_div]; linarith

theorem scale_sub (h : IsChar d f) (p : 0 < δ) : ∃ C, ∀ χ, IsChar 1 χ → |W.scale (f * χ) - d * W.conductor χ (4 : ℝ)| ≤ δ * W.conductor χ (4 : ℝ) + C := by
  obtain ⟨C, max⟩ := W.maximum
  let K g := W.conductor g (4 : ℝ)
  have key (r : ℝ) : ∃ D, ∀ χ, IsChar 1 χ → r * (K (f * χ) - d * K χ) ≤ K χ + D := by
    refine ⟨(C * (|r| * d + |r| * d + 1 + 1) ^ 2 / 4 - r ^ 2 * (K (f * star f) - 2 * d * K f + d ^ 2 * K 1)) / 2 + r * (K f - d * K 1) - K 1, fun χ k => ?_⟩
    have key := max (Fin 4) ![d, 1, 1, 1] ![star f, 1, χ, 1] ![r, -(r * d), 1, -1] (by simp [Fin.forall_fin_succ, k, h.star, isChar_one])
      (by simp [Fin.sum_univ_four]) 4 le_rfl
    have e (g) : W.scale g + (GaussianFoundations.Zeros.LFun.arch GaussianFoundations.Zeros.LFun.k1 (fun ξ => ∫ x, g x ∂W.μ ξ) (4 : ℝ)).re = K g := rfl
    have c {d g} (h : IsChar d g) : K (star g) = K g := conductor_star W h 4
    have s : K (star f * star χ) = K (f * χ) := by rw [← star_mul', c (h.mul k)]
    have u : χ * star χ = 1 := by ext; simp [Complex.mul_conj', k.norm_eq]
    simp only [e] at key
    simp [Fin.sum_univ_four, s, u, c k, c h, mul_comm _ f] at key
    linarith
  obtain ⟨A, a⟩ := key δ⁻¹
  obtain ⟨B, b⟩ := key (-δ⁻¹)
  refine ⟨δ * (|A| + |B|) + 36 * ((d * 1 : ℕ) * finrank ℚ F) * log 4, fun χ k => ?_⟩
  have near := abs_conductor_sub W (h.mul k) (s := (4 : ℝ)) (R := 4) (by norm_num) (by norm_num) (by simp)
  replace a := (inv_mul_le_iff₀ p).1 (a χ k)
  replace b := (inv_mul_le_iff₀ p).1 ((neg_mul_comm _ _).ge.trans (b χ k))
  grw [show A ≤ |A| + |B| by linarith [le_abs_self A, abs_nonneg B]] at a
  grw [show B ≤ |A| + |B| by linarith [le_abs_self B, abs_nonneg A]] at b
  simp only [K] at a b
  rw [abs_le] at near ⊢; constructor <;> linarith

variable [OpensMeasurableSpace G]

theorem conductor_le : ∃ C, ∀ {χ ψ}, W.Matches χ ψ → ψ.Primitive → W.conductor χ (4 : ℝ) ≤ log (cond ψ) / 2 + C := by
  obtain ⟨C, h⟩ := gamma_le F
  refine ⟨log (discr F).natAbs / 2 + C, fun {χ ψ} m p => ?_⟩
  rw [Weil.HasLocal.conductor_eq m p (by simp), GaussianFoundations.Statement.Hecke.level, Nat.cast_mul, log_mul (by simp [discr_ne_zero]) (absNorm_pos ψ.ne_bot).ne',
    cond, log_mul (absNorm_pos ψ.ne_bot).ne' (by linarith [one_le_archSize ψ 0]), Complex.ofReal_ofNat]
  linarith [h ψ]

theorem scale_le (h : IsChar d f) (p : 0 < δ) : ∃ C, ∀ {χ ψ}, W.Matches χ ψ → ψ.Primitive → 2 * |W.scale (f * χ)| ≤ (d + δ) * log (cond ψ) + C := by
  obtain ⟨C, near⟩ := scale_sub W h p
  obtain ⟨A, low⟩ := scale_sub W h one_pos
  obtain ⟨D, le⟩ := conductor_le W
  refine ⟨2 * ((d + δ) * D + d * (2 * |A|) + C), fun {χ ψ} m prim => ?_⟩
  have : |W.conductor χ (4 : ℝ)| ≤ W.conductor χ (4 : ℝ) + 2 * |A| := by
    rw [abs_le]; constructor <;> linarith [(abs_nonneg _).trans (low χ m.1), le_abs_self A, abs_nonneg A]
  have near := sub_le_iff_le_add.1 ((abs_sub_abs_le_abs_sub _ _).trans (near χ m.1))
  grw [near, abs_mul, this, le m prim, Nat.abs_cast]; linarith

theorem scale_near (h : IsChar d f) (S) (B : ℝ) (p : 0 < δ) :
    ∀ᶠ Q in atTop, ∀ {χ ψ}, W.Matches χ ψ → InFamily S B Q ψ → |2 * W.scale (f * χ) - d * log Q| ≤ δ * log Q := by
  obtain ⟨C, near⟩ := scale_sub W h (half_pos p)
  obtain ⟨A, le⟩ : ∃ A, ∀ Q > 0, ∀ {χ ψ}, W.Matches χ ψ → InFamily S B Q ψ → |W.conductor χ (4 : ℝ) - log Q / 2| ≤ A := by
    obtain ⟨D, _, le⟩ := exists_hecke_le W
    refine ⟨D * (max B 2 / 4) + |W.conductor 1 (4 : ℝ)| + log B / 2, fun Q pos χ ψ m i => ?_⟩
    have a := le (R := max B 2) m i.primitive (fun v => by simp [i.frequency, i.even]) (le_max_right ..) le_rfl
    have n := absNorm_pos ψ.ne_bot
    have b := log_le_log pos i.ge
    rw [log_mul (left_ne_zero_of_mul (pos.trans_le i.ge).ne') n.ne'] at b
    grw [min_le_left] at a
    rw [abs_le] at a ⊢; constructor <;> linarith [log_le_log n i.le, abs_le.1 (le_refl |W.conductor 1 (4 : ℝ)|)]
  filter_upwards [eventually_gt_atTop 0, (tendsto_log_atTop.const_mul_atTop p).eventually_ge_atTop (4 * (C + d * A) + 2 * δ * A)] with Q pos big χ ψ m i
  obtain ⟨a, b⟩ := abs_le.1 (le Q pos m i)
  rw [abs_le]; constructor <;> linarith [abs_le.1 (near χ m.1), mul_le_mul_of_nonneg_left b p.le,
    mul_le_mul_of_nonneg_left a d.cast_nonneg, mul_le_mul_of_nonneg_left b d.cast_nonneg]

variable {W} in
theorem terms_near (h : IsChar 3 f) (m : W.Matches χ ψ) (m' : W.Matches χ' φ) (e : ψ.n = φ.n) (p : 0 < δ)
    (le : ∀ v, |ψ.t v - φ.t v| ≤ δ) : ∀ᵐ ξ ∂volume.restrict (Set.Ioi 0), ‖W.terms (f * χ) ξ - W.terms (f * χ') ξ‖ ≤ 4 * finrank ℚ F * δ * ξ := by
  have k := matches_mul m (matches_star m')
  filter_upwards [Weil.HasLocal.terms_eq k, Weil.HasLocal.terms_eq (matches_trivial W), ae_restrict_mem measurableSet_Ioi] with ξ e₁ e₂ (ξ0 : 0 < ξ)
  have : IsFiniteMeasure (W.μ ξ) := ⟨(W.mass ξ).trans_lt (by simp)⟩
  have int {d f} (h : IsChar d f) : Integrable f (W.μ ξ) := .of_bound h.continuous.aestronglyMeasurable d (.of_forall h.norm_le)
  have sum (ψ : Hecke F) (g : ℂ → ℂ) : (ψ.shifts.map g).sum = ∑ v : InfinitePlace F, ∑ i ∈ range v.mult, g (ψ.shift v + i) :=
    (map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom g)) _ _).trans (by simp; rfl)
  have near : ∫ g, ((1 - χ * star χ' : G → ℂ) g).re ∂W.μ ξ ≤ finrank ℚ F * ((δ * ξ) ^ 2 / 2) := by
    refine ((integral_re ((int isChar_one).sub (int k.1))).trans (congr_arg Complex.re (integral_sub (int isChar_one) (int k.1)))).trans_le ?_
    change (W.terms 1 ξ - W.terms _ ξ).re ≤ _
    simp only [e₁, e₂, sum, ← sum_sub_distrib, Complex.re_sum, ← InfinitePlace.sum_mult_eq, Nat.cast_sum, sum_mul]
    refine sum_le_sum fun v _ => (sum_le_card_nsmul _ _ ((δ * ξ) ^ 2 / 2) fun i _ => ?_).trans (by simp)
    have : 1 - cos ((ψ.t v - φ.t v) / v.mult * ξ) ≤ (δ * ξ) ^ 2 / 2 := by
      grw [← one_sub_sq_div_two_le_cos, sub_sub_cancel, ← sq_abs, abs_mul, abs_div, le, Nat.abs_cast, div_le_self p.le v.one_le_mult, abs_of_pos ξ0]
    grw [← this, ← mul_le_of_le_one_left (sub_nonneg.2 (cos_le_one _)) (exp_le_one_iff.2 (neg_nonpos.2 (by positivity : 0 ≤ i * ξ)))]
    refine le_of_eq ?_
    simp [GaussianFoundations.Statement.Hecke.shift, GaussianFoundations.Statement.Hecke.order, e, Complex.exp_re, neg_div, mul_sub, ← sub_eq_add_neg]
  have i : Integrable (fun g => ((1 - χ * star χ' : G → ℂ) g).re) (W.μ ξ) := ((int isChar_one).sub (int k.1)).re
  grw [LGroup.terms, LGroup.terms, ← integral_sub (int (h.mul m.1)) (int (h.mul m'.1)),
    norm_integral_le_of_norm_le ((integrable_const (δ * ξ)).fun_add (i.const_mul (6 / (δ * ξ))))]
  · grw [integral_add (integrable_const _) (i.const_mul _), integral_const, integral_const_mul, near, smul_eq_mul,
      show (W.μ ξ).real .univ ≤ finrank ℚ F by simpa using! ENNReal.toReal_mono (by simp) (W.mass ξ)]
    field_simp; linarith
  refine .of_forall fun g => ?_
  have : ((1 - χ * star χ' : G → ℂ) g).re = ‖χ g - χ' g‖ ^ 2 / 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub]; simp [Complex.normSq_eq_norm_sq, m.1.norm_eq, m'.1.norm_eq]; ring
  grw [this, Pi.mul_apply, Pi.mul_apply, ← mul_sub, norm_mul, h.norm_le]
  push_cast; field_simp; nlinarith [sq_nonneg (3 * ‖χ g - χ' g‖ - 2 * δ * ξ), sq_nonneg ‖χ g - χ' g‖]

end SteinbergRankThree.Analysis.Covers
