import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Equation.Main
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Different.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Separation
namespace FormsAsCovers.Blur.Equation
open Grand GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Set Filter Topology MeasureTheory Diagonal Skoda
open QuaternionForms hiding red ulim Profile
open Grand.Variety (late Consts)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {S : Square L n} {𝓖 : Setting L n} {K : Type} [OpField K] [Consts K S.F]
  {a : Size n} {𝔾 : Subgroup (Label n)} {A A' B : Set (Label n)} {θ t C : ℝ} {P : Places S 𝓖} {g g' : Label n} {φ : S.F →ₒ S.F} {m : ℝ → S.R} {s : S.R}

theorem le_mean {E : Type} [VField E] {b : E} (h : HasMean b) (l : (t : ℝ) ≤ v b) : t ≤ QuaternionForms.mean b := by
  by_contra! lt
  obtain ⟨r, a, c⟩ := exists_between lt
  have low {k p} (i : IsPow b k p) : (k * t : ℝ) ≤ v p := by
    induction i with
    | zero => simp
    | succ g _ _ ih => exact le_v_mul_of_le (s' := t) ih (by simpa using l) (by push_cast; linarith)
  exact one_ne_zero (tendsto_nhds_unique (tendsto_rks_isPow_one (isPow_tensorPower default · b) h a) (tendsto_nhds_of_eventually_eq <|
    (eventually_gt_atTop 0).mono fun k p => rks_eq_zero_of_le (low (isPow_tensorPower ..)) (by gcongr)))

variable (S) in
def Generated : Prop := ∀ t ≥ 0, ∀ D : ℝ × ℝ, 0 < D.1 → 0 < D.2 → S.G (S.Γ ((t, t) + D)) (⨆ s ∈ {s | s ∈ S.sec (t, t) ∧ Skoda.IsMonomial S s}, S.im s D) = 0

theorem IsTranslation.nearly (tr : IsTranslation S 𝓖 a g g' φ m) (maps : B.MapsTo (g⁻¹ * · * g') A) (p : 0 ≤ t) (e : S.Nearly A θ 0 s) :
    S.Nearly B θ 0 (m t * UltraPower.map late φ s) := (e.act tr.lifts maps).mul_left (tr.deg_self p).poly

theorem IsTranslation.below_comap {w} {ρ : P.Index → ℝ} (tr : IsTranslation S 𝓖 a g g' φ m) (order : ∀ t ≥ 0, ∀ᵐ x ∂P.μ, HasOrder (t * ρ x) (P.val x (m t))) (pC : 0 ≤ C)
    (maps : B.MapsTo (g⁻¹ * · * g') A) (low : P.Below w (S.eqns B) (C, C)) : (P.comap tr.symmetry).Below (fun x => w x - C * ρ x) (S.eqns A) (C, C) :=
  below_iff.2 fun θ p s d near => by
    have q := mul_nonneg p pC
    filter_upwards [below_iff.1 low θ p _ (tr.deg q d) (tr.nearly maps q near), order _ q, P.mul (tr.deg_self q).isFunction (tr.symmetry.isFunction d.isFunction)] with x l o mul
    exact o.le_v (mul ▸ l) (by linarith)

theorem separates_symm (k : S.Separates 𝔾 a.exp θ A A') : S.Separates 𝔾 a.exp θ A' A :=
  k.mono fun _ k w m B B' F f ne sub maps halves D l => sup_comm (α := Submodule S.Λ S.Amb) .. ▸ k w m B' B F f ne sub (fun g m => (maps g m).symm) halves D l

variable (h : Facts S 𝓖 K)
include h

theorem isMonomial_theta (D) : Skoda.IsMonomial S (S.theta D) := ⟨isUnit_theta D, (smul_theta · D), fun {k} z => by
  have pow (D) (k : ℕ) : S.theta D ^ k = S.theta ((k : ℝ) • D) := by induction k <;> simp [*, pow_succ, add_smul, theta_add]
  rw [h.root_theta z, pow, smul_inv_smul₀ (by simpa)]⟩

theorem exists_unit {D f} (m : f ∈ S.eqns A 1 D) (z : f ≠ 0) (θ) : ∀ᶠ t in atTop, ∃ σ, Deg S (t, t) σ ∧ IsUnit σ ∧ S.Nearly A θ 0 σ := by
  let _ := h.field
  obtain ⟨c, c', small, u⟩ := exists_unit_near (S.theta (-D) * f)
  have d : Deg S (D ⊔ 0) _ := (((deg_of_mem m.1).mul_right (.of_sec (h.const_sec c.2))).mono le_sup_left).add ((Deg.of_sec (h.const_sec c'.2)).mono le_sup_right)
  rw [rank_unit_mul (isUnit_theta _)] at small
  have near := (((m.2.mul_left (theta_poly (-D))).mul_right (S.poly_mem (h.const_sec c.2))).add (.of_norm small)).mul_left (theta_poly (D ⊔ 0))
  obtain ⟨N, big⟩ := exists_lt_nsmul (norm_pos_iff.2 z) θ
  obtain ⟨κ, mem, near, norm⟩ := ((Square.long_mem d default N).and ((Square.nearly_long near (S.poly_mem d) zero_le_one (by simp) default N).and
    (Model.along_norm (S.term default (S.theta (D ⊔ 0) * (S.theta (-D) * f * c + c')) N)))).exists
  filter_upwards [eventually_ge_atTop (N • (D ⊔ 0)).1, eventually_ge_atTop (N • (D ⊔ 0)).2] with t a b
  exact ⟨_, (deg_of_mem mem).mono ⟨a, b⟩, (isUnit_theta _).mul (isUnit_iff_rank.2 (tendsto_nhds_unique norm (tendsto_const_nhds.congr fun k =>
    (isUnit_iff_rank.1 ((((isUnit_theta _).mul u).map _).map (standardTensorPower default _))).symm))), (near.mul_left (theta_poly _)).mono (by simpa using big.le) le_rfl⟩

set_option maxHeartbeats 400000 in
theorem separates (hodge : IsHodge S 𝓖 a 𝔾) (gen : Generated S) (pθ : 0 < θ) {D f} (m : f ∈ S.eqns A 1 D) (z : f ≠ 0) {C₀ : ℝ} (p₀ : 0 < C₀)
    (key : ∀ (P : Places S 𝓖) w, Measurable w → P.Below w (S.eqns A) (C₀, C₀) → P.Below w (S.eqns A') (C₀, C₀) → ∀ᵐ x ∂P.μ, w x ≤ 0) : S.Separates 𝔾 a.exp θ A A' := by
  obtain ⟨t, unit⟩ := eventually_atTop.1 (exists_unit h m z (4 * θ))
  obtain ⟨κ, -, compare⟩ := a.exists_le
  filter_upwards [eventually_ge_atTop (2 * t), eventually_ge_atTop (32 * (θ * C₀)), eventually_ge_atTop (32 * (θ * C₀ * κ))] with C l₁ l₂ l₃ w ⟨pw, one⟩ B B' F fin ⟨g, mem⟩ sub maps halves D ⟨D₁, D₂⟩
  dsimp only at D₁ D₂
  have pC : 0 < C := lt_of_lt_of_le (by positivity) l₂
  obtain ⟨E, pE, eC⟩ : ∃ E > 0, (1 + w / 2) * E = C := ⟨_, by positivity, mul_div_cancel₀ _ (by positivity)⟩
  have b₀ := mul_pos pθ p₀; have b₁ := mul_pos pE pw; have b₂ := mul_le_of_le_one_right pE.le one
  have b₃ : E * w ≤ C * w := by gcongr; linarith
  obtain ⟨E', pE', eE⟩ : ∃ E' ≥ 0, 4 * θ * (E' + C₀) = E := ⟨E / (4 * θ) - C₀, sub_nonneg.2 ((le_div_iff₀ (by positivity)).2 (by linarith)), by field⟩
  have bound (P : Places S 𝓖) (u) (mu : Measurable u) (low : P.Below u (fun s => S.eqns B (s * (4 * θ))) (E, E)) (low' : P.Below u (fun s => S.eqns B' (s * (4 * θ))) (E, E)) :
      ∀ᵐ x ∂P.μ, u x ≤ -((E - E * w / 2) * heights h a P x) := by
    have scale {B} (low : P.Below u (fun s => S.eqns B (s * (4 * θ))) (E, E)) : P.Below (u · / (4 * θ)) (S.eqns B) (E' + C₀, E' + C₀) := fun s p f => by
      have k := low (s / (4 * θ)) (by positivity) f
      rw [show (s / (4 * θ)) • (E, E) = s • (E' + C₀, E' + C₀) by simp [← eE]; field] at k
      simp only [div_mul_cancel₀ _ (show 4 * θ ≠ 0 by positivity)] at k; simpa only [mul_comm_div] using k
    obtain ⟨T, fin', group, quarters⟩ := hodge.halves (w / 4) (by positivity)
    let H (g g' : GL (Fin n) 𝔸) (x) := a (g • chain h P S.y (by simp) x) + a (g' • chain h P S.x (by simp) x) - heights h a P x
    have step (g) (mem : g ∈ F) (γ) (mγ : γ ∈ T) : ∀ᵐ x ∂P.μ, u x / (4 * θ) ≤ E' * H γ.1⁻¹ γ.1⁻¹ x + C₀ * H g.1.1⁻¹ g.2.1⁻¹ x := by
      obtain ⟨_, _, tr⟩ := hodge.act (group mγ) (group mγ); obtain ⟨_, _, tr'⟩ := hodge.act (sub mem).1 (sub mem).2
      obtain ⟨ρ, mρ, e, order⟩ := tr.exists_order h P; obtain ⟨ρ', mρ', e', order'⟩ := tr'.exists_order h P
      filter_upwards [key (P.comap tr'.symmetry) (fun x => u x / (4 * θ) - E' * ρ x - C₀ * ρ' x) (by fun_prop) (tr'.below_comap order' p₀.le (maps g mem).1 (tr.below order pE' (scale low)))
        (tr'.below_comap order' p₀.le (maps g mem).2 (tr.below order pE' (scale low'))), e, e'] with x k e e'
      simp only [H, ← e, ← e']; linarith
    filter_upwards [fin.eventually_all.2 fun g m => fin'.eventually_all.2 (step g m), hodge.generic (by simp) (isChainAt h P S.y), hodge.generic (by simp) (isChainAt h P S.x)]
      with x step c c'
    obtain ⟨g, m, k₁, k₂⟩ := halves _ _ c c'
    obtain ⟨γ, mγ, k₃, k₄⟩ := quarters _ _ c c'
    have k := (div_le_iff₀ (by positivity)).1 (step g m γ mγ)
    have slack : θ * (E' + 4 * C₀ * κ) * (w * heights h a P x) ≤ E / 2 * (w * heights h a P x) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg pw.le (heights_nonneg ..))
    simp only [H, heights, ← eE] at k slack ⊢
    linear_combination k + slack + 4 * θ * C₀ * (compare g.1 c pw.le k₁ + compare g.2 c' pw.le k₂) + 4 * θ * E' * (k₃ + k₄)
  obtain ⟨σ, deg, u, near⟩ := unit E (by linarith)
  obtain ⟨φ, m, tr⟩ := hodge.act (sub mem).1 (sub mem).2
  obtain ⟨e, pe, ee⟩ : ∃ e ≥ 0, E - E * w / 2 = e := ⟨_, by linarith, rfl⟩
  obtain ⟨D', eD⟩ : ∃ D', (C * w, C * w) + D - (C, C) = D' := ⟨_, rfl⟩
  have le : S.im (S.theta (C * w, C * w)) D ≤ (S.Γ ((e, e) + D')).map (Skoda.act S (S.theta (E * w, E * w))) := by
    rw [← add_sub_cancel (E * w, E * w) (C * w, C * w), theta_add, im_eq, ← map_act]
    exact Submodule.map_mono ((im_le (theta_mem (sub_nonneg.2 ⟨b₃, b₃⟩))).trans_eq (congrArg _ (by ext <;> simp [← eD] <;> linarith)))
  refine S.G.zero_trans (S.G.eq_zero le) (S.G.zero_trans (bot_unique ((S.G.map_le ..).trans (gen e pe D' (by simp [← eD]; linarith) (by simp [← eD]; linarith)).le)) ?_)
  simp only [Submodule.map_iSup, ← S.G.le_closure_iff, iSup_le_iff]
  rintro s ⟨ms, mono⟩
  have θm := isMonomial_theta h (E * w / 2, E * w / 2)
  have sum : (E * w / 2, E * w / 2) + (e, e) = (E, E) := by simp [← ee]
  have main := h.decides.sum (isFiltration_eqns S B (c := 4 * θ) (by positivity)) (isFiltration_eqns S B' (c := 4 * θ) (by positivity)) (D := (E, E)) pE pE
    ⟨_, ⟨tr.deg pE.le deg, by simpa using (tr.nearly (maps g mem).1 pE.le near).mul_left (theta_poly _)⟩, (isUnit_theta _).mul ((tr.unit _).mul (u.map _))⟩
    (sum ▸ S.mul_mem (theta_mem ⟨(half_pos b₁).le, (half_pos b₁).le⟩) ms)
    ⟨θm.unit.mul mono.unit, fun γ => by simp [mono.scalar], fun z => by rw [map_mul, ((commute_theta _ s).map _).mul_pow, θm.root z, mono.root z]⟩
    (fun P u mu low low' => by
      rw [← sum, theta_mul, neg_add_rev, neg_add_cancel_right]
      filter_upwards [bound P u mu low low', hodge.poles (isChainAt h P S.y) (isChainAt h P S.x) e pe _ (deg_of_mem ms),
        IsEqn.ae_hasMean (θ := 0) (r := 0) ⟨deg_of_mem ms, (isUnit_theta _).mul mono.unit, .empty⟩ pe P] with x l pole mean
      exact (ee ▸ l).trans (le_mean mean pole)) (half_pos pw) D'
  rw [im_eq, map_act, ← im_eq, S.G.le_closure_iff]
  rw [theta_mul, show (w / 2) • (E, E) + (E * w / 2, E * w / 2) = (E * w, E * w) by simp; ring, show (1 + w / 2) • (E, E) = (C, C) by simpa] at main
  refine bot_unique ((S.G.anti_right (iSup₂_le fun f m => ?_)).trans main.le)
  rw [Square.span, Square.span, eD]
  have deep : θ ≤ (1 - w / 2) / 2 * (4 * θ) := by linear_combination θ * one
  obtain m | m := m
  exacts [le_sup_of_le_left (le_iSup₂_of_le f ⟨m.1, m.2.mono deep le_rfl⟩ le_rfl), le_sup_of_le_right (le_iSup₂_of_le f ⟨m.1, m.2.mono deep le_rfl⟩ le_rfl)]

theorem exists_hasSeparation (flows : HasFlows S) (hodge : IsHodge S 𝓖 a 𝔾) (frames : HasFrames S 𝓖) (gen : Generated S) (ratios : S.HasRatios) :
    ∃ β ∈ 𝓝 1, ∀ θ > 0, S.HasSeparation 𝔾 a.exp θ β := by
  obtain ⟨β, m, cell⟩ := exists_cell h flows hodge frames
  obtain ⟨β', m', sep⟩ := S.exists_separated ratios
  refine ⟨_, inter_mem m m', fun θ p A sub A' sub' c c' d => ?_⟩
  rw [subset_inter_iff] at sub sub'
  obtain ⟨C, key, pC⟩ := ((cell A sub.1 A' sub'.1 c c' d).and (eventually_gt_atTop 0)).exists
  obtain ⟨D, -, f, x, f', y, -, τ, -, e⟩ := sep A sub.2 A' sub'.2 c c' d 1
  obtain rfl | z := eq_or_ne f 0
  · exact separates_symm (separates h hodge gen p y (by rintro rfl; simp at e) pC fun P w m a b => key P w m b a)
  exact separates h hodge gen p x z pC key

end FormsAsCovers.Blur.Equation
