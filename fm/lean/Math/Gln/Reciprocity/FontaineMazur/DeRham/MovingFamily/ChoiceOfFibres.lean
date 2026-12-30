import Gln.Reciprocity.FontaineMazur.DeRham.MovingFamily.HeightAndCongruence
import Gln.Reciprocity.FontaineMazur.DeRham.Sections.Height
import Gln.Reciprocity.FontaineMazur.CurvesAndFibres

noncomputable section

open Real Set Filter MetricLattice RealFiltration Discrete

namespace FontaineMazurTheory.DeRham.Moving

open Cover Registers

variable {Λ : DepthSpace} {P : PrimeDepths Λ} {G : Ground Λ} {E B : Bundle Λ} [Registers G] {F : Type} [Field F]
  [NumberField F] [IsGalois ℚ F] {V : PlaceDepths P (Primes.ramified F) (Primes.law F)} {Q : Form Gal(F/ℚ)}
  {ρ : Gal(F/ℚ) →* LocalPerm} {t : Tensor E G.toBundle B} {S : (Pt Gal(F/ℚ) → ℝ) → E.Sub} {γ s r w δ b₀ : ℝ} {n : ℕ}

theorem IsGaloisCurve.degGE_cell (curve : IsGaloisCurve V Q γ t S) {σ u v A : ℝ} (σ₀ : 0 ≤ σ) (σ₁ : σ < 4) (pos : 0 < r)
    (one : r ≤ 1) (le : u + r ≤ v) (bound : exp v * (14 + 2 * γ + 2 * edgeConstant) ≤ A) (κ : Gal(F/ℚ)) :
    (t.left (S (σ • cell (Ico u (u + r)) κ))).DegGE (-(A / Fintype.card Gal(F/ℚ))) := by
  have γ₀ : 0 ≤ NumberField.logRootDiscr F + 4 := by linarith [NumberField.logRootDiscr_nonneg F]
  have := curve.isCurve.isNeutral
  have h := degGE_base_add_cell (u := u) curve.isCurve curve.hasCurve.conductorLE γ₀ .zero le_rfl σ₀ pos one
    (by simp; nlinarith) κ
  rw [show (base 0 : Pt Gal(F/ℚ) → ℝ) = 0 from rfl, zero_add, curve.isCurve.map_zero] at h
  refine ⟨t.finDeg_left h.1, ?_⟩
  rw [t.deg_left h.1, G.dim_eq, one_mul]
  refine le_trans ?_ h.2
  have c := sheetConductor_pos γ₀ pos one
  have e₀ : 0 ≤ exp (u + r) - exp u := by simp [pos.le]
  have e₁ : exp (u + r) - exp u ≤ exp v * r := by grw [exp_add_sub_exp_le, le, mul_comm]
  have zero D : Weil.form 0 D = 0 := by simpa using Weil.form_smul_left 0 0 D
  rw [Bundle.IsNeutral.deg_top, zero, sub_zero, zero_sub, neg_le_neg_iff, div_right_comm]
  gcongr
  grw [σ₁.le, e₁, ← bound]
  rw [mul_assoc (exp v)]
  grw [mul_sheetConductor_le γ₀ pos one, one, curve.discr_le]
  linarith only

theorem IsGaloisCurve.setup (curve : IsGaloisCurve V Q γ t S) (pos : 0 < r) (narrow : r ≤ s) (one : s ≤ 1) (hn : 0 < n)
    (depth : exp (w + r) / n ≤ s * δ) (bound : n * (exp (w + 1) * (14 + 2 * γ + 2 * edgeConstant)) ≤ b₀) :
    Setup V Q ρ t S γ s r w δ b₀ n := by
  have n₁ : (1 : ℝ) ≤ n := mod_cast hn
  have big : exp 1 ≤ 14 + 2 * γ + 2 * edgeConstant := by linarith [curve.two_le, edgeConstant_pos, exp_one_lt_three]
  have bound₁ := (le_mul_of_one_le_left (mul_nonneg (exp_pos _).le ((exp_pos _).le.trans big)) n₁).trans bound
  have low : exp (w + 2) ≤ b₀ := by grw [← bound₁, ← big, ← exp_add]; gcongr 1; linarith
  have cells k (hk : k < n * Fintype.card Gal(F/ℚ)) : (t.left ((chain G ρ S w r n).condition k)).DegGE _ :=
    curve.degGE_cell (by positivity) (lt_of_le_of_lt (b := 1) ((div_le_one (by positivity)).2
      (mod_cast (Nat.div_lt_iff_lt_mul Fintype.card_pos).2 hk)) (by norm_num)) pos (narrow.trans one) (by linarith)
      ((le_div_iff₀' (by positivity)).2 bound) _
  refine ⟨curve, pos, narrow, one, hn, depth, low, ⟨fun k hk => (cells k hk).1, ?_⟩, fun m hm => ?_⟩
  · refine le_of_eq_of_le ?_ (Finset.card_nsmul_le_sum _ _ _ fun k hk => (cells k (Finset.mem_range.1 hk)).2)
    simp [chain]; field_simp
  have hL := (isDivisor_shell (K := Gal(F/ℚ)) (w - 1) 1).smul hm
  have deg : deg (m • shell Gal(F/ℚ) (w - 1) 1) = m := by rw [deg_smul, deg_shell _ zero_le_one, mul_one]
  refine ⟨_, hL, fun x hx => by simp [shell_eq, hx.not_gt], deg, ?_⟩
  obtain lt | le := lt_or_ge m 4
  · have := curve.isCurve.isNeutral
    have := t.isNeutral
    have h := curve.degGE_cell (u := w - 1) hm lt one_pos le_rfl (by linarith) bound₁
    rw [map_smul_shell curve.isCurve.toIsPrecurve hm, map_finset_inf]
    refine ⟨finDeg_finsetInf fun κ _ => (h κ).1, le_trans ?_ (sum_deg_add_jointContact_le le_rfl fun κ => (h κ).1)⟩
    rw [jointContact_zero, add_zero]
    exact le_of_eq_of_le (by simp; field_simp) (Finset.card_nsmul_le_sum _ _ _ fun κ _ => (h κ).2)
  · have := curve.isCurve.val_eq hL
    rw [deg, max_eq_right (by linarith)] at this
    rw [CompleteMetricLattice.eq_bot_of_val_nonpos (a := S _) (by linarith), BotHomClass.map_bot]
    exact ⟨.bot, by simpa using (exp_pos _).le.trans low⟩

theorem Setup.exists_areFibres (setup : Setup V Q ρ t S γ s r w δ b₀ n) {C : ℕ} {H M ε θ : ℝ}
    (fibres : Fibres.HasFibres V G.toBundle C γ) (one : 1 ≤ H) (three : 3 ≤ M) (γM : γ ≤ M) (HM : H ≤ M) (rM : M⁻¹ ≤ r ^ 2)
    (δ₀ : 0 < δ) (depth : δ * (C * (γ + log M)) ≤ exp w) (rs : 600 * r ≤ s ^ 4) (sε : 248 * s ≤ (ε / 32) ^ 2) (ε₀ : 0 < ε)
    (ε₁ : ε ≤ 1) (θ₀ : 0 < θ) (θ₁ : θ ≤ (r * s) ^ 4) : ∃ Φ, AreFibres V ρ t S ε θ H (exp w) b₀ Φ := by
  have r₀ := setup.pos
  have narrow := setup.narrow
  have s₀ := r₀.trans_le narrow
  have s₁ : 1000 * s ≤ ε := by nlinarith only [sε, ε₀, ε₁]
  have half : r * s ≤ 1 / 2 := by nlinarith only [s₁, ε₁, narrow, s₀]
  have θ₂ : θ ≤ (r * s) ^ 2 := θ₁.trans (pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num))
  have θ₃ : θ ≤ r * s / 2 := by nlinarith only [θ₂, half, mul_pos r₀ s₀]
  have ex b x (le : b₀ ≤ b) (cheap : HasBoundedSectionHeights ρ t S H b x) : ∃ h Φ : RealFiltration G.Sub,
      ScaleBoundedFibre V ρ t S s r w δ b₀ H b x h ∧ Φ.IsBounded 1 ∧ HtLE Φ (b * H / θ) ∧ dist h Φ ≤ ε / 32 ∧
        ∀ᶠ p : ℕ in atTop, p.Prime → Agree V ρ p 1 δ ε Φ (markEta V ρ (x.truncate 1) 1 b (p * (exp w / b))) := by
    have hb := setup.scale_pos le
    obtain ⟨h, bounded, agree⟩ := exists_agree ρ (ν := exp w / b) fibres (isBounded_truncate x 1) hb (cheap.htLE.mono (by gcongr))
      three γM (by positivity) δ₀ (by rwa [mul_div_cancel₀ _ hb.ne']) r₀ (by linarith) rM
    have f : ScaleBoundedFibre V ρ t S s r w δ b₀ H b x h := ⟨cheap, le, bounded,
      Eventually.mono (isFibre_of_agree ρ hb bounded r₀ (by linarith) agree) fun _ a p prime mem => (a p prime mem).mono rs⟩
    obtain ⟨η, η₀, size⟩ : ∃ η : Λ, 0 ≤ η ∧ size η = b * H / θ :=
      ⟨(b * H / θ / log 2) • P 2, smul_nonneg (by positivity) (P.nonneg 2), by rw [size_smul, P.size_eq Nat.prime_two]; norm_num⟩
    have A₀ : 0 < b * H / θ := by positivity
    have hη : 0 < η := η₀.lt_of_ne fun e => A₀.ne' (by simp [← size, ← e])
    have near : dist h (approximant η h) ≤ ε / 32 := le_of_sq_le_sq ((setup.dist_approximant_le one f hη (by
      grw [size, ← show θ ≤ r * s by linarith]; rw [mul_div_cancel₀ _ θ₀.ne'])).trans sε) (by positivity)
    have bounded' := isBounded_approximant hη bounded
    refine ⟨h, _, f, bounded', (htLE_approximant hη h).mono ?_, near, agree.mono fun p a prime => ?_⟩
    · grw [size, pow_le_one₀ (EuclideanCone.norm_nonneg h) (norm_le_one bounded), ← sq_nonneg ‖approximant η h‖]
      linarith only [A₀]
    · have := prime.pos
      have n : ‖markEta V ρ (x.truncate 1) 1 b (p * (exp w / b))‖ ≤ 4 :=
        (norm_markEta_le V ρ _ hb (by positivity) le_rfl).trans (by linarith only [norm_le_one (isBounded_truncate x 1)])
      exact ((a prime).perturb ((norm_le_one bounded).trans (by norm_num)) ((norm_le_one bounded').trans (by norm_num)) n n).mono
        (by rw [dist_self]; linarith)
  choose! h Φ f bounded ht near agree using ex
  refine ⟨Φ, bounded _ _, ht _ _, fun le cheap => ⟨δ, agree _ _ le cheap⟩, fun {b σ x A x' τ} le cheap hA comm σ₀ σ₁ many marks => ?_⟩
  have hb := setup.scale_pos le
  have primes q (hq : q ∈ A) : q.Prime ∧ q ∉ Primes.ramified F := ⟨(hA q hq).1, (hA q hq).2.1⟩
  have w₀ : 0 ≤ Traces.weight A := Finset.sum_nonneg fun _ _ => by positivity
  have key := setup.congruent one (f b x le cheap) primes (fun q hq => f _ _ (hA q hq).2.2.1 (hA q hq).2.2.2) comm σ₀ σ₁
    (many.trans (by gcongr)) (le_trans marks (by gcongr))
  obtain ⟨a, a₀, a₁, e⟩ : ∃ a, 0 ≤ a ∧ a ≤ 1 ∧ θ = a * (r * s / 2) :=
    ⟨θ / (r * s / 2), by positivity, (div_le_one (by positivity)).2 θ₃, by field_simp⟩
  unfold MeanDefectLE at key ⊢
  calc _ ≤ ∑ q ∈ A, ∑ g, a * (defect ((r * s / 2 * (σ * b) / q) • V q g) (h b x) (τ q g • h (b / q) (x' q)) +
        size ((r * s / 2 * (σ * b) / q) • V q g) * (2 * 1 * (ε / 32 + ε / 32))) := ?_
    _ ≤ _ := ?_
  · refine Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun g _ => ?_
    obtain ⟨-, -, le', obj56⟩ := hA q hq
    have hδ : 0 ≤ (r * s / 2 * (σ * b) / q) • V q g := smul_nonneg (by positivity) (V.nonneg q g)
    rw [show θ * (σ * b) / q = a * (r * s / 2 * (σ * b) / q) by rw [e]; ring, mul_smul]
    generalize (r * s / 2 * (σ * b) / q) • V q g = η at hδ
    have := size_nonneg hδ
    have d := defect_le_defect_add hδ (norm_le_one (f b x le cheap).bounded) (norm_le_one (bounded b x le cheap))
      (norm_le_one (isBounded_perm (f _ _ le' obj56).bounded (τ q g))) (norm_le_one (isBounded_perm (bounded _ _ le' obj56) (τ q g)))
    rw [dist_smul] at d
    grw [near b x le cheap, near _ _ le' obj56] at d
    grw [← d]
    simp only [defect, size_smul]
    linarith only [mul_pairing_le_pairing_smul hδ (Φ b x) (τ q g • Φ (b / q) (x' q)) a₀ a₁]
  · simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, sum_size primes]
    grw [key, show 220 * s ≤ 7 / 8 * ε by linarith]
    rw [e]; linarith only

end FontaineMazurTheory.DeRham.Moving
