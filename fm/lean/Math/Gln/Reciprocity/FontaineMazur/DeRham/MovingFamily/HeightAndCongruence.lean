import Gln.Reciprocity.FontaineMazur.DeRham.MovingFamily.CongruentSections

noncomputable section

open Real Set MeasureTheory MetricLattice RealFiltration Discrete

namespace FontaineMazurTheory.DeRham.Moving

open Cover Registers

variable {Λ : DepthSpace} {P : PrimeDepths Λ} {G : Ground Λ} {E B : Bundle Λ}

namespace Chain

variable {W : Bundle Λ} (C : Chain E W) (t : Tensor E W B) {δ : Λ} {H e : ℝ} {A U₁ U₂ U₁' U₂' : B.Sub}

def waste (δ : Λ) (A U₁ U₂ : B.Sub) : ℝ := C.collision t δ (A ⊓ (U₁ ⊓ U₂)) + contact δ U₁ U₂ + contact δ A (U₁ ⊓ U₂)

theorem waste_sub {T : Embedding B B} (left : ∀ A, T.sub (t.left A) = t.left A) (A : E.Sub) :
    C.waste t δ (t.left A) (T.sub U₁) (T.sub U₂) = C.waste t δ (t.left A) U₁ U₂ := by
  conv_lhs => rw [← left A]
  simp only [waste, ← map_inf, C.collision_sub t left, T.contact_sub]

theorem dist_red_le (hδ : 0 ≤ δ) (h₁ : lengthMod δ U₁ U₁' ≤ e ∧ lengthMod δ U₁' U₁ ≤ e)
    (h₂ : lengthMod δ U₂ U₂' ≤ e ∧ lengthMod δ U₂' U₂ ≤ e) (A : B.Sub) (Y Y' : W.Sub) :
    C.rank * dist (Y.red δ) (Y'.red δ) ≤ 2 * (2 * e + C.waste t δ A U₁ U₂ + C.waste t δ A U₁' U₂' +
      size δ * (C.leadingTermDistance t (A ⊓ (U₁ ⊓ U₂)) Y + C.leadingTermDistance t (A ⊓ (U₁' ⊓ U₂')) Y')) := by
  have le {U₁ U₂ U₁' U₂' : B.Sub} (h₁ : lengthMod δ U₁' U₁ ≤ e) (h₂ : lengthMod δ U₂' U₂ ≤ e) :
      lengthMod δ (A ⊓ (U₁' ⊓ U₂')) (A ⊓ (U₁ ⊓ U₂)) ≤ 2 * (e + contact δ U₁ U₂ + contact δ A (U₁ ⊓ U₂)) := by
    have a := lengthMod_inf_le hδ (A ⊓ (U₁' ⊓ U₂')) A (U₁ ⊓ U₂)
    rw [lengthMod_of_le (inf_le_left : A ⊓ _ ≤ A)] at a
    linarith [lengthMod_inf_le hδ (A ⊓ (U₁' ⊓ U₂')) U₁ U₂, contact_nonneg hδ U₁ U₂, contact_nonneg hδ A (U₁ ⊓ U₂),
      lengthMod_mono (le_refl δ) (inf_le_of_right_le inf_le_left : A ⊓ (U₁' ⊓ U₂') ≤ _) (le_refl U₁),
      lengthMod_mono (le_refl δ) (inf_le_of_right_le inf_le_right : A ⊓ (U₁' ⊓ U₂') ≤ _) (le_refl U₂)]
  rw [dist_red, waste, waste]
  linarith [C.lengthMod_le t hδ (A ⊓ (U₁ ⊓ U₂)) (A ⊓ (U₁' ⊓ U₂')) Y Y', le h₁.1 h₂.1, le h₁.2 h₂.2,
    C.lengthMod_le t hδ (A ⊓ (U₁' ⊓ U₂')) (A ⊓ (U₁ ⊓ U₂)) Y' Y]

variable [B.IsNeutral] {C t} (hA : A.DegGE (-H)) (h₁ : U₁.DegGE (-H)) (h₂ : U₂.DegGE (-H))

include hA h₁ h₂

theorem degGE_inf_inf (hδ : 0 ≤ δ) : (A ⊓ (U₁ ⊓ U₂)).DegGE (contact δ U₁ U₂ + contact δ A (U₁ ⊓ U₂) - 3 * H) := by
  have f := h₁.finDeg.inf h₂.finDeg
  refine ⟨hA.finDeg.inf f, ?_⟩
  linarith [liouville h₁.finDeg h₂.finDeg hδ, liouville hA.finDeg f hδ, hA.le, h₁.le, h₂.le,
    Bundle.IsNeutral.deg_nonpos (h₁.finDeg.sup h₂.finDeg), Bundle.IsNeutral.deg_nonpos (hA.finDeg.sup f)]

theorem HeightLE.sum_waste_le (h : C.HeightLE t H) {ι : Type*} {s : Finset ι} {d : ι → Λ} (apart : Depth.Apart s d) :
    ∑ i ∈ s, C.waste t (d i) A U₁ U₂ ≤ 4 * H := by
  have := degGE_inf_inf hA h₁ h₂ apart.sum_nonneg
  rw [← neg_sub] at this
  simp only [waste, Finset.sum_add_distrib, ← contact_sum apart, ← C.collision_sum t apart]
  linarith [h.collision_le this apart.sum_nonneg]

end Chain

variable [Registers G] {F : Type} [Field F] [NumberField F] [IsGalois ℚ F] (V : PlaceDepths P (Primes.ramified F) (Primes.law F))
  (Q : Form Gal(F/ℚ)) (ρ : Gal(F/ℚ) →* LocalPerm) (t : Tensor E G.toBundle B) (S : (Pt Gal(F/ℚ) → ℝ) → E.Sub)

structure Setup (γ s r w δ b₀ : ℝ) (n : ℕ) : Prop where
  curve : IsGaloisCurve V Q γ t S
  pos : 0 < r
  narrow : r ≤ s
  le_one : s ≤ 1
  slabs : 0 < n
  depth : exp (w + r) / n ≤ s * δ
  low : exp (w + 2) ≤ b₀
  heights : (chain G ρ S w r n).HeightLE t b₀
  levels : ∀ m ≥ 0, ∃ L, IsDivisor L ∧ (∀ x, w ≤ x.u → L x = 0) ∧ deg L = m ∧ (t.left (S L)).DegGE (-b₀)

structure ScaleBoundedFibre (s r w δ b₀ H b : ℝ) (x h : RealFiltration G.Sub) : Prop extends HasBoundedSectionHeights ρ t S H b x where
  le : b₀ ≤ b
  bounded : h.IsBounded 1
  fibre : IsFibre ρ V b w r δ (s ^ 4) x h

namespace Setup

variable {V Q ρ t S} {γ s r w δ b₀ H b : ℝ} {n : ℕ} {x h : RealFiltration G.Sub} (setup : Setup V Q ρ t S γ s r w δ b₀ n)

include setup

theorem scale_pos (le : b₀ ≤ b) : 0 < b := (exp_pos _).trans_le (setup.low.trans le)

theorem rank_eq : (chain G ρ S w r n).rank = r / 4 :=
  rank_chain ρ setup.curve.isCurve.toIsPrecurve setup.slabs setup.pos.le (setup.narrow.trans setup.le_one)

theorem isNeutral : B.IsNeutral := have := setup.curve.isCurve.isNeutral; t.isNeutral

variable (one : 1 ≤ H)

include one

theorem exists_level {c : ℝ} (hc : -1 ≤ c) : ∃ L, ∀ {b x h}, ScaleBoundedFibre V ρ t S s r w δ b₀ H b x h →
    (t.left (S L)).DegGE (-(b * H)) ∧ (chain G ρ S w r n).HeightLE t (b * H) ∧
      (chain G ρ S w r n).leadingTermDistance t (behind t S L (log b) (marks ρ x)) (h.step c) ≤ r / 4 * (10 * s + jump h (3 * s) c) := by
  obtain ⟨L, hL, below, level, ht⟩ := setup.levels (3 + c + s) (by linarith [setup.pos, setup.narrow])
  refine ⟨L, fun {b x h} f => ?_⟩
  have hb := setup.scale_pos f.le
  have le : b₀ ≤ b * H := f.le.trans (le_mul_of_one_le_right hb.le one)
  have r₁ := setup.narrow.trans setup.le_one
  exact ⟨⟨ht.1, by linarith [ht.2]⟩, setup.heights.mono le, f.fibre.misfit_le setup.curve.isCurve.isWeakCurve t hb setup.pos
    setup.narrow r₁ (by linarith [(le_log_iff_exp_le hb).2 (setup.low.trans f.le)]) setup.slabs setup.depth hL below level⟩

theorem dist_approximant_le (f : ScaleBoundedFibre V ρ t S s r w δ b₀ H b x h) {η : Λ} (hη : 0 < η) (large : b * H ≤ r * s * size η) :
    dist h (approximant η h) ^ 2 ≤ 248 * s := by
  have := setup.curve.isCurve.isNeutral
  have := setup.isNeutral
  have r₀ := setup.pos
  refine (dist_approximant_sq_le G.dim_eq hη f.bounded (ε := 56 * s) (s := 3 * s) (M := 4) (by linarith [setup.narrow])
    (by norm_num) fun c hc => ?_).trans (by linarith)
  obtain ⟨L, hL⟩ := setup.exists_level one hc.1
  obtain ⟨ht, heights, fit⟩ := hL f
  have deg : (behind t S L (log b) (marks ρ x)).DegGE (-(3 * (b * H))) := by
    simpa only [contact_zero, zero_add, zero_sub, behind] using
      Chain.degGE_inf_inf ht (f.degGE (log b - 1) (by linarith)) (f.degGE (log b - 1 / 2) (by linarith)) le_rfl
  have fall := heights.fall_le deg hη f.bounded (h.step c)
  have : (b * H + 3 * (b * H)) / size η ≤ 4 * (r * s) := by rw [div_le_iff₀ (size_pos hη)]; linarith
  rw [setup.rank_eq] at fall
  exact le_of_mul_le_mul_left (by linarith) r₀

section Congruence

variable {σ : ℝ} {A : Finset ℕ} {x' h' : ℕ → RealFiltration G.Sub} {τ : ℕ → Gal(F/ℚ) → LocalPerm}
  (f : ScaleBoundedFibre V ρ t S s r w δ b₀ H b x h) (primes : ∀ q ∈ A, q.Prime ∧ q ∉ Primes.ramified F)
  (f' : ∀ q ∈ A, ScaleBoundedFibre V ρ t S s r w δ b₀ H (b / q) (x' q) (h' q))
  (comm : ∀ q ∈ A, ∀ g κ, Commute (τ q g) (ρ κ)) (σ₀ : 0 < σ) (σ₁ : σ ≤ 1)
  (many : H * (1 + ∑ q ∈ A, (q : ℝ)⁻¹) ≤ (r * s) ^ 2 * σ * Traces.weight A)
  (near : MeanDefectLE V A (σ * b) ((r * s) ^ 4) (fun _ g => (ρ g)⁻¹ • x) fun q g => τ q g • x' q)

include primes

omit setup one [Registers G] in
theorem sum_size (m : ℝ) : ∑ q ∈ A, ∑ g, size ((m / q) • V q g) = m * Traces.weight A := by
  rw [Traces.weight, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q hq => by rw [sum_size_smul V (primes q hq).1 (primes q hq).2]; ring

include f f' comm σ₀ σ₁ many near

theorem sum_dist_red_le {c : ℝ} (hc : -1 ≤ c) :
    ∑ q ∈ A, ∑ g, (dist ((h.step c).red ((r * s * (σ * b) / q) • V q g)) (((τ q g • h' q).step c).red ((r * s * (σ * b) / q) • V q g)) -
      2 * size ((r * s * (σ * b) / q) • V q g) * (jump h (3 * s) c + jump (h' q) (3 * s) c)) ≤
        104 * s * (r * s * (σ * b) * Traces.weight A) := by
  have := setup.isNeutral
  have r₀ := setup.pos
  have s₀ := r₀.trans_le setup.narrow
  have hb := setup.scale_pos f.le
  obtain ⟨L, hL⟩ := setup.exists_level one hc
  let waste η b (x : RealFiltration G.Sub) := (chain G ρ S w r n).waste t η (t.left (S L))
    (sections t S (Ico (log b - 1) (log b - 1 + 1 / 2)) (marks ρ x))
    (sections t S (Ico (log b - 1 / 2) (log b - 1 / 2 + 1 / 2)) (marks ρ x))
  have sum {b' x h} (f : ScaleBoundedFibre V ρ t S s r w δ b₀ H b' x h) (A : Finset ℕ) :
      ∑ q ∈ A, ∑ g, waste ((r * s * (σ * b) / q) • V q g) b' x ≤ 4 * (b' * H) := by
    rw [← Finset.sum_product']
    exact (hL f).2.1.sum_waste_le (hL f).1 (f.degGE _ (by linarith)) (f.degGE _ (by linarith))
      ((V.apart _).smul fun _ _ => by positivity)
  refine le_of_mul_le_mul_left (a := r / 8) ?_ (by positivity)
  calc _ ≤ ∑ q ∈ A, ∑ g, (2 * (size ((σ * b / q) • V q g) * (r * s) ^ 2 +
          defect ((σ * b / q) • V q g) ((ρ g)⁻¹ • x) (τ q g • x' q) / (r * s) ^ 2) +
        waste ((r * s * (σ * b) / q) • V q g) b x + waste ((r * s * (σ * b) / q) • V q g) (b / q) (x' q) +
        5 * r * s * size ((r * s * (σ * b) / q) • V q g)) := ?_
    _ ≤ _ := ?_
  · simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun g _ => ?_
    obtain ⟨prime, good⟩ := primes q hq
    have q₀ : (0 : ℝ) < q := mod_cast prime.pos
    have hδ : 0 ≤ (r * s * (σ * b) / q) • V q g := smul_nonneg (by positivity) (V.nonneg q g)
    obtain ⟨T, left, right⟩ := setup.curve.perm (τ q g)
    have swap κ Y : (G.perm (τ q g)).sub ((G.perm (ρ κ)⁻¹).sub Y) = (G.perm (ρ κ)⁻¹).sub ((G.perm (τ q g)).sub Y) := by
      rw [perm_perm, perm_perm, (comm q hq g κ).inv_right.eq]
    have moved I : sections t S I (marks ρ (τ q g • x' q)) = T.sub (sections t S I (marks ρ (x' q))) := by
      rw [map_sections t left right]
      congr 1; ext κ a
      simp only [Embedding.step_filt, step_marks, step_perm, apply_ite (G.perm (τ q g)).sub, swap, map_top, map_bot]
    have half (a : ℝ) (ha : a ≤ 1) := setup.curve.sections_congruent prime good ρ (m := σ * b / q) (s := r * s) (u := log b - a)
      (u' := log (b / q) - a) (x := x) (x' := τ q g • x' q) (by positivity) (by positivity) (by
        rw [exp_sub, exp_log (by positivity)]
        grw [σ₁, ha, exp_one_lt_three.le]; exact le_of_eq (by ring)) (by rw [log_div hb.ne' q₀.ne']; ring) g le_rfl
    simp only [moved, ← mul_div_assoc] at half
    have key := (chain G ρ S w r n).dist_red_le t hδ (half 1 le_rfl) (half (1 / 2) (by norm_num)) (t.left (S L)) (h.step c)
      ((τ q g • h' q).step c)
    have fit := (hL (f' q hq)).2.2
    rw [← Chain.leadingTermDistance_sub _ t left right fun _ => swap _, behind, map_inf, map_inf, left, ← step_perm] at fit
    rw [setup.rank_eq, Chain.waste_sub _ t left] at key
    have := mul_le_mul_of_nonneg_left (add_le_add (hL f).2.2 fit) (size_nonneg hδ)
    rw [behind] at this
    dsimp only [waste]
    linarith only [key, this]
  · have low : ∑ q ∈ A, ∑ g, waste ((r * s * (σ * b) / q) • V q g) (b / q) (x' q) ≤ 4 * b * H * ∑ q ∈ A, (q : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq => ?_
      have := sum (f' q hq) {q}
      rw [Finset.sum_singleton] at this
      exact this.trans_eq (by ring)
    have d : (∑ q ∈ A, ∑ g, defect ((σ * b / q) • V q g) ((ρ g)⁻¹ • x) (τ q g • x' q)) / (r * s) ^ 2 ≤
        (r * s) ^ 2 * (σ * b * Traces.weight A) := (div_le_iff₀ (by positivity)).2 (le_of_le_of_eq near (by ring))
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div, sum_size primes]
    linarith only [low, d, sum f A, mul_le_mul_of_nonneg_left many hb.le]

theorem congruent : MeanDefectLE V A (r * s / 2 * (σ * b)) (220 * s) (fun _ _ => h) fun q g => τ q g • h' q := by
  have r₀ := setup.pos
  have s₀ := r₀.trans_le setup.narrow
  have hb := setup.scale_pos f.le
  have j (y : RealFiltration G.Sub) := integrable_jump y (3 * s) (-1) 1
  have i (q : ℕ) g := (integrable_dist_red ((r * s * (σ * b) / q) • V q g) h (τ q g • h' q) (-1) 1).sub
    (((j h).add (j (h' q))).const_mul (2 * size ((r * s * (σ * b) / q) • V q g)))
  have i' q := IntervalIntegrable.sum Finset.univ fun g _ => i q g
  have i'' := IntervalIntegrable.sum A fun q _ => i' q
  simp only [Finset.sum_fn] at i' i''
  have key := intervalIntegral.integral_mono_on (by norm_num) i'' intervalIntegrable_const fun c hc =>
    setup.sum_dist_red_le one f primes f' comm σ₀ σ₁ many near hc.1
  rw [intervalIntegral.integral_finset_sum fun q _ => i' q, intervalIntegral.integral_const, smul_eq_mul] at key
  have : ∑ q ∈ A, ∑ g, (2 * defect ((r * s / 2 * (σ * b) / q) • V q g) h (τ q g • h' q) -
      12 * s * size ((r * s * (σ * b) / q) • V q g)) ≤ (1 - -1) * (104 * s * (r * s * (σ * b) * Traces.weight A)) := by
    refine le_trans (Finset.sum_le_sum fun q hq => ?_) key
    rw [intervalIntegral.integral_finset_sum fun g _ => i q g]
    refine Finset.sum_le_sum fun g _ => ?_
    have d := defect_le_integral (δ := (r * s / 2 * (σ * b) / q) • V q g) (smul_nonneg (by positivity) (V.nonneg q g)) f.bounded
      (isBounded_perm (f' q hq).bounded (τ q g))
    have : 0 ≤ size ((r * s * (σ * b) / q) • V q g) := size_nonneg (smul_nonneg (by positivity) (V.nonneg q g))
    rw [smul_smul, show 2 * (r * s / 2 * (σ * b) / q) = r * s * (σ * b) / q by ring] at d
    rw [intervalIntegral.integral_sub (integrable_dist_red ..) (((j _).add (j _)).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add (j _) (j _)]
    grw [integral_jump_le h (by positivity), integral_jump_le (h' q) (by positivity), d]
    rw [Bundle.val_top, G.dim_eq]; linarith only
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_size primes] at this
  unfold MeanDefectLE
  linarith only [this]

end Congruence

end Setup

end FontaineMazurTheory.DeRham.Moving
