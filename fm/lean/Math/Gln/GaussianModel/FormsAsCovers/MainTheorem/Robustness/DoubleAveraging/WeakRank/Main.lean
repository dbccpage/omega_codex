import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.WeakRank.GenericFibre

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Second

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply unshared HasConsts moveConsts berth relationSites spare)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od)
open scoped ENNReal NNReal

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup L n} {Λ : Type} [Ring Λ] {k : ℕ} {G : Gauge Λ}
  {a b K K' : ℚ} {M : Presentation c.R Λ k} {m : ℝ≥0} {η : ℝ}

set_option maxHeartbeats 800000

theorem along_cut {R : Type} [Sections R] (φ : R →ₒ R) (P : Formal R k) (θ) : (P.cut a θ).along φ = (P.along φ).cut a (φ θ) := by
  simp only [Formal.along, Formal.cut, image_union, image_image, Row.along, map_mul]

theorem len_cut_le {F : Type} [OpField F] {d} [NeZero d] {X : Polarised F Unit d} {M N : Presentation X.Lim Λ k} {θ x u} (fin : G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞)
    (p : (Formal.image N a θ).Fits (sections _) 0) (scalar : IsScalar θ) (pK : 0 ≤ K) (le : K ≤ K') (mx : x ∈ (sections _).sec K) (mu : u ∈ (sections _).sec (K' - K)) (t) :
    ((Formal.image N a θ).cut K x).len M G t ≤ ((Formal.image N a θ).cut K' (x * u)).len M G t := by
  have q := fits_cut p pK mx
  have q' := fits_cut p (pK.trans le) (add_sub_cancel K K' ▸ (sections _).mul_mem mx mu)
  refine len_mono fin q.gen q.rel q'.gen q'.rel (within_of_subset subset_rfl) ((within_of_subset subset_union_left).union ((rows_union.1 q'.rel).2.within q.rel ?_))
  rintro _ ⟨_, rfl, rfl⟩
  exact ⟨_, .inr ⟨_, rfl, rfl⟩, u, by simpa using mu, .inl rfl, fun _ _ => by dsimp only; rw [mul_assoc, mul_assoc, scalar.commute u]⟩

theorem image_translate (M : Presentation c.R Λ k) (a g θ) : Formal.image (translate c M g) a (c.act g θ) = (Formal.image M a θ).along (c.act g) := (Grading.along_plain _).symm

theorem moved_rows {R : Type} [Sections R] (φ : R →ₒ R) (θ x σ q : R) : ‖φ θ * ev (φ x) * od (φ σ) - φ q‖ = ‖θ * ev x * od σ - q‖ := by
  rw [← Variety.map_ev, ← Variety.map_oddEmbedding, ← map_mul, ← map_mul, ← map_sub, φ.isometry.norm_map_of_map_zero (map_zero _)]

theorem isSeeded {g v u} (h : IsSlow c G b m η M) (ma : a ∈ Icc 0 v) (mu : u ∈ (sections c.R).sec (K - v)) (e : c.Θ v * u = c.act g⁻¹ (c.Θ K)) :
    IsSeeded c (translate c M g) G b m η a K (c.act g (c.Θ a)) := by
  refine ⟨h.1, h.2, fun r => ?_, (c.act_mem g).2 (c.Θ_mem ma.1), (c.Θ_scalar a).map _, c.act g (c.Θ (v - a : ℚ) * u), (c.act_mem g).2 ?_, ?_⟩
  · obtain ⟨w, p, l, σ, m, u, e⟩ := h.3 r
    refine ⟨g, w, p, l, c.act g σ, Layer.shift_mem g m, u.map _, fun i => ?_⟩
    obtain ⟨x, m, e⟩ := e i
    exact ⟨c.act g x, Blur.ModuleRanks.Setup.mapsTo_fam (c.M.hom_emb _) m, (moved_rows (c.act g) ..).trans_le e⟩
  · rw [← sub_add_sub_cancel' v]; exact (sections c.R).mul_mem (c.Θ_mem (sub_nonneg.2 ma.2)) mu
  rw [← map_mul, ← mul_assoc, ← AddChar.map_add_eq_mul, Rat.cast_sub, add_sub_cancel, e, c.act_act, mul_inv_cancel, c.act_one]

theorem translate_len {g u} (h : IsSlow c G b m η M) (pa : 0 ≤ a) (pK : 0 ≤ K) (le : K ≤ K') (mu : u ∈ (sections c.R).sec (K' - K)) (e : c.Θ K * u = c.act g (c.Θ K')) (t) :
    letI I := Formal.image (translate c M g) a (c.act g (c.Θ a))
    I.len (translate c M g) G t = (interior c M a).len M G t ∧ (I.cut K (c.Θ K)).len (translate c M g) G t ≤ ((interior c M a).cut K' (c.Θ K')).len M G t := by
  have p := h.fitting pa le_rfl
  refine ⟨(congrArg (·.len M G t) (image_translate M a g _)).trans (len_translate h.fin p g t), (len_cut_le (M := M) (N := translate c M g) h.fin
    (fits_image _ pa ((c.act_mem g).2 (c.Θ_mem pa)) (h.2 · |>.1) le_rfl) ((c.Θ_scalar a).map (c.act g)) pK le (c.Θ_mem pK) mu t).trans_eq ?_⟩
  rw [e, image_translate, ← along_cut]; exact len_translate h.fin (fits_cut p (pK.trans le) (c.Θ_mem (pK.trans le))) g t

variable (c) in
theorem graded_sum : ∀ᶠ A : ℕ in atTop, ∃ β₀ ∈ 𝓝 (1 : c.𝔾), ∀ ε > (0 : ℝ), ∃ k₀ ≥ (1 : ℚ), ∀ k₁ ≥ (0 : ℚ), ∃ e > (0 : ℝ), ∀ β ∈ 𝓝 (1 : c.𝔾), ∀ᶠ κ : c.Cell in c.small, ∀ᶠ b : ℚ in atTop,
    ∀ 𝓓 : Finset ℚ, 𝓓.Nonempty → (∀ t ∈ 𝓓, t ∈ Icc (k₀ * b) (k₁ * b)) → ∀ ν > 0, ∀ τ ≥ 3 * k₁ * b, ∀ S > (0 : ℝ), ∀ m k, ∀ T ∈ Icc (5 * b) (6 * b), ∀ z ∈ Icc 0 (b / 2), ∀ᶠ η in 𝓝 0,
    ∀ {a v}, a ∈ Icc 0 v → A * v ≤ b / 2 → ∀ {Λ : Type} [Ring Λ] {G} {M : Presentation c.R Λ (k + 1)} {lo}, IsSlow c G (b / 2) m η M → lo ≤ b / 2 →
    IsCapped c G M a (A * v) lo ((k₁ + 7) * b) e S → ∀ g₀ ∈ β₀, ∀ᶠ l in atTop, ∀ᶠ F in atTop, ∀ᶠ 𝓢 in c.square.graded.large, ∀ Φ, IsDirect c.Q c.mem false ν τ 𝓢 Φ →
      let E i := finiteEquations (Layer.mult c.square (c.square.rels (κ.𝓒.coset l i))) F; let r := κ.ρ * ν / c.square.vol
      let B := Formal.blur (onX c) Φ (translate c M g₀) a (c.act g₀ (c.Θ a)) (T - z)
      (∀ t ∈ 𝓓, ∑ i, (B (insert ((v, v), c.square.theta (v, v)) (E i))).len M G (t - z) ≤ r * (3 * ε * S)) ∧ ∀ u ≥ 7 * b, ∀ ρ, IsWeak M G 𝓓 u ρ → ∀ μ,
        (∀ g ∈ β, ρ (((interior c M a).along (c.act (g * g₀))).twist (2 * ((T - z) / 5) + a + z)) ≤ μ) → ∑ i, ρ ((B (E i)).twist z) ≤ r * ((1 + ε) * μ + 𝓓.card * (3 * ε * S)) := by
  obtain ⟨A₁, one, h⟩ := graded c
  obtain ⟨A₂, two, divides⟩ := Grading.divides c
  refine (eventually_ge_atTop (A₂ * (A₁ + A₂))).mono fun A large => ⟨_, divides.and ((continuous_inv.tendsto' 1 1 inv_one).eventually divides), fun ε pε => ?_⟩
  clear divides
  obtain ⟨k₀, h⟩ := h ε pε
  refine ⟨2 * |k₀| + 1, by simp, fun k₁ pk => ?_⟩
  obtain ⟨C, pC, h⟩ := h (2 * k₁)
  refine ⟨ε / C, by positivity, fun β near => (h β near).mono fun κ h => ?_⟩
  filter_upwards [(tendsto_id.atTop_div_const two_pos).eventually (eventually_forall_ge_atTop.2 h)] with b h 𝓓 ne range ν pν τ top S pS m k T ⟨lo, hi⟩ z ⟨pz, lz⟩
  have pb : 0 ≤ b := by linarith only [pz, lz]
  obtain ⟨η, pη, h⟩ := h ((T - z) / 5) (by dsimp only [id]; linarith only [lo, lz, pb]) (𝓓.image (· - z)) (ne.image _) (Finset.forall_mem_image.2 fun t m =>
    ⟨by nlinarith only [(range t m).1, le_abs_self k₀, abs_nonneg k₀, lo, hi, pz, lz], by nlinarith only [(range t m).2, pk, lo, pz, lz]⟩) ν m k τ
    (by nlinarith only [top, pk, hi, pz, pb]) (ε * S) (by positivity)
  refine (eventually_le_nhds pη).mono fun η' le a v ma narrow Λ _ G M w slow low cap g₀ divides => ?_
  have pv := ma.1.trans ma.2
  obtain ⟨K, pK, K₁, K₂, K₃⟩ : ∃ K ≥ 0, A₁ * v ≤ K ∧ A₂ * v ≤ K ∧ A₂ * K ≤ A * v :=
    ⟨(A₁ + A₂ : ℕ) * v, by positivity, by gcongr; simp, by gcongr; simp, by rw [← mul_assoc, ← Nat.cast_mul]; gcongr⟩
  have lK : K ≤ A * v := (le_mul_of_one_le_left pK (Nat.one_le_cast.2 two)).trans K₃
  obtain ⟨x, mx, ex⟩ := divides.2 v K pv K₂
  obtain ⟨y, my, ey⟩ := divides.1 K _ pK K₃
  have len := translate_len slow ma.1 pK lK my ey
  refine (h (K := K) ma ⟨K₁, by linarith only [narrow, lK, lo, lz, pb]⟩ G _ (isSeeded (slow.mono (by linarith only [lo, lz, pb]) le) ma mx ex)).mono fun l h =>
    (eventually_all.2 h).mono fun F h => (eventually_all.2 h).mono fun 𝓢 h Φ direct => ?_
  replace h (i) := h i Φ direct
  rw [mul_div_cancel₀ _ (by simp : (5 : ℚ) ≠ 0)] at h
  have some : κ.𝓒.index l ≠ 0 := let ⟨_, _, e, _⟩ := κ.𝓒.cosets (bot_le (a := l)); by simp [e, κ.𝓒.index_bot]
  have pr := (div_pos (mul_pos κ.ρ_pos pν) c.square.vol_pos).le
  have err : letI I := Formal.image (translate c M g₀) a (c.act g₀ (c.Θ a))
      ε * I.len (translate c M g₀) G ((T - z) / 5) + C * (I.cut K (c.Θ K)).len (translate c M g₀) G (3 * ((T - z) / 5)) + ε * S ≤ 3 * ε * S := by
    grw [(len _).1, (len _).2]
    have := mul_nonneg pk pb
    grw [cap.len _ (by constructor <;> linarith only [lo, hi, pz, lz, low, this]), cap.edge _ (by constructor <;> linarith only [lo, hi, pz, lz, low, this]), ← mul_assoc,
      mul_div_cancel₀ _ pC.ne']
    exact le_of_eq (by ring)
  refine ⟨fun t m => sum_le_of_each some fun i => ((h i).mixed _ (Finset.mem_image_of_mem _ m)).trans (mul_le_mul_of_nonneg_left err pr),
    fun u le ρ weak μ bound => sum_le_of_each some fun i => ?_⟩
  replace weak := weak.twist pz
  have := (h i).rank (u := u - z) (ρ := fun P => ρ (P.twist z)) (by linarith only [le, hi, pz, lz]) ⟨weak.1, weak.2, weak.3, weak.4, weak.5, weak.6⟩ μ fun g m => by
    rw [image_translate]
    simpa only [Formal.twist, Formal.along, image_image, Row.along, c.act_act, add_assoc] using bound g m
  rw [Finset.card_image_of_injective _ sub_left_injective] at this
  exact this.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left err (Nat.cast_nonneg _))) pr)

variable (c) in
theorem gradesMoved : GradesMoved c := (graded_sum c).mono fun _ => .imp fun _ => .imp_right fun h ε pε => (h ε pε).imp fun _ => .imp_right fun h k₁ pk => (h k₁ pk).imp fun _ =>
  .imp_right fun h β near => (h β near).mono fun _ h => h.mono fun _ h 𝓓 ne range ν pν τ top S pS m k T mT z mz => (h 𝓓 ne range ν pν τ top S pS m k T mT z mz).mono
    fun _ h _ _ ma narrow _ _ _ _ _ slow low cap g mg => (h ma narrow slow low cap g mg).mono fun _ h => h.mono fun _ h => h.mono fun _ h Φ is u le _ bracket j =>
      (h Φ is).2 u le _ (.of_bracket slow.fin bracket j)

end FormsAsCovers.Summit.Robustness.Second
