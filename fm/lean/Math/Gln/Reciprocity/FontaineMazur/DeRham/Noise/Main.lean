import Gln.Reciprocity.FontaineMazur.DeRham.Noise.TruncatedNoise

noncomputable section

open Filter Real Set CatZeroCone FontaineMazurTheory.Registers FontaineMazurTheory.Registers.Point FontaineMazurTheory.DeRham.Tate
open scoped NNReal

namespace FontaineMazurTheory.DeRham.TruncatedTateFiltrationsNoise

variable (ℓ : ℕ) [Fact ℓ.Prime] (ι : Type) [Fintype ι] {k : ℕ}

theorem eventually_lift_bound_of_hasTate (hk : 0 < k) (C₁ C₂ : ℝ) : ∀ᶠ C : ℝ in atTop, ∀ {Λ : DepthSpace} {G : Ground Λ} [Registers G]
    {P : PrimeDepths Λ} {K V : Type} [AddCommGroup V] [Finite V] {σ : K → Equiv.Perm V} {cost loss} {w a : ℕ},
    HasTate (G := G) P ℓ loss ι w C₁ → Compares cost σ loss w (ℓ ^ a) k C₂ →
    ∀ {n D μ₀ : ℝ}, C₁ ≤ n → 1 ≤ n → n ≤ D → D ≤ exp n → 0 < a → a ≤ exp n → 0 < μ₀ →
    ∃ (M : ℕ) (_ : NeZero M) (Y : ℝ → Point G (ι → ZMod M)), IsTate P w C₁ n D (Icc (k * μ₀) (exp n * (k * μ₀))) Y ∧
      ∀ μ ∈ Icc μ₀ (exp n * μ₀), ∀ ξ, sheetMarks (fun κ => (σ κ).prodCongr (.refl _))
        (lift (seed ξ) ((k : ℝ≥0) • Y (k * μ))) ∈ cost μ (C * D * μ) := by
  filter_upwards [eventually_ge_atTop (k ^ 2 * C₁ + |C₂| * (1 + C₁ ^ 2 + Nat.card ι * (1 + |C₁|)))]
    with C hC Λ G _ P K V _ _ σ cost loss w a tate compares n D μ₀ large hn le le' ha ha' pos
  obtain ⟨M, _, Y, coprime, hY, small⟩ := tate large le le' (show 0 < k * μ₀ by positivity)
  refine ⟨M, ‹_›, Y, hY, fun μ h ξ => ?_⟩
  have mem := mul_mem_range k h
  have hμ := pos.trans_le h.1
  have hD : 0 < D := by linarith
  refine compares.mem ξ (coprime.pow_left a) (hY.dependsOnVar _ mem) (hY.htLE _ mem) hμ (small _ mem a ha ha') ?_
  have norm : ‖Y (k * μ)‖ ^ 2 ≤ C₁ ^ 2 * D := by
    have := EuclideanCone.norm_nonneg (Y (k * μ))
    grw [hY.norm_le _ mem, mul_pow, sq_sqrt (by linarith), le]
  have : 1 + ‖Y (k * μ)‖ ^ 2 + log (Nat.card (ι → ZMod M)) ≤ (1 + C₁ ^ 2 + Nat.card ι * (1 + |C₁|)) * D := by
    linarith [log_card_seeds_le hY (by linarith) le]
  grw [le_abs_self C₂, this, ← hC]
  linarith

theorem exists_truncatedTateFamily (hk : 0 < k) (C₁ C₂ : ℝ) : ∃ C > (0 : ℝ), ∀ {Λ : DepthSpace} {G : Ground Λ} [Registers G]
    {P : PrimeDepths Λ} {K V : Type} [AddCommGroup V] [Finite V] {σ : K → Equiv.Perm V} {cost loss} {w a : ℕ},
    HasTate (G := G) P ℓ loss ι w C₁ → Compares cost σ loss w (ℓ ^ a) k C₂ → (∃ j, Nat.card V = ℓ ^ j) →
    ∀ {n D μ₀ : ℝ}, C ≤ n → n ≤ D → D ≤ exp n → 0 < a → a ≤ exp n → log (Nat.card V) ≤ exp n → 0 < μ₀ →
    ∀ ξ : ι → V, ∃ x : ℝ → Point G V, IsTruncatedTateFamilyNoise P ξ w C n D (Icc μ₀ (exp n * μ₀)) x ∧
      ∀ μ ∈ Icc μ₀ (exp n * μ₀), sheetMarks σ (x μ) ∈ cost μ (C * D * μ) := by
  obtain ⟨C, one, c₁, c₂, cheap, noise⟩ := ((eventually_ge_atTop (1 : ℝ)).and <| (eventually_ge_atTop C₁).and <|
    (eventually_ge_atTop (ℓ : ℝ)).and <| (eventually_lift_bound_of_hasTate ℓ ι hk C₁ C₂).and (eventually_isTruncatedTateFamilyNoise ι hk C₁)).exists
  refine ⟨C, by linarith, ?_⟩
  rintro Λ G _ P K V _ _ σ cost loss w a tate compares ⟨j, hj⟩ n D μ₀ hn le le' ha ha' card pos ξ
  obtain ⟨M, _, Y, hY, mem⟩ := cheap tate compares (c₁.trans hn) (one.trans hn) le le' ha ha' pos
  refine ⟨_, noise hY (one.trans hn) le pos card (fun p prime dvd => ?_) ξ, fun μ h => ?_⟩
  · rw [(Nat.prime_dvd_prime_iff_eq prime (Fact.out (p := ℓ.Prime))).1 (prime.dvd_of_dvd_pow (hj ▸ dvd))]
    linarith
  · have hS := compares.isSublevelCostSetOfMarks μ (pos.trans_le h.1) (C * D * μ)
    exact hS.add (u := block G V (-1)) (hS.project (mem μ h ξ)) (htLE_point _) fun _ => G.points.relabel_neg _

theorem exists_near_bounded_of_hasTate (hk : 0 < k) (C₁ C₂ : ℝ) : ∃ C > (0 : ℝ), ∀ {Λ : DepthSpace} {G : Ground Λ} [Registers G]
    {P : PrimeDepths Λ} {K V : Type} [AddCommGroup V] [Finite V] {σ : K → Equiv.Perm V} {cost loss} {w a : ℕ},
    HasTate (G := G) P ℓ loss ι w C₁ → Compares cost σ loss w (ℓ ^ a) k C₂ →
    ∀ {D μ : ℝ} {ξ : ι → V}, C ≤ D → 0 < a → a ≤ D → 0 < μ → (∀ v, v ∈ Integral.seeds ξ (exp D)) →
    ∀ {y : Point G V}, OnVar y → HtLE y.filt 0 → ∃ y' : Point G V, sheetMarks σ y' ∈ cost μ (C * D * μ) ∧
      dist y' y ≤ G.points.move (Traces.shear id) (sum y (G.points.whole V)) + C * √(log D) := by
  obtain ⟨C, one, c₁, c₂, cheap⟩ := ((eventually_ge_atTop (exp 1)).and <| (eventually_ge_atTop (exp C₁)).and <|
    (eventually_ge_atTop (k * C₁ + 2 * √(log (Nat.card (ι → Fin 3))))).and (eventually_lift_bound_of_hasTate ℓ ι hk C₁ C₂)).exists
  refine ⟨C, (exp_pos 1).trans_le one, ?_⟩
  intro Λ G _ P K V _ _ σ cost loss w a tate compares D μ ξ large ha ha' pos all y on ht
  have hD := ((exp_pos 1).trans_le one).trans_le large
  have hn := (le_log_iff_exp_le hD).2 (one.trans large)
  obtain ⟨M, _, Y, hY, mem⟩ := cheap tate compares ((le_log_iff_exp_le hD).2 (c₁.trans large)) hn (log_le_self hD.le)
    (exp_log hD).ge ha (ha'.trans (exp_log hD).ge) pos
  have h : μ ∈ Icc μ (exp (log D) * μ) := ⟨le_rfl, le_mul_of_one_le_left pos.le (one_le_exp (by linarith))⟩
  obtain ⟨d, hd⟩ := exists_graph G.points (seed ξ) ((k : ℝ≥0) • Y (k * μ)) _ fun v => absorbs_seed (exp_le_side hY) (all v)
  have hS := compares.isSublevelCostSetOfMarks μ pos (C * D * μ)
  have graph := hS.project <| hS.add_right (u := block G _ 1) (hS.relabel (hS.sum_zero V (mem μ h ξ))
    (τ := fun κ => ((σ κ).prodCongr (.refl V)).prodCongr (.refl _)) (control d) fun _ _ => rfl) (htLE_point _)
  refine ⟨_, hS.project (hS.add_right (u := block G V (-1)) (hS.add_right graph ht) (htLE_point _)),
    (dist_carried_le G.points _ on.controls).trans ?_⟩
  rw [add_comm]
  refine add_le_add le_rfl (hd.trans ?_)
  grw [EuclideanCone.norm_smul, NNReal.coe_natCast, hY.norm_le _ (mul_mem_range k h), ← c₂]
  nlinarith [one_le_sqrt.2 hn, sqrt_nonneg (log (Nat.card (ι → Fin 3)))]

end FontaineMazurTheory.DeRham.TruncatedTateFiltrationsNoise
