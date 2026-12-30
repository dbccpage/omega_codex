import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Functions.TaylorRank
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Functions.FibreKernel

noncomputable section
namespace RankTwoForms.Integers.Orbits.Cover
open GaussianFoundations GaussianFoundations.Galois Maass Planes Leaf Lin.Sub Filter Topology Finset MeasureTheory
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {F : Lin} [Tensor F] {𝒜 : Polys τ F} {ι : Type} [Finite ι] {b ξ l γ σ : ℝ} {v : ℕ} {i : ℕ × ℝ}

theorem Fits.rk_le {𝔸 : Type} [Zero 𝔸] [Infinite 𝔸] {Z : Cover 𝒜 𝔸} {Γ : F.Sub (Fin v × ι)} {X} (f : Z.Fits i ξ Γ X) (z : 0 < i.1 ∧ 0 < i.2 ∧ i.2 ≤ v)
    (o : ∀ θ a, On 𝒜.sitesᶜ (X θ a)) (h : ∀ᶠ a in cofinite, ∀ θ, rk (X θ a) ≤ l) (p : 0 ≤ ξ) : rk Γ ≤ v * (l + ξ) + i.2 * Nat.card ι := by
  have l0 : 0 ≤ l := h.exists.elim fun _ h => (rk_nonneg _).trans (h 0)
  obtain ⟨s, hs, n⟩ := (frequently_cofinite_iff_infinite.1 (h.and (f.and (eventually_cofinite_ne 0))).frequently).exists_subset_card_eq ⌊v / i.2⌋₊
  have k₁ := (le_div_iff₀ z.2.1).1 (Nat.floor_le (div_nonneg v.cast_nonneg z.2.1.le))
  have k₂ := (div_lt_iff₀ z.2.1).1 (Nat.lt_floor_add_one (v / i.2))
  rw [← n] at k₁ k₂
  have := Z.rk_le_cells (Γ := Γ) (m := 0) o (empty_subset _) (Subset.refl (range i.1)) (by simp) ⟨z.2.1.le, z.2.2⟩ (fun _ m => (hs m).2.2)
    (by simpa [mul_div_cancel₀, z.1.ne'] using k₁) (by simp) (fun _ m => (hs m).2.1) fun _ m _ _ => (hs m).1 _
  rw [card_range, ← mul_assoc (i.1 : ℝ), mul_div_cancel₀ _ (mod_cast z.1.ne'), zero_div] at this
  nlinarith [mul_le_mul_of_nonneg_right k₁ (add_nonneg l0 p), mul_le_mul_of_nonneg_right k₂.le (Nat.card ι).cast_nonneg]

variable {Z : Cover 𝒜 Qbar} {A : Pt → F.Sub Unit} {J : Jet F Unit}

theorem Standard.fits (s : Z.Standard) {Γ : F.Sub (Fin v × Unit)} (z : 0 < i.1 ∧ 0 < i.2 ∧ i.2 ≤ v) (o : ∀ z, On 𝒜.sitesᶜ (A z)) (p : 0 < γ)
    (h : ∀ᶠ z in generic, exc Γ ((𝒜.kernel (Fin v) v z.2 i.2).left _ ⊔ (A z).right _) ≤ γ ^ 2 * i.2) (φ : Angle) :
    Z.Fits i (2 * γ) Γ fun θ a => A (θ + φ, a) := by
  filter_upwards [eventually_most.1 h] with a h
  obtain ⟨t, -, c, k⟩ := exists_greedy (fun _ => True) ⊤ (fun θ => A (θ, a)) p
  have off (t : Finset _) : On 𝒜.sitesᶜ (t.inf fun θ => A (θ, a)) := Class.finsetInf _ fun _ _ => o _
  have (t : Finset Angle) : exc Γ (Z.cond v a i.1 i.2 fun _ => t.inf fun θ => A (θ, a)) ≤ #t * (γ ^ 2 * i.2) := by
    induction t using cons_induction with
    | empty => simp [glue, excess_eq_zero₂.2 le_top]
    | cons θ t _ k =>
      rw [inf_cons, Z.cond_inf (fun _ => o _) fun _ => off t, card_cons, Nat.cast_succ, add_one_mul, add_comm]
      exact (excess_inf_le₂ ..).trans (add_le_add ((excess_mono₃ le_rfl (Finset.le_inf fun r m =>
        sup_le_sup_right (left_mono (s.zeros_le a (mem_range.1 m) z.2.1.le z.2.2)) _)).trans (h θ)) k)
  refine (excess_triangle₄ ..).trans ((add_le_add (this t) ((Z.excess_cond_le_mul_avg (fun _ => off t) (fun _ => o _) z.1 z.2.1.le z.2.2).trans
    (mul_le_mul_of_nonneg_left (avg_le (c := γ) z.1 fun θ _ => by simpa using k _ trivial) z.2.1.le))).trans ?_)
  rw [Nat.card_unique, Nat.cast_one] at c
  linarith [mul_le_mul_of_nonneg_right c (mul_pos p z.2.1).le]

theorem Taylor.share (h : Z.Taylor b A J) (s : Z.Standard) (p : 0 < γ) (v : ℕ) : ∀ᶠ ε in 𝓝[>] 0, ∀ Γ : F.Sub (Fin v × Unit),
    (∀ᶠ z in generic, exc Γ ((𝒜.kernel (Fin v) v z.2 ε).left _ ⊔ (A z).right _) ≤ (γ ^ 2) ^ 2 * ε) → ∫ θ, exc Γ (J v θ) ≤ v * (8 * γ) + b / γ := by
  have b0 := h.sections.nonneg
  obtain rfl | v0 := v.eq_zero_or_pos
  · exact .of_forall fun _ Γ _ => (integral_nonpos fun _ => (excess_le_rk₂ ..).trans ((rk_le_card _).trans (by simp))).trans (by positivity)
  have v1 : (1 : ℝ) ≤ v := mod_cast v0
  have q := pow_pos p 2; have cJ := h.continuous v
  obtain ⟨δ, δ0, near⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous cJ) γ p
  obtain ⟨N, -, fin, net⟩ := finite_cover_balls_of_compact (isCompact_univ (X := Angle)) δ0
  obtain ⟨d, k⟩ := (eventually_grid.1 ((fin.eventually_all.2 fun φ _ => (h.inside φ).out v v0 _ q).and
    ((eventually_fine v0).and (tendsto_order.eventually (eventually_small 1 q))))).exists
  filter_upwards [k] with ε ⟨k, z, _, small⟩ Γ f
  let H (φ : Angle) := Z.glue v 0 d v fun θ => J v (θ + φ)
  have one φ (m : φ ∈ N) : exc Γ (H φ) ≤ γ * (6 * v * γ + b / γ) := by
    obtain ⟨Δ, g, r, l, -⟩ := k φ m
    have g := (s.fits (i := (d, ε)) z h.sections.off q f φ).sup g
    simp only [sup_idem] at g
    have := g.rk_le (l := (rankOf fun z => A (z.1 + φ, z.2)) + γ ^ 2) z (fun _ _ => h.sections.off _)
      ((eventually_most.1 ((h.inside φ).tendsto.eventually_le_const (lt_add_of_pos_right _ q))).mono fun _ k θ => k θ) (by positivity)
    refine (excess_mono₃ le_rfl l).trans ?_
    rw [exc, mul_add, mul_div_cancel₀ _ p.ne']; rw [Nat.card_unique, Nat.cast_one] at this; linarith [mul_le_mul_of_nonneg_right v1 q.le]
  obtain ⟨t, m, c, low⟩ := exists_greedy (· ∈ N) ⊤ H (δ := γ * v) (by positivity)
  let X (t : Finset Angle) (θ : Adele) := t.inf fun φ => J v (θ + φ)
  have ⟨pure, e⟩ : (∀ θ, Pure (Z.ring v) (X t θ)) ∧ t.inf H = Z.glue v 0 d v (X t) := by
    clear m c low
    induction t using cons_induction with
    | empty => exact ⟨fun _ _ _ _ _ => trivial, by simp [X, glue]⟩
    | cons φ t _ k => simp only [X, inf_cons] at k ⊢; exact ⟨fun θ => (h.pure _ _).inf (k.1 θ), by rw [Z.marked_inf (fun _ => h.pure _ _) k.1, k.2]⟩
  have mean {Y : Angle → Adele → _} (c : ∀ θ, Continuous (Y · θ)) (p : ∀ φ θ, Pure (Z.ring v) (Y φ θ)) :
      ∫ φ, exc (t.inf H) (Z.glue v 0 d v (Y φ)) = avg d fun θ => ∫ φ, exc (X t θ) (Y φ θ) := by
    simp only [e, Z.excess_glue_eq_avg_of_pure pure (p _) z.1, avg, integral_div]; rw [integral_finsetSum _ fun _ _ => integrable_circle]
  have : ∫ θ, exc (t.inf H) (J v θ) ≤ γ * v + γ := by
    have a := mean (Y := fun φ _ => J v φ) (fun _ => cJ) fun _ _ => h.pure _ _
    have b := mean (Y := fun φ θ => J v (θ + φ)) (by fun_prop) fun _ _ => h.pure _ _
    simp only [Z.marked_const (h.pure _ _) z.1, fun θ : Adele => integral_add_left_eq_self (μ := volume) (fun φ => exc (X t θ) (J v φ)) θ] at a b
    rw [a, ← b]
    refine (integral_mono_of_nonneg (.of_forall fun _ => exc_nonneg ..) (integrable_const (γ * v + γ)) (.of_forall fun φ => ?_)).trans (by simp [measureReal_def])
    obtain ⟨ψ, n, l⟩ := Set.mem_iUnion₂.1 (net (Set.mem_univ φ))
    exact (excess_triangle₄ _ (H ψ) _).trans (add_le_add (by simpa using low ψ n) ((Z.excess_glue_eq_avg_of_pure (fun _ => h.pure _ _) (fun _ => h.pure _ _) z.1).trans_le
      (avg_le z.1 fun θ _ => (excess_le_dist₂ ..).trans (near (by simpa [dist_comm] using l)).le)))
  have c : #t * γ ≤ 1 := le_of_mul_le_mul_right (a := (v : ℝ)) (by simpa [mul_assoc] using c) (by positivity)
  have first := (excess_finsetInf_right_le_sum t Γ H).trans (sum_le_sum fun φ n => one φ (m φ n))
  rw [sum_const, nsmul_eq_mul, ← mul_assoc] at first
  refine (integral_mono (g := fun θ => exc Γ (t.inf H) + exc (t.inf H) (J v θ)) integrable_circle integrable_circle fun _ => excess_triangle₄ ..).trans ?_
  rw [integral_add (integrable_const _) integrable_circle]
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  linarith [first.trans (mul_le_of_le_one_left (by positivity) c), mul_le_mul_of_nonneg_right v1 p.le]

end RankTwoForms.Integers.Orbits.Cover
