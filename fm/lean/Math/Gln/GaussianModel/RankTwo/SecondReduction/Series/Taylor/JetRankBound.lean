import Gln.GaussianModel.RankTwo.SecondReduction.Series.Taylor.DistantValues
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Taylor.BoxTiling

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places Maass Lin.Sub Filter Topology MeasureTheory Real ValuedField Square

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] {W : AllFields τ L}
  (Φ : HugePrime Q W) (F : Q.Factor) {ι : Type} [Finite ι] {θ δ ε ℓ h : ℝ} {ψ : Posn → ℝ}

theorem Taylor.eventually_small {f : ℝ → ℝ} {c : ℝ} (h : f 0 < c) (k : Continuous f := by fun_prop) : ∀ᶠ x in 𝓝[>] 0, f x < c :=
  nhdsWithin_le_nhds ((k.tendsto 0).eventually_lt_const h)

theorem Taylor.exists_small (f : ℝ → ℝ) {c : ℝ} (h : f 0 < c) (k : Continuous f := by fun_prop) : ∃ x > 0, f x < c :=
  (eventually_mem_nhdsWithin.and (eventually_small h k)).exists

theorem Taylor.le_of_small {a b : ℝ} (c : ℝ) (h : ∀ δ > 0, a ≤ b + c * δ) : a ≤ b := le_of_forall_gt fun _ l =>
  have ⟨δ, d, k⟩ := exists_small (b + c * ·) (by simpa using l); (h δ d).trans_lt k

theorem Taylor.exists_modulus (p : Profile ψ) (c : Continuous ψ) (d : 0 < δ) : ∃ m > 0, ∀ x y, dist x y ≤ m → |ψ x - ψ y| ≤ δ :=
  Metric.uniformContinuous_iff_le.1 (p.compact.uniformContinuous_of_continuous c) δ d

open Taylor

omit [Q.Crossings] in
theorem Taylor.width_mul_excess_le_integral_of_boxes {g : Posn → ℝ} (U : L.Sub ι) (p : Profile ψ) (l : 0 < ℓ) (i : Integrable g) (z : 0 ≤ g)
    (h : ∀ u, F.width * exc U ((F.K ((boxAt u ℓ).indicator ψ)).pow ι) ≤ ℓ * g u) :
    F.width * exc U ((F.K ψ).pow ι) ≤ (1 + sideOf ℓ) ^ boxDim * ∫ u, g u := by
  have w := F.width_pos; have a := sideOf_pos l
  obtain ⟨r, -, near⟩ := p.exists_bound
  obtain ⟨n, n0, lo, hi⟩ : ∃ n : ℕ, 0 < n ∧ (sideOf ℓ)⁻¹ ≤ n ∧ n < (sideOf ℓ)⁻¹ + 1 := ⟨_, by positivity, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have b : 0 < (n : ℝ)⁻¹ := by positivity
  have small := (volOf_mono b.le (inv_le_of_inv_le₀ a lo)).trans_eq (volOf_sideOf l.le)
  have large : ℓ ≤ (1 + sideOf ℓ) ^ boxDim * volOf (n : ℝ)⁻¹ :=
    ((sideOf_le_iff (by positivity)).1 (by field_simp at hi ⊢; linarith)).trans (volOf_mul_le b.le (by linarith))
  have := le_integral_of_covers (c := F.width * exc U ((F.K ψ).pow ι)) r n0 (i.const_mul ℓ) (fun u => mul_nonneg l.le (z u)) fun s y cover => by
    have q (s : Finset Posn) := p.indicator (s.measurableSet_biUnion fun x _ => measurableSet_boxAt (ξ := y + x) (ℓ := ℓ))
    grw [← F.K_anti_ae p (q s) (cover.mono fun σ k => Set.le_indicator_apply (fun _ => le_rfl) fun n => le_of_eq <| by_contra fun e =>
      n (Set.iUnion₂_mono (fun _ _ => boxAt_mono small) (k (σ.abs_fst_le.trans (near σ e).le))))]
    clear cover
    induction s using Finset.cons_induction with
    | empty => simp [← Pi.zero_def, exc]
    | cons x s _ k =>
      have e (A B : Set Posn) : (A ∪ B).indicator ψ = A.indicator ψ ⊔ B.indicator ψ := by
        classical
        ext σ; have := p.nonneg σ; simp only [Pi.sup_apply, Set.indicator_apply]; grind
      simp only [Finset.mem_cons, Set.iUnion_iUnion_eq_or_left]
      grw [e, F.K_sup (p.indicator measurableSet_boxAt) (q s), pow_inf, excess_inf_le₂, mul_add, h, k, Finset.sum_cons]
  have k := integral_nonneg (μ := volume) z
  rw [integral_const_mul] at this
  exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_right large k]) (volOf_pos b)

namespace HugePrime

theorem outside_bot (α) (U : L.Sub ι) {u} (p : 0 < ψ u) :
    Φ.outside F ψ α U ⊥ u = ψ u * (F.width / mass α * excMod (Φ.unit * (ψ u * exp u.1)) (Φ.old U) ((Φ.probe F α u).pow ι)) := by
  rw [outside, bot_sup_eq, excMod, depth, mul_comm (ψ u) (exp u.1), ← mul_assoc Φ.unit]; field

theorem tendsto_reductionRankModulo_strip (U : L.Sub ι) (u ℓ h) (p : 0 < θ) : Tendsto (fun i => Q.reductionRankModulo (Φ.p i, Φ.v i) θ U ((F.K (strip (u + (Φ.p i).frob) ℓ h)).pow ι))
    Φ.𝒰 (𝓝 (excMod (Φ.unit * θ) (Φ.old U) ((Φ.probe F (strip 0 ℓ h) u).pow ι))) := by
  have := Φ.tendsto_reductionRankModulo (fun _ => U) (fun i => (F.K (shift (u + (Φ.p i).frob) (strip 0 ℓ h))).pow ι) p
  rw [Φ.limit.lim_pow] at this; exact this.congr (by simp)

theorem far_image (U : L.Sub ι) (u : Posn) (e : ε ≤ 1 / 2) (long : 0 < ℓ) (short : sideOf ℓ ≤ ε) (pos : 0 < h) (thin : h ≤ ε * θ) (wide : ℓ * (θ + h) ≤ F.width) :
    F.jets (strip u ℓ θ) U ⊥ ≤ F.width / (ℓ * h) * excMod (Φ.unit * (θ * exp u.1)) (Φ.old U) ((Φ.probe F (strip 0 ℓ h) u).pow ι) + 4 * Nat.card ι * ε := by
  have := (sideOf_pos long).trans_le short
  have s : F.Scales ε 0 ℓ θ h ⌈θ / (ε * h)⌉₊ := ⟨.zero, e, long, short, pos, thin, (div_le_iff₀' (by positivity)).1 (Nat.le_ceil _), by simpa⟩
  have z := (F.tendsto_layerLoss (P := ⊤) (U := U) (τ := h * exp u.1 / 2) (χ := 0) (ψ := strip u ℓ θ) (N := ⌈θ / (ε * h)⌉₊) le_top trivial (by positivity)).comp Φ.huge
  have t := (((Φ.tendsto_reductionRankModulo_strip F U u ℓ h (mul_pos s.thick (exp_pos u.1))).const_mul (F.width / (ℓ * h))).add_const (4 * Nat.card ι * ε)).add z
  rw [add_zero] at t; refine ge_of_tendsto t (Φ.eventually_unit.mono fun i p => ?_)
  have m : min u.1 (u.1 + log (Φ.p i : ℕ)) = u.1 := by simp [(log_prime_pos _).le]
  simpa [m] using s.far_image (U := U) (t := u + (Φ.p i).frob) (ξ := u) (n := 1) (τ := h * exp u.1 / 2) p (by simp) one_ne_zero (by simp [m]; linarith) (by simp)

theorem outside_K (p : Profile ψ) (c : Continuous ψ) (e : 0 < ε) : ∀ᶠ α in shortThinStrips, ∀ u, Φ.outside F ψ α ((F.K ψ).pow ι) ⊥ u ≤ ε := by
  obtain ⟨δ, d, small⟩ := exists_small (fun δ => Nat.card ι * (2 * δ)) (c := ε) (by simpa)
  obtain ⟨m, m0, mod⟩ := exists_modulus p c d
  refine (eventually_isProfileOfMassLeWidth F).mp (eventually_thinStripFilter_iff.2 ⟨min m δ, by positivity, fun ℓ h l lm h0 hd a u => ?_⟩)
  rw [le_min_iff] at lm hd
  rcases le_or_gt (ψ u) (2 * δ) with k | k
  · grw [Φ.outside_le_card a (Class.bot _) (p.nonneg u), k, small]
  have t : 0 < ψ u - δ - h := by linarith
  grw [Φ.outside_le_add_depth (ψ := fun _ => ψ u - δ - h) a (Class.bot _), Φ.outside_bot (ψ := fun _ => ψ u - δ - h) F _ _ t,
    tendsto_nhds_unique (b := 0) (Φ.tendsto_reductionRankModulo_strip F ((F.K ψ).pow ι) u ℓ h (mul_pos t (exp_pos u.1))), abs_of_nonneg (by linarith)]
  · nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.card ι)]
  refine tendsto_const_nhds.congr' (Φ.eventually_unit.mono fun i v => le_antisymm (by simp [mul_nonneg]) ?_)
  have z := F.reductionRankModulo_strips (t := u + (Φ.p i).frob) (ξ := u) (n := 1) (ℓ := ℓ) (θ := ψ u - δ) v (by simp) .zero h0.le (by linarith)
  rw [min_eq_left (by simp [(log_prime_pos _).le]), zero_add, zero_add] at z
  dsimp only; grw [reductionRankModulo_pow, F.K_anti (profile_strip (ξ := u) (ℓ := ℓ) (h := ψ u - δ) (by linarith)) p, z, mul_zero]
  intro σ; have := mod σ u; have := p.nonneg σ; have := dist_lt_of_mem_boxAt (σ := σ) (ξ := u) (ℓ := ℓ)
  by_cases k : σ ∈ boxAt u ℓ <;> simp only [strip_of_mem, strip_of_notMem, k, not_false_eq_true] <;> grind

theorem excess_le_integral_of_continuous (p : Profile ψ) (c : Continuous ψ) (e : 0 < ε) : ∀ᶠ α in shortThinStrips, ∀ (U : L.Sub ι) (g : Posn → ℝ), Integrable g →
    (∀ u, Φ.outside F ψ α U ⊥ u ≤ g u) → F.width * exc U ((F.K ψ).pow ι) ≤ (∫ u, g u) + ε := by
  obtain ⟨r, r0, s⟩ := p.exists_bound
  obtain ⟨M, top⟩ := c.bddAbove_range_of_hasCompactSupport p.compact
  let B := Metric.closedBall (0 : Posn) (r + 1)
  obtain ⟨δ, d, small⟩ := exists_small (fun δ => volume.real B * ((Nat.card ι + 1) * δ) + δ) (c := ε) (by simpa)
  obtain ⟨m, m0, mod⟩ := exists_modulus p c d
  have w := F.width_pos
  obtain ⟨η, (n : 0 < η), half, ηm, err, fit, wide⟩ := (eventually_mem_nhdsWithin.and <| (eventually_small (f := fun η => η) one_half_pos).and <|
    (eventually_small (f := fun η => η) m0).and <| (eventually_small (f := fun η => (M + δ) * (4 * Nat.card ι * η)) (c := δ) (by simpa)).and <|
    (eventually_small (f := fun η => ((1 + η) ^ boxDim - 1) * (F.width * Nat.card ι)) (c := δ) (by simpa)).and <|
    eventually_small (f := fun η => η * (M + δ + η)) (c := F.width) (by simpa)).exists
  refine (eventually_isProfileOfMassLeWidth F).mp (eventually_thinStripFilter_iff.2 ⟨min η (η * δ), by positivity, fun ℓ h l lm h0 hd a U g i b => ?_⟩)
  rw [le_min_iff] at lm hd
  let f := B.indicator fun _ => (Nat.card ι + 1) * δ
  have j : Integrable f := (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  have pos : 0 ≤ g + f := fun u => add_nonneg ((Φ.outside_nonneg a).trans (b u)) (Set.indicator_nonneg (fun _ _ => by positivity) u)
  suffices k : F.width * exc U ((F.K ψ).pow ι) ≤ (1 + sideOf ℓ) ^ boxDim * ∫ u, (g + f) u by
    have := integral_nonneg (μ := volume) pos; have := sideOf_nonneg ℓ
    grw [lm.1] at k
    have x : F.width * exc U ((F.K ψ).pow ι) ≤ F.width * Nat.card ι := by grw [excess_le_rk₂, rk_le_card]
    have y : 1 ≤ (1 + η) ^ boxDim := one_le_pow₀ (by linarith)
    have e := integral_add' i j
    rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul] at e
    obtain z | z := le_total (∫ u, (g + f) u) (F.width * Nat.card ι)
    exacts [by linarith [mul_le_mul_of_nonneg_left z (sub_nonneg.2 y)], by linarith]
  refine width_mul_excess_le_integral_of_boxes F U p l (i.add j) pos fun u => ?_
  by_cases out : u ∉ B
  · rw [Set.indicator_eq_zero'.2 (Set.disjoint_left.2 fun σ x y => out (mem_closedBall_zero_iff.2 (by
      linarith [s σ x, norm_lt_of_mem_boxAt y, norm_le_insert σ u])))]
    simpa [exc] using mul_nonneg l.le (pos u)
  have z := p.nonneg u; have t : 0 < ψ u + δ := by positivity
  have top : ψ u ≤ M := top ⟨u, rfl⟩
  have far := Φ.far_image F (θ := ψ u + δ) U u half.le l lm.1 h0 (by linarith [mul_nonneg n.le z]) (by
    grw [← wide]; gcongr; exacts [(le_sideOf ℓ).trans lm.1, hd.1])
  have o := Φ.outside_le_add_depth (ψ := ψ) (ψ' := fun _ => ψ u + δ) (Z := U) (u := u) a (Class.bot _)
  rw [Φ.outside_bot (ψ := fun _ => ψ u + δ) F _ _ t, mass_strip l.le, add_sub_cancel_left, abs_of_pos d] at o
  have j := F.mass_mul_jets (φ := strip u ℓ (ψ u + δ)) (by rw [mass_strip l.le]; positivity) U ⊥
  rw [bot_sup_eq, mass_strip l.le] at j
  rw [Pi.add_apply, show f u = _ from Set.indicator_of_mem (not_not.1 out) _]
  grw [← F.K_anti (p.indicator measurableSet_boxAt) (profile_strip (ξ := u) (ℓ := ℓ) t.le), ← j, far, mul_assoc]
  · gcongr; grw [← top] at err; linarith [b u]
  exact fun σ => Set.indicator_le_indicator' fun k => by linarith [le_of_abs_le (mod σ u (by linarith [dist_lt_of_mem_boxAt k]))]

theorem width_mul_excess_pow_le_integral (p : Profile ψ) (e : 0 < ε) : ∀ᶠ α in shortThinStrips, ∀ (U : L.Sub ι) (g : Posn → ℝ), Integrable g →
    (∀ u, Φ.outside F ψ α U ⊥ u ≤ g u) → F.width * exc U ((F.K ψ).pow ι) ≤ (∫ u, g u) + ε := by
  obtain ⟨δ, d, small⟩ := exists_small (fun δ => (2 * Nat.card ι + 1) * δ) (c := ε) (by simpa)
  obtain ⟨φ, q, c, -, near⟩ := p.exists_continuous isOpen_univ (Set.subset_univ _) d
  filter_upwards [Φ.excess_le_integral_of_continuous (ι := ι) F q c d, eventually_isProfileOfMassLeWidth F] with α h a U g i b
  have j : Integrable fun u => Nat.card ι * |φ u - ψ u| := (q.integrable.sub p.integrable).abs.const_mul _
  have k := h U (fun u => g u + Nat.card ι * |φ u - ψ u|) (i.add j) fun u => by grw [Φ.outside_le_add_depth (ψ := ψ) a (Class.bot _), b]
  simp only [abs_sub_comm (ψ _)] at near
  grw [integral_add i j, integral_const_mul, near.le] at k
  have w := F.width_pos
  have l : F.width * exc ((F.K φ).pow ι) ((F.K ψ).pow ι) ≤ Nat.card ι * δ := by grw [excess_pow, mul_left_comm, excess_le_dist₂, F.dist_K_le q p, near.le]
  grw [excess_triangle₄ U ((F.K φ).pow ι)]; linarith

end HugePrime
end RankTwoForms.Integers
