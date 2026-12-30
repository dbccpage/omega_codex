import Gln.GaussianModel.RankTwo.Square.Kernels.ZerosAndPoles

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Graphs Lin.Sub Filter Topology MeasureTheory Set Real
variable {φ ψ α χ : Posn → ℝ} {w ε : ℝ} {ξ : Posn} {ℓ h : ℝ}

theorem Profile.exists_below (p : Profile φ) (l : w < comass φ) : ∃ R > 0, ∃ M > 0, ∀ ε > 0,
    ∃ g, Profile g ∧ Continuous g ∧ (∀ σ, g σ ≤ M) ∧ g.support ⊆ Metric.ball 0 R ∧ w ≤ comass g ∧ mass (φ ⊔ g - φ) ≤ ε := by
  obtain ⟨R, r, s⟩ := p.exists_bound
  have near {ε} := p.exists_continuous (ε := ε) Metric.isOpen_ball fun σ n => mem_ball_zero_iff.2 (s σ n)
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (sub_pos.2 l) (exp R * 2)
  obtain ⟨f, q, c, k, a⟩ := near d
  obtain ⟨M, m, le⟩ := (q.3.isCompact_range c).isBounded.exists_pos_norm_le
  refine ⟨R, r, M, m, fun ε e => ?_⟩
  obtain ⟨g, q', c', -, b⟩ := near (lt_min d e)
  have i := (p.2.sub q.2).abs; have j := (p.2.sub q'.2).abs
  refine ⟨f ⊓ g, q.inf q', c.inf c', fun σ => inf_le_left.trans (le_of_abs_le (le _ ⟨σ, rfl⟩)), fun σ n => k fun z => n (by simp [z, q'.1 σ]), ?_,
    (integral_mono ((p.sup (q.inf q')).2.sub p.2) j fun σ => by dsimp; grind).trans (b.le.trans (min_le_right ..))⟩
  have u := p.inf (q.inf q'); have v := p.sub u inf_le_left
  have h₁ := comass_le_mass (t := R) v fun σ n => le_of_abs_le (σ.abs_fst_le.trans (s σ fun z => n (by simp [z, q.1 σ, q'.1 σ])).le)
  have h₂ : mass (φ - φ ⊓ (f ⊓ g)) ≤ δ + δ := (integral_mono v.2 (i.add j) fun σ => by dsimp; grind).trans
    ((integral_add i j).trans_le (add_le_add a.le (b.le.trans (min_le_left ..))))
  grw [h₂, comass_sub p u, comass_mono u (q.inf q') inf_le_right] at h₁; linarith

theorem Profile.exists_cells (p : Profile φ) (l : w < comass φ) (e : 0 < ε) : ∃ ℓ > 0, ∃ h > 0, ℓ * h ≤ 1 ∧
    ∃ (n : ℕ) (χ : ℕ → Posn → ℝ) (x : ℕ → Posn) (c : ℕ → ℝ) (Λ : ℝ),
      (∀ k, Profile (χ k) ∧ 0 ≤ c k ∧ Fits (strip (x k) Λ (c k)) (strip 0 ℓ h) (χ k)) ∧ Pairwise (fun j k => χ j ⊓ χ k = 0) ∧
      w ≤ ∑ k ∈ .range n, mass (χ k) ∧ ∑ k ∈ .range n, (mass (φ ⊔ strip (x k) Λ (c k)) - mass φ) * mass (χ k) ≤ ε * (ℓ * h) := by
  obtain ⟨w', l, l'⟩ := exists_between l
  obtain ⟨R, r, M, m, below⟩ := p.exists_below l'
  have box (x : Posn) {r} (n : 0 < r ∧ r ≤ 4⁻¹) : boxAt (x - (r, 0)) (volOf (2 * r)) = Metric.ball x r := by
    have e := sideOf_volOf (show 0 ≤ 2 * r by linarith)
    rw [boxAt_eq_ball (.inl (by linarith)), e]; simp
  have vol' (x : Posn) (r c : ℝ) : Integrable ((Metric.ball x r).indicator fun _ => c) ∧ ∫ σ, (Metric.ball x r).indicator (fun _ => c) σ = volume.real (Metric.ball x r) * c :=
    ⟨(integrableOn_const measure_ball_ne_top).integrable_indicator measurableSet_ball, integral_indicator_const _ measurableSet_ball⟩
  have vol (x : Posn) {r} (n : 0 < r ∧ r ≤ 4⁻¹) (c : ℝ) : Integrable ((Metric.ball x r).indicator fun _ => c) ∧
      ∫ σ, (Metric.ball x r).indicator (fun _ => c) σ = volOf (2 * r) * c :=
    (vol' x r c).imp_right fun e => by rw [e, ← box x n, real_boxAt (volOf_nonneg (by linarith))]
  obtain ⟨η, η₀, η₁, gap⟩ := ((eventually_lt_nhds one_pos).and ((show ContinuousAt (fun η => w + volume.real (Metric.ball (0 : Posn) R) * (exp R * (3 * η))) 0 by
    fun_prop).eventually_lt_const (u := w') (by simpa))).exists_gt
  obtain ⟨g, q, c, le, supp, big, near⟩ := below (ε * η / (6 ^ boxDim * (exp R * M))) (by positivity)
  obtain ⟨δ, d, uc⟩ := Metric.uniformContinuous_iff_le.1 (q.3.uniformContinuous_of_continuous c) η η₀
  obtain ⟨s, s₀, s₁⟩ := exists_pos_mul_lt (lt_min d (show 0 < 8⁻¹ by simp)) 2
  rw [lt_min_iff] at s₁
  replace uc {a b} (l : dist a b < 2 * s) : g a - η ≤ g b := sub_le_comm.1 (le_of_abs_le (uc (l.trans s₁.1).le))
  let γ σ := max (g σ - 3 * η) 0
  have γ₁ : γ ≤ g := fun σ => max_le (by linarith) (q.1 σ)
  have t : Profile γ := q.of_le (by fun_prop) (fun _ => le_max_right ..) γ₁
  have top {σ} (n : g σ ≠ 0) : σ.1 ≤ R := le_of_abs_le (σ.abs_fst_le.trans (mem_ball_zero_iff.1 (supp n)).le)
  have int {φ} (p : Profile φ) : Integrable fun σ : Posn => exp σ.1 * φ σ := p.integrable_mul (by fun_prop)
  have lost : comass g - comass γ ≤ volume.real (Metric.ball (0 : Posn) R) * (exp R * (3 * η)) := by
    rw [← comass_sub q t, ← (vol' 0 R _).2]
    refine integral_mono (int (q.sub t γ₁)) (vol' 0 R _).1 fun σ => ?_
    by_cases z : g σ = 0
    · simpa [γ, z, η₀.le] using indicator_nonneg (fun _ _ => by positivity) σ
    · rw [indicator_of_mem (supp z)]
      exact mul_le_mul (exp_le_exp.2 (top z)) (sub_le_comm.1 (le_max_left ..)) (sub_nonneg.2 (γ₁ σ)) (exp_nonneg _)
  obtain ⟨x, D, meas, sub, dis, all⟩ : ∃ (x : ℕ → Posn) (D : ℕ → Set Posn), (∀ k, MeasurableSet (D k)) ∧ (∀ k, ∀ σ ∈ D k, dist σ (x k) < s) ∧
      Pairwise (Function.onFun Disjoint D) ∧ ⋃ k, D k = univ :=
    ⟨TopologicalSpace.denseSeq _, disjointed fun k => Metric.ball (TopologicalSpace.denseSeq _ k) s, .disjointed fun _ => measurableSet_ball,
      disjointed_subset _, disjoint_disjointed _, iUnion_disjointed.trans (iUnion_eq_univ_iff.2 ((TopologicalSpace.denseRange_denseSeq _).exists_dist_lt · s₀))⟩
  have cell k : mass (adj ((D k).indicator γ)) = ∫ σ in D k, exp σ.1 * γ σ := by
    simp only [mass_adj, comass, ← integral_indicator (meas k), indicator_mul_right]
  have t' k := (t.indicator (meas k)).adj
  obtain ⟨n, many⟩ := ((hasSum_integral_iUnion meas dis (int t).integrableOn).tendsto_sum_nat.eventually_const_le (u := w)
    (by rw [all, setIntegral_univ, ← comass]; linarith)).exists
  have s₂ : 0 < 2 * s ∧ 2 * s ≤ 4⁻¹ := by constructor <;> linarith
  have s₃ : 0 < 3 * s ∧ 3 * s ≤ 4⁻¹ := by constructor <;> linarith
  refine ⟨volOf s, volOf_pos s₀, η, η₀, by grw [volOf_le s₀.le, η₁]; linarith, n, fun k => adj ((D k).indicator γ), fun k => x k - (2 * s, 0),
    fun k => max (g (x k) - η) 0, volOf (2 * (2 * s)), fun k => ⟨t' k, le_max_right .., fun σ ϑ a b => ?_⟩, fun j k ne => ?_, by simpa only [cell], ?_⟩
  · replace a := mem_of_indicator_ne_zero a
    obtain ⟨b, pos⟩ := indicator_apply_ne_zero.1 (right_ne_zero_of_mul b)
    have : dist σ (-ϑ) < s := by simpa [dist_eq_norm, sideOf_volOf s₀.le] using dist_lt_of_mem_boxAt a
    have i : σ ∈ Metric.ball (x k) (2 * s) := Metric.mem_ball.2 (by linarith [dist_triangle σ (-ϑ) (x k), sub k _ b])
    simp only [strip, adj, box _ s₂, indicator_of_mem a, indicator_of_mem b, indicator_of_mem i]
    grw [← mul_assoc, ← exp_add, mul_le_of_le_one_left (t.1 _) (exp_le_one_iff.2 (by have : 0 < σ.1 + ϑ.1 := a.1.1; linarith))]
    have := uc ((sub k _ b).trans (by linarith))
    simp only [γ, Function.mem_support] at pos ⊢; clear * - this pos; grind
  · dsimp only; rw [← adj_inf, ← adj_zero]; congr; ext σ
    by_cases a : σ ∈ D j
    · simp [a, disjoint_left.1 (dis ne) a, t.1 σ]
    · simpa [a] using (t.indicator (meas k)).1 σ
  have u := (p.sup q).sub p le_sup_left
  let f k σ := (Metric.ball (x k) (2 * s)).indicator (φ ⊔ g - φ) σ * ∫ σ in D k, exp σ.1 * γ σ
  have i k : Integrable (f k) := (u.2.indicator measurableSet_ball).mul_const _
  calc _ ≤ ∑ k ∈ .range n, ∫ σ, f k σ := Finset.sum_le_sum fun k _ => ?_
    _ ≤ ∫ σ, (φ ⊔ g - φ) σ * (volOf (2 * (3 * s)) * (exp R * M)) := ?_
    _ ≤ _ := by
      have := volOf_pos s₀; have := u.mass_nonneg
      grw [integral_mul_const, ← mass, ← mul_assoc 2, volOf_mul_le s₀.le (by norm_num), near]; exact le_of_eq (by field_simp; norm_num)
  · have v := p.sup (profile_strip (ξ := x k - (2 * s, 0)) (ℓ := volOf (2 * (2 * s))) (le_max_right (g (x k) - η) 0))
    rw [integral_mul_const, ← cell, ← mass_sub v p]
    refine mul_le_mul_of_nonneg_right (integral_mono (v.2.sub p.2) (u.2.indicator measurableSet_ball) fun σ => ?_) (t' k).mass_nonneg
    have a := p.1 σ; have b := @uc (x k) σ
    classical simp only [Pi.sub_apply, Pi.sup_apply, strip, box _ s₂, Set.indicator_apply, Metric.mem_ball']
    clear * - a b; grind
  classical
  rw [← integral_finsetSum _ fun k _ => i k]
  refine integral_mono (integrable_finsetSum _ fun k _ => i k) (u.2.mul_const _) fun σ => ?_
  simp only [f, indicator_apply, ite_mul, zero_mul, ← Finset.sum_filter, ← Finset.mul_sum]
  have v := vol σ s₃ (exp R * M)
  have me (s : Finset ℕ) := s.measurableSet_biUnion fun k _ => meas k
  rw [← integral_biUnion_finset _ (fun k _ => meas k) (dis.set_pairwise _) fun _ _ => (int t).integrableOn, ← v.2, ← integral_indicator (me _)]
  refine mul_le_mul_of_nonneg_left (integral_mono ((int t).indicator (me _)) v.1 (indicator_le' (fun τ a => ?_) fun _ _ =>
    indicator_nonneg (fun _ _ => by positivity) _)) (u.1 σ)
  obtain ⟨k, a, b⟩ := mem_iUnion₂.1 a
  rw [indicator_of_mem (Metric.mem_ball.2 (by linarith [dist_triangle_right τ σ (x k), sub k _ b, Metric.mem_ball.1 (Finset.mem_filter.1 a).2]))]
  grw [γ₁ τ]
  by_cases z : g τ = 0
  · rw [z, mul_zero]; positivity
  · grw [le τ, top z]

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {Θ : Integers.Theta L} {Q : Square Θ}

namespace Factor
variable (F : Q.Factor)

theorem rk_le_excess_strip {N : L.Sub ι} (n : Neutral N) (p : 0 < ℓ) (q : 0 < h) : ℓ * h * rk N ≤ (F.width + ℓ * h) * exc N ((F.K (strip ξ ℓ h)).pow ι) := by
  have s {ξ} : Profile (strip ξ ℓ h) := profile_strip q.le
  have m := mul_pos p q
  have (k : ℕ) : exc N (((Finset.range k).inf fun j => F.K (strip (ξ + (j * sideOf ℓ, 0)) ℓ h)).pow ι) ≤ k * exc N ((F.K (strip ξ ℓ h)).pow ι) := by
    induction k with
    | zero => simp [exc]
    | succ k ih =>
      have := (Θ.tr (k * sideOf ℓ, 0)).exc_apply_apply (Θ.neutral_mem n) (Θ.field.pow (F.K_mem (strip ξ ℓ h)))
      rw [Θ.tr_neutral _ n, PHom.map_pow _ (F.K_mem _), F.tr_K s, shift_strip] at this
      grw [Finset.range_add_one, Finset.inf_insert, pow_inf, excess_inf_le₂]; push_cast; linarith
  specialize this ⌈F.width / (ℓ * h)⌉₊
  have lt {j k : ℕ} (l : j < k) : ξ.1 + j * sideOf ℓ + sideOf ℓ ≤ ξ.1 + k * sideOf ℓ := by
    have := sideOf_nonneg ℓ; grw [← Nat.add_one_le_of_lt l]; push_cast; linarith
  rw [← F.K_sum (fun _ _ => s) fun j _ k _ ne => strip_inf_strip q.le q.le (disjoint_boxAt (ne.lt_or_gt.imp lt lt)), ← inf_top_eq (F.K (∑ _ ∈ _, _)), ← F.T_width,
    F.K_inf_T_eq_bot (.sum fun _ _ => s) (by simpa [mass_sum fun _ _ => s, mass_strip p.le] using (div_le_iff₀ m).1 (Nat.le_ceil _)) le_rfl,
    pow_bot, excess_bot₂] at this
  grw [this, Nat.ceil_lt_add_one (div_pos F.width_pos m).le]
  exacts [le_of_eq (by field_simp), exc_nonneg ..]

theorem excess_D_le {F G : Q.Factor} (d : Disjoint F.sites G.sites) (φ) (f : Q.Tame ψ) (a : Profile α) (c : Profile χ) (fits : Fits ψ α χ) :
    G.width * exc (F.D G φ) (F.K α ⊔ G.K χ) ≤ exc (F.K φ) (F.K ψ) * mass χ := by
  obtain ⟨y, f', g, k, e, z⟩ := (F.raw.val_K.and (G.raw.val_K.and ((Q.curve.square.eventually_dom (Q.curve.alg_of_const (F.const_D G φ))).and
    ((Q.curve.square.val_const (F.const_D G φ)).and
      (F.raw.len_box f.profile.raw a.raw c.raw (fits.raw a c) (F.raw.reg_K _) (F.bundle_K f) (F.on_K ψ) le_rfl))))).exists
  obtain ⟨f₁, f₂⟩ := f' _ a.raw; obtain ⟨g₁, g₂⟩ := g _ c.raw
  have d' : Disjoint F.raw.sites G.raw.sites := d
  have := G.raw.excess_le_length (B := Rules.peak (F.raw.K (φ ∘ posFlow.out)) G.raw.width) (X := F.raw.van (Q.curve.square.graph y (α ∘ posFlow.out)))
    (by member) (by member) (by member) (by member) (by member) 0 (Q.curve.square.graph y (χ ∘ posFlow.out))
  rw [G.raw.Γ_peak _ (by member), G.raw.van_zero, inf_top_eq, zero_add] at this
  rw [K, K, ← (Q.curve.square.val y).exc_apply_apply k (Class.sup _ f₁ g₁), PHom.map_sup _ f₁ g₁, e, f₂, g₂, ← mass_comp_out, ← Q.curve.square.degree_graph y c.raw]
  generalize Q.curve.square.graph y (χ ∘ posFlow.out) = J at *
  refine (this.trans ((excMod_le (Constants.Regular.integrable J.2) (Constants.Regular.nonneg J.2) ..).trans (add_le_of_nonpos_left z))).trans
    (mul_le_mul_of_nonneg_right ?_ (Q.curve.square.degree_nonneg J))
  rw [excess_self₃, add_zero]; exact excess_mono₃ (Rules.peak_le ..) le_rfl

theorem h0_K_eq_zero (p : Profile φ) (l : w < comass φ) : h0 ⊥ (F.K φ) w = 0 := by
  obtain ⟨G, wide, d⟩ := Q.exists_factor F.countable w
  have f := F.width_pos; have g := G.width_pos
  suffices rk (F.D G φ ⊓ G.T w) = 0 by simpa [this] using (rk_D_eq d φ F.width wide).symm
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε e => ?_) (rk_nonneg _)
  obtain ⟨ℓ, ℓ₀, h, h₀, small, n, χ, x, c, Λ, k, dis, big, sum⟩ := p.exists_cells l (ε := F.width * G.width * (ε / (F.width + 1))) (by positivity)
  have i {X : L.Sub Unit} (o : On G.sites X) := F.indep_K (On.compl o d) (strip 0 ℓ h)
  have (s : Finset ℕ) : F.width * G.width * exc (F.D G φ ⊓ G.T w) ((s.inf fun j => G.K (χ j)) ⊓ G.T w ⊔ F.K (strip 0 ℓ h)) ≤
      ∑ j ∈ s, (mass (φ ⊔ strip (x j) Λ (c j)) - mass φ) * mass (χ j) := by
    induction s using Finset.cons_induction with
    | empty => rw [excess_eq_zero₂.2 (le_sup_of_le_left (by simp))]; simp
    | cons j s _ ih =>
      have := mul_le_mul_of_nonneg_left (excess_D_le d φ (Q.tame_strip (k j).2.1) (profile_strip h₀.le) (k j).1 (k j).2.2) f.le
      grw [sup_comm, ← inf_le_left (a := F.D G φ) (b := G.T w)] at this
      grw [Finset.inf_cons, Finset.sum_cons, inf_assoc (G.K _),
        Rules.inf_sup_indep (i (G.on_K _)) (i (Class.inf _ (Class.finsetInf _ fun _ _ => G.on_K _) (G.on_T w))), excess_inf_le₂]
      linarith [mul_le_mul_of_nonneg_right (F.width_mul_exc_kernel_le p (profile_strip (ξ := x j) (ℓ := Λ) (k j).2.1)) (k j).1.mass_nonneg]
  replace := le_of_mul_le_mul_left ((this _).trans (sum.trans_eq (mul_assoc ..))) (mul_pos f g)
  rw [← G.K_sum (fun j _ => (k j).1) (dis.set_pairwise _), G.K_inf_T_eq_bot (.sum fun j _ => (k j).1) (by rwa [mass_sum fun j _ => (k j).1]) wide,
    bot_sup_eq] at this
  refine le_of_mul_le_mul_left ((F.rk_le_excess_strip (ξ := 0) (Neutral.inf (F.neutral_D G φ) (G.neutral_T w)) ℓ₀ h₀).trans ?_) (mul_pos ℓ₀ h₀)
  rw [pow_unit]
  exact (mul_le_mul (add_le_add_right small _) this (exc_nonneg ..) (by positivity)).trans_eq (by field_simp)

end Factor

instance : Q.Kernels where
  comass_le_ht {ι} _ F φ X p x l := by
    simpa using le_ht_of_pow (K' := ⊥) (K := F.K φ) (c := comass φ) (d := 0) (fun X x _ l => by
      refine le_of_tendsto (((tendsto_id.mul_const (rk X)).add_const 0).mono_left (nhdsWithin_le_nhds (s := Iio (comass φ))))
        (eventually_nhdsWithin_of_forall fun w k => ?_)
      have := (Rules.le_h0' x bot_le l w).trans_eq (F.h0_K_eq_zero p k)
      simp at this ⊢; linarith) ι X x (by simp) l
  strips := Q.exists_E_strip.imp fun _ k => ⟨k.1, fun _ _ _ a b c => ⟨Q.tame_strip c, k.2 _ _ _ a b c⟩⟩
  slopes_jets _ := Q.exists_slopesGe

end RankTwoForms.Square
