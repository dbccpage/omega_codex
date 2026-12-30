import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.RescaledMarks
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Positive.Cover.Limit
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology Set

variable {W : HeightedPlaceSystem} {X : Colours W} {K p : ℕ}

def tolerance₂ (n : ℕ) : ℝ := 1 / (n + 1)

theorem tolerance_pos₂ (n : ℕ) : 0 < tolerance₂ n := Nat.one_div_pos_of_nat

variable (X) in
def nbhd : ℕ → Set X.Γ := (𝓝 (1 : X.Γ)).exists_antitone_basis.choose

theorem nbhd_basis : (𝓝 (1 : X.Γ)).HasAntitoneBasis (nbhd X) := (𝓝 (1 : X.Γ)).exists_antitone_basis.choose_spec

section
variable {I : Index} {Ω : I → Type}

theorem pick {P : ℝ → I → ℝ → X.Γ → Prop} (h : ∀ n, ∀ᶠ i in I.𝒰, ∃ ν ∈ Icc 1 (1 + tolerance₂ n), ∃ γ ∈ nbhd X n, P (tolerance₂ n) i ν γ) :
    ∃ (ε ν : I → ℝ) (γ : I → X.Γ), Tendsto ε I.𝒰 (𝓝 0) ∧ (∀ i, 1 ≤ ν i) ∧ Tendsto ν I.𝒰 (𝓝 1) ∧ Tendsto γ I.𝒰 (𝓝 1) ∧
      ∀ᶠ i in I.𝒰, P (ε i) i (ν i) (γ i) := by
  obtain ⟨n, t, e⟩ := I.diagonal h
  obtain ⟨ν, e⟩ := I.skolem (e.mono fun i e => e _ le_rfl)
  obtain ⟨γ, k⟩ := I.skolem (e.mono fun i e => e.2)
  have z : Tendsto (fun i => tolerance₂ (n i)) I.𝒰 (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp t
  refine ⟨_, fun i => max 1 (ν i), γ, z, fun _ => le_max_left _ _, ?_,
    (nbhd_basis.tendsto_smallSets.comp t).of_smallSets (k.mono fun _ k => k.1), (e.and k).mono fun i a => ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using z.const_add 1)
      (.of_forall fun _ => le_max_left _ _) (e.mono fun i e => (max_eq_right e.1.1).trans_le e.1.2)
  · simpa only [max_eq_right a.1.1.1] using a.2.2

theorem same_of_le [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] {ε Δ : I → ℝ} {ω : I → W.Place} {y z : ∀ i, W.Flag (Ω i)}
    (t : Tendsto ε I.𝒰 (𝓝 0))
    (h : ∀ᶠ i in I.𝒰, distAt (ω i) (Δ i) (y i) (z i) ≤ 3 * (ε i * √(I.U i)) + 4 * (2 * (ε i * √(I.U i)))) :
    (W.fibre I ω Δ).Same y z := Average.sameAt_same fun δ hδ => by
  filter_upwards [h, t.eventually_le_const (u := δ / 11) (by positivity)] with i h le
  exact h.trans (by nlinarith [I.sqrt_pos i])

theorem low_of_neutral {C : ∀ i, ℝ → X.Γ → W.Flag (Ω i)} (h : ∀ i u z, W.height (C i u z) = 0) :
    ∀ ε > 0, ∀ᶠ i in I.𝒰, ∀ u z, ∃ y, dist (C i u z) y ≤ ε * √(I.U i) ∧ W.height y ≤ .ofReal 0 :=
  fun ε hε => .of_forall fun i u z => ⟨C i u z, by rw [dist_self]; positivity, by simp [h]⟩

theorem window_mem {x : I → ℝ} {μ a : ℝ} (hμ : 0 < μ) (h : I.HasSize x a) (le : (8 * K + 3) * μ ≤ a) :
    ∀ᶠ i in I.𝒰, x i ∈ Icc (Real.exp (2 * μ * I.U i) ^ (4 * K)) (Real.exp (Real.exp (2 * μ * I.U i))) := by
  have a0 : 0 < a := lt_of_lt_of_le (by positivity) le
  filter_upwards [((Index.HasSize.exp (2 * μ)).pow (4 * K)).lt h (by push_cast; linarith), h.eventually_lt (lt_add_one a),
    (I.hasSize_U.const_mul (c := a + 1) (by positivity)).eventually_lt (b := 2 * μ) (by positivity)] with i lo hi k
  exact ⟨lo.le, hi.le.trans (Real.exp_le_exp.2 k.le)⟩

end

theorem graphs (m : X.Means) (one : SingleIndex.Graphs X K) : X.Graphs (8 * K + 3) := by
  intro I Ω _ _ C μ a a' x x' s j h neu hx hx' le le' hs hj
  have μ0 := h.pos
  have tx := hx.tendsto_atTop (lt_of_lt_of_le (by positivity) le)
  have tR := I.tendsto_exp (a := 2 * μ) (by positivity)
  let P (ω : W.Place) (ε : ℝ) (i ν γ) := distAt ω (s i * Real.exp (-((8 * K + 3) * μ / 4) * I.U i)) (X.graph (x i) (s i) (C i) ν γ)
    (X.graph (x i) (s i) (C i) ((W.char ω : ℝ) ^ j * ν) (γ * X.lab ω ^ j)) ≤ 3 * (ε * √(I.U i)) + 4 * (2 * (ε * √(I.U i)))
  have key (n : ℕ) := (Index.nearly_eventually_iff_le (μ := fun i => windowLaw W (x' i))
      (p := fun i ω => ∃ ν ∈ Icc 1 (1 + tolerance₂ n), ∃ γ ∈ nbhd X n, P ω (tolerance₂ n) i ν γ)).2 fun κ hκ => by
    obtain ⟨η, hη, ηε, t, t1, -, res⟩ := rescale h m tx (low_of_neutral neu) (tolerance_pos₂ n)
    obtain ⟨δ, hδ, one⟩ := one (min η κ) (lt_min hη hκ) _ (nbhd_basis.mem n)
    filter_upwards [res δ hδ δ hδ, tR.eventually one, tR.eventually_ge_atTop j, window_mem μ0 hx le, window_mem μ0 hx' le',
      uniform_net h m tx (tolerance_pos₂ n)] with i ⟨C', marks, r⟩ one jR w w' net
    have ae : ∀ᵐ ω ∂windowLaw W (x' i), 1 ≤ W.char ω := (ae_withDensity_iff ((measurable_from_nat
      (f := fun q => if q ∈ Galois.window ∅ (x' i) then ENNReal.ofReal (Real.log q / q) else 0)).comp W.measurable_char)).2 <|
        .of_forall fun ω ne => by contrapose! ne; simp [Nat.lt_one_iff.1 ne]
    refine (net.graph r.nonneg (hs i) ae j _ _ _ _).le fun A mA big => ?_
    have s0 := hs i
    have t1 := t1 i
    obtain ⟨ω, mem, ν, hν, γ, hγ, d⟩ := one _ C' _ _ (t i * s i) j marks w w' (by positivity) hj jR (A ∩ {ω | 1 ≤ W.char ω})
      (mA.inter (W.measurableSet_char _)) (by rw [measure_inter_conull ae]; grw [min_le_right, big])
    refine ⟨ω, mem.1, ν, ⟨hν.1, by grw [hν.2, min_le_left, ηε]⟩, γ, hγ, (r.graph s0 hν.1 _).le
      (r.graph s0 (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (Nat.one_le_cast.2 mem.2)) hν.1) _) (d.trans (min_le_left _ _)) ?_⟩
    rw [div_eq_mul_inv (t i * s i), ← Real.exp_nat_mul, ← Real.exp_neg]
    exact mul_le_mul (le_mul_of_one_le_left s0.le t1) (Real.exp_le_exp.2 (by nlinarith [I.U_pos i])) (by positivity) (by positivity)
  filter_upwards [Index.nearly_forall key] with ω k
  obtain ⟨ε, ν, γ, z, a, b, c, d⟩ := pick (P := fun ε i => P (ω i) ε i) k
  exact ⟨ν, γ, a, b, c, same_of_le z d⟩

theorem wild (m : X.Means) (hp : p.Prime) (one : SingleIndex.Wild X K p) : X.Wild (8 * K + 3) p := by
  obtain ⟨ε₀, pos, one⟩ := one
  refine ⟨ε₀, pos, ?_⟩
  intro I Ω _ _ C μ a x j h neu hx le hj
  have μ0 := h.pos
  have a0 : 0 < a := lt_of_lt_of_le (by positivity) le
  have K0 := K.cast_nonneg (α := ℝ)
  refine ⟨fun i => 1 / Real.exp (2 * μ * I.U i) ^ K, fun i => by positivity,
    ((Index.SizeLE.exp (2 * μ)).pow K).cast (by simp) (by nlinarith), frequently_iff.2 fun {Q} q => ?_⟩
  obtain ⟨A, mA, small, q⟩ := Index.exists_measurable_of_nearly q
  obtain ⟨ε, ν, γ, z, a, b, c, d⟩ := pick (I := I) (P := fun ε i ν γ => ∃ y : W.Place × X.G, y.1 ∉ A i ∧ ε₀ ≤ dist y.2 1 ∧
      distAt y.1 (1 / Real.exp (2 * μ * I.U i) ^ K) (X.graph (x i) 1 (C i) ν γ)
        (X.graph (x i) 1 (C i) ((p : ℝ) ^ j * ν) (γ * (y.2, W.frob y.1 ^ j))) ≤ 3 * (ε * √(I.U i)) + 4 * (2 * (ε * √(I.U i)))) fun n => by
    obtain ⟨η, hη, ηε, t, t1, t0, res⟩ := rescale h m (hx.tendsto_atTop a0) (low_of_neutral neu) (tolerance_pos₂ n)
    obtain ⟨δ, hδ, one⟩ := one j hj η hη _ (nbhd_basis.mem n)
    filter_upwards [res δ hδ δ hδ, (I.tendsto_exp (a := 2 * μ) (by positivity)).eventually one, window_mem μ0 hx le,
      t0.eventually_lt (b := 2 * μ) (by positivity), Index.tendsto_ennreal_zero.1 small δ hδ] with i ⟨C', marks, r⟩ one w tR small
    obtain ⟨ω, mem, c, far, ν, hν, γ, hγ, d⟩ := one _ C' _ (t i * 1) marks w (by simpa using ⟨t1 i, tR.le⟩) _ (mA i).compl (by simpa)
    have := tolerance_pos₂ n
    exact ⟨ν, ⟨hν.1, by grw [hν.2, ηε]⟩, γ, hγ, (ω, c), mem, far, le_add_of_le_of_nonneg ((r.graph one_pos hν.1 _).le
      (r.graph one_pos (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (Nat.one_le_cast.2 hp.pos)) hν.1) _) d le_rfl) (by positivity)⟩
  obtain ⟨y, d⟩ := I.skolem d
  exact ⟨fun i => (y i).1, q _ (d.mono fun _ d => d.1), fun i => (y i).2, ν, γ, a, b, c, d.mono fun _ d => d.2.1,
    same_of_le z (d.mono fun _ d => d.2.2)⟩

theorem same_scale {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] {μ : ℝ} {x s ν : I → ℝ}
    {C : ∀ i, ℝ → X.Γ → W.Flag (Ω i)} (h : X.Regular μ C) (m : X.Means) (hx : Tendsto x I.𝒰 atTop) (hs : ∀ i, 0 < s i)
    (hν : Tendsto ν I.𝒰 (𝓝 1)) (γ : I → X.Γ) (φ : W.Fibre I) :
    φ.Same (fun i => X.horizontal (x i) (ν i * s i) (C i) (γ i)) fun i => X.horizontal (x i) (s i) (C i) (γ i) := by
  obtain ⟨K, -, sz⟩ := uniform_size h
  obtain ⟨N, sim, -⟩ := h.simple
  refine Average.finer_same (Average.generic_finer W φ) (Average.same_generic.2 fun ε hε => ?_)
  filter_upwards [sz, hx.eventually (usable_window m), hν.eventually_const_lt one_pos,
    ((hν.log one_ne_zero).abs.const_mul (2 * K)).eventually_le_const (u := ε) (by simpa)] with i sz u ν0 small
  refine (u.dist_scale (hs i) (mul_pos ν0 (hs i)) (visible_placed (sim i) (x i) (γ i, (γ i)⁻¹)) fun _ => sz _ _).trans ?_
  rw [mul_div_cancel_right₀ _ (hs i).ne']
  nlinarith [I.sqrt_pos i]

theorem periodic (m : X.Means) (hp : p.Prime) {c : W.Place → X.G} (mc : Measurable c) (one : SingleIndex.Periodic X K p c) :
    X.Periodic (8 * K + 3) p fun ω j => c ω ^ j := by
  intro I Ω _ _ C μ a x s h neu hx le hs _
  have μ0 := h.pos
  have a0 : 0 < a := lt_of_lt_of_le (by positivity) le
  have K0 := K.cast_nonneg (α := ℝ)
  have p0 := hp.pos
  have tx := hx.tendsto_atTop a0
  let Δ (i) := s i / Real.exp ((8 * K + 3) * a * I.U i)
  have Δ0 (i) : 0 < Δ i := div_pos (hs i) (Real.exp_pos _)
  refine ⟨Δ, Δ0, (Index.SizeLE.exp _).of_le (.of_forall fun i => ?_), ?_⟩
  · rw [abs_of_pos (div_pos (lt_min (hs i) one_pos) (Δ0 i))]
    exact (div_le_div_of_nonneg_right (min_le_left _ _) (Δ0 i).le).trans_eq (div_div_cancel₀ (hs i).ne')
  let P (ω : W.Place) (j : ℕ) (ε : ℝ) (i ν γ) := distAt ω (Δ i) (X.horizontal (x i) (ν * s i) (C i) γ)
    (X.horizontal (x i) ((p : ℝ) ^ j * ν * s i) (C i) (γ * (c ω, W.frob ω) ^ j)) ≤ 3 * (ε * √(I.U i)) + 4 * (2 * (ε * √(I.U i)))
  have key (n : ℕ) := (Index.nearly_eventually_iff_le (μ := fun _ => W.above p)
      (p := fun i ω => ∀ j, 1 ≤ j → ∃ ν ∈ Icc 1 (1 + tolerance₂ n), ∃ γ ∈ nbhd X n, P ω j (tolerance₂ n) i ν γ)).2 fun κ hκ => by
    obtain ⟨η, hη, ηε, t, t1, -, res⟩ := rescale h m tx (low_of_neutral neu) (tolerance_pos₂ n)
    obtain ⟨δ, hδ, one⟩ := one (min η κ) (lt_min hη hκ) _ (nbhd_basis.mem n)
    filter_upwards [res δ hδ δ hδ, tx.eventually one, hx.eventually_gt (b := 2 * μ) (by nlinarith), hx.pos,
      (hx.pow K).eventually_lt (b := (8 * K + 3) * a) (by nlinarith), uniform_net h m tx (tolerance_pos₂ n)]
      with i ⟨C', marks, r⟩ one lo x0 hi net
    have s0 := hs i
    have t1 := t1 i
    refine (Between.all fun j : ℕ => (Between.const (1 ≤ j)).imp (net.horizontal s0 (k := (p : ℝ) ^ j) (by positivity)
      ((mc.prodMk W.measurable_frob).pow_const j) (Δ i) (tolerance₂ n) (nbhd X n) (3 * (tolerance₂ n * √(I.U i))))).le fun A mA big => ?_
    obtain ⟨ω, mem, k⟩ := one _ C' (t i * s i) (marks_mono marks (Real.exp_pos _) lo.le) (by positivity) A mA (by grw [min_le_right, big])
    refine ⟨ω, mem, fun j hj => ?_⟩
    obtain ⟨ν, ⟨ν1, hν⟩, γ, hγ, d⟩ := k j hj
    exact ⟨ν, ⟨ν1, by grw [hν, min_le_left, ηε]⟩, γ, hγ, (r.horizontal s0 (by positivity) _).le (r.horizontal s0 (by positivity) _)
      (d.trans (min_le_left _ _)) (div_le_div₀ (by positivity) (le_mul_of_one_le_left s0.le t1) (by positivity) hi.le)⟩
  filter_upwards [Index.nearly_forall key] with ω k j hj
  obtain ⟨ε, ν, γ, z, -, hν, hγ, d⟩ := pick (P := fun ε i => P (ω i) (j i) ε i) fun n => (k n).mono fun i k => k _ (hj i)
  refine ⟨γ, hγ, ((same_scale h m tx hs hν γ _).symm.trans (same_of_le z d)).trans ?_⟩
  simpa only [mul_assoc, mul_left_comm (ν _), Prod.pow_mk] using same_scale h m tx (s := fun i => (p : ℝ) ^ j i * s i)
    (fun i => by have := hs i; positivity) hν (fun i => γ i * (c (ω i), W.frob (ω i)) ^ j i) (W.fibre I ω Δ)

theorem loc (m : X.Means) (one : SingleIndex.Local X K p) : X.Local (8 * K + 3) p := by
  intro I Ω _ _ C μ a x s Δ h ht hx le hs hΔ sz
  have μ0 := h.pos
  have a0 : 0 < a := lt_of_lt_of_le (by positivity) le
  have K0 := K.cast_nonneg (α := ℝ)
  have tx := hx.tendsto_atTop a0
  obtain ⟨N, sim, -⟩ := h.simple
  have low (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in I.𝒰, ∀ u z, ∃ y, dist (C i u z) y ≤ ε * √(I.U i) ∧
      W.height y ≤ .ofReal (Δ i / I.U i ^ 10 * √(I.U i)) := I.uniform fun u => I.uniform fun z =>
    let ⟨y, e, k⟩ := ht u z
    ((Average.same_generic.1 e ε hε).and k).mono fun i a => ⟨y i, a⟩
  let P (ω : W.Place) (ε : ℝ) (i) (e : Equiv.Perm (Ω i)) (ν γ) := distAt ω 0 (X.graph (x i) (s i) (C i) ν γ)
    (W.move e (X.graph (x i) (s i) (C i) ν γ)) ≤ 3 * (ε * √(I.U i)) + 4 * (2 * (ε * √(I.U i)))
  let Q (n : ℕ) (δ : ℝ) (i) (ω : W.Place) := ∀ e : Equiv.Perm (Ω i),
    (∀ u z, distAt ω (Δ i / I.U i) (C i u z) (W.move e (C i u z)) ≤ δ / 3 * √(I.U i)) →
    ∃ ν ∈ Icc 1 (1 + tolerance₂ n), ∃ γ ∈ nbhd X n, P ω (tolerance₂ n) i e ν γ
  have key (n : ℕ) : ∃ δ > 0, ∀ᶠ ω in I.nearly fun _ => W.above p, ∀ᶠ i in I.𝒰, Q n δ i (ω i) := by
    obtain ⟨η, hη, ηε, t, t1, t0, res⟩ := rescale h m tx low (tolerance_pos₂ n)
    obtain ⟨δ, hδ, one⟩ := one η hη _ (nbhd_basis.mem n)
    refine ⟨δ, hδ, Index.nearly_eventually_iff_le.2 fun κ hκ => ?_⟩
    obtain ⟨ε, hε, one⟩ := one κ hκ
    have big := (sz.mul₀ t0).mul₀ I.hasSize_U
    have RK := (Index.HasSize.exp (I := I) (2 * μ)).pow K
    filter_upwards [res ε hε δ hδ, (I.tendsto_exp (a := 2 * μ) (by positivity)).eventually one, window_mem μ0 hx le, hx.pos,
      uniform_net h m tx (tolerance_pos₂ n), uniform_close h (ε := δ / 3) (by positivity), I.eventually_ge ε⁻¹,
      RK.lt big (by nlinarith), (big.mul RK).lt hx (by nlinarith)] with i ⟨C', marks, r⟩ one w x0 net close large lo hi
    have s0 := hs i
    have t1 := t1 i
    have Δ0 := hΔ i
    have U1 := I.one_le i
    refine (Between.all fun e : Equiv.Perm (Ω i) => (between_fixed (fun u => (sim i u).finite) (Real.exp_pos _) close (Δ i / I.U i)
      (δ / 3 * √(I.U i)) e).imp (net.move r.nonneg s0 e 0 (tolerance₂ n) (nbhd X n) (3 * (tolerance₂ n * √(I.U i))))).le fun A mA big => ?_
    have H : Δ i / I.U i ^ 10 * √(I.U i) ≤ ε * (Δ i / I.U i) := calc
      _ ≤ Δ i / I.U i ^ 3 * I.U i := by gcongr; exacts [by simp, by nlinarith [I.sq_sqrt i, I.one_le_sqrt i]]
      _ = (I.U i)⁻¹ * (Δ i / I.U i) := by field_simp
      _ ≤ _ := by gcongr; exact inv_le_of_inv_le₀ hε large
    obtain ⟨ω, mem, k⟩ := one _ C' _ (t i * s i) (Δ i / I.U i)
      ⟨marks.simple, marks.cap, fun u z => (marks.height u z).trans (ENNReal.ofReal_le_ofReal H), marks.close⟩ w (by positivity) (by
        simp only [Pi.div_apply] at lo hi
        generalize hR : Real.exp (2 * μ * I.U i) ^ K = R at lo hi
        have : 0 < R := hR ▸ by positivity
        field_simp at lo hi
        constructor <;> field_simp <;> linarith) A mA big
    refine ⟨ω, mem, fun e fix => ?_⟩
    obtain ⟨ν, ⟨ν1, hν⟩, γ, hγ, d⟩ := k e fun u z => r.fixed ((fix u z).trans (by linarith))
    exact ⟨ν, ⟨ν1, by grw [hν, ηε]⟩, γ, hγ, (r.graph s0 ν1 _).le ((r.graph s0 ν1 _).move e) d (by positivity)⟩
  choose δ hδ key using key
  filter_upwards [Index.nearly_forall key] with ω k e fix
  have near (n) : ∀ᶠ i in I.𝒰, ∀ u z, distAt (ω i) (Δ i / I.U i) (C i u z) (W.move (e i) (C i u z)) ≤ δ n / 3 * √(I.U i) :=
    I.uniform fun u => I.uniform fun z => Average.sameAt_of_same (Δ' := fun i => Δ i / I.U i) (fix u z).symm
      (fun c hc => (I.eventually_ge c⁻¹).mono fun i l => (div_eq_inv_mul ..).trans_le
        (mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ hc l) (hΔ i).le)) _ (div_pos (hδ n) three_pos)
  obtain ⟨ε, ν, γ, z, a, b, c, d⟩ := pick (P := fun ε i => P (ω i) ε i (e i)) fun n => ((k n).and (near n)).mono fun i k => k.1 _ k.2
  exact ⟨ν, γ, a, b, c, (same_of_le (Δ := 0) z d).symm⟩

end Limit

theorem SingleIndex.Holds.isCover {W : HeightedPlaceSystem} {X : Colours W} {K : ℕ} (h : SingleIndex.Holds X K) (m : X.Means)
    (dense : ∀ {A : Set X.G}, IsOpen A → A.Nonempty → ∃ c > 0, ∀ᶠ x in Filter.atTop, c ≤ (windowLaw W x).real {ω | X.g ω ∈ A}) :
    X.IsCover (8 * K + 3) := by
  refine ⟨m, by linarith [K.cast_nonneg (α := ℝ)], @dense, @Limit.graphs W X K m h.graphs, fun {p} hp n => ?_⟩
  rcases h.prime hp n with w | ⟨l, c, mc, per⟩
  · exact .inl (Limit.wild m hp w)
  refine .inr ⟨@Limit.loc W X K p m l, fun ω j => c ω ^ j, @Limit.periodic W X K p m hp c mc per, fun H _ sees _ _ => ?_⟩
  have := H.quotient_finite_of_isOpen sees.1
  have := H.finiteIndex_of_finite_quotient
  refine ⟨H.normalCore.index, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero, .of_forall fun ω j _ => ?_⟩
  simp only [pow_mul]
  exact pow_mem (H.normalCore_le (H.normalCore.pow_index_mem _)) _

end ShtukaTheory.Positive.Cover
