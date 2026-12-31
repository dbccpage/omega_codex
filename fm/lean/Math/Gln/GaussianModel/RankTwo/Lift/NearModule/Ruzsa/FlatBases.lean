import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.GroundFieldBases
import Gln.GaussianModel.RankTwo.Lift.NearModule.Ruzsa.GenericDimension
import Gln.GaussianModel.RankTwo.Points.Legs.Twist
import Gln.GaussianModel.RankTwo.Points.Values.ValuedExtension
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.SampledSystems

noncomputable section
namespace RankTwoForms.Lift.Near
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Heights Points Set ValuedField
open Heights.Cuts (small)

variable {Ω E : Lin} [Tensor Ω] {S : GenericSurface Ω} {ε η σ κ : ℝ} {u : MainLog} {O X : Sys Ω} {m m' g : Member}

theorem completes_act (h : S.Completes m m' σ (η / 2) O κ) (e : 0 < η) (pos : 0 < σ) (each : ∀ i, g.scale i ∈ Icc 2⁻¹ 2) (both : g.scale 0 * g.scale 1 ∈ Icc 2⁻¹ 2) :
    S.Completes (m * g) (m' * g) σ η ((S.act g).sysMap O) (κ / (g.scale 0 * g.scale 1)) := by
  have small {c : ℝ} (p : c ∈ Icc 2⁻¹ 2) : η / 2 * c ≤ η ∧ ∀ {x}, x * c ≤ η⁻¹ → x ≤ (η / 2)⁻¹ :=
    ⟨by nlinarith [p.2], fun l => by rw [inv_div, div_eq_mul_inv]; nlinarith [p.1, inv_pos.2 e]⟩
  have p := g.pos 0; have q := g.pos 1; have := h.pos
  obtain ⟨s, piece, r, d⟩ := h.piece
  refine ⟨S.over_act.2 h.over, by positivity, ⟨s.map (· * g), S.act_prod ▸ (Symmetry.act S g).isPieceOf piece, by simpa [S.rank_prod] using r,
    fun i => Member.degree_mul.trans_le ?_⟩, fun j k x y Λ l => ?_⟩
  · exact (mul_le_mul_of_nonneg_right (d i) (g.pos i).le).trans (by grw [mul_assoc, (small (each i)).1])
  obtain ⟨Λ, rfl⟩ := mul_right_surjective₀ (mul_pos p q).ne' Λ
  have H := h.hull j k ((small (each 0)).2 (by rwa [mul_assoc, ← Member.mul_scale])) ((small (each 1)).2 (by rwa [mul_assoc, ← Member.mul_scale])) Λ
    ⟨nonneg_of_mul_nonneg_left l.1 (mul_pos p q), (small both).2 l.2⟩
  rw [← S.hull_act (m := g), map_mul, S.act_prod, Multiset.map_add, Multiset.map_replicate, Multiset.map_replicate] at H
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right H (mul_pos p q).le).trans (small both).1)
  conv_rhs => rw [← abs_of_pos (mul_pos p q), ← abs_mul, sub_mul, min_mul_of_nonneg _ _ (mul_pos p q).le]
  simp only [Member.mul_scale]; congr 2 <;> field_simp

theorem excess_source_inf_kernel_sup_eq_rank_mul {K : Lin} [Tensor K] {P : Type} {N : Space K P} (n : N.Valid) {A B : K.Sub Unit} (z) (a : On N.sitesᶜ A) (b : On N.sitesᶜ B) :
    exc (N.source ⊓ (N.kernel z ⊔ A)) (N.source ⊓ (N.kernel z ⊔ B)) = N.rank * exc A B := by
  have e := Heights.inf_inf_sup n.source_on (n.kernel_on z) (Class.top _) a
  simp only [inf_top_eq, top_inf_eq] at e
  rw [← n.rank_eq z, ← excess_inf_sup_of_on_compl₂ n.source_on (n.kernel_on z) a b, Hulls.excess_inf_right_of_le₂ inf_le_left, e, exc, exc, sup_right_comm,
    sup_eq_right.2 (show N.source ⊓ N.kernel z ≤ N.kernel z ⊔ B from inf_le_of_right_le le_sup_left), sup_comm]

theorem balanced_of_near {K : Lin} [Tensor K] [ValuedField K] {P : Type} {v : Weight P} [v.IsMean] {M : Samp K P} {A B : P → K.Sub Unit} [HasLim A] [HasLim B]
    {θ μ r ρ : ℝ} (h : (M * sampledSystem₂ ⊤ A).BalancedAt v θ η μ) (m : ∀ z, M.rank z = r) (a : ∀ z, (sampledSystem₂ ⊤ A).rank z = ρ) (b : ∀ z, (sampledSystem₂ ⊤ B).rank z = ρ)
    (d : (v fun z => dist (B z) (A z)) ≤ ε * ρ) (r0 : 0 < r) (p : 0 < θ) (l : 0 ≤ μ) : (M * sampledSystem₂ ⊤ B).BalancedAt v θ (η + ε) μ := by
  obtain ⟨⟨T, t, oa⟩, T', t', ob⟩ := And.intro (HasLim.out (X := A)) (HasLim.out (X := B))
  obtain ⟨N, n, o, rfl, rfl⟩ := Space.exists_off m r0 (t.union t')
  have := n.hasLim; have := n.source_on; have := n.kernel_on
  simp only [Samp.BalancedAt, show ∀ X : Samp K P, (N.toSample₂ * X).rank = fun z => N.rank * X.rank z from fun _ => funext fun z => by simp [m], a, b,
    Weight.const, Weight.IsMean.mass_eq] at h ⊢
  rw [Space.toSample₂, sampledSystem_mul n.source_on n.kernel_on (by sites) (by sites), Samp.hullAt_sampled, inf_top_eq,
    ← v.hullAt_inf_kernel (N := N.source) (M := lat N.source) θ μ inf_le_left] at h ⊢
  have k := v.hullAt_le_add_dist θ μ N.source (fun z => N.source ⊓ (N.kernel z ⊔ A z)) fun z => N.source ⊓ (N.kernel z ⊔ B z)
  simp (disch := sites) only [dist_eq_excess_add_excess, excess_source_inf_kernel_sup_eq_rank_mul n, ← mul_add, Weight.const_mul, add_comm (exc (A _) _)] at k d
  linear_combination h + k + μ * N.rank * d

variable [Complete Ω] [Tensor E] [Complete E] [IsRich E] {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}

theorem exists_lattice_act {M} (x : X.Over S.const ⊤) (o : ((fn S j).sysMap X).Over (surface S j).const (surface S j).field)
    (h : 𝓛.Q.IsLattice 𝓛.Q.w (sysOver S ((𝓛.emb 0).comp j) ((S.act (ratio u)).sysMap X)) M) :
    ∃ N, 𝓛.IsLattice u ((fn S j).sysMap X) N ∧ M.Close 𝓛.Q.w N := by
  obtain ⟨Y, y, i⟩ := h
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨n, -⟩ := Sys.over_sys.1 x
  have en : fn S j N = Fun.const E (j (S.const.toLin N)) := fnOver_const S j n
  rw [SitedFieldEmbedding.sysMap_sys, en] at o ⊢
  obtain ⟨B, b, -⟩ := 𝓛.exists_values u (Sys.over_sys.1 o).2.1
  rw [SitedFieldEmbedding.sysMap_sys, sysOver_sys, fnOver_const S _ (S.const_act _ n), SitedFieldEmbedding.comp_apply, ← 𝓛.emb_act u n] at y
  obtain ⟨B', _, b', rfl⟩ := Sample.evaluates_iff.1 y
  obtain ⟨C, Φ, φ, rfl⟩ := Samp.iso_iff.1 i
  have := b.hasLim
  have act : 𝓛.Q.Values 𝓛.Q.w (fnOver S ((𝓛.emb 0).comp j) (S.act (ratio u) A)) B := (𝓛.Q.generic.values_twist (.act S (ratio u))).1 (by
    convert (map_fnOver (f := j) (𝓛.emb u) A ▸ b.points : Tracks ..) using 1 <;> simp only [𝓛.emb_comp u, Symmetry.act_member])
  refine ⟨_, ⟨_, b.reduces _, Samp.iso_sampled_relImage φ B⟩, _, _, _, inferInstance, inferInstance, rfl, rfl, le_antisymm ?_ (Weight.nonneg _ fun _ => dist_nonneg)⟩
  exact le_of_le_of_eq (Weight.mono _ fun z => by simpa using dist_relImage Φ Φ (B' z) (B z)) ((𝓛.Q.generic.values_iff act).1 b')

variable (𝓛) in
theorem eventually_balanced_plain (s) (e : 0 < ε) : ∀ᶠ u in 𝓝 0, ∀ {M : Space 𝓛.K 𝓛.Q.P} {θ η μ}, M.Valid → 0 < θ → 0 ≤ μ →
    (M.toSample₂ * 𝓛.Q.plain s).BalancedAt 𝓛.Q.w θ η μ → (M.toSample₂ * 𝓛.plain u s).BalancedAt 𝓛.Q.w θ (η + ε) μ := by
  suffices ∀ᶠ u in 𝓝 0, ∀ {M : Samp 𝓛.K 𝓛.Q.P} {r θ η μ}, (∀ z, M.rank z = r) → 0 < r → 0 < θ → 0 ≤ μ →
      (M * 𝓛.Q.plain s).BalancedAt 𝓛.Q.w θ η μ → (M * 𝓛.plain u s).BalancedAt 𝓛.Q.w θ (η + ε) μ from
    this.mono fun _ h _ _ _ _ m => h (congrFun m.rank_toSample) m.rank_pos
  induction s using Multiset.induction generalizing ε with
  | empty => exact .of_forall fun _ _ _ _ _ _ _ _ _ _ h => h.mono le_rfl (by linarith)
  | cons m s ih =>
    have b (u) := Huge.Values.member (ℋ := 𝓛.toHuge) (u := u) m
    filter_upwards [ih (half_pos e), (𝓛.tendsto_dist (𝓛.member_weight.choose_spec 0 m).field b 0).eventually_le_const
      (show 0 < ε / 2 * (1 / 2) by positivity)] with u ih d M r θ η μ k r0 p l h
    have := (b u).hasLim; have := (b 0).hasLim
    rw [Sample.plain_cons, ← mul_assoc] at h
    replace h := ih (r := r * (1 / 2)) (by simp [k]) (by positivity) p l h
    rw [Huge.plain, Sample.plain_cons, ← mul_assoc, mul_right_comm, ← add_halves ε, ← add_assoc]
    rw [mul_right_comm] at h
    exact balanced_of_near (r := r * (1 / 2) ^ s.card) (by simpa [show ratio 0 = 1 by rw [ratio, map_zero]; simp, Sample.member] using h) (fun z => by rw [Samp.rank_mul, k, Sample.rank_plain])
      (fun _ => 𝓛.Q.rank_member) (fun _ => 𝓛.Q.rank_member) d (by positivity) p l

theorem eventually_skew_mirror_blocks {θ : ℝ} (c c' : Leg) (t : 0 < θ) : ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ r in atTop, ∀ᶠ u in 𝓝 0,
    GenericSurface.AreSmallAndSkew θ (skew δ r * .ofLegs c c' * (ratio u)⁻¹) ((skew δ r).mirror * .ofLegs c c' * (ratio u)⁻¹) := by
  have c0 := c.pos; have c1 := c'.pos
  filter_upwards [eventually_nhdsGT_zero_mul_left c0 (Ioo_mem_nhdsGT t), eventually_nhdsGT_zero_mul_left c1 (Ioo_mem_nhdsGT t),
    self_mem_nhdsWithin] with δ ⟨d, l⟩ ⟨d', l'⟩ d0
  have big {k d : ℝ} (p : 0 < k) (q : 0 < d) : ∀ᶠ r in atTop, d / (k * r) < θ * d :=
    (tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop p)).eventually_lt_const (mul_pos t q)
  filter_upwards [big (div_pos c0 c1) d, big (div_pos c1 c0) d', eventually_gt_atTop 0] with r a b r0
  have near {f g : MainLog → ℝ} (h : f 0 < g 0) (x : Continuous f := by fun_prop) (y : Continuous g := by fun_prop) : ∀ᶠ u in 𝓝 0, f u ≤ g u :=
    (x.continuousAt.eventually_lt y.continuousAt h).mono fun _ => le_of_lt
  simp only [GenericSurface.AreSmallAndSkew, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Member.mul_scale _ _⁻¹, scale_skew_mul d0 r0, scale_mirror_mul d0 r0]
  simp (disch := positivity) [← Real.exp_neg]
  exact ⟨⟨near (by simpa), near (by simpa)⟩, l'.le, near (by simpa)⟩

theorem eventually_flat (poised : 𝓛.Q.Poised 𝓛.Q.w) {x : Fin 2 → ℝ} (c c' : Leg) (x0 : ∀ i, 0 < x i) (e : 0 < ε) :
    ∀ᶠ p in Descent.late, ∀ᶠ u : MainLog in 𝓝 0, 0 ≤ u.1 → ∀ t (T : Set Site), T.Countable → ∃ O κ M, IsUpperBaseAt S j t ε O κ ∧ 𝓛.Holds u O M ∧ Disjoint T M.sites ∧
      ∀ θ > 0, (M.toSample₂ * 𝓛.plain u (blocksFor c c' p x)).BalancedAt 𝓛.Q.w θ ε (x 0 * x 1 * κ) := by
  classical
  wlog e1 : ε ≤ 1
  · exact (this poised c c' x0 one_pos le_rfl).mono fun _ h => h.mono fun _ h u t T c => let ⟨O, κ, M, o, m, d, b⟩ := h u t T c
      ⟨O, κ, M, o.mono le_rfl (by linarith), m, d, fun θ p => (b θ p).mono le_rfl (by linarith) p (mul_pos (mul_pos (x0 0) (x0 1)) o.pos).le⟩
  have := x0 0; have := x0 1; have c0 := c.pos; have c1 := c'.pos
  obtain ⟨w, ⟨w0, w1⟩, -, w2⟩ := ((small (ε := ε / 6 * (x 0 * x 1))).and (small (ε := ε / (8 * (c + c'))))).exists
  obtain ⟨η, η0, flat⟩ := poised c c' (x 0 / c + x 1 / c') w0
  obtain ⟨ch, eq⟩ := exists_change S j
  replace eq (X) : ch.sys X = (fn S j).sysMap X := congrArg₂ sys (eq _) (eq _)
  obtain ⟨ζ, h, ζ0, ζ1⟩ := ((S.eventually_completes (half_pos η0)).and (small (half_pos e))).exists
  obtain ⟨σ, σ0, base⟩ := Exact.exists_isPieceBase ch ζ0
  obtain ⟨z, h, z0, z1⟩ := ((h σ σ0).and (small (half_pos e))).exists
  obtain ⟨θ, h, θ0, θ1⟩ := ((h (σ * z) (by positivity)).and (small one_pos)).exists
  have lim {c} (p : 0 < c) (i) : Tendsto (fun δ => ⌊x i / (c * δ)⌋₊ * (c * δ)) (𝓝[>] 0) (𝓝 (x i)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun δ => x i - c * δ) (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp)))
      tendsto_const_nhds (eventually_nhdsWithin_of_forall fun _ d => (floor_mul_mem (x0 i).le (mul_pos p d)).1)
      (eventually_nhdsWithin_of_forall fun _ d => (floor_mul_mem (x0 i).le (mul_pos p d)).2)
  refine eventually_curry_iff.2 ?_
  filter_upwards [flat σ σ0, eventually_skew_mirror_blocks c c' θ0, self_mem_nhdsWithin, ((lim c0 0).mul (lim c1 1)).eventually_const_lt
    (u := (1 - ε / 3) * (x 0 * x 1)) (mul_lt_of_lt_one_left (by positivity) (by linarith))] with δ flat late (d0 : 0 < δ) vol
  filter_upwards [flat, late, eventually_gt_atTop 0] with r ⟨n, n1, flat⟩ late r0
  filter_upwards [late, eventually_balanced_plain 𝓛 (blocksFor c c' (δ, r) x) (show 0 < ε / 3 by positivity),
    (continuous_fst.rexp.tendsto (0 : MainLog)).eventually (Icc_mem_nhds (a := 2⁻¹) (b := 2) (by norm_num) (by simp)),
    ((continuous_fst.rexp.tendsto (0 : MainLog)).const_mul ((1 - ε / 3) * (x 0 * x 1))).eventually_le_const (lt_of_eq_of_lt (by simp) vol)]
    with u late move (near : u.1.exp ∈ Icc _ _) vol u0 t T cT
  set s := (blocksAt c c' δ r n n).map (· * (ratio u)⁻¹) with hs
  obtain ⟨t', h⟩ := (h _ _ late).exists
  obtain ⟨O, κ, ⟨o, s', piece⟩, o'⟩ := base z z0 t' (t.image (Heights.prod S j s * ·))
  have one : (ratio u).scale 0 = u.1.exp ∧ (ratio u).scale 1 = 1 := by simp
  have k := completes_act (g := ratio u) (h O κ s' o piece.1 piece.2.1 piece.2.2) η0 σ0 (Fin.forall_fin_two.2 ⟨one.1 ▸ near, by norm_num [one.2]⟩)
    (by simpa only [one, mul_one])
  simp only [inv_mul_cancel_right, one, mul_one] at k
  obtain ⟨M, lattice, flat⟩ := flat _ _ k
  have isLate : IsUpperBaseAt S j t ε ((fn S j).sysMap (O * S.prod s)) κ := by
    rw [map_mul, ← eq, sysMap_prod, ← add_halves ε]
    refine (o'.mono le_rfl le_rfl z1 ζ1).isUpperBaseAt_of_isBaseAt.mul ((Degrees.prod _).mono fun i => ?_) fun _ => Finset.mem_image_of_mem _
    have a := (late 0).2.trans (mul_le_of_le_one_left (Member.pos ..).le θ1); have b := (late 1).2.trans (mul_le_of_le_one_left (Member.pos ..).le θ1)
    have a' : (skew δ r * .ofLegs c c' * (ratio u)⁻¹).scale 0 ≤ c * δ * 2 := by
      simpa [d0, mul_comm δ] using inv_le_of_inv_le₀ two_pos near.1
    have b' : ((skew δ r).mirror * .ofLegs c c' * (ratio u)⁻¹).scale 1 ≤ c' * δ * 2 := by simp [d0, mul_comm δ]
    have a : (skew δ r * .ofLegs c c' * (ratio u)⁻¹).scale i ≤ c * δ * 2 := by fin_cases i; exacts [a', a.trans a']
    have b : ((skew δ r).mirror * .ofLegs c c' * (ratio u)⁻¹).scale i ≤ c' * δ * 2 := by fin_cases i; exacts [b.trans b', b']
    simp only [hs, blocksAt, Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul]
    linear_combination (n : ℝ) * (a + b) + 2 * (c + c') * n1 + ((le_div_iff₀ (by positivity)).1 w2 + e) / 4
  obtain ⟨M', lattice, close⟩ := exists_lattice_act (u := u) (M := M) (o.over.mul (S.over_prod s)) isLate.over (by simpa [hs] using lattice)
  obtain ⟨N, holds, off, close'⟩ := lattice.exists_holds isLate.over cT
  have count {c} (p : 0 < c) (i) : ⌊x i / (c * δ)⌋₊ * δ ≤ x i / c := (le_div_iff₀ p).2 (by linarith [(floor_mul_mem (x0 i).le (mul_pos p d0)).2])
  replace flat := flat _ _ (le_add_of_le_of_nonneg (count c0 0) (by positivity)) (le_add_of_nonneg_of_le (by positivity) (count c1 1))
  refine ⟨_, κ, N, isLate, holds, off, fun θ p => ?_⟩
  have := o.pos; have := isLate.over.pos
  have hi : κ / u.1.exp ≤ κ := div_le_self o.pos.le (Real.one_le_exp u0)
  convert move (η := 2 * ε / 3) holds.valid p (by positivity) (((close' _ Huge.w_mem).mul _).balancedAt ((close.mul _).balancedAt (μ := x 0 * x 1 * κ) ?_)) using 1
  · ring
  have rank (X : Samp 𝓛.K 𝓛.Q.P) : (X.map red).rank = X.rank := by simp
  rw [← blocksFor.eq_1 c c' (δ, r)] at flat
  generalize M * 𝓛.Q.plain (blocksFor c c' (δ, r) x) = X at flat
  simp only [Samp.deficit, rank] at flat
  have := 𝓛.Q.w.nonneg (f := X.rank) fun _ => Samp.rank_nonneg ..
  have h := (X.map red).hull_mono 𝓛.Q.w (show κ / u.1.exp * (⌊x 0 / (c * δ)⌋₊ * (c * δ)) * (⌊x 1 / (c' * δ)⌋₊ * (c' * δ)) ≤ x 0 * x 1 * κ by
    grw [hi, (floor_mul_mem (x0 0).le (mul_pos c0 d0)).2, (floor_mul_mem (x0 1).le (mul_pos c1 d0)).2]; exact (mul_rotate ..).le)
  rw [Samp.BalancedAt]
  linear_combination flat + h + X.hull_fibre_le_hullAt 𝓛.Q.w θ (x 0 * x 1 * κ) + 𝓛.Q.w X.rank * (w * hi + κ * ((le_div_iff₀ u.1.exp_pos).2 vol + 2 * w1 + w0))

end RankTwoForms.Lift.Near
