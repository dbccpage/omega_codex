import Gln.GaussianModel.RankTwo.Lift.NearModule.Ruzsa.Countable.Main
import Gln.GaussianModel.RankTwo.Lift.NearModule.Ruzsa.LiftedFixed
import Gln.GaussianModel.RankTwo.Lift.NearModule.Ruzsa.LiftConditions
import Gln.GaussianModel.RankTwo.Lift.NearModule.Ruzsa.PaddingEmbedding.Main

noncomputable section
namespace RankTwoForms.Lift.Near
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Heights Points Set ValuedField Fixed MeasureTheory
open Heights.Cuts (small)

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}
  {V : Set Lattices.Lat}

omit [Complete E] [IsRich E] in
theorem Params.eventually_θ {p : ℝ → Prop} (h : ∀ᶠ π : Params E in params, p π.θ) : ∀ᶠ θ in 𝓝[>] 0, p θ :=
  (eventually_params.1 h).exists.choose_spec.mono fun _ h => h.exists.choose_spec.exists.choose_spec

variable (𝓛 V) in
def Pad.IsMet (Z : Pad S) : Prop := ∃ b ≥ 0, ∃ e > 0, Z.Embeds 𝓛 b e ∧ 9 * e * Z.rank ≤ Z.err ∧
  (1 + e) * (mult b true * volume.real V + mult b false * volume.real Vᶜ + e) ≤ Z.v

theorem share_val_le {T : Form 𝓛} {u ε R A} (c : Copy 𝓛 u T.N T.A (T.space u)) (off : Disjoint used T.sites) (o : On used A) (l : R ≤ T.N)
    (near : ∀ {B}, 𝓛.Values u (fn S j A) B → (𝓛.Q.w fun z => dist (B z) (val 𝓛 A z)) ≤ ε) :
    𝓛.Q.w.share (fun z => 𝓛.emb u T.N ⊓ T.B u z ⊔ val 𝓛 A z) (𝓛.emb u R) ≤ exc (Fun.const E R) (Fun.const E T.N ⊓ T.A ⊔ fn S j A) + T.rank * ε := by
  obtain ⟨B, b, oB⟩ := exists_val 𝓛 u A
  have : 0 < T.rank := c.valid.rank_pos
  grw [← near b, ← (((Huge.Values.const T.N).inf c.values).sup b).share_emb Huge.w_mem, ← Weight.const_mul, Weight.share, Weight.share, ← Weight.map_add]
  refine Weight.mono _ fun z => ?_
  have k := excess_source_inf_kernel_sup_eq_rank_mul c.valid z (On.compl (oB o z) off.symm) (On.compl ((exists_val 𝓛 0 A).choose_spec.2 o z) off.symm)
  have eq (X) (x : On T.sitesᶜ X) : exc (𝓛.emb u R) (𝓛.emb u T.N ⊓ T.B u z ⊔ X) = exc (𝓛.emb u R) (𝓛.emb u T.N ⊓ (T.B u z ⊔ X)) := by
    have e := Heights.inf_inf_sup c.valid.source_on (c.valid.kernel_on z) (Class.top _) x
    simp only [inf_top_eq, top_inf_eq, Form.space_source, Form.space_kernel] at e
    rw [e, inf_comm _ X, ← sup_inf_assoc_of_le _ inf_le_left, inf_comm (_ ⊔ _), Hulls.excess_inf_right_of_le₂ ((𝓛.emb u).mono l)]
  rw [Form.space_kernel, eq (B z) (On.compl (oB o z) off.symm), eq (val 𝓛 A z) (On.compl ((exists_val 𝓛 0 A).choose_spec.2 o z) off.symm)]
  grw [← excess_le_dist₂]
  exact (excess_triangle₄ ..).trans (add_le_add_right k.le _)

theorem hasModules (h : HasFixed 𝓛) (meas : MeasurableSet V) (vol : volume.real V ∈ Ioo 0 1) {s : Finset (SubspacePairCondition Ω)} {t : Finset (Pad S)}
    (met : ∀ q ∈ s, SatisfiedByFixedFrame 𝓛 V q) (pads : ∀ Z : t, Z.1.IsMet 𝓛 V) : HasModules 𝓛 s t := by
  classical
  intro ε ε0
  choose! 𝒜 a0 met using met
  choose b b0 e e0 embeds err few using pads
  have leg (Z : t) := (eventually_near 𝓛 Z.1.A ε0).and (Metric.tendsto_nhds.1 ((𝓛.continuous_emb (j Z.1.N)).tendsto 0) (ε / 6) (by positivity))
  refine Params.eventually_θ (E := E) ?_
  filter_upwards [eventually_lifted (𝒜 := s.biUnion 𝒜) h meas vol (fun a m => let ⟨q, k, m⟩ := Finset.mem_biUnion.1 m; a0 q k a m) b0, s.eventually_all.2 met,
    Params.eventually_legs (eventually_all.2 leg), Params.eventually_pos,
    Params.tendsto_ε.eventually ((small ε0).and ((small one_pos).and (eventually_all.2 fun Z => small (e0 Z))))] with π ⟨δ, δ0, h⟩ met leg θ0 ⟨⟨_, ε1⟩, ⟨_, ε2⟩, ε3⟩
  choose F U cU sub' is carry using fun Z => embeds Z δ δ0
  have part (Z) : U Z ⊆ used ∪ ⋃ Z, U Z := subset_union_of_subset_right (subset_iUnion U Z) _
  obtain ⟨T, κ, R, C, off, large, base, rel, h⟩ := h F (used ∪ ⋃ Z, U Z) (by simp [countable_zone, cU]) subset_union_left fun Z => ⟨(sub' Z).trans (part Z), is Z⟩
  have κ0 := base.frame.pos; have r0 := base.valid.rank_pos
  have f0 (Z) : 0 < (F Z).rank := let ⟨_, _, _, _, i⟩ := is Z; i.valid.rank_pos
  choose! Γ Γ' fits fills using fun q m => met q m base
  choose! R' le share carry using fun Z (m : Z ∈ t) => carry ⟨Z, m⟩ T (R ⟨Z, m⟩) base.valid (off.mono_left (part _)) (rel _).1
    ((rel _).2.trans (mul_le_mul_of_nonneg_right (ε3 _).2 (mul_pos r0 (f0 _)).le))
  have res : reserved ⊆ used := by grind
  have oN := On.compl base.valid.source_on (base.off.mono_left res)
  refine ⟨{
    N := T.N, A := Fun.const E T.N ⊓ T.A, κ, r := T.rank, pos := κ0, r_pos := r0, rank := (Hulls.excess_inf_right_of_le₂ le_rfl _).trans base.valid.rank_eq
    neutral := base.valid.neutral, field := Class.inf _ (const_mem_field S j _) base.valid.field, le := inf_le_left, off_source := oN
    off := Class.inf _ ((Fun.const E).on oN) (On.compl base.valid.kernel_on (base.off.mono_left res)), B := fun u z => 𝓛.emb u T.N ⊓ T.B u z
    values := fun u => (Huge.Values.const T.N).inf (base.valid.values u), b := val 𝓛, values' := fun A => (exists_val 𝓛 0 A).choose_spec.1
    Γ, Γ', fits, R := R' }, C, large.trans (by gcongr), ?_⟩
  filter_upwards [h, eventually_all.2 fun Z : t => carry Z Z.2 (κ * T.rank * ε / 2) (by positivity), eventually_gt_atTop 0]
    with Θ ⟨Y, leY, oY, cost, rank, x, y, x0, y0, long, G, most, h⟩ carry Θ0
  have xy := third_pos x0
  have oY' : On reservedᶜ Y := On.mono oY (compl_subset_compl.2 (res.trans subset_union_left))
  refine ⟨Y, x, y, leY, oY', cost, rank.trans (by gcongr), x0, fun u m => legBox_mono le_rfl ε2 (leg u (y0 m)).2, long,
    le_trans (measureReal_mono ?_ (measure_ne_top_of_subset sdiff_subset (by simp))) (most.trans (by gcongr))⟩
  refine fun u ⟨m, bad⟩ => ⟨m, fun g => bad ?_⟩
  obtain ⟨⟨hu, l, bal, O, X, W, d, core, cancel, later⟩, h⟩ := h u m g
  obtain ⟨leg, u1⟩ := leg u hu
  refine ⟨fun Z m => ?_, fun Z m => ?_, fun q m => ?_⟩ <;> dsimp only
  · linear_combination share_val_le (base.copy u) base.off (On.mono Z.on_A (by grind)) (le Z m) (leg ⟨Z, m⟩).1 + share Z m + T.rank * err ⟨Z, m⟩
  · have k := carry ⟨Z, m⟩ u (legBox_mono le_rfl ε2 u1) Y leY (On.mono oY (compl_subset_compl.2 (part _)))
    have : 0 ≤ Z.rank := exc_nonneg ..
    have := e0 ⟨Z, m⟩; have f0 := f0 ⟨Z, m⟩
    have mass (i) : (page 𝓛 V i).mass = volume.real (bif i then V else Vᶜ) := by
      cases i <;> simp only [page, Weight.mass_restrict, Bool.false_eq_true, iff_false, iff_true]; exacts [prob_plane 𝓛 meas.compl, prob_plane 𝓛 meas]
    grw [h ⟨Z, m⟩, (ε3 ⟨Z, m⟩).2] at k
    simp only [Fintype.sum_bool, mass, Bool.cond_true, Bool.cond_false] at k
    have move : excMod Θ (𝓛.emb u Y ⊓ 𝓛.emb 0 (j Z.N)) (𝓛.emb u (Y ⊓ j Z.N)) ≤ 3 * (κ * T.rank) * (ε / 6) := by
      have := j.on Z.on_N; have : zone 1 ⊆ reserved := by grind
      grw [reducedExcess_le_excess _ _ Θ0, (𝓛.emb u).map_inf, ← Lin.Sub.pow_unit (𝓛.emb 0 _), ← Lin.Sub.pow_unit (𝓛.emb u (j _)),
        exc_inf_pow_eq_rk_mul (by sites) (by sites), excess_le_dist₂, dist_comm, (leg ⟨Z, m⟩).2, (𝓛.emb u).rk_eq]
      gcongr; linear_combination (abs_le.1 rank).2 + κ * T.rank * ε2
    linear_combination (norm := (field_simp; linarith only)) excMod_triangle (𝓛.emb u Y ⊓ 𝓛.emb 0 (j Z.N)) (𝓛.emb u (Y ⊓ j Z.N)) (𝓛.emb u (R' Z)) Θ0 +
      move + k + κ * T.rank * Z.rank * few ⟨Z, m⟩
  · rw [(𝓛.emb u).map_inf]
    exact le_trans (by gcongr; linarith) (fills q m ⟨hu, l, bal, O, X, W, d, core, cancel, fun a k => later a (Finset.mem_biUnion.2 ⟨q, m, k⟩)⟩)

theorem hasLift (h : HasFixed 𝓛) (poised : 𝓛.Q.Poised 𝓛.Q.w) (seeds : 𝓛.HasSeeds) : HasLift 𝓛 := fun V meas vol => by
  refine ⟨{q | SatisfiedByFixedFrame 𝓛 V q}, {Z | Z.IsMet 𝓛 V}, fun s t a b => hasModules h meas vol a fun Z => b Z.2, fun c c' => eventually_lift_satisfies_condition poised seeds meas c c', @fun c c' z ε z0 ε0 => ?_⟩
  have c0 := c.pos; have c1 := c'.pos
  have lim : Continuous fun e => (1 + e) * (mult ![c * (z + e), c' * (z + e)] true * volume.real V + mult ![c * (z + e), c' * (z + e)] false * volume.real Vᶜ + e) := by
    simp only [mult, Bool.cond_true, Bool.cond_false]; fun_prop
  obtain ⟨e, few, ⟨e0, e1⟩, -, e2⟩ := ((lim.continuousWithinAt.eventually_le_const (lt_add_of_pos_right _ ε0)).and ((small one_pos).and (small (ε := ε / 9)))).exists
  obtain ⟨η, η0, k⟩ := hasPads 𝓛 c c' z0 e0 e1
  exact ⟨η, η0, fun X Z box eq err v => ⟨_, Fin.forall_fin_two.2 ⟨(by positivity : 0 ≤ c * (z + e)), (by positivity : 0 ≤ c' * (z + e))⟩, e, e0, k X Z box eq,
    (mul_le_mul_of_nonneg_right (by linarith) (exc_nonneg ..)).trans err, few.trans (le_trans (by simp [mult]; linarith) v)⟩⟩

theorem hasDemands (h : HasFixed 𝓛) (poised : 𝓛.Q.Poised 𝓛.Q.w) (seeds : 𝓛.HasSeeds) : HasDemands 𝓛 := (hasLift h poised seeds).hasDemands

end RankTwoForms.Lift.Near
