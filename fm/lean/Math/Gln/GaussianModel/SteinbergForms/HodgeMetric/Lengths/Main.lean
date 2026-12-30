import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.Construction
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.GenericImage
import Gln.GaussianModel.SteinbergForms.HodgeMetric.FractionRing.Main
import Gln.GaussianModel.SteinbergForms.Variety.Stars.Absorption
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Monomials.DivisorSections

noncomputable section

namespace SteinbergForms.Cover
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass RankTwoForms Filter Topology Filling Lin.Sub Lengths
open SteinbergRankThree (Bop)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Γ P : Type} [Group Γ] {G : DimGroup} [MulAction G P] {Y : Fibre n K}
  {V : Variety K G P} [V.Generating] {T : Y.Toric Γ} {v : V.Var} {φ : Mapped T v} {X : K.Sub Unit} {ε : ℝ}

theorem Lengths.Pulls.exists_form {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)] {𝒜} {h : v.IsForms 𝒰 𝒜} {erg Φ} (pull : Pulls φ h erg Φ) (x : v.field X) (p : 0 < ε) :
    ∃ w : ℝ, ∃ a ∈ Y.forms (.std n (w • Φ 1 + both ε)), (Y.gauss.mean fun y => dist (Bop.val (a y)).range (φ.emb y X)) < 10 * ε := by
  obtain ⟨C, c, compl⟩ := v.rich_field.exists_isCompl (le_baseConstantPart x)
  obtain ⟨π, mπ, ker, -⟩ := v.rich_field.exists_map x c (rk_add_of_isCompl compl)
  obtain ⟨W, large⟩ := v.exists_thin_sections (Class.top _) x p
  obtain ⟨U, u, large, oπ⟩ := Site.exists_large (large.and (eventually_on π.graph))
  obtain ⟨z, sub⟩ := exists_frame u
  replace oπ := On.mono oπ sub
  obtain ⟨M, mem, wide, d⟩ := v.exists_frame_off (Set.countable_range z) (w := max W 1 • 1) fun _ => by simp
  obtain ⟨S, const, le, thin⟩ := large M mem (by simp [wide, Width.least]) (d.mono_right sub)
  rw [top_inf_eq] at le
  obtain ⟨t, m, charts⟩ := exists_isChart h mem
  choose α thin m using fun i => (thin.and (m i)).exists
  obtain ⟨L, k, e, lim, chart⟩ := charts α m
  obtain ⟨L, e, chart, aL, ae⟩ := chart.exists_apart d
  have columns i : ∃ c : K.Map Unit (Fin (k i)), (v.const c.graph ∧ c.range ≤ M.space.pow _) ∧ ((e i).comp c).range = (e i).image (S.pow _) := by
    obtain ⟨C, m, l, -, sum, r⟩ := v.rich.exists_compl_in (v.field_le_overfield_const (Class.HasMap.preimage (chart.jet i).field (Class.bot _))) (Class.pow _ const)
    obtain ⟨c, m, a, b⟩ := v.rich.exists_general_map (Y := fun _ : Unit => (⊤ : K.Sub Unit)) (fun _ => Class.top _) m
    refine ⟨c, ⟨m, a.trans (l.trans (pow_mono le))⟩, ?_⟩
    rw [Lin.Map.range, Lin.Map.image_comp, ← sum, Lin.Map.image_sup, inf_comm, Lin.Map.image_inf_preimage, inf_bot_eq, bot_sup_eq]
    exact congrArg _ (eq_of_le_of_rk_le a ((b ()).ge.trans' (le_min (by rw [r, ← Lin.Map.rk_image]; exact rk_mono le_top) le_rfl)))
  choose c sec range using columns
  have mt := h.field (chart.mem sec)
  obtain ⟨f, graph⟩ : ∃ f : Op (FieldUltrapower 𝒰 K), f.graph = ulim 𝒰 fun _ => π.graph := Op.exists_graph.2 (by rw [← ultralimit_map₂, ← ultralimit_comap]; simp)
  have mf : f ∈ opsIn 𝒰 v.field := show v.field.upow 𝒰 f.graph from graph ▸ SubField.uprod_ultralimit (.of_forall fun _ => mπ)
  obtain ⟨q, triv, aq⟩ := pull.exists_triv chart.line (funext fun _ => congrFun chart.width _) M.width_pos aL
  replace aq : φ.pull f ⫫ q := aq.symm.of fun g e => by
    rw [← φ.dominant.pull_smul g mf]
    refine congrArg _ (Op.graph_inj.1 ?_)
    rw [Op.graph_smul, graph, ← ultralimit_perm, On.fixed oπ (Set.forall_mem_range.2 (Laurent.Frame.smul_eq_iff.1 e))]
  obtain ⟨b, -, u, a, form, eq⟩ := triv.mult _ ((φ.mem_hom h).2 ⟨_, chart.mem sec, rfl⟩) (.std n (Φ M.width + both ε) - .poles n (Φ M.width)) fun _ => by simpa
  have norm {f : Op (FieldUltrapower 𝒰 K)} {g : ℕ → K.Map Unit Unit} (e : f.graph = ulim 𝒰 fun i => (g i).graph) : Tendsto (fun i => rk (g i).range) 𝒰 (𝓝 ‖f‖) := by
    simp only [← Op.rk_range, Op.range, Lin.Map.image, relImage_top, e, ← ultralimit_map₂]; exact tendsto_rk_ultralimit ..
  have lo : rk X - 5 * ε ≤ ‖Frac.of 𝒰 a‖ := by
    rw [eq, Frac.norm_mul_unit _ u, Frac.norm_unit_mul _ triv.unit, φ.dominant.norm_pull mt]
    refine le_of_tendsto_of_tendsto' (by simpa using lim.const_mul (rk X - 5 * ε)) (norm (graph_section ..)) fun i => ?_
    grw [range, Lin.Map.rk_image, ← Twigs.excess_inf_eq_of_le₂ (pow_mono le), inf_comm, (chart.jet i).ker, excess_pow, ← (thin i).1]
    simp [mul_left_comm]
  have hi : ‖φ.pull f * Frac.of 𝒰 a‖ ≤ 2 * ε := by
    rw [eq, ← mul_assoc, ← mul_assoc, comm _ _ aq, Frac.norm_mul_unit _ u, mul_assoc, Frac.norm_unit_mul _ triv.unit, ← φ.dominant.pull_mul mf mt,
      φ.dominant.norm_pull (mul_mem mf mt)]
    refine le_of_tendsto_of_tendsto' (norm (g := fun i => π.comp ((e i).comp (c i))) (by rw [Op.graph_mul, graph, graph_section, ← ultralimit_relComp]; simp only [Lin.Map.graph_comp]))
      (by simpa using lim.const_mul (2 * ε)) fun i => ?_
    have l : (X ⊔ M.K v.pt (α i)).pow _ ≤ (e i).preimage X := by
      have := Twigs.preimage_sup_pow (A := ⊥) (On.indep_compl (ker ▸ Class.HasMap.preimage oπ (Class.bot _) : On _ X) (on_of_apart ae i)).symm .bot_left
      rw [bot_sup_eq, Twigs.pow_unit] at this
      grw [this, pow_sup, ← (chart.jet i).ker, inf_le_right, sup_comm]
    grw [Lin.Map.range, Lin.Map.image_comp, Lin.Map.rk_image, ker, ← Lin.Map.range, range, ← Twigs.excess_preimage₃, excess_mono₃ le_rfl l, excess_pow, (thin i).2]
    simp [mul_left_comm]
  have g := ((φ.dominant.hasGraph (fun _ => mπ) graph.symm).mul_add (y := Frac.val (Frac.of 𝒰 a)) (Rand.hasGraph_mk.2 .rfl)).1.norm_eq
  have t := ((tendsto_joint 𝒰 (fun _ => Y.gauss.mean) fun p => rk (((φ.emb p.2 π.graph).relComp (Bop.val ((a p.1).1 p.2)).graph).map .snd)).const_mul 2).sub
    (Frac.tendsto_rank 𝒰 a)
  replace hi := g.ge.trans hi
  obtain ⟨i, l⟩ := (t.eventually_lt_const (u := 10 * ε - rk X) ((sub_le_sub (mul_le_mul_of_nonneg_left hi two_pos.le) lo).trans_lt (by linarith))).exists
  refine ⟨max W 1, (a i).1, by simpa only [add_sub_cancel, ← map_smul, ← wide] using form i, ?_⟩
  have e (y) (b : K.Map Unit Unit) : rk (((φ.emb y π.graph).relComp b.graph).map .snd) = exc b.range (φ.emb y X) := by
    rw [← ker, (φ.emb y).map_preimage mπ (Class.bot _), PHom.map_bot, ← Lin.Map.rk_image, ← (φ.emb y).graph_onMap mπ, ← relImage_top, relImage_relComp]; rfl
  simp only [e, Frames.List.rank, Bop.rank] at l
  simp only [dist_eq_two_mul_excess, (φ.emb _).rk_eq x, Weight.map_sub, Weight.map_add, Weight.const_mul, Weight.const, Weight.IsMean.mass_eq]; linarith

variable (φ) in
def Mapped.Collapses (j : Fin 2) : Prop := ∀ X : K.Sub Unit, v.field X → ∀ ε > 0, ∃ w : Fin 2 → ℝ, w j ≤ ε ∧ ∃ a ∈ Y.forms (.std n w),
  ∀ u : Y.Vertex, u.mean ∈ φ.good → (u.mean fun y => dist (Bop.val (a y)).range (φ.emb y X)) ≤ ε

theorem Lengths.Pulls.pos {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)] {𝒜} {h : v.IsForms 𝒰 𝒜} {erg Φ} (pull : Pulls φ h erg Φ) (ne : ∀ j, ¬φ.Collapses j) :
    (Φ 1).Pos := fun j => (pull.nonneg zero_le_one j).lt_of_ne' fun z => ne j fun X x ε p => by
  obtain ⟨w, a, m, l⟩ := pull.exists_form x (show 0 < ε / 10 by positivity)
  refine ⟨_, by simp [show Φ 1 j = 0 from z, both]; linarith, a, m, fun u good => (l.le.trans_eq' ?_).trans (by linarith)⟩
  simp only [dist_eq_rk, Weight.map_sub, ((HodgeMetricFramesVote.Approx.val m).sup (φ.approx x)).mean_rk_eq u _ good φ.chow.le,
    ((HodgeMetricFramesVote.Approx.val m).inf (φ.approx x)).mean_rk_eq u _ good φ.chow.le]

variable (φ) (erg : T.Ergodic) (flags : T.Flags) (dim : G.m + 1 = n) (all : v.frames = V.frames) {x : P} (dense : ∃ᶠ y in V.generic, ∃ g : G, g • x = y)
  (ne : ∀ j, ¬φ.Collapses j)
include erg flags dim all dense ne

theorem Mapped.exists_framed {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)] {𝒜} (h : v.IsForms 𝒰 𝒜) :
    ∃ (ρ : φ.Hodge h) (F : Framed Y V φ.pt), ρ.Onto ∧ (∀ a, ρ.map (F.width a) = a) ∧ ∀ w, F.width (ρ.map w) = w := by
  obtain ⟨Φ, mono, triv⟩ := (φ.hasLimits h erg flags).exists_pullback
  have pull : Pulls φ h erg Φ := ⟨mono, triv⟩
  obtain ⟨F, inv⟩ := pull.exists_framed dim all (φ.tendsto_pt all dense _ φ.chow.le) (pull.pos ne)
  obtain ⟨σ, c, p, e⟩ := F.diagonal
  exact ⟨⟨erg, Φ, triv⟩, F, fun a l => ⟨_, e a ▸ fun k => mul_nonneg (p k).le (l _), inv.1 a⟩, inv⟩

theorem Mapped.nonempty_framed [V.Smooth] : Nonempty (Framed Y V φ.pt) :=
  have ⟨_, h⟩ := v.exists_isForms (𝒰 := hyperfilter ℕ) Nat.hyperfilter_le_atTop
  (φ.exists_framed erg flags dim all dense ne h).choose_spec.nonempty

end SteinbergForms.Cover
