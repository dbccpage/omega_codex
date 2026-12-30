import Gln.GaussianModel.SteinbergForms.Deformation.Chow.GridSections
import Gln.GaussianModel.SteinbergForms.Deformation.Chow.HermiteInterpolation

noncomputable section
namespace SteinbergForms.Deform
open Filter Topology GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree.Half SteinbergRankThree.Lam MeasureTheory Set Function MulOpposite
open SteinbergRankThree (AdicField Bop ordOp on_ordOp)
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K]

theorem le_rk_iInf_ker {ι : Type} (F : ι → Bop K) (C : ι → ℝ) {ρ : ℝ}
    (h : ∀ᶠ t in atTop, ∃ e, IsProj univ e ∧ ρ ≤ e.rank ∧ ∀ j, ‖F j * e‖ ≤ (ℓ : ℝ) ^ (C j - t)) : ρ ≤ rk (⨅ j, (F j).val.ker) := by
  refine ge_of_tendsto' ((continuous_rk.tendsto _).comp (tendsto_finsetInf fun j => (F j).val.ker)) fun s => ?_
  have := (tendsto_lead_atBot (s.inf fun j => (F j).val.submodulePreimage (ball (-C j)))).comp tendsto_neg_atTop_atBot
  simp only [Hom.map_finsetInf, core_preact, core_ball] at this
  refine ge_of_tendsto this (h.mono fun t ⟨e, p, l, k⟩ => l.trans ?_)
  rw [Bop.rank, ← red.rk_eq, ← lead_lat _ le_rfl, ← p.lattice_eq, lead, neg_zero, twist_zero]
  refine rk_mono (fib.mono ?_)
  rw [neg_neg, Hom.map_finsetInf]; refine Finset.le_inf fun j _ => ?_
  rw [← preact_twist, ← act_le_iff, ← Bop.lattice_mul]
  simpa [← sub_eq_add_neg] using Bop.lattice_le_sup_ball (a := F j * e) (b := 0) (t := t - C j) (by simpa using k j)

variable [AdicField σ K] {α : Type} [Fintype α] [DecidableEq α] {B : Bounds} {r x T : Width} {X : Deformation α K 6 B r} {A : Lam.Framing K}
  {Y : α → K.Sub Unit} {a : α} {S M : K.Sub Unit} {V Z : Set LeafGroup} {β κ κ' ν ε μ t : ℝ} {z : Hs₂} {q : Fibre σ α} [IsEmpty q.Rel] {P : Bop K}

variable (A Y a q M P κ' ν μ t) in
structure Target : Prop where
  holds : q.Holds Y a M
  off (b) : On A.source.sitesᶜ (Y b)
  proj : IsProj A.source.sitesᶜ P
  range : (1 - P).val.range = M
  lt : q.corank (update Y a ⊥) < κ'
  part : t ∈ Ioc 0 1
  pos : 0 < μ
  nonneg : 0 ≤ ν
  gap : μ + ν ≤ q.share K a * (1 - t)

theorem Bounded.excess_piece_le₄ (bd : Bounded X A Y a x S V β κ ν) (tg : Target A Y a M κ' ν μ t q P) (hS : S ≤ A.source.space) (b : β ∈ Ioo 0 1) (e : 0 < ε) (κ0 : κ ≤ κ') (p : r.Pos)
    (thick : ∀ j, β ≤ T j ∧ 8 * T j ≤ t * (ε / B.C * r j)) (hz : z ∈ region Hs₂ 0) {δ g} (h : MeasurableSet Z) (win : Z ⊆ A.label.window) (sub : Z ⊆ G.toGc g • V)
    (near : ∀ θ ≥ 0, (X.fibre g (unitMat δ) z).ThetaConfigurationLe K q θ (ε * θ)) :
    exc S (P.val.preimage (A.source.sub (LinearMap.ker (Lam.jetsOn A.label.toCuts Z (unitMat δ • z) {T})))) ≤
      (8 * m + 1) ^ (2 * m) * 𝔾.vol T * (A.label.unit * volume.real Z * ((κ' - κ + 2 * ε) / μ)) := by
  obtain ⟨c, n, idem, rfl⟩ := Bop.exists_proj S
  obtain ⟨v, bdd, int⟩ := (eventually_small A (A.label.app (view x (unitMat δ)) A.source.sec) c).exists
  let s := op (c * Bop.power K v) • A.label.app (view x (unitMat δ)) A.source.sec
  obtain ⟨ι, _, C, card, H⟩ := exists_thick A.label.toJets ⟨b.1, b.2.le⟩ (fun j => (thick j).1) hz
  set E := cell A.label Z β
  have pr := isProj_cell A h β
  have six {z} (m : z ∈ region Hs₂ 0) : z ∈ region Hs₂ 6 := region_mono (by simp) m
  have ran (a b : Bop K) : (a * b).val.range ≤ a.val.range := (Bop.range_mul ..).trans_le (Lin.Map.image_mono _ le_top)
  obtain ⟨C1, t0, μ0, β0, κ0⟩ := And.intro B.one_le (And.intro tg.part.1 (And.intro tg.pos (And.intro b.1 (sub_nonneg.2 κ0))))
  have comm {u : Bop K} (o : u.On A.source.sites) := tg.proj.lies.commute o disjoint_compl_left
  have off : A.label.Off (P * A.label.cut Z) := .mul (fun _ => (comm ((on_ordOp ..).mono A.source.chart_subset)).symm) (A.label.off_cut Z)
  have thin : ∀ᶠ θ in atTop, ∀ y ∈ region Hs₂ 0, (∀ v : Var Hs₂, ‖coord y v - coord z v‖ ≤ (ℓ : ℝ) ^ (-(t * θ / (4 * T v.1)))) →
      ∃ u : Bop K, u.rank ≤ E.rank * ((κ' - κ + 2 * ε) / μ) ∧ ‖P * (E * s y) - u‖ ≤ (ℓ : ℝ) ^ (-(t * θ)) := by
    filter_upwards [eventually_gt_atTop 0, eventually_all.2 fun j => (tendsto_id.atTop_div_const (by have := p j; positivity : 0 < ε / B.C * r j)).eventually_ge_atTop (B.C : ℝ),
      tg.holds.eventually_le q a A.source.countable tg.off (by simpa [← tg.range] using Lies.span tg.proj.compl.lies.lattice) tg.lt] with θ θ0 big up y hy d
    obtain ⟨u, n, lat, -, low⟩ := exists_smith (E * s y) M (mul_le_of_le_one_left θ0.le tg.part.2)
    have n : ‖s y * u‖ ≤ 1 := by grw [norm_mul_le, n, mul_one]; exact int y (six hy)
    have le := (X.slow g (unitMat δ) z (six hz) y (six hy) θ θ0.le (ε / B.C) (by positivity) fun j => Fin.lastCases (by simp; positivity) fun k =>
      (d ⟨j, k⟩).trans (Real.rpow_le_rpow_of_exponent_le Bop.one_lt.le (by
        have := p j; have := β0.trans_le (thick j).1
        have : 2 * (θ / (ε / B.C * r j)) ≤ t * θ / (4 * T j) := by rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [thick j]
        linarith [show B.C ≤ θ / _ from big j]))).1.trans (near θ θ0.le)
    rw [mul_div_cancel₀ _ (by positivity)] at le
    have eq : A.label.app (view x (unitMat δ)) A.source.sec y * (c * Bop.power K v * u) = s y * u := (mul_assoc ..).symm
    have one := bd δ g Z h win sub y hy (c * Bop.power K v * u) ((ran ..).trans (ran ..)) (eq ▸ n) θ θ0.le
    have two := le.probed (Y := Y) a (by positivity) pr θ0.le (Bop.norm_le_one_iff.1 n)
    have three := up E _ pr n
    rw [eq] at one; rw [← mul_assoc E] at three
    have : (P * (E * s y)).lattice ≤ (Bop.power K (t * θ)).1.lattice ⊔ (P * (E * s y * u)).lattice := by
      grw [Bop.lattice_mul, lat, act_sup, act_sup, ← Bop.lattice_mul, act_sub, ← tg.range, ← Bop.range_mul, mul_sub, mul_one, tg.proj.idem, sub_self,
        tg.proj.lies.act_le (by simp) tg.proj.norm_le]
      simp [Bop.lattice]
    obtain ⟨i, j, ni, -, f⟩ := Bop.lattice_le_sup₂_iff.1 this
    refine ⟨P * (E * s y * u) * j, ?_, by grw [f, add_sub_cancel_right, norm_mul_le, ni]; simp⟩
    grw [Bop.rank_mul_le_left, Bop.rank_mul_le_right, Bop.rank_mul_le_right, ← mul_div_assoc, le_div_iff₀ μ0]
    refine le_of_mul_le_mul_right ?_ θ0
    linear_combination one + two + three + mul_le_mul_of_nonneg_left low (q.share_nonneg (K := K) a) +
      mul_le_mul_of_nonneg_left tg.gap (mul_nonneg u.rank_nonneg θ0.le) + mul_le_mul_of_nonneg_left (Bop.rank_mul_le_right (c * (Bop.power K v).1) u) (mul_nonneg tg.nonneg θ0.le)
  have main := le_rk_iInf_ker (ρ := 1 - Fintype.card ι * (E.rank * ((κ' - κ + 2 * ε) / μ))) (fun y => P * Lam.jetsOn A.label.toCuts Z z {T} s y) C <| by
    have lim := tendsto_id.const_mul_atTop (two_pos (α := ℝ))
    filter_upwards [lim.eventually H, (lim.atTop_div_const t0).eventually thin] with τ ⟨y, d, H⟩ thin
    rw [mul_div_cancel₀ _ t0.ne'] at thin
    choose u rank small using fun j => thin _ (d j).1 (d j).2
    obtain ⟨π, n, i, k⟩ := Bop.exists_proj (Finset.univ.inf fun j => (u j).val.ker)
    refine ⟨π, ⟨on_univ _, n, i⟩, ?_, fun w => ?_⟩
    · have := (exc_finsetInf_le_sum₂ (s := .univ) (a := fun _ => ⊤) (b := fun j => (u j).val.ker)).trans (Finset.sum_le_sum fun j _ => (rank j).trans' (by simp [excess_eq_rank_sub_rank_inf₂, ← rank_add_rk_ker (u j)]))
      simp only [← k, excess_eq_rank_sub_rank_inf₂] at this; simp at this; rw [show π.rank = rk π.val.range from rfl]; linarith
    have := H (A.label.left (P * A.label.cut Z) (op π • s))
      (by rw [funext (off.left_apply _)]; simpa [s] using
        (bdd.mul_right (a := π) (u := 0) (by simpa)).mul_left off (u := 0) (by grw [norm_mul_le, tg.proj.norm_le, A.label.norm_cut]; simp))
      (fun j => by
        refine le_of_eq_of_le (congrArg _ ?_) (((norm_mul_le _ π).trans (mul_le_of_le_one_right (norm_nonneg _) n)).trans (small j))
        rw [sub_mul, mul_eq_zero_of_le (k.trans_le (Finset.inf_le (Finset.mem_univ j))), off.left_apply]
        simp [E, cell, mul_assoc, (comm ((on_ordOp ..).mono A.source.chart_subset)).left_comm]) w
    rw [← Module.End.mul_apply, ← (off.commute_app (Lam.Cells.isOper_stair ..)).eq, Module.End.mul_apply, off.left_apply] at this
    simpa [Lam.jetsOn_apply, Cuts.only_apply, mul_assoc] using this
  obtain ⟨π, -, -, k⟩ := Bop.exists_proj (c.val.range ⊓ ⨅ y, (P * Lam.jetsOn A.label.toCuts Z z {T} s y).val.ker)
  have fix {c : Bop K} (i : c * c = c) (l : π.val.range ≤ c.val.range) : c * π = π := Bop.ext <| Lin.Map.ext fun y => by
    obtain ⟨w, -, e⟩ := Lin.Map.mem_image.1 (l (Lin.Map.mem_image.2 ⟨y, by simp, rfl⟩))
    simpa [e] using congr(Bop.val $i w)
  have mem : op (P * π) • A.source.sec ∈ LinearMap.ker (Lam.jetsOn A.label.toCuts Z (unitMat δ • z) {T}) := jetsOn_eq_zero_of_view (x := x) <| DFunLike.ext _ _ fun y => by
    have zero := mul_eq_zero_of_le (k.trans_le (inf_le_of_right_le (iInf_le _ y)))
    have o := Jets.on_app (Lam.Cells.isOper_stair {T} z) A.source.chart_subset (Jets.on_app (isOper_view x (unitMat δ)) A.source.chart_subset A.source.on_sec) y
    simp only [s, map_smul, Jets.smul_apply, MulOpposite.unop_op, Lam.jetsOn_apply, Cuts.only_apply] at zero ⊢
    rw [mul_assoc, mul_assoc _ (c * _), mul_assoc c, ((Bop.on_power (K := K) ∅ v).central π).eq, ← mul_assoc c, fix idem (k.trans_le inf_le_left),
      (comm (((A.label.on_cut Z).mono A.source.label_subset).mul o)).left_comm] at zero
    simpa [← mul_assoc] using zero
  rw [A.source.mem_iff (.ker _) (Submodule.smul_mem _ _ A.source.sec_mem), map_smul, op_smul_eq_mul, ← Label.Source.proj, ← (comm A.source.on_proj).left_comm,
    fix A.source.proj_mul_proj (k.trans_le (inf_le_of_left_le hS)), Bop.range_mul, Lin.Map.image_le_iff, k] at mem
  have := A.label.unit_pos
  grw [← mem, ← card, excess_inf_le₂, excess_self₃, zero_add, excess_mono₃ le_top le_rfl, excess_of_ge₂ le_top, ← main, rank_cell _ h win b.1 b.2,
    div_le_self (by positivity) (Nat.one_le_cast.2 (2 * m).factorial_pos)]
  simp only [rk_top, Nat.card_unique]; exact le_of_eq (by push_cast; ring)

theorem Bounded.excess_cell_le₂ (bd : Bounded X A Y a x S V β κ ν) (tg : Target A Y a M κ' ν μ t q P) (hS : S ≤ A.source.space) (b : β ∈ Ioo 0 1) (e : 0 < ε) (κ0 : κ ≤ κ')
    (p : r.Pos) (thick : ∀ j, β ≤ T j ∧ 8 * T j ≤ t * (ε / B.C * r j)) (hz : z ∈ region Hs₂ 0) (hV : V ∈ 𝓝 1) {g} (eq : X.fibre g 1 z = q) {C : Set G}
    (c : IsCompact C) (near : C ⊆ B.near ε) {Z : Set Gd} (h : MeasurableSet Z) (sub : Z ⊆ (fun u => (LeafGroup.toTranslationGroup (G.toGc u))⁻¹) '' C) :
    exc S (A.source.sub (Lam.cellKer A.label.toCuts (Lam.place (G.toGc g) z) (Z ×ˢ Iic T)) ⊔ M) ≤
      (8 * m + 1) ^ (2 * m) * 𝔾.vol T * (A.label.unit * Lam.haarRatio * ((κ' - κ + 2 * ε) / μ)) * volume.real Z := by
  set k := (8 * m + 1) ^ (2 * m) * 𝔾.vol T * (A.label.unit * Lam.haarRatio * ((κ' - κ + 2 * ε) / μ))
  let N (Z : Set Gd) := P.val.preimage (A.source.sub (Lam.cellKer A.label.toCuts (Lam.place (G.toGc g) z) (Z ×ˢ Iic T)))
  replace c := c.image (f := fun u => (LeafGroup.toTranslationGroup (G.toGc u))⁻¹) (by fun_prop)
  obtain ⟨O, -, l, H⟩ : ∃ O, MeasurableSet O ∧ (fun u => (LeafGroup.toTranslationGroup (G.toGc u))⁻¹) '' C ⊆ O ∧ ∀ Z ⊆ O, MeasurableSet Z → volume Z ≠ ⊤ → exc S (N Z) ≤ k * volume.real Z := by
    refine c.induction_on ⟨∅, .empty, le_rfl, fun Z l _ _ => ?_⟩ (fun _ _ l ⟨O, a, b, c⟩ => ⟨O, a, l.trans b, c⟩)
      (fun _ _ ⟨O, o, l, a⟩ ⟨U, u, l', b⟩ => ⟨_, o.union u, union_subset_union l l', fun Z l h f => ?_⟩) (forall_mem_image.2 fun u hu => ?_)
    · obtain rfl := subset_empty_iff.1 l
      simp only [N, empty_prod, Lam.cellKer_empty, A.source.sub_top, measureReal_empty, mul_zero]
      exact (excess_eq_zero₂.2 (hS.trans (Lin.Map.image_le_iff.1 ((image_eq_inf tg.proj.lies (by simpa using A.source.on_space)).trans_le inf_le_right)))).le
    · grw [← measureReal_inter_add_sdiff o f, mul_add, ← a _ inter_subset_right (h.inter o) (measure_ne_top_of_subset inter_subset_left f),
        ← b _ (sdiff_subset_iff.2 l) (h.diff o) (measure_ne_top_of_subset sdiff_subset f), ← excess_inf_le₂]
      simp only [N, ← Lin.Map.preimage_inf, ← A.source.sub_inf, ← Lam.cellKer_union ((h.inter o).prod measurableSet_Iic), ← union_prod, inter_union_sdiff, le_refl]
    obtain ⟨γ, m⟩ := (G.toGc_surjective.denseRange.comp Γ.denseRange_toG G.continuous_toGc).exists_mem_open (A.label.isOpen_window.preimage (continuous_mul_const (G.toGc (g * u))))
      (A.label.nonempty.preimage (mul_right_surjective _))
    obtain ⟨O, l, o, m⟩ := mem_nhds_iff.1 (inter_mem (A.label.isOpen_window.mem_nhds m) (smul_mem_nhds_self.2 hV))
    let w := toTranslationGroup γ.1 * LeafGroup.toTranslationGroup (G.toGc g)
    have emb := Lam.isOpenEmbedding_onLeaf w
    refine ⟨_, mem_nhdsWithin_of_mem_nhds ((emb.isOpenMap O o).mem_nhds ⟨_, m, by simp [Lam.onLeaf, w, mul_assoc]⟩), _, (emb.isOpenMap O o).measurableSet, le_rfl, ?_⟩
    refine forall_subset_image_iff.2 fun Z s h _ => ?_
    rw [emb.measurableEmbedding.measurableSet_image] at h
    have win : Z ⊆ A.label.window := fun _ m => (l (s m)).1
    have six : z ∈ region Hs₂ 6 := region_mono (by simp) hz
    refine (excess_mono₃ le_rfl (Lin.Map.preimage_mono _ ?_)).trans ((bd.excess_piece_le₄ (δ := γ.1) (g := Γ.toG γ * (g * u)) tg hS b e κ0 p thick hz h win
      (fun _ m => by simpa using (l (s m)).2) fun θ θ0 => ?_).trans_eq (by rw [Lam.volume_onLeaf w]; ring))
    · rw [← A.source.sub_sections_inf]
      exact A.source.sub_mono fun f m => (Lam.mem_cellKer_prod (z := unitMat γ.1 • z) m.1 (by simp [w, Lam.place, Lam.point_smul, mul_smul]) h win).2
        ((Lam.only_mem_pointIdeal h).2 m.2)
    · simpa [eq] using (X.invariant γ (g * u) 1 z six θ θ0).1.trans (X.continuous g 1 ε e (near hu) z six θ θ0).1
  refine (excess_mono₃ le_rfl fun v m => ?_).trans (H Z (sub.trans l) h (measure_ne_top_of_subset sub c.measure_ne_top))
  exact Lin.Sub.mem_sup.2 ⟨_, Lin.Map.mem_preimage.1 m, _, tg.range.le (Lin.Map.mem_image.2 ⟨v, by simp, rfl⟩), by simp⟩

end SteinbergForms.Deform
