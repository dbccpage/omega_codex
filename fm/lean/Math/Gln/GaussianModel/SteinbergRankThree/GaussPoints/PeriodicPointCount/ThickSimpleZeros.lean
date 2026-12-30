import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.SharpIdeal
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.PeriodicTubeBound
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Cells.Embeddings
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.CellLists.Main
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.CellLists.ZeroEstimate

noncomputable section
namespace SteinbergRankThree.Gauss.Count
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Separation.Tubes Fibre
open scoped NNReal ENNReal

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {R : 𝓜.S.Laws} {k : Kernel R}
  {x : Place W σ} (𝓢 : Setting 𝓜 x)

structure Simple (𝒜 : Accuracy R) (k : Kernel R) (C : ℝ≥0) (b : Letters 𝓢.F) (V : Set 𝔾) (e : 𝓢.B.Arc → ℝ≥0∞) (t : ℝ) (y : 𝓢.B.Rat) : Prop where
  upper (y' : 𝓢.B.Rat) (w) : 𝒜.Holds (fun X => exc (y'.x (𝓢.old X)) (y.x (𝓢.old X))) → 𝒜.Holds (path 𝓢 w y).gap →
    w.ord (k.a / 10) (𝓢.old k.B) (y'.x (𝓢.old k.B)) ≠ 0 → e w ≤ C * w.ord (k.a / 5) (𝓢.old k.B) (y'.x (𝓢.old k.B))
  lower : ∃ Δ : Cell 𝓢.F, Δ.Valid 𝓢.V.toPolarised ∧ Δ.letters ≤ b ∧ (∀ χ : Profile 𝔾, tsupport χ ⊆ V → (∀ u, χ u ≤ 1) → Δ.Vanishes 𝓢.v (t • χ)) ∧
    ∀ (z : 𝓢.B.Pt) (y' : z.fibre.Rat) (w : z.fibre.Arc), 𝒜.Holds (fun X => exc (z.j (y.x (𝓢.old X))) (y'.x (𝓢.old X))) →
      𝒜.Holds (path 𝓢 w.down y).gap → Δ.order y' w ≤ e w.down

theorem c_frobenius {X : 𝓜.Fn.Sub Unit} (c : 𝓜.v.const X) (n : ℕ) : 𝓢.B.c (𝓢.old (𝓜.act (x.frobenius ^ n).1 X)) = 𝓢.B.c (𝓢.old X) := by
  obtain ⟨y, o⟩ := CMPoint.exists_ordinary x.selects
  have k := 𝓢.cm_moves (.inl c) (x.moves_Φ o n)
  rwa [𝓢.act_original, (𝓢.cm _).const (const_baseChange_of_const 𝓢 c), (𝓢.cm _).const (const_baseChange_of_const 𝓢 (const_act 𝓜 _ c))] at k

namespace Sharp
variable (s : Sharp k)

theorem finite_fast : 𝓜.v.variety.Finite (sys s.L.T'.space s.A') :=
  Surface.Var.Stage.Fits.finite (s := 𝓜.v.tower) ⟨s.L.mem, s.L.fits, Level.bot_fixes, s.L.ne_zero⟩

theorem exists_lagrange_letters : ∃ c, ∀ n : ℕ, ∃ a, Within 𝓢 a (s.ρ * s.ρ' * (101 / 100 * x.p ^ (3 * n) + c)) ∧
    ∀ j, 𝓢.B.Order a (·.ord (97 / 100 * (s.ρ * s.ρ')) (𝓢.old (𝓜.act (x.frobenius ^ n).1 s.A ⊔ s.A')) (𝓢.B.c (𝓢.old (s.L.Z j)))) := by
  have fast := 𝓢.toOver.carries.finite s.finite_fast
  rw [Cell.image_sys] at fast
  obtain ⟨c, bound⟩ := Within.of_finite (𝓢 := 𝓢) (.single fast 1)
  refine ⟨c, fun n => ?_⟩
  have slow := within_act 𝓢 (N := s.T.space) (A := s.A)
    (Surface.Var.Stage.Fits.finite (s := 𝓜.v.tower) ⟨s.mem, s.fits.fits s.mem, Level.bot_fixes, s.ne_zero⟩) s.cls (x.frobenius ^ n).1
  have same := c_frobenius 𝓢 (𝓜.v.const_space s.mem) n
  rw [x.exp_frobenius] at slow
  generalize (x.frobenius ^ n).1 = φ at slow same ⊢
  have on₁ := 𝓢.old.on ((𝓜.act φ).on s.T.on_space); have on₂ := 𝓢.old.on ((𝓜.act φ).on s.on_A)
  have on₃ := 𝓢.old.on (On.compl s.L.T'.on_space s.L.sites); have on₄ := 𝓢.old.on (X := s.A') (s.on_K _)
  have rank {L : Lin} [Tensor L] (z : Galois.Point 𝓢.F L) :
      exc (z (𝓢.old (𝓜.act φ s.T.space) ⊓ 𝓢.old s.L.T'.space)) (z (𝓢.old (𝓜.act φ s.A) ⊔ 𝓢.old s.A')) = s.ρ * s.ρ' := by
    rw [z.map_inf_of_indep ⟨_, on₁, on₃⟩, z.map_sup_of_indep ⟨_, on₂, on₄⟩, Maass.excess_inf_sup_of_on_compl₂ (z.on on₁) (z.on on₂) (z.on on₃) (z.on on₄)]
    exact congrArg₂ _ (((z.comp 𝓢.old.toPoint).comp (𝓜.act φ).toPoint).isValue.excess_kernel_of_isValue s.mem (s.fits.fits s.mem))
      ((z.comp 𝓢.old.toPoint).isValue.excess_kernel_of_isValue s.L.mem s.L.fits)
  have generic : exc (𝓢.old (𝓜.act φ s.T.space) ⊓ 𝓢.old s.L.T'.space) (𝓢.old (𝓜.act φ s.A) ⊔ 𝓢.old s.A') = _ := rank (SitedFieldEmbedding.id _).toPoint
  have fin : 𝓢.V.Finite (sys (𝓢.old (𝓜.act φ s.T.space)) (𝓢.old (𝓜.act φ s.A))) := slow.1 _ (by simp)
  obtain ⟨finite, cls⟩ := Upper.finite_inf (V := 𝓢.V) (sys_mul on₁ on₂ on₃ on₄ ▸ fin.mul fast)
  rw [← sys_mul on₁ on₂ on₃ on₄, Hodge.Variety.cls_mul fin fast] at cls
  have pos := mul_pos s.pos s.pos'
  refine ⟨_, Within.smul ⟨.single finite 1, le_of_eq_of_le (by simp [Letters.cls, cls]) (slow.add bound).2⟩ (.mk _ pos.le), fun j => ?_⟩
  have const := 𝓢.V.const.inf (const_baseChange_of_const 𝓢 (const_act 𝓜 φ (𝓜.v.const_space s.mem))) (const_baseChange_of_const 𝓢 (𝓜.v.const_space s.L.mem))
  have le : 𝓢.B.c (𝓢.old (s.L.Z j)) ≤ 𝓢.B.c (𝓢.old (𝓜.act φ s.T.space) ⊓ 𝓢.old s.L.T'.space) :=
    let y := (𝓢.cm (Classical.arbitrary Special).point).x
    (le_inf ((y.mono (𝓢.old.mono ((s.L.le j).trans inf_le_left))).trans same.ge) (y.mono (𝓢.old.mono ((s.L.le j).trans inf_le_right)))).trans
      (y.map_inf_of_indep ⟨_, on₁, on₃⟩).ge
  have o := Order.ord (r := 97 / 100 * (s.ρ * s.ρ')) const (inf_le_left (b := 𝓢.old (𝓜.act φ s.A) ⊔ 𝓢.old s.A')) le
  rw [excess_eq_rank_sub_rank_inf₂, inf_left_idem, ← excess_eq_rank_sub_rank_inf₂, generic, Real.toNNReal_of_nonneg pos.le] at o
  rw [Finsupp.smul_single_one, 𝓢.old.map_sup]
  refine (congrArg (𝓢.B.Order _) (funext fun w => iSup_congr fun θ => iSup_congr fun p => ?_)).mp (o (by linarith))
  rw [excMod_source p ((w.j.mono le).trans (w.const const).ge) (le_inf (w.x.mono inf_le_left) (w.x.mono inf_le_right))
    ((w.x.excess_spec_le ..).trans (by rw [excess_eq_rank_sub_rank_inf₂, inf_left_idem, ← excess_eq_rank_sub_rank_inf₂, generic]; exact (rank w.centre.x).ge))]

theorem exists_letters (y) : ∃ c, ∀ n : ℕ, ∃ a, Within 𝓢 a (108 / 100 * x.p ^ (3 * n) + c) ∧
    𝓢.B.Order a fun w => s.order (path 𝓢 w y) (x.frobenius ^ n).1 := by
  have r := s.pos; have r' := s.pos'
  obtain ⟨c, h⟩ := s.exists_lagrange_letters 𝓢
  obtain ⟨d, fast⟩ := Within.of_finite (𝓢 := 𝓢) (.sum (s := .univ) fun j _ => k.finite_plain 𝓢 (s.L.g j))
  refine ⟨100 / 95 * c + s.t * (s.d.ρ⁻¹.toNNReal * d), fun n => ?_⟩
  obtain ⟨a, w, o⟩ := h n
  refine ⟨_, ((w.smul (s.ρ * (95 / 100 * s.ρ'))⁻¹.toNNReal).add ((s.crude 𝓢 (x.frobenius ^ n).1).add ((fast.smul s.d.ρ⁻¹.toNNReal).smul s.t))).mono ?_, ?_⟩
  · rw [x.exp_frobenius, Real.coe_toNNReal _ (by positivity), ← mul_assoc, show _⁻¹ * (s.ρ * s.ρ') = 100 / 95 by field_simp]
    linarith [show (0 : ℝ) ≤ x.p ^ (3 * n) by positivity]
  obtain ⟨γ, m⟩ : (tsupport s.Ψ).Nonempty := Set.nonempty_iff_ne_empty.2 fun z =>
    Divisor.area_pos.1 (lt_of_lt_of_le (by simp) s.area) (DFunLike.coe_injective (tsupport_eq_empty_iff.1 z))
  obtain ⟨j, -⟩ := s.exists_bump m
  have : Nonempty (Fin s.L.n) := ⟨j⟩
  have inf {a} (f : Fin s.L.n → 𝓢.B.Arc → ℝ≥0∞) (h : ∀ j, 𝓢.B.Order a (f j)) : 𝓢.B.Order a fun w => ⨅ j, f j w := by
    convert Finset.inf'_induction Finset.univ_nonempty f (fun _ a _ b => Order.inf a b) fun j _ => h j
    rw [Finset.inf'_apply, Finset.inf'_univ_eq_ciInf]
  refine inf _ fun j => ?_
  simp only [← ord_const 𝓢 _ y (s.L.const j), ← ord_const 𝓢 _ y s.d.const, ← smul_add]
  exact ((o j).smul _).add ((((s.d.isOrder 𝓢 (.id _) _ (s.L.g j) _).mono
    (add_le_add le_rfl (Finset.single_le_sum (f := fun j => plain 𝓢 (tr 𝓜 (s.L.g j) k.B)) (fun _ _ => bot_le) (Finset.mem_univ j)))).smul _).smul _)

def cell (j : Fin s.L.n) (E : Profile 𝔾) : Cell 𝓜.Fn :=
  .inf (.smul (95 / 100 * s.ρ')⁻¹.toNNReal (.piece s.L.T'.space s.A' (s.L.T'.K 𝓜.v.pt E) (95 / 100 * s.ρ'))) (.smul s.t (k.cell (s.L.g j)))

theorem valid (j E) : (s.cell j E).Valid 𝓜.v.variety.toPolarised := by
  have l : k.a ≤ exc ⊤ (tr 𝓜 (s.L.g j) k.B) := by simpa [exc] using k.le_excess_top
  exact ⟨⟨𝓜.v.const_space s.L.mem, s.L.T'.K_le _ _, s.L.T'.K_le _ _, le_trans (b := s.ρ') (by linarith [s.pos']) (𝓜.S.exc_K s.L.fits _).ge, s.finite_fast⟩,
    𝓜.v.const.top, le_top, le_top, by linarith [k.pos], finite_top (tr_mem_slim k.isSlim _) (k.pos.trans_le l)⟩

theorem thin (γ) : s.Ψ γ ≤ s.ε := by linarith [s.L.thin γ, s.L.pos]

theorem exists_nhds : ∃ V ∈ 𝓝 (1 : 𝔾), ∀ {γ j E}, s.Bump γ j E → ∀ {x} (𝓢 : Setting 𝓜 x) (χ : Profile 𝔾), tsupport χ ⊆ V → (∀ u, χ u ≤ 1) →
    ((s.cell j E).map 𝓢.old).Vanishes 𝓢.v (s.Ψ γ • χ) := by
  choose F z big using fun j => s.vanishes (s.L.g j)
  refine ⟨_, inter_mem (inter_mem s.L.nhds (interior_mem_nhds.2 𝓜.S.nhd_mem))
    (eventually_all.2 fun j => ((F j).continuous.tendsto 1).eventually_const_le (big j)), fun {γ j E} b _ 𝓢 χ sub le => ?_⟩
  refine (Cell.Vanishes.map (ψ := s.Ψ γ • χ) (.inf (((Cell.Vanishes.piece (b.vanishes (fun _ m => (sub m).1.1) le)).smul _).mono
    (Divisor.le_def.2 fun u => le_of_eq ?_)) ((z j).mono (Divisor.le_def.2 fun u => ?_))) 𝓢.toOver.carries
      (subset_interior_iff_mem_nhdsSet.1 fun _ m => (sub (Divisor.tsupport_smul_subset _ _ m)).1.2)).mono (Scaling.one_app _).ge
  · have r := s.pos'
    generalize s.Ψ γ • χ = χ
    rw [Divisor.smul_apply, Divisor.smul_apply, excess_self₃, sub_zero, Real.coe_toNNReal _ (by positivity), max_eq_left (by positivity),
      max_eq_left (by positivity), inv_mul_cancel_left₀ (by positivity)]
  rw [Divisor.smul_apply, max_eq_left (s.Ψ.nonneg γ)]
  obtain zero | ne := eq_or_ne (χ u) 0
  · rw [zero, mul_zero]; exact (F j).nonneg u
  · exact (mul_le_of_le_one_right (s.Ψ.nonneg γ) (le u)).trans ((s.thin γ).trans ((sub (subset_tsupport _ ne)).2 j))

def range : Set G := G.toGt ⁻¹' tsupport s.Ψ

theorem isCompact_range : IsCompact s.range := G.isOpenEmbedding_toGt.isInducing.isCompact_preimage' s.Ψ.hasCompactSupport s.support

theorem isCompact_slow : IsCompact ((tr 𝓜 · s.A) '' tsupport s.Ψ) := IsCompact.image s.Ψ.hasCompactSupport ((tr 𝓜).continuous _)

variable (sep : 𝓜.Separated)
include sep

theorem eventually_unit {V : Set Gt} (v : V ∈ 𝓝 1) : ∀ᶠ x in sound W σ, ∀ (𝓢 : Setting 𝓜 x) (_ : Multiplicity 𝓢.V),
    ∀ᶠ q in usual x V ⊓ 𝓟 {q | q.2.1 ∈ s.range}, ∀ γ ∈ tsupport s.Ψ, ∀ {j E}, s.Bump γ j E →
      98 / 100 * (s.ρ * s.ρ') ≤ exc (𝓢.B.c (𝓢.old (s.L.Z j))) ((𝓢.cm q.2.2).x (𝓢.old (tr 𝓜 γ s.A ⊔ s.A'))) := by
  have e : 0 < s.ρ * s.ρ' / 300 := div_pos (mul_pos s.pos s.pos') (by simp)
  obtain ⟨N, -, fin, cover⟩ := s.isCompact_slow.finite_cover_balls e
  filter_upwards [k.eventually_steady sep s.isCompact_range v (half_lt_self (half_pos k.pos)), fin.eventually_all.2 fun A _ => eventually_all.2 fun j =>
    eventually_generic (Surface.Ideals.hasContacts ⟨_, mem_of_superset R.nhds R.inner, _, R.ideals⟩ 𝓜.v) k.B (half_pos (half_pos k.pos)) (A ⊔ s.A')
      (s.L.const j) (sub_lt_self _ e)] with x steady h 𝓢 M
  filter_upwards [fin.eventually_all.2 fun A m => eventually_all.2 fun j => eventually_map.1 (h A m j 𝓢 M _ (steady 𝓢 M))] with q h γ m j E b
  obtain ⟨A, i, d : dist (tr 𝓜 γ s.A) A < _⟩ := Set.mem_iUnion₂.1 (cover ⟨γ, m, rfl⟩)
  have unit := b.unit
  specialize h A i j
  grw [excess_triangle₄ _ (A ⊔ s.A'), excess_sup_right_le, excess_le_dist₂ A, dist_comm] at unit
  have := excess_triangle₄ (𝓢.B.c (𝓢.old (s.L.Z j))) ((𝓢.cm q.2.2).x (𝓢.old (tr 𝓜 γ s.A ⊔ s.A'))) ((𝓢.cm q.2.2).x (𝓢.old (A ⊔ s.A')))
  grw [(𝓢.cm q.2.2).x.excess_spec_le (𝓢.old (tr 𝓜 γ s.A ⊔ s.A')), 𝓢.old.excess_hom_eq, excess_sup_right_le, excess_le_dist₂ _ A] at this
  rw [Rat.type] at h
  linarith

theorem eventually_simple : ∃ 𝒜 : Accuracy R, ∃ V₀ ∈ 𝓝 (1 : 𝔾), ∀ V ∈ 𝓝 (1 : Gt), ∀ k' : Kernel R, ∃ C, ∀ᶠ x in sound W σ,
    ∀ (𝓢 : Setting 𝓜 x) (_ : Multiplicity 𝓢.V) (y), ∃ b : Letters 𝓢.F, b.Finite 𝓢.V ∧ ∀ᶠ q in usual x V ⊓ 𝓟 {q | q.2.1 ∈ s.range},
      Simple 𝓢 𝒜 k' C b V₀ (fun w => s.order (path 𝓢 w y) (x.frobenius ^ q.1).1) (s.Ψ (G.toGt q.2.1)) (𝓢.cm q.2.2) := by
  have a := k.pos; have r := s.pos; have r' := s.pos'
  obtain ⟨P, p, Q, q, h⟩ := eventually_prod_iff.1 (s.eventually_order_le.and s.eventually_le_order)
  obtain ⟨𝒜, acc⟩ := exists_accuracy p
  obtain ⟨V₀, v₀, vanishes⟩ := s.exists_nhds
  refine ⟨𝒜.and (.and ⟨_, s.isCompact_slow, Set.image_subset_iff.2 fun _ _ => tr_mem_slim (frame_kernel_mem_slim s.mem s.fits) _, s.ρ * s.ρ' / 100 / 2, by positivity⟩
    ⟨.range fun j => tr 𝓜 (s.L.g j) k.B, (Set.finite_range _).isCompact, Set.range_subset_iff.2 fun _ => tr_mem_slim k.isSlim _, k.a / 20, by positivity⟩),
    V₀, v₀, fun V v k' => ?_⟩
  have a' := k'.pos
  choose C _ deep using fun j => k.exists_ordOf_le (ε := k'.a / 10) (s.L.g j) k'.isSlim (by positivity)
  obtain ⟨D, bound⟩ := Finite.exists_le C
  refine ⟨s.t * D.toNNReal, ?_⟩
  filter_upwards [eventually_path acc, eventually_path (eventually_all.2 deep), s.eventually_unit sep v] with x acc deep unit 𝓢 M y₀
  have valid (j E) := (s.valid j E).map 𝓢.toOver.carries
  refine ⟨∑ j, ((s.cell j 0).map 𝓢.old).letters, .sum fun j _ => (valid j 0).finite_letters, ?_⟩
  filter_upwards [unit 𝓢 M, mem_inf_of_right (mem_principal_self _), mem_inf_of_left (usual_of_forall
    (P := fun q => Q (x.frobenius ^ q.1) ∧ Periodic x.𝒟.emb x.s q.1 q.2.1 q.2.2) (((tendsto_frobenius x).eventually q).mono fun _ a _ _ b => ⟨a, b⟩))]
    with ⟨n, γ, y⟩ unit m ⟨q, per⟩
  obtain ⟨j, E, b⟩ := s.exists_bump m
  have slip (w) (X) (i : X ∈ contactElements R) : (path 𝓢 w (𝓢.cm y)).y (tr 𝓜 (G.toGt γ) X) = (path 𝓢 w (𝓢.cm y)).y (𝓜.act (x.frobenius ^ n).1 X) :=
    congrArg (fun X => w.j X) (per.cm_frobenius 𝓢 (mem_regular_of_mem_slim i)).symm
  refine ⟨fun y' w close near ne => ?_, _, valid j E,
    Finset.single_le_sum (f := fun j => ((s.cell j 0).map 𝓢.old).letters) (fun _ _ => bot_le) (Finset.mem_univ j), vanishes b 𝓢, fun z y' w close near => ?_⟩
  · have gap : (path 𝓢 w y').gap k'.B < k'.a / 10 := Arc.ord_ne_zero.1 ne
    replace unit := unit _ m b
    rw [← (𝓢.cm y).const (const_baseChange_of_const 𝓢 (s.L.const j)), ← w.j.excess_hom_eq] at unit
    have move := ordOf_le_ordOf (r := k.a / 4) (r' := k.a / 2) (f := (path 𝓢 w (𝓢.cm y)).far (tr 𝓜 (s.L.g j) k.B))
      (g := (path 𝓢 w y').far (tr 𝓜 (s.L.g j) k.B)) zero_le_one fun θ p _ => by
        have : (path 𝓢 w y').far (tr 𝓜 (s.L.g j) k.B) θ ≤ k.a / 20 + (path 𝓢 w (𝓢.cm y)).far (tr 𝓜 (s.L.g j) k.B) θ := (excMod_triangle ..).trans
          (add_le_add ((reducedExcess_le_excess ..).trans ((w.j.excess_hom_eq ..).trans_le (close.right.right _ ⟨j, rfl⟩))) le_rfl)
        linarith
    rw [ENNReal.ofReal_one, one_mul] at move
    rw [ENNReal.coe_mul, mul_assoc]
    exact ((h (acc 𝓢 w _ near.left) q).1 b (slip w) unit).trans (mul_le_mul' le_rfl
      ((move.trans (deep 𝓢 w y' j _ le_rfl (k'.a / 5) (by linarith))).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (bound j)) le_rfl)))
  refine (h (acc 𝓢 w.down _ near.left) q).2 b (slip _) ((w.j.toPoint.comp y'.x).comp 𝓢.old.toPoint)
    (fun i => have c := const_baseChange_of_const 𝓢 (s.L.const i); (congrArg (fun X => w.j X) (y'.const c)).trans (w.const c).symm)
    ((w.j.excess_hom_eq _ (z.j ((𝓢.cm y).x (𝓢.old (tr 𝓜 (G.toGt γ) s.A))))).trans_le (le_of_eq_of_le ?_ (close.right.left _ ⟨_, m, rfl⟩)))
    ((w.j.excess_hom_eq ..).trans_le (close.right.right _ ⟨j, rfl⟩))
  exact (excess_swap₂ _ (y'.x (𝓢.old (tr 𝓜 (G.toGt γ) s.A)))).trans (by simp)

end Sharp

end SteinbergRankThree.Gauss.Count
