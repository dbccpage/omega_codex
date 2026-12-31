import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.DualLineSections
import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.BoundedFunctions
import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.DivisorScaling

noncomputable section
namespace SteinbergForms.Canonical.Map
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Lin.Sub Maass RankTwoForms Filter Topology SteinbergForms.Twigs Stage Stage.Sections SteinbergForms.Sections Cover Filling
open SteinbergRankThree (Bop)
open Filling.Divisor (std deg poles)
open scoped MatrixGroups

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P J : Type} [Fintype J] [MulAction G P] {S : Variety Ω G P} [S.Smooth] {v : S.Var} {U : Set Site} {ε r : ℝ}
  [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {Φ : Width →L[ℝ] Width} (σ : Equiv.Perm Site)
set_option linter.unusedSectionVars false

theorem mean_move_le (C : Covering v Y) {h k : Fn v} {g} (e : k.1.graph = perm σ (v.act g h.1.graph)) {a b} (ma : a ∈ Y.ring)
    (mb : b ∈ Y.ring) (γ) : (Y.gauss.mean fun y => rk (op C k y * Bop.val (σ • a (C.T.move γ y)) - Bop.val (σ • b (C.T.move γ y))).range) ≤
      (Y.gauss.mean fun y => rk (op C h y * Bop.val (a y) - Bop.val (b y)).range) + dist (v.act (C.φ.act γ)⁻¹ h.1.graph) (v.act g h.1.graph) := by
  have key (f : K.Map Unit Unit) (a b : Bop K) : rk (f * Bop.val a - Bop.val b).range = exc (Cover.ratio a b) f.graph := by
    rw [show f.graph = (f.copair (-1)).ker from Lin.Sub.rel_ext fun x y => f.rel_graph.trans (show _ ↔ Sum.elim x y ∈ (f.copair (-1)).ker by
      simp [add_neg_eq_zero]), ← Lin.Map.rk_image,
      Cover.ratio, Lin.Map.range, Lin.Map.range, ← Lin.Map.image_comp]
    congr 2; ext1; simp [sub_eq_add_neg]
  have m : v.field h.1.graph := h.2
  have near : HodgeMetricFramesVote.Approx Y C.φ.good fun y => Cover.ratio (a y) (b y) := by
    convert HodgeMetricFramesVote.Approx.range (Y := Y) (𝓕 := C.φ.good) (g := .of fun i (_ : Unit) => Sum.elim (fun _ : Unit => a) (fun _ : Unit => b) i)
      (D := ma.choose ⊔ mb.choose) (fun i _ => i.rec (fun _ => Y.forms_mono le_sup_left ma.choose_spec) fun _ => Y.forms_mono le_sup_right mb.choose_spec) using 2
    exact congrArg Lin.Map.range (by ext x (_ | _) <;> simp)
  simp only [key, graph_op, e]
  rw [← show _ = Y.gauss.mean fun y => exc (Cover.ratio (a y) (b y)) (point C y h.1.graph) from near.mean_excess_move C.T (le := C.φ.ae_le rfl) (C.φ.approx (onField_mem C.hom m).1) (C.φ.tendsto γ),
    ← mean_const Y.gauss.mean (dist _ _), ← Weight.map_add]
  refine Weight.mono_ae _ ((C.φ.emb_move γ (onField_mem C.hom m).1).mono fun y k => ?_)
  rw [k, ← (onField_mem C.hom m).2, Cover.ratio_smul, (point C y).map_perm σ (v.act.mem g m), Emb.excess_hom_eq, ← (point C y).dist_eq (v.act.mem _ m) (v.act.mem _ m)]
  exact (excess_triangle₄ ..).trans (add_le_add le_rfl (excess_le_dist₂ ..))

variable (v Y) in
structure StretchedReading₂ where
  {Γ : Type}
  [group : Group Γ]
  T : Y.Toric Γ
  ergodic : T.Ergodic
  act : Γ × SL(n, ℚ_[SteinbergRankThree.Datum.ℓ]) →* G
  point : Y.Pt → PartialFieldEmb v.field K
  op : Fn v →+* Y.Pt → K.Map Unit Unit
  graph_op (x y) : (op x y).graph = point y x.1.graph
  move_le (σ : Equiv.Perm Site) {h k : Fn v} {g} : k.1.graph = perm σ (v.act g h.1.graph) → ∀ {a b}, a ∈ Y.ring → b ∈ Y.ring → ∀ γ,
    (Y.gauss.mean fun y => rk (op k y * Bop.val (σ • a (T.move γ y)) - Bop.val (σ • b (T.move γ y))).range) ≤
      (Y.gauss.mean fun y => rk (op h y * Bop.val (a y) - Bop.val (b y)).range) + dist (v.act (act γ)⁻¹ h.1.graph) (v.act g h.1.graph)

attribute [instance] StretchedReading₂.group

abbrev _root_.SteinbergForms.Sections.Covering.stretch (C : Covering v Y) (p : 0 < r) : StretchedReading₂ v (Y.stretch p) :=
  ⟨C.T.stretch p, C.ergodic.stretch p, C.φ.act, point (Y := Y) C, op (Y := Y) C, graph_op (Y := Y) C,
    fun σ _ _ _ e _ _ ⟨D, a⟩ ⟨E, b⟩ γ => (mean_move_le (Y := Y) σ C e ⟨r • D, a⟩ ⟨r • E, b⟩ γ :)⟩

namespace StretchedReading₂

variable (Φ) in
inductive Pulls : ∀ {Y : Fibre n K}, StretchedReading₂ v Y → Prop
  | mk {Y : Fibre n K} (C : Covering v Y) {r : ℝ} (p : 0 < r) : C.Pulls (r • Φ) → Pulls (C.stretch p)

theorem Pulls.eq {C : StretchedReading₂ v Y} (h : C.Pulls Φ) : ∃ (σ : Equiv.Perm (Fin 2)) (c : Width), c.Pos ∧ ∀ w, Φ w = fun k => c k * w (σ k) := by
  obtain @⟨_, C, r, p, -, F, inv⟩ := h
  obtain ⟨σ, c, pos, e⟩ := F.pull_eq inv
  exact ⟨σ, (c · / r), fun k => div_pos (pos k) p, fun w => funext fun k => by field_simp; simpa [mul_comm] using congrFun (e w) k⟩

variable (C : StretchedReading₂ v Y)

theorem range_op (x y) : (C.op x y).range = C.point y x.1.range := by
  rw [Lin.Map.range, Lin.Map.image, relImage_top, C.graph_op, ← PHom.map_map _ _ x.2]; rfl

def Clears (D : Filling.Divisor n) (U : Set Site) (ε : ℝ) (h : Fn v) (a : Y.Pt → Bop K) : Prop := a ∈ Y.forms D ∧ Off U a ∧ 1 - ε ≤ Y.gauss.rank a ∧
  ∃ u, Y.Narrow ε u ∧ ∃ b ∈ Y.forms (D + ε • std n 1), (Y.gauss.mean fun y => rk (C.op h y * Bop.val ((a * u) y) - Bop.val (b y)).range) ≤ ε

end StretchedReading₂

theorem exists_clears (C : Covering v Y) (pr : 0 < r) {δ : ℝ} {D E : Filling.Divisor n} {x c : Frac Y (hyperfilter ℕ)} {h : J → Fn v} (u : U.Countable) (lies : Lies Uᶜ x) (full : 1 - 2 * δ ≤ ‖x‖)
    (pos : 0 < δ) (small : 4 * δ < ε) (le : D + poles n (both (r * δ)) + poles n (both (r * δ)) ≤ r • E)
    (vol : ((2 * δ) • poles n 1 + ε • std n 1).volume - (ε • std n 1).volume * (1 - δ) < (ε • std n 1).volume * ε) (mc : c ∈ Frac.S Y _ (poles n (both (r * δ)))) (unit : 1 - δ ≤ ‖c‖)
    (near : ∀ l : Option J, ∃ p ∈ Frac.S Y _ (D + poles n (both (r * δ))), ‖frac C (l.elim 1 h) * x * c - p‖ ≤ δ) : ∃ a, ∀ l, (C.stretch pr).Clears E U ε (h l) a := by
  choose p mp near using near
  obtain ⟨k, -, uk, mk⟩ := Frac.exists_common (s := .univ) (D := Option.elim' (poles n (both (r * δ))) fun _ => D + poles n (both (r * δ))) (a := Option.elim' c p) (E := poles n (both (r * δ)))
    (fun o _ => o.rec mc mp) fun _ => by simpa using mul_pos pr pos
  choose f mf ef using fun l => (mk (some l) (by simp) : p l * k ∈ _)
  replace mf (l i) := Y.forms_mono le (mf l i)
  replace mc : c * k ∈ Frac.exact Y _ (r • (2 * δ) • poles n 1) := by simpa [poles_both, two_mul, add_smul, mul_smul] using mk none
  replace near (l) : ‖frac C (Option.elim l 1 h) * x * (c * k) - Frac.of _ (f l)‖ ≤ δ := by
    rw [ef, Option.elim'_some, ← mul_assoc, ← sub_mul, Frac.norm_mul_unit _ uk]; exact near l
  rw [← Frac.norm_mul_unit _ uk] at unit
  generalize c * k = c at *
  obtain ⟨B, sub, b, fixed⟩ := lies
  obtain ⟨g, fix, off⟩ := Y.exists_fixing (f none · |>.2) b u (Set.subset_compl_iff_disjoint_right.1 sub)
  have first : ‖x * g • c - Frac.of _ (g • f none)‖ ≤ δ := by simpa [← Frac.norm_perm g (_ - Frac.of _ (f none)), smul_sub, smul_mul', fixed g fix, Frac.smul_of] using near none
  obtain ⟨_, ⟨e, me, rfl⟩, _, ⟨s, ms, rfl⟩, ore, big⟩ := Frac.ore_exact (Frac.smul_exact g mc) mc (r • ε • std n 1)
  rw [add_sub_cancel_left] at ms big
  have pv := (((Filling.Divisor.ample_std (n := n)).smul (show 0 < ε by linarith)).smul pr).volume_pos
  replace vol := mul_lt_mul_of_pos_left vol (pow_pos pr (2 * (n - 1)))
  rw [mul_sub, ← mul_assoc, ← mul_assoc, ← Filling.Divisor.volume_smul pr.le, ← Filling.Divisor.volume_smul pr.le, smul_add] at vol
  have a : 1 - ε < ‖Frac.of (hyperfilter ℕ) e‖ := by nlinarith
  have b : 1 - ε < ‖Frac.of (hyperfilter ℕ) (g • f none)‖ := by linarith [Frac.sylvester x (g • c), Frac.norm_perm g c, norm_sub_norm_le (x * g • c) (Frac.of _ (g • f none))]
  have last (l : J) : ‖frac C (h l) * Frac.of _ (g • f none * e) - Frac.of _ (f l * s)‖ < ε := by
    rw [show frac C (h l) * Frac.of _ (g • f none * e) - Frac.of _ (f l * s) =
      (frac C (h l) * x * c - Frac.of _ (f l)) * Frac.of _ s - frac C (h l) * (x * g • c - Frac.of _ (g • f none)) * Frac.of _ e by
        simp only [map_mul, sub_mul, mul_sub, mul_assoc, ore]; abel]
    exact (norm_sub_le_of_le ((Frac.norm_mul_le_left ..).trans (near l)) ((Frac.norm_mul_le_left ..).trans ((Frac.norm_mul_le_right ..).trans first))).trans_lt (by linarith)
  obtain ⟨m, a, b, last⟩ := (((Frac.tendsto_rank _ e).eventually_const_le a).and (((Frac.tendsto_rank _ _).eventually_const_le b).and
    (eventually_all.2 fun l => (tendsto_frac C ..).eventually_le_const (last l)))).exists
  exact ⟨_, fun l => ⟨Y.perm_mem g (mf none m), off m, b, _, ⟨me m, a⟩, _, Y.mul_mem' (mf l m) (ms m) (smul_add ..).symm, last l⟩⟩

theorem Setup.eventually_clears (X : Setup v) {Λ} {w Ψ : Width} {e : ℕ → Fn v} {h : J → ℕ → Fn v} (line : X.forms.IsLine Λ) (pw : w.Pos) (width : X.forms.width Λ = (-w ·.2))
    (lt : ∀ k, Φ w k < Ψ k) (unit : IsUnit (limFn e)) (me : limFn e ∈ X.forms.Hom Λ 1) (mem : ∀ l, limFn (h l * e) ∈ X.forms.Hom Λ 1) (u : U.Countable)
    (off : Disjoint (U ∪ X.sites) (X.forms.sites Λ)) (oe : ∀ s, On (U ∪ X.sites)ᶜ (e s).1.graph) (oh : ∀ l s, On X.sitesᶜ (h l s).1.graph) (pos : 0 < ε) :
    ∀ᶠ s in hyperfilter ℕ, ∀ {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} (C : StretchedReading₂ v Y), C.Pulls Φ → ∃ a, ∀ l, C.Clears (poles n Ψ) U ε (h l s) a := by
  have pv := ((Filling.Divisor.ample_std (n := n)).smul pos).volume_pos
  have tiny {f : ℝ → ℝ} {c} (k : Continuous f) (l : f 0 < c) : ∀ᶠ δ in 𝓝 0, f δ < c := (k.tendsto 0).eventually_lt_const l
  obtain ⟨δ, pδ, small, le, vol⟩ := ((tiny (f := (4 * ·)) (c := ε) (by fun_prop) (by simpa)).and ((eventually_all.2 fun k => tiny (f := fun δ => Φ w k + δ + δ) (c := Ψ k) (by fun_prop)
    (by simpa using lt k)).and (tiny (c := (ε • std n 1).volume * ε) (((Filling.Divisor.continuous_volume (poles n 1) (ε • std n 1)).comp (continuous_const_mul 2)).sub
      ((continuous_sub_left 1).const_mul (ε • std n 1).volume)) (by simpa using mul_pos pv pos)))).exists_gt
  obtain ⟨k, narrow⟩ := (((Φ.continuous.tendsto' 0 0 (by simp)).comp (tendsto_pi_nhds.2 fun _ => tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).eventually
    (pi_Iic_mem_nhds (a := both δ) fun _ => pδ)).exists
  obtain ⟨N, Z', sub, wide, A', root⟩ := X.charts k
  have oe' (s) := On.mono (oe s) (Set.compl_subset_compl.2 Set.subset_union_right)
  obtain ⟨W, apart, count, on⟩ := On.exists_countable_family (X := fun x : Option J × ℕ => ((x.1.elim 1 h * e) x.2).1.graph) fun x => op_mul (x.1.rec op_one (oh · _)) (oe' _)
  replace count := count.union (X.forms.countable Λ)
  obtain ⟨T, Z, rfl, d, ⟨A⟩⟩ := exists_charts v pw ((u.union count).union A'.countable)
  rw [Set.disjoint_union_left] at off
  have d' := ((Set.subset_compl_iff_disjoint_right.1 apart).union_left off.2.symm).mono_right sub
  filter_upwards [eventually_thins X.base A A' (e := fun l : Option J => l.elim 1 h * e) root line width (Option.rec (by simpa) mem) u count
    (Set.subset_sdiff.2 ⟨by simp, off.1.symm⟩) (fun l => on_limFn fun s => On.inl (on (l, s))) d d' pδ,
    (tendsto_unit unit).eventually_const_le (sub_lt_self 1 pδ)] with s thin big K _ _ Y C pulls
  obtain @⟨Y, C, r, pr, pulls⟩ := pulls
  replace narrow : (r • Φ) N.width ≤ both (r * δ) := fun k => mul_le_mul_of_nonneg_left ((wide ▸ narrow : Φ N.width ≤ both δ) k) pr.le
  obtain ⟨ι, lies, full, c, mc, uc, near⟩ := exists_section X.base A A' C pulls thin u count (fun l => On.inl (on (l, s))) d d'
  have π := (C.pullback X.base 1).norm (exists_frac.choose (e s))
  have l := (C.pullback X.base 1).lies (S := Uᶜ) (x := exists_frac.choose (e s)) (by
    simpa [← exists_frac.choose_spec (e s)] using on_limFn fun _ => On.mono (oe s) (Set.compl_subset_compl.2 Set.subset_union_left))
  have norm : ‖frac C (e s)‖ = ‖(e s).1‖ := .trans (by simpa [Covering.pullback, frac] using π) ((norm_push ..).symm.trans
    (congr(‖$(exists_frac.choose_spec (e s))‖).trans (tendsto_nhds_unique (tendsto_norm_limOp _) tendsto_const_nhds)))
  refine exists_clears C pr (x := frac C (e s) * ι) (D := poles n ((r • Φ) T.width)) u (lies_mul (by simpa [Covering.pullback, frac] using l) lies) (by linarith [Frac.sylvester (frac C (e s)) ι]) pδ small
    (by simp only [← map_add, ← map_smul]; exact poles_mono fun k => by simpa [mul_add] using mul_le_mul_of_nonneg_left (le k).le pr.le) vol (Frac.S_mono mc (poles_mono narrow)) uc fun l => ?_
  obtain ⟨p, mp, k⟩ := near l
  exact ⟨p, Frac.S_mono mp (by rw [← map_add (poles n)]; exact poles_mono (add_le_add le_rfl narrow)), by cases l <;> simpa [mul_assoc] using k⟩

end SteinbergForms.Canonical.Map
