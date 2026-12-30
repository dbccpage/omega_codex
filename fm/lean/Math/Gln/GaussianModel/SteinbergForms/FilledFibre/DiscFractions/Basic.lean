import Gln.GaussianModel.SteinbergForms.FilledFibre.DiscFractions.Defs
import Gln.GaussianModel.SteinbergForms.FilledFibre.FractionOperators.LeafFractionsExist
import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.SectionBounds
import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.SiegelLemma
import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.BallAffinoid

noncomputable section
namespace SteinbergForms.Filling.Limit
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField Filter Topology MeasureTheory MulOpposite Set Stage
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep IsProj)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt Shtuka)
open SteinbergForms.Leaf.Potential (Slow)
open Cells (apart)
open Divisor (deg Ample)
open scoped Pointwise NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {P : Outline} {D E : Divisor (m + 1)} {W : Finset (Wall (m + 1))} {z z' : Pt (m + 1)}
  {q Q : ℕ} {η : ℝ}

theorem base_move (γ : SL(m + 1, ℚ_[ℓ])) (z : Pt (m + 1)) : (γ • z).base = z.base := by simp [Shtuka.sl_smul, Shtuka.base_smul]

theorem ordAt_move (o : Leaf.Roots.log z.base ≠ 0) (γ : SL(m + 1, ℚ_[ℓ])) : ordAt (γ • z) = ordAt z := by
  simp [ordAt, Wall.ord, Wall.abs, Shtuka.sl_smul, Shtuka.first, Shtuka.period_smul, Shtuka.second_smul o]

theorem hasPoles_add {W} (a : Leaf.HasPoles W D) (b : Leaf.HasPoles W E) : Leaf.HasPoles W (D + E) :=
  ⟨a.sides, fun l i => by classical exact (Finset.mem_union.1 (Finsupp.support_add i)).elim (a.mem l) (b.mem l)⟩

theorem hasPoles_std (w) : Leaf.HasPoles (fence W) (.std (m + 1) w) := by
  have h (k) : Leaf.HasPoles (fence W) (.single (.coord k 0) (w k)) := ⟨(hasPoles (D := 0) (by simp)).sides, fun l i => by
    cases Finset.mem_singleton.1 (Finsupp.support_single_subset i); simp [fence, Stokes.coords, Wall.coord]⟩
  simpa [Divisor.std_apply] using hasPoles_add (h 0) (h 1)

namespace Outline
variable (P) (v : Norm m)

theorem weight_move (o : Leaf.Roots.log z.base ≠ 0) (γ : SL(m + 1, ℚ_[ℓ])) (D) : P.weight v (γ • z) D = P.weight v z D := by
  simp only [weight, ordAt_move o, Leaf.Vertex.metric, Shtuka.wall_sl_smul o]

theorem weight_add (z D E) : P.weight v z (D + E) = P.weight v z D + P.weight v z E := by simp [weight]; ring

theorem slow_ordAt (w : Leaf.HasPoles (fence W) D) (Q) : Slow (P.zone W Q) (ordAt · D) := by
  simp only [ordAt, Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.sum_fn]
  exact Finset.sum_induction _ _ (fun _ _ a b => Slow.map₂ a b continuous_add) (.const 0) fun l i =>
    (Stokes.slow_log (Leaf.Potential.slow_wall (P.inner W Q).1 l.side l.form) ⟨1 / (Q + 1), by positivity, fun _ h => h.1.2 _ (w.mem l i)⟩).map
      (Φ := fun x => D l * -x) (by fun_prop)

theorem slow_weight (w : D.support ⊆ W) (Q) : Slow (P.zone W Q) (P.weight v · D) := by
  have k (k) := Stokes.slow_log (w := (P.vertex v).metric k) (.finsetSup fun i _ => (Leaf.Potential.slow_wall (P.inner W Q).1 k _).map (continuous_id.div_const _))
    ((Leaf.Grids.above_metric (v := P.vertex v) (Leaf.Grids.zone_steady P.area ∅ 0) k).imp fun _ h => ⟨h.1, fun z i => h.2 z ⟨base_mem i, by simp⟩⟩)
  simpa [weight, Leaf.Potential.lg] using (P.slow_ordAt (hasPoles w) Q).map₂ ((k 0).map₂ (k 1) (Φ := fun p => deg D 0 * p.1 + deg D 1 * p.2) (by fun_prop)) continuous_add

theorem eventually_le {B : Set (Pt (m + 1))} {ρ : Pt (m + 1) → ℝ} (h : Slow B ρ) : ∀ᶠ H in atTop, ∀ z ∈ B, |ρ z| ≤ H := by
  suffices ∃ H : ℕ, ∀ z ∈ B, |ρ z| ≤ H from let ⟨H, h⟩ := this; (eventually_ge_atTop _).mono fun _ l z i => (h z i).trans l
  by_contra! k; choose z i k using k
  obtain ⟨a, t, -⟩ := h ((hyperfilter ℕ).map fun j => (z j, z j)) (le_inf (by simp [i]) (le_generate_iff.2 fun _ ⟨_, _, _, _, _, l, e⟩ =>
    e ▸ Ultrafilter.mem_map.2 (univ_mem' fun _ => ⟨(·.trans_lt l), (·.trans_lt l)⟩)))
  exact not_tendsto_atTop_of_tendsto_nhds (tendsto_map'_iff.1 t).abs ((tendsto_atTop_mono (k · |>.le) tendsto_natCast_atTop_atTop).mono_left Nat.hyperfilter_le_atTop)

theorem exists_larger {C : Set SL(m + 1, ℚ_[ℓ])} (c : IsCompact C) (W : Finset (Wall (m + 1))) (Q) : ∃ Q', ∀ᶠ r in 𝓝[>] 0, ∀ q, ∀ z ∈ P.zone W Q,
    z.base ∈ P.disc q → ∀ γ ∈ C, ∀ z', apart (γ • z) z' ≤ r → z' ∈ P.zone W Q' := by
  have b := (P.inner W Q).1
  obtain ⟨V, i, h⟩ := Making.exists_thick (A := P.area) (W := fence W) (Y := C • {z ∈ P.zone W Q | z.base ∈ P.area.set 2}) one_lt_two
    ⟨(b.subset (sep_subset ..)).compact_smul c, 1 / (Q + 1), by positivity, smul_subset_iff.2 fun γ _ z i =>
      ⟨(base_move γ z).symm ▸ i.2, by simpa only [Shtuka.wall_sl_smul (b.log_ne i.1)] using i.1.1.2⟩⟩
  obtain ⟨Q', l⟩ := (eventually_zone i).exists
  exact ⟨Q', h.mono fun r h q z i j γ k z' a => l (h _ (smul_mem_smul k ⟨i, P.mem_set.2 ((P.mem_set.1 j).trans (by gcongr; simp))⟩) z' a)⟩

variable {P}

theorem mem_disc {y} : y ∈ P.disc q ↔ ‖y - P.area.centre‖ ≤ Leaf.pw (P.frameCircle q).depth := by rw [disc, mem_set, depth_circle_eq_add]; rfl

theorem disc_iff (h : z.base ∈ P.disc q) : ‖z'.base - z.base‖ ≤ Leaf.pw (P.frameCircle q).depth ↔ z'.base ∈ P.disc q := by
  simp only [mem_disc, ← mem_closedBall_iff_norm] at h ⊢; rw [IsUltrametricDist.closedBall_eq_of_mem h]

theorem rise_le {r : ℝ} (h : ‖z.base - P.area.centre‖ ≤ r) (l : Leaf.pw (P.frameCircle q).depth ≤ r) : P.rise q z ≤ Real.logb ℓ (r / Leaf.pw (P.frameCircle q).depth) := by
  have p : (0 : ℝ) < Leaf.pw (P.frameCircle q).depth := by simp
  rw [Real.logb_div (p.trans_le l).ne' p.ne', coe_power₂, Real.logb_rpow Leaf.ell_gt_zero Leaf.ell_gt.ne', sub_neg_eq_add, rise]
  gcongr; exacts [Leaf.ell_gt, lt_max_of_lt_right p, max_le h l]

end Outline

namespace Spec
variable (s : Spec m P) (b : Back L) (v : Norm m)

theorem loss_pos : 0 < s.loss := by linarith [s.le_loss, P.slack_pos]
theorem err_pos : 0 < s.err := s.loss_pos.trans_le s.loss_le

theorem eventually_iff {p : Design G → Prop} : (∀ᶠ d in s.designs G, p d) ↔ ∀ᶠ N in atTop, ∀ᶠ w in 𝓝[>] 0, ∀ᶠ θ in atTop, ∀ᶠ r in 𝓝[>] 0,
    ∀ᶠ O in (𝓝 1).smallSets, ∀ A : Cells.CellParameters G, A.err = s.err / (100 * (m + 1)) ∧ A.loss = s.loss * s.err / 100 ∧ A.depth = θ ∧ A.radius = r ∧
      A.leaves.supp ⊆ O → ∀ᶠ S in Cells.thin, ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ U in smallNhdsOne, p ⟨A, S, w, ρ, U, N⟩ := .rfl

theorem of_count {p : ℕ → Prop} (h : ∀ᶠ N in atTop, p N) : ∀ᶠ d in s.designs G, p d.count := s.eventually_iff.2 (h.mono (by simp +contextual))
theorem of_width {p : ℝ → Prop} (h : ∀ᶠ w in 𝓝[>] 0, p w) : ∀ᶠ d in s.designs G, p d.width := s.eventually_iff.2 (.of_forall fun _ => h.mono (by simp +contextual))

theorem eventually_designs {p : Cells.CellParameters G → Cells.Shape → ℝ → Set G → Prop} (h : ∀ᶠ θ in atTop, ∀ᶠ r in 𝓝[>] 0, ∃ O ∈ 𝓝 1, ∀ A : Cells.CellParameters G,
    A.err = s.err / (100 * (m + 1)) → A.loss = s.loss * s.err / 100 → A.depth = θ → A.radius = r → A.leaves.supp ⊆ O →
      ∀ᶠ S in Cells.thin, ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ U in smallNhdsOne, p A S ρ U) : ∀ᶠ d in s.designs G, p d.plan d.shape d.modulus d.leaves :=
  s.eventually_iff.2 <| .of_forall fun _ => .of_forall fun _ => h.mono fun _ h => h.mono fun _ ⟨_, o, h⟩ =>
    (eventually_smallSets_subset.2 o).mono fun _ l A ⟨a, b, c, d, e⟩ => h A a b c d (e.trans l)

theorem of_radius {p : ℝ → Prop} (h : ∀ᶠ r in 𝓝[>] 0, p r) : ∀ᶠ d in s.designs G, p d.plan.radius :=
  s.eventually_designs (p := fun A _ _ _ => p A.radius) (.of_forall fun _ => h.mono fun _ h => ⟨_, univ_mem, by simp +contextual [h]⟩)

theorem of_shape {p : Cells.Shape → ℝ → Prop} (h : ∀ᶠ S in Cells.thin, ∀ᶠ ρ in 𝓝[>] 0, p S ρ) : ∀ᶠ d in s.designs G, p d.shape d.modulus :=
  s.eventually_designs (p := fun _ S ρ _ => p S ρ) (.of_forall fun _ => .of_forall fun _ => ⟨_, univ_mem, fun _ _ _ _ _ _ =>
    h.mono fun _ h => h.mono fun _ h => .of_forall fun _ => h⟩)

theorem eventually_depth (θ : ℝ) : ∀ᶠ d in s.designs G, θ ≤ d.plan.err * d.plan.depth - 5 * d.plan.loss :=
  s.eventually_designs (p := fun A _ _ _ => θ ≤ A.err * A.depth - 5 * A.loss) <|
    ((tendsto_id.const_mul_atTop (r := s.err / (100 * (m + 1))) (by have := s.err_pos; positivity)).eventually_ge_atTop (θ + 5 * (s.loss * s.err / 100))).mono
      fun _ h => .of_forall fun _ => ⟨_, univ_mem, by simp +contextual [le_sub_iff_add_le.2 (show _ ≤ _ * _ from h)] <;> simp_all [le_sub_iff_add_le]⟩

theorem eventually_small {U : Set G} (u : U ∈ 𝓝 1) {r : ℝ} (p : 0 < r) :
    ∀ᶠ d in s.designs G, d.plan.leaves.supp ⊆ U ∧ d.leaves ⊆ U ∧ d.leaves ∈ 𝓝 1 ∧ d.plan.radius < r ∧ d.modulus ∈ Ioo 0 r := by
  refine s.eventually_designs (p := fun A _ ρ V => A.leaves.supp ⊆ U ∧ V ⊆ U ∧ V ∈ 𝓝 1 ∧ A.radius < r ∧ ρ ∈ Ioo 0 r) (.of_forall fun _ => ?_)
  filter_upwards [Ioo_mem_nhdsGT p] with x h
  refine ⟨U, u, fun A _ _ _ e l => .of_forall fun _ => ?_⟩
  filter_upwards [Ioo_mem_nhdsGT p] with ρ k
  exact eventually_inf_principal.2 ((eventually_smallSets_subset.2 u).mono fun _ a b => ⟨l, a, b, e ▸ h.2, k⟩)

include b in
theorem neBot : (s.designs G).NeBot := by
  obtain ⟨_, _, _, _, _⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ := ⟨L.topGroup, L.locallyCompact, L.second, L.borel, L.haar⟩
  have := s.loss_pos; have := s.err_pos
  refine ⟨fun h => ?_⟩
  obtain ⟨θ, h, l⟩ := ((s.eventually_iff.1 (eventually_false_iff_eq_bot.2 h)).exists.choose_spec.exists.choose_spec.and
    (eventually_ge_atTop (2 * (s.loss * s.err / 100)))).exists
  obtain ⟨r, h, p⟩ := (h.and self_mem_nhdsWithin).exists
  obtain ⟨O, o, h⟩ := h.exists_mem_of_smallSets
  obtain ⟨A, a⟩ := Cells.exists_support (ε := s.err / (100 * (m + 1))) o (by positivity)
  obtain ⟨U, u, h⟩ := (eventually_inf_principal.1 (h ⟨θ, _, _, r, by positivity, l, ⟨by positivity, by
    rw [div_lt_one (by positivity)]; linarith [s.err_le, m.cast_nonneg (α := ℝ)]⟩, p, A⟩ ⟨rfl, rfl, rfl, rfl, a⟩).exists.choose_spec.exists.choose_spec).exists_mem_of_smallSets
  exact h u

theorem _root_.SteinbergForms.Filling.Limit.Outline.tendsto_pw_rim_depth (P : Outline) : Tendsto (fun q => (Leaf.pw (P.frameCircle q).depth : ℝ)) atTop (𝓝[>] 0) := by
  simp only [coe_power₂, P.depth_circle_eq_add]
  exact tendsto_nhdsWithin_iff.2 ⟨(tendsto_rpow_atBot_of_base_gt_one _ Leaf.ell_gt).comp (tendsto_neg_atTop_atBot.comp
    (tendsto_atTop_add_const_left _ _ (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop))), .of_forall fun _ => Real.rpow_pos_of_pos Leaf.ell_gt_zero _⟩

theorem eventually_stage_bound (two : 2 ≤ m) : ∀ᶠ d in s.designs G, ∀ᶠ q in atTop, ∀ (Q S T Z) (e : Bop K), T.Countable → Z.Countable → Z.Infinite → Disjoint T Z →
    L.sites ⊆ S → S ⊆ T → (S \ L.sites).Infinite → IsProj e → e.On (T \ S) → 0 < e.rank → Nonempty (DiscFractionData b s d q Q T Z e) := by
  have H := eventually_fractionData two b (A := P.area) one_pos one_lt_two (W := fence s.walls) (fun k => by simp [fence, Stokes.coords])
    (Y₀ := {z ∈ P.zone s.walls s.size | z.base ∈ P.area.set 2})
    ⟨(P.inner _ _).1.subset (sep_subset ..), 1 / (s.size + 1), by positivity, fun z i => ⟨i.2, i.1.1.2⟩⟩
  refine s.eventually_iff.2 <| .of_forall fun N => eventually_nhdsWithin_of_forall fun w pw => .of_forall fun θ => H.mono fun r ⟨O, o, H⟩ =>
    (eventually_smallSets_subset.2 o).mono fun _ l A ⟨x, y, _, z, u⟩ => ?_
  filter_upwards [H _ ⟨s.loss_pos, s.loss_le.trans s.err_le⟩ _ ⟨s.err_pos, s.err_le⟩ w pw A z (u.trans l) (by rw [x]; field_simp; rfl) (by linarith),
    Cells.eventually_thin (p := (0 < ·.wide)) (.of_forall fun _ => .of_forall fun _ => self_mem_nhdsWithin)] with S ⟨ρ₀, p, H⟩ pS
  filter_upwards [Ioc_mem_nhdsGT p] with ρ h
  refine .of_forall fun U => (P.tendsto_pw_rim_depth.eventually (H.and (Ioo_mem_nhdsGT pS))).mono fun q ⟨⟨_, _, H⟩, p, l⟩ Q R T Z e cT cZ iZ dj a c i j k r => ?_
  obtain ⟨g, sw⟩ := exists_swap cT cZ iZ dj
  obtain ⟨M, n, x, y⟩ := H ⟨_, _, Real.logb ℓ (S.wide / _), p, le_rfl, l.le, l, Real.logb_nonneg Leaf.ell_gt ((one_le_div p).2 l.le)⟩ rfl (s.set q)
    (fun z i => ⟨i.1, P.mem_set.2 ((P.mem_set.1 i.2).trans (by gcongr; simp))⟩) _ (.tiny _ rfl rfl fun _ i => P.mem_disc.1 i.2) ρ (.inr ⟨rfl, h.2⟩) _
    (P.inner _ Q) Q N T Z g sw R e a c i j k r
  refine ⟨_, rfl, rfl, rfl, g, M, n, M.cut_narrow, by simpa using x, y.mono (subset_univ _) .rfl fun z i => le_of_eq ?_⟩
  have a (k) : z.wall k (Pi.single 0 1) = Leaf.pw ((Wall.coord k 0).ord z) :=
    (pw_neg_logb_of_pos (lt_of_lt_of_le (by positivity) ((P.mem_zone.1 i).2.1 (.coord k 0) (.inr ⟨(k, 0), rfl⟩)))).symm
  have c : max 1 (‖z.base - P.area.centre‖₊ / Leaf.pw (P.frameCircle q).depth) = Leaf.pw (-P.rise q z) := by
    rw [← div_self (a := Leaf.pw (P.frameCircle q).depth) (by simp), max_div_div_right zero_le, max_comm, div_eq_iff (by simp), ← Leaf.pw_add, neg_add_eq_sub]
    exact P.size_eq q z
  simp only [Real.toNNReal_coe, a, c, ← Leaf.pw_add, Leaf.negPower_rpow]
  congr 1; simp [ordAt, Divisor.std_apply]; ring

theorem eventually_ball {ρ : Pt (m + 1) → ℝ} (h : ∀ Q, Slow (P.zone s.walls Q) ρ) (k : ∀ z, Leaf.Roots.log z.base ≠ 0 → ∀ γ : SL(m + 1, ℚ_[ℓ]), ρ (γ • z) = ρ z)
    (p : 0 < η) : ∃ Q, ∀ᶠ r in 𝓝[>] 0, ∀ q, ∀ z ∈ s.set q, ∀ γ ∈ b.moves, ∀ z', apart (γ • z) z' ≤ r → z' ∈ P.zone s.walls Q ∧ ρ z' ≤ ρ z + η := by
  obtain ⟨Q, H⟩ := P.exists_larger b.isCompact s.walls s.size
  refine ⟨Q, ?_⟩
  filter_upwards [H, Chow.slow_tight (h Q) p, self_mem_nhdsWithin] with r H t (p : 0 < r) q z i γ j z' a
  exact ⟨H q z i.1 i.2 γ j z' a, k z ((P.inner _ _).1.log_ne i.1) γ ▸ t _ (H q z i.1 i.2 γ j _ (by simp [p.le])) z' a⟩

theorem eventually_low (w : E.support ⊆ s.walls) : ∃ Q₀, ∀ᶠ r in 𝓝[>] 0, ∀ Q ≥ Q₀, ∀ {q} {φ : L.Fun} {h : ℝ},
    (φ.IsBoundedByPow univ (P.zone s.walls Q) fun z => Leaf.pw (h - P.weight v z E - P.rise q z)) → ∀ z ∈ s.set q, ∀ γ ∈ b.moves,
      Cells.Low φ univ {z' | apart (γ • z) z' ≤ r ∧ z'.base ∈ P.disc q} (h - P.slack - P.weight v z E) :=
  (s.eventually_ball b (P.slow_weight v w) (fun _ o γ => P.weight_move v o γ E) P.slack_pos).imp fun _ H => H.mono fun _ H _ l q _ _ k z i γ j =>
    k.mono (subset_univ _) (fun y a => P.zone_mono l (H q z i γ j y a.1).1) fun y a => by
      rw [P.rise_eq a.2]; exact Leaf.negPower_anti (by linarith [(H q z i γ j y a.1).2])

end Spec

theorem DiscFractionData.ball_eq {b : Back L} {s : Spec m P} {d T Z e} (t : DiscFractionData b s d q Q T Z e) (h : z.base ∈ P.disc q) :
    d.plan.ball z t.discs.outer = {z' | apart z z' ≤ d.plan.radius ∧ z'.base ∈ P.disc q} := by
  simp only [Cells.CellParameters.ball, t.outer_eq, t.inner_eq, P.disc_iff h]

namespace Spec
variable (s : Spec m P) (b : Back L) (v : Norm m)

theorem eventually_read (w : E.support ⊆ s.walls) : ∀ᶠ d in s.designs G, ∀ᶠ Q in atTop, ∀ {q Q' T Z e} (t : DiscFractionData b s d q Q' T Z e) {φ : L.Fun} {h : ℝ},
    (φ.IsBoundedByPow univ (P.zone s.walls Q) fun z => Leaf.pw (h - P.weight v z E - P.rise q z)) → ∀ x, Deep (h - P.slack - P.weight v x.2 E) ((t.fractionData.cell x).read φ) := by
  obtain ⟨Q₀, H⟩ := s.eventually_low b v w
  refine (s.of_radius H).mono fun d H => (eventually_ge_atTop Q₀).mono fun Q l q _ _ _ _ t φ h k x => t.fractionData.deep_read x ?_
  rw [t.ball_eq (by rw [Back.rep, base_move]; exact x.2.2.2)]
  exact (H Q l k _ x.2.2 _ (b.mem_moves x.1)).of_le (subset_univ _) .rfl le_rfl

theorem eventually_deep (w : E.support ⊆ s.walls) : ∀ᶠ d in s.designs G, ∀ᶠ Q in atTop, ∀ {q Q' T Z e} (t : DiscFractionData b s d q Q' T Z e) {φ : L.Fun} {h : ℝ} {u},
    (φ.IsBoundedByPow univ (P.zone s.walls Q) fun z => Leaf.pw (h - P.weight v z E - P.rise q z)) → Deep 0 u →
      ∀ x, Deep (h - P.slack - P.weight v x.2 E - s.loss) (t.fractionData.frac u x φ) :=
  (s.eventually_read b v w).mono fun _ H => H.mono fun _ H q _ _ _ _ t φ _ u k i x => by
    by_cases j : x.2 ∈ s.set q
    exacts [t.fractionData.frac_eq j u φ ▸ t.fractionData.fractionConstruction.deep_frac _ i (H t k _) le_rfl, t.fractionData.frac_of_not j u φ ▸ .zero]

theorem exists_tame (w : Leaf.HasPoles (fence s.walls) E) (B : ℝ) : ∀ᶠ H in atTop, ∀ᶠ d in s.designs G, ∀ᶠ Q in atTop,
    ∀ {q Q' T Z e} (t : DiscFractionData b s d q Q' T Z e) {φ : L.Fun}, P.Nice q Q s.walls E B e φ → Stage.Tame b d.plan t.discs (s.set q) (-H) φ := by
  obtain ⟨Q₀, k⟩ := s.eventually_ball b (P.slow_ordAt w) (fun _ o γ => by rw [ordAt_move o]) one_pos
  obtain ⟨j, k⟩ := (P.tendsto_pw_rim_depth.eventually k).exists
  obtain ⟨C, c⟩ := (Outline.eventually_le (P.slow_ordAt w s.size)).exists
  obtain ⟨V, aV, sV⟩ := (P.inner s.walls Q₀).1.exists_affinoid
  filter_upwards [eventually_ge_atTop (B + C + 1)] with H big
  filter_upwards [s.of_radius (Ioc_mem_nhdsGT (show (0 : ℝ) < Leaf.pw (P.frameCircle j).depth by simp)), s.of_shape (p := fun S _ => S.wide ∈ Ioc 0 _)
    (Cells.eventually_thin <| .of_forall fun _ => .of_forall fun _ =>
      Eventually.mono (Ioc_mem_nhdsGT (show (0 : ℝ) < Leaf.pw (P.frameCircle j).depth by simp)) fun _ h => .of_forall fun _ => h)] with d r _
  filter_upwards [eventually_ge_atTop Q₀, tendsto_natCast_atTop_atTop.eventually_ge_atTop (B - H + d.plan.depth)] with Q l deep q _ _ _ _ t φ h
  have zone {z z'} (i : z ∈ b.moves • s.set q) (a : apart z z' ≤ Leaf.pw (P.frameCircle j).depth) : z' ∈ P.zone s.walls Q ∧ ordAt z' E ≤ C + 1 := by
    obtain ⟨γ, g, z, i, rfl⟩ := i
    exact (k q z i γ g z' a).imp (P.zone_mono l ·) fun _ => by linarith [le_of_abs_le (c z i.1)]
  refine ⟨fun z i => ?_, h.isSection.invariant.mono (iUnion₂_subset fun _ i _ a => (zone i (a.1.trans r.2)).1) fun _ _ => Leaf.negPower_anti (by linarith)⟩
  have base : z.base ∈ P.disc q := by obtain ⟨γ, -, z, i, rfl⟩ := i; exact (base_move γ z).symm ▸ i.2
  refine ⟨(h.isSection.near _ (fun _ a => (zone i a.2).1) (Cells.affinoid_apart aV z _)).mono (fun y a => ⟨sV ?_, a.1.trans r.2⟩)
    fun _ _ => Leaf.negPower_anti (by linarith), ?_, ?_⟩
  · obtain ⟨γ, g, z, i, rfl⟩ := i; exact (k q z i γ g y (a.1.trans r.2)).1
  all_goals refine h.le.mono (subset_univ _) (fun _ a => (zone i (a.1.trans r.2)).1) fun y a => Leaf.negPower_anti ?_
  · linarith [(zone i (a.1.trans r.2)).2, P.rise_eq ((P.disc_iff base).1 (a.2.trans_eq (t.outer_eq.trans t.inner_eq)))]
  · have w := t.inner_eq ▸ t.discs.inner_lt.le
    have := P.rise_le (z := y) (by simpa using Local.add_le a.2 ((P.mem_disc.1 base).trans w)) w
    rw [← t.inner_eq, ← t.rise_eq] at this; linarith [(zone i (a.1.trans r.2)).2]

end Spec

theorem Outline.exists_wider (P : Outline) {w₀ : ℝ} (p : 0 < w₀) : ∃ B, ∀ w ∈ Ioc 0 w₀, ∀ {q Q W e} {φ : L.Fun},
    P.Nice q Q W (.std _ fun _ => w) 0 e φ → P.Nice q Q W (.std _ fun _ => w₀) B e φ := by
  obtain ⟨C, h⟩ := P.exists_ordAt (Divisor.std_nonneg (n := m + 1) zero_le_one)
  have e (w : ℝ) (z : Pt (m + 1)) : ordAt z (.std _ fun _ => w) = w * ordAt z (.std _ 1) := by simp [ordAt, Divisor.std_apply, mul_add]
  refine ⟨w₀ * |C|, fun w i _ _ _ _ _ k => k.mono subset_rfl (by positivity) fun z b => ?_⟩
  have := h z b
  rw [_root_.map_zero] at this; rw [e w, e w₀]; nlinarith [i.1, i.2, le_abs_self C, abs_nonneg C]

theorem Spec.eventually_near (s : Spec m P) (b : Back L) (w : E.support ⊆ s.walls) (B θ : ℝ) :
    ∀ᶠ d in s.designs G, ∀ q, ∀ᶠ Q in atTop, ∀ {T Z e} (t : DiscFractionData b s d q Q T Z e) {φ : L.Fun} {u},
      P.Nice q Q s.walls E B e φ → φ.On Zᶜ → Deep 0 u → ∀ (x y : G × Pt (m + 1)) γ, x.2 ∈ s.set q → y.2 ∈ s.set q →
      (L.toG γ * x.1)⁻¹ * y.1 ∈ d.leaves → apart y.2 (L.toSL γ • x.2) ≤ d.modulus → Bop.Small θ (4 * s.err) (t.fractionData.frac u y φ - t.fractionData.frac u x φ) := by
  obtain ⟨C, c⟩ := P.exists_wider (L := L) one_pos
  obtain ⟨H, p, h, k⟩ := ((eventually_ge_atTop 0).and ((s.exists_tame b (hasPoles w) B).and (s.exists_tame b (hasPoles_std fun _ => 1) C))).exists
  filter_upwards [h, k, s.of_width (Ioc_mem_nhdsGT one_pos), s.eventually_depth (θ + 2 * (s.loss + H)), s.eventually_designs (p := fun A _ _ U => U ⊆ A.leaves.step)
    (.of_forall fun _ => .of_forall fun _ => ⟨_, univ_mem, fun A _ _ _ _ _ => .of_forall fun _ => .of_forall fun _ =>
      (eventually_smallSets_subset.2 A.leaves.step_mem).filter_mono inf_le_left⟩)] with d h k w deep step q
  filter_upwards [h, k] with Q h k T Z e t φ u n o i x y γ hx hy a r
  exact (t.fractionData.near i o n.cut p (h t n) (k t (c _ w t.narrow)) hx hy (step a) r).mono

end SteinbergForms.Filling.Limit
