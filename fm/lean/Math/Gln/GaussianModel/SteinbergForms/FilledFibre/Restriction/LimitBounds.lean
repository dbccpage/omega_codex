import Gln.GaussianModel.SteinbergForms.FilledFibre.Restriction.Forms
import Gln.GaussianModel.SteinbergForms.FilledFibre.Discs.Defs
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.MonomialDivisibility

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField Filter Topology MeasureTheory MulOpposite Set
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep IsProj power)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt)
open Limit (Common Level Levels Outline)
open scoped Pointwise NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G I O : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] [SigmaCompactSpace G] {C : Common L} {𝒰 : Ultrafilter I} {out : I → O}
  {A : Leaf.Annulus} {ι : Type} {Z : Levels C 𝒰 out} {W : Walls m} {D E F : Divisor (m + 1)} {u v : I → Bop K} {a c : I → G × Pt (m + 1) → Bop K}
open Limit (Null Trim)

variable (R : Z.Orders) {y : O → Leaf.Roots SteinbergRankThree.Half.Cl} (e : ∀ o, (Z.outline o).area.centre = Leaf.Roots.up (y o)) (V : ValuedPow 𝒰 1 K) [IsScaled V] [m.AtLeastTwo]

theorem _root_.SteinbergForms.Filling.Limit.Levels.frequently (Z : Levels C 𝒰 out) {q : ∀ o, Level C (Z.outline o) → Prop} (h : ∀ᶠ i in 𝒰, q _ (Z.level i)) :
    ∀ᶠ i in 𝒰, ∀ p, Level.Eventually C (Z.plan i) p → ∃ N, p N ∧ q _ N :=
  h.mp <| Z.fine (p := fun o N => q o N → ∀ p, Level.Eventually C _ p → ∃ N, p N ∧ q o N) fun o => by
    by_cases k : ∀ p, Level.Eventually C _ p → ∃ N, p N ∧ q o N; · exact .of_forall fun _ => .of_forall fun _ => .of_forall fun _ _ _ _ => k
    push Not at k; obtain ⟨p, a, b⟩ := k
    exact a.mono fun _ a => a.mono fun _ a => a.mono fun _ a _ _ h => (b _ (a ..) h).elim

namespace Region.Holds
variable {X : Region L} (H : X.Holds Z) (ruled : X.Z.Ruled R.back)

def Follows (𝒴 : ℕ → Filter (Leaf.Roots ℂ_[ℓ])) : Prop :=
  ∀ p : ℕ → _ → Prop, (∀ᶠ i in 𝒰, p (H.index (out i)) (Z.plan i).area.centre) → ∀ᶠ k in X.𝒦, ∀ᶠ y in 𝒴 k, p k y

abbrev lim (a : X.forms) := limFun V (H.seq a.1)

theorem off_lim {S} {a : X.forms} (h : a.1 ∈ off K m G S) : Off (C.room 4 ∪ S) (H.lim V a) :=
  Stages.Twigs.off V fun _ x => (((a.2.1.2 _ x).mono (compl_subset_compl.2 H.sites)).inter (h _ x)).mono (compl_union ..).ge

theorem off_sites (a : X.forms) : Off (C.room 4) (H.lim V a) := union_empty (C.room 4) ▸ H.off_lim V fun _ _ => (a.2.1.2 ..).mono (by simp)

include e ruled

theorem deep_lim {a : X.forms} {φ x t} (h : X.AnnulusValuationGe a.1 φ) (i : x ∈ pts G 𝒰 X.A (coords m)) (l : ∀ s < t, ∀ᶠ i in 𝒰, s ≤ φ (R.back.rep (x i))) : Deep t (H.lim V a x) := by
  have k := H.isInvariantFormSequence_seq R e V ruled a; have j := rep_pts R.back i
  rw [lim, ← k.inv x i]
  refine deep_lim_of_small V (k.limited _ j) fun ε p => ?_
  obtain ⟨_, y, j⟩ := j
  obtain ⟨n, u, v, w⟩ := (y.eventually.and ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (t - ε)).and
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const (half_pos p)))).exists
  filter_upwards [j, l _ (sub_lt_self t (half_pos p)), H.tendsto.eventually (h (.nth n))] with i j l h
  exact (h (R.back.rep (x i)) ⟨ruled.home ▸ R.back.mem_baseRegion _, u j⟩).mono (le_min v (by change _ ≤ _ - 1 / (n + 1 : ℝ); linarith)) (w.trans (half_le_self p.le))

theorem exists_integral [Fence W] {a : X.forms} {S f} (c : S.Countable) (h : X.AnnulusValuationGe a.1 (low ·.2 E)) (pe : E ∈ poles W) (pd : D ∈ poles W) (l : E ≤ D)
    (mem : f ∈ ((R.twigs e).fibre V).ring) (o : Off S f) (k : ∀ᶠ x in Z.stages.large V, ‖f x‖ = ‖H.lim V a x‖) : ((R.twigs e).fibre V).Integral D f := by
  have le : ∀ᶠ x in Z.stages.large V, ‖f x‖ ≤ (ℓ : ℝ) ^ ((R.twigs e).fibre V).weight x D := by
    filter_upwards [k, Z.stages.pts_large V (wallsOf W)] with x k i
    refine k.trans_le (le_of_le_of_eq (H.deep_lim R e V ruled (t := -_) h (pts_coords (H.under.points_subset i)) fun s p => ?_) (by rw [neg_neg]))
    filter_upwards [(Z.tendsto_ordAt i (support_wallsOf.2 pd)).neg.eventually_const_le p, i.1.base] with j k b
    have o := log_ne_of_mem (Z.disc_subset j b) le_rfl
    rw [← Limit.ordAt_move o (L.toSL (R.back.elem (x j).1)), ordAt_eq_low, neg_neg] at k
    exact k.trans (low_anti (by rwa [Limit.base_move]) pe pd l)
  obtain ⟨b, ⟨⟨-, p, u, q, i, r⟩, -⟩, -, eq⟩ := ((R.twigs e).toric V).exists_integral c mem o le
  exact ⟨⟨mem.choose_spec.1, p, u, q, i, (eq.symm.mul .rfl).trans r⟩, le⟩

theorem integral [f : Fence W] {a : X.forms} (pd : D ∈ poles W) (h : a = 0 ∨ ∃ E ∈ poles (coords m), E ≤ D ∧ X.AnnulusValuationGe a.1 (low ·.2 E)) :
    ((R.twigs e).fibre V).Integral D (H.lim V a) :=
  let ⟨_, i, l, h⟩ : ∃ E ∈ poles W, E ≤ D ∧ X.AnnulusValuationGe a.1 (low ·.2 E) := h.elim (fun z => ⟨D, pd, le_rfl, z ▸ .zero⟩) (.imp fun _ => .imp_left (poles_mono f.subset ·))
  H.exists_integral R e V ruled (C.countable 4) h i pd l (H.isInvariantFormSequence_seq R e V ruled a).mem (H.off_sites V a) (by simp)

set_option maxHeartbeats 400000 in
theorem staged [Fence W] {𝒴} (follows : H.Follows 𝒴) (unit : C.unit = listUnit L) {d} (depth : ∀ o, (Z.outline o).area.depth = d) {α β : Type} [Fintype α] [Fintype β]
    {D : β → _} {E : α → _} (pd : ∀ j, D j ∈ poles W) (pe : ∀ i, E i ∈ poles W) {q : α → β → X.forms}
    (h : ∀ i j, q i j = 0 ∨ ∃ F ∈ poles (coords m), F ≤ E i - D j ∧ X.AnnulusValuationGe (q i j).1 (low ·.2 F)) :
    X.Staged 𝒴 W D E q ((((R.twigs e).fibre V).matrix D E (.of fun i j => H.lim V (q i j))).act (ball 0)) ((R.twigs e).fibre V).unit := by
  have held (i j) := H.isInvariantFormSequence_seq R e V ruled (q i j)
  choose F pf sends using fun i j => (held i j).sends W _ (pd j)
  choose v lv acts top deep magnusAuxiliaryRingMap using fun i j => H.under.sharp R e V (held i j).1 (H.integral R e V ruled (sub_mem (pe i) (pd j)) (h i j)) (pd j) (pe i)
    (sup_mem_poles (pe i) (pf i j)) le_sup_left ((sends i j).mono le_sup_right (pf i j) (sup_mem_poles (pe i) (pf i j)))
  choose N near τ T like using acts
  obtain ⟨τ, T, like⟩ := (Limit.eventually_trim.and (eventually_all.2 fun i => eventually_all.2 fun j => show ∀ᶠ τ in Limit.trims K 𝒰 Z.copies,
    ∀ x ∈ pts G 𝒰 X.A W, H.under.germs.Like (N i j) x (fun _ => D j) (fun _ => E i) ((fun k => H.seq (q i j).1 k (x k)) * τ) (v i j * τ) from
      ⟨_, T i j, fun w t x k => by simpa only [one_mul, mul_assoc] using (like i j x k).trim t⟩)).exists
  obtain ⟨U, r, pos, box⟩ := H.under.exists_box (iInter_mem.2 fun i => iInter_mem.2 (near i))
  obtain ⟨⟨B, lB, bound⟩, μ, pμ, inside⟩ := And.intro (Z.bounded (1, 0)) H.inside
  refine ⟨⟨_, R.back.room_mem, ruled.home ▸ R.back.window⟩, C, unit, H.sites.trans subset_union_right, B, lB, μ, pμ, fun θ s ε p =>
    ⟨U, fun k => min (r k) (Leaf.pw (d + 1)), fun k => ⟨(pos k).1, lt_min (pos k).2 (by simp)⟩, fun Q => follows _ ?_⟩⟩
  have len (t) := Limit.Blow.tendsto_matrix V (Z.stages.frame <| E ·) (Z.stages.frame <| D ·) lv top t
  simp only [magnusAuxiliaryRingMap] at len
  have : Nonempty (Pt (m + 1)) := ⟨.torsion _ 0⟩
  have good := Z.frequently (q := fun o N => (∀ j, ∀ z ∈ (N.list (1, 0)).piece j, ‖z.entry‖ ≤ B) ∧ ∃ u A, ActsAt N D E (fun i j => (q i j).1 (H.index o))
      (X.Z.O ×ˢ region X.A W Q) (U (H.index o)) (min (r (H.index o)) (Leaf.pw (d + 1))) θ ε u A ∧ ∀ t ∈ s, |N.copies * ValuedField.len ((Bop.toMap A).act (ball 0)) (ball t) -
        ValuedField.len ((((R.twigs e).fibre V).matrix D E (.of fun i j => H.lim V (q i j))).act (ball 0)) (ball t) / 1| ≤ ε) <| by
    filter_upwards [bound, box, T.null.eventually_le_const p, eventually_all.2 fun i => eventually_all.2 fun j => deep i j _ (neg_lt_zero.2 p),
      s.eventually_all.2 fun t _ => Metric.tendsto_nhds.1 (len t) ε p, eventually_all.2 fun i => eventually_all.2 fun j =>
        Limit.uniform (𝒰 := 𝒰) (Y := fun _ => X.Z.O ×ˢ region X.A W Q) (p := fun k x => H.under.germs.Weak k {y | (k, x, y) ∈ N i j} (D j) (E i) θ ε
          (H.seq (q i j).1 k x * τ k) (v i j k * τ k)) fun x k => like i j x ⟨_, interior_region Q, k.mono fun _ => And.right⟩ θ ε p] with k bound box null deep len weak
    refine ⟨bound, fun _ => τ k, .of (v · · k), ⟨fun _ => ⟨T.deep k, null⟩, deep, (top · · k), fun i j x l _ => ?_⟩, fun t l => by rw [div_one]; exact (len t l).le⟩
    obtain ⟨c, o, d, small, low⟩ := (weak i j x l).mono (fun _ l => mem_iInter₂.1 (box x l) i j) le_rfl
    have F {c : Bop K} (o : c.On (C.room 4)ᶜ) (D) :=
      ((Z.level k).sec (1, 0) D D).on_fn.left_eq (o.mono (compl_subset_compl.2 (union_subset (C.room.mono (by simp)) (C.sites_subset 4))))
    refine ⟨c, ⟨o, d, small⟩, .of_le (s := θ) ?_ .rfl (fun _ => And.imp_left (le_trans · inf_le_left)) le_rfl⟩
    simpa only [_root_.map_smul, _root_.map_sub, F o, F ((held i j).off k x), smul_smul, ← op_mul, mul_assoc] using!
      ((Z.level k).low_iff (p := (Cells.apart _ · ≤ _))).1 low
  filter_upwards [inside, Z.slack_arbitrarily_small.eventually_le_const p, good] with i a b c
  exact ⟨a, _, rfl, b, fun z l => (Z.plan i).mem_set.2 (depth (out i) ▸ (mem_closedBall_iff_norm.1 l).trans inf_le_right), c⟩

end Region.Holds
end SteinbergForms.Filling.Stokes
