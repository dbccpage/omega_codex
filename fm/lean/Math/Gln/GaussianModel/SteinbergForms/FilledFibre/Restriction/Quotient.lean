import Gln.GaussianModel.SteinbergForms.FilledFibre.Restriction.Germs
import Gln.GaussianModel.SteinbergForms.FilledFibre.Restriction.DiscAction
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.SequenceSections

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

theorem border_apply {l : Wall (m + 1)} (h : (l.side, l.form) ∈ coords m) : 1 ≤ border m l := by
  classical
  obtain ⟨⟨k, j⟩, -, e⟩ := Finset.mem_image.1 h
  obtain rfl : Wall.coord k j = l := by cases l; cases e; rfl
  exact le_trans (by simp) (((Finset.single_le_sum (f := fun i => Finsupp.single (Wall.coord k i) (1 : ℝ)) (by simp) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun k => ∑ i, Finsupp.single (Wall.coord (n := m + 1) k i) (1 : ℝ)) (fun _ _ => Finset.sum_nonneg (by simp)) (Finset.mem_univ k))) _)

variable (C 𝒰 A a) in
structure Kept : Prop where
  sites : ∃ S : Set Site, S.Countable ∧ ∀ i x, (a i x).On S
  off (i x) : (a i x).On (C.room 4)ᶜ
  limited : ∀ x ∈ pts G 𝒰 A (coords m), Limited 𝒰 fun i => a i (x i)

namespace Kept

theorem add (h : Kept C 𝒰 A a) (k : Kept C 𝒰 A c) : Kept C 𝒰 A (a + c) := let ⟨_, s, x⟩ := h.sites; let ⟨_, t, y⟩ := k.sites
  ⟨⟨_, s.union t, fun _ _ => ((x ..).mono le_sup_left).add ((y ..).mono le_sup_right)⟩, fun _ _ => (h.off ..).add (k.off ..), fun x i => (h.limited x i).add (k.limited x i)⟩

theorem mul (h : Kept C 𝒰 A a) (k : Kept C 𝒰 A c) : Kept C 𝒰 A (a * c) := let ⟨_, s, x⟩ := h.sites; let ⟨_, t, y⟩ := k.sites
  ⟨⟨_, s.union t, fun _ _ => ((x ..).mono le_sup_left).mul ((y ..).mono le_sup_right)⟩, fun _ _ => (h.off ..).mul (k.off ..), fun x i => (h.limited x i).mul (k.limited x i)⟩

theorem const (h : Limited 𝒰 u) (o : ∀ i, (u i).On (C.room 4)ᶜ) : Kept C 𝒰 A fun i _ => u i := ⟨h.1.imp fun _ h => ⟨h.1, fun i _ => h.2 i⟩, fun i _ => o i, fun _ _ => h⟩

end Kept

namespace Under
variable (H : Under A ι Z) (b : Stage.Back L) (kept : Kept C 𝒰 A a)

variable (W a D E) in
abbrev Sends : Prop := ∃ v, Limited 𝒰 v ∧ H.germs.Acts (pts G 𝒰 A W) a (fun _ => D) (fun _ => E) 1 v

theorem sends_zero (n : ¬D.Ample) : H.Sends W D E a := ⟨0, .const 0, _, univ_mem, 1, .one, fun _ _ t _ q => .of_forall fun i => .of_rel (fun _ _ _ => by
  simpa [Level.frameAt, show (Z.level i).frame D = 0 from (Z.level i).sec_zero _ (n ·.1)] using .zero) q.le⟩

include H kept in
theorem fine : Z.stages.Fine a := ⟨kept.sites, kept.off, _, fun x i => kept.limited x (H.points_subset i)⟩

variable [Fence W]

include kept in
theorem Sends.mul {H : Under A ι Z} : H.Sends W E F a → H.Sends W D E c → H.Sends W D F (a * c)
  | ⟨u, x, h⟩, ⟨v, y, k⟩ => ⟨_, x.mul y, (one_mul v ▸ h.right y).mul k (fun x i => kept.limited x (pts_coords i)) kept.off⟩

theorem Sends.mono {H : Under A ι Z} (h : H.Sends W D E c) (l : E ≤ F) (e : E ∈ poles W) (f : F ∈ poles W) : H.Sends W D F c :=
  one_mul c ▸ Sends.mul (.const (.const 1) fun _ => .one) (H.incl l e f) h

theorem sends_of_product (kept : Kept C 𝒰 A a) {B : ℝ} {p : ι → Set G × ℝ} (pos : ∀ k, (p k).1 ∈ 𝓝 1 ∧ 0 < (p k).2) (d : D ∈ poles W) (e : E ∈ poles W) (ample : E.Ample)
    (h : ∀ᶠ n in atTop, ∀ᶠ i in 𝒰, ∃ r ≥ p (H.index (out i)), Product W E (Z.plan i) (Z.level i).depth n (C.room 4) (Z.level i).cut ((Z.level i).integral (1, 0) D)
      (b.home ×ˢ region A W n) B (a i, r)) : H.Sends W D E fun i x => a i (b.rep x) := by
  have := Grows.mk ⟨_, Z.tendsto_quality⟩
  obtain ⟨n, top, h'⟩ := exists_slow fun n => eventually_imp_distrib_left.2 ((eventually_atTop.1 h).choose_spec n)
  replace h := (top.eventually_ge_atTop _).mp h'
  have zero := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp top
  obtain ⟨S, h⟩ := Eventually.choice (r := fun i (S : L.Fun × {y : Bop K // Deep 0 y}) => (Z.plan i).Sharp (1, 0) (Z.level i).depth (Z.level i).quality (wallsOf W) E (-B) (Z.level i).cut S.1 ∧
      (1 - S.2.1).rank ≤ (Z.level i).cut.rank / (n i + 1) ∧ ∀ x ∈ b.home ×ˢ region A W (n i), ∃ c, Nearly (C.room 4) (1 / (n i + 1)) c ∧
        Cells.Low (L.left c (L.left (a i x) (op S.2.1 • (Z.level i).integral (1, 0) D) - S.1)) (x.1 • (p (H.index (out i))).1)
          {z | Cells.apart x.2 z ≤ (p (H.index (out i))).2 ∧ z.base ∈ Z.disc i} (n i)) <| h.mono fun i ⟨r, l, h⟩ => by
    obtain ⟨S, y, ⟨c, s, le⟩, d, k, h⟩ := h _ ((Z.level i).quality + -B) (by simpa only [fence_wallsOf] using (Z.plan i).inner (wallsOf W) (Z.level i).quality)
    exact ⟨⟨S, y, d⟩, ⟨c, s, le.weaken fun z j => Leaf.negPower_anti (by rw [(Z.plan i).weight_gauss (((Z.plan i).inner ..).1.log_ne j), ordAt_eq_low]; linarith)⟩, k,
      fun x j => (h x j).imp fun _ => .imp_right (·.of_le (smul_set_mono l.1) (fun _ => .imp_left (le_trans · l.2)) le_rfl)⟩
  obtain ⟨w, s, dw, τ, T, V⟩ := Z.exists_near _ (E := fun _ => E) ⟨fun _ => support_wallsOf.2 e, support_wallsOf.2 e, fun _ => tendsto_const_nhds⟩ ample (h.mono fun _ => And.left)
  have Y : Trim 𝒰 Z.copies fun i => (S i).2.1 := .of_le (fun i => (S i).2.2) (mul_zero C.unit⁻¹ ▸ zero.const_mul _) <| h.mono fun i h => by
    have := (Z.level i).copies_pos
    grw [h.2.1, Level.cut, (Z.level i).exists_cut.choose_spec.2.2]; simp [field]
  obtain ⟨u, U, eq⟩ := Y.exists_absorb τ
  have k : H.germs.Acts {x ∈ pts G 𝒰 A W | ∀ i, (x i).1 ∈ b.home} a (fun _ => D) (fun _ => E) (fun i => (power K (Z.plan i).slack).1) w := by
    refine ⟨_, H.near_mem fun k => ⟨(pos k).1, lt_min (pos k).2 (H.radius_pos k)⟩, _, T.mul U, fun x ⟨k, home⟩ t ε q => ?_⟩
    obtain ⟨⟨Y, y, ball⟩, Y', y', k⟩ := And.intro (H.exists_ball k) k
    filter_upwards [h, k, ball, top.eventually y'.eventually, V _ (y.tight Z) t, zero.eventually_le_const q, (tendsto_natCast_atTop_atTop.comp top).eventually_ge_atTop t]
      with i h k ball sub V q big
    obtain ⟨c, ⟨o, d, small⟩, h⟩ := h.2.2 (x i) ⟨home i, sub k⟩
    refine ⟨c, o, d, small.trans q, ((Z.level i).low_iff (U := (x i).1 • (p (H.index (out i))).1) (p := (Cells.apart (x i).2 · ≤ min _ _))).2 ?_⟩
    replace h := (h.mul_deep ((T.mul U).deep i)).of_le .rfl (show {z | Cells.apart (x i).2 z ≤ min _ (H.radius (H.index (out i))) ∧ z.base ∈ Z.disc i} ⊆ _ from
      fun _ => .imp_left (le_trans · inf_le_left)) (t := t) (by simpa using big)
    replace V := ((Limit.le_smul V (U.deep i) fun _ _ => (zero_add t).ge).left (o.mono (compl_subset_compl.2 (C.sites_subset 4))))
    replace h := h.add (V.mono (subset_univ _) (fun z k => ⟨ball z (k.1.trans inf_le_right), k.2⟩) fun _ _ => mul_le_of_le_one_left' (Bop.deep_zero_iff.1 d))
    have F {c : Bop K} (o : c.On (C.room 4)ᶜ) (D) :=
      ((Z.level i).sec (1, 0) D D).on_fn.left_eq (o.mono (compl_subset_compl.2 (union_subset (C.room.mono (by simp)) (C.sites_subset 4))))
    replace eq : (S i).2.1 * (τ i * u i) = τ i * u i := congrFun eq i
    have P (x y : Bop K) := Commute.left_comm (Limit.power_comm (Z.plan i).slack x) y
    simpa only [_root_.map_smul, _root_.map_sub, smul_sub, sub_add_sub_cancel, F o, F (kept.off ..), Level.integral, smul_smul, ← op_mul, mul_assoc, Pi.mul_apply, eq, P c,
      P (a _ _)] using! h
  obtain ⟨R, cR, o⟩ := kept.sites
  obtain ⟨g, f, r⟩ := Limit.exists_perms ((C.countable 4).union cR) w
  replace k := k.perms fun i s k => f i s (.inl k)
  rw [show g • a = a from funext₂ fun i x => (o i _).fixed fun s k => f i s (.inr k)] at k
  have l : Limited 𝒰 fun i => (power K (Z.plan i).slack)⁻¹.1 := ⟨⟨∅, by simp, fun _ => (Bop.on_power ..).of_mul_eq_one (Units.mul_inv _)⟩, _,
    .of_forall fun i => (Deep.power_inv _).mono (neg_le_neg (Z.plan i).margin_lt_one.le)⟩
  replace k := k.right l; replace l := Limited.mul ⟨r, _, dw.mono fun i d => d.perm (g i)⟩ l
  simp only [Pi.mul_def, Pi.smul_apply', Limit.perm_power, Units.mul_inv] at k
  exact ⟨_, l, H.acts_rep b d e l (fun x i => kept.limited x (pts_coords i)) k⟩

include kept in
theorem clear (h : ∀ D ∈ poles (coords m), H.Sends (coords m) D (D + F) a) (near : ∃ N ∈ Z.scene.near, ∀ x ∈ pts G 𝒰 A (coords m), ∀ y ∈ pts G 𝒰 A (coords m), ∀ γ,
    (∀ᶠ i in 𝒰, (i, (L.toG γ * (x i).1, L.toSL γ • (x i).2), y i) ∈ N) → (fun i => a i (y i) - a i (x i)) ∈ Limit.null K 𝒰) : Z.stages.Clear (wallsOf (coords m)) F a :=
  ⟨H.fine kept, fun x i => ⟨kept.limited x (H.points_subset i), near.imp fun _ h => ⟨h.1, fun y j _ ⟨γ, e⟩ => e ▸ h.2 x (H.points_subset i) y (H.points_subset j) γ⟩⟩,
    fun D _ d e => eq_add_of_sub_eq' e ▸ (h D (support_wallsOf.1 d)).imp fun _ => .imp_right (H.acts_scene H.points_subset)⟩

end Under
end SteinbergForms.Filling.Stokes
