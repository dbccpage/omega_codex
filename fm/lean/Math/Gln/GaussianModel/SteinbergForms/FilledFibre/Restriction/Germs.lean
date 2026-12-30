import Gln.GaussianModel.SteinbergForms.FilledFibre.Restriction.Defs
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.RegularFractions
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.CommonTrimming
import Gln.GaussianModel.SteinbergForms.FilledFibre.AffinoidFractions.ProductDifferences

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
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {C : Common L} {𝒰 : Ultrafilter I} {out : I → O}
  {A : Leaf.Annulus} {ι : Type} {Z : Levels C 𝒰 out} {W : Walls m} {D E : Divisor (m + 1)} {x : I → G × Pt (m + 1)} {u v : I → Bop K} {a : I → G × Pt (m + 1) → Bop K}

open scoped SteinbergForms.Filling.Limit

def wallsOf (W : Walls m) : Finset (Wall (m + 1)) := W.preimage (fun l => (l.side, l.form)) fun ⟨_, _, _⟩ _ ⟨_, _, _⟩ _ => by simp

theorem mem_wallsOf {l} : l ∈ wallsOf W ↔ (l.side, l.form) ∈ W := Finset.mem_preimage
theorem support_wallsOf : D.support ⊆ wallsOf W ↔ D ∈ poles W := forall₂_congr fun _ _ => mem_wallsOf

theorem fence_wallsOf (W : Walls m) [f : Fence W] : Limit.fence (wallsOf W) = W := by
  classical
  exact (Finset.union_subset (Finset.forall_mem_image.2 fun _ => mem_wallsOf.1) f.subset).antisymm fun w i =>
    Finset.mem_union_left _ (Finset.mem_image.2 ⟨⟨w.1, w.2, fun e => by simpa [e] using f.norm_eq w i⟩, mem_wallsOf.2 i, rfl⟩)

theorem ordAt_eq_low (z : Pt (m + 1)) (D) : Limit.ordAt z D = -low z D := by
  simp only [Limit.ordAt, low, Finsupp.linearCombination_apply, ← Finsupp.sum_neg, ← smul_neg]; rfl

variable (G A 𝒰 W) in
def pts : Set (I → G × Pt (m + 1)) := {x | ∃ Y, Interior A W Y ∧ ∀ᶠ i in 𝒰, (x i).2 ∈ Y}

theorem rep_pts (b : Stage.Back L) : x ∈ pts G 𝒰 A W → (fun i => b.rep (x i)) ∈ pts G 𝒰 A W
  | ⟨_, ⟨_, p, i⟩, h⟩ => ⟨_, ⟨_, p, Make.inner_smul b.isCompact p.le i⟩, h.mono fun _ => b.rep_mem⟩

theorem pts_coords [Fence W] : x ∈ pts G 𝒰 A W → x ∈ pts G 𝒰 A (coords m)
  | ⟨_, i, h⟩ => let ⟨n, l⟩ := i.eventually.exists; ⟨_, interior_region n, h.mono fun _ k => Make.region_coords (l k)⟩

variable (A ι Z) in
structure Under where
  index : O → ι
  radius : ι → ℝ
  radius_pos (k) : 0 < radius k
  tendsto_radius : Tendsto (fun i => radius (index (out i))) 𝒰 (𝓝[>] 0)
  inside : ∃ μ > 0, ∀ᶠ i in 𝒰, (Z.plan i).area.centre ∈ A.set μ

abbrev Region.Holds.under {X : Region L} (H : X.Holds Z) : Under X.A ℕ Z := ⟨H.index, fun k => 1 / (X.grows.out.choose k + 1), fun _ => Nat.one_div_pos_of_nat,
  tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat.comp (X.grows.out.choose_spec.comp H.tendsto), .of_forall fun _ => Nat.one_div_pos_of_nat (α := ℝ)⟩, H.inside⟩

namespace Under
variable (H : Under A ι Z)

abbrev germs : Germs K 𝒰 (G × Pt (m + 1)) (Divisor (m + 1)) := { Z.germs ((1, 0), ·) with near := Limit.Levels.near m G 𝒰 (H.index ∘ out) }

theorem acts_scene {P P'} (l : P' ⊆ P) : H.germs.Acts P a (fun _ => D) (fun _ => E) u v → Z.scene.Acts P' a (fun _ => D) (fun _ => E) u v
  | ⟨N, ⟨U, r, p, n⟩, w, t, h⟩ => ⟨N, ⟨U ∘ H.index, r ∘ H.index, fun _ => p _, n⟩, w, t, fun x i => h x (l i)⟩

theorem near_mem {U : ι → Set G} {r : ι → ℝ} (p : ∀ k, U k ∈ 𝓝 1 ∧ 0 < r k) :
    {p | p.2.2.1 ∈ p.2.1.1 • U (H.index (out p.1)) ∧ Cells.apart p.2.1.2 p.2.2.2 ≤ r (H.index (out p.1))} ∈ H.germs.near :=
  ⟨U, r, p, .of_forall fun _ _ _ h => ⟨mem_smul_set_iff_inv_smul_mem.2 h.1, (dist_eq_norm' ..).symm.trans_le h.2.le⟩⟩

theorem _root_.SteinbergForms.Filling.Limit.Level.low_iff {P} (N : Level C P) {U : Set G} {p : Pt (m + 1) → Prop} {t φ} :
    N.Low {y | y.1 ∈ U ∧ p y.2} t φ ↔ Cells.Low φ U {z | p z ∧ z.base ∈ P.disc N.depth} t := ⟨fun h => h U {z | p z} fun _ => id, fun h B Y l => by
  obtain ⟨a, b⟩ | rfl | rfl := prod_subset_prod_iff (t₁ := {z | p z}) |>.1 l
  exacts [h.of_le a (fun _ k => ⟨b k.1, k.2⟩) le_rfl, .empty_left, by simpa using .empty]⟩

theorem exists_box {N} : N ∈ H.germs.near → ∃ (U : ι → Set G) (r : ι → ℝ), (∀ k, U k ∈ 𝓝 1 ∧ 0 < r k) ∧ ∀ᶠ i in 𝒰, ∀ x : G × Pt (m + 1),
    {y : G × Pt (m + 1) | y.1 ∈ x.1 • U (H.index (out i)) ∧ Cells.apart x.2 y.2 ≤ r (H.index (out i))} ⊆ {y | (i, x, y) ∈ N}
  | ⟨U, r, p, h⟩ => ⟨U, (r · / 2), fun k => (p k).imp_right half_pos, h.mono fun _ h x y k =>
    h x y ⟨mem_smul_set_iff_inv_smul_mem.1 k.1, (dist_eq_norm' ..).trans_lt (k.2.trans_lt (half_lt_self (p _).2))⟩⟩

include H in
theorem exists_margin : ∃ μ > 0, ∀ᶠ i in 𝒰, Z.disc i ⊆ A.set μ := H.inside.imp fun μ h => ⟨h.1, h.2.mp <|
  Z.fine (p := fun o N => (Z.outline o).area.centre ∈ A.set μ → (Z.outline o).disc N.depth ⊆ A.set μ) fun o =>
    ((Z.outline o).tendsto_pw_rim_depth.eventually (Make.eventually_disc A μ)).mono fun _ h => .of_forall fun _ => .of_forall fun _ _ _ c _ i => h _ c _ (Outline.mem_disc.1 i)⟩

variable [F : Fence W]

include H in
theorem points_subset : points 𝒰 Z.disc (wallsOf W) ⊆ pts G 𝒰 A W := fun x ⟨⟨_, ⟨r, l, e⟩, b⟩, a⟩ => by
  obtain ⟨μ, p, sub⟩ := H.exists_margin
  have t := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have w : ∀ᶠ n : ℕ in atTop, ∀ w ∈ W, ∀ᶠ i in 𝒰, 1 / (n + 1) ≤ (x i).2.wall w.1 w.2 := W.eventually_all.2 fun w i =>
    let ⟨_, p, h⟩ := a ⟨w.1, w.2, fun e => by simpa [e] using F.norm_eq w i⟩ (.inl (mem_wallsOf.2 i))
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).eventually_le_const p).mono fun _ l => h.mono fun _ => l.trans
  obtain ⟨n, w, u, v⟩ := (w.and ((t.eventually_le_const p).and (t.eventually_le_const (sub_pos.2 l)))).exists
  refine ⟨_, interior_region n, ?_⟩
  filter_upwards [W.eventually_all.2 w, e, b, sub] with i w e b sub using ⟨⟨set_anti _ u (sub b), w⟩, by linarith⟩

theorem _root_.SteinbergForms.Filling.Stokes.Interior.tight {Y} (h : Interior A W Y) (Z : Levels C 𝒰 out) : Z.Tight (wallsOf W) fun i => {z ∈ Y | z.base ∈ Z.disc i} := fun _ k =>
  let ⟨n, l⟩ := h.eventually.exists
  ⟨⟨⟨{1}, by simp⟩, ⟨_, sub_lt_self _ (Nat.one_div_pos_of_nat (n := n)), k.mono fun _ k => (l k.1).2⟩, k.mono fun _ => And.right⟩, fun w i =>
    ⟨1 / (n + 1), by positivity, k.mono fun _ k => (l k.1).1.2 (w.side, w.form) (i.elim mem_wallsOf.1 fun ⟨_, e⟩ => F.subset (by simp [← e, coords, Wall.coord, Function.uncurry]))⟩⟩

omit F in
theorem exists_ball : x ∈ pts G 𝒰 A W → ∃ Y, Interior A W Y ∧ ∀ᶠ i in 𝒰, ∀ z, Cells.apart (x i).2 z ≤ H.radius (H.index (out i)) → z ∈ Y
  | ⟨_, h, k⟩ => (Make.exists_balls h (isCompact_singleton (x := 1)) (mild_const 0) one_pos).imp fun _ h => ⟨h.1, by
    filter_upwards [k, H.tendsto_radius.eventually h.2] with i k h z l using (h _ k 1 rfl z (by simpa)).1⟩

theorem acts_of_vanish : (Z.Vanish (wallsOf W) fun i => op (u i) • (Z.level i).frame D - op (v i) • (Z.level i).frame E) →
    H.germs.Acts (pts G 𝒰 A W) 1 (fun _ => D) (fun _ => E) u v
  | ⟨τ, T, h⟩ => ⟨_, H.near_mem fun k => ⟨univ_mem, H.radius_pos k⟩, τ, T, fun x k t _ p => by
    obtain ⟨Y, y, k⟩ := H.exists_ball k
    filter_upwards [k, h _ (y.tight Z) t] with i k h
    exact .of_rel ((Z.level i).low_iff.2 (Cells.Low.of_le (by simpa [smul_sub, mul_smul] using h) (subset_univ _)
      (show _ ⊆ {z ∈ Y | z.base ∈ Z.disc i} from fun z l => ⟨k z l.1, l.2⟩) le_rfl)) p.le⟩

theorem incl (l : D ≤ E) (d : D ∈ poles W) (e : E ∈ poles W) : ∃ v, Limited 𝒰 v ∧ H.germs.Acts (pts G 𝒰 A W) 1 (fun _ => D) (fun _ => E) 1 v :=
  ⟨_, Z.limited_co (1, 0) (fun i => ((Z.level i).sec (1, 0) D D).on_fn) (Z.deep_read _ _ D D E (sub_one_lt _)),
    H.acts_of_vanish (by simpa using Z.vanish_sec (1, 0) (1, 0) l (support_wallsOf.2 d) (support_wallsOf.2 e) D)⟩

include H in
theorem exists_low {Y} (y : Interior A W Y) (d : D ∈ poles W) : ∃ t, ∀ᶠ i in 𝒰, Cells.Low ((Z.level i).frame D) univ {z ∈ Y | z.base ∈ Z.disc i} t := by
  obtain ⟨c, h⟩ := (Outline.eventually_le ((mild_low d 0).slow y)).exists
  exact ⟨-c - 1, ((y.tight Z).subset Z.tendsto_quality).mono fun i s => (Level.Sec.le _).mono (subset_univ _)
    (fun z k => Outline.zone_anti (support_wallsOf.2 d) (s z k).1) fun z k => Leaf.negPower_anti <| by
      rw [(Z.plan i).rise_eq k.2, (Z.plan i).weight_gauss (log_ne_of_mem (Z.disc_subset i k.2) le_rfl), ordAt_eq_low]
      linarith [neg_le_of_abs_le (h z k.1), (Z.plan i).margin_lt_one]⟩

theorem acts_of_null (d : D ∈ poles W) (h : ∀ t, Limit.Null 𝒰 Z.copies t (u - v)) : H.germs.Acts (pts G 𝒰 A W) 1 (fun _ => D) (fun _ => D) u v :=
  have : Unbounded (𝒰 : Filter I) := ⟨_, Z.tendsto_quality⟩
  let ⟨τ, T, h⟩ := Limit.exists_trim h
  H.acts_of_vanish ⟨τ, T, fun Y y t => by
    obtain ⟨c, k⟩ := Limit.exists_bound (Y := Y) (f := fun _ z => Limit.ordAt z D) fun z k => ⟨_, (Z.tendsto_ordAt (y z k) (support_wallsOf.2 d)).eventually_le_const (lt_add_one _)⟩
    filter_upwards [k, h (t + c + 1), y.subset Z.tendsto_quality] with i k h s
    rw [← sub_smul, ← op_sub, smul_smul, ← op_mul]
    refine Limit.le_smul ((Level.Sec.le _).onto fun z k => Outline.zone_anti (support_wallsOf.2 d) (s z k).1) h fun z j => ?_
    rw [(Z.plan i).rise_eq (s z j).2, (Z.plan i).weight_gauss (log_ne_of_mem (Z.disc_subset i (s z j).2) le_rfl)]; linarith [k z j, (Z.plan i).margin_lt_one]⟩

theorem acts_rep (b : Stage.Back L) (d : D ∈ poles W) (e : E ∈ poles W) (lv : Limited 𝒰 v) (la : ∀ x ∈ pts G 𝒰 A W, Limited 𝒰 fun i => a i (x i)) :
    H.germs.Acts {x ∈ pts G 𝒰 A W | ∀ i, (x i).1 ∈ b.home} a (fun _ => D) (fun _ => E) 1 v →
      H.germs.Acts (pts G 𝒰 A W) (fun i x => a i (b.rep x)) (fun _ => D) (fun _ => E) 1 v
  | ⟨N, n, τ, T, h⟩ => by
    obtain ⟨U, r, p, box⟩ := H.exists_box n
    choose ρ near pos using fun k => ((Stage.Making.moves_near b.isCompact (p k).2).and (Ioc_mem_nhdsGT (H.radius_pos k))).exists
    refine ⟨_, H.near_mem fun k => ⟨inter_mem (p k).1 b.room_mem, (pos k).1⟩, τ, T, fun x k t ε q => ?_⟩
    obtain ⟨⟨Y, ⟨μ, pμ, y⟩, ball⟩, ⟨s, d₁⟩, s', d₂⟩ := And.intro (H.exists_ball k) (And.intro (la _ (rep_pts b k)).exists_le lv.exists_le)
    have big := (tendsto_natCast_atTop_atTop (R := ℝ)).comp Z.tendsto_quality
    filter_upwards [h _ ⟨rep_pts b k, fun _ => b.mem_baseRegion _⟩ t ε q, box, ball, d₁, d₂, big.eventually_ge_atTop (t - s), big.eventually_ge_atTop (t - s'),
      (Interior.tight ⟨μ, pμ, Make.inner_smul b.isCompact pμ.le y⟩ Z).subset Z.tendsto_quality] with i h box ball (d₁ : Deep _ _) (d₂ : Deep _ _) l₁ l₂ zone
    obtain ⟨c, o, dc, rc, h⟩ := h.mono (box _) le_rfl
    dsimp only [Function.comp] at l₁ l₂
    have sec {D} (d : D ∈ poles W) := ((Z.level i).sec (1, 0) D D).isSection.mono (Outline.zone_anti (support_wallsOf.2 d)) le_rfl
    replace sec := ((sec d).smul (θ' := t) (deep_iff_nnnorm_le_power.1 (dc.mul (d₁.mul (Deep.one.mul (T.deep i) le_rfl) le_rfl)))).sub
      ((sec e).smul (deep_iff_nnnorm_le_power.1 (dc.mul (d₂.mul (T.deep i) le_rfl))))
    replace h := ((Z.level i).low_iff (p := (Cells.apart _ · ≤ _))).1 h
    refine ⟨c, o, dc, rc, ((Z.level i).low_iff (U := (x i).1 • (U (H.index (out i)) ∩ b.room)) (p := (Cells.apart _ · ≤ _))).2 (sub_sub_cancel (L.act (b.elem (x i).1)⁻¹ _) (_ - _) ▸ Setting.Fun.IsBoundedByPow.sub
      (Cells.Low.of_le (h.act _) (by simp [Stage.Back.rep, mul_smul]) (fun z j => ?_) le_rfl) (Cells.Low.of_le (sec.invariant _) ?_ (fun z j => ?_) le_rfl))⟩ <;>
      simp only [map_inv, mem_inter_iff, mem_inv_smul_set_iff, ← smul_set_subset_iff_subset_inv_smul_set, smul_smul]
    · exact ⟨near _ _ (b.mem_moves _) _ _ j.1, (Limit.base_move ..).symm ▸ j.2⟩
    · exact (smul_set_subset_mul (b.mem_baseRegion _)).trans ((mul_subset_mul_left inter_subset_right).trans b.window)
    have k (γ g) := (zone _ ⟨smul_mem_smul (a := γ) g (ball z (j.1.trans (pos _).2)), (Limit.base_move ..).symm ▸ j.2⟩).1
    exact ⟨by simpa using k 1 b.one_mem, k _ (b.mem_moves _)⟩

theorem acts_null (d : D ∈ poles W) (o : ∀ i x, (a i x).On (C.room 4)ᶜ) (h : ∀ x ∈ pts G 𝒰 A W, (fun i => a i (x i)) ∈ Limit.null K 𝒰) :
    H.germs.Acts (pts G 𝒰 A W) a (fun _ => D) (fun _ => E) 1 0 :=
  ⟨_, H.near_mem fun k => ⟨univ_mem, H.radius_pos k⟩, 1, .one, fun x k t ε p => by
    obtain ⟨Y, y, ball⟩ := H.exists_ball k
    obtain ⟨s, low⟩ := H.exists_low y d
    filter_upwards [ball, low, h x k (t - s) ε p] with i ball low h
    obtain ⟨e, oe, pe, r, h⟩ := h.exists_left_off (C.countable 4) (o ..)
    refine ⟨1 - e, .sub .one oe, pe.compl.deep, by simpa using r, ((Z.level i).low_iff (U := (x i).1 • univ) (p := (Cells.apart (x i).2 · ≤ H.radius (H.index (out i))))).2 ?_⟩
    simpa using! (low.mul_deep h).of_le (t := t) (subset_univ univ) (show {z | _ ∧ _} ⊆ _ from fun z l => ⟨ball z l.1, l.2⟩)⟩

end Under
end SteinbergForms.Filling.Stokes
