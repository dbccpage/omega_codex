import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.Translates
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.FrameMultiple
import Gln.GaussianModel.SteinbergForms.FilledFibre.DiscFractions.Main
import Gln.GaussianModel.SteinbergForms.FilledFibre.Irreducible.FractionLengths

noncomputable section
namespace SteinbergForms.Filling.Limit
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField Filter Topology MeasureTheory MulOpposite Set Stage
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep power)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt)
open Divisor (Ample)
open scoped MatrixGroups Pointwise
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L L' : Setting K (m + 1) Γ G} {C : Common L} {P : Outline} {D E : Divisor (m + 1)} {W W' : Finset (Wall (m + 1))}

theorem ample_add (a : Ample D) (b : Ample E) : Ample (D + E) := fun k => by simpa using add_pos (a k) (b k)

variable (m P) in
class Outline.Slight : Prop where
  out : 4 * (m + 1) * P.slack ≤ 1

variable (P) in
abbrev Outline.spec [h : P.Slight m] (W : Finset (Wall (m + 1))) : Spec m P :=
  ⟨W, ⌈P.slack⁻¹⌉₊, 4 * P.slack, 4 * (m + 1) * P.slack, le_rfl, by nlinarith [P.slack_pos], by nlinarith [P.slack_pos], h.1⟩

variable (m G) in
structure SourceTranslation where
  (inner outer : Finset (Wall (m + 1)))
  source : Divisor (m + 1)
  elem : G × SL(m + 1, ℚ_[ℓ])
  ample : Ample source
  covers : Covers elem.2 inner outer
  covers_inv : Covers elem.2⁻¹ outer inner
  subset : source.support ⊆ inner
  subset_map : (source.mapDomain (elem.2 • ·)).support ⊆ outer

namespace Level
variable (N : Level C P) (b : Back L) (v : Norm m) {A : Finset (SourceTranslation m G)} {p : Set G × ℝ} {a : G × Pt (m + 1) → Bop K}

def set (W : Finset (Wall (m + 1))) : Set (Pt (m + 1)) := {z ∈ P.zone W ⌈P.slack⁻¹⌉₊ | z.base ∈ P.disc N.depth}

def integral (D : Divisor (m + 1)) : L.Fun := op (power K P.slack).1 • (N.sec v D D).fn

theorem sharp (w : D.support ⊆ W) : P.Sharp v N.depth N.quality W D 0 N.cut (N.integral v D) :=
  ⟨by rw [integral, map_smul, Sec.cut], ((Sec.isSection _).smul (deep_iff_nnnorm_le_power.1 ((Deep.power _).mono (by simp [P.slack_pos.le])))).mono (P.zone_anti w) le_rfl,
    le_smul ((Sec.le _).mono (by simp) (P.zone_anti w) fun _ _ => le_rfl) (.power _) fun _ _ => by linarith⟩

theorem on_integral : (N.integral v D).On (C.room 4) := ((Sec.on_fn _).mono ((C.room.mono (by simp)).trans subset_union_left)).smul (by simp)
theorem off_cut : N.cut.On L.sitesᶜ := N.exists_cut.choose_spec.2.1.mono (sdiff_subset_compl ..)
theorem on_cut : N.cut.On (C.room 2) := N.exists_cut.choose_spec.2.1.mono (sdiff_subset.trans (C.room.mono one_le_two))

theorem exists_rig (r : N.Ready v E) {Y : L'.Listing (P.vertex v) {P.frameCircle N.depth}} (f : Y.J ≃ (N.list v).J) (s : L'.sites = L.sites)
    (u : Y.unit = (N.list v).unit) (h : ∀ j, Y.share (Y.leaves j) = N.share v (f j)) :
    ∃ R : Rig P Y (C.room 4) N.cut E, R.sites = C.room 2 ∧ R.block = (N.jets v E).block ∘ f := by
  obtain ⟨a, b, e⟩ := N.exists_cut.choose_spec
  have o := (N.jets v E).blocks
  have rim (j) : Y.rim j = P.frameCircle N.depth := Finset.mem_singleton.1 (Y.node j).1.2
  have k (j) : ((N.jets v E).block (f j)).rank = Y.unit * N.cut.rank * Y.share (Y.leaves j) * (Y.rim j).volume m (P.thick E) := by
    have := N.copies_pos; have := C.unit_pos
    rw [mul_assoc, h, rim, ← (N.jets v E).rank _ r, u, N.unit_eq, cut, e]; field_simp
  exact ⟨⟨_, C.room.mono (by simp), _, fun j => (Y.nonempty_jet (d := P.thick E) (fun k => mul_pos (add_pos one_pos P.slack_pos) (Outline.thick_pos r.1 k)) j 1
    (Y.measurable j) (Y.leaves_subset j) (C.countable 1) (s ▸ C.sites_subset 1) (C.room.mono one_le_two) (C.infinite 1) a (o.proj _) (by rw [s]; exact b) (o.on _) (k j)
      (by rw [u, N.unit_eq, rim, h]; exact r.2.2 _)).some,
    ⟨⟨fun _ => o.proj _, o.mul.comp_of_injective f.injective⟩, fun _ => (o.on _).mono (C.room.mono (by simp))⟩, k⟩, rfl, rfl⟩

def Inside (W : Finset (Wall (m + 1))) : Prop := b.moves • ⋃ j, (N.list v).piece j ⊆ N.set W

structure Product (r : SourceTranslation m G) (p : Set G × ℝ) (E : Divisor (m + 1)) (a : G × Pt (m + 1) → Bop K) (S : L.Fun) (y : Bop K) : Prop where
  sharp : P.Sharp (r.elem.2 * v.1, v.2) N.depth N.quality r.outer ((r.source + E).mapDomain (r.elem.2 • ·)) (-4) N.cut S
  deep : Deep 0 y
  rank : (1 - y).rank ≤ 2 * (4 * (m + 1) * P.slack) * (N.all v (r.source + E)).rank
  low (x) : x.2 ∈ N.set r.inner → ∃ c : Bop K, c.On (C.room 4)ᶜ ∧ Deep 0 c ∧ (1 - c).rank ≤ 3 * (4 * (m + 1) * P.slack) ∧
    Cells.Low (op (c * (a x * y)) • N.integral (r.elem.2 * v.1, v.2) (r.source.mapDomain (r.elem.2 • ·)) - L.left c S) ((· * r.elem.1) ⁻¹' (x.1 • p.1))
      ((·.translate r.elem.2.1) ⁻¹' {z | Cells.apart x.2 z ≤ p.2 ∧ z.base ∈ P.disc N.depth}) P.slack⁻¹

structure Works (A : Finset (SourceTranslation m G)) (p : Set G × ℝ) (W : Finset (Wall (m + 1))) (E : Divisor (m + 1)) (a : G × Pt (m + 1) → Bop K) : Prop where
  ample : a = 0 ∨ Ample E
  deep (x) : x.2 ∈ N.set W → Deep (-(5 * P.slack) - P.weight v x.2 E) (a x)
  near (x y γ) : x.2 ∈ N.set W → y.2 ∈ N.set W → (L.toG γ * x.1)⁻¹ * y.1 ∈ p.1 → Cells.apart y.2 (L.toSL γ • x.2) ≤ p.2 →
    Bop.Small P.slack⁻¹ (4 * (4 * (m + 1) * P.slack)) (a y - a x)
  acts : ∀ r ∈ A, Ample E → W ⊆ r.inner → N.Ready v (r.source + E) → N.Inside b v r.inner → ∃ S y, N.Product v r p E a S y
  psh [P.Slight m] : (P.spec ∅).Psh b v N.depth W E a

namespace Works
variable {N b v}

protected theorem zero : N.Works b v A p W E 0 := by
  have := P.slack_pos
  exact ⟨.inl rfl, fun _ _ => .zero, by intros; simpa using Deep.zero.small (by positivity), fun r _ _ _ _ _ => ⟨0, 1, ⟨map_zero _, .zero, .zero⟩, .one,
    by have := (N.all v (r.source + E)).rank_nonneg; rw [sub_self, Bop.rank_zero]; positivity,
    fun _ _ => ⟨1, .one, .one, by rw [sub_self, Bop.rank_zero]; positivity, by simpa using .zero⟩⟩, Spec.Psh.zero⟩

theorem mono (h : N.Works b v A p W E a) (l : W ⊆ W') : N.Works b v A p W' E a :=
  have k : N.set W' ⊆ N.set W := fun _ => And.imp_left (P.zone_anti l ·)
  ⟨h.1, fun x i => h.2 x (k i), fun x y γ i j => h.3 x y γ (k i) (k j), fun r i a w => h.4 r i a (l.trans w), h.psh.mono l⟩

protected theorem perm {g : Equiv.Perm Site} (h : N.Works b v A p W E a) (f : ∀ s ∈ C.room 4, g s = s) : N.Works b v A p W E (g • a) := by
  refine ⟨h.1.imp_left (by simp [·]), fun x i => (h.2 x i).perm g, fun x y γ i j k l => ((h.3 x y γ i j k l).perm g).of_eq (smul_sub ..), 
    fun r i j k l n => ?_, h.psh.perm g⟩
  obtain ⟨S, y, s, d, k, h⟩ := h.4 r i j k l n
  have F (s) (m : s ∈ L.sites) := f s (C.sites_subset 4 m)
  refine ⟨(L.copy g F).map S, g • y, ⟨?_, (Setting.isSection_copy F).2 s.2, (Setting.le_copy F).2 s.3⟩, d.perm g,
    by rwa [← Bop.rank_perm g, smul_sub, smul_one] at k, fun x i => ?_⟩
  · simpa only [s.1, (N.on_cut.mono (C.room.mono (by simp : 2 ≤ 4))).fixed f] using ((L.copy g F).left S N.off_cut).symm
  obtain ⟨c, o, d, k, h⟩ := h x i
  exact ⟨g • c, by simpa [image_compl_eq g.bijective, Site.image_of_fix f] using o.perm g, d.perm g, by rwa [← Bop.rank_perm g, smul_sub, smul_one] at k, by
    simpa only [map_sub, (L.copy g F).smul, (N.on_integral _).copy_eq F f, (L.copy g F).left _ (o.mono (compl_subset_compl.2 (C.sites_subset 4))), smul_mul',
      Pi.smul_apply] using (Setting.le_copy F).2 h⟩

end Works

theorem _root_.SteinbergForms.Filling.Limit.Outline.Sharp.lower {v q Q Q' t e} {φ : L.Fun} (h : P.Sharp v q Q W D t e φ) (w : W ⊆ W') (l : Q' ≤ Q) :
    P.Sharp v q Q' W' D t e φ :=
  have k : P.zone W' Q' ⊆ P.zone W Q := fun _ i => P.zone_anti w ⟨⟨i.1.1, fun u k => le_trans (by gcongr) (i.1.2 u k)⟩, i.2.trans (by gcongr)⟩
  ⟨h.1, h.2.mono k (by simpa), h.3.mono (by simp) k fun _ _ => le_rfl⟩

variable [P.Slight m]

def IsFrac (d : Design G) (W : Finset (Wall (m + 1))) (E : Divisor (m + 1)) (a : G × Pt (m + 1) → Bop K) : Prop :=
  ∃ (Z : _) (t : DiscFractionData b (P.spec ∅) d N.depth N.quality (C.room 4) Z N.cut) (φ : L.Fun) (u : Bop K),
    P.Sharp v N.depth N.quality W E 0 N.cut φ ∧ φ.On (C.room 4) ∧ u.On (C.room 4)ᶜ ∧ Deep 0 u ∧ (t.fractionData.frac u · φ) = a

variable (C P)

theorem eventually_product (r : SourceTranslation m G) (w : E.support ⊆ W) (a : Ample E) (l : W ⊆ r.inner) : ∀ᶠ d in (P.spec W).designs G, Eventually C P fun N =>
    ∀ a, N.IsFrac b v d W E a → N.Ready v (r.source + E) → N.Inside b v r.inner → ∃ S y, N.Product v r (d.leaves, d.modulus) E a S y := by
  have e := L.transport 1 r.elem.1⁻¹ r.elem.2⁻¹
  have s := e.sites_eq.trans (image_id _)
  refine ((P.spec r.inner).eventually_acts b v C.two e.toG_eq e.toSL_eq (w.trans l) le_rfl r.subset (ample_add r.ample a) P.slack⁻¹).mono fun d h => h.mono fun q h => ?_
  filter_upwards [(tendsto_eval_pi _ v).eventually (eventually_move (b.shift e) e.toG_eq e.toSL_eq (L.unit_translate ..) h)] with X ⟨Y, f, h, u, k⟩
  obtain ⟨Q₀, h⟩ := (eventually_imp_distrib_left.2 h).exists
  filter_upwards [eventually_ge_atTop Q₀, P.eventually_sharp (L := L) r.covers_inv r.subset_map Q₀] with Q big S x y
  rintro _ ⟨Z, t, φ, u', n, o, p, i, rfl⟩ ready inside
  let N : Level C P := ⟨q, X, Q, x, y⟩
  obtain ⟨R, T, B⟩ := N.exists_rig v ready f s u (k · |>.2.2)
  obtain ⟨Q', S'⟩ := (P.eventually_sharp (L' := L) (D := r.source + E) r.covers (by classical exact Finsupp.support_add.trans (Finset.union_subset r.subset (w.trans l))) Q).exists
  replace S := S (shifted e _) N.off_cut (N.sharp (r.elem.2 * v.1, v.2) r.subset_map)
  simp only [inv_mul_cancel_left, ← Finsupp.mapDomain_comp, Function.comp_def, inv_smul_smul, ← Function.id_def, Finsupp.mapDomain_id] at S
  obtain ⟨ψ, y, n, j, c, h⟩ := h (fun j => (k j).2.1 ▸ smul_set_subset_iff.2 fun z i => (inside (smul_mem_smul ((b.shift e).mem_moves _) (mem_iUnion.2 ⟨_, i⟩))).1)
    (t.restrict (Finset.empty_subset r.inner) big) R (T ▸ s.trans_subset (C.sites_subset 2)) (T ▸ (C.infinite 2).mono (sdiff_subset_sdiff_left (C.room.mono (by simp))))
    (T ▸ N.on_cut) (n.lower l big) o S (by simpa using e.on_iff.2 (N.on_integral _)) p i Q'
  obtain ⟨ψ, rfl⟩ := e.map.surjective ψ
  refine ⟨ψ, y, S' (shifted_symm e ψ) (s.symm ▸ N.off_cut) n, j, by rwa [B, Function.comp_def, f.sum_comp] at c, fun x k => ?_⟩
  obtain ⟨c, o, i, j, h⟩ := h x k.1 k.2
  refine ⟨c, o, i, j, (shifted_symm e _).le (w := fun _ => _) ?_⟩
  rwa [map_sub, e.smul, e.left _ (o.mono (compl_subset_compl.2 (C.sites_subset 4))), one_smul, one_smul, ← t.frac_restrict (Finset.empty_subset _) big k.1]

theorem eventually_works (A : Finset (SourceTranslation m G)) (w : E.support ⊆ W) : ∀ᶠ d in (P.spec W).designs G, Eventually C P fun N =>
    ∀ a, N.IsFrac b v d W E a → Ample E → N.Works b v A (d.leaves, d.modulus) W E a := by
  filter_upwards [(P.spec W).eventually_deep b v w, (P.spec W).eventually_near b w (max (P.exists_weight v E).choose 0) P.slack⁻¹,
    eventually_all.2 fun r : {r : A // Ample E ∧ W ⊆ r.1.inner} => eventually_product C P b v r w r.2.1 r.2.2,
    (P.spec ∅).eventually_psh (b := b) (v := v) C.two (Finset.empty_subset W) w] with d x y z psh
  filter_upwards [eventually_all.2 z, psh] with q z psh
  filter_upwards [eventually_all.2 z] with X z
  filter_upwards [x, y q, eventually_all.2 z, psh] with Q x y z psh α β a h p
  obtain ⟨Z, t, φ, u, n, o, -, i, rfl⟩ := id h
  have e {x} := t.frac_restrict (x := x) (Finset.empty_subset W) le_rfl
  refine ⟨.inr p, fun s k => (congrArg (Deep (-(5 * P.slack) - P.weight v s.2 E)) (e k.1 u φ)).mp ((x _ n.le i s).mono (by linarith)),
    fun r s γ j k => ?_, fun r k p l => z ⟨⟨r, k⟩, p, l⟩ α β _ h, psh t n i⟩
  rw [← e j.1, ← e k.1]
  exact y _ ⟨n.1, n.2.mono le_rfl (by simp), n.3.mono (by simp) le_rfl fun z k => Leaf.negPower_le_negPower.2 (by
    linarith [(le_of_abs_le ((P.exists_weight v E).choose_spec z (P.base_mem k))).trans (le_max_left _ 0)])⟩
    (o.mono (t.fractionData.fractionConstruction.disjoint.subset_compl_right.trans subset_union_left)) i r s γ j k

end Level
end SteinbergForms.Filling.Limit
