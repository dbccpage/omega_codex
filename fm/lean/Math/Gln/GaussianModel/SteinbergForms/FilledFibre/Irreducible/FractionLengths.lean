import Gln.GaussianModel.SteinbergForms.FilledFibre.Irreducible.JetLengths
import Gln.GaussianModel.SteinbergForms.FilledFibre.DiscFractions.Basic

noncomputable section
namespace SteinbergForms.Filling.Limit
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField Filter Topology MeasureTheory MulOpposite Set Stage
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep IsProj)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt)
open SteinbergForms.Leaf.Potential (fine fine_iff)
open Cells (apart)
open Chow (HasFlatMinorants analyticOn)
open scoped Pointwise NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {P : Outline} {E : Divisor (m + 1)} {W W' : Finset (Wall (m + 1))}

theorem fine_smul {B : Set (Pt (m + 1))} {C : Set SL(m + 1, ℚ_[ℓ])} {p : Set (Pt (m + 1)) → Prop} (b : Leaf.Bounded B) (c : IsCompact C) (h : ∀ᶠ V in fine (C • B), p V) :
    ∀ᶠ V in fine B, ∀ γ ∈ C, p (γ • V) :=
  let ⟨_, n, h⟩ := fine_iff.1 h
  fine_iff.2 ⟨_, Leaf.Potential.close_smul b c n, fun _ x _ k γ m => h _ (smul_mem_smul m x) _ (forall_mem_image.2 fun z i => k z i γ m)⟩

theorem len_shift {a : Bop K} {t r δ : ℝ} (h : a.rank ≤ r) (p : 0 ≤ δ) : a.len (t + δ) ≤ a.len t + δ * r := by
  have := (a.len_sub_len_mem (le_add_of_nonneg_right (a := t) p)).2; grw [add_sub_cancel_left, a.count_le_rank, h] at this; linarith

theorem _root_.SteinbergForms.Filling.Stage.FractionConstructionData.len_frac {X : Type} {S Z g} {J t : X → Bop K} {μ δ ε B θ} (κ : FractionConstructionData S Z g J t μ δ ε) {a u : Bop K} {x} (j : J x * a = a)
    (d : Deep (-B) a) (i : Deep 0 u) (l : 0 ≤ θ + B) : let b := κ.cut * a * g • (u * (κ.cut * κ.unit))
    (κ.frac u x a).len θ ≤ κ.size * b.len (θ + δ) ∧ κ.size * b.len θ ≤ (κ.frac u x a).len θ + (θ + B + δ) * ε := by
  have c : g • κ.cut = κ.cut := κ.on_cut.fixed fun s m => κ.fix s (κ.disjoint.notMem_of_mem_right m.1) fun h => m.2 (κ.invol s ▸ κ.mem _ h)
  have f : κ.frac u x a = κ.small.form κ.copies x (κ.cut * g • a * (u * (κ.cut * κ.unit))) := by
    simp only [FractionConstructionData.frac_apply, Trivial.form_apply, Bop.Copies.blow_apply, mul_assoc (κ.copies.v _), mul_assoc (κ.small.inv x), mul_assoc (κ.cut * g • a), mul_assoc u, κ.copies.mul_w]
  have p (a : Bop K) : ((Bop.power K B).1 * a).len (θ + B) = a.len θ :=
    ((Deep.power B).len_mul_left _).antisymm (by simpa using (Deep.power_inv B).len_mul_left ((Bop.power K B).1 * a) (θ := θ) (t := θ + B))
  intro b; rw [← b.len_perm g, ← b.len_perm g θ, f, smul_mul', κ.copy_copy, smul_mul', c]
  have := κ.small.le_len_form κ.copies (x := x) (a := (Bop.power K B).1 * (κ.cut * g • a * (u * (κ.cut * κ.unit))))
    (by rw [← ((Bop.on_power ∅ B).central _).left_comm, ← mul_assoc (κ.cut * _), κ.cut_mul (κ.off (κ.on_jets x)), j])
    (by rw [mul_assoc, mul_assoc (κ.cut * _), mul_assoc u, κ.small.proj.idem])
    ((Deep.power B).mul ((κ.proj_cut.deep.mul (d.perm g) le_rfl).mul (i.mul κ.small.proj.deep le_rfl) le_rfl)) l
  rw [← κ.small.mul_form κ.on_copies _ (Bop.on_power ..), p, p] at this
  exact ⟨κ.small.len_form_le .., by linear_combination this + (θ + B + δ) * ε * (κ.size_mul + κ.size * κ.rank_cut)⟩

variable (m) in
def box (k : ℕ) : Set (Pt (m + 1)) := {z | ‖z.entry‖ ≤ 1 - 1 / (k + 1) ∧ 1 / (k + 1) ≤ ‖Leaf.Roots.log z.base‖}
theorem bounded_box (k) : Leaf.Bounded (box m k) := ⟨_, sub_lt_self _ Nat.one_div_pos_of_nat, _, Nat.one_div_pos_of_nat, fun _ => id⟩
def boxAtlas (b : Back L) (k : ℕ) : Set (Set (Pt (m + 1))) := (Chow.exists_plain ((bounded_box k).compact_smul b.isCompact) 1).choose

namespace Outline
variable (P) (b : Back L) (n : ℕ)
def atlas : Set (Set (Pt (m + 1))) := (Chow.exists_plain ((P.inner ∅ n).1.compact_smul b.isCompact) 1).choose ∪ ⋃ k ≤ n, boxAtlas b k
theorem atlas_spec : (P.atlas b n).Finite ∧ ∀ U ∈ P.atlas b n, Chow.Plain U ∧ Chow.OnChart U 1 :=
  have h {B : Set (Pt (m + 1))} (k : Leaf.Bounded B) := (Chow.exists_plain (k.compact_smul b.isCompact) 1).choose_spec
  ⟨(h (P.inner ∅ n).1).1.union ((finite_le_nat n).biUnion fun k _ => (h (bounded_box k)).1),
    fun U => Or.rec ((h (P.inner ∅ n).1).2.1 U) fun m => let ⟨k, _, m⟩ := mem_iUnion₂.1 m; (h (bounded_box k)).2.1 U m⟩
def charts : Set (Set (Pt (m + 1))) := {V | ∀ γ ∈ b.moves, ∃ U ∈ P.atlas b n, γ • V ⊆ U}
theorem charts_mem : P.charts b n ∈ fine (P.zone ∅ n) := fine_smul (p := fun V => ∃ U ∈ P.atlas b n, V ⊆ U) (P.inner ∅ n).1 b.isCompact <|
  (Chow.exists_plain ((P.inner ∅ n).1.compact_smul b.isCompact) 1).choose_spec.2.2.mono fun _ => .imp fun _ => .imp .inl Leaf.Potential.subset_of_around
end Outline

namespace Spec
variable (s : Spec m P) (b : Back L) (v : Norm m)

open Chow Local.Lengths in
def Psh (q : ℕ) (W : Finset (Wall (m + 1))) (E : Divisor (m + 1)) (a : G × Pt (m + 1) → Bop K) : Prop := ∀ V ∈ P.charts b s.size, Leaf.Affinoid V →
  ∀ H ∈ Icc 1 P.slack⁻¹, (∀ z ∈ V, z ∈ P.zone W s.size ∧ z.base ∈ P.disc (q - 1) ∧ P.weight v z E ≤ H) →
    ∀ U ⊆ V, ∀ τ, HasFlatMinorants (analyticOn U) (weak (analyticOn U)) τ → (∀ z, |τ z| ≤ H) → ∀ g, ∃ ψ : U → ℝ,
      HasFlatMinorants (analyticOn U) (weak (analyticOn U)) ψ ∧ ∀ z, ψ z ≤ 12 * H ∧ (z.1.base ∈ P.disc q → |(a (g, z)).len (τ z) - ψ z| ≤ 6 * H * s.err)

section
variable {s b v} {q : ℕ} {a : G × Pt (m + 1) → Bop K}
theorem Psh.zero : s.Psh b v q W E 0 := fun _ _ _ H ⟨_, _⟩ _ _ _ _ _ _ _ =>
  ⟨_, .const 0, fun _ => ⟨by positivity, fun _ => by have := s.err_pos; simp [Deep.zero.len]; positivity⟩⟩
theorem Psh.mono (h : s.Psh b v q W E a) (l : W ⊆ W') : s.Psh b v q W' E a := fun V c a H m k => h V c a H m fun z m => (k z m).imp_left (P.zone_anti l ·)
theorem Psh.perm (h : s.Psh b v q W E a) (g : Equiv.Perm Site) : s.Psh b v q W E (g • a) := by simpa only [Psh, Pi.smul_apply, Bop.len_perm] using h
end

theorem exists_room (W : Finset (Wall (m + 1))) {U} (h : Chow.Plain U) : ∃ Ω, Leaf.Affinoid Ω ∧ P.area.Inner 1 (fence W) Ω ∧
    ∀ᶠ r in 𝓝[>] 0, ∀ q, ∀ z ∈ P.zone W s.size, z.base ∈ P.disc q → ∀ γ : SL(m + 1, ℚ_[ℓ]), γ • z ∈ U → ∀ y, apart (γ • z) y ≤ r → y ∈ Ω := by
  obtain ⟨_, ⟨-, c, p, l⟩, ball⟩ := Making.exists_thick (A := P.area) (W := fence W) (show (3 / 2 : ℝ) < 2 by norm_num)
    ⟨h.affinoid.bounded.subset inter_subset_left, 1 / (s.size + 1), by positivity, inter_subset_right⟩
  obtain ⟨Ω, -, a, i, o⟩ := h.exists_zone P.area (fence W) (show (1 : ℝ) < 3 / 2 by norm_num) p
  use Ω, a.affinoid, o; filter_upwards [ball, Chow.exists_radius (Leaf.Potential.tight_mem h.affinoid)] with r a b q z m d γ u y k
  exact i ⟨(b _ _ k).2 u, l (a _ ⟨u, P.mem_set.2 (by rw [base_move]; exact (P.mem_set.1 d).trans (by simp)),
    ((P.area.steady ..).2 γ z (P.area.zone_mono zero_le_one le_rfl m.1)).2⟩ y k)⟩

theorem eventually_weight (A : Cells.CellParameters G) {S : Cells.Shape} (p : 0 < S.wide) : ∀ᶠ i in 𝓝[>] 0, ∀ D : Cells.Discs S, D.inner = i → D.outer = D.inner →
    D.rise = Real.logb ℓ (S.wide / D.inner) → D.order A ≤ 2 ∧ ∀ y : Pt (m + 1), (∀ z ∈ A.ball y S.wide, D.weight ((1 - A.err) * D.order A) y z ≤ Leaf.pw (-D.rise)) ∧
      ∀ z ∈ A.ball y (Leaf.pw (-A.loss / 2) * D.inner), D.weight (D.order A) y z ≤ Leaf.pw (-A.loss) := by
  have T := (Real.tendsto_logb_atTop Leaf.ell_gt).comp (tendsto_inv_nhdsGT_zero.const_mul_atTop p)
  filter_upwards [T.eventually_gt_atTop 0, (T.const_div_atTop A.depth).eventually_le_const A.err_mem.1]
  rintro _ pos le D rfl out rise
  simp only [Function.comp, ← div_eq_mul_inv] at pos le
  have q := div_pos A.depth_pos pos; have ⟨_, e⟩ := A.err_mem; have i := D.inner_pos
  have o : D.order A ≤ 2 ∧ (1 - A.err) * D.order A ≤ 1 := by rw [Cells.Discs.order, rise, same_add_div pos.ne']; constructor <;> nlinarith
  have w {y z : Pt (m + 1)} {t a c} (p : t ≤ 0) (h : ‖z.base - y.base‖ ≤ Leaf.pw t * D.inner) (l : a ≤ c) (o : 0 ≤ c) : D.weight a y z ≤ Leaf.pw (t * c) :=
    Leaf.negPower_rpow t c ▸ (NNReal.rpow_le_rpow_of_exponent_le le_sup_left l).trans (NNReal.rpow_le_rpow
      (max_le (Leaf.negPower_zero ▸ Leaf.negPower_anti p) (NNReal.coe_le_coe.1 (by simpa [out, i.le, div_le_iff₀ i] using h))) o)
  exact ⟨o.1, fun y => ⟨fun z h => mul_one (-D.rise) ▸ w (neg_nonpos.2 D.rise_nonneg)
    (by rw [coe_power₂, neg_neg, rise, Real.rpow_logb Leaf.ell_gt_zero Leaf.ell_gt.ne' (div_pos p i), div_mul_cancel₀ _ i.ne']; exact h.2) o.2 zero_le_one,
    fun z h => by simpa using w (by linarith [A.loss_pos]) h.2 o.1 zero_le_two⟩⟩

theorem rise_near {q} {y z : Pt (m + 1)} {r} (a : P.rise q y ≤ r) (b : ‖z.base - y.base‖₊ ≤ Leaf.pw ((P.frameCircle q).depth - r)) : P.rise q z ≤ r := by
  rw [← sub_le_sub_iff_left ((P.frameCircle q).depth : ℝ), ← Leaf.negPower_le_negPower, ← P.size_eq, Leaf.Rim.size, max_le_iff] at a ⊢
  exact a.imp_left fun a => by simpa using Leaf.nn_add_le b a

set_option maxHeartbeats 1000000 in
theorem eventually_psh (two : 2 ≤ m) (l : s.walls ⊆ W) (w : E.support ⊆ W) : ∀ᶠ d in s.designs G, ∀ᶠ q in atTop, ∀ᶠ Q in atTop,
    ∀ {T Z e} (t : DiscFractionData b s d q Q T Z e) {φ : L.Fun} {u}, P.Sharp v q Q W E 0 e φ → Deep 0 u → s.Psh b v q W E (t.fractionData.frac u · φ) := by
  obtain ⟨fin, plain⟩ := P.atlas_spec b s.size
  choose! Ω aff inner room using fun U m => s.exists_room W (plain U m).1
  obtain ⟨Q₀, zone⟩ := (fin.eventually_all.2 fun U m => P.eventually_zone (inner U m)).exists
  obtain ⟨B, bd, sB⟩ := ((Outline.eventually_le (P.slow_weight v w Q₀)).and (eventually_ge_atTop P.slack⁻¹)).exists
  obtain ⟨_, slow⟩ := eventually_ball { s with walls := W } b (P.slow_weight v w) (fun z o γ => P.weight_move v o γ E) one_pos
  have e0 := s.err_pos; have l0 := s.loss_pos; have le := s.loss_le; have e1 := s.err_le
  have lo : s.loss * s.err ≤ s.err := mul_le_of_le_one_left e0.le (le.trans e1)
  filter_upwards [s.eventually_depth (4 * B + 13), s.of_radius (slow.and (fin.eventually_all.2 room)),
    s.eventually_designs (p := fun A S _ _ => A.loss = s.loss * s.err / 100 ∧ A.err = s.err / (100 * (m + 1)) ∧ Cells.Fits A S (⋃₀ P.atlas b s.size) ∅ ∧
      (∀ D : Cells.Discs S, D.order A ≤ 2 → ∀ Z, L.sites ⊆ Z → (Z \ L.sites).Infinite → Nonempty (Cells.CellJets L A D Z (⋃₀ P.atlas b s.size))) ∧
      ∀ V ∈ P.atlas b s.size, ∀ D : Cells.Discs S, D.outer = D.inner → ∀ R > D.inner, ∀ U ⊆ V, Leaf.Affinoid U → Irreducible.ThinPieces A D U R) <|
      .of_forall fun _ => mem_of_superset (Ioo_mem_nhdsGT one_pos) fun r o => ⟨_, univ_mem, fun A a b _ c _ => by
        have bd := Chow.bounded_sUnion fin fun U m => (plain U m).1.affinoid.bounded
        filter_upwards [Cells.eventually_fits A bd finite_empty, Cells.eventually_nonempty_twig L A (by omega) (c ▸ o.2) bd,
          fin.eventually_all.2 fun U m => Irreducible.eventually_thinPieces (plain U m).1 A] with S x y z
        exact .of_forall fun _ => .of_forall fun _ => ⟨b, a, x, y, z⟩⟩]
    with d deep ⟨slow, room⟩ ⟨loss, err, fits, twig, pieces⟩
  filter_upwards [P.tendsto_pw_rim_depth.eventually (eventually_weight (m := m) d.plan fits.wide_pos)] with q wt
  filter_upwards [fin.eventually_all.2 fun U m => P.eventually_zone (inner U m), tendsto_natCast_atTop_atTop.eventually_ge_atTop d.plan.depth]
    with Q big qual T Z e t φ u sharp int V chart affV H ⟨H1, H2⟩ hV V₀ VV τ hτ bτ g
  obtain ⟨order, wt⟩ := wt _ t.inner_eq t.outer_eq t.rise_eq
  generalize t.fractionData = M
  by_cases! ne : ∃ x ∈ V, x.base ∈ P.disc q; swap; · exact ⟨_, .const 0, fun z => ⟨by positivity, fun h => (ne z (VV z.2) h).elim⟩⟩
  obtain ⟨U, mem, sub⟩ := chart _ (b.mem_moves g)
  have sub' := sub.trans (subset_sUnion_of_mem mem)
  replace room (z) (i : z ∈ V) := room U mem _ z (hV z i).1 (hV z i).2.1 _ (sub (smul_mem_smul_set i))
  have dl := d.plan.loss_pos; have ri := t.discs.rise_nonneg
  have dep := mul_le_of_le_one_left d.plan.depth_pos.le d.plan.err_mem.2.le
  have rise {z y : Pt (m + 1)} {r} (i : z ∈ V) (o : 1 ≤ r) (h : ‖y.base - (L.toSL (b.elem g) • z).base‖ ≤ Leaf.pw (-r) * t.discs.inner) : P.rise q y ≤ r := by
    rw [t.inner_eq, ← NNReal.coe_mul, ← Leaf.pw_add, neg_add_eq_sub, base_move] at h; refine rise_near ?_ h
    rw [← sub_le_sub_iff_left ((P.frameCircle q).depth : ℝ), ← Leaf.negPower_le_negPower, ← P.size_eq]
    have := le_tsub_add (a := 1) (b := q); rify at this
    exact max_le ((P.mem_set.1 (hV z i).2.1).trans (Leaf.negPower_anti (by rw [P.depth_circle_eq_add]; linarith))) (Leaf.negPower_anti (by linarith))
  have up {a c : ℝ} (l : c ≤ a) : Leaf.pw a * t.discs.inner ≤ Leaf.pw c * t.discs.inner := mul_le_mul_of_nonneg_right (Leaf.negPower_anti l) t.discs.inner_pos.le
  have out : t.discs.outer ≤ Leaf.pw (-1) * t.discs.inner := by simpa [t.outer_eq] using @up 0 (-1)
  have off := M.fractionConstruction.off_cut.mono (compl_le_compl (M.subset.1.trans M.subset.2))
  obtain ⟨y, dy, ey⟩ : ∃ y, Deep 0 y ∧ t.swap • (u * (M.fractionConstruction.cut * M.fractionConstruction.unit)) = y := ⟨_, (int.mul M.fractionConstruction.small.proj.deep).perm _, rfl⟩
  obtain ⟨χ, eχ⟩ : ∃ χ, χ = op y • L.left M.fractionConstruction.cut φ := ⟨_, rfl⟩
  have low₀ {Y t} (h : ∀ z ∈ Y, z ∈ Ω U ∧ P.weight v z E + P.rise q z ≤ t) : Cells.Low φ univ Y (-t) :=
    sharp.le.mono le_top (fun z m => big U mem (h z m).1) fun z m => Leaf.negPower_anti (by linarith [(h z m).2])
  have low {Y t} (h) : Cells.Low χ univ Y (-t) := eχ ▸ (((@low₀ Y t h).left off).mono le_top le_rfl
    fun _ _ => mul_le_of_le_one_left' (Bop.deep_zero_iff.1 M.fractionConstruction.proj_cut.deep)).integral (Bop.deep_zero_iff.1 dy)
  replace bd (z) (m : z ∈ Ω U) := le_of_abs_le (bd z (zone U mem m))
  have cT := M.fractionConstruction.left
  obtain ⟨F, cF, iF, dF'⟩ := Stage.exists_room (cT.union M.fractionConstruction.right)
  have dF := dF'.mono_left subset_union_left
  obtain ⟨tw⟩ := twig _ order (L.sites ∪ F) le_sup_left (iF.mono (subset_sdiff.2 ⟨le_sup_right, dF.symm.mono_right (M.subset.1.trans M.subset.2)⟩))
  obtain ⟨ψ, psh, hψ⟩ := Irreducible.exists_psh (φ := χ) (B := B + 1) (Ω' := Ω U ∩ {z | P.rise q z ≤ 1})
    (hτ.smul (L.toSL (b.elem g))⁻¹ fun _ => mem_smul_set_iff_inv_smul_mem.1) (L.toG (b.elem g) * g) fits (smul_set_mono VV) sub'
    (pieces U mem _ t.outer_eq (Leaf.pw (-d.plan.loss / 2) * t.discs.inner) (lt_mul_of_one_lt_left t.discs.inner_pos (NNReal.one_lt_coe.2 (Leaf.negPower_zero ▸ Leaf.powNeg_lt_powNeg_iff.2 (by linarith))))
      _ sub (affV.smul _)) (aff U mem) (forall_mem_image.2 room)
    (forall_mem_image.2 fun z i y h => ⟨⟨room z i y h.1, rise i le_rfl (h.2.trans (up (by linarith)))⟩, (wt _).2 y h⟩) inter_subset_left
    (Leaf.Special.fixes (.inter (fun V a => ⟨{V ∩ Ω U}, by simp, by simpa using a.inter (aff U mem)⟩) (by
      convert (Leaf.vertical_dist (P.frameCircle q).centre (P.frameCircle q).depth).special (.pw ((P.frameCircle q).depth - 1)) using 3 with z
      rw [max_comm]; change _ ↔ (P.frameCircle q).size z.base ≤ _; rw [P.size_eq, Leaf.negPower_le_negPower, Rat.cast_sub, sub_le_sub_iff_left, Rat.cast_one])) ((aff U mem).1.subset inter_subset_left))
    (cT.union cF) ((M.subset.1.trans M.subset.2).trans le_sup_left)
    (eχ ▸ ((sharp.isSection.left (θ' := d.plan.depth) off (deep_iff_nnnorm_le_power.1 M.fractionConstruction.proj_cut.deep.mono)).smul (deep_iff_nnnorm_le_power.1 dy.mono)).near _ (big U mem) (aff U mem))
    (low fun z m => ⟨m.1, add_le_add (bd z m.1) m.2⟩) (forall_mem_image.2 fun z i =>
      ⟨(eχ ▸ ((sharp.isSection.left (θ' := d.plan.depth) off (deep_iff_nnnorm_le_power.1 M.fractionConstruction.proj_cut.deep.mono)).smul (θ' := -(B + 1) + d.plan.depth) (deep_iff_nnnorm_le_power.1 dy.mono)).near _ (big U mem)
        (aff U mem) : χ.Near _ _).mono (fun y h => room z i y h.1) fun _ _ => le_rfl,
      low fun y h => ⟨room z i y h.1, add_le_add (bd _ (room z i y h.1)) (rise i le_rfl (h.2.trans out))⟩,
      (low (t := B + (1 + t.discs.rise)) fun y h => ⟨room z i y h.1, add_le_add (bd _ (room z i y h.1)) (rise i (by simpa) (le_trans h.2 (le_of_eq_of_le
        (by rw [coe_power₂, neg_neg, t.rise_eq, Real.rpow_logb Leaf.ell_gt_zero Leaf.ell_gt.ne' (div_pos fits.wide_pos t.discs.inner_pos), div_mul_cancel₀ _ t.discs.inner_pos.ne'])
        (up (a := -t.discs.rise) (by simp)))))⟩ : Cells.Low χ univ (d.plan.ball _ d.shape.wide) _).of_le le_rfl le_rfl⟩) (by linarith) (fun _ => (bτ _).trans (by linarith)) (by linarith)
  refine ⟨_, (psh.smul (L.toSL (b.elem g)) fun _ => smul_mem_smul_set).const_mul M.fractionConstruction.size.cast_nonneg, fun ⟨z, i⟩ => ?_⟩
  specialize hψ ⟨_, smul_mem_smul_set i⟩; dsimp only at hψ ⊢; generalize ψ _ = p at hψ
  obtain ⟨τ1, τ2⟩ := abs_le.1 (bτ ⟨z, i⟩)
  simp only [inv_smul_smul] at hψ; generalize τ _ = τ at hψ τ1 τ2 ⊢; replace i := VV i
  have ball (y) (h : y ∈ d.plan.ball (L.toSL (b.elem g) • z) t.discs.outer) : y ∈ Ω U ∧ P.weight v y E + P.rise q y ≤ 3 * H :=
    ⟨room z i y h.1, by linarith [(slow _ z ⟨(hV z i).1, (hV z i).2.1⟩ _ (b.mem_moves g) y h.1).2, (hV z i).2.2, rise i le_rfl (h.2.trans out)]⟩
  have read {Z μ φ} (c : Cells.Cell L d.plan t.discs Z μ (b.rep (g, z))) (h : Cells.Low φ univ _ (-(3 * H))) :=
    c.deep_of_ball fits (sub' (smul_mem_smul_set i)) (h.of_le le_top le_rfl le_rfl)
  have μ0 := M.rank_pos
  have k0 : (0 : ℝ) < M.fractionConstruction.size := M.fractionConstruction.size.cast_nonneg.lt_of_ne' (left_ne_zero_of_mul_eq_one M.fractionConstruction.size_mul)
  have rank {Z μ} (c : Cells.Cell L d.plan t.discs Z μ (b.rep (g, z))) {a : Bop K} {r} (o : a.On Z) (l : a.rank ≤ r * M.rank) (x : M.fractionConstruction.cut.On Zᶜ) (y : e.On Zᶜ) :
      (a * c.read χ).rank ≤ r / M.fractionConstruction.size := by
    have := e.rank_nonneg; have := M.fractionConstruction.cut.rank_nonneg
    rw [eχ, ← sharp.cut, map_smul, c.read_left _ x, c.read_left _ y, op_smul_eq_mul, ← mul_assoc M.fractionConstruction.cut, ← mul_assoc a, ← mul_assoc a]
    grw [Bop.rank_mul_le_left, Bop.rank_mul_le_left, o.rank_mul (x.mul y) disjoint_compl_right, M.fractionConstruction.off_cut.rank_mul (M.cut.2.mono sdiff_subset) disjoint_compl_left, l, le_div_iff₀ k0]
    linear_combination r * M.fractionConstruction.size_mul
  have own : M.fractionConstruction.cut.On M.sitesᶜ ∧ e.On M.sitesᶜ := ⟨M.fractionConstruction.off_cut.mono (compl_le_compl M.subset.2), M.cut.2.mono fun _ => And.right⟩
  refine ⟨?_, fun disc => ?_⟩
  · obtain ⟨x, X⟩ := ne
    have fit (g) : (L.toG (b.elem g) * g) • d.plan.leaves.supp ⊆ L.window := smul_set_subset_iff.2 fun _ h => b.window (mul_mem_mul (b.mem_baseRegion _) (M.supp h))
    have cov : (b.rep (g, x)).2 ∈ ⋃₀ P.atlas b s.size := sub' (smul_mem_smul_set X.1)
    obtain ⟨c⟩ := Nonempty.intro (tw.cell ⟨b.rep (g, x), fit g, cov⟩)
    have R := Bop.rank_add_le (c.jets - c.core) c.core
    have μ := tw.rank_mem.1
    grw [sub_add_cancel, c.rank_jets, c.rank_margin, Irreducible.rank_core_le (M.cell (g, ⟨x, P.zone_anti l (hV x X.1).1, X.2⟩)) c fits cov (by linarith) (wt _).1,
      show 2 * (m + 1 : ℕ) * d.plan.err = s.err / 50 by rw [err]; push_cast; field_simp; ring, e1] at R
    obtain ⟨c⟩ := Nonempty.intro (tw.cell ⟨b.rep (g, z), fit g, sub' (smul_mem_smul_set i)⟩)
    rw [disjoint_union_left] at dF'
    have R := c.jets_read χ ▸ rank (r := 2) c c.on_jets (by rw [c.rank_jets]; linarith)
      (M.fractionConstruction.on_cut.mono (sdiff_subset.trans ((M.fractionConstruction.disjoint.mono_left (M.subset.1.trans M.subset.2)).union_left dF'.2.symm).subset_compl_left))
      (M.cut.2.mono fun _ h => not_or_intro (h.2 <| M.subset.1 ·) (dF.notMem_of_mem_left h.1))
    grw [(hψ _ _ c le_sup_left (union_subset_union_left _ (M.subset.1.trans M.subset.2))).2, (Bop.small_of_rank (θ := τ + 5 * d.plan.loss) R).len_le (read c (low ball)),
      mul_left_comm, mul_div_cancel₀ _ k0.ne']
    linarith
  have set : z ∈ s.set q := ⟨P.zone_anti l (hV z i).1, disc⟩
  obtain ⟨A₁, A₂⟩ := M.fractionConstruction.len_frac (θ := τ) (M.jets_read sharp.cut (g, ⟨z, set⟩)) (read _ (low₀ ball)) int (by linarith)
  rw [M.frac_eq (x := (g, z)) set]; dsimp only at A₁ A₂ ⊢
  generalize (M.fractionConstruction.frac u _ _).len τ = f at A₁ A₂
  generalize M.cell (g, ⟨z, set⟩) = c at A₁ A₂
  rw [ey, ← c.read_left _ own.1, ← op_smul_eq_mul y, ← map_smul, ← eχ] at A₁ A₂
  obtain ⟨B₁, B₂⟩ := hψ _ _ c M.subset.1 (M.subset.2.trans le_sup_left)
  have R := c.jets_read χ ▸ rank c c.on_jets (c.rank_jets.trans (one_mul _).symm).le own.1 own.2
  have dχ := read c (low ball)
  have C := Bop.len_le_add τ (c.read χ) (c.core * c.read χ)
  have S := (Bop.small_of_rank (θ := τ) (rank c (c.on_jets.sub c.on_core) (c.rank_margin.trans (mul_le_mul_of_nonneg_right M.err_le μ0.le)) own.1 own.2)).len_le
    (s := -(3 * H)) ((c.proj_jets.deep.sub c.proj_core.deep).mul dχ)
  rw [sub_mul c.jets, c.jets_read] at S
  grw [len_shift R l0.le, C, S, B₁] at A₁; grw [len_shift R (by positivity)] at B₂
  replace B₂ := mul_le_mul_of_nonneg_left B₂ k0.le
  simp only [mul_add (M.fractionConstruction.size : ℝ), mul_left_comm (M.fractionConstruction.size : ℝ), mul_div_cancel₀ _ k0.ne'] at A₁ B₂
  clear * - A₁ A₂ B₂ τ2 H1 e0 le lo loss
  rw [abs_le]; constructor <;> nlinarith

end Spec
end SteinbergForms.Filling.Limit
