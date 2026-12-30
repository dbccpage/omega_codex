import Gln.GaussianModel.SteinbergForms.FilledFibre.DiscFractions.Basic
import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.DiagonalSchwarz.Main
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.WeightLimits

noncomputable section
namespace SteinbergForms.Filling.Limit
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField Filter Topology MeasureTheory MulOpposite Set Stage
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep IsProj power)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt Shtuka HasPoles)
open SteinbergForms.Leaf.Potential (Slow)
open Cells (apart)
open Divisor (deg Ample)
open scoped Pointwise NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L L' : Setting K (m + 1) Γ G} {P : Outline} {D E F : Divisor (m + 1)} {W : Finset (Wall (m + 1))} {z : Pt (m + 1)}
  {q Q : ℕ} {A : Leaf.Annulus} {S : Cells.Shape}

variable (P S A) in
structure Outline.Wide : Prop where
  holes : A.holes = ∅
  centre : A.centre = P.area.centre
  wide : S.wide = Leaf.pw A.depth
  le : (P.area.depth : ℝ) + 1 ≤ A.depth

variable (P) in
theorem Outline.eventually_wide : ∀ᶠ S in Cells.thin, ∃ A, P.Wide A S := Cells.thin_iff.2 <| .of_forall fun _ => .of_forall fun _ =>
  (tendsto_natCast_atTop_atTop.eventually_ge_atTop (P.area.depth + 1)).mono fun M l =>
    have k : (P.area.depth : ℝ) + 1 ≤ (M : ℚ) := mod_cast l
    ⟨⟨P.area.centre, M, ∅, by linarith [P.area.pos], P.area.off.imp fun _ h => ⟨h.1, fun y a _ => h.2 y (a.trans (Leaf.negPower_anti (by linarith))) (by simp [P.holes])⟩⟩,
      rfl, rfl, by simp [coe_power₂], k⟩

namespace Outline.Wide
variable (h : P.Wide A S)
include h

theorem mem {y μ} : y ∈ A.set μ ↔ ‖y - P.area.centre‖₊ ≤ Leaf.pw (A.depth + μ) := by simp [Leaf.Annulus.set, h.holes, h.centre]
theorem mem_zero {y} : y ∈ A.set 0 ↔ ‖y - P.area.centre‖ ≤ S.wide := by rw [h.mem, h.wide, add_zero]; rfl
theorem subset {μ} (l : μ ≤ 1) : A.set 0 ⊆ P.area.set μ := fun _ i => P.mem_set.2 ((h.mem.1 i).trans (Leaf.negPower_anti (by linarith [h.le])))

theorem rise_iff {μ} (l : A.depth + μ ≤ ((P.frameCircle q).depth : ℝ)) : z.base ∈ A.set μ ↔ A.depth + μ ≤ (P.frameCircle q).depth - P.rise q z := by
  rw [← Leaf.negPower_le_negPower, ← P.size_eq, h.mem, Leaf.Rim.size, max_le_iff, and_iff_left (Leaf.negPower_anti l)]; rfl

end Outline.Wide

theorem Outline.weighted {κ : Type} {φ : κ → L.Fun} {D : κ → Divisor (m + 1)} {B C e T Y Q₀} (h : ∀ k, P.Nice q Q W (D k) B e (φ k)) (o : ∀ k, (φ k).On T)
    (w : ∀ k, HasPoles (fence W) (D k)) (t : L.sites ⊆ T) (y : Y ⊆ P.zone W Q₀) (l : Q₀ ≤ Q) (c : B ≤ C) (b : ∀ k, ∀ z ∈ Y, B + ordAt z (D k) + P.rise q z ≤ C) :
    Cells.Weighted T Y C (Q - C) φ fun k z => Leaf.pw (-B - ordAt z (D k) - P.rise q z) := by
  have s := y.trans (P.zone_mono l)
  have r := Stokes.slow_log ((Leaf.Potential.slow_dist (P.inner W Q₀).1 P.area.centre).map (Φ := (max · (Leaf.pw (P.frameCircle q).depth))) (by fun_prop))
    ⟨Leaf.pw (P.frameCircle q).depth, by simp, fun _ _ => le_max_right ..⟩
  exact ⟨t, o, fun k => (h k).isSection.mono s (by linarith), fun k => (h k).le.mono (subset_univ _) s fun _ _ => le_rfl, fun k 𝒲 a =>
    (P.slow_ordAt (w k) Q₀).map₂ r (Φ := fun p => Leaf.pw (-B - p.1 - (p.2 + (P.frameCircle q).depth))) (continuous_power₂.comp (by fun_prop)) 𝒲
      (a.trans (inf_le_inf_right _ (principal_mono.2 fun _ i => y i))), fun k z i => Leaf.negPower_anti (by linarith [b k z i])⟩

theorem eventually_fine {v V} {U : Set G} (u : U ∈ 𝓝 1) {r : ℝ} (p : 0 < r) :
    ∀ᶠ X in lists L v V, ∀ j, X.leaves j ⊆ (X.point j).1 • U ∧ ∀ z ∈ X.piece j, apart (X.point j).2 z ≤ r :=
  mem_inf_of_left <| mem_inf_of_right <| mem_of_superset (mem_lift' (prod_mem_prod u (Iic_mem_nhds p))) fun X h j =>
    ⟨fun g i => mem_smul_set_iff_inv_smul_mem.2 (h j (g, _) ⟨i, (X.point_mem j).2⟩).1, fun z i => (dist_eq_norm' ..).symm.trans_le (h j (_, z) ⟨(X.point_mem j).1, i⟩).2⟩

def _root_.SteinbergForms.Leaf.Setting.Jet.widen {ι : Type} [Fintype ι] {Y} {ρ : ι → _} {d η B Z S T e π} (J : L.Jet Y ρ d η B Z S e π) (l : S ⊆ T) : L.Jet Y ρ d η B Z T e π :=
  { J with
    on_read k := J.on_read (l.trans k)
    read_left φ o := J.read_left φ (o.mono (compl_subset_compl.2 l))
    read_copy h φ k := J.read_copy h φ fun s i => k s (l i) }

theorem low_unscale {φ : L.Fun} {Z Y} {c t θ : ℝ} (h : Cells.Low (op (power K c).1 • φ) Z Y t) (l : θ ≤ t - c) : Cells.Low φ Z Y θ := by
  simpa [smul_smul, ← op_mul] using (h.mul_deep (.power_inv c)).of_le (t := θ) .rfl .rfl

namespace Spec
variable (s : Spec m P) (b : Back L) (b' : Back L') (v : Norm m) (two : 2 ≤ m) (hG : L'.toG = L.toG) (hS : L'.toSL = L.toSL)

include hG hS in
theorem exists_matches : ∃ F : Finset Γ, ∀ S : Cells.Shape, 0 ≤ S.wide → ∀ x, Cells.Matches L S F (b.rep x) (b'.rep x) ∧ (x.1 ∈ L.window → Cells.Matches L S F x (b'.rep x)) := by
  have := L.topGroup
  refine ⟨(L.proper (div_eq_mul_inv _ (closure L.window) ▸ L'.isCompact_window.mul L.isCompact_window.inv : IsCompact (closure L'.window / closure L.window))
    (div_eq_mul_inv _ b.moves ▸ b'.isCompact.mul b.isCompact.inv : IsCompact (b'.moves / b.moves))).toFinset, fun S p x =>
    ⟨⟨b'.elem x.1 / b.elem x.1, ?_, by simp [Back.rep, hG, hS, p, div_eq_mul_inv, mul_smul, mul_assoc]⟩, fun i => ⟨b'.elem x.1, ?_, by simp [Back.rep, hG, hS, p]⟩⟩⟩ <;>
    refine (Finite.mem_toFinset _).2 ⟨⟨_, subset_closure (b'.subset (b'.mem_baseRegion x.1)), ?_⟩, _, b'.mem_moves x.1, ?_⟩
  exacts [⟨_, subset_closure (b.subset (b.mem_baseRegion x.1)), by simp [hG]⟩, ⟨_, b.mem_moves x.1, by simp [hS]⟩, ⟨_, subset_closure i, by simp [hG]⟩, ⟨_, b.one_mem, by simp [hS]⟩]

set_option maxHeartbeats 800000 in
include two hG hS in
theorem eventually_twin {κ : Type} [Fintype κ] {D E : κ → Divisor (m + 1)} {w : ℝ} (a : Ample F) (pw : 0 < w) (lw : ∀ k, 4 * w ≤ P.slack * Sum.elim (deg F) (1 : Unit → ℝ) k)
    (hF : HasPoles (fence s.walls) F) (hD : ∀ k, HasPoles (fence s.walls) (D k)) (hE : ∀ k, HasPoles (fence s.walls) (E k))
    (le : ∀ k, D k + E k ≤ F + .std _ fun _ => w) (B θ : ℝ) : ∀ᶠ d in s.designs G, ∀ᶠ q in atTop, ∀ᶠ X in lists L (P.vertex v) {P.frameCircle q},
      ∀ mem : ∀ j, X.piece j ⊆ s.set q, ∀ᶠ Q in atTop, ∀ {T Z e} (t : DiscFractionData b' s d q Q T Z e) (R : Rig P X T e F) (φ : κ → L.Fun) (ψ : κ → L'.Fun) (u : κ → Bop K),
        L.sites ⊆ T → (∀ k, P.Nice q Q s.walls (D k) B e (φ k) ∧ P.Nice q Q s.walls (E k) B e (ψ k) ∧ (φ k).On T ∧ (ψ k).On T ∧ Deep 0 (u k)) →
        (∀ j, ∑ k, t.swap • (t.fractionData.cell ((X.point j).1, ⟨_, mem j (X.point_mem j).2⟩)).read (ψ k) * ((R.jets j).read (φ k) * u k) = 0) → ∀ x : G × s.set q,
          Cells.Low (∑ k, op (t.swap • ((t.fractionData.cell x).core * (t.fractionData.cell x).read (ψ k)) * u k) • φ k) ((b.rep (x.1, x.2)).1 • d.leaves)
            (d.shape.ball (b.rep (x.1, x.2)).2 (Leaf.pw (P.frameCircle q).depth)) θ ∧ ∀ r : DiscFractionData b s d q Q T Z e,
          Cells.Low (∑ k, op (t.swap • ((r.fractionData.cell x).core * (r.fractionData.cell x).read (φ k) * u k)) • ψ k) ((b'.rep (x.1, x.2)).1 • d.leaves)
            (d.shape.ball (b'.rep (x.1, x.2)).2 (Leaf.pw (P.frameCircle q).depth)) θ := by
  have ps := P.slack_pos
  have poles := hasPoles_add hF (hasPoles_std fun _ => w)
  have dg (k) : deg (F + .std _ fun _ => w) k = deg F k + w := by simp
  generalize (F + .std _ fun _ => w) = Δ at le poles dg
  choose C c using fun k => P.exists_ordAt (le k)
  obtain ⟨C₁, c₁⟩ := Finite.exists_le C
  obtain ⟨C₂, c₂⟩ := P.exists_weight v Δ
  obtain ⟨Q₀, large⟩ := P.exists_larger b.isCompact s.walls s.size
  obtain ⟨H₀, h₀⟩ := (Outline.eventually_le (P.slow_ordAt poles Q₀)).exists
  obtain ⟨M, mat⟩ := exists_matches b b' hG hS
  refine ((s.eventually_depth (θ + H₀ + 2 * B + C₁ + 2 * C₂ + 2)).and (s.of_radius large)).mp <| s.eventually_iff.2 <| .of_forall fun N => .of_forall fun _ =>
    (eventually_gt_atTop 0).mono fun Θ pΘ => ?_
  obtain ⟨Y, -, clear, r₀, pr, diag⟩ := Cells.diagonal two L (P.vertex v) P.area (Finset.singleton_nonempty (P.frameCircle 0)) (Y := P.zone s.walls Q₀)
    ⟨(P.inner _ _).1, 1 / (Q₀ + 1), by positivity, fun _ i => i.1.2⟩ M poles (fun k => dg k ▸ (add_pos (a k) pw).le) (l := (1 + P.slack / 2) / (1 + P.slack)) one_pos pw
    ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩ pΘ one_pos
  obtain ⟨Q₁, sub⟩ := (P.eventually_zone (W := s.walls) (Y := {z ∈ Y | z.base ∈ P.area.set 1})
    ⟨clear.1.subset (sep_subset ..), clear.2.imp fun _ h => ⟨h.1, fun z i => ⟨i.2, h.2 z i.1⟩⟩⟩).exists
  obtain ⟨H, hΔ, hDE⟩ := ((Outline.eventually_le (P.slow_ordAt poles Q₁)).and (eventually_all.2 fun k =>
    (Outline.eventually_le (P.slow_ordAt (hD k) Q₁)).and (Outline.eventually_le (P.slow_ordAt (hE k) Q₁)))).exists
  filter_upwards [Ioc_mem_nhdsGT pr, eventually_all.2 fun k => Chow.slow_tight ((P.slow_ordAt (hE k) Q₁).map continuous_neg) one_pos] with r hr tight
  filter_upwards [eventually_smallSets_subset.2 b.room_mem] with O room
  rintro p ⟨-, -, rfl, rfl, lO⟩
  replace room := lO.trans room
  obtain ⟨U, nU, diag⟩ := diag p hr.2 ⟨p.loss_le, le_rfl⟩
  filter_upwards [diag, P.eventually_wide] with S diag ⟨A, hA⟩
  replace sub : Cells.above A Y ⊆ P.zone s.walls Q₁ := fun z i => sub ⟨i.1, hA.subset le_rfl i.2⟩
  replace mat := mat S (by simp [hA.wide])
  refine .of_forall fun ρ => ((eventually_smallSets_subset.2 nU).filter_mono inf_le_left).mono fun U' lU ⟨deep, large⟩ => ?_
  have t : Tendsto (fun q => ((P.frameCircle q).depth : ℝ) - (A.depth + 1)) atTop atTop := by
    simpa only [P.depth_circle_eq_add] using tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_left _ _ (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop))
      |>.congr fun _ => (sub_eq_add_neg ..).symm
  filter_upwards [t.eventually_gt_atTop 0, (t.const_mul_atTop pw).eventually_ge_atTop p.depth] with q lq edge
  have p₁ : (0 : ℝ) < Leaf.pw (P.frameCircle q).depth := by simp
  have p₂ : (Leaf.pw (P.frameCircle q).depth : ℝ) < S.wide := by rw [hA.wide, NNReal.coe_lt_coe, lt_iff_not_ge, Leaf.negPower_le_negPower]; linarith
  obtain ⟨R₀, eq⟩ : ∃ R : Cells.Discs S, ∀ R' : Cells.Discs S, R'.outer = R'.inner ∧ R'.inner = Leaf.pw (P.frameCircle q).depth ∧ R'.rise = Real.logb ℓ (S.wide / R'.inner) ↔ R = R' :=
    ⟨⟨_, _, Real.logb ℓ (S.wide / _), p₁, le_rfl, p₂.le, p₂, Real.logb_nonneg Leaf.ell_gt ((one_le_div p₁).2 p₂.le)⟩, fun ⟨_, _, _, _, _, _, _, _⟩ => by
      simp only [Cells.Discs.mk.injEq]; constructor <;> rintro ⟨rfl, rfl, rfl⟩ <;> simp⟩
  obtain ⟨e₁, e₂, e₃⟩ := (eq R₀).2 rfl
  obtain ⟨ρ', pρ, diag⟩ := diag A {P.frameCircle q} (.single (P.frameCircle q) (1 + w)) (P.thick F) ⟨.inr ⟨hA.subset zero_le_one, hA.holes, rfl⟩, by simp, by
    simp only [Finset.mem_singleton, forall_eq, Finsupp.single_eq_same]
    exact ⟨⟨max_le (by simp [hA.centre, Outline.frameCircle]) (Leaf.negPower_anti (by linarith)), by simp [hA.holes]⟩, by positivity⟩, fun _ i => .inl (Finsupp.support_single_subset i)⟩
    (fun k => mul_pos (add_pos one_pos ps) (Outline.thick_pos a k)) (by
      rintro (k | c) i <;> simp only [Outline.thick, Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ (add_pos one_pos ps).ne']
      · have := lw (.inl k); simp only [Sum.elim_inl, dg] at this ⊢; linarith
      · obtain rfl : c = P.frameCircle q := by simpa [Leaf.sides] using i
        have := lw (.inr ()); simp at this ⊢; linarith) R₀ _ ⟨R₀.inner_pos, R₀.inner_le⟩
  filter_upwards [diag.filter_mono (inf_le_left.trans inf_le_left), eventually_fine nU pρ] with X diag fine mem
  have inA {z : Pt (m + 1)} (i : z.base ∈ P.disc q) : z.base ∈ A.set 0 := hA.mem_zero.2 ((P.mem_disc.1 i).trans p₂.le)
  replace diag := @diag fun j => ⟨(fine j).1, fun z i => ⟨⟨large q z (mem j i).1 (mem j i).2 1 b.one_mem z (by simp [hr.1.le]), inA (mem j i).2⟩, (fine j).2 z i⟩⟩
  set n : ℝ := (P.frameCircle q).depth * (1 + w) + 2 * B + C₁ + C₂ + 1 with hn
  obtain ⟨J, j₁, j₂, j₃, j₄⟩ := ((eventually_ge_atTop B).and <| (eventually_ge_atTop (B - n)).and <|
    (eventually_ge_atTop (B + H + (P.frameCircle q).depth - A.depth)).and (eventually_ge_atTop (B - n + H + (P.frameCircle q).depth - A.depth))).exists
  filter_upwards [eventually_ge_atTop Q₁, tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * J + p.depth + 2 + (P.frameCircle q).depth * (1 + w) + H + C₂)]
    with Q lQ big T Z e t R φ ψ u sT h rel x
  obtain rfl := (eq t.discs).1 ⟨t.outer_eq, t.inner_eq, t.rise_eq⟩
  have bound {z Q} (i : z ∈ P.zone s.walls Q) := Outline.bound_eq (P := P) v ((P.inner _ _).1.log_ne i)
    (fun l k => lt_of_lt_of_le (by positivity) (i.1.2 _ (poles.mem l k))) q (1 + w)
  have rise {z} (i : z ∈ Cells.above A Y) := (hA.rise_iff (q := q) (by linarith)).1 i.2
  have base {L : Setting K (m + 1) Γ G} (b : Back L) (x : G × s.set q) : (b.rep (x.1, x.2)).2.base ∈ P.disc q := by rw [Back.rep, base_move]; exact x.2.2.2
  have window {L : Setting K (m + 1) Γ G} (b : Back L) (l : p.leaves.supp ⊆ b.room) (x) : (b.rep x).1 • p.leaves.supp ⊆ L.window :=
    (smul_set_subset_mul (b.mem_baseRegion _)).trans ((mul_subset_mul_left l).trans b.window)
  have reads (x) := (t.fractionData.cell x).reads t.fractionData.fits (b'.rep_mem x.2.2)
  have cen (a : Bop K) := ((Bop.on_power ∅ n).central a)
  have low := diag (y := fun _ => P.area.centre) ⟨κ, fun k => op (power K n).1 • φ k, ψ, u, _, _, J, Q - J, A, hG, hS,
    ⟨.inr ⟨_, rfl⟩, hA.mem_zero.1, fun _ => hA.mem_zero.2⟩,
    Outline.weighted (fun k => (h k).1.smul (.power n)) (fun k => (h k).2.2.1.smul (Bop.on_power _ n)) hD sT sub lQ j₂ fun k z i => by
      linarith [rise i, le_of_abs_le ((hDE k).1 z (sub i))],
    Outline.weighted (h · |>.2.1) (h · |>.2.2.2.1) hE (t.fractionData.subset.1.trans t.fractionData.subset.2) sub lQ j₁ fun k z i => by
      linarith [rise i, le_of_abs_le ((hDE k).2 z (sub i))], (h · |>.2.2.2.2), by simp, fun z i => by
      rw [bound (sub i), ← Leaf.pw_add]
      exact Leaf.negPower_anti (by linarith [neg_le_of_abs_le (hΔ z (sub i)), neg_le_of_abs_le (c₂ z (P.base_mem (sub i))), mul_nonneg (P.rise_nonneg q z) (add_pos one_pos pw).le]),
    fun k γ z i z' i' near => by
      have x := c k z (P.base_mem (sub i)); have y := neg_le_of_abs_le (c₂ z (P.base_mem (sub i))); have := c₁ k; have := mul_nonneg pw.le (P.rise_nonneg q z)
      have : ordAt z' (E k) ≤ ordAt z (E k) + 1 := by linarith [ordAt_move ((P.inner _ _).1.log_ne (sub i)) γ ▸ tight k z' (sub i') _ ((Cells.apart_comm ..).trans_le near)]
      rw [_root_.map_add] at x
      simp only [bound (sub i), ← Leaf.pw_add, Leaf.negPower_le_negPower]
      refine ⟨fun l => ?_, fun l => ?_⟩
      · rw [e₃, e₂]; linarith [P.rise_le (z := z') l p₂.le]
      rw [P.rise_eq (z := z') (P.mem_disc.2 (e₂ ▸ e₁ ▸ l)), hA.rise_iff (q := q) (by linarith)]
      exact ⟨by linarith, fun l => by linarith [mul_lt_mul_of_pos_left (not_le.1 l) pw]⟩⟩
    (fun j => (R.jets j).widen R.subset) t.fractionData.fractionConstruction.toSwap
    ⟨fun k => ((h k).1.smul (.power n)).cut, fun j => let x : G × s.set q := ((X.point j).1, ⟨_, mem j (X.point_mem j).2⟩)
      ⟨_, (mat _).2 (X.leaves_subset j (X.point_mem j).1), window b' t.fractionData.supp _, e₂ ▸ P.mem_disc.1 (base b' x), _, t.fractionData.subset.2, _, _, _, _, reads x, by
        simpa [Setting.Jet.widen, Finset.sum_mul, mul_assoc, fun k => (cen (u k)).eq] using congr($(rel j) * (power K n).1)⟩⟩
    (b.rep (x.1, x.2)) (b'.rep (x.1, x.2)) (large q _ x.2.2.1 x.2.2.2 _ (b.mem_moves x.1) _ (by simp [Back.rep, hr.1.le])) (window b room _) (mat _).1 _ ⟨p₁, p₂.le⟩
    ((P.frameCircle q).depth * (1 + w) - H₀ - C₂) fun z i => by
      have j := (P.disc_iff (base b x)).1 i.2; have k := large q _ x.2.2.1 x.2.2.2 _ (b.mem_moves x.1) z i.1
      refine ⟨inA j, e₂ ▸ P.mem_disc.1 (base b' x), ?_⟩
      rw [bound k, P.rise_eq j]; exact Leaf.negPower_anti (by linarith [le_of_abs_le (h₀ z k), le_of_abs_le (c₂ z (P.base_mem k))])
  refine ⟨low_unscale (c := n) (t := θ + n) ?_ (by simp), fun r => low_unscale (c := n) (t := θ + n) ?_ (by simp)⟩
  · convert (low.left _ t.fractionData.subset.2 (reads x)).of_le (t := θ + n) (smul_set_mono lU) .rfl (by dsimp only at deep ⊢; linarith) using 1
    simp only [Finset.smul_sum, smul_smul, ← op_mul, (cen _).eq]
  · convert (low.right _ r.fractionData.subset.2 (r.inner_eq ▸ (r.fractionData.cell x).reads r.fractionData.fits (b.rep_mem x.2.2))
      fun _ l => hA.mem_zero.2 (by simpa using Local.add_le l (hA.mem_zero.1 (inA (base b x))))).of_le (t := θ + n) (smul_set_mono lU) .rfl
      (by dsimp only at deep ⊢; linarith) using 1
    · simp only [Finset.smul_sum, smul_smul, ← op_mul, _root_.map_smul, op_smul_eq_mul, smul_mul', mul_assoc, (cen _).eq, (Bop.on_power ∅ n).fixed (K := K) (g := t.swap) nofun]
    · rw [e₂]

end Spec
end SteinbergForms.Filling.Limit
