import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.PotentialAxioms
import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.NearlyPlurisubharmonic
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ergodic.RandomWalkMean
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.WallValuations

noncomputable section
namespace SteinbergForms.Atom
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Set Filling
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Pt)
open SteinbergForms.Leaf.Potential (fine around)
open Filling.Cells (apart)
open scoped MatrixGroups NNReal
set_option linter.unusedSectionVars false
variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {K : Lin} [Tensor K] [ValuedField K] {G I O : Type} [Group G] [TopologicalSpace G] {𝒰 : Ultrafilter I}
  {Γ : Subgroup (G × SL(n, ℚ_[ℓ]))} {V : ValuedPow 𝒰 1 K} {out : I → O} {b : O → Leaf.Roots SteinbergRankThree.Half.Cl} (Y : Filled Γ V out b)

structure Sized : Prop where
  based : Based 𝒰 Y.disc (Y.toric.size 1)
  off : ∃ c > 0, ∀ᶠ i in 𝒰, ∀ y ∈ Y.disc i, c ≤ ‖Leaf.Roots.log y‖
  height (l : Wall n) : (ℓ : ℝ) ^ (-Y.gauss.height (.single l 1)) = ‖l.form‖ ^ sideSize (Y.toric.size 1) l.side

structure Gaussian (z : I → Pt n) : Prop where
  entry : ∃ r < 1, ∀ᶠ i in 𝒰, ‖(z i).entry‖ ≤ r
  base : ∀ᶠ i in 𝒰, (z i).base ∈ Y.disc i
  abs (l : Wall n) : Tendsto (fun i => (l.abs (z i) : ℝ)) 𝒰 (𝓝 (ℓ ^ (-Y.gauss.height (.single l 1))))

structure Tidy (x : Y.Pt) : Prop extends Gaussian Y (Y.pt x · |>.2) where
  compact : ∃ C, IsCompact C ∧ ∀ᶠ i in 𝒰, (Y.pt x i).1 ∈ C

variable {Y} {x : Y.Pt} {z : I → Pt n}

theorem Gaussian.tidy (h : Gaussian Y z) {g : I → G} (c : ∃ C, IsCompact C ∧ ∀ᶠ i in 𝒰, g i ∈ C) : Tidy Y (Y.pt.symm fun i => (g i, z i)) := ⟨by simpa, by simpa⟩
theorem Tidy.proper (h : Tidy Y x) : Proper 𝒰 Y.disc (Y.pt x) := ⟨h.compact, h.entry, h.base⟩
theorem Tidy.avoids (h : Tidy Y x) (W) : Avoids 𝒰 W (Y.pt x) := fun l _ =>
  have p := Leaf.negPower_pos (Y.gauss.height (.single l 1))
  ⟨_, half_pos p, (NNReal.tendsto_coe.1 (Leaf.Potential.coe_power₂ _ ▸ h.abs l)).eventually_const_le (half_lt_self p)⟩
theorem Tidy.ord (h : Tidy Y x) (l) : Y.ord x l = Y.gauss.height (.single l 1) := tendsto_nhds_unique (Y.tendsto_ord h.proper (h.avoids _)) <| by
  simpa [Wall.ord, Real.logb_rpow Limit.pos Limit.one_lt.ne'] using ((h.abs l).logb (b := ℓ) (Real.rpow_pos_of_pos Limit.pos _).ne').neg
theorem Tidy.weight (h : Tidy Y x) : Y.weight x = Y.gauss.height := by ext l; simp [Forms.weight, h.ord]

open Leaf.Potential in
theorem wall_eq_near {B : Set (Pt n)} (h : Leaf.Bounded B) (l : Wall n) : ∀ᶠ r in 𝓝[>] 0, ∀ y ∈ B, 2⁻¹ ≤ l.abs y → ∀ z, apart y z ≤ r → l.abs z = l.abs y := by
  obtain ⟨_, -, plain, cov⟩ := Chow.exists_plain h 1
  obtain ⟨t, f, H, -, cov⟩ := exists_cover h (cov.and ((slow_wall h l.side l.form).le_or_ge (show 4⁻¹ < 2⁻¹ by norm_num)))
  have same (T) (m : T ∈ t) : ∀ᶠ p in tight n, p.1 ∈ T → p.2 ∈ T → 2⁻¹ ≤ l.abs p.2 → l.abs p.1 = l.abs p.2 := by
    obtain ⟨aff, ⟨U, m, n⟩, k | k⟩ := H T m; · exact .of_forall fun p _ m o => ((k _ m).not_ge o).elim
    have p := (plain U m).1; replace n := subset_of_around n
    refine (eventually_comap.1 (Chow.tight_le_weak (Chow.Plain.isWeight_wall ⟨aff, fun k => (p.factor k).imp fun _ h => h.subset n, p.chart.subset n⟩
      ⟨_, by norm_num, k⟩).same)).mono fun p e x y _ => ?_
    have o {z} (m : z ∈ T) := powNeg_neg_log (lt_of_lt_of_le (by norm_num : (0 : ℝ≥0) < _) (k z m)).ne'
    exact (o x).symm.trans ((congrArg Leaf.pw (e (⟨_, x⟩, ⟨_, y⟩) rfl)).trans (o y))
  filter_upwards [eventually_fine cov, Chow.exists_radius (f.eventually_all.2 same), self_mem_nhdsWithin] with r a s p y m o z d
  obtain ⟨T, m, l⟩ := a y m {z | apart y z ≤ r} fun _ => id
  exact s y z d T m (l d) (l (by simpa [apart] using le_of_lt p)) o

theorem norm_smul_wall {g : SL(n, ℚ_[ℓ])} (h : ∀ i j, ‖g.1 i j‖ ≤ 1) (l : Wall n) : ‖(g • l).form‖ = ‖l.form‖ := by
  have inv {g : SL(n, ℚ_[ℓ])} (h : ∀ i j, ‖g.1 i j‖ ≤ 1) (i j) : ‖g⁻¹.1 i j‖ ≤ 1 :=
    let a : Matrix (Fin n) (Fin n) ℤ_[ℓ] := .of fun i j => ⟨_, h i j⟩
    congr(‖$(PadicInt.Coe.ringHom.map_adjugate a) i j‖).ge.trans (a.adjugate i j).2
  have le {g : SL(n, ℚ_[ℓ])} (h : ∀ i j, ‖g.1 i j‖ ≤ 1) (l : Wall n) : ‖(g • l).form‖ ≤ ‖l.form‖ := (pi_norm_le_iff_of_nonempty _).2 fun i => by
    rw [show (g • l).form = (Wall.mat l.side g).mulVec l.form from rfl, Matrix.mulVec, dotProduct]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun j _ => by
      grw [norm_mul, norm_le_pi_norm l.form j]; refine mul_le_of_le_one_left (norm_nonneg _) ?_
      have := inv h; rw [Matrix.SpecialLinearGroup.coe_inv] at this
      generalize l.side = k; fin_cases k <;> simp [Wall.mat, h, this]
  exact (le h l).antisymm (by simpa only [inv_smul_smul] using le (inv h) (g • l))

namespace Sized
variable (Z : Sized Y)
include Z

theorem exists_bounded {R : ℝ} (l : R < 1) : ∃ B, Leaf.Bounded B ∧ ∀ᶠ i in 𝒰, ∀ z : Pt n, ‖z.entry‖ ≤ R → z.base ∈ Y.disc i → z ∈ B :=
  let ⟨c, p, h⟩ := Z.off; ⟨{_z | _}, ⟨R, l, c, p, fun _ => id⟩, h.mono fun _ h _ a b => ⟨a, h _ b⟩⟩

theorem exists_net : ∃ F : Finset (Wall n), (∀ l ∈ F, ‖l.form‖ = 1) ∧ ∀ z : I → Pt n, (∃ r < 1, ∀ᶠ i in 𝒰, ‖(z i).entry‖ ≤ r) →
    (∀ᶠ i in 𝒰, (z i).base ∈ Y.disc i) → (∀ l ∈ F, Tendsto (fun i => (l.abs (z i) : ℝ)) 𝒰 (𝓝 1)) → Gaussian Y z := by
  classical
  obtain ⟨F, one, cov⟩ : ∃ F : Finset (Wall n), (∀ l ∈ F, ‖l.form‖ = 1) ∧ ∀ w : Wall n, ‖w.form‖ = 1 → ∃ u ∈ F, u.side = w.side ∧ ‖u.form - w.form‖ < 1 := by
    obtain ⟨t, cov⟩ := (isCompact_sphere (0 : Fin n → ℚ_[ℓ]) 1).elim_nhds_subcover' (fun x _ => Metric.ball x 1) fun _ _ => Metric.ball_mem_nhds _ one_pos
    refine ⟨Finset.image₂ (fun k (u : Metric.sphere _ _) => ⟨k, u.1, ne_zero_of_mem_unit_sphere u⟩) .univ t,
      Finset.forall_mem_image₂.2 fun _ _ u _ => norm_eq_of_mem_sphere u, fun w one => ?_⟩
    obtain ⟨u, m, near⟩ := mem_iUnion₂.1 (cov (mem_sphere_zero_iff_norm.2 one))
    exact ⟨_, Finset.mem_image₂_of_mem (Finset.mem_univ w.side) m, rfl, mem_ball_iff_norm'.1 near⟩
  refine ⟨F, one, fun z a d h => ⟨a, d, fun l => ?_⟩⟩
  have p : Proper 𝒰 Y.disc fun i => ((1 : G), z i) := ⟨⟨{1}, by simp⟩, a, d⟩
  have pos : 0 < sideSize (Y.toric.size 1) l.side := by unfold sideSize; split; exacts [one_pos, Z.based.pos]
  have T (c : ℝ) := (tendsto_const_nhds (x := c)).rpow (Z.based.tendsto_size p l.side) (.inr pos)
  obtain ⟨j, e⟩ := (IsGreatest.pi_norm l.form).1; dsimp only at e
  have o : l.form j ≠ 0 := by rw [← norm_pos_iff, e]; simp [l.ne_zero]
  let w : Wall n := ⟨l.side, (l.form j)⁻¹ • l.form, by simp [o, l.ne_zero]⟩
  have one : ‖w.form‖ = 1 := by simp [w, norm_smul, e, l.ne_zero]
  suffices Tendsto (fun i => (w.abs (z i) : ℝ)) 𝒰 (𝓝 1) by
    rw [Z.height, ← e, ← mul_one (_ ^ _)]
    exact ((T _).mul this).congr' ((Z.based.off p).mono fun _ h => (Wall.abs_smul h (l := w) (l' := l) rfl (by simp [w, o])).symm)
  obtain ⟨u, m, side, near⟩ := cov w one
  replace h := h u m; have ws : w.side = l.side := rfl
  clear_value w
  obtain e | ne := eq_or_ne u.form w.form; · rwa [← Wall.ext side e]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ((Z.based.off p).mono fun _ h => by simpa only [one, Real.one_rpow] using Wall.abs_le h w)
  filter_upwards [Z.based.off p, (T _).eventually_lt h (Real.rpow_lt_one (norm_nonneg _) near pos)] with i o lt
  have a := Wall.abs_add_le (l := w) (l' := ⟨l.side, u.form - w.form, sub_ne_zero.2 ne⟩) (l'' := u) ws.symm side (add_sub_cancel ..).symm (z i)
  have b := (Wall.abs_le o ⟨l.side, u.form - w.form, sub_ne_zero.2 ne⟩).trans_lt lt
  exact NNReal.coe_le_coe.2 ((le_max_iff.1 a).resolve_right (NNReal.coe_lt_coe.1 b).not_ge)

theorem height_eq {l : Wall n} (h : ‖l.form‖ = 1) : Y.gauss.height (.single l 1) = 0 := by
  simpa [h, Real.logb_rpow Limit.pos Limit.one_lt.ne'] using congrArg (Real.logb ℓ) (Z.height l)

theorem eventually_gaussian {R : ℝ} (l : R < 1) : ∀ᶠ r in 𝓝[>] 0, ∀ y z : I → Pt n, Gaussian Y y →
    (∀ᶠ i in 𝒰, ‖(y i).entry‖ ≤ R ∧ apart (y i) (z i) ≤ r ∧ (z i).base ∈ Y.disc i) → Gaussian Y z := by
  obtain ⟨⟨F, one, net⟩, B, bd, mem⟩ := And.intro Z.exists_net (Z.exists_bounded l)
  filter_upwards [F.eventually_all.2 fun l _ => wall_eq_near bd l, Ioo_mem_nhdsGT one_pos] with r e o y z h k
  refine net z ⟨_, max_lt o.2 l, k.mono fun i h => by
    simpa only [sub_add_cancel] using (IsUltrametricDist.norm_add_le_max ..).trans (max_le_max h.2.1 h.1)⟩ (k.mono fun _ h => h.2.2) fun l m => ?_
  have t := h.abs l; rw [Z.height_eq (one l m), neg_zero, Real.rpow_zero] at t
  refine t.congr' ?_
  filter_upwards [k, mem, h.base, t.eventually_const_le two_inv_lt_one] with i k mem d big
  rw [e l m _ (mem _ k.1 d) big _ k.2.1]

theorem ae_tidy (S : Y.Stationary) : ∃ R < 1, ∀ g : G × SL(n, ℚ_[ℓ]), (∀ i j, ‖g.2.1 i j‖ ≤ 1) →
    ∀ᶠ y in Y.gauss.mean.ae.map (Y.toric.move g), Tidy Y y ∧ ∀ᶠ i in 𝒰, ‖(Y.pt y i).2.entry‖ ≤ R := by
  obtain ⟨⟨F, one, net⟩, r, l, bd⟩ := And.intro Z.exists_net (S.bounded 1 0)
  obtain ⟨R, l, e⟩ := Limit.exists_entry_le (n := n) l 1
  have ord {l : Wall n} (h : ‖l.form‖ = 1) : ∀ᶠ y in Y.gauss.mean.ae, Y.ord y l = 0 := by
    simpa [Frames.List.weight, Forms.weight, Y.gauss_metric, Z.height_eq h] using Y.gauss.ae_weight (.single l 1)
  refine ⟨R, l, fun g int => ?_⟩
  rw [Y.toric.vertex_zero] at bd; rw [eventually_map]
  filter_upwards [bd, Y.gauss.ae_le (Y.toric.tendsto_move g (Y.mem_large (s := {x | _ ∧ _}) |>.2 ⟨F, ∅, F.countable_toSet, by simp, by simp, fun _ a b _ => ⟨a, b⟩⟩)),
    F.eventually_all.2 fun l m => (ord ((norm_smul_wall int l).trans (one l m))).and (Y.gauss.ae_le (Y.toric.ord_move g l)),
    eventually_all.2 fun k => eventually_all.2 fun j => ord ((norm_smul_wall int (.coord k j)).trans ((Pi.norm_single (G := fun _ => ℚ_[ℓ]) 1).trans norm_one))] with y bd ⟨p, a⟩ o c
  refine ⟨⟨net _ p.entry p.base fun l m => ?_, p.compact⟩, bd.mono fun i h => by rw [Y.pt_move]; exact (e _ _ h.1 int).2⟩
  have := (tendsto_const_nhds (x := (ℓ : ℝ))).rpow (Y.tendsto_ord p (a.mono (singleton_subset_iff.2 m))).neg (.inl Limit.pos.ne')
  simp only [(o l m).2, (o l m).1, Y.toric.metric_eq, c, Pi.zero_apply, sub_self, ciSup_const, add_zero, neg_zero, Real.rpow_zero] at this
  exact this.congr' ((a.pos m).mono fun _ h => by simp only [Wall.ord, neg_neg, Real.rpow_logb Limit.pos Limit.one_lt.ne' h])

theorem smul (h : Gaussian Y z) {C} (c : IsCompact C) {γ : I → SL(n, ℚ_[ℓ])} (m : ∀ᶠ i in 𝒰, γ i ∈ C) : Gaussian Y fun i => γ i • z i :=
  let ⟨_, l, k⟩ := h.entry; let ⟨R, l, e⟩ := Filling.Ergodic.exists_entry_le c l
  ⟨⟨R, l, k.mp (m.mono fun _ m => e _ m _)⟩, by simpa using h.base,
    fun l => (h.abs l).congr' (by filter_upwards [h.base, Z.based.log_ne] with i d o; rw [Wall.abs_sl_smul (o _ d)])⟩

end Sized
end SteinbergForms.Atom
