import Gln.GaussianModel.SteinbergForms.FilledFibre.Discs.Main
import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.Main

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations Maass RankTwoForms ValuedField MeasureTheory MulOpposite Filter Topology Set Discs
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep Small toMap)
open SteinbergForms.Leaf (Setting Pt Roots Rim)
open Limit (Common Outline Level)
open Stage (mix)
open Matrix (diagonal)
open scoped Pointwise NNReal
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G α ι κ : Type} [Group Γ] [Group G] [Fintype α] [Fintype ι] [Fintype κ]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} [m.AtLeastTwo] {X : Region L} {W : Walls m} {t θ δ ε η ρ lo hi : ℝ}

variable {K' : Lin} [Tensor K'] [ValuedField K'] {c : Fin 2 → Rim} (g : Geometry X.A c) (room : (X.sites \ L.sites).Infinite)
  {𝒴 : Fin 2 → ℕ → Filter (Roots ℂ_[SteinbergRankThree.Datum.ℓ])} [∀ i k, (𝒴 i k).NeBot] (generic : ∀ i k x, ∀ᶠ y in 𝒴 i k, ‖y - x‖₊ = (c i).size x) {p : X.forms} (unit : p ∈ X.units ∅)

theorem ample_border : (border m).Ample := fun k => by rw [deg_border]; positivity

include g room generic unit

theorem Region.Staged.le_lead {ν : Type} [Finite ν] {M : K'.Mod ν} {v i} (h : X.Staged (𝒴 i) (coords m) (fun _ : Unit => border m) (fun _ : Unit => border m) (fun _ _ => p) M v)
    (bd : M ≲ ball 0) (pv : 0 < v) (pε : 0 < ε) : (1 - 2 * ε) * (border m).volume ≤ rk (lead ε M) / v := by
  obtain ⟨B, H⟩ := Region.Staged.compare X pε
  obtain ⟨x, px, big⟩ := ((eventually_gt_atTop 0).and (eventually_ge_atTop (B * ε))).exists
  obtain ⟨C, le, thick⟩ := g.eventually_thick x
  obtain ⟨w, thick, lt, deg⟩ := (thick.and ((eventually_gt_atTop x).and (eventually_all.2 fun k => eventually_gt_atTop ((border m).deg k)))).exists
  obtain ⟨good, N, mem, H⟩ := H h bd pv (by simp [ample_border, border_mem]) (fun _ _ => ⟨0, zero_mem _, unit.2.1.mono fun _ => by simp⟩)
    ⟨_, g.pos, FineListLimitData.inner_reach g.pos⟩ w (half_pos (Leaf.negPower_pos (c i).depth)) le_rfl pε
  obtain ⟨s, P, sub, discs⟩ := exists_spiked g room generic (good := fun j k => {y | i = j → y ∈ good k})
    (fun j k => eventually_imp_distrib_left.2 (· ▸ mem k)) N (px.trans lt)
  let β : BaseWeightSlopes x := ⟨0, fun _ => x, fun _ => ⟨le_rfl, px, le_rfl⟩⟩
  obtain ⟨R, ov⟩ : ∃ R, P.Over (s · |>.kind (i, false)) _ (coords m) (border m) x R := ⟨_, P.isOver border_mem deg β lt (thick _ ((le β).trans (by simp))) (p := i) rfl⟩
  obtain ⟨int, H, -⟩ := H ⟨(s · |>.kind (i, false)), P⟩ sub (by simp) (.of_forall fun k => (discs i k).imp_right (.imp_right fun h c j => (h c j).imp_left (· rfl)))
    x ⟨px, lt⟩ big (fun _ => R) (Sum.rec (fun _ => ov) fun _ => ov)
  obtain ⟨n, rfl⟩ := Bop.exists_lattice R (.of_le (int (.inl ())))
  have full := P.full (px.trans lt)
  obtain ⟨u, e⟩ := (Region.isUnit_incl unit).map (P.value full)
  rw [P.value_incl] at e
  have du : Deep 0 u⁻¹.1 := Bop.deep_iff.2 (by rw [Bop.lattice]; nth_rw 1 [← P.lattice_values full unit]; simp [← Bop.lattice_mul, ← e])
  have k := du.count_mul_left (θ := 0) (t := 0) (u * n)
  dsimp only at H; rw [← act_lattices (fun _ _ : Unit => P.values p) fun _ => n, Bop.toMap_unit, ← e] at H
  rw [Units.inv_mul_cancel_left, Bop.count, lead_zero] at k
  replace H := ((le_div_iff₀' (mul_pos P.unit_pos px)).2 (ov.full.trans k)).trans H
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr] at H; linarith

theorem Region.Staged.length_eq {Y : Fibre (m + 1) K'} {f i} (int : Y.Integral 0 f) (o : Off Y.sites f)
    (h : X.Staged (𝒴 i) (coords m) (fun _ : Unit => border m) (fun _ : Unit => border m) (fun _ _ => p)
      ((Y.matrix (fun _ : Unit => border m) (fun _ : Unit => border m) (.of fun _ _ => f)).act (ball 0)) Y.unit) : Y.gauss.length 0 1 f = 1 := by
  rw [← sub_self (border m)] at int
  have a : Y.Acts (border m) (border m) f := ⟨int.mem, o⟩
  have e : (Y.matrix (fun _ : Unit => border m) (fun _ : Unit => border m) (.of fun _ _ => f)).act (ball 0) ≤
      ((Y.act (border m) (border m) f).act (ball 0)).map (.extend fun u => ⟨(), u⟩) := by
    simp only [Frames.matrix, Fintype.sum_unique, act_comp, act_ofMat, Matrix.of_apply]; grw [map_ball_le]
  have b := Y.act_le int o
  have l : ((Y.act (border m) (border m) f).act (ball 0)).map (.extend fun u => (⟨(), u⟩ : Σ _ : Unit, _)) ≤ ball 0 := by grw [b, map_ball_le]
  have pos : 0 < Y.unit * (border m).volume := mul_pos Y.unit_pos (Limit.Levels.volume_eq (ample_border (m := m)) ▸ pow_pos (mul_pos (ample_border 0) (ample_border 1)) m)
  have A := Y.gauss.len_act_le (D := border m) (E := border m) (a := f) (Y.integral_iff.2 int) o 1
  have g₁ : (Y.act (border m) (border m) f).act (Y.gauss.lattice (border m)) = (Y.act (border m) (border m) f).act (ball 0) := by
    rw [Y.gauss_lattice]; refine (act_mono _ inf_le_right).antisymm ?_
    nth_rw 1 [← a.comp_one, act_comp]
    exact act_mono _ (le_inf ((act_mono _ le_top).trans (by simp; rfl)) (Y.act_le (by simpa using Forms.Integral.one) fun _ => .one))
  rw [g₁, Y.rk_frame, sub_self, Y.gauss_lattice] at A
  have B := (len_mono_left e _ (within_ball l 1)).trans_eq (len_map _ _ _ (within_ball l 1))
  replace B := B.trans ((len_mono_right _ (((twist 1).mono inf_le_right).trans (by simpa [← Lin.Sub.map_le_iff] using map_ball_le ..))
    (by have := Y.gauss.act_within a; rw [g₁, Y.gauss_lattice] at this; exact this.trans (by within))).trans A)
  refine ((Y.gauss.length_le zero_le_one f).trans (by simpa using Y.gauss.rank_le_one f)).antisymm <|
    le_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun ε => (1 - ε) * (1 - 2 * ε)) ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left inf_le_left) ?_
  filter_upwards [Ioc_mem_nhdsGT one_pos] with ε ⟨x, y⟩
  have C := mul_rk_lead_le ((Y.matrix (fun _ : Unit => border m) (fun _ : Unit => border m) (.of fun _ _ => f)).act (ball 0)) y
  have D := (le_div_iff₀' Y.unit_pos).1 (h.le_lead g room generic unit (.of_le (e.trans l)) Y.unit_pos x)
  replace C := (mul_le_mul_of_nonneg_left D (sub_nonneg.2 y)).trans (C.trans ((len_mono_left inf_le_left _ (within_ball (e.trans l) 1)).trans B))
  simp only [Frames.List.depth, _root_.map_zero, neg_zero, sub_zero] at C
  exact le_of_mul_le_mul_left (by linarith) pos

end SteinbergForms.Filling.Stokes
