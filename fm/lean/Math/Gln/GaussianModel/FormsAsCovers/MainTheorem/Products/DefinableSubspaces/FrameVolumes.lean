import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.SmallTwistBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.SumWithFreeSheaf
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Polytopes.ExcessVolume

noncomputable section

namespace FormsAsCovers.Summit.Products

open CategoryTheory QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Products.Lat
open Summit.Model (dim)
open Roofs (Cv)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} (F : Frame ι X H) {g e : Point} {ε : ℝ}

structure Lat.Frame.IsFull : Prop where
  chart : (X.chart F.n₀).H ∘ X.val F.n₀ ∈ Deg H
  nonneg (n) : 0 ≤ (F.one.deg n).1 ∧ 0 ≤ (F.two.deg n).1 ∧ 0 ≤ (F.slow.deg n).1
  zero (n) : F.fast.vertex n 0 = 0
  share : ∃ C, ∀ᶠ n in F.𝒰, X.vol (F.deg 1 n) ≤ C * X.vol ↑(F.one.deg n + F.two.deg n + F.fast.deg n + F.slow.deg n)
  slow : ∀ ε > 0, ∀ᶠ n in F.𝒰, X.vol (F.deg (Function.update 1 .slow 0) n) ≤ ε * X.vol (F.deg 1 n)
  fast : ∀ ε > 0, ∀ᶠ n in F.𝒰, X.vol ↑(F.one.deg n + F.two.deg n + F.slow.deg n) ≤ ε * X.vol (F.deg 1 n)

namespace Bridges

def point (a b c s ρ : ℚ≥0) : Point | .one => a | .two => b | .fast => c | .slow => s | .round | .rest => ρ

@[simp] theorem point_apply (a b c s ρ) : letI g := point a b c s ρ
    g .one = a ∧ g .two = b ∧ g .fast = c ∧ g .slow = s ∧ g .round = ρ ∧ g .rest = ρ := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem deg_eq (g n) : F.deg g n = (g .one : ℝ) • F.one.deg n + (g .two : ℝ) • F.two.deg n + (g .fast : ℝ) • F.fast.deg n + (g .slow : ℝ) • F.slow.deg n +
    (g .round : ℝ) • F.round n + (g .rest : ℝ) • F.rest n := by
  rw [Frame.deg, show (Finset.univ : Finset Dir) = {Dir.one, Dir.two, Dir.fast, Dir.slow, Dir.round, Dir.rest} from rfl]; simp [Frame.dir, add_assoc]

theorem vol_eq {a : Deg H} (c : Cv a) : X.vol a = dim (Summit.Free.sheaf X.self one_pos H).M a := ((Summit.Free.dim_module c).trans (one_mul _)).symm

theorem finite_sheaf {Y : X.Over} (E : Y.Sheaf H) (a) : Module.Finite Y.Cᵐᵒᵖ (E.M.obj a) := inferInstance

theorem vol_nonneg (g n) : 0 ≤ X.vol (F.deg g n) := Model.dim_nonneg.trans_eq (vol_eq (cv_frame_deg F g n)).symm

theorem vol_pos (n) : 0 < X.vol (F.deg 1 n) := by
  obtain ⟨c, p, k⟩ := isAmpleDegree_deg F (g := 1) (fun _ => one_pos) n
  have l := Cv.smul (a := Tests.Space.polar H) H.2 (c / 2)
  exact (F.big.smul (half_pos p)).pos.trans_le ((vol_eq l).trans_le ((dim_le (Model.Over.Sheaf.regular _) l ⟨_, half_pos p, k.is⟩).trans_eq (vol_eq (cv_frame_deg F 1 n)).symm))

theorem exists_vol_le (h : ∀ i, e i = 0 → g i = 0) : ∃ C > 0, ∀ n, X.vol (F.deg g n) ≤ C * X.vol (F.deg e n) := by
  obtain ⟨K, p, l⟩ := ((eventually_gt_atTop (0 : ℝ)).and (eventually_all.2 fun i => show ∀ᶠ K : ℝ in atTop, g i ≤ K * e i from (eq_zero_or_pos (e i)).elim
    (fun z => by simp [z, h i z]) fun p => (tendsto_id.atTop_mul_const (mod_cast p)).eventually_ge_atTop _)).exists
  refine ⟨(d + 1) * K ^ d, by positivity, fun n => ?_⟩
  rw [mul_assoc, ← X.vol_smul (F.convex_deg e n) p.le, ← Submodule.coe_smul, vol_eq (cv_frame_deg ..), vol_eq ((cv_frame_deg F e n).smul K)]
  have := finite_sheaf (Summit.Free.sheaf X.self one_pos H)
  exact relLength_bot_le_succ_mul (Summit.Free.sheaf X.self one_pos H).regular (fun a b x _ => (⊤ : GradedSubmodules _).2 a b x) (F.convex_deg g n) (convex_smul_deg_sub_deg F l n)

theorem vol_slow (g : Point) (k : ℕ) (n) : X.vol (F.deg (g + Dir.slow.by (k * g .slow)) n) ≤ (k + 1) * X.vol (F.deg g n) := by
  obtain ⟨x, dv⟩ := divides_pencil F X.self.flat (i := .slow) rfl (g .slow) n
  rw [vol_eq (cv_frame_deg ..), vol_eq (cv_frame_deg ..)]
  have := finite_sheaf (Summit.Free.sheaf X.self one_pos H)
  exact (flows_top dv (Summit.Free.sheaf X.self one_pos H).regular (cv_frame_deg ..)).excess_le_mul_along_pencil (A := fun _ => ⊥) (fun _ _ _ => bot_le)
    (convex_smul_deg_sub_deg F (K := 1) (g := Dir.slow.by (g .slow)) (e := g) (fun i => by cases i <;> simp) n).is k (by rw [F.deg_add, F.deg_by, F.deg_by]; push_cast; module) (cv_frame_deg ..)

theorem isPoly_deg {m} (a : g .round = 0) (b : g .rest = 0) (l : (F.r₁ + 1) * ((F.r₂ + 1) * 4) ≤ m) (n) : IsPoly X F.n₀ m (F.deg g n) := by
  classical
  refine ⟨Finset.univ.image fun j : _ × _ × _ × _ => (g .one : ℚ) • F.one.vertex n j.1 + (g .two : ℚ) • F.two.vertex n j.2.1 + (g .fast : ℚ) • F.fast.vertex n j.2.2.1 +
    (g .slow : ℚ) • F.slow.vertex n j.2.2.2, by simp, Finset.card_image_le.trans (by simpa), fun p => ?_⟩
  obtain ⟨⟨i, e₁⟩, l₁⟩ := F.first.greatest (g .one) n p
  obtain ⟨⟨j, e₂⟩, l₂⟩ := F.second.greatest (g .two) n p
  obtain ⟨⟨k, e₃⟩, l₃⟩ := F.fastAxis.greatest (g .fast) n p
  obtain ⟨⟨l, e₄⟩, l₄⟩ := F.slowAxis.greatest (g .slow) n p
  rw [show F.deg g n = F.deg (Dir.one.by (g .one)) n + F.deg (Dir.two.by (g .two)) n + F.deg (Dir.fast.by (g .fast)) n + F.deg (Dir.slow.by (g .slow)) n by simp [deg_eq, a, b]]
  simp only [Finset.sup'_image, Function.comp_def, map_add]
  exact le_antisymm (Finset.le_sup'_of_le _ (Finset.mem_univ (i, j, k, l)) congr($e₁ + $e₂ + $e₃ + $e₄).ge)
    (Finset.sup'_le _ _ fun _ _ => add_le_add (add_le_add (add_le_add (l₁ ⟨_, rfl⟩) (l₂ ⟨_, rfl⟩)) (l₃ ⟨_, rfl⟩)) (l₄ ⟨_, rfl⟩))

variable {F} (full : F.IsFull) {L w σ : ℚ≥0}
include full

theorem exists_share (a : 0 < L) (b : 0 < w) (c : 0 < σ) : ∃ C > 0, ∀ᶠ n in F.𝒰, X.vol (F.deg 1 n) ≤ C * X.vol (F.deg (point L L w σ 0) n) := by
  obtain ⟨A, h⟩ := full.share
  obtain ⟨C, p, k⟩ := exists_vol_le F (g := point 1 1 1 1 0) (e := point L L w σ 0) fun i => by cases i <;> simp [a.ne', b.ne', c.ne']
  refine ⟨max A 1 * C, by positivity, h.mono fun n h => h.trans ?_⟩
  rw [show F.one.deg n + F.two.deg n + F.fast.deg n + F.slow.deg n = F.deg (point 1 1 1 1 0) n by simp [deg_eq], mul_assoc]
  exact mul_le_mul (le_max_left ..) (k n) (vol_nonneg ..) (by positivity)

theorem eventually_vol_le (L σ) (p : 0 < ε) : ∀ᶠ n in F.𝒰, X.vol (F.deg (point L L 0 σ 0) n) ≤ ε * X.vol (F.deg 1 n) := by
  obtain ⟨C, q, k⟩ := exists_vol_le F (g := point L L 0 σ 0) (e := point 1 1 0 1 0) fun j => by cases j <;> simp
  refine (full.fast _ (div_pos p q)).mono fun n l => (k n).trans ?_
  rw [show F.deg (point 1 1 0 1 0) n = F.one.deg n + F.two.deg n + F.slow.deg n by simp [deg_eq]]
  grw [l]; exact le_of_eq (by field_simp)

theorem deg_fast (w : ℚ≥0) (n p) : (F.deg (Dir.fast.by w) n).1 p = max 0 (X.val F.n₀ p ((w : ℚ) • F.fast.vertex n 1)) := by
  obtain ⟨⟨j, e⟩, l⟩ := F.fastAxis.greatest w n p
  refine le_antisymm (e.ge.trans ?_) (max_le (l ⟨0, by simp [full.zero]⟩) (l ⟨1, rfl⟩))
  exact Fin.forall_fin_two (p := fun j => X.val F.n₀ p ((w : ℚ) • F.fast.vertex n j) ≤ _) |>.2 ⟨le_max_of_le_left (by simp [full.zero]), le_max_right ..⟩ j

theorem eventually_degrees (a : 0 < L) (b : 0 < w) (c : 0 < σ) {m} (l : (F.r₁ + 1) * ((F.r₂ + 1) * 4) ≤ m) (p : g.Pos) (le : point L L w σ 0 ≤ g) : ∀ᶠ n in F.𝒰,
    Degrees X F.n₀ m (F.deg g n) (F.deg (point L L w σ 0) n) (F.deg (Dir.fast.by w) n) ((w : ℚ) • F.fast.vertex n 1) := by
  obtain ⟨C, z, h⟩ := exists_share full a b c
  filter_upwards [h, eventually_vol_le full L σ (inv_pos.2 (mul_pos two_pos z))] with n h k
  have pos := pos_of_mul_pos_right ((vol_pos F n).trans_le h) z.le
  refine ⟨F.big, full.chart, isAmpleDegree_deg F p n, isPoly_deg F rfl rfl l n, fun p => ?_, (convex_smul_deg_sub_deg F (K := 1) (fun i => by simpa using le i) n).is (by rw [one_smul]),
    deg_fast full w n, pos, ?_⟩
  · obtain ⟨x, y, z⟩ := full.nonneg n
    have := (le_max_left ..).trans_eq (deg_fast full w n p).symm
    simp [deg_eq] at this ⊢
    linarith [mul_nonneg (cast_nonneg L) (x p), mul_nonneg (cast_nonneg L) (y p), mul_nonneg (cast_nonneg σ) (z p)]
  · have four : (4 : ℝ) ≤ m := mod_cast le_trans (by nlinarith) l
    have := Model.vol_add_smul_le (X := X) (F.convex_deg (point L L 0 σ 0) n) (F.convex_deg (Dir.fast.by ((m + 1) * w)) n) (t := (m + 1)⁻¹) (by positivity)
      (inv_le_one_of_one_le₀ (by simp))
    rw [show (F.deg (point L L 0 σ 0) n).1 + (((m + 1)⁻¹ : ℚ) : ℝ) • (F.deg (Dir.fast.by ((m + 1) * w)) n).1 = F.deg (point L L w σ 0) n by
        simp [deg_eq]; match_scalars <;> field_simp,
      show (F.deg (point L L 0 σ 0) n).1 + F.deg (Dir.fast.by ((m + 1) * w)) n = F.deg (point L L w σ 0) n + m • (F.deg (Dir.fast.by w) n).1 by simp [deg_eq, -nsmul_eq_mul]; module,
      ← sub_le_iff_le_add'] at this
    push_cast at this
    rw [le_inv_mul_iff₀ (by positivity)] at this k
    have : 2 * X.vol (F.deg (point L L 0 σ 0) n) ≤ X.vol (F.deg (point L L w σ 0) n) := by nlinarith
    nlinarith

end Bridges

end FormsAsCovers.Summit.Products
