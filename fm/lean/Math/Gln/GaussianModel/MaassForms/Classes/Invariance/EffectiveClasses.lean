import Gln.GaussianModel.MaassForms.Classes.Invariance.IntersectionFactorisation
import Gln.GaussianModel.MaassForms.Variety.Roof.Main

noncomputable section
namespace Maass.Varieties
open GaussianFoundations Filter Topology

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι} {ξ η : 𝓕.Cl}
  {c : 𝓕.Chow} {t δ : ℝ} {X Y : ∀ n, Sys (Ω n)}

def Effective (ξ : 𝓕.Cl) : Prop := ∀ᶠ k in 𝓕.slow, 0 ≤ (𝓕.scale k).num (𝓕.up k ξ)

variable [Nonempty ι]

theorem effective_of_nonneg (h : 0 ≤ ξ) : Effective ξ := (up_mono h).mono fun _ h => by simpa using num_mono h

theorem Nef.effective (h : Nef ξ) : Effective ξ := effective_of_nonneg h.nonneg

theorem effective_iff_precedes (x : 𝓕.Rational X) (y : 𝓕.Rational Y) : Effective (𝓕.cls Y - 𝓕.cls X) ↔ 𝓕.Precedes X Y := by
  refine ⟨fun h => precedes_of_moving x y (Eventually.mono h fun k h ξ n => ?_), fun h => ?_⟩
  · rw [mul_comm]; exact num_nonneg_iff.1 h _ ((Moving.of n).pow _)
  · filter_upwards [h.slow, up_cls x, up_cls y, x.slow, y.slow] with k h a b x y
    simpa [a, b] using num_le_iff.2 fun _ => h.inter_le x.rational y.rational

theorem Moving.eventually_up (m : Moving c) : ∀ᶠ k in 𝓕.slow, Moving (𝓕.upChow k c) := by
  induction m with
  | one => simp [Moving.one]
  | of n => exact n.up.mono fun _ n => by simpa using .of n
  | add _ _ a b => filter_upwards [a, b] with _ a b; simpa using a.add b
  | mul _ _ a b => filter_upwards [a, b] with _ a b; simpa using a.mul b
  | smul p _ a => filter_upwards [a] with _ a; simpa using a.smul p

theorem eventually_vol_up (ξ : 𝓕.Cl) : ∀ᶠ k in 𝓕.slow, (𝓕.scale k).vol (𝓕.up k ξ) = 𝓕.vol ξ :=
  (inter_up ((ξ : 𝓕.Chow) ^ Fintype.card ι)).mono fun _ h => congrArg (· / _) (by simpa using h)

variable (𝓕) in
theorem eventually_up_rulings : ∀ᶠ k in 𝓕.slow, 𝓕.up k 𝓕.rulings = (𝓕.scale k).rulings :=
  (eventually_all.2 𝓕.up_ruling).mono fun _ h => by simp [rulings, h]

theorem exists_vol_add_lt (h : 𝓕.vol ξ < t) (η : 𝓕.Cl) : ∃ ε > (0 : ℝ), 𝓕.vol (ξ + ε • η) < t :=
  (ContinuousAt.eventually_lt (f := fun ε : ℝ => 𝓕.vol (ξ + ε • η)) (g := fun _ => t)
    (by simpa only [vol, Cl.coe_add, Cl.coe_smul] using ((Invariance.continuous_pow ..).div_const _).continuousAt) continuousAt_const (by simpa)).exists_gt

theorem exists_cls_sub_cls (ξ : 𝓕.Cl) : ∃ X Y, 𝓕.Rational X ∧ 𝓕.Rational Y ∧ ξ = 𝓕.cls Y - 𝓕.cls X := by
  obtain ⟨_, _, a, b, rfl⟩ := ξ.exists_sub
  obtain ⟨Y, y, rfl⟩ := a.exists_cls; obtain ⟨X, x, rfl⟩ := b.exists_cls
  exact ⟨X, Y, x, y, rfl⟩

namespace Effective

@[simp] theorem zero : Effective (0 : 𝓕.Cl) := effective_of_nonneg le_rfl

theorem add (h : Effective ξ) (h' : Effective η) : Effective (ξ + η) := (Eventually.and h h').mono fun _ h => by simpa using add_nonneg h.1 h.2

theorem smul (h : Effective ξ) (p : 0 ≤ t) : Effective (t • ξ) := Eventually.mono h fun _ h => by simpa using smul_nonneg p h

theorem of_forall_add (ρ : 𝓕.Cl) (h : ∀ ε > (0 : ℝ), Effective (ξ + ε • ρ)) : Effective ξ := by
  filter_upwards [eventually_countable_forall.2 fun m : ℕ => h (1 / (m + 1)) (by positivity)] with k h
  refine num_nonneg_iff.2 fun d m => ?_
  simpa using ge_of_tendsto' ((tendsto_one_div_add_atTop_nhds_zero_nat.mul_const ((𝓕.scale k).inter (𝓕.up k ρ * d))).const_add
    ((𝓕.scale k).inter (𝓕.up k ξ * d))) (b := 0) fun n => by simpa [add_mul] using num_nonneg_iff.1 (h n) d m

theorem num_nonneg (h : Effective ξ) : 0 ≤ 𝓕.num ξ := num_nonneg_iff.2 fun d m => by
  obtain ⟨k, h, m, e⟩ := (Eventually.and h (m.eventually_up.and (inter_up ((ξ : 𝓕.Chow) * d)))).exists
  simpa [← e] using num_nonneg_iff.1 h _ m

theorem num_le (h : Effective (η - ξ)) : 𝓕.num ξ ≤ 𝓕.num η := by simpa using h.num_nonneg

theorem up (h : Effective ξ) : ∀ᶠ k in 𝓕.slow, Effective (𝓕.up k ξ) := by
  obtain ⟨X, Y, x, y, rfl⟩ := exists_cls_sub_cls ξ
  filter_upwards [((effective_iff_precedes x y).1 h).slow, up_cls x, up_cls y, x.slow, y.slow] with k h a b x y
  rwa [map_sub, a, b, effective_iff_precedes x.rational y.rational]

private theorem diskant_aux (h : Effective (η - ξ)) (hx : Nef ξ) (hy : Nef η) (p : 0 < 𝓕.vol η) (d : 0 ≤ δ)
    (l : 𝓕.vol η < 𝓕.vol ξ + δ ^ Fintype.card ι * 𝓕.vol η) : (1 - δ) • 𝓕.num η ≤ 𝓕.num ξ := by
  obtain o | o := le_total (1 - δ) 0
  · exact (smul_nonpos_of_nonpos_of_nonneg o (Moving.of hy).num_nonneg).trans (Moving.of hx).num_nonneg
  obtain ⟨X, x, rfl⟩ := hx.exists_cls; obtain ⟨Y, y, rfl⟩ := hy.exists_cls
  obtain ⟨ε, e, l⟩ := exists_vol_add_lt l 𝓕.rulings
  rw [← map_smul]; refine num_le_iff.2 fun c m => frequently_const.1 ((((effective_iff_precedes x y).1 h).frequently e).mp ?_)
  filter_upwards [up_cls x, up_cls y, m.eventually_up, 𝓕.eventually_up_rulings, 𝓕.inter_up (𝓕.cls X * c), 𝓕.inter_up (𝓕.cls Y * c),
    eventually_vol_up (𝓕.cls X), eventually_vol_up (𝓕.cls Y), eventually_vol_up (𝓕.cls Y + ε • 𝓕.rulings)] with k a b m u i j v w z ⟨R, r, f, g, h⟩
  have f := a ▸ f.cls_le (x.over.pows k) r
  have g := b ▸ g.cls_le (y.over.pows k) r
  have lo := vol_le_of_num (b ▸ .cls _) (.cls R) (num_mono g)
  have hi := vol_le_of_num (.cls R) ((Nef.cls _).add ((nef_rulings _).smul e.le)) (num_mono h)
  rw [map_add, map_smul, u, b] at z; rw [w] at lo
  have := (mul_le_mul_of_nonneg_left (num_le_iff.1 (num_mono g) _ m) o).trans
    (Varieties.diskant (a ▸ .cls _) (.cls R) f (p.trans_le lo) d (by nlinarith [pow_nonneg d (Fintype.card ι)]) m)
  simpa [← i, ← j] using this

theorem diskant (h : Effective (η - ξ)) (x : Nef ξ) (y : Nef η) (p : 0 < 𝓕.vol η) (d : 0 ≤ δ)
    (l : 𝓕.vol η - 𝓕.vol ξ ≤ δ ^ Fintype.card ι * 𝓕.vol η) : Effective (ξ - (1 - δ) • η) := of_forall_add η fun ε e => by
  filter_upwards [h.up, x.up, y.up, eventually_vol_up ξ, eventually_vol_up η] with k h x y a b
  have : δ ^ Fintype.card ι * 𝓕.vol η < (δ + ε) ^ Fintype.card ι * 𝓕.vol η := by gcongr; simpa
  have := sub_nonneg.2 (diskant_aux (δ := δ + ε) (by simpa using h) x y (b ▸ p) (by positivity) (by rw [a, b]; linarith))
  convert this using 1; simp; module

theorem of_vol_le (h : Effective (η - ξ)) (x : Nef ξ) (y : Nef η) (p : 0 < 𝓕.vol η) (l : 𝓕.vol η ≤ 𝓕.vol ξ) : Effective (ξ - η) := by
  simpa using h.diskant x y p le_rfl (by simpa)

end Effective

theorem effective_of_sq (d : Fintype.card ι = 2) (p : ∀ i, 0 ≤ 𝓕.degree i ξ) (q : 0 ≤ 𝓕.inter (ξ * ξ)) : Effective ξ := by
  classical
  obtain ⟨X, Y, x, y, e⟩ := exists_cls_sub_cls ξ
  refine e ▸ (effective_iff_precedes x y).2 (riemann d x y e ?_ q).1
  simp only [rulings, Cl.coe_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  obtain ⟨i, h⟩ := Finset.card_eq_one.1 (show ({j}ᶜ : Finset ι).card = 1 by simp [Finset.card_compl, d])
  simpa [degree_apply, ← h] using p i

theorem eventually_effective (ξ : 𝓕.Cl) : ∀ᶠ t : ℝ in atTop, Effective (t • 𝓕.rulings - ξ) := by
  obtain ⟨Y, X, -, x, rfl⟩ := exists_cls_sub_cls ξ
  have p : 0 < 𝓕.inter ((𝓕.rulings : 𝓕.Chow) ^ Fintype.card ι) := by
    have : 𝓕.vol 𝓕.rulings = 1 := by simpa [rulings] using 𝓕.vol_sum_rulings 1
    rw [eq_of_div_eq_one this]; positivity
  obtain ⟨m, d⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
  filter_upwards [eventually_gt_atTop 0, (tendsto_id.atTop_mul_const p).eventually_gt_atTop
    ((m + 1) * 𝓕.inter ((𝓕.rulings : 𝓕.Chow) ^ m * 𝓕.cls X))] with t t0 l
  obtain ⟨V, v, e⟩ := (𝓕.nef_rulings.smul t0.le).exists_cls
  have := (siu_theorem x v (mul_pos (pow_pos t0 m) (sub_pos.2 l)) (by simp [e, d, smul_pow]; ring_nf; rfl)).1
  convert ((effective_iff_precedes x v).2 this).add (Nef.cls Y).effective using 1; rw [e]; abel

end Maass.Varieties
