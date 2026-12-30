import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.Properties.ConstantFactor
import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.Properties.NewtonInequality

noncomputable section
namespace RankTwoForms.Lift
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField
open Set hiding diagonal

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {N F V Q : Amb K P} {X Y R J : K.Mod Unit} {S : Set Site} {A M ε θ : ℝ} {i : Bool}

namespace Kit.Data
variable {𝒦 : Kit.Data K P}

theorem Fits.mul_const {a b} (h : 𝒦.Fits N a b M ε) (q : Q.IsConst) (d : Disjoint N.sites Q.sites) : 𝒦.Fits (N * Q) a b M ε :=
  { h with counts := by simpa [q.gen] using h.counts.mul_const h.valid q d
           valid := h.valid.mul q.valid d
           unit_pos := by simpa [q.gen] using h.unit_pos }

namespace Exceeds
variable {a : Bool → ℝ} (x : 𝒦.Exceeds N a)
include x

theorem tot : N.tot ≤ a true + a false ∧ a true + a false ≤ N.tot + 2 * 𝒦.slack ^ 3 := by
  have ⟨_, _⟩ := x true; have ⟨_, _⟩ := x false
  rw [Amb.tot]; constructor <;> linarith

theorem vol (v : N.Valid) : N.vol ≤ a true * a false := mul_le_mul (x _).1 (x _).1 (v.deg_nonneg _) ((v.deg_nonneg _).trans (x _).1)

theorem mem (p : θ ∈ Icc 0 (min (N.deg true) (N.deg false))) : θ ∈ Icc 0 (min (a true) (a false)) := ⟨p.1, p.2.trans (min_le_min (x _).1 (x _).1)⟩

theorem mul_const (q : Q.IsConst) : 𝒦.Exceeds (N * Q) a := by simpa [Exceeds, q.deg] using x

end Exceeds

namespace BoundedDegreeHypotheses
variable (h : 𝒦.BoundedDegreeHypotheses A M ε)
include h

theorem slack_le (k : ℕ) (l : k ≤ 4 := by norm_num) : 99 * (𝒦.H ^ k * 𝒦.slack) ≤ 𝒦.η := by
  have o := h.one_le; have := h.slack_pos
  calc _ ≤ 99 * (𝒦.H ^ 4 * 𝒦.slack) := by gcongr
    _ = _ := by rw [slack]; field_simp

theorem le_mul_sq : 99 * 𝒦.H ^ 4 ≤ A * 𝒦.slack ^ 2 := by
  have o := h.one_le; have e := h.η_pos
  refine le_trans (le_div_self (by positivity) e h.η_le) (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right h.le_A (sq_nonneg _)))
  rw [slack]; field_simp

theorem cube_le (k : ℕ) (l : k ≤ 4 := by norm_num) : 99 * (𝒦.H ^ k * 𝒦.slack ^ 3) ≤ 𝒦.slack ^ 2 ∧ 99 * 𝒦.slack ^ 2 ≤ 𝒦.slack :=
  ⟨by linarith [mul_le_mul_of_nonneg_right ((h.slack_le k l).trans h.η_le) (sq_nonneg 𝒦.slack)],
    by linarith [mul_le_mul_of_nonneg_right ((h.slack_le 0).trans h.η_le) h.slack_pos.le]⟩

theorem sizes : 99 * 𝒦.H ≤ A ∧ 1 ≤ M ∧ M ^ 3 * ε ≤ 𝒦.slack ^ 3 := by
  have o := h.one_le; have p := h.slack_pos; have e := h.ε_pos; have m := h.le_M; have η := h.η_pos
  have a : 0 ≤ A := le_trans (by positivity) h.le_A
  have l : 99 * 𝒦.H ≤ A := by
    linarith [le_self_pow₀ o (n := 4) (by norm_num), h.le_mul_sq,
      mul_le_of_le_one_right a (by linarith [h.slack_le 0, h.η_le, (h.cube_le 0).2] : 𝒦.slack ^ 2 ≤ 1)]
  have M1 : 1 ≤ M := by linarith
  refine ⟨l, M1, le_of_mul_le_mul_left ?_ (by linarith : 0 < M)⟩
  calc _ = M ^ 4 * ε := by ring
    _ ≤ M ^ 9 * ε := by gcongr; norm_num
    _ ≤ (99 * 𝒦.H ^ 4 / 𝒦.η) ^ 3 * 𝒦.slack ^ 3 := h.ε_le.trans_eq (by rw [slack]; field_simp)
    _ ≤ _ := by gcongr ?_ * _; linarith [h.le_A]

theorem errors : 0 < ε ∧ ε ≤ M * ε ∧ M * ε ≤ M ^ 3 * ε ∧ 99 * (M ^ 3 * ε) ≤ 𝒦.slack ∧ 99 * 𝒦.slack ≤ 𝒦.η ∧ 𝒦.η ≤ 1 := by
  have ⟨_, o, _⟩ := h.sizes; have e := h.ε_pos; have ⟨_, _⟩ := h.cube_le 0
  have m {a b : ℕ} (l : a ≤ b) : M ^ a * ε ≤ M ^ b * ε := by gcongr
  refine ⟨e, ?_, ?_, ?_, ?_, h.η_le⟩ <;> linarith [h.slack_le 0, h.slack_pos, @m 0 1 (by simp), @m 1 3 (by simp)]

theorem vol_le {a} (x : 𝒦.Exceeds N a) (v : N.Valid) : a true * a false ≤ N.vol + (N.tot + 1) * 𝒦.slack ^ 3 := by
  have p := h.slack_pos; have := v.deg_nonneg true
  refine (mul_le_mul (x _).2 (x _).2 ((v.deg_nonneg _).trans (x _).1) (by positivity)).trans ?_
  rw [Amb.vol, Amb.tot]
  linarith [pow_le_pow_of_le_one p.le (by linarith [h.slack_le 0, h.η_le]) (by norm_num : 3 ≤ 6)]

theorem mul_vol_le {a} (x : 𝒦.Exceeds N a) (n : 𝒦.Frame N) (t : θ ∈ Icc 0 𝒦.H) : θ * (a true * a false) ≤ θ * N.vol + 𝒦.slack := by
  have v := h.plain_valid n.plain
  have p := h.slack_pos; have o := h.one_le; have ⟨_, _⟩ := h.cube_le 2; have := v.tot_nonneg; have := N.tot_le_size.trans n.size; have := t.2
  linarith [mul_le_mul_of_nonneg_left (h.vol_le x v) t.1, (by gcongr : θ * (N.tot + 1) * 𝒦.slack ^ 3 ≤ 𝒦.H * (𝒦.H + 𝒦.H) * 𝒦.slack ^ 3)]

theorem depth (t : θ ∈ Icc 0 𝒦.H) : θ ∈ Icc 0 M := ⟨t.1, by linarith [t.1, t.2, h.sizes.1, h.le_M]⟩

theorem deg_mem (n : 𝒦.Frame N) (i) : N.deg i ∈ Icc 0 𝒦.H :=
  have v := h.plain_valid n.plain; ⟨v.deg_nonneg i, (v.deg_le_tot i).trans (N.tot_le_size.trans n.size)⟩

theorem fits_of (c : 𝒦.Counted M ε N) (v : N.Valid) (q : Q.IsConst) (d : Disjoint N.sites Q.sites) (l : ∀ i, (N * Q).deg i ≤ 𝒦.H + A) :
    ∃ a, 𝒦.Exceeds (N * Q) a ∧ 𝒦.Fits (N * Q) (a true) (a false) M ε := by
  obtain ⟨a, x, c⟩ := c
  have ⟨_, _⟩ := h.cube_le 0
  have m (i) : a i ∈ Icc 0 M :=
    ⟨(v.deg_nonneg i).trans (x i).1, by linarith [(x.mul_const q i).2, l i, h.sizes.1, h.le_M, h.one_le, h.slack_le 0, h.η_le]⟩
  exact ⟨a, x.mul_const q, .mul_const ⟨h.toCanonical, c, v, one_pos.trans_le (h.one_le_unit _), h.sizes.2.1, m _, m _, h.ε_pos.le⟩ q d⟩

theorem fits (n : 𝒦.Frame N) : ∃ a, 𝒦.Exceeds N a ∧ 𝒦.Fits N (a true) (a false) M ε := by
  have m := h.deg_mem n
  obtain ⟨N, Q, p, q, d, rfl⟩ := n.exists_pure
  exact h.fits_of (h.counted p) (p.prod.valid_of fun _ => h.valid) q d fun i => by linarith [(m i).2, h.sizes.1, h.one_le]

theorem fits_knife (k : 𝒦.Knife A M ε i S V) (n : 𝒦.Frame N) (s : N.sites ⊆ S) : ∃ a, 𝒦.Exceeds (N * V) a ∧ 𝒦.Fits (N * V) (a true) (a false) M ε := by
  have m (j) : (N * V).deg j ≤ 𝒦.H + A := add_le_add (h.deg_mem n j).2 (by linarith [k.valid.deg_le_tot j, V.tot_eq i, k.deg, k.deg'])
  obtain ⟨N, Q, p, q, d, rfl⟩ := n.exists_pure
  have := k.disjoint
  rw [mul_right_comm] at m ⊢
  exact h.fits_of (k.counted p (by sites)) ((p.prod.valid_of fun _ => h.valid).mul k.valid (by sites)) q (by sites) m

theorem matched (k : 𝒦.Knife A M ε true S V) (n : 𝒦.Frame N) (s : N.sites ⊆ S) :
    ∃ a, 𝒦.Exceeds N a ∧ N.Matches V 𝒦.γ (𝒦.unit N.gen) (a true) (a false) A M ε := by
  obtain ⟨N, Q, p, q, d, rfl⟩ := n.exists_pure
  have := k.disjoint
  obtain ⟨a, x, m⟩ := k.matched rfl p (by sites)
  exact ⟨a, x.mul_const q, by simpa [q.gen] using m.mul_const (p.prod.valid_of fun _ => h.valid) k.valid q (by sites) (by sites)⟩

end BoundedDegreeHypotheses

theorem mem_min (t : 1 ≤ θ) (b : ∀ i, 2 * θ ≤ N.deg i) : θ ∈ Icc 0 (min (N.deg true) (N.deg false)) :=
  ⟨by linarith, le_min (by linarith [b true]) (by linarith [b false])⟩

end Kit.Data
end RankTwoForms.Lift
