import Gln.GaussianModel.SteinbergForms.Leaf.Period.TwoPeriods

noncomputable section
namespace SteinbergForms.Leaf
open SteinbergRankThree.Datum (ℓ)
open Roots (log unity fn)
open Matrix Finset Filter Function
open scoped NNReal Topology
variable {S : Type} {𝒰 : Ultrafilter S}

def Null (𝒰 : Ultrafilter S) (f : S → ℝ≥0) : Prop := Tendsto f 𝒰 (𝓝 0)
variable {f g : S → ℝ≥0}
theorem null_iff : Null 𝒰 f ↔ ∀ ε > 0, ∀ᶠ s in 𝒰, f s < ε := NNReal.nhds_zero_basis.tendsto_right_iff
theorem not_null : ¬Null 𝒰 f ↔ ∃ c > 0, ∀ᶠ s in 𝒰, c ≤ f s := by simp [null_iff]
namespace Null
theorem zero : Null 𝒰 fun _ => 0 := tendsto_const_nhds
theorem mono' (h : Null 𝒰 f) (l : ∀ᶠ s in 𝒰, g s ≤ f s) : Null 𝒰 g := tendsto_nhds_bot_mono h l
theorem mono (h : Null 𝒰 f) (l : ∀ s, g s ≤ f s) : Null 𝒰 g := h.mono' (.of_forall l)
theorem const_mul (h : Null 𝒰 f) (c) : Null 𝒰 (c * f ·) := by simpa [Null] using Tendsto.const_mul c h
theorem mul (h : Null 𝒰 f) (b : ∃ C, ∀ᶠ s in 𝒰, g s ≤ C) : Null 𝒰 fun s => f s * g s :=
  let ⟨C, b⟩ := b; (h.const_mul C).mono' (b.mono fun s b => by grw [b, mul_comm])
theorem max (h : Null 𝒰 f) (k : Null 𝒰 g) : Null 𝒰 fun s => max (f s) (g s) := by simpa [Null] using Tendsto.max h k
theorem cancel (h : Null 𝒰 fun s => f s * g s) (k : ¬Null 𝒰 f) : Null 𝒰 g :=
  let ⟨c, p, k⟩ := not_null.1 k; (h.const_mul c⁻¹).mono' (k.mono fun s k => by grw [← k, inv_mul_cancel_left₀ p.ne'])
theorem sum {ι R : Type} [Ring R] {v : S → Valuation R ℝ≥0} {t : Finset ι} {f : ι → S → R} (h : ∀ i, Null 𝒰 fun s => v s (f i s)) :
    Null 𝒰 fun s => v s (∑ i ∈ t, f i s) := by
  induction t using Finset.cons_induction with
  | empty => simpa using zero
  | cons i t _ k => exact ((h i).max k).mono fun s => by rw [sum_cons]; exact (v s).map_add ..
end Null

variable [SteinbergRankThree.Datum] {K : Type} [NontriviallyNormedField K] [NormedAlgebra ℚ_[ℓ] K] [InC K] {n : ℕ}

theorem exists_limit {E : Type} [NormedAddCommGroup E] [ProperSpace E] {c : S → E} {C} (h : ∀ᶠ s in 𝒰, ‖c s‖ ≤ C) : ∃ d, Tendsto c 𝒰 (𝓝 d) :=
  ((isCompact_closedBall (0 : E) C).ultrafilter_le_nhds' (𝒰.map c) (h.mono fun _ => mem_closedBall_zero_iff.2)).imp fun _ => And.right
theorem null_of_tendsto {E : Type} [NormedAddCommGroup E] {c : S → E} {d} (h : Tendsto c 𝒰 (𝓝 d)) : Null 𝒰 (‖c · - d‖₊) := by
  simpa [Null] using (h.sub_const d).nnnorm

variable (K 𝒰) in
def small : Submodule ℚ_[ℓ] (S → Roots K) where
  carrier := {x | Null 𝒰 fun s => (x s).height}
  zero_mem' := by simpa using Null.zero
  add_mem' a b := (a.max b).mono fun _ => Roots.height_add_le le_sup_left le_sup_right
  smul_mem' c _ a := (a.const_mul _).mono fun _ => (Roots.height_smul c).le

def Bdd (x : S → Roots K) : Prop := ∃ C, ∀ s, (x s).height ≤ C

theorem Roots.gauss_le_iff {x y : Roots ℂ_[ℓ]} (h : y ≠ 0) (c : ℚ_[ℓ]) : gauss y.size (fn x) ≤ ‖c‖₊ ^ y.size * ‖y‖₊ ↔ x.height ≤ ‖c‖₊ * y.height := by
  have p := size_pos h
  rw [← gauss_fn le_rfl (le_mul_of_one_le_left p.le ell_gt.le), ← gauss_smul p, ← map_smul, gauss_fn_le_iff p, ← height_smul, height_le_iff]

variable (𝒰) in
structure Tame (y : S → Roots ℂ_[ℓ]) : Prop where
  bdd : Bdd y
  big : y ∉ small 𝒰 ℂ_[ℓ]

namespace Tame
variable {x y : S → Roots ℂ_[ℓ]} (h : Tame 𝒰 y)
include h

theorem ne : ∀ᶠ s in 𝒰, y s ≠ 0 := let ⟨_, p, k⟩ := not_null.1 h.big; k.mono fun _ k => Roots.height_eq_zero.not.1 (p.trans_le k).ne'

theorem size : ∃ r > 0, ∃ ρ > 0, Tendsto (‖y ·‖₊) 𝒰 (𝓝 r) ∧ Tendsto (fun s => (y s).size) 𝒰 (𝓝 ρ) := by
  obtain ⟨⟨C, b⟩, c, p, k⟩ := And.intro h.bdd (not_null.1 h.big)
  obtain ⟨⟨d, l, D⟩, e, q, E⟩ := And.intro (Roots.exists_norm_le ℂ_[ℓ] C) (Roots.exists_le_norm ℂ_[ℓ] p)
  obtain ⟨r, m, t⟩ := (isCompact_Icc (a := e) (b := d)).ultrafilter_le_nhds' (𝒰.map (‖y ·‖)) (k.mono fun s k => ⟨E _ k, D _ (b s)⟩)
  have o := q.trans_le m.1
  exact ⟨⟨r, o.le⟩, o, _, mul_pos_of_neg_of_neg (by simpa using ell_inv_lt) (Real.logb_neg ell_gt o (m.2.trans_lt l)), NNReal.tendsto_coe.1 t,
    (Tendsto.logb t o.ne').const_mul (-(1 - (ℓ : ℝ)⁻¹))⟩

theorem leg_null (m : x ∈ small 𝒰 ℂ_[ℓ]) : Null 𝒰 fun s => (y s).leg (fn (x s)) := null_iff.2 fun ε e => by
  obtain ⟨r, -, ρ, q, -, t⟩ := h.size
  obtain ⟨b, p, k⟩ := not_null.1 h.big
  obtain ⟨c, o, l⟩ := NormedField.exists_nnnorm_lt ℚ_[ℓ] (NNReal.rpow_pos (p := ρ⁻¹) e)
  filter_upwards [h.ne, k, null_iff.1 m _ (mul_pos o p), (tendsto_const_nhds.nnrpow t (.inr q)).eventually_lt_const ((NNReal.lt_rpow_inv_iff q).1 l)] with s n k m l
  exact (((Roots.leg_le_gauss _ n).trans ((Roots.gauss_le_iff n c).2 (by grw [← k, m]))).trans (mul_le_of_le_one_right' (Roots.norm_lt_one _).le)).trans_lt l

theorem leg_bdd (m : Bdd x) : ∃ C, ∀ᶠ s in 𝒰, (y s).leg (fn (x s)) ≤ C := by
  obtain ⟨r, -, ρ, q, -, t⟩ := h.size
  obtain ⟨⟨C, m⟩, b, p, k⟩ := And.intro m (not_null.1 h.big)
  obtain ⟨c, o⟩ := NormedField.exists_lt_nnnorm ℚ_[ℓ] (C / b)
  use ‖c‖₊ ^ ρ + 1
  filter_upwards [h.ne, k, (tendsto_const_nhds.nnrpow t (.inr q)).eventually_le_const (lt_add_one (‖c‖₊ ^ ρ))] with s n k l
  exact (((Roots.leg_le_gauss _ n).trans ((Roots.gauss_le_iff n c).2 (by grw [← k, m, ← o, div_mul_cancel₀ _ p.ne']))).trans
    (mul_le_of_le_one_right' (Roots.norm_lt_one _).le)).trans l

theorem exists_smul (m : Bdd x) (o : Null 𝒰 fun s => (y s).leg (fn (x s))) : ∃ c : ℚ_[ℓ], x - c • y ∈ small 𝒰 ℂ_[ℓ] := by
  obtain ⟨r, p, ρ, q, u, t⟩ := h.size
  choose! c e using fun s (n : y s ≠ 0) => Roots.exists_leg_eq n (x s)
  obtain ⟨⟨C, m⟩, D, b⟩ := And.intro m h.bdd
  have z : Null 𝒰 fun s => (x s - c s • y s).height := null_iff.2 fun ε f => by
    obtain ⟨d, v, l⟩ := NormedField.exists_nnnorm_lt ℚ_[ℓ] (show 0 < ε / (D + 1) by positivity)
    filter_upwards [h.ne, Tendsto.eventually_lt o ((tendsto_const_nhds.nnrpow t (.inr q)).mul u) (mul_pos (NNReal.rpow_pos v) p)] with s n k
    grw [(Roots.gauss_le_iff n d).1 (e s n ▸ k.le), b, (lt_add_one D).le, ← lt_div_iff₀ (by positivity)]; exact l
  obtain ⟨a, p, k⟩ := not_null.1 h.big
  obtain ⟨d, t⟩ := exists_limit (𝒰 := 𝒰) (c := c) (C := (max C 1 / a : ℝ≥0)) <| by
    filter_upwards [k, null_iff.1 z 1 one_pos] with s k z
    have := Roots.height_sub_le (C := max C 1) (le_sup_of_le_left (m s)) (le_sup_of_le_right z.le)
    grw [sub_sub_cancel, Roots.height_smul, ← k, ← le_div_iff₀ p] at this; exact this
  refine ⟨d, (z.max ((null_of_tendsto t).mul ⟨D, .of_forall b⟩)).mono fun s => ?_⟩
  rw [← Roots.height_smul, show (x - d • y) s = x s - c s • y s + (c s - d) • y s by simp [sub_smul]]; exact Roots.height_add_le le_sup_left le_sup_right

omit h in
theorem const {y : Roots ℂ_[ℓ]} (h : y ≠ 0) : Tame 𝒰 fun _ => y := ⟨⟨_, fun _ => le_rfl⟩, fun k => h (Roots.height_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds k))⟩
end Tame

namespace Shtuka
variable (z : Shtuka K n)

variable (n) in
abbrev Both := (Fin n → ℚ_[ℓ]) × (Fin n → ℚ_[ℓ])

def row : Both n →ₗ[ℚ_[ℓ]] Fin n → Roots K := z.site.coprod ((LinearMap.toSpanSingleton ℚ_[ℓ] (Roots K) unity).compLeft _)
theorem row_apply (x j) : z.row x j = z.site x.1 j + x.2 j • unity := rfl

theorem log_row [NeZero n] (x) : ∃ α, ∀ j, log (z.row x j) = α * z.period j := by
  obtain ⟨-, -, α, h⟩ := z.period_spec
  exact ⟨∑ i, x.1 i • α i, fun j => by simp only [Shtuka.log] at h; simp [row_apply, site_apply, h, sum_mul]⟩

theorem height_site_le {z : Shtuka K n} {C} (h : ∀ i j, (z.entry i j).height ≤ C) (s j) : (z.site s j).height ≤ ‖s‖₊ * C :=
  z.site_apply s j ▸ Roots.height_sum_le fun i _ => by grw [Roots.height_smul, h, nnnorm_le_pi_nnnorm s]

theorem height_row_le {z : Shtuka K n} {C} (h : ∀ i j, (z.entry i j).height ≤ C) (x j) : (z.row x j).height ≤ ‖x‖₊ * max C (unity : Roots K).height :=
  Roots.height_add_le ((height_site_le h ..).trans (mul_le_mul' (norm_fst_le x) le_sup_left))
    ((Roots.height_smul (x.2 j)).trans_le (mul_le_mul' ((norm_le_pi_norm ..).trans (norm_snd_le x)) le_sup_right))

variable [NeZero n] (h : Fin n → Both n)
def mix : Shtuka K n := ⟨fun i => z.row (h i), fun i i' j j' => by choose α e using z.log_row; simp only [e]; ring⟩

theorem mat_mix_update [DecidableEq (Fin n)] (i x) : (z.mix (update h i x)).mat = (z.mix h).mat.updateRow i fun j => fn (z.row x j) := by
  ext k j; obtain rfl | e := eq_or_ne k i <;> simp [mat, mix, *]

theorem base_mix (i x) : elementT ^ (n - 1) * fn (z.mix (update h i x)).base = ∑ j, fn (z.row x j) * (z.mix h).mat.adjugate j i := by
  rw [← det_eq, mat_mix_update, ← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose, mulVec_transpose]; rfl

def swap (i : Fin n) : Both n →ₗ[ℚ_[ℓ]] Roots ℂ_[ℓ] where
  toFun x := (z.mix (update h i x)).base
  map_add' x y := Roots.fn_injective <| mul_left_cancel₀ (pow_ne_zero (n - 1) elementT_ne_zero) <| by simp [mul_add, base_mix, add_mul, sum_add_distrib]
  map_smul' c x := Roots.fn_injective <| mul_left_cancel₀ (pow_ne_zero (n - 1) elementT_ne_zero) <| by simp [base_mix, smul_sum]
@[simp] theorem swap_self (i) : z.swap h i (h i) = (z.mix h).base := by simp [swap]
theorem fn_swap (i x) : elementT ^ (n - 1) * fn (z.swap h i x) = ((fun j => fn (z.row x j)) ᵥ* (z.mix h).mat.adjugate) i := z.base_mix ..

theorem cramer_swap (x j) : fn (z.mix h).base * fn (z.row x j) = ∑ i, fn (z.swap h i x) * fn (z.row (h i) j) := by
  refine mul_left_cancel₀ (pow_ne_zero (n - 1) elementT_ne_zero) ?_
  simp only [mul_sum, ← mul_assoc, fn_swap, ← det_eq]
  change _ = (_ ᵥ* _ ᵥ* (z.mix h).mat) j
  rw [vecMul_vecMul, adjugate_mul, vecMul_smul]; simp

theorem swap_eq_sum (i x) : elementT * fn (z.swap h i x) = ∑ j, fn (z.row x j) * fn (z.swap h i (0, Pi.single j 1)) := by
  refine mul_left_cancel₀ (pow_ne_zero (n - 1) elementT_ne_zero) ?_
  simp only [mul_sum, mul_left_comm (elementT ^ (n - 1)), fn_swap, vecMul, dotProduct]; congr! 1 with j
  simp [row_apply z (0, _), Pi.single_apply, apply_ite fn, Roots.fn_unity, mul_left_comm]

theorem log_swap (o : log (z.mix h).base ≠ 0) (i) : ∑ j, toC (z.period j) * log (z.swap h i (0, Pi.single j 1)) = 0 := by
  obtain ⟨C, l⟩ := norm_log_base_le K n (r := ‖(z.mix h).entry‖) (by simp [pi_norm_lt_iff, Roots.norm_lt_one])
  obtain ⟨k, j, p⟩ : ∃ k j, log (z.row (h k) j) ≠ 0 := by
    by_contra! e; simpa [show (z.mix h).log = 0 from funext₂ e, o] using l _ le_rfl
  obtain ⟨α, e⟩ := z.log_row (h k)
  have := congrArg Curve.theta (z.swap_eq_sum h i (h k))
  simpa [e, mul_assoc, ← mul_sum, left_ne_zero_of_mul (e j ▸ p)] using this.symm

theorem leg_swap (o : log (z.mix h).base ≠ 0) (i k x y) : (z.mix h).base.leg (fn (z.swap h i x)) * (z.mix h).base.leg (fn (z.swap h k y)) =
    (z.mix h).base.leg (fn (z.swap h k x)) * (z.mix h).base.leg (fn (z.swap h i y)) := by
  obtain ⟨Q, d⟩ := exists_isDual o
  choose c e using fun i => d.exists_mul (leg_mat_adjugate · i)
  have f (i x) := (congrArg (z.mix h).base.leg (z.fn_swap h i x)).trans (e i _)
  simp only [map_mul, map_pow, ← eq_inv_mul_iff_mul_eq₀ (pow_ne_zero (n - 1) (Roots.leg_tElement_ne_zero o))] at f
  simp only [f]; ring

end Shtuka
end SteinbergForms.Leaf
