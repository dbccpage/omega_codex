import Gln.GaussianModel.RationalPoints.Construction.FlatPieces.CentredSheaf.Realisation
import Gln.GaussianModel.RationalPoints.Construction.FlatPieces.Links.Regular
import Gln.GaussianModel.RationalPoints.Construction.RegularSheaves.Family.EnsembleMembers

noncomputable section
namespace GaussianFoundations.Points.Construction
open Finset Recording Plane Zeros.Spectrum Matrix
open scoped RealInnerProductSpace
variable {k : Type} [Field k] [Ground k] [Uncountable k] [CharZero k] {L : Lin} [World L] [Module k L.M] [Scalars k L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z}
  [c.Spectral] {ζ : c.spectrum.Zero} {e : c.spectrum.N}

namespace RegularFamily
variable {ι J σ : Type} [Finite ι] [Finite J] [Fintype σ] {V : Vars c} (R : RegularFamily k ι J σ V) (A : Finset σ) (h : ∀ a ∉ A, R.C a = ⊥)

omit R h in
theorem sup_restrict {α : Type*} [SemilatticeSup α] [OrderBot α] (f : σ → α) (h : ∀ a ∉ A, f a = ⊥) : (univ.sup fun a : A => f a) = univ.sup f :=
  eq_of_forall_ge_iff fun x => by simp only [Finset.sup_le_iff, mem_univ, true_implies, Subtype.forall]; exact forall_congr' fun a => by by_cases m : a ∈ A <;> simp [m, h]

def restrict : RegularFamily k ι J A V :=
  ⟨R.bond, (R.matching ·), (R.closed ·), (R.width ·), (R.C' ·), (R.C ·), (R.coef' ·), (R.coef ·), (R.le ·),
    by rw [sup_restrict A _ h, R.direct, sum_coe_sort A (rk <| R.C ·), sum_subset A.subset_univ fun a _ m => by simp [h a m]], (R.E' ·), (R.E ·), (R.form ·), (R.line ·)⟩

include h in
theorem part_eq_bot (a) (m : a ∉ A) : R.part a = ⊥ := by simp [part, K, h a m, Fam.fixed]

theorem restrict_hi : (R.restrict A h).hi = R.hi := sup_restrict A R.part (R.part_eq_bot A h)

theorem restrict_lo : (R.restrict A h).lo = R.lo :=
  sup_restrict A (fun a => Fam.fixed k ι J (R.K' a) ⊓ R.E a ⊔ Fam.fixed k ι J (R.K a) ⊓ R.E' a) fun a m => by
    simp [K, K', h a m, le_bot_iff.1 ((R.le a).trans (h a m).le), Fam.fixed]

end RegularFamily

theorem Form.realPart_ofMatrix' {I : Type} [Fintype I] [DecidableEq I] (h : N.Minimal ζ e) (A : Matrix I I ℝ) : (ofMatrix e A).realPart = ofMatrix e A := by
  have : ofMatrix e Aᵀ = ofMatrix e A := ext fun x => by rw [ofMatrix_apply, sum_comm]; simp only [ofMatrix_apply, transpose_apply, real_inner_comm]
  rw [show ofMatrix e A = ofMatrix e ((2⁻¹ : ℝ) • (A + Aᵀ)) by rw [map_smul, map_add, this]; module, realPart_eq,
    matrix_ofMatrix h ((isSymm_add_transpose_self A).smul _)]

namespace GaussianMixingBounds
variable {C : ℝ} {n N R : ℕ} {b : WeightedConfiguration.Bond c.spectrum}

variable (e b) in
structure Tuned where
  minimal : ∃ ζ, Zeros.Spectrum.N.Minimal ζ e
  (t κ : ℝ)
  cls : b.cls = t • e
  eq : κ ^ 2 * t / b.rank = 2 / ‖e‖ ^ 2

theorem exists_tuned [c.spectrum.Growth] (h : Zeros.Spectrum.N.Minimal ζ e) : ∃ b, Nonempty (Tuned e b) := by
  obtain ⟨b, t, p, q⟩ := WeightedConfiguration.Bond.exists_bond h.star_eq
  have : 0 < b.rank := by linarith [b.lt_rank]
  exact ⟨b, ⟨ζ, h⟩, t, √(2 / ‖e‖ ^ 2 * b.rank / t), q, by rw [Real.sq_sqrt (by positivity)]; field_simp⟩

theorem sum_active (ρ : Rec N R) (f : Bool × Fin N × Fin R → ℝ) : ∑ v ∈ active ρ, f v = ∑ v, ∑ ℓ ∈ kept ρ v, f (v.1, ℓ, v.2) := by
  simp only [active, sum_filter, Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => sum_comm.trans (by simp only [Fintype.sum_ite_mem])

namespace Tuned
variable (T : Tuned e b) (s : Setup b C n N) (ρ : Rec N s.h.R) (x : Bool × Fin s.h.R → e.ideal) (v : Bool × Fin s.h.R)

include T in
theorem norm_ne : ‖e‖ ≠ 0 := T.minimal.elim fun _ h => by simpa using (norm_sq_pos h).ne'

def coef : ℝ := flips ρ v * (T.κ / √(#(kept ρ v)))

theorem coef_sq : T.coef s ρ v ^ 2 = T.κ ^ 2 / #(kept ρ v) := by simp [coef, mul_pow, div_pow]

def probe : ShiftEquivariantMap (Bool × Fin s.h.R → e.ideal) (Axis c → c.spectrum.N) :=
  (ShiftEquivariantMap.lists e).comp (.ofMatrix _ <| .of fun F v => if ∃ ℓ ∈ kept ρ v, F = s.axis (v.1, ℓ, v.2) then T.coef s ρ v else 0)

variable {s ρ v} in
theorem axis_value_eq_coef_smul {σ ℓ i} (m : ℓ ∈ kept ρ (σ, i)) : T.probe s ρ x (s.axis (σ, ℓ, i)) = T.coef s ρ (σ, i) • (x (σ, i)).1 := by
  simp only [probe, ShiftEquivariantMap.comp_apply, ShiftEquivariantMap.lists_apply, ShiftEquivariantMap.ofMatrix_apply, of_apply, s.injective_axis.eq_iff]
  rw [Fintype.sum_eq_single (σ, i) (by rintro ⟨⟩; aesop)]; simp [m]

theorem probe_smul_pi_single_eq : T.probe s ρ (flips ρ v • realVectorEmbedding e (Pi.single v 1)) = s.probe ((T.κ / √(#(kept ρ v))) • e) v (kept ρ v) := funext fun F => by
  simp only [probe, ShiftEquivariantMap.comp_apply, ShiftEquivariantMap.lists_apply, ShiftEquivariantMap.ofMatrix_apply, of_apply, Setup.probe]
  rw [Fintype.sum_eq_single v fun w m => Subtype.ext (by simp [m, -ite_smul])]
  split <;> simp [smul_smul, coef, mul_right_comm (flips ρ v), ← sq]

def centre : Forms e (Bool × Fin s.h.R) :=
  (Form.ofMatrix e (diagonal fun v => -(#(kept ρ v) * (b.a * T.coef s ρ v ^ 2 / b.rank)) * ‖e‖ ^ 2), ⟨_, IntForm.quad_mem (diagonal fun v => 2 * lineSign ρ v)⟩)

theorem centre_fst_apply_eq_neg_sum : (T.centre s ρ).1 x = -∑ v, #(kept ρ v) * (b.a * T.coef s ρ v ^ 2 / b.rank) * ‖(x v).1‖ ^ 2 := by
  simp [centre, Form.ofMatrix_apply, diagonal_apply, ite_div, neg_div, T.norm_ne]

theorem centre_vector (t) : (T.centre s ρ).2.1 t = ∑ v, 2 * lineSign ρ v * t v ^ 2 := by
  simp only [centre, quad, dotProduct, mulVec_diagonal]; exact sum_congr rfl fun _ _ => by ring

def cross (A : Finset (Fin s.h.R)) (π : Equiv.Perm (Fin s.h.R)) : Matrix (Bool × Fin s.h.R) (Bool × Fin s.h.R) ℝ :=
  ∑ i ∈ A, (2 * lineSign ρ (false, i)) • (single (false, i) (true, π i) 1 + single (true, π i) (false, i) 1)

theorem isSymm_cross (A π) : (cross s ρ A π).IsSymm := by simp [Matrix.IsSymm, cross, transpose_sum, add_comm]

theorem quad_cross (A π ξ) : quad (cross s ρ A π) ξ = 4 * ∑ i ∈ A, lineSign ρ (false, i) * (ξ (false, i) * ξ (true, π i)) := by
  simp only [quad, cross, sum_mulVec, dotProduct_sum, mul_sum]
  exact sum_congr rfl fun _ _ => by simp [add_mulVec, single_mulVec_eq]; ring

variable {ρ} {π : Equiv.Perm (Fin s.h.R)} (f : π ∈ ρ.fits)
include f

theorem form_fst : Form.comap (T.probe s ρ) ((s.regular k ρ).chern π) - (T.centre s ρ).1 = Form.ofMatrix e (cross s ρ (good ρ) π) := Form.ext fun x => by
  have one u v : Form.ofMatrix e (single u v 1) x = ⟪(x u).1, (x v).1⟫ / ‖e‖ ^ 2 := by simp [Form.ofMatrix_apply, single_apply, ite_and, ite_div, inv_mul_eq_div]
  obtain ⟨ζ, min⟩ := T.minimal
  rw [Form.sub_apply, Form.comap_apply, s.regular_chern k f, sum_active, centre_fst_apply_eq_neg_sum, sub_neg_eq_add, ← sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_bool,
    ← π.sum_comp, ← sum_add_distrib, cross, map_sum, Form.sum_apply, good, sum_filter]
  on_goal 2 => simp
  refine sum_congr rfl fun i _ => ?_
  have r := kept_right f i
  simp +contextual only [partner, Bool.cond_true, Bool.cond_false, Bool.not_true, Bool.not_false, Equiv.symm_apply_apply, T.axis_value_eq_coef_smul, r, sum_const, nsmul_eq_mul]
  simp only [Form.smul_apply, map_smul, map_add, Form.add_apply, one, T.cls, smul_mul_smul_comm, mul_of_mem_ideal min (x _).2, inner_smul_left, inner_smul_right,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, conj_trivial, real_inner_comm (x (false, i)).1]
  split_ifs with z
  · have q : #(kept ρ (false, i)) * T.coef s ρ (false, i) * T.coef s ρ (true, π i) = lineSign ρ (false, i) * T.κ ^ 2 := by
      have := (nonempty_iff_ne_empty.2 z).card_pos
      simp only [coef, r, flips, Bool.cond_true, Bool.cond_false]; field_simp; rw [Real.sq_sqrt (by positivity)]; ring
    linear_combination 2 * ⟪(x (false, i)).1, (x (true, π i)).1⟫ * (T.t / b.rank * q + lineSign ρ (false, i) * T.eq)
  · simp [not_not.1 z]

theorem form_snd : ((s.regular k ρ).form π - (T.centre s ρ).2).1 = fun t => quad (-cross s ρ univ π) (t ·) := funext fun t => by
  rw [quad, neg_mulVec, dotProduct_neg, ← quad, quad_cross, Submodule.coe_sub, Pi.sub_apply, s.regular_form k, centre_vector, Fintype.sum_prod_type, Fintype.sum_bool,
    ← Equiv.sum_comp π fun i => 2 * lineSign ρ (true, i) * t (true, i) ^ 2]
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_neg_distrib, lineSign_right f]
  exact sum_congr rfl fun _ _ => by ring

omit f
variable (k ρ)

@[reducible] def sheaf : Sheaf k e where
  I := Bool × Fin s.h.R
  ι := s.ι
  σ := ρ.fits
  vars := s.vars (active ρ)
  R := (s.regular k ρ).restrict ρ.fits fun _ m => by simp [Setup.regular, m]
  lo := (s.layout k).lower ρ
  hi := (s.layout k).upper ρ
  lo_eq := by rw [RegularFamily.restrict_lo, s.regular_lo k]
  hi_eq := by rw [RegularFamily.restrict_hi, s.regular_hi k]
  probe := T.probe s ρ
  probeMemIdeal _ _ := Submodule.coe_mem _
  centre := T.centre s ρ
  real a := T.minimal.elim fun _ h => by have := Form.realPart_ofMatrix' h (cross s ρ (good ρ) a); rwa [← T.form_fst (k := k) s a.2] at this

theorem entry_γ (a ξ) : entry .A ξ ξ ((T.sheaf k s ρ).γ a) = 4 * ∑ i ∈ good ρ, lineSign ρ (false, i) * (ξ (false, i) * ξ (true, a.1 i)) ∧
    entry .M ξ ξ ((T.sheaf k s ρ).γ a) = -4 * ∑ i, lineSign ρ (false, i) * (ξ (false, i) * ξ (true, a.1 i)) := by
  obtain ⟨ζ, min⟩ := T.minimal
  refine ⟨(congrArg (fun g => quad (Form.matrix g) ξ) (T.form_fst (k := k) s a.2)).trans ?_, (congrArg (fun g => quad (IntForm.matrix g) ξ) (T.form_snd (k := k) s a.2)).trans ?_⟩
  · rw [Form.matrix_ofMatrix min (isSymm_cross ..), quad_cross]
  · rw [IntForm.matrix_quad (isSymm_cross ..).neg, quad, neg_mulVec, dotProduct_neg, ← quad, quad_cross, neg_mul]

def bound : ℝ := (20 + 2 * WeightedConfiguration.spread e.ideal ^ 2) * (2 * (2 * T.κ ^ 2 * ‖e‖ ^ 2) ^ 2)

theorem bound_nonneg : 0 ≤ T.bound := by unfold bound; positivity

theorem size_le (σ) (ξ : Bool × Fin s.h.R → ℝ) (h : ∀ v, ξ v ^ 2 = 1) :
    ∑ a, entry σ ξ ξ ((T.sheaf k s ρ).size a) ^ 2 ≤ T.bound * (∑ a, max ((T.sheaf k s ρ).R.weight a) 0) * ∑ v, (#(kept ρ v) + 1 : ℝ)⁻¹ := by
  have := T.bound_nonneg
  cases σ
  case M => exact (sum_eq_zero fun _ _ => by simp [entry, mat, Sheaf.size]).trans_le (by positivity)
  rw [Fintype.sum_prod_type, mul_sum _ _ T.bound, sum_mul]
  refine sum_le_sum fun a _ => ?_
  have q F : entry .A ξ ξ ((T.sheaf k s ρ).size (a, F)) ^ 2 = (20 + 2 * WeightedConfiguration.spread e.ideal ^ 2) * max ((T.sheaf k s ρ).R.weight a) 0 *
      ((s.regular k ρ).matching a).size (T.probe s ρ (realVectorEmbedding e ξ)) F ^ 2 := by
    rw [show entry .A ξ ξ ((T.sheaf k s ρ).size (a, F)) = _ from (Form.apply_realVectorEmbedding _ ξ).symm]
    simp only [LinearMap.fst_apply, Sheaf.size, Form.smul_apply, mul_pow, Real.sq_sqrt']
    rw [Sheaf.bondSize_apply, mul_max_of_nonneg _ _ (by positivity), mul_zero]; rfl
  simp only [q, ← mul_sum]
  rw [bound, mul_right_comm _ (2 * _), mul_assoc _ (2 * _)]
  refine mul_le_mul_of_nonneg_left ((sum_coe_sort ((active ρ).image s.axis) fun F =>
    ((s.regular k ρ).matching a).size (T.probe s ρ (realVectorEmbedding e ξ)) F ^ 2).trans_le ?_) (by positivity)
  rw [sum_image s.injective_axis.injOn, sum_active, mul_sum]
  refine sum_le_sum fun (σ, i) _ => ?_
  have r : kept ρ (!σ, bif σ then a.1.symm i else a.1 i) = kept ρ (σ, i) := by cases σ <;> simp [kept, mem_side a.2, mate]
  simp +contextual only [WeightedConfiguration.Matching.size, s.regular_p k, s.regular_w k, a.2, ↓reduceIte, partner, T.axis_value_eq_coef_smul, r, realVectorEmbedding_apply, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, h, coef_sq, sum_const, nsmul_eq_mul]
  obtain z | z := Nat.eq_zero_or_pos #(kept ρ (σ, i))
  · rw [z, Nat.cast_zero, zero_mul]; positivity
  have : (1 : ℝ) ≤ #(kept ρ (σ, i)) := mod_cast z
  grw [← inv_anti₀ (by positivity) (by linarith : (#(kept ρ (σ, i)) + 1 : ℝ) ≤ 2 * #(kept ρ (σ, i)))]
  exact le_of_eq (by field_simp; ring)

end Tuned
end GaussianMixingBounds
end GaussianFoundations.Points.Construction
