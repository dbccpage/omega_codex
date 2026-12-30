import Gln.GaussianModel.RationalPoints.TestFunctions.IdealsAndIdempotents

noncomputable section
namespace GaussianFoundations.Zeros
open MeasureTheory Points Tests ComplexConjugate
open Complex (I)
open scoped Matrix
variable {Z : Flow} {S : Spectrum Z} {σ : URep Z} {t : ℝ}

def URep.IsReal (σ : URep Z) (t : ℝ) : Prop := ∃ B : (Matrix σ.ι σ.ι ℂ)ˣ, ∀ z,
  (starRingEnd ℂ).mapMatrix (B.1 * σ.twist t z * B⁻¹.1) = B.1 * σ.twist t z * B⁻¹.1

namespace URep

@[simp] theorem twist_zero (z) : σ.twist 0 z = σ.hom z := by simp [twist_apply]

theorem twist_quarter (n : t ≠ 0) : σ.twist t (Z.real (Real.pi / 2 / t)) = I • 1 := by simp [twist_apply, σ.real, mul_div_cancel₀, n]

theorem IsReal.eq_bar (h : σ.IsReal t) (i : σ.Irreducible) : t = 0 ∧ star σ.char = σ.char := by
  obtain ⟨B, h⟩ := h
  have e (z) : conj (σ.twist t z).trace = (σ.twist t z).trace := by
    rw [← Matrix.trace_units_conj B, AddMonoidHom.map_trace]; exact congrArg _ (h z)
  obtain rfl : t = 0 := by_contra fun n => by
    have := e (Z.real (Real.pi / 2 / t))
    rw [twist_quarter n, Complex.conj_eq_iff_im] at this
    simp [i.dim_pos.ne'] at this
  exact ⟨rfl, funext fun z => by simpa [char] using e z⟩

theorem Irreducible.exists_sign (h : σ.Irreducible) (e : star σ.char = σ.char) : ∃ s : ℂ, (s = 1 ∧ σ.IsReal 0 ∨ s = -1 ∧ ¬σ.IsReal 0) ∧
    ∀ i j k l, ∫ g, σ.hom g i j * σ.hom g k l ∂haar Z = s * ∫ g, σ.hom g i l * σ.hom g k j ∂haar Z := by
  have := h.1
  obtain ⟨U, u, c⟩ := h.bar.exists_unitary h (σ.bar_char.trans e)
  change Matrix σ.ι σ.ι ℂ at U
  let J : Matrix σ.ι σ.ι ℂ →+* _ := (starRingEnd ℂ).mapMatrix
  have jj (M) : J (J M) = M := by ext; simp [J]
  have js (a : ℂ) (M) : J (a • M) = conj a • J M := by ext; simp [J]
  have int (z) : J (σ.hom z) * U = U * σ.hom z := by rw [show J (σ.hom z) = _ from c z, mul_assoc, u, mul_one]
  obtain ⟨s, sq⟩ := h.2 (J U * U) fun z => by
    have := congrArg J (int z); rw [map_mul, map_mul, jj] at this
    rw [commute_iff_eq, mul_assoc, ← int, ← mul_assoc, ← this, mul_assoc]
  have sym : U = s • Uᵀ := by
    have : Uᵀ * J U = 1 := (Matrix.transpose_mul Uᴴ U).symm.trans (by rw [u]; simp)
    simpa [← mul_assoc, this] using congrArg (Uᵀ * ·) sq
  refine ⟨s, (mul_self_eq_one_iff.1 (smul_left_injective ℂ (right_ne_zero_of_mul_eq_one u) ?_)).imp (fun o => ⟨o, ?_⟩) fun o => ⟨o, fun ⟨B, b⟩ => ?_⟩, ?_⟩
  · simp only [mul_smul, one_smul]; nth_rw 2 [sym, sym]; simp
  · obtain ⟨x, n⟩ := (U.finite_spectrum.preimage (f := fun x : ℝ => (x + I) / (x - I)) fun x _ y _ e => by
      rw [div_eq_div_iff (by simp [Complex.ext_iff]) (by simp [Complex.ext_iff])] at e
      have := congrArg Complex.im e; simp at this; linarith).exists_notMem
    have ne : x - I ≠ 0 := by simp [Complex.ext_iff]
    obtain ⟨B, b⟩ := (spectrum.notMem_iff.1 n).smul (Units.mk0 _ (mul_ne_zero Complex.I_ne_zero ne))
    replace b : B.1 = (I * (x + I)) • 1 - (I * (x - I)) • U := by
      rw [b, Units.smul_def, Units.val_mk0, smul_sub, Algebra.algebraMap_eq_smul_one, smul_smul, mul_assoc, mul_div_cancel₀ _ ne]
    replace b : J B * U = B := by
      rw [b, map_sub, js, js, sub_mul, smul_mul_assoc, smul_mul_assoc, sq, o]; simp; module
    refine ⟨B, fun z => B.eq_mul_inv_iff_mul_eq.2 ?_⟩
    calc J _ * B.1 = J (B.1 * σ.hom z * B⁻¹.1) * (J B * U) := by rw [b, twist_zero]
      _ = _ := by rw [← mul_assoc, ← map_mul, Units.inv_mul_cancel_right, map_mul, mul_assoc, int, ← mul_assoc, b, twist_zero]
  · obtain ⟨a, q⟩ := h.2 (B⁻¹.1 * (J B * U)) fun z => by
      have : J _ * J B = _ := congrArg (· * J B) (b z)
      rw [← map_mul, Units.inv_mul_cancel_right, map_mul, twist_zero] at this
      rw [commute_iff_eq, mul_assoc, mul_assoc, ← int, ← mul_assoc (J B), this]; simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [Units.inv_mul_eq_iff_eq_mul, mul_smul_one] at q
    have := congrArg (J · * U) q
    beta_reduce at this
    rw [map_mul, jj, js, mul_assoc, sq, smul_mul_assoc, q, mul_smul_one, smul_smul] at this
    have := congrArg Complex.re (smul_left_injective ℂ B.ne_zero this)
    simp [o] at this; nlinarith
  have mean (i j k l) : ∫ g, σ.hom g i j * σ.hom g k l ∂haar Z = conj (U k i) * U l j / σ.dim := by
    have this (g : Z) : σ.hom g i j * σ.hom g k l = ∑ p : σ.ι × σ.ι, conj (U k p.2) * U l p.1 * (σ.hom g i j * conj (σ.hom g p.2 p.1)) := by
      rw [← Complex.conj_conj (σ.hom g k l), ← bar_apply, c]
      simp [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type]; congr! 2; ring
    simp only [this]
    rw [integral_finsetSum _ fun _ _ => integrable_haar (by fun_prop)]
    simp [integral_const_mul, h.schur, Fintype.sum_prod_type, ite_and, div_eq_mul_inv]
  intro i j k l
  rw [mean, mean, show U l j = s * U j l from congrFun₂ sym l j]; ring

end URep

theorem integral_traces {ι : Type} [Fintype ι] (P : Matrix ι ι ℂ) {X Y : Z.ker → Matrix ι ι ℂ} (x : Continuous X) (y : Continuous Y) :
    (∫ g, (P * X g * P * Y g).trace ∂haar Z = ∑ i, ∑ j, ∑ l, ∑ k, P l i * P j k * ∫ g, X g i j * Y g k l ∂haar Z) ∧
    ∫ g, (P * X g).trace * (P * Y g).trace ∂haar Z = ∑ i, ∑ j, ∑ l, ∑ k, P j i * P l k * ∫ g, X g i j * Y g k l ∂haar Z := by
  have := x.matrix_elem; have := y.matrix_elem
  simp (disch := exact fun _ _ => integrable_haar (by fun_prop)) only [← integral_const_mul, ← integral_finsetSum]
  constructor <;> congr 1 <;> ext g
  · rw [mul_assoc, mul_assoc, Matrix.trace_mul_comm, mul_assoc]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]; congr! 4; ring
  · rw [Matrix.trace_mul_comm]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]; simp only [Finset.mul_sum]; congr! 4; ring

namespace Spectrum.N.Minimal
variable {π : S.Zero} {e : S.N} (h : Minimal π e)
include h

theorem quadratic (z) : (e.val π).trace * ((e.val π * S.unit z π * e.val π * S.unit z π).trace + (e.val π * S.unit z⁻¹ π * e.val π * S.unit z π).trace) =
    ((e.val π * S.unit z π).trace + (e.val π * S.unit z⁻¹ π).trace) * (e.val π * S.unit z π).trace := by
  obtain ⟨c, q⟩ := h.minimal (rot z e + star (rot z e)) (by simp [add_comm])
  have p : e.val π * e.val π = e.val π := congr(val $h.mul_self π)
  have s : star e.val = e.val := congrArg val h.star_eq
  replace q : e.val π * S.unit z π * e.val π + e.val π * S.unit z⁻¹ π * e.val π = c • e.val π := by
    simpa [mul_add, add_mul, s, ← mul_assoc, p, show ∀ M, M * e.val π * e.val π = M * e.val π by simp [mul_assoc, p]] using congr(val $q π)
  have := congrArg Matrix.trace q
  rw [Matrix.trace_add, Matrix.trace_mul_cycle, Matrix.trace_mul_cycle _ (S.unit z⁻¹ π), p] at this
  rw [this, ← Matrix.trace_add, ← add_mul, q]; simp; ring

open Classical in
theorem norm_sq_eq : ‖e‖ ^ 2 = if π.rep.IsReal π.t then π.m / 2 else π.m := by
  obtain ⟨r, pos, tr, -, m⟩ := h.energy
  have i := π.irreducible
  have n : (π.rep.dim : ℂ) ≠ 0 := Nat.cast_ne_zero.2 i.dim_pos.ne'
  have r0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 pos.ne'
  have r1 : (1 : ℝ) ≤ r := Nat.one_le_cast.2 pos
  have cont : Continuous fun g : Z.ker => π.rep.hom g := π.rep.continuous.comp continuous_subtype_val
  have cont' : Continuous fun g : Z.ker => π.rep.hom (g : Z)⁻¹ := π.rep.continuous.comp continuous_subtype_val.inv
  have p : e.val π * e.val π = e.val π := congr(val $h.mul_self π)
  obtain ⟨a, c⟩ := integral_traces (e.val π) cont cont
  obtain ⟨b, d⟩ := integral_traces (e.val π) cont' cont
  replace b : _ = (r * r / π.rep.dim : ℂ) := b.trans (by
    simp [URep.inv_apply, mul_comm (conj (π.rep.hom _ _ _)), i.schur, ite_and, ← Finset.sum_mul, ← Finset.mul_sum, ← tr, Matrix.trace, div_eq_mul_inv])
  replace d : _ = (r / π.rep.dim : ℂ) := d.trans (by
    rw [← tr]; conv_rhs => rw [← p]
    rw [Finset.sum_comm]
    simp [URep.inv_apply, mul_comm (conj (π.rep.hom _ _ _)), i.schur, ite_and, ← Finset.sum_mul, Matrix.trace, Matrix.mul_apply, div_eq_mul_inv])
  set A := ∫ g : Z.ker, (e.val π * π.rep.hom g * e.val π * π.rep.hom g).trace ∂haar Z
  set C := ∫ g : Z.ker, (e.val π * π.rep.hom g).trace * (e.val π * π.rep.hom g).trace ∂haar Z
  have key (ξ : ℝ) : r * (Complex.exp (π.t * ξ * I) ^ 2 * A + r * r / π.rep.dim) = Complex.exp (π.t * ξ * I) ^ 2 * C + r / π.rep.dim := by
    simp (disch := exact integrable_haar (by fun_prop)) only [← b, ← d, A, C, ← integral_const_mul, ← integral_add]
    congr 1; ext g
    have := h.quadratic (Z.real ξ * g)
    simp [tr, unit_apply, URep.twist_apply, URep.real, ← Z.real_neg, Complex.exp_neg] at this
    field_simp at this; linear_combination this
  by_cases bar : π.bar = π
  · have t : π.t = 0 := by linarith [show -π.t = π.t from congrArg Zero.t bar]
    obtain ⟨s, o, sign⟩ := i.exists_sign (by simpa using congrArg Zero.char bar)
    have ac : A = s * C := by
      simp only [a, c, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans ?_
      congr! 3; rw [sign]; ring
    have cd : C = r / π.rep.dim := d ▸ integral_congr_ae (.of_forall fun g => by
      have := trace_bar (rot g e).real π
      rw [bar, ← Complex.star_def, ← Matrix.trace_conjTranspose] at this
      simp [unit_apply, t, URep.conjTranspose_hom, show (e.val π)ᴴ = e.val π from congr(val $h.star_eq π)] at this
      exact congrArg (· * _) (this.trans (Matrix.trace_mul_comm ..)))
    have k : r * (s + r) = 2 := by have := key 0; simp [ac, cd] at this; field_simp at this; linear_combination this
    rw [ite_eq_left bar] at m
    obtain ⟨rfl, o⟩ | ⟨rfl, o⟩ := o <;> replace k := congrArg Complex.re k <;> simp [t, o] at k ⊢
    · rw [show (r : ℝ) = 1 by nlinarith] at m; linarith
    · rw [show (r : ℝ) = 2 by nlinarith] at m; linarith
  suffices r * (r * r / π.rep.dim) = (r / π.rep.dim : ℂ) by
    obtain rfl : r = 1 := by field_simp at this; norm_cast at this; simpa using this
    rw [ite_eq_right fun o => bar (Zero.ext (by simpa using (o.eq_bar i).2) (by simp [(o.eq_bar i).1]))]; simpa [bar] using m
  have k := key 0
  by_cases t : π.t = 0
  · have z := i.schur_ne i.bar fun e => bar (Zero.ext (by simpa using e.symm) (by simp [t]))
    simp only [π.rep.bar_apply, Complex.conj_conj] at z
    simpa [a, c, z] using k
  · have k' := key (Real.pi / 2 / π.t)
    simp [mul_div_cancel₀, t] at k k'; linear_combination (k + k') / 2

end Spectrum.N.Minimal
end GaussianFoundations.Zeros
