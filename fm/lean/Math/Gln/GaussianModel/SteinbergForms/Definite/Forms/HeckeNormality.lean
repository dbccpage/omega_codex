import Gln.GaussianModel.SteinbergForms.Definite.Forms.GelfandInvolution
import Gln.GaussianModel.SteinbergForms.Definite.Forms.Pairing

noncomputable section
namespace SteinbergForms.Definite.Forms
open GaussianFoundations.Ideles Finset Filter Crossing ComplexConjugate
variable [Datum] {p N : ℕ} [Fact p.Prime] {P : SplitPrime D p} {ι : Type} [Fintype ι] {t : ι → GL (Fin n) ℚ_[p]} {φ ψ : auto} {b c : ℂ}

theorem eventually_level (pos : N ≠ 0) : ∀ᶠ v in cofinite, ∀ (p) [Fact p.Prime] (P : SplitPrime D p), P.place = v → P.full.Integral →
    ∀ k ∈ integralGL ℚ_[p], P.full.gl k ∈ Adelic.level D ∅ N := by
  filter_upwards [eventually_norm_nat F pos]
  rintro _ one p _ P rfl int k m
  exact int.gl_mem_level m.1 (norm_det_integral m) (by simpa [one] using P.norm_emb N)

def pair : auto →ₗ⋆[ℂ] auto →ₗ[ℂ] ℂ := exists_pairing.choose

theorem pair_shift (h) : pair (shift h φ) ψ = pair φ (shift h⁻¹ ψ) := by
  simpa [← Module.End.mul_apply, ← map_mul, pair] using exists_pairing.choose_spec.1 h φ (shift h⁻¹ ψ)

theorem eq_zero_of_pair : pair φ φ = 0 → φ = 0 := exists_pairing.choose_spec.2 φ

variable (P t) in
def hecke : Module.End ℂ auto := ∑ i, shift (P.full.gl (t i))

theorem hecke_apply (g) : (hecke P t φ).1 g = ∑ i, φ.1 (g * P.full.gl (t i)) := by simp [hecke]

namespace Unramified
variable (u : Unramified P φ.1)
include u

theorem shift_eq {k} (m : k ∈ integralGL ℚ_[p]) : shift (P.full.gl k) φ = φ := Subtype.ext (funext (u · m))

theorem shift_hecke (e : IsEven t) {h} (m : P.full.glAt h ∈ integralGL ℚ_[p]) : shift h (hecke P t φ) = hecke P t (shift h φ) := by
  ext g
  simp only [shift_apply, hecke_apply]
  refine (e (fun x => φ.1 (g * h * P.full.gl x)) (fun _ _ m => by rw [map_mul, ← mul_assoc, u _ m]) _ (inv_mem m)).symm.trans (sum_congr rfl fun i _ => .symm ?_)
  rw [mul_assoc, gl_mul_eq, ← mul_assoc, map_mul, ← mul_assoc, u _ m]

protected theorem hecke (e : IsEven t) : Unramified P (hecke P t φ).1 := fun g k m => by
  rw [← shift_apply, u.shift_hecke e (by simpa), u.shift_eq m]

variable (v : Unramified P ψ.1)
include v

theorem pair_mul {a b} (l : a ∈ integralGL ℚ_[p]) (r : b ∈ integralGL ℚ_[p]) (g) : pair φ (shift (P.full.gl (a * g * b)) ψ) = pair φ (shift (P.full.gl g) ψ) := by
  conv_rhs => rw [← u.shift_eq (inv_mem l), pair_shift]
  simp only [map_mul, map_inv, inv_inv, Module.End.mul_apply, v.shift_eq r]

theorem pair_dual (g h) : pair (shift (P.full.gl (dual g)) φ) (shift (P.full.gl (dual h)) ψ) = pair (shift (P.full.gl h) φ) (shift (P.full.gl g) ψ) := by
  obtain ⟨a, l, b, r, e⟩ := exists_dual_eq P (g⁻¹ * h)
  have := u.pair_mul v l r (g⁻¹ * h)⁻¹
  rw [← e] at this
  simpa only [pair_shift, mul_inv_rev, inv_inv, map_mul, map_inv, Module.End.mul_apply] using this

theorem adjoint : pair (hecke P (fun i => dual (t i)) φ) ψ = pair φ (hecke P t ψ) ∧ pair φ (hecke P (fun i => dual (t i)) ψ) = pair (hecke P t φ) ψ := by
  simp only [hecke, LinearMap.sum_apply, map_sum]
  exact ⟨sum_congr rfl fun i _ => by simpa using u.pair_dual v (t i) 1, sum_congr rfl fun i _ => by simpa using u.pair_dual v 1 (t i)⟩

omit v

theorem hecke_dual (e : hecke P t φ = c • φ) : hecke P (fun i => dual (t i)) φ = conj c • φ := by
  have : pair (hecke P (fun i => dual (t i)) φ) (hecke P (fun i => dual (t i)) φ) = pair (hecke P t φ) (hecke P t φ) := by
    simp only [hecke, LinearMap.sum_apply, map_sum, u.pair_dual u]; exact sum_comm
  refine sub_eq_zero.1 (eq_zero_of_pair ?_)
  simp [this, u.adjoint u, e]; ring

end Unramified

theorem eq_zero_of_jordan (u : Unramified P φ.1) (v : Unramified P ψ.1) (a : hecke P t φ = c • φ) (b : hecke P t ψ - c • ψ = φ) : φ = 0 := by
  refine eq_zero_of_pair ((congrArg (pair φ) b.symm).trans ?_)
  simp [← (u.adjoint v).1, u.hecke_dual a]

theorem hasTrace_iff : HasTrace P b φ.1 ↔ Unramified P φ.1 ∧ hecke P (neighbour P) φ = ((√p : ℝ) ^ m * b) • φ := by
  have mem := (exists_neighbours P).choose_spec.1
  refine ⟨fun ⟨(u : Unramified P _), ι, _, k, card, sum⟩ => ⟨u, ?_⟩,
    fun ⟨u, e⟩ => ⟨u, _, _, fun i => ⟨_, mem i⟩, Fintype.card_fin _, fun g => (hecke_apply g).symm.trans congr(($e).1 g)⟩⟩
  have e : hecke P (fun i => k i * step p) φ = ((√p : ℝ) ^ m * b) • φ := Subtype.ext (funext fun g => (hecke_apply g).trans (sum g))
  have zero {ψ : auto} (v : Unramified P ψ.1) : pair ψ (hecke P (neighbour P) φ - hecke P (fun i => k i * step p) φ) = 0 := by
    have same {a} (m : a ∈ integralGL ℚ_[p]) := v.pair_mul u m (one_mem _) (step p)
    simp only [mul_one] at same
    simp only [map_sub, hecke, LinearMap.sum_apply, map_sum, neighbour, same (mem _), same (k _).2]
    rw [sum_const, sum_const, card_univ, card_univ, card, Fintype.card_fin, valency, sub_self]
  rw [e] at zero
  exact sub_eq_zero.1 (eq_zero_of_pair (zero fun g _ m => congr($(u.hecke (isEven_neighbour P) g m) - _ * $(u g m))))

theorem sum_square {φ} (f : IsAuto φ) (t : HasTrace P b φ) (g) : ∑ i, φ (g * P.full.sl (square P i)) = (p ^ m * ‖b‖ ^ 2 : ℝ) * φ g := by
  obtain ⟨u, e⟩ := (hasTrace_iff (φ := ⟨φ, f⟩)).1 t
  have := congr((hecke P (fun i => dual (neighbour P i)) $e).1 g)
  rw [map_smul, u.hecke_dual e, smul_smul, Complex.mul_conj', ← Complex.ofReal_pow, norm_mul, norm_pow, mul_pow, pow_right_comm] at this
  simpa [hecke_apply, Fintype.sum_prod_type, toGL_square, mul_assoc] using this

end SteinbergForms.Definite.Forms
