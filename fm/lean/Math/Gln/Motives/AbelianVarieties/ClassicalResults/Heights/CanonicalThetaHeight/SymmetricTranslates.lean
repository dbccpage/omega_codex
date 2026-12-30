import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.ThetaTuplesWeilPairing

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
open ShtukaTheory.Abelian Matrix Complex FrameAux
open AppellHumbert₂ (E Period lat Theta Principal fac)
open AppellHumbert₂.CountAux (fac_eq)
open SiegelFamily (Frame)
open SiegelFamily.Lift (same_symm same_trans)
open scoped Real

variable {g n d : ℕ}

namespace SymAux

theorem chi_eq (F : Frame g n d) (y : E g) (a) : chi F y a = F.χ a * ep (lat F.Ω a) y ^ d := by
  rw [chi, ep, ← exp_nat_mul]
  congr 2
  ring

theorem sym_iff (F : Frame g n d) (hd : 0 < d) (hn : n + 1 = d ^ g) (y : E g) :
    Sym F y ↔ ∀ a, F.χ a ^ 2 * ep (lat F.Ω a) ((2 * d) • y) = 1 := by
  have A := (auto F).translate y
  have hm := A.mul_neg (same_translate F y 0).1
  have e (a) : F.χ a ^ 2 * ep (lat F.Ω a) ((2 * d) • y) =
      F.χ a * ep (lat F.Ω a) y ^ d * (F.χ a * ep (lat F.Ω a) y ^ d) := by
    rw [expRiemannForm_nsmul_right]
    ring
  have s₁ (w) : Same (translate d y F.θ (-w)) (F.θ (y - w)) := by
    rw [← neg_add_eq_sub]
    exact same_translate F y (-w)
  have s₂ (w) : Same (translate d y F.θ w) (F.θ (y + w)) := by
    rw [add_comm y]
    exact same_translate F y w
  constructor
  · rintro ⟨γ, h⟩ a
    have h1 := congrFun (A.neg.proportional (A.mulVec γ) fun w =>
      same_mulVec (same_trans (s₁ w) (h w)) (same_symm (s₂ w))).2 a
    rw [e, ← hm a]
    exact congrArg _ h1.symm
  · intro h
    have B := A.neg
    have h1 : (fun a => F.χ (-a) * ep (lat F.Ω (-a)) y ^ d) = fun a => F.χ a * ep (lat F.Ω a) y ^ d :=
      funext fun a => mul_left_cancel₀ (A.ne a) ((hm a).trans ((e a).symm.trans (h a)).symm)
    rw [h1] at B
    obtain ⟨γ, hγ⟩ := A.exists_matrix B F.principal hd hn (Indep.translate F.indep y)
    refine ⟨γ, fun w => same_mulVec ?_ (s₂ w)⟩
    rw [← hγ w]
    exact same_symm (s₁ w)

theorem exists_nsmul (Ω : Period g) (a : HomologyBasisIndex g → ℚ) : ∃ (N : ℕ) (b : HomologyBasisIndex g → ℤ), 0 < N ∧ N • rat Ω a = lat Ω b := by
  have h (i) : ∃ m : ℤ, ((∏ j, (a j).den : ℕ) : ℚ) * a i = m := by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun j => (a j).den) (Finset.mem_univ i)
    refine ⟨c * (a i).num, ?_⟩
    rw [hc]
    push_cast
    rw [← Rat.den_mul_eq_num]
    ring
  choose b hb using h
  refine ⟨∏ j, (a j).den, b, Finset.prod_pos fun j _ => (a j).pos, ?_⟩
  rw [rat, lat, ← map_nsmul]
  congr 1
  funext i
  rw [Pi.smul_apply, nsmul_eq_mul]
  exact_mod_cast hb i

end SymAux
open SymAux

theorem lSym : SymmetricTranslateExistence := by
  intro g n d F hd hn
  have A := auto F
  simp only [sym_iff F hd hn]
  refine ⟨?_, fun y hy => ⟨fun y' hy' => mem_lat F.principal fun b => ?_, fun a => ?_⟩⟩
  · obtain ⟨v, hv⟩ := exists_point F.principal (η := fun a => (F.χ a ^ 2)⁻¹) (fun a => by simp [F.norm])
      fun a b => by rw [A.sq_add F.principal (F.ne 0), mul_inv]
    have h2 : ((2 * d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    refine ⟨((2 * d : ℕ) : ℂ)⁻¹ • v, fun a => ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ h2, hv, mul_inv_cancel₀ (pow_ne_zero _ (A.ne a))]
  · have h1 := hy b
    rw [← add_sub_cancel y' y, smul_add, expRiemannForm_add_right, ← mul_assoc, hy', one_mul] at h1
    exact h1
  · obtain ⟨N, c, hN, hc⟩ := exists_nsmul F.Ω a
    refine ⟨2 * N, by omega, fun b => ?_⟩
    have h1 := hy b
    have h2 := expRiemannForm_lattice_eq_one F.principal b c
    rw [expRiemannForm_nsmul_right] at h1
    rw [← hc, expRiemannForm_nsmul_right] at h2
    calc chi F (y + rat F.Ω a) b ^ (2 * N)
        = (F.χ b ^ 2 * ep (lat F.Ω b) y ^ (2 * d)) ^ N * (ep (lat F.Ω b) (rat F.Ω a) ^ N) ^ (2 * d) := by
          rw [chi_eq, expRiemannForm_add_right]
          ring
      _ = 1 := by rw [h1, h2, one_pow, one_pow, one_mul]

end AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
