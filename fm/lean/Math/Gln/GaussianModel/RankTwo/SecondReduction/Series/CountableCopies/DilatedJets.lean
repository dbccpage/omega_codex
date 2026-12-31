import Gln.GaussianModel.RankTwo.SecondReduction.Series.Statement
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.Jets
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.GenericIntegers
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.Polynomials
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.Dilation

noncomputable section
namespace RankTwoForms.Integers.Series
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Filter Topology Polynomial Orbits Gauss
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {κ α : Type} [Finite κ] {σ m : ℝ}

section
variable {Q : Width τ} [Q.Linear] {R : (τ → Qbar) → Prop} [PolyClosed R] {a b : τ → Qbar} (h : a ∈ integralFunctions₂ R) (k : b ∈ integralFunctions₂ R) (e : ∀ᶠ i in τ.𝒰, a i * b i = 1)
include h k e

theorem dilate_dilate {L : Lin} [Ranked L] (𝒜 : Acts Q R L) : Function.LeftInverse (dilate κ 𝒜 a) (dilate κ 𝒜 b) := fun x => by
  rw [dilate, dilate, 𝒜.oper_oper_cut (isOper_dilate h) (isOper_dilate k), ← 𝒜.oper_congr_cut .id, 𝒜.oper_id]; rfl
  refine e.mono fun i e p _ => Polynomial.ext fun n => ?_
  simp +contextual [coeff_modByMonic_X_pow, mul_assoc, ← mul_pow, mul_comm (b i), e]

end

variable {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} [F.Principal] [Countable F.I] {P : F.Polys} {c : F.I → ℤ}
  {h : ∀ᶠ i in F.𝒰, ¬((F.q i : ℕ) : ℤ) ∣ c i} {A : ℕ → F.K.Sub Unit} (j : (P.row c h).HasJets A σ) (z : 0 ≤ m) (fit : m ≤ Nat.card κ)
include j z fit

theorem jets_mem_ground {B : SubField F.K} (a : ∀ k, B (A k)) : ground P B c ((P.row c h).jets κ A m) :=
  jets_mem (fun k : ℕ => ⟨k, funext fun i => by rw [P.row_pt]; simp [mul_div_assoc]⟩) j a z fit

theorem image_jets {h'} (j' : (P.row 1 h').HasJets A σ) :
    (P.low.res.oper κ κ fun i f => f.comp (C (c i.1 : Qbar) * X)).image ((P.row 1 h').jets κ A m) = (P.row c h).jets κ A m := by
  have a := comp_fst_mem_integers F (F.inv_mem h); have b := comp_fst_mem_integers F (F.int_mem c)
  have e : ∀ᶠ i : F.scale in F.scale.𝒰, (c i.1 : Qbar)⁻¹ * c i.1 = 1 :=
    eventually_along.2 (h.mono fun i h => .of_forall fun _ => inv_mul_cancel₀ (Int.cast_ne_zero.2 fun z : c i = 0 => h (z ▸ dvd_zero _)))
  have s : Orbits.Galois.stretch (fun i : F.scale => c i.1) = fun i f => f.comp (C (c i.1 : Qbar) * X) := by funext i f; simp [Orbits.Galois.stretch]
  have w := isOper_dilate b
  have i := (dilate_dilate (κ := κ) a b e P.low.res).injective
  rw [dilate] at i
  rw [← s] at w i ⊢
  refine eq_of_le_of_rk_le (Orbits.Galois.stretch_jets w (mem_integers_iff_forall_short_pow.1 a) e j' j (fun k => e.mono fun i e => by
    rw [P.row_pt, P.row_pt, Pi.one_apply]; push_cast; linear_combination -k * intEmb (F.p i.1).gen * e) z fit) ?_
  rw [Lin.Map.rk_image_eq _ _ i, j.rk_jets z fit, j'.rk_jets z fit]

end RankTwoForms.Integers.Series
