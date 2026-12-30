import Gln.GaussianModel.LanglandsGroup.PrimeLabels.Main
import Gln.GaussianModel.Foundations.Theta.Rational

namespace LanglandsGroupTheory.Forms
open GaussianFoundations GaussianFoundations.Integers Filter NumberField Rat.HeightOneSpectrum
open GaussianFoundations.Ideles
open Maass.Legs (primesAbove)

variable {p : Nat.Primes} {v : Place ℚ}

theorem pnorm_of_mem (h : v ∈ primesAbove ℚ p) : pnorm v = p := by
  obtain ⟨f, pos, le, e⟩ := Maass.Legs.exists_pnorm_eq_pow (Maass.Legs.mem_primesAbove.1 h)
  rw [e, le.trans_eq (Module.finrank_self ℚ) |>.antisymm pos, pow_one]

theorem mem_above_rat : v ∈ primesAbove ℚ p ↔ v = primesEquiv.symm p := by
  rw [Equiv.eq_symm_apply]
  exact ⟨fun h => Subtype.ext ((GaussianFoundations.Theta.pnorm_rat v).symm.trans (pnorm_of_mem h)),
    fun h => Maass.Legs.mem_primesAbove_of_eq (h ▸ GaussianFoundations.Theta.pnorm_rat v)⟩

theorem primeDegree_rat (v : Place ℚ) : primeDegree v = 1 := by
  rw [primeDegree, GaussianFoundations.Theta.pnorm_rat, ArithmeticFunction.cardFactors_apply_prime (primesEquiv v).2]

theorem real_eq_primeClass (h : v ∈ primesAbove ℚ p) : (Ideles.real ℚ (Real.log p) : IdeleClasses ℚ) = primeClass v := by
  let a : ℚˣ := .mk0 p.1 (Nat.cast_ne_zero.2 p.2.ne_zero)
  let x := (realIdele ℚ (Real.log p) * diag a)⁻¹ * primeIdele v
  have top w : inf w x = 1 := by
    simp only [x, map_mul, map_inv, inf_primeIdele, mul_one, inv_eq_one]
    refine Units.ext ((InfinitePlace.Completion.extensionEmbedding w).injective ?_)
    rw [Units.val_mul, map_mul, inf_realIdele, inf_diag, Module.finrank_self, Nat.cast_one, div_one, Real.exp_neg, Real.exp_log (mod_cast p.2.pos)]
    simp [a, p.2.ne_zero]
  have other w (n : w ≠ v) : ‖(fin w x).1‖ = 1 := by
    have := (FinitePlace.norm_eq_one_iff_notMem ℚ w p.1).2 fun m =>
      n ((mem_above_rat.1 (Maass.Legs.mem_primesAbove.2 m)).trans (mem_above_rat.1 h).symm)
    simpa [x, primeIdele, fin_ne n, fin_diag, a] using this
  have unit w : ‖(fin w x).1‖ = 1 := by
    obtain rfl | n := eq_or_ne w v
    · have : inorm x = 1 := by simp [x, pnorm_of_mem h, Real.exp_neg, Real.exp_log (Nat.cast_pos.2 p.2.pos), p.2.ne_zero]
      simpa [inorm_apply, top, finprod_eq_single _ w other] using this
    · exact other w n
  refine QuotientGroup.eq.2 ⟨x, ⟨top, fun w => ⟨unit w, ?_⟩⟩, ?_⟩
  · simpa [unit, sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max (fin w x).1 (-1)
  have : QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 ℚ) ℚ) (diag a) = 1 := (QuotientGroup.eq_one_iff _).2 ⟨a, rfl⟩
  simp only [x, map_mul, map_inv, this, mul_one]; rfl

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow}

noncomputable def rationalLabels (N : Cover Θ Z) : Labels N ℚ where
  group := ⊤
  isOpen := isOpen_univ
  index := by simp
  cls := ⟨.mk' (fun z => Ideles.real ℚ (Z.pos z)) fun _ _ => by simp [Ideles.real_add],
    QuotientGroup.continuous_mk.comp (Ideles.continuous_real.comp (Z.continuous_pos.comp continuous_subtype_val))⟩
  cycles := .of_forall fun p θ h => by
    refine ⟨1, ⟨?_, fun _ => ⟨⟨⟨_, mem_above_rat.2 rfl⟩, 0, primeDegree_pos _⟩, QuotientGroup.subsingleton_quotient_top.elim ..⟩⟩,
      fun v => ⟨⟨θ, trivial⟩, by simp [primeDegree_rat], .trans ?_ (real_eq_primeClass v.2)⟩⟩
    · rintro ⟨v, i⟩ ⟨w, j⟩ -
      obtain rfl : v = w := Subtype.ext ((mem_above_rat.1 v.2).trans (mem_above_rat.1 w.2).symm)
      have := primeDegree_rat v.1
      congr 1; omega
    · rw [← h.pos]; rfl

end LanglandsGroupTheory.Forms
