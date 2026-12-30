import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.IdempotentSplitting
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.Defs

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.PieceA

variable {p : ℕ} [Fact p.Prime]

theorem ker_map {c c' : PerfectTestObject p} (u : c ⟶ c') (k : ℕ) :
    RingHom.ker c'.θ ^ k = (RingHom.ker c.θ ^ k).map (WittVector.map u.f.f) := by
  have e : WittVector.map u.f.f (WittVector.map c.s (xi p)) = WittVector.map c'.s (xi p) :=
    WittVector.ext fun _ => RingHom.congr_fun u.f.hs _
  rw [Ideal.map_pow, c.ker, c'.ker, Ideal.map_span, Set.image_singleton, e]

theorem JW_eq_map_wittVector_map {c c' : PerfectTestObject p} (u : c ⟶ c') (k n : ℕ) : WittIdealKerThetaPowSupPPow c' k n = (WittIdealKerThetaPowSupPPow c k n).map (WittVector.map u.f.f) := by
  rw [WittIdealKerThetaPowSupPPow, WittIdealKerThetaPowSupPPow, Ideal.map_sup, ← ker_map, Ideal.map_span, Set.image_singleton, map_pow, map_natCast]

variable {c c' : PerfectTestObject p} (u : c ⟶ c') {τ : c.T}

theorem surjective (surj : Function.Surjective u.f.f) (k : ℕ) :
    Function.Surjective (Ideal.quotientMap _ (WittVector.map u.f.f) (ker_pow_le u k)) :=
  Ideal.quotientMap_surjective (WittVector.map_surjective _ surj)

theorem mul_mem (hτ : IsIdempotentElem τ) (surj : Function.Surjective u.f.f) (ker : ∀ x, u.f.f x = 0 → τ * x = 0)
    (I : Ideal (WittVector p c.T)) (x : WittVector p c.T) (hx : WittVector.map u.f.f x ∈ I.map (WittVector.map u.f.f)) :
    WittVector.teichmuller p τ * x ∈ I :=
  OntoA.mul_mem_of_map_mem _ (WittVector.map_surjective _ surj) (OntoA.teichmuller_mul_eq_zero p u.f.f hτ ker) I x hx

theorem mul_eq_zero (hτ : IsIdempotentElem τ) (surj : Function.Surjective u.f.f) (ker : ∀ x, u.f.f x = 0 → τ * x = 0) (k : ℕ)
    (x : WittVector p c.T ⧸ RingHom.ker c.θ ^ k) (hx : Ideal.quotientMap _ (WittVector.map u.f.f) (ker_pow_le u k) x = 0) :
    Ideal.Quotient.mk _ (WittVector.teichmuller p τ) * x = 0 := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact mul_mem u hτ surj ker _ x ((ker_map u k).le hx)

theorem mul_eq_zero' (hτ : IsIdempotentElem τ) (surj : Function.Surjective u.f.f) (ker : ∀ x, u.f.f x = 0 → τ * x = 0) (k n : ℕ)
    (x : AA c k n) (hx : AA.map u k n x = 0) : AA.mk c k n (WittVector.teichmuller p τ) * x = 0 := by
  obtain ⟨y, rfl⟩ : ∃ y, AA.mk c k n y = x := Ideal.Quotient.mk_surjective x
  rw [AA.map_mk] at hx
  rw [← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (mul_mem u hτ surj ker _ y ((JW_eq_map_wittVector_map u k n).le (Ideal.Quotient.eq_zero_iff_mem.1 hx)))

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.PieceA
