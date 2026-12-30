import Gln.ZilberPink.SiegelEffective.ScaleArithmetic
import Gln.ZilberPink.SiegelEffective.TraceDivisibility.Main

set_option autoImplicit false
namespace SiegelEffective
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace IntegralNullstellensatz

theorem le_iter_tw {R j s : ℕ} (h : Le j R s) (k : ℕ) : Le (j + 3 * k) R (nx^[k] s) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (ih.add Le.num).pow Le.num

theorem cN_le_E_two {R N : ℕ} (hR : Big R) (hN : N ≤ R) : cN N ≤ E 2 R := by
  have a : ∀ j, Le j R N := fun _ => Le.atom hN
  have s : Le 4 R ((N + 4) * (2 * N + 9) + 1) :=
    ((((a 1).add Le.num).mul ((Le.mul Le.num (a 0)).add Le.num)).add Le.num)
  obtain ⟨k, hk⟩ : ∃ k, k = 2 * ((N * N + (N * N + 3)) * (N * N) + 1 + 1) := ⟨_, rfl⟩
  have k1 : Le 7 R k := hk ▸ Le.mul Le.num ((((((a 1).mul (a 1)).add (((a 0).mul (a 0)).add Le.num)).mul
    ((a 2).mul (a 2))).add Le.num).add Le.num)
  have K : Le (4 + 3 * k + 1) R (kk N) := hk ▸ (le_iter_tw s _).add Le.num
  have c : Le (4 + 3 * k + 1 + 4) R (cN N) := ((Le.pow Le.num K).add (a _)).add ((K.add Le.num).pow Le.num)
  have k2 : Le 11 R (4 + 3 * k + 1 + 4) := ((Le.add Le.num (Le.mul Le.num k1)).add Le.num).add Le.num
  exact ((c hR).trans (tw_mono_left (step0 hR k2.mono) R)).trans (tw_mono _ (le_E 1 R))

end IntegralNullstellensatz

theorem lemNn : LemNn := fun ι _ _ R hR hι => by
  refine ⟨IntegralNullstellensatz.cN (Fintype.card ι), IntegralNullstellensatz.cN_le_E_two hR hι, fun 𝔫 q δ U hp hq _ hU H x hx ht i j => ?_⟩
  have := IntegralNullstellensatz.main 𝔫.toSubmodule δ _ U q x rfl ⟨fun a ha b hb => 𝔫.lie_mem ha hb, hp, fun u hu => (hU u hu).1,
    fun u hu => (hU u hu).2, fun r hr x hx h i j => Int.natAbs_dvd.1 (H r.natAbs
      (Int.natCast_dvd_natCast.1 (Int.natAbs_dvd.2 hr)) x hx (fun u hu => Int.natAbs_dvd.2 (h u hu)) i j)⟩
    (Int.natCast_ne_zero.2 hq.ne') hx (fun w hw => trace_mul_comm x w ▸ ht w hw) i j
  exact_mod_cast this

end SiegelEffective
