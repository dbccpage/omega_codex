import Gln.GaussianModel.Ramanujan.Tube.HasseInvariants.BoundedQuasiIsogeny
import Gln.GaussianModel.Ramanujan.Tube.HasseInvariants.Equations
import Gln.GaussianModel.Ramanujan.Tube.HasseInvariants.Truncation

namespace RamanujanBound.Tube.Setup.Display
open Hasse RamanujanBound.Witt
variable {𝔖 : Setup}

@[simp] theorem t_eq_zero (x : 𝔖.Display 𝔖.k) (j : Fin 𝔖.m) : x.t j = 0 := by
  rw [t, comb, Finset.sum_eq_zero fun i m => ?_]
  · simp
  · rw [most_eq_zero, zero_pow (power_ne_zero ((Finset.HasAntidiagonal.antidiagonal.snd_le m).trans_lt j.2)), mul_zero]

theorem exists_lies (𝔖 : Setup) (n : ℕ) : ∃ Q, ∀ (S : Type) [CommRing S] [Algebra 𝔖.k S] [Algebra.FiniteType 𝔖.k S] (x : 𝔖.Display S),
    x.PoleLE n → (∀ j, x.t j = 0) → x.Lies Q := by
  obtain ⟨Q, h⟩ := Exact.exists_lies 𝔖 (n + 3)
  obtain ⟨j, k⟩ := exists_most_pow 𝔖
  refine ⟨Q * 𝔖.F.p ^ j * 𝔖.F.p ^ (total 𝔖 * 𝔖.m), fun S _ _ _ x p z => ?_⟩
  let a := Ideal.Quotient.mkₐ 𝔖.k (RingHom.ker (frob (𝔖.ι₀ S) (total 𝔖 * 𝔖.m)))
  obtain ⟨y, e⟩ := exists_exact (x := (x.map a).map (Root.into 𝔖 _ j))
    (fun b => (most_map ..).trans (k _ _ (x.deep_of_t le_rfl fun i _ => z i) b)) fun _ => p _
  exact lies_of_map a (fun _ => Ideal.Quotient.eq_zero_iff_mem.1) (lies_of_map (Root.into 𝔖 _ j) (fun _ => id) (e ▸ h _ y))

end RamanujanBound.Tube.Setup.Display
