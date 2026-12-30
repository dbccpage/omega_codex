import Gln.Motives.AbelianVarieties.Shtukas.Basic.Adic
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Size

namespace ShtukaTheory.Index
open Adic Filter
variable {I : Index} (R M : Type) [CommRing R] [Adic R] [AddCommGroup M] [Module R M] [Module.Finite R M]
  {n t : I → ℕ} {a τ : ℝ}

theorem Modulus.sample_res (h : I.Modulus n) : I.Sample fun i => Res R M (n i) := by
  obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R M
  refine Sample.of_surjective (Ω := fun i => Res R (Fin k → R) (n i)) ?_ _ fun i => Res.map_surjective hf
  simpa only [Sample, Res.card, Nat.cast_pow, pow_mul] using (h.moderate_pow (L R)).pow _

variable {R} [Module.Free R M]

theorem HasSize.card_res (h : I.HasSize (fun i => (L R : ℝ) ^ n i) a) :
    I.HasSize (fun i => Nat.card (Res R M (n i))) (Module.finrank R M * a) := by
  simpa only [Res.card, Nat.cast_pow, pow_mul] using h.pow _

theorem HasSize.index_ker_down (h : I.HasSize (fun i => (L R : ℝ) ^ t i) τ) (le : t ≤ n) :
    I.HasSize (fun i => (Res.down R M (n i) (t i)).ker.index) (Module.finrank R M * τ) := by
  simpa only [Res.index_ker_down R M (le _), Nat.cast_pow, pow_mul] using h.pow _

theorem HasSize.card_ker_down (h : I.HasSize (fun i => (L R : ℝ) ^ n i) a) (k : I.HasSize (fun i => (L R : ℝ) ^ t i) τ)
    (le : t ≤ n) : I.HasSize (fun i => Nat.card (Res.down R M (n i) (t i)).ker) (Module.finrank R M * (a - τ)) := by
  simpa only [Res.card_ker_down R M (le _), Nat.cast_pow, pow_mul, pow_sub₀ _ (pos_real R).ne' (le _), div_eq_mul_inv]
    using (h.div k).pow _

end ShtukaTheory.Index
