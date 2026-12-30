import Gln.Motives.AbelianVarieties.Shtukas.Average.MarkingDefs
open scoped FiniteCoverTheory.Flags

namespace ShtukaTheory
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter Topology TensorProduct

class ShortTheorem : Prop where
  short (W : HeightedPlaceSystem) {I : Index} {R O M : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] [Module.Free R O]
      [Module.Finite R O] [Nontrivial O] [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
      {n t : I → ℕ} {y : ∀ i, W.Flag (Res R M (n i))} {w : I → Weight} {s : I → ℝ} (e : ℕ)
      (g : I → Fin (Module.finrank R O) → O) (z : I → AlgebraicPrime → O) :
    I.Modulus n → t ≤ n → (W.generic I).Box y (fun i => (Res.down R M (n i) (t i)).ker) → W.Light y s →
    (∀ᶠ i in I.𝒰, 0 < s i) → (∀ᶠ i in I.𝒰, mults R O e ≤ .span R (.range (g i))) →
    (∀ᶠ i in I.𝒰, ∀ k, (w i).Marks fun v => (Submodule.Quotient.mk (z i v) : Res R O k)) →
    (∀ᶠ i in I.𝒰, ∀ v, (w i).d v ≠ 0 → IsUnit (z i v) ∧ ∃ j, z i v - g i j ∈ mults R O (e + 1)) →
    (∀ j, Tendsto (fun i => (w i).law.real {v | z i v - g i j ∈ mults R O (e + 1)}) I.𝒰 (𝓝 (Module.finrank R O : ℝ)⁻¹)) →
    ∀ ε > 0, ∀ᶠ i in I.𝒰,
      ‖W.avg (w i) (s i) fun v =>
        ((Module.finrank R O : ℝ) • W.along (Res.map (n i) (TensorProduct.mk R O M (z i v))) (y i))‖ ^ 2 ≤
      ‖W.quot (Res.down R (O ⊗[R] M) (n i) (t i)).ker‖ ^ 2 + ε * I.U i

end ShtukaTheory
