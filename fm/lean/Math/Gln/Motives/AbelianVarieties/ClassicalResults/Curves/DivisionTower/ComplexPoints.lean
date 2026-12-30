import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Curves
open ShtukaTheory.Abelian Matrix Polynomial Filter Topology Real

variable (ℓ : ℕ) [Fact ℓ.Prime] (g r : ℕ)

theorem lExistsPoint : LExistsPoint ℓ g r := by
  intro orbit C d δ e period betti T G unit j χ hχ
  have le : C.level 0 ≤ C.level j := Tower.level_mono (Nat.zero_le j)
  obtain ⟨z, hz, h0⟩ := T.exists_point (χ.comp (Subalgebra.inclusion le).toRingHom) fun c => hχ c
  obtain ⟨a, ha⟩ := orbit C d δ G ℂ j χ (T.point z) fun f hf => h0 ⟨f.1, hf⟩
  obtain ⟨b, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.2 unit a
  have near (i) : ∃ n : ℤ, PadicInt.toZModPow j (b i) = PadicInt.toZModPow j (n : ℤ_[ℓ]) := by
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective (PadicInt.toZModPow j (b i))
    exact ⟨n, by rw [map_intCast, hn]⟩
  choose n hn using near
  refine ⟨_, (T.point_add n z hz).1, fun f => ?_⟩
  rw [(T.point_add n z hz).2, ha]
  congr 1
  refine G.deck_congr f.2 fun k => ?_
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, hn]

end AbelianMotives.ClassicalResults₂.Curves
