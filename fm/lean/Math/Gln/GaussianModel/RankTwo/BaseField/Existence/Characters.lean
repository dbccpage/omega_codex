import Gln.GaussianModel.RankTwo.BaseField.Existence.IdeleClassQuotient

namespace RankTwoForms
open GaussianFoundations

theorem Datum.Chart.exists_char {Y : Flow} {q : Ideles.Onto datum.F Y} (c : datum.Chart q) (ψ : AddChar Posn Circle) (h : Continuous ψ) :
    ∃ χ : Ideles.Class Fld →ₜ* Circle, ∀ p : RayPrime, χ (Ideles.primeClass p.ideal) = ψ p.frob := by
  obtain ⟨k, e⟩ : ∃ k : Y → Circle, ∀ t, k (c.j t) = ψ t := ⟨_, c.isOpenEmbedding.injective.extend_apply ψ 1⟩
  exact ⟨.comp ⟨.mk' k (c.surjective.forall₂.2 (by simp [← c.j_add, e, ψ.map_add_eq_mul])),
    (c.isOpenEmbedding.isOpenMap.isQuotientMap c.isOpenEmbedding.continuous c.surjective).continuous_iff.2 (h.congr (e · |>.symm))⟩ q.map,
    fun p => (congrArg k (c.j_frob p)).symm.trans (e _)⟩

end RankTwoForms
