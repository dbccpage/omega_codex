import Gln.GaussianModel.RankTwo.Automorphic.AdjointSquare.Main
import Gln.GaussianModel.RankTwo.Automorphic.Eigenforms.NormalisedTranslate
import Gln.GaussianModel.RankTwo.Automorphic.FourthMoment.Main
import Gln.GaussianModel.RankTwo.Automorphic.GeometricHypotheses
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Main
import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.Main
import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.Pole.Main
import Gln.GaussianModel.RankTwo.Automorphic.Shimura.Main
import Gln.GaussianModel.RankTwo.Automorphic.StandardLFunction.Main
import Gln.GaussianModel.RankTwo.Automorphic.TensorProducts.Main
import Gln.GaussianModel.RankTwo.BaseField.Existence.Datum

namespace Automorphic
open RankTwoForms.Statement

theorem FormsHaveCoverTraces.claims {D : RankTwoForms.Datum} (h : FormsHaveCoverTraces D) (base : D.HasBase) {n} (f : Fin n → Eigenform D.F)
    (k : ∀ i, ∃ g : Eigenform D.F, Normalised g ∧ g.level ∣ D.N ∧ g.α + g.β = (f i).α + (f i).β) :
    (∀ i, (f i).Riemann ∧ (f i).Ramanujan) ∧ Tensors f ∧ HasGalois f := by
  obtain ⟨τ, L, _, _, W, Γ, h⟩ := h base
  refine claims_of_traces (Γ := Γ) (emb := D.emb) fun i => ?_
  obtain ⟨g, normal, d, same⟩ := k i
  obtain ⟨Z, N, P, ρ, e⟩ := h g normal d
  rw [← same]
  exact ⟨Z, N, P, fun u => (ρ u).1.trace, isChar_iff.2 ⟨ρ.toMonoidHom, ρ.continuous, fun _ => rfl⟩, e⟩

variable (all : ∀ D, FormsHaveCoverTraces D)
include all

theorem riemann_ramanujan_tensors_hasGalois {F : Type} [Field F] [NumberField F] {n} (f : Fin n → Eigenform F) : (∀ i, (f i).Riemann ∧ (f i).Ramanujan) ∧ Tensors f ∧ HasGalois f := by
  choose g normal same using fun i => Forms.exists_normalised (f i)
  obtain ⟨M, le, -, h⟩ := RankTwoForms.Datum.induction (P := fun F _ _ _ N => ∀ f : Fin n → Eigenform F,
      (∀ i, ∃ g : Eigenform F, Normalised g ∧ g.level ∣ N ∧ g.α + g.β = (f i).α + (f i).β) → (∀ i, (f i).Riemann ∧ (f i).Ramanujan) ∧ Tensors f ∧ HasGalois f)
    (fun D base => (all D).claims base) F (Classical.arbitrary _) (N := ∏ i, (g i).level) (Finset.prod_ne_zero_iff.2 fun i _ => (g i).level_ne_bot)
  exact h f fun i => ⟨g i, normal i, (Finset.dvd_prod_of_mem (fun i => (g i).level) (Finset.mem_univ i)).trans (Ideal.dvd_iff_le.2 le), same i⟩

theorem claims : Claims := fun _ _ _ f => have ⟨h, t, _⟩ := riemann_ramanujan_tensors_hasGalois all fun _ : Fin 1 => f; ⟨(h 0).1, (h 0).2, powers_of_tensors t⟩
theorem tensors : TensorClaim := fun _ _ _ _ f => (riemann_ramanujan_tensors_hasGalois all f).2.1
theorem galois : GaloisClaim := fun _ _ _ _ f => (riemann_ramanujan_tensors_hasGalois all f).2.2

end Automorphic
