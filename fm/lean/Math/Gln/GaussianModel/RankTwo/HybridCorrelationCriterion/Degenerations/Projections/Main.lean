import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Defs
import Gln.GaussianModel.RankTwo.Descent.Classes.Order
import Gln.GaussianModel.RankTwo.Algebraicity.Gauss.Products

namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Surf
open scoped RealInnerProductSpace

instance projections : Projections where
  out e _ _ _ h n := e.change.nef_of_dot n fun β => by
    have := (real_inner_comm ..).trans (h β.2)
    rw [inner_sub_left, sub_eq_zero] at this
    simp [dot, this]

theorem inner_ultrapower_prim_eq_zero {F Ω : Ground} {f : F.Hom Ω} {D} (t : IsTrue D) (h : ∀ V, ⟪f.prim V, D⟫ = 0) {I : Type} (𝒰 : Ultrafilter I) (V) :
    ⟪(f.upow 𝒰).prim V, (Ω.diag 𝒰).prim D⟫ = 0 :=
  Algebraicity₂.Gauss.blind_inner_eq_zero_ultraproduct (g := f) (Δ := D) (D := 0) (i := fun _ => F.id) (by simpa using t) 𝒰 (fun _ => ⟨Ω, f, Ω.id, rfl⟩)
    (fun _ V => (congrArg (⟪f.prim V, ·⟫) (Ω.id.change.prim_id D)).trans (h V)) (F.diag 𝒰).change (f.upow 𝒰).change (Ω.diag 𝒰).change V

end RankTwoForms.Hybrid
