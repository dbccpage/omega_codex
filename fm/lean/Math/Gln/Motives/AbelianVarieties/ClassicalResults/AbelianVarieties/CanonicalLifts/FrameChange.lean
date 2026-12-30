import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.ProjectiveIsomorphismIsometry
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.SymplecticBasis
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.FourierCoefficients

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLifts₂
open Matrix Complex
open ShtukaTheory.Abelian (Same HomologyBasisIndex intMat)
open AppellHumbert₂ (E Period lat fac Herm Theta)
open ComplexMultiplication (Mx)
open SiegelFamily (Frame)
open MovesAux

lemma ConverseAux.span {g n d : ℕ} (F : Frame g n d) (hd : 0 < d) (hn : n + 1 = d ^ g) {f : E g → ℂ}
    (hf : Theta F.Ω ((d : ℂ) • 1) F.χ f) : ∃ c : Fin (n + 1) → ℂ, ∀ w, c ⬝ᵥ F.θ w = f w := by
  have : f ∈ Submodule.span ℂ (Set.range fun i z => F.θ z i) := by
    by_contra hx
    have := AppellHumbert₂.count AppellHumbert₂.symplectic AppellHumbert₂.fourier g F.Ω d (n + 1 + 1) F.χ (Fin.cons f fun i z => F.θ z i) F.principal hd
      (χ_ne F) (fun i => by
        refine Fin.cases ?_ (fun i => ?_) i
        · exact hf
        · exact F.theta i) (linearIndependent_finCons.2 ⟨F.indep, hx⟩)
    omega
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 this
  exact ⟨c, fun w => by rw [← hc, Finset.sum_apply]; rfl⟩

theorem fConverse : FConverse := by
  intro ℓ _ g X Φ z z' s L hs hL hn hχ
  let L' : E g →ₗᵢ[ℂ] E g := ⟨L, hn⟩
  have hi : ∀ x y, inner ℂ (L x) (L y) = inner ℂ x y := L'.inner_map_map
  have hl : ∀ a, L (lat (Φ.fr z).Ω a) = lat (Φ.fr z').Ω (s *ᵥ a) := fun a => by
    rw [Φ.period, Φ.period, lat, lat, hL, cast_mulVec]
  choose γ hγ using fun i => ConverseAux.span (Φ.fr z) (by norm_num) Φ.card (f := fun w => (Φ.fr z').θ (L w) i)
    ⟨((Φ.fr z').theta i).diff.comp L'.toContinuousLinearMap.differentiable, fun a v => by
      rw [map_add, hl, ((Φ.fr z').theta i).shift, hχ, ← hl, AppellHumbert₂.CountAux.fac_eq, AppellHumbert₂.CountAux.fac_eq, hi, hi]⟩
  have e : ∀ w, of γ *ᵥ (Φ.fr z).θ w = (Φ.fr z').θ (L w) := fun w => funext fun i => hγ i w
  refine ⟨of γ, hs, ?_, ⟨L, hL⟩, fun a => ?_⟩
  · rw [← vecMul_injective_iff_isUnit]
    intro u v huv
    have h0 : (u - v) ᵥ* of γ = 0 := by rw [sub_vecMul]; exact sub_eq_zero.2 huv
    refine sub_eq_zero.1 (funext (Fintype.linearIndependent_iff.1 (Φ.fr z').indep (u - v) (funext fun w => ?_)))
    obtain ⟨w, rfl⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective L from L'.injective) w
    have := dotProduct_mulVec (u - v) (of γ) ((Φ.fr z).θ w)
    rw [h0, e, zero_dotProduct] at this
    rw [Finset.sum_apply]
    exact this
  · refine same_of ?_ (same_symm (Φ.theta _ _)) (same_symm (Φ.theta _ _))
    rw [e, add_zero, hL]
    exact ⟨(Φ.fr z').ne _, 1, (one_smul _ _).symm⟩

end AbelianMotives.ClassicalResults₂.CanonicalLifts₂
