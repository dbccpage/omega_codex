import Gln.Results.Clauses.PadicHodgeTheory.HodgeNumbers.Steps
import Gln.Results.Clauses.PadicHodgeTheory.HodgeNumbers.ConormalLemmas

set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace MainClauses.ArithmeticGeometry.Hodge

theorem s_conormal : St_conormal := by
  intro k A Ω _ _ _ _ _ N d u ψ hu hs
  have hψ : ∀ F : MvPolynomial (Fin N) k, aeval (fun l => ψ (u l)) F = ψ (aeval u F) := fun F => (comp_aeval_apply u ψ F).symm
  refine ⟨?_, fun T hT h G hG => ?_⟩
  · let _ : Algebra A Ω := ψ.toRingHom.toAlgebra
    have : IsScalarTower k A Ω := IsScalarTower.of_algebraMap_eq fun a => (ψ.commutes a).symm
    have h1 := Conormal.finrank_add (Ω := Ω) u hu
    rw [Conormal.finrank_fibre d hs] at h1
    have h2 : (polynomialGradientAt (fun l => ψ (u l)) : MvPolynomial (Fin N) k → Fin N → Ω) = fun F j => algebraMap A Ω (aeval u (pderiv j F)) := by
      funext F j
      exact hψ _
    rw [h2]
    exact h1
  · have h1 : (algebraMap k A).Smooth := RingHom.smooth_iff_locally_isStandardSmooth.mpr
      (RingHom.locally_of_locally (fun hf => RingHom.IsStandardSmoothOfRelativeDimension.isStandardSmooth d _ hf) hs)
    have : Algebra.Smooth k A := RingHom.smooth_algebraMap.mp h1
    obtain ⟨g, hg, hg'⟩ := Conormal.split (aeval u : MvPolynomial (Fin N) k →ₐ[k] A) hu
    let _ : Algebra (MvPolynomial (Fin N) k) Ω := (aeval (fun l => ψ (u l)) : MvPolynomial (Fin N) k →ₐ[k] Ω).toRingHom.toAlgebra
    obtain ⟨w, hw, hw'⟩ := Conormal.generates (Ω := Ω) (RingHom.ker (aeval u : MvPolynomial (Fin N) k →ₐ[k] A).toRingHom)
      (fun a ha => by
        have ha' : aeval u a = 0 := ha
        exact (hψ a).trans (by rw [ha', map_zero]))
      g hg (fun G j => pderiv j G) hg' T hT h
    exact ⟨w, hw, hw' G hG⟩

end MainClauses.ArithmeticGeometry.Hodge
