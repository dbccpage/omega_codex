import Gln.Reciprocity.FontaineMazur.Local.Parameters.TateTwist
import Gln.Reciprocity.FontaineMazur.DeRham.Main
import Gln.Reciprocity.FontaineMazur.Character.Reduction

open NumberField Matrix

namespace FontaineMazurTheory.Automorphy.CMFields

open Character Character.Euler Traces.Galois Checks.DeRhamExamples DeRham.Kummer

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [Algebra F Ω] {ℓ r : ℕ} [Fact ℓ.Prime]
  {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)}

set_option synthInstance.maxHeartbeats 200000 in
theorem exists_isArithmetic_twist (i : Ω ≃ₐ[F] AlgebraicClosure F) (cont : Continuous ρ) (pos : 0 < r)
    (irr : ∀ W : Submodule (PadicAlgCl ℓ) (Fin r → PadicAlgCl ℓ), (∀ g, ∀ v ∈ W, (ρ g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (ramified : {𝔭 : Ideal (𝓞 F) | ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧
      ∃ g ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), ρ g ≠ 1}.Finite) (deRham : IsDeRham ρ) :
    ∃ (m w : ℕ) (bad : Finset ℕ) (ρ' : Gal(Ω/F) →* GL (Fin r) (PadicAlgCl ℓ)),
      (∀ g, (ρ' (i.autCongr.symm g)).val = (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) (cyclotomicCharacter _ ℓ g.toRingEquiv))⁻¹ ^ m • (ρ g).val) ∧
      Continuous ρ' ∧ CoefficientsIn (ℓ := ℓ) ⊤ ρ' ∧ IsArithmetic bad (inclusion Ω F).range w (extendedTrace ρ') ∧
      IsIrreducibleTrace (inclusion Ω F).range (extendedTrace ρ') := by
  obtain ⟨E, _, _, j, m, w, S, P, cont', good, integral, pure⟩ :=
    (Checks.DeRhamExamples.conclusion_iff cont ramified).1 (geometricRepresentationsAreArithmetic F ℓ r ρ cont irr ramified deRham)
  have : Algebra.IsIntegral F Ω := .tower_top (R := ℚ)
  have continuous : Continuous ((twist ρ (-m)).comp i.autCongr.toMonoidHom) := cont'.comp (Euler.continuous_autCongr i)
  have back (g) : (twist ρ (-m)).comp i.autCongr.toMonoidHom (i.autCongr.symm g) = twist ρ (-m) g := by
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
  refine ⟨m, w, _, _, fun g => ?_, continuous, fun e φ v => ?_,
    (HasPolynomials.comp good i).isArithmetic continuous integral (by simpa only [absNorm_rpow] using pure),
    isIrreducibleTrace_extendedTrace pos fun W stable => irr W fun g v mem => ?_⟩
  · rw [back, twist_val, ← algebraMap_smul (PadicAlgCl ℓ), map_zpow₀, _root_.zpow_neg, zpow_natCast, ← inv_pow]; rfl
  · obtain ⟨f, mem, eq⟩ := (isDeRham_twist deRham (-m)).coefficientsIn (e.comp i.symm.toRingEquiv.toRingHom) φ v
    exact ⟨f, mem, fun g s k => eq g _ fun x => by simpa using k (i.symm x)⟩
  · have := stable (i.autCongr.symm g) v mem
    rwa [back, twist_val, smul_mulVec, ← algebraMap_smul (PadicAlgCl ℓ), W.smul_mem_iff (by simp)] at this

end FontaineMazurTheory.Automorphy.CMFields
