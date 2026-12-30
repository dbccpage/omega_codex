import Gln.Reciprocity.FontaineMazur.Automorphy.Weights.HodgeSymmetry
import Gln.Reciprocity.FontaineMazur.Automorphy.Weights.CMSubfield

open NumberField

namespace FontaineMazurTheory.Weights

open Character Traces.Galois Local.Parameters

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] [Algebra F Ω] {ℓ w : ℕ} [Fact ℓ.Prime]
  {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ} {W : (Ω →+* PadicAlgCl ℓ) → Multiset ℤ} {𝔔 : ∀ p, PrimeAbove Ω p} {𝒮 : Set (Parameter 𝔔)}

theorem IsGeometricTrace.descends [Inputs.EllipticCurves] (h : IsGeometricTrace (inclusion Ω F).range w τ W)
    (sys : ∀ σ : PadicAlgCl ℓ →+* ℂ, IsComplete σ 𝒮) {e e' : Ω →+* PadicAlgCl ℓ}
    (same : ∀ x ∈ realOrCMPart F, e' (algebraMap F Ω x) = e (algebraMap F Ω x)) : W e' = W e := by
  obtain ⟨γ, rfl⟩ := DeRham.Kummer.exists_eq_comp e e'
  let S : Subgroup Gal(Ω/ℚ) :=
    { carrier := {γ | ∀ e : Ω →+* PadicAlgCl ℓ, W (e.comp γ.toRingHom) = W e}
      one_mem' := fun _ => rfl
      mul_mem' := fun {a _} ha hb e => (hb (e.comp a.toRingHom)).trans (ha e)
      inv_mem' := fun {a} ha e => (ha _).symm.trans (congrArg W (RingHom.ext fun x => congrArg e (a.symm_apply_apply x))) }
  refine mem_of_fixes_part (F := F) (S := S) (fun _ => h.comp_eq) (fun {_ _ c _} hc hc' e => ?_) (fun x mem => e.injective (same x mem)) e
  refine (h.symmetric sys hc' (e.comp c.toRingHom)).trans ?_
  rw [h.symmetric sys hc]
  simp

end FontaineMazurTheory.Weights
