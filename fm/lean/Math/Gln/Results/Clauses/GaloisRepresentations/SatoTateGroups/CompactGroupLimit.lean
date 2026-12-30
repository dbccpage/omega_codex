import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.LieQuotients

set_option autoImplicit false

open Filter Topology Function
open GeneralLinearForms.Unique (Cpt tr IsUnitaryRepCharacter SameFrobeniusEigenvalues Alike Gives Cheb componentMapKernel)
open GaussianFoundations.Lie (IsLie)

namespace MainClauses.ArithmeticGeometry.Name
namespace Limit
variable {ι : Type} {G G' : Cpt} {x : ι → G} {x' : ι → G'}

theorem cheb (h : ∀ O ∈ 𝓝 (1 : G), ∃ (H : Cpt) (π : G →ₜ* H), Surjective π ∧ (∀ g, π g = 1 → g ∈ O) ∧ Cheb (InConjClassAt (π ∘ x))) : Cheb (InConjClassAt x) := by
  refine ⟨Eventually.of_forall fun v => ⟨x v, IsConj.refl _⟩, ?_⟩
  rintro O o ⟨g, hg⟩
  obtain ⟨H, π, s, k, c⟩ := h {a | g * a ∈ O} ((o.preimage (continuous_const_mul g)).mem_nhds (by simpa using hg))
  have cl : IsClosed (π '' Oᶜ) := (o.isClosed_compl.isCompact.image π.continuous).isClosed
  have ne : π g ∈ (π '' Oᶜ)ᶜ := by
    rintro ⟨a, m, e⟩
    have := k (g⁻¹ * a) (by rw [map_mul, map_inv, e, inv_mul_cancel])
    exact m (by simpa using this)
  refine (c.2 _ cl.isOpen_compl ⟨_, ne⟩).mono ?_
  rintro v ⟨w, m, e⟩
  obtain ⟨b, e⟩ := isConj_iff.1 e
  obtain ⟨y, rfl⟩ := s b
  refine ⟨y * x v * y⁻¹, by_contra fun n => m ⟨_, n, ?_⟩, isConj_iff.2 ⟨y, rfl⟩⟩
  rw [map_mul, map_mul, map_inv]
  exact e

theorem gives (h : ∀ O ∈ 𝓝 (1 : G), ∃ (H H' : Cpt) (π : G →ₜ* H) (π' : G' →ₜ* H'), Surjective π ∧ (∀ g, π g = 1 → g ∈ O) ∧ Gives (InConjClassAt (π ∘ x)) (InConjClassAt (π' ∘ x'))) :
    Gives (InConjClassAt x) (InConjClassAt x') := by
  refine ⟨cheb fun O o => ?_, ?_⟩
  · obtain ⟨H, _, π, _, s, k, c⟩ := h O o
    exact ⟨H, π, s, k, c.1⟩
  rintro _ ⟨d, ρ, rfl⟩
  obtain ⟨W, w, hW⟩ := IsLie.out (G := Matrix.unitaryGroup (Fin d) ℂ)
  obtain ⟨H, H', π, π', s, k, c⟩ := h (ρ ⁻¹' W) (ρ.continuous.continuousAt.preimage_mem_nhds (by simpa using w))
  have le : componentMapKernel π ≤ componentMapKernel ρ := (Subgroup.map_eq_bot_iff _).1 (hW _ fun _ ⟨a, m, e⟩ => e ▸ k a m)
  obtain ⟨τ, hτ⟩ := GeneralLinearForms.Unique.QuotP.lift π s ρ le
  obtain ⟨_, ⟨d', τ', rfl⟩, t⟩ := c.2 (tr τ) ⟨d, τ, rfl⟩
  refine ⟨tr (τ'.comp π'), ⟨d', _, rfl⟩, t.mono fun v e u u' a a' n => ?_⟩
  have := e (π u) (π' u') (π.toMonoidHom.map_isConj a) (π'.toMonoidHom.map_isConj a') n
  rw [← map_pow, ← map_pow] at this
  have e1 : tr ρ (u ^ n) = tr τ (π (u ^ n)) := congrArg (fun M : Matrix.unitaryGroup (Fin d) ℂ => M.1.trace) (hτ _).symm
  exact e1.trans this

end Limit

theorem s_limit : St_limit := fun _ _ _ _ _ h =>
  ⟨Limit.gives fun O o => let ⟨H, H', π, π', s, _, k, _, a⟩ := h O o _ univ_mem; ⟨H, H', π, π', s, k, a.1⟩,
   Limit.gives fun O o => let ⟨H, H', π, π', _, s, _, k, a⟩ := h _ univ_mem O o; ⟨H', H, π', π, s, k, a.2⟩⟩

end MainClauses.ArithmeticGeometry.Name
