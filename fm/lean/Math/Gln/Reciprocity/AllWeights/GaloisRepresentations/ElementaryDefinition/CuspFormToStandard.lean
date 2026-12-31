import Gln.Reciprocity.AllWeights.GaloisRepresentations.ElementaryDefinition.ToGaloisRepresentation
import Gln.AutomorphicForms.GeneralLinear.BridgeGalois.GaloisRepresentations

open NumberField IsDedekindDomain
namespace ReciprocityAllWeights.RankinSelbergTransfers
open GeneralLinearForms.RamanujanBridge GeneralLinearForms.AdelicTransferComparison

theorem eq_sqrt {r : ℂ} {q : ℕ} (sq : r * r = nat q) (nonneg : Nonneg r) : r = (√(q : ℝ) : ℝ) := by
  obtain ⟨s, hs, rfl⟩ := (nonneg_iff r).1 nonneg
  rw [nat_eq] at sq
  rw [← show s * s = (q : ℝ) by exact_mod_cast sq, Real.sqrt_mul_self hs]

theorem galFrom : GeneralLinearForms.InfinitesimalCharacterComparison.St_galFrom := by
  intro E _ _ c H k f ℓ _ σ h
  obtain ⟨w, d, β, ρ, l, s, hβ, rep, place⟩ := h (AlgebraicClosure E) (algebraMap E _) _ (isClosure E) (isAdic σ)
  have fs : (pe (RingEquiv.refl (RamanujanSelberg.Ad E)) ⁻¹' Set.range s).Finite := (Set.finite_range s).preimage fun _ _ _ _ => pe_injective₃
  refine conclusion σ rep (Sat := fun v a => RamanujanSelberg.Sat v (toForm c H k f).φ a) (w := w) hβ fs.toFinset fun v hv => ?_
  obtain ⟨α, r, sat, sq, nonneg, at'⟩ := place _ _ (H.place.2 ⟨v, rfl, rfl⟩) fun i q => hv (fs.mem_toFinset.2 ⟨i, q.symm⟩)
  obtain rfl := eq_sqrt sq nonneg
  rw [funext fun a => propext (H.small v a), pow_eq] at at'
  exact ⟨α, (toForm_sat c H k f v α).1 sat, at'⟩

end ReciprocityAllWeights.RankinSelbergTransfers
