import Gln.Reciprocity.AllWeights.GaloisRepresentations.ElementaryDefinition.OfGaloisRepresentation
import Gln.AutomorphicForms.GeneralLinear.BridgeGalois.GaloisRepresentations

open NumberField IsDedekindDomain
namespace ReciprocityAllWeights.RankinSelbergTransfers
open GeneralLinearForms.RamanujanBridge GeneralLinearForms.AdelicTransferComparison

theorem galTo : GeneralLinearForms.InfinitesimalCharacterComparison.St_galTo := by
  intro E T C Ω _ _ _ _ _ _ _ ι ε Φ Ψ c H k f κ ℓ A closure adic h
  have : Fact ℓ.Prime := ⟨adic.prime'⟩
  obtain ⟨σ, hA⟩ := adic.exists_equiv Ψ
  obtain ⟨Θ, hΘ⟩ := closure.exists_equiv'
  obtain ⟨w, d, β, ρ, S, hβ, rep, place⟩ := words Ψ hΘ k.1 hA (n := f.n) (Sat := fun v a => RamanujanSelberg.Sat v (toForm c H k f).φ a) (h σ)
  refine ⟨w, d, β, ρ, S.card, fun i => pe Φ (S.equivFin.symm i), hβ, rep, fun e q he ne => ?_⟩
  obtain ⟨v, rfl, rfl⟩ := H.place.1 he
  obtain ⟨α, sat, at'⟩ := place v fun mem => ne (S.equivFin ⟨v, mem⟩) (congrArg (fun u : S => pe Φ u.1) (S.equivFin.symm_apply_apply ⟨v, mem⟩).symm)
  refine ⟨α, Ψ.symm (√(Ideal.absNorm v.asIdeal) : ℝ), (toForm_sat c H k f v α).2 sat, ?_,
    nonneg_map Ψ.symm k.2 ((nonneg_iff _).2 ⟨_, Real.sqrt_nonneg _, rfl⟩), ?_⟩
  · rw [nat_eq]
    refine (map_mul Ψ.symm _ _).symm.trans ?_
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast, map_natCast]
  · rw [funext fun a => propext (H.small v a), pow_eq]
    exact at'

end ReciprocityAllWeights.RankinSelbergTransfers
