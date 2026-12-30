import Gln.Reciprocity.FontaineMazur.Local.Parameters.Archimedean.Algebraic
import Gln.Reciprocity.FontaineMazur.Local.Towers.ListTower

open FontaineMazurTheory.Character

namespace FontaineMazurTheory.Local.Parameters

open Arch

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ r w : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ →+* ℂ}
  {𝔔 : ∀ p, PrimeAbove Ω p} {𝒮 : Set (Parameter 𝔔)} {P : Parameter 𝔔} {ρ : Gal(Ω/ℚ) →* GL (Fin r) (PadicAlgCl ℓ)}

theorem IsComplete.isAlgebraic [Inputs.EllipticCurves] (sys : IsComplete σ 𝒮)
    (conductor : ∀ {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} (T : Tower K Ω G),
      T.CarriesInfinity → T.Members σ → T.LogConductor)
    (hρ : IsIrreducibleArithmetic ρ w) (mem : P ∈ 𝒮) (same : P.MatchesAlmostEverywhere σ ρ w) : P.IsAlgebraic σ ρ w := by
  obtain ⟨bad, Ψ, hΨ⟩ := exists_isGaussian Ω ℓ
  obtain ⟨bad', ar⟩ := hρ.isArithmetic
  obtain ⟨_, _, _, _, _, _, _, T, _, -, hT, sub, ⟨M⟩, realises⟩ := exists_listTower (bad := bad ∪ bad') (H := (cond · (gaussian Ω) ⊤))
    (w := (cond · 1 w)) (τ := (cond · Ψ fun g => (ρ g).val.trace)) (Finset.mem_union_left _ hΨ.ell_mem)
    (Bool.rec (ar.mono Finset.subset_union_right) (hΨ.toIsArithmetic.mono Finset.subset_union_left)) σ
  obtain ⟨n, U, hU⟩ := realises true
  obtain ⟨_, V, hV⟩ := realises false
  obtain rfl : n = 1 := Nat.cast_eq_one.1 (hU.rank_eq.symm.trans hΨ.one)
  exact sys.isAlgebraic_of_tower hT M (conductor T hT M) hΨ (Finset.subset_union_left.trans sub) hU hρ hV
    ⟨AddSubmonoid.subset_closure mem, same⟩

end FontaineMazurTheory.Local.Parameters
