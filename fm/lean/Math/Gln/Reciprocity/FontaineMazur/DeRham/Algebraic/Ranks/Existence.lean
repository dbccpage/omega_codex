import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.Ranks.LargeRankPoints

open Real FontaineMazurTheory.Traces
open scoped Pointwise Polynomial

namespace FontaineMazurTheory.DeRham.Algebraic

noncomputable def dualRep (R : Rep) : Rep :=
  let ρ : R.Γ →* Matrix (Fin R.r) (Fin R.r) ℤ_[R.ℓ] := ⟨⟨fun g => (R.ρ g⁻¹).transpose, by simp⟩, by simp⟩
  have ker n : (matrixMod ρ n).ker = (matrixMod R.ρ n).ker := by
    ext g
    rw [← (matrixMod R.ρ n).ker.inv_mem_iff]
    exact Matrix.transpose_eq_one (M := matrixMod R.ρ n g⁻¹)
  { R with
    ρ := ρ
    exists_level := by simpa only [ker] using R.exists_level
    equidistributed := by simpa only [ker] using R.equidistributed }

theorem tr_dualRep (R : Rep) (g : R.Γ) : (dualRep R).tr g = (R.ρ g⁻¹).trace := Matrix.trace_transpose _

theorem exists_ranks (R : Rep) (k : ℕ) : ∃ C : ℕ, ∀ {n m D β : ℕ} {Λ J Q : ℝ} {Ψ Ψ' : Set (ZMod (R.ℓ ^ n))}
    {A : Type} [CommRing A] (θ : A → ZMod (R.ℓ ^ n)) (κ : A →+* ℤ[X]) (ev : (Fin m → A) →+ ZMod (R.ℓ ^ n))
    {V V' : Set (Fin m → A)} {F : ℕ → Ideal ℤ[X]},
    IsStable R C Λ J (fun p => (R.ρ (R.frob p)⁻¹).trace) Ψ →
    IsStable R C Λ J (fun p => (R.ρ (R.frob p)⁻¹).trace) Ψ' → (n : ℝ) ^ C ≤ Q → log Q ≤ Λ → D ≤ Λ →
    n ^ k ≤ 2 ^ β → n ≤ Λ * (m * β) → C * J * log Q ≤ D * (m * β) → m * D ≤ n / Λ ^ C →
    Doubling (n / Λ ^ C) V → Doubling (n / Λ ^ C) V' → V'.InjOn ev → V.MapsTo ev Ψ →
    (∃ K : Finset (Fin m → A), log K.card ≤ n / Λ ^ C ∧ ∀ v ∈ V - V, (∀ i, κ (v i) = 0) → v ∈ K) →
    (∀ (g : A) f, ev (g • f) = θ g * ev f) →
    (∀ f : Fin m → ℤ[X], (∀ i, f i ∈ polyBox D β) → ∃ v ∈ V, ∀ i, κ (v i) = f i) →
    (∀ f ∈ polyBox D (8 * β), ∃ g, κ g = f ∧ g • V ⊆ V' ∧ θ g • Ψ ⊆ Ψ') →
    (∀ p ∈ window 1 Q, ∀ f ∈ V' - V', PadicInt.toZModPow n (R.trace p 1) * ev f ∈ Ψ' - Ψ' → ∀ i, κ (f i) ∈ F p) →
    ∃ Big, AreRanks Big (window 1 Q) F D β (n ^ k) (Q / n ^ k) (C * J / (m * β)) := by
  obtain ⟨C, h⟩ := Seeds.exists_areRanks (dualRep R) k
  refine ⟨C, fun {n m D β Λ J Q Ψ Ψ' A _} θ κ ev V V' F stable stable' le_Q log_le D_le pow_le n_le J_le rank_le doubling doubling'
    injOn mapsTo ker ev_smul onto multiplier denominator => ?_⟩
  have trace p : (dualRep R).trace p 1 = (R.ρ (R.frob p)⁻¹).trace := 
    (tr_dualRep R _).trans (congrArg (fun g : R.Γ => (R.ρ g⁻¹).trace) (pow_one (R.frob p)))
  have inverse p : (dualRep R).tr (R.frob p)⁻¹ = R.trace p 1 := 
    (tr_dualRep R _).trans (congrArg R.tr ((inv_inv (R.frob p)).trans (pow_one _).symm))
  have dual {Ψ : Set (ZMod (R.ℓ ^ n))} (h : IsStable R C Λ J (fun p => (R.ρ (R.frob p)⁻¹).trace) Ψ) :
      IsStable (dualRep R) C Λ J ((dualRep R).trace · 1) Ψ := funext trace ▸ ⟨h.1, h.2, h.3, h.4, h.5⟩
  exact h (n := n) (Λ := Λ) ⟨m, D, β, J, Q, Ψ, Ψ', A, θ, κ, ev, V, V', F, dual stable, dual stable', le_Q, log_le, D_le, pow_le, n_le,
    J_le, rank_le, doubling, doubling', injOn, mapsTo, ker, ev_smul, onto, multiplier,
    fun p hp f hf mem => denominator p hp f hf (by rw [← inverse]; exact mem)⟩

end FontaineMazurTheory.DeRham.Algebraic
