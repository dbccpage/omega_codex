import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.CentreOnTateModule

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open CategoryTheory Matrix NumberField MainClauses.AbelianCuspForms MainClauses.AbelianCuspForms.SimpleFactorConstituent SimpleFactorLinearAlgebra

theorem stInput (hB : StBetti) (hF : StForm) (hS : StSig) (hD : StLieDim) (hT : StLieTr) : StInput := by
  intro K _ _ e Q _ l n d t hc
  obtain ⟨B⟩ := hB K e Q.A
  obtain ⟨ψ, hψ⟩ := hF _ B.j B.T
  obtain ⟨-, -, -, -, Z, -, -, -, Z1, hden, hv⟩ := centre Q B.T₀
  obtain ⟨v, inj, rg, eqv⟩ := hv l n d t hc
  obtain ⟨y, hy⟩ := descend_one Z Z1 fun a => by
    obtain ⟨m, c, hm, -, h⟩ := hden a
    exact rat_of_nsmul hm (induces_unique h (B.hom c.1 c.2.1).2.1)
  have den (a) : ∃ (m : ℕ) (c : Q.A.Centre), 0 < m ∧ m • a = Q.toImageField c ∧ m • y a = B.r c.1 := by
    obtain ⟨m, c, hm, h', h⟩ := hden a
    exact ⟨m, c, hm, h', rat_inj (k := ℚ_[2]) (by rw [rat_nsmul, hy]; exact induces_unique h (B.hom c.1 c.2.1).2.1)⟩
  have act : Action y ψ B.j := ⟨hψ, fun a => by
    obtain ⟨m, c, hm, -, h⟩ := den a
    have := (B.hom c.1 c.2.1).1.eq
    rw [← h, rat_nsmul, smul_mul_assoc, mul_smul_comm] at this
    exact cancel hm this⟩
  have rg' : LinearMap.range v = part y l := Submodule.ext fun x => (rg x).trans (by simp only [mem_part, ← hy, bar_rat])
  refine ⟨_, y, ψ, B.j, B.T, v, act, ?_, fun φ x hx => ?_, inj, rg', fun σ δ h => ⟨_, B.gal σ δ h, eqv δ⟩⟩
  · have := (eigenspaces Q.E (PadicAlgCl 2) _ y).1 l
    rw [← rg', LinearMap.finrank_range_of_inj inj] at this
    rw [← this]
    simp [Module.finrank_pi_fintype, mul_comm]
  · obtain ⟨m, hm, hm'⟩ := hD K Q (e.comp (algebraMap K _))
    obtain ⟨tr, h₁, -⟩ := hT K Q.A
    rw [(hm φ x).1 hx]
    refine dedekind _ _ (fun a => ?_) φ
    obtain ⟨k, c, hk, h', h⟩ := den a
    have := ((h₁ c.1 c.2.1 _ _ _).1 (B.hom c.1 c.2.1).2.2).trans ((h₁ c.1 c.2.1 _ _ _).1 (hm' c)).symm
    rw [← h, ← map_nsmul, (hS Q.E _ y ψ B.j act).1, ← h'] at this
    refine cancel hk ?_
    simpa only [map_nsmul, mul_smul_comm, ← Finset.smul_sum] using this

end AbelianMotives.ClassicalResults₂.HalfTwist₂
