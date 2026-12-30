import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PreliminaryField.QuadraticStep
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.NormFunctor.CohomologicalTriviality
section

open NumberField
open scoped Classical
noncomputable section
namespace NormFunctor.SplitPreliminaryField
open CharactersWithLocalConditions AutomorphyLiftingStatement UnitarySimilitudeShimura.ImaginaryQuadraticFields₂ UnitaryTraceFormula.SquareRootSplitting NormFunctor.QuadraticTowerStep₂ NormFunctor.QuadraticTowerSteps NormFunctor.PreliminaryFieldExistence

theorem dec_adj {l m : ℕ} {δ : Qb} (hl : l.Prime) (hml : ((8 * l : ℕ) : ℤ) ∣ 1 - m)
    (hδ : δ ^ 2 = (m : Qb)) :
    ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal (IntermediateField.adjoin ℚ {δ}) := by
  intro P hP hlP
  have hδ' : δ ^ 2 = (((m : ℤ)) : Qb) := by rw [hδ]; simp
  have h8 : (8 : ℤ) ∣ 1 - (m : ℤ) := Dvd.dvd.trans ⟨l, by push_cast; ring⟩ hml
  have hl' : (l : ℤ) ∣ 1 - (m : ℤ) := Dvd.dvd.trans ⟨8, by push_cast; ring⟩ hml
  exact decomposition_le_gal_adjoin_sqrt (m : ℤ) hl hlP h8 hl' hδ'

theorem tower2 {K Y : Fld} [FiniteDimensional ℚ Y] {l : ℕ} (hl : l.Prime) (n : ℕ) :
    ∀ L k : Fld, DisjointTowerInvariants K Y L → k ≤ PolarisedDeformation.kp L →
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal k) →
    ∃ L' k' : Fld, DisjointTowerInvariants K Y L' ∧ L ≤ L' ∧ 2 ^ n * Module.finrank ℚ L ≤ Module.finrank ℚ L' ∧
      k' ≤ PolarisedDeformation.kp L' ∧ 2 ^ n * Module.finrank ℚ k ≤ Module.finrank ℚ k' ∧
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal k') := by
  induction n with
  | zero => exact fun L k t hk hd => ⟨L, k, t, le_rfl, by simp, hk, by simp, hd⟩
  | succ n ih =>
    intro L k t hk hd
    obtain ⟨m, δ, mp, hml, hδ, hout, t', hr⟩ := realStep t (8 * l) (by have := hl.two_le; omega)
    have hδ1 : δ ^ 2 = ((1 : ℤ) : Qb) * m := by rw [hδ]; simp
    have hkL : k ≤ Y ⊔ L := hk.trans (inf_le_left.trans le_sup_right)
    have hrk := finrank_Kd_eq_two_mul (.inl rfl) mp hδ1 fun h => hout (hkL h)
    have hk' : Kd k δ ≤ PolarisedDeformation.kp (Kd L δ) :=
      sup_le (adjoin_sqrt_le_kp mp.pos hδ (mem_Kd' (k := L))) (hk.trans (inf_le_inf_right _ le_quadraticCompositum))
    have hd' : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal (Kd k δ) :=
      fun P hP hlP g hg => mem_Gal_sup.2 ⟨dec_adj hl hml hδ P hP hlP hg, hd P hP hlP hg⟩
    obtain ⟨L', k', t'', le', hr', hk'', hrk', hd''⟩ := ih _ _ t' hk' hd'
    refine ⟨L', k', t'', le_quadraticCompositum.trans le', ?_, hk'', ?_, hd''⟩
    · rw [hr] at hr'
      calc 2 ^ (n + 1) * Module.finrank ℚ L = 2 ^ n * (2 * Module.finrank ℚ L) := by ring
        _ ≤ _ := hr'
    · rw [hrk] at hrk'
      calc 2 ^ (n + 1) * Module.finrank ℚ k = 2 ^ n * (2 * Module.finrank ℚ k) := by ring
        _ ≤ _ := hrk'

theorem preFld2 : NormFunctor.C.PreFld2 := by
  intro K Y B l N hl hK hav
  have := hav.fin
  have pB : 0 < ∏ r ∈ B.filter Nat.Prime, r :=
    Finset.prod_pos fun r hr => (Finset.mem_filter.1 hr).2.pos
  obtain ⟨d, δ, dp, hdB, h7, hδ, -, t1, -⟩ := imagStep (tw_start (Y := Y) hK) _ pB
  obtain ⟨m₀, α, mp, hml, hα, hαo, t2, r2⟩ := realStep t1 (8 * l) (by have := hl.two_le; omega)
  have dk := dec_adj hl hml hα
  have hk2 : Module.finrank ℚ (IntermediateField.adjoin ℚ {α}) = 2 := by
    have hb : α ∉ (⊥ : Fld) := fun h => hαo ((bot_le : (⊥ : Fld) ≤ Y ⊔ Kd K δ) h)
    have := finrank_Kd_eq_two_mul (L := ⊥) (.inl rfl) mp (by rw [hα]; simp) hb
    rwa [Kd, sup_bot_eq, IntermediateField.finrank_bot, mul_one] at this
  obtain ⟨L, k₁, t3, le3, r3, hk₁, rk₁, dk₁⟩ :=
    tower2 hl N _ _ t2 (adjoin_sqrt_le_kp mp.pos hα (mem_Kd' (k := Kd K δ))) dk
  have hk1 : FiniteDimensional ℚ (Kd K δ) := t1.fd.1.fd
  have p1 : 0 < Module.finrank ℚ (Kd K δ) := Module.finrank_pos
  have hδL : δ ∈ L := le3 (le_quadraticCompositum (mem_Kd' (k := K)))
  have hαL : α ∈ L := le3 mem_Kd'
  refine ⟨L, IntermediateField.adjoin ℚ {δ}, IntermediateField.adjoin ℚ {α}, k₁,
    ⟨t3.fd, t3.chain, t3.disj⟩, t3.gal,
    ⟨⟨d, δ, dp.pos, hδ, rfl⟩, IntermediateField.adjoin_simple_le_iff.2 hδL, t3.fd.2.2,
      d, δ, h7, IntermediateField.mem_adjoin_simple_self ℚ δ, hδ⟩, ?_, ?_,
    adjoin_sqrt_le_kp mp.pos hα hαL, hk2, dk, hk₁, ?_, dk₁⟩
  · have e := finrank_eq_two_mul_finrank_kp L t3.fd
    rw [r2] at r3
    have := Nat.lt_two_pow_self (n := N)
    have : 2 ^ N * 2 ≤ 2 ^ N * (2 * Module.finrank ℚ (Kd K δ)) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  · intro P hP hB
    simp only [Off, not_forall, not_not] at hB
    obtain ⟨p, hpB, pp, hpP⟩ := hB
    have hδ' : δ ^ 2 = (((-d : ℤ)) : Qb) := by rw [hδ]; push_cast; ring
    have hpd : (p : ℤ) ∣ 1 - (-d : ℤ) := by
      have : p ∣ ∏ r ∈ B.filter Nat.Prime, r :=
        Finset.dvd_prod_of_mem (fun r => r) (Finset.mem_filter.2 ⟨hpB, pp⟩)
      have := (Int.natCast_dvd_natCast.2 this).trans hdB
      simpa [sub_neg_eq_add] using this
    exact decomposition_le_gal_adjoin_sqrt (-d : ℤ) pp hpP (by omega) hpd hδ'
  · rw [hk2] at rk₁
    have := Nat.lt_two_pow_self (n := N)
    omega

end NormFunctor.SplitPreliminaryField
end
end
section

namespace NormFunctor.C

theorem preFld2M : NormFunctor.C.PreFld2 := NormFunctor.SplitPreliminaryField.preFld2

end NormFunctor.C
end
