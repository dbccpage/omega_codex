import Gln.Reciprocity.RegularWeight.Families.LocalDatum.PlaceProperties
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.UnramifiedPowers
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.Restriction
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.ResidueDegrees
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.BlockCompoundMatrix
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.WeightZero
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.CrystallineCharacterSlope
import Gln.Reciprocity.RegularWeight.Families.WeightChange.PointEntries
import Gln.Reciprocity.RegularWeight.Families.WeightChange.WeightCombinatorics
section

open PadicHodge
open scoped Matrix Classical

noncomputable section
namespace ChangeOfWeight
namespace FrobeniusCharacterBlock
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}

theorem chrB_of_le_of_isOpen {H H' : Subgroup (Γ p)} {ψ : Γ p → (Qp p)ˣ} {b : Qp p} {e : Γ p → ℤ} (h : SemistableCompatibility.IsIntegralCrystallineCharacter H ψ b e)
    (hle : H' ≤ H) (hH' : IsOpen (H' : Set (Γ p))) : SemistableCompatibility.IsIntegralCrystallineCharacter H' ψ b e :=
  ⟨PeriodModule.CrystallineDataRestriction.crys_res h.1 hle hH', fun g hg => h.2.1 g (hle hg), h.2.2.1, h.2.2.2.1,
    fun H'' h'' => h.2.2.2.2 H'' (h''.trans hle)⟩

theorem eta_ex (hL : PeriodModule.CrystallineCharacterLaws p) {S : SemistableCompatibility.WeightChangeStepData p n₀ m} {H H' : Subgroup (Γ p)} {C : Fin n₀ → LRep p m} {c : ℕ}
    (ok : S.Ok H C c) (hle : H' ≤ H) (hH' : IsOpen (H' : Set (Γ p))) {f : ℕ} (hf : PeriodModule.RDx H' f) {E : PadicCoeffField p}
    (hη : ∀ i ≤ n₀ * m, ∀ g ∈ H, (S.η i g : Qp p) ∈ E) (hθ : ∀ a, ∀ g ∈ H, (S.θ a g : Qp p) ∈ E) (k : ℕ) :
    ∃ η₀ : ℕ → Γ p → (OE E)ˣ, (∀ i ≤ n₀ * m, ∀ h ∈ H', (((η₀ i h : (OE E)ˣ) : OE E) : Qp p) = S.eta k i h) ∧
      (∀ i, n₀ * m < i → η₀ i = 1) ∧
      ∀ i ≤ n₀ * m, Classicality.IsCrystallineCharacter H' f (η₀ i) (∏ l : Fin (n₀ * m), if l.val < i then S.twistedFrobeniusEigenvalue k l ^ f else 1)
        (S.shiftedStepWeight k i) := by
  have hη' : ∀ i, i ≤ n₀ * m → ∃ ψE : Γ p → (OE E)ˣ,
      Classicality.IsCrystallineCharacter H' f ψE ((∏ l : Fin (n₀ * m), if l.val < i then S.β l else 1) ^ f) (S.ew i) ∧
        ∀ h ∈ H', (((ψE h : (OE E)ˣ) : OE E) : Qp p) = S.η i h :=
    fun i hi => PeriodModule.CrystallineCharacterValues.exists_integral_crystalline_character hH' hf (chrB_of_le_of_isOpen (ok.et i hi) hle hH') fun g hg => hη i hi g (hle hg)
  have hθ' : ∀ a, ∃ ψE : Γ p → (OE E)ˣ, Classicality.IsCrystallineCharacter H' f ψE (S.bθ a ^ f) (S.dθ a) ∧
      ∀ h ∈ H', (((ψE h : (OE E)ˣ) : OE E) : Qp p) = S.θ a h :=
    fun a => PeriodModule.CrystallineCharacterValues.exists_integral_crystalline_character hH' hf (chrB_of_le_of_isOpen (ok.th a).1 hle hH') fun g hg => hθ a g (hle hg)
  choose ηE hηE using hη'
  choose θE hθE using hθ'
  refine ⟨fun i => if hi : i ≤ n₀ * m then ηE i hi * ∏ a, θE a ^ ((k * S.cnt i a : ℕ) : ℤ) else 1, ?_, ?_, ?_⟩
  · intro i hi h hh
    simp only [dif_pos hi]
    show PeriodModule.UnitValueMap.unitValue _ = _
    rw [Pi.mul_apply, PeriodModule.UnitValueMap.unitValue_mul, PeriodModule.UnitValueMap.uval_prod_zpow]
    simp only [PeriodModule.UnitValueMap.unitValue, (hηE i hi).2 h hh, (hθE _).2 h hh, SemistableCompatibility.WeightChangeStepData.eta, Units.val_mul, Units.coe_prod,
      zpow_natCast, Units.val_pow_eq_pow_val]
  · intro i hi
    funext g
    simp [dif_neg (by omega : ¬ i ≤ n₀ * m)]
  · intro i hi
    simp only [dif_pos hi]
    rw [frob_eq, ← ew_add_sum_eq_ewt]
    exact crys_prod hL Finset.univ (hηE i hi).1 (fun a _ => (hθE a).1) _

end FrobeniusCharacterBlock
end ChangeOfWeight
end
end
section

open PadicHodge
open scoped Matrix Classical

noncomputable section
namespace ChangeOfWeight
namespace FrobeniusCharacterBlock
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}

theorem cmp_datumOf {E : PadicCoeffField p} (σ : Sg E) : PeriodModule.Cmp (SemistableCompatibility.dOf σ) σ :=
  Classical.epsilon_spec (PeriodModule.DiagonalExactPeriod.cmp_ex σ)

theorem mem_cmp {E : PadicCoeffField p} {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) (hB : PeriodModule.Big H E) {δ δ' : Γ p}
    {σ : Sg E} (h : PeriodModule.Cmp δ σ) (h' : PeriodModule.Cmp δ' σ) : δ⁻¹ * δ' ∈ H := by
  refine PeriodModule.ResidueDegreeRestriction.inv_mul_mem_of_sameEmbedding₂ hH fun a ha => ?_
  have e1 := h ⟨δ' a, hB a ha δ'⟩
  have e2 := h' ⟨δ' a, hB a ha δ'⟩
  have e3 : δ⁻¹ (δ' a) = a := by
    have : δ'⁻¹ (δ' a) = a := by rw [← AlgEquiv.mul_apply, inv_mul_cancel]; rfl
    exact e1.symm.trans (e2.trans this)
  rw [← e3, ← AlgEquiv.mul_apply δ, mul_inv_cancel, e3]
  rfl

theorem fld_all {S : SemistableCompatibility.WeightChangeStepData p n₀ m} {H : Subgroup (Γ p)} {C : Fin n₀ → LRep p m} {c : ℕ} (ok : S.Ok H C c)
    (k : ℕ) (E E₀ : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E₀] :
    ∃ E' : PadicCoeffField p, FiniteDimensional ℚ_[p] E' ∧ E ≤ E' ∧ E₀ ≤ E' ∧
      (∀ g ∈ H, ∀ s t, (S.pt C k g).val s t ∈ E') ∧ (∀ i ≤ n₀ * m, ∀ g ∈ H, (S.η i g : Qp p) ∈ E') ∧
      ∀ a, ∀ g ∈ H, (S.θ a g : Qp p) ∈ E' := by
  obtain ⟨Ep, hEp, hv⟩ := pt_fld (hyp_of ok) ok.op k
  have hη : ∀ i : Fin (n₀ * m + 1), ∃ F : PadicCoeffField p, FiniteDimensional ℚ_[p] F ∧ ∀ g ∈ H, (S.η i g : Qp p) ∈ F :=
    fun i => PeriodModule.CrystallineCharacterValues.fin_vals (ok.et i (Nat.lt_succ_iff.1 i.2)).1.1
  have hθ : ∀ a, ∃ F : PadicCoeffField p, FiniteDimensional ℚ_[p] F ∧ ∀ g ∈ H, (S.θ a g : Qp p) ∈ F :=
    fun a => PeriodModule.CrystallineCharacterValues.fin_vals (ok.th a).1.1.1
  choose Fη hFη hvη using hη
  choose Fθ hFθ hvθ using hθ
  have : ∀ i, FiniteDimensional ℚ_[p] (Fη i) := hFη
  have : ∀ a, FiniteDimensional ℚ_[p] (Fθ a) := hFθ
  have : FiniteDimensional ℚ_[p] Ep := hEp
  let E' : PadicCoeffField p := E ⊔ E₀ ⊔ Ep ⊔ (⨆ i, Fη i) ⊔ ⨆ a, Fθ a
  have hE : E ≤ E' := le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left le_sup_left))
  have hE0 : E₀ ≤ E' := le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left le_sup_right))
  have hEp' : Ep ≤ E' := le_sup_of_le_left (le_sup_of_le_left le_sup_right)
  have hη' : ∀ i, Fη i ≤ E' := fun i => le_sup_of_le_left (le_sup_of_le_right (le_iSup Fη i))
  have hθ' : ∀ a, Fθ a ≤ E' := fun a => le_sup_of_le_right (le_iSup Fθ a)
  exact ⟨E', inferInstance, hE, hE0, fun g hg s t => hEp' (hv g hg s t),
    fun i hi g hg => hη' ⟨i, Nat.lt_succ_of_le hi⟩ (hvη _ g hg), fun a g hg => hθ' a (hvθ a g hg)⟩

end FrobeniusCharacterBlock
end ChangeOfWeight
end
end
section

open PadicHodge
open scoped Matrix Classical

noncomputable section
namespace ChangeOfWeight

theorem baseOfHolds (p : ℕ) [Fact p.Prime] : ChangeOfWeight.T.BaseOf p := by
  intro n₀ mC c k R Em Tp _ Pd E _ Hv Cv St Sv lam y u hk hPd hSt hpt hβ haU hB v
  obtain ⟨ok, hle⟩ := hSt v
  have hH : IsOpen (Hv v : Set (Γ p)) := ok.op
  have hH' : IsOpen (Pd.H v : Set (Γ p)) := (hPd.emb v).op
  have hf : PeriodModule.RDx (Pd.H v) (Pd.f v) := (hPd.emb v).rd
  have hy := FrobeniusCharacterBlock.hyp_of ok
  obtain ⟨E₀, hE₀, hbase⟩ := ok.base
  obtain ⟨E', hE', hEE, hE0, hvpt, hvη, hvθ⟩ := FrobeniusCharacterBlock.fld_all ok k E E₀
  have hI : FrobeniusCharacterBlock.HasIntegralEntries (Hv v) E' ((St v).pt (Cv v) k) := FrobeniusCharacterBlock.hasIntegralEntries_pt hy k hvpt
  obtain ⟨η₀, hηv, hη1, hηc⟩ := FrobeniusCharacterBlock.eta_ex (PeriodModule.chrLw p) ok hle hH' hf hvη hvθ k
  obtain ⟨β, hβv⟩ := hβ v
  have big : PeriodModule.Big (Pd.H v) E' := fun a ha γ => hEE (hPd.big v a ha γ)
  refine ⟨E', hE', (St v).g, fun σ => (St v).IsB (SemistableCompatibility.dOf σ), fun i σ => (St v).kB i (SemistableCompatibility.dOf σ),
    fun δ => ¬ (St v).IsB δ, (St v).lo, (St v).hi, FrobeniusCharacterBlock.integralFormGL (Hv v) E' ((St v).pt (Cv v) k) hI, η₀, (St v).wt k,
    fun i => if i ≤ n₀ * mC then (St v).shiftedStepWeight k i else 0, β, big, fun δ hδ => hEE (hPd.mem v δ hδ),
    FrobeniusCharacterBlock.rp_integralFormGL hH hH' hle hI (FrobeniusCharacterBlock.pt_cont hy k) (FrobeniusCharacterBlock.pt_one hy k) (FrobeniusCharacterBlock.pt_mul hy k), ?_, ?_, ?_, ?_, ?_,
    fun δ hδ => (hB v δ).2 hδ⟩
  · exact hbase k hk (Pd.H v) hle hH' E' _ η₀ hE0 big (fun h hh => FrobeniusCharacterBlock.toL_integralFormGL hI (hle hh))
      (fun i hi h hh => hηv i hi h hh) hη1
      (fun h hh a b => by
        have := FrobeniusCharacterBlock.integralFormGL_dvd hI (hle hh) (k := 1) (fun s t => by rw [pow_one]; exact (hpt v h hh).1 s t) a b
        rwa [pow_one] at this)
      (fun h hh => (hpt v h hh).2)
  · intro i h1 h2
    simp only [if_pos h2]
    rw [haU v i h1 h2]
    exact hηc i h2
  · intro i δ h1 h2 hA
    simp only [if_pos h2, SemistableCompatibility.WeightChangeStepData.shiftedStepWeight]
    rw [Finset.sum_eq_zero fun a _ => by rw [(ok.th a).2 δ hA, mul_zero]]
    simpa using ok.pole i δ h1 h2 hA
  · intro h hh
    rw [FrobeniusCharacterBlock.integralFormGL_map hI (hle hh)]
    exact hβv h hh
  · intro δ σ hc
    have hm := hle (FrobeniusCharacterBlock.mem_cmp hH' big hc (FrobeniusCharacterBlock.cmp_datumOf σ))
    have a1 := (ok.inv δ _ hm).1
    rw [mul_inv_cancel_left] at a1
    exact a1.trans (hB v δ).1

end ChangeOfWeight

end
end
section

open PadicHodge
open scoped Classical

namespace ChangeOfWeight
namespace ProductProximityBound
variable {p : ℕ} [Fact p.Prime]

theorem prod_near {ι : Type} (s : Finset ι) (f : ι → Qp p) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1)
    (h : ∀ i ∈ s, ‖f i - 1‖ ≤ r) : ‖∏ i ∈ s, f i - 1‖ ≤ r := by
  refine Finset.prod_induction f (fun z => ‖z - 1‖ ≤ r) (fun a b ha hb => ?_) (by simpa using hr0) h
  have e : a * b - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) := by ring
  have hm : ‖(a - 1) * (b - 1)‖ ≤ r := by
    rw [norm_mul]
    nlinarith [norm_nonneg (a - 1), norm_nonneg (b - 1)]
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
    ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hm ha)) hb)

theorem four_eq {d : ℕ} (hd : 2 ≤ d) : ∃ c : ℕ, ‖(4 * (p : Qp p) ^ c)‖ = ‖(p : Qp p)‖ ^ d := by
  rcases eq_or_ne p 2 with rfl | hp
  · refine ⟨d - 2, ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
    have e : (4 : Qp 2) * ((2 : ℕ) : Qp 2) ^ (2 + k - 2) = ((2 : ℕ) : Qp 2) ^ (2 + k) := by
      rw [show 2 + k - 2 = k by omega, pow_add]; norm_num
    rw [e, norm_pow]
  · refine ⟨d, ?_⟩
    have hn : ‖(2 : ℚ_[p])‖ = 1 := by
      have h := Padic.norm_natCast_eq_one_iff (p := p) (n := 2) |>.mpr
        ((Nat.coprime_primes (Fact.out : p.Prime) Nat.prime_two).mpr hp)
      simpa using h
    have e : (2 : Qp p) = algebraMap ℚ_[p] (Qp p) 2 := (map_ofNat _ 2).symm
    have h2 : ‖(2 : Qp p)‖ = 1 := by rw [e, PadicAlgCl.norm_extends, hn]
    rw [norm_mul, norm_pow, show (4 : Qp p) = 2 ^ 2 by norm_num, norm_pow, h2]
    simp

theorem kap_place {n₀ m : ℕ} {S : SemistableCompatibility.WeightChangeStepData p n₀ m} {Hv H : Subgroup (Γ p)} {C : Fin n₀ → LRep p m} {c : ℕ}
    {E : PadicCoeffField p} {d f : ℕ} {T : Finset (Γ p)} {π : Γ p → Qp p}
    (hS : S.Ok Hv C c) (hle : H ≤ Hv) (hR : PeriodModule.StepCongruentAtDepth S C H E d) (hd : 2 ≤ d) (hT : Classicality.EmbeddingRepresentatives H f T π)
    (x : Qp p) (hx : ‖x‖ = 1) (hfix : ∀ h ∈ H, h x = x) (a : Fin n₀) :
    ‖∏ δ ∈ T, (δ x) ^ S.dθ a δ - 1‖ ≤ ‖(p : Qp p)‖ ^ d := by
  obtain ⟨c', hc'⟩ := four_eq (p := p) hd
  rw [← hc']
  refine PeriodModule.crystallineCharacterUnitCongruence_holds p c' H (S.θ a) (S.bθ a) (S.dθ a) hT.op (FrobeniusCharacterBlock.chrB_of_le_of_isOpen (hS.th a).1 hle hT.op) ?_
    H T le_rfl hT.op hT.rep x hx hfix
  intro h hh
  rw [hc']
  exact (hR.th a h hh).2

theorem dir_eq {n₀ mC : ℕ} {R Em Tp : Type} [CommRing R] (Pd : ChangeOfWeight.PlacesOverPData p (n₀ * mC) R Em Tp) {E : PadicCoeffField p}
    [FiniteDimensional ℚ_[p] E] {d : ℕ} {S : Pd.V → SemistableCompatibility.WeightChangeStepData p n₀ mC} {C : Pd.V → Fin n₀ → LRep p mC}
    (hOk : Pd.Ok E) (hd : 1 ≤ d) (hS : PeriodModule.IsStepFamilyAtPlaces Pd E d S C) {ν₀ ν₁ : Em → Fin (n₀ * mC) → ℤ}
    (h0 : PeriodModule.HasHodgeTateWeightsOfStep Pd S 0 ν₀) (h1 : PeriodModule.HasHodgeTateWeightsOfStep Pd S 1 ν₁) (v : Pd.V) (δ : Γ p) (j : Fin (n₀ * mC)) :
    ν₁ (Pd.em v δ) j.rev - ν₀ (Pd.em v δ) j.rev = (S v).dθ ((S v).blk j) δ := by
  obtain ⟨⟨Hv, c', hle, hSo⟩, hR, -⟩ := hS v
  obtain ⟨θ, ρe, ηe, hIn⟩ := PeriodModule.inAEx p E n₀ mC (S v) (C v) Hv (Pd.H v) c' (Pd.f v) d hSo hle hR hd
    (hOk.big v) (hOk.emb v).rd
  have hW := PeriodModule.wtEx p E n₀ mC (S v) (C v) Hv (Pd.H v) c' (Pd.f v) d θ ρe ηe hSo hle (hOk.emb v).op (hOk.big v) hIn
  exact PeriodModule.HodgeWeightNormBound.dirL hSo hW.1 (h0 v δ).1 (h1 v δ).1 (h0 v δ).2 (h1 v δ).2
    (dl := fun b => ν₁ (Pd.em v δ) b - ν₀ (Pd.em v δ) b) (fun b => by ring)
    (fun hδ => by funext b; simp [PeriodModule.hasHodgeTateWeightsOfStep_off p Pd hS h0 h1 v δ hδ]) j

end ProductProximityBound
end ChangeOfWeight
end
