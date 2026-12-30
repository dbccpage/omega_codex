import Gln.Reciprocity.RegularWeight.Families.WeightChange.WeightCombinatorics
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.ResidueDegrees
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.CrystallineCharacters
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.CoboundaryLattice
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.UnramifiedPowers
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.UnramifiedCharacter
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.BasePoint
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.DeRhamRestriction
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.CentralCharacters
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.KernelsAndMinors
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.BlockCompoundMatrix
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
namespace StepPointIntegralEntries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n₀ mC : ℕ}
open LocalRepContinuity

theorem blockIndex_finProdFinEquiv (x : Fin n₀) (j : Fin mC) : blockIndex₃ n₀ mC (finProdFinEquiv (x, j)) = x := by
  simp [blockIndex₃]

theorem pt_k (S : SemistableCompatibility.WeightChangeStepData p n₀ mC) (C : Fin n₀ → LRep p mC) (k : ℕ) (h : Γ p) (s t : Fin (n₀ * mC)) :
    (S.pt C k h).val s t = ((S.θ (blockIndex₃ n₀ mC s) h : (Qp p)ˣ) : Qp p) ^ k * (S.pt C 0 h).val s t := by
  obtain ⟨⟨x, j⟩, rfl⟩ := finProdFinEquiv.surjective s
  obtain ⟨⟨y, j'⟩, rfl⟩ := finProdFinEquiv.surjective t
  rw [blockIndex_finProdFinEquiv, SemistableCompatibility.WeightChangeStepData.pt, SemistableCompatibility.WeightChangeStepData.pt, EichlerShimuraIwahori.CharacterTupleApply.sumCharTensor_apply₂, EichlerShimuraIwahori.CharacterTupleApply.sumCharTensor_apply₂]
  split_ifs
  · simp only [SemistableCompatibility.WeightChangeStepData.chi, Units.val_mul, Units.val_pow_eq_pow_val, pow_zero, mul_one]; ring
  · simp

theorem pt_blk (S : SemistableCompatibility.WeightChangeStepData p n₀ mC) (C : Fin n₀ → LRep p mC) (h : Γ p) (s t : Fin (n₀ * mC))
    (hs : (S.pt C 0 h).val s t ≠ 0) : blockIndex₃ n₀ mC s = blockIndex₃ n₀ mC t := by
  obtain ⟨⟨x, j⟩, rfl⟩ := finProdFinEquiv.surjective s
  obtain ⟨⟨y, j'⟩, rfl⟩ := finProdFinEquiv.surjective t
  rw [SemistableCompatibility.WeightChangeStepData.pt, EichlerShimuraIwahori.CharacterTupleApply.sumCharTensor_apply₂] at hs
  rw [blockIndex_finProdFinEquiv, blockIndex_finProdFinEquiv]
  by_contra hn
  exact hs (if_neg hn)

theorem p_le : ‖(p : Qp p)‖ ≤ 1 := PrincipalUnitRoots.norm_p_lt_one₃.le

theorem nrm_le {x y : Qp p} {d : ℕ} (h : ‖x - y‖ ≤ ‖(p : Qp p)‖ ^ d) (hy : ‖y‖ ≤ 1) : ‖x‖ ≤ 1 := by
  have e : x = (x - y) + y := by ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (h.trans (pow_le_one₀ (norm_nonneg _) p_le)) hy)

theorem one_nrm {n : ℕ} (s t : Fin n) : ‖(1 : Matrix (Fin n) (Fin n) (Qp p)) s t‖ ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem pt_close {E : PadicCoeffField p} (S : SemistableCompatibility.WeightChangeStepData p n₀ mC) (C : Fin n₀ → LRep p mC) {H : Subgroup (Γ p)} {d : ℕ}
    (hR : StepCongruentAtDepth S C H E d) (k : ℕ) (hk : k ≤ 1) :
    ∀ h ∈ H, ∀ s t, (S.pt C k h).val s t ∈ E ∧ ‖((S.pt C k h).val - 1) s t‖ ≤ ‖(p : Qp p)‖ ^ d := by
  intro h hh s t
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
  · exact hR.pt h hh s t
  · obtain ⟨h1, h2⟩ := hR.pt h hh s t
    obtain ⟨t1, t2⟩ := hR.th (blockIndex₃ n₀ mC s) h hh
    rw [Matrix.sub_apply] at h2 ⊢
    rw [pt_k S C 1 h s t, pow_one]
    refine ⟨mul_mem t1 h1, ?_⟩
    set θ := ((S.θ (blockIndex₃ n₀ mC s) h : (Qp p)ˣ) : Qp p)
    set x := (S.pt C 0 h).val s t
    have e : θ * x - (1 : Matrix (Fin (n₀ * mC)) (Fin (n₀ * mC)) (Qp p)) s t =
        θ * (x - (1 : Matrix (Fin (n₀ * mC)) (Fin (n₀ * mC)) (Qp p)) s t) +
          (θ - 1) * (1 : Matrix (Fin (n₀ * mC)) (Fin (n₀ * mC)) (Qp p)) s t := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (nrm_le t2 (by simp)) |>.trans h2
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (one_nrm s t) |>.trans t2

theorem pt_int {E : PadicCoeffField p} (S : SemistableCompatibility.WeightChangeStepData p n₀ mC) (C : Fin n₀ → LRep p mC) {H : Subgroup (Γ p)} {d : ℕ}
    (hR : StepCongruentAtDepth S C H E d) (k : ℕ) (hk : k ≤ 1) : HasIntegralEntriesOn E H (S.pt C k) := fun h hh s t =>
  ⟨(pt_close S C hR k hk h hh s t).1, nrm_le (by rw [← Matrix.sub_apply]; exact (pt_close S C hR k hk h hh s t).2)
    (one_nrm s t)⟩

theorem isContinuousCharacter_one {E : PadicCoeffField p} {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) : ChR H (1 : Γ p → (OE E)ˣ) where
  op := hH
  one := by simp
  mul a _ b _ := by simp
  cts _ := ⟨⊤, isOpen_univ, fun g _ _ i j => by simp⟩

end
end StepPointIntegralEntries
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
noncomputable section
open LocalRepContinuity StepPointIntegralEntries

theorem inAEx (p : ℕ) [Fact p.Prime] : IntegralFormsExist p := by
  intro E _ n₀ mC S C Hv H c f d hOk hle hR hd hB hf
  have hop : IsOpen (H : Set (Γ p)) := hR.op
  have hr : ∀ k ≤ 1, IsRepL H (S.pt C k) := fun k hk => (hOk.adm k hk H hle hop f hf).1.1
  have hθ : ∀ b, ∃ ψE : Γ p → (OE E)ˣ, Classicality.IsCrystallineCharacter H f ψE (S.bθ b ^ f) (S.dθ b) ∧
      ∀ h ∈ H, (((ψE h : (OE E)ˣ) : OE E) : Qp p) = S.θ b h := fun b =>
    CrystallineCharacterValues.exists_integral_crystalline_character hop hf (EichlerShimuraIwahori.CrystallineCharacterProducts.crystallineChar_restrict_openSubgroup (hOk.th b).1 hle hop) fun g hg => (hR.th b g hg).1
  choose θE hθE using hθ
  have hη : ∀ i, i ≤ n₀ * mC → ∃ ψE : Γ p → (OE E)ˣ,
      Classicality.IsCrystallineCharacter H f ψE ((∏ l : Fin (n₀ * mC), if l.val < i then S.β l else 1) ^ f) (S.ew i) ∧
      ∀ h ∈ H, (((ψE h : (OE E)ˣ) : OE E) : Qp p) = S.η i h := fun i hi =>
    CrystallineCharacterValues.exists_integral_crystalline_character hop hf (EichlerShimuraIwahori.CrystallineCharacterProducts.crystallineChar_restrict_openSubgroup (hOk.et i hi) hle hop) fun g hg => (hR.et i hi g hg).1
  choose! ηE hηE using hη
  let η0 : ℕ → Γ p → (OE E)ˣ := fun i => if i ≤ n₀ * mC then ηE i else 1
  let η1 : ℕ → Γ p → (OE E)ˣ := fun i => if i ≤ n₀ * mC then (fun h => ηE i h * ∏ a, θE a h ^ S.cnt i a) else 1
  let ηe : Fin 2 → ℕ → Γ p → (OE E)ˣ := ![η0, η1]
  let ρe : Fin 2 → Γ p → GL (Fin (n₀ * mC)) (OE E) := fun e =>
    glOf E H (S.pt C e.val) (pt_int S C hR e.val (Nat.le_of_lt_succ e.isLt)) (hr e.val (Nat.le_of_lt_succ e.isLt)).2.1
  have hval : ∀ e : Fin 2, ∀ h ∈ H, toL (ρe e) h = S.pt C e.val h := fun e h hh => coe_integralRep_eq _ _ hh
  have h0 : ∀ i, i ≤ n₀ * mC → ηe 0 i = ηE i := fun i hi => by simp [ηe, η0, hi]
  have hone : ∀ e : Fin 2, ∀ i, n₀ * mC < i → ηe e i = 1 := by
    intro e i hi; fin_cases e <;> simp [ηe, η0, η1, not_le.2 hi]
  have hev : ∀ e : Fin 2, ∀ i, ∀ h ∈ H, (((ηe e i h : (OE E)ˣ) : OE E) : Qp p) =
      if i ≤ n₀ * mC then ((S.eta e.val i h : (Qp p)ˣ) : Qp p) else 1 := by
    intro e i h hh
    by_cases hi : i ≤ n₀ * mC
    · rw [if_pos hi]
      fin_cases e
      · simp [ηe, η0, hi, (hηE i hi).2 h hh, SemistableCompatibility.WeightChangeStepData.eta]
      · simp [ηe, η1, hi, (hηE i hi).2 h hh, SemistableCompatibility.WeightChangeStepData.eta, fun b => (hθE b).2 h hh]
    · rw [if_neg hi, hone e i (not_le.1 hi)]; simp
  have hdv : ∀ e : Fin 2, ∀ h ∈ H, ∀ a b, (p : OE E) ∣ ((ρe e h).val - 1) a b := by
    intro e h hh a b
    have hx := prime_pow_dvd_of_norm_le (E := E) (d := 1) (x := ((ρe e h).val - 1) a b) ?_
    · simpa using hx
    rw [glOf_val _ _ hh, coe_sub_one, pow_one]
    exact (pt_close S C hR e.val (Nat.le_of_lt_succ e.isLt) h hh a b).2.trans
      (by simpa using pow_le_pow_of_le_one (norm_nonneg _) p_le hd)
  refine ⟨θE, ρe, ηe, ⟨fun b => ⟨(hθE b).1, fun h hh => ⟨(hθE b).2 h hh, prime_pow_dvd_of_norm_le ?_⟩⟩, isContinuousRep_integralRep (hr (0 : Fin 2).val (Nat.le_of_lt_succ (0 : Fin 2).isLt))
      (pt_int S C hR (0 : Fin 2).val (Nat.le_of_lt_succ (0 : Fin 2).isLt)), hval,
    fun h s t hs => pt_blk S C h s t hs, fun k h s t => pt_k S C k h s t, fun i => ⟨?_, fun e => hev e i⟩,
    fun i hi => ?_, fun e => ?_⟩⟩
  · have ht := (hR.th b h hh).2
    rw [← (hθE b).2 h hh] at ht
    simpa using ht
  · by_cases hi : i ≤ n₀ * mC
    · rw [h0 i hi]; exact (hηE i hi).1.1
    · rw [hone 0 i (not_le.1 hi)]; exact isContinuousCharacter_one hop
  · rw [h0 i hi]; exact (hηE i hi).1
  · exact hR.base e.val (Nat.le_of_lt_succ e.isLt) (ρe e) (ηe e) hB (hval e)
      (fun i hi h hh => by rw [hev e i h hh, if_pos hi]) (hone e) (hdv e)

end
end PeriodModule
end
section

open PadicHodge
open scoped Matrix

namespace PeriodModule
namespace EigenvalueNormVanishing
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

theorem van (N : ℕ) (y : BmaxPlusWithCoefficients p (OE E)) (hφ : BreuilKisin.fB (p := p) (OE E) y = (p : BmaxPlusWithCoefficients p (OE E)) ^ N * y)
    (hd : ∀ σ : Sg E, G.xiBdRPlus p ^ (N + 1) ∣ G.piD σ (io (integers_isCoefficientRing E) y)) : y = 0 := by
  have hA : Coef p (OE E) := integers_isCoefficientRing E
  have h1 : xiD p (OE E) ^ (N + 1) ∣ io (integers_isCoefficientRing E) y :=
    EmbeddingwiseDivisibility.xi_pow_dvd_of_idempotent_mul _ _ fun σ => EmbeddingwiseDivisibility.xiD_pow_dvd_eS_mul_of_dvd σ _ _ (hd σ)
  obtain ⟨z, hz, hz2⟩ := EmbeddingwiseDivisibility.exists_eq_t_pow_mul_of_frobenius_eigen (integers_isCoefficientRing E) N N y le_rfl hφ ((pow_dvd_pow _ (Nat.le_succ N)).trans h1)
  rw [Nat.sub_self] at hz2
  obtain ⟨u, hu⟩ := associated_io_tB_xiD (integers_isCoefficientRing E)
  have e : io (integers_isCoefficientRing E) y * ↑u ^ N = xiD p (OE E) ^ N * io (integers_isCoefficientRing E) z := by
    rw [hz, map_mul, map_pow, ← hu]; ring
  have h2 : xiD p (OE E) ^ 1 ∣ io (integers_isCoefficientRing E) z :=
    EmbeddingwiseDivisibility.xi_dvd_cancel (integers_isCoefficientRing E) N 1 (e ▸ dvd_mul_of_dvd_left h1 _)
  obtain ⟨a, c, hac⟩ := (PadicHodge.fs (OE E) (integers_isCoefficientRing E)).fs2 0 z hz2 (by rw [pow_zero]; exact one_dvd _)
  rw [pow_zero, one_mul] at hac
  have hac' : (p : BmaxPlusWithCoefficients p (OE E)) ^ c * z = BreuilKisin.aB (OE E) a := hac
  let σ : Sg E := E.val
  have hσ : Cmp (1 : Γ p) σ := fun a => rfl
  have h3 : G.xiBdRPlus p ∣ G.piD σ (io (integers_isCoefficientRing E) (BreuilKisin.aB (OE E) a)) := by
    rw [← hac', map_mul, map_mul]
    refine Dvd.dvd.mul_left ?_ _
    have := map_dvd (G.piD σ) h2
    rwa [pow_one, G.deRhamProj_xi] at this
  rw [PeriodCoordinateOrder.pi_aB σ 1 hσ] at h3
  have ha : a = 0 := by
    by_contra hne
    have hne' : (1 : Γ p)⁻¹ (a : Qp p) ≠ 0 := fun h => hne (Subtype.ext (by simpa using h))
    exact G.prime_xB.not_isUnit (isUnit_of_dvd_unit h3 ((IsUnit.mk0 _ hne').map (G.fD p)))
  have hz0 : z = 0 := by
    rw [ha, map_zero] at hac'
    exact ((EmbeddingwiseDivisibility.p_unit (p := p) (A := OE E)).pow c).mul_left_cancel (hac'.trans (mul_zero _).symm)
  rw [hz, hz0, mul_zero]

theorem zpow_sum' {ι : Type} (T : Finset ι) (c : ℝ) (hc : c ≠ 0) (e : ι → ℤ) :
    ∏ δ ∈ T, c ^ e δ = c ^ ∑ δ ∈ T, e δ := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hc]

theorem norm_beta {H : Subgroup (Γ p)} {f : ℕ} {T : Finset (Γ p)} {π : Γ p → Qp p} (hD : Classicality.EmbeddingRepresentatives H f T π)
    (e : Γ p → ℤ) (he : ∑ δ ∈ T, e δ = 0) : ‖∏ δ ∈ T, π δ ^ e δ‖ = 1 := by
  obtain ⟨δ₀, ⟨h0, -⟩, -⟩ := hD.rep 1
  have hT : T.card ≠ 0 := (Finset.card_pos.2 ⟨δ₀, h0⟩).ne'
  have hp : ‖(p : Qp p)‖ ≠ 0 := norm_ne_zero_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hc : ‖π δ₀‖ ≠ 0 := fun h => pow_ne_zero f hp (by rw [← hD.abs δ₀ h0, h, zero_pow hT])
  have hall : ∀ δ ∈ T, ‖π δ‖ = ‖π δ₀‖ := fun δ h =>
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hT).1 ((hD.abs δ h).trans (hD.abs δ₀ h0).symm)
  rw [norm_prod, Finset.prod_congr rfl fun δ h => by rw [norm_zpow, hall δ h], zpow_sum' T _ hc, he, zpow_zero]

theorem ex_z {H : Subgroup (Γ p)} {f : ℕ} {T : Finset (Γ p)} {π : Γ p → Qp p} (hB : Big H E) (hD : Classicality.EmbeddingRepresentatives H f T π)
    (hπ : ∀ δ ∈ T, π δ ∈ E) : ∃ M : ℕ, 0 < M ∧ ∀ d : Γ p → ℤ, (∀ δ δ', Classicality.SameFixedFieldEmbedding H δ δ' → d δ = d δ') →
      ∑ δ ∈ T, d δ = 0 → ∃ (g : ℕ) (z : BmaxPlusWithCoefficients p (OE E)), BreuilKisin.fB (p := p) (OE E) z = (p : BmaxPlusWithCoefficients p (OE E)) ^ g * z ∧
        ∀ δ (σ : Sg E), Cmp δ σ → 0 ≤ (g : ℤ) + M * d δ ∧ G.piD σ (io (integers_isCoefficientRing E) z) ≠ 0 ∧
          G.xiBdRPlus p ^ ((g : ℤ) + M * d δ).toNat ∣ G.piD σ (io (integers_isCoefficientRing E) z) := by
  obtain ⟨M, hM, hΘ⟩ := chrDir p E H f 0 T π hB hD hπ
  refine ⟨M, hM, fun d hd hs => ?_⟩
  obtain ⟨Θ, hc, -⟩ := hΘ d hd
  have hn := norm_beta hD (fun δ => (M : ℤ) * d δ) (by rw [← Finset.mul_sum, hs, mul_zero])
  set β := ∏ δ ∈ T, π δ ^ ((M : ℤ) * d δ) with hβ
  have hβE : β ∈ E := prod_mem fun δ h => zpow_mem (hπ δ h) _
  have hβ0 : β ≠ 0 := fun h => by rw [h, norm_zero] at hn; exact zero_ne_one hn
  obtain ⟨u, hu⟩ := UnramifiedCharacterExistence.unrEx hD.op hD.rd E (inv_mem hβE) (by rw [norm_inv, hn, inv_one])
  have h1 := (chrLw p).mul E H f _ _ _ _ _ _ hc ((chrLw p).unr E H f u _ inferInstance hD.rd hu)
  rw [mul_inv_cancel₀ hβ0, add_zero] at h1
  obtain ⟨-, hcr, hfm, hdb⟩ := h1
  let g : ℕ := ∑ δ ∈ T, ((M : ℤ) * d δ).natAbs
  have hg : ∀ δ, 0 ≤ (g : ℤ) + M * d δ := fun δ => by
    obtain ⟨δ', ⟨h0, h1⟩, -⟩ := hD.rep δ
    have : ((M : ℤ) * d δ').natAbs ≤ g :=
      Finset.single_le_sum (f := fun δ => ((M : ℤ) * d δ).natAbs) (fun _ _ => Nat.zero_le _) h0
    rw [hd δ δ' h1]; omega
  have P := perChrM (p := p) E H f g (Θ * u) 1 _ hB hD.op hD.rd hcr hfm hdb
  obtain ⟨z, hz0, hinv, hfz⟩ := P.2.2.2.2 rfl hg
  refine ⟨g, z, hfz, fun δ σ hσ => ?_⟩
  obtain ⟨a1, a2, a3⟩ := P.2.2.2.1 z hz0 hinv hfz δ σ hσ
  rw [xD_id_apply, ← coe_bmaxToDeRham_eq_iota (integers_isCoefficientRing E), PeriodDivisibilityCriterion.xiD_pow_dvd_eS_mul_iff] at a2 a3
  exact ⟨a1, fun h => a3 (h ▸ dvd_zero _), a2⟩

end
end EigenvalueNormVanishing

theorem newtonAboveHodge_holds (p : ℕ) [Fact p.Prime] : NewtonAboveHodge p := by
  intro E _ H f m g i T π ρ η k wt ew hB hD hπ _ _ hwt hew hinv _ _ hP
  obtain ⟨x, ⟨hφ, hI, -⟩, hx0⟩ := hP
  by_contra hlt
  let κ : Γ p → ℤ := fun δ => partialWeightSum (wt δ) i - ew δ
  have hS : 1 ≤ ∑ δ ∈ T, κ δ := by
    simp only [κ, Finset.sum_sub_distrib]; omega
  obtain ⟨S, hSe⟩ : ∃ S, S = ∑ δ ∈ T, κ δ := ⟨_, rfl⟩
  obtain ⟨M, hM, hz⟩ := EigenvalueNormVanishing.ex_z hB hD hπ
  obtain ⟨g', z, hzφ, hzo⟩ := hz (fun δ => S - T.card * κ δ)
    (fun δ δ' h => by simp only [κ, (hinv δ δ' h).1, (hinv δ δ' h).2])
    (by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hSe]; simp)
  apply hx0
  funext l
  have hord : ∀ δ (σ : Sg E), Cmp δ σ → G.xiBdRPlus p ^ ((g : ℤ) + κ δ).toNat ∣ G.piD σ (io (integers_isCoefficientRing E) (x l)) := by
    intro δ σ hσ
    by_cases h0 : 0 ≤ (g : ℤ) + κ δ
    · refine PeriodCoordinateOrder.pow_dvd_projection_of_hasIntegralEigenbasis hD.op hI δ σ hσ _
        (WedgeTwistInvariantVector.bdRPlusEigenbasis_wedge_twist compound_laws i ρ η δ (wt δ) (ew δ) (hwt δ).2 (hew δ)) _ (fun s => ?_) l
      have a1 := WedgeTwistInvariantVector.initialSum_le_sum_of_card_eq (wt δ) (hwt δ).1 i s.1 s.2
      simp only [κ] at h0 ⊢
      omega
    · rw [show ((g : ℤ) + κ δ).toNat = 0 by omega, pow_zero]; exact one_dvd _
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = M * T.card := ⟨_, rfl⟩
  have hy : x l ^ n * z = 0 := by
    refine EigenvalueNormVanishing.van (g * n + g') _ ?_ fun σ => ?_
    · rw [map_mul, map_pow, hφ l, hzφ]; ring
    · obtain ⟨δ, hσ⟩ := TwistedPeriodCancellation.ex_cmp σ
      obtain ⟨b1, -, b3⟩ := hzo δ σ hσ
      rw [map_mul, map_mul, map_pow, map_pow]
      refine dvd_trans ?_ (mul_dvd_mul (pow_dvd_pow_of_dvd (hord δ σ hσ) n) b3)
      rw [← pow_mul, ← pow_add]
      refine pow_dvd_pow _ ?_
      have c1 : (g : ℤ) + κ δ ≤ ((g : ℤ) + κ δ).toNat := Int.self_le_toNat _
      have c2 := mul_le_mul_of_nonneg_right c1 (Int.natCast_nonneg n)
      have c3 : (1 : ℤ) ≤ M * S := by rw [hSe]; nlinarith [show (1 : ℤ) ≤ M by exact_mod_cast hM]
      have c4 : (n : ℤ) = M * T.card := by rw [hn]; push_cast; rfl
      zify
      rw [Int.toNat_of_nonneg b1]
      have c5 : (M : ℤ) * (S - T.card * κ δ) = M * S - κ δ * n := by rw [c4]; ring
      rw [c5]
      linarith
  refine EigenvalueNormVanishing.van g _ (hφ l) fun σ => ?_
  obtain ⟨δ, hσ⟩ := TwistedPeriodCancellation.ex_cmp σ
  have e := congrArg (fun y => G.piD σ (io (integers_isCoefficientRing E) y)) hy
  simp only [map_mul, map_pow, map_zero] at e
  rw [eq_zero_of_pow_eq_zero ((mul_eq_zero.1 e).resolve_right (hzo δ σ hσ).2.1)]
  exact dvd_zero _

end PeriodModule
end
section

open PadicHodge

namespace PeriodModule
namespace EigenvalueNormalizedValue
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def xv {N : ℕ} (f : ℕ) (T : Finset (Γ p)) (π : Γ p → Qp p) (β : Fin N → Qp p) (ν : Γ p → Fin N → ℤ) (i : ℕ) : Qp p :=
  (∏ l : Fin N, if l.val < i then β l else 1) ^ f /
    (((p : Qp p) ^ f) ^ (i * (i - 1) / 2) * ∏ δ ∈ T, π δ ^ partialWeightSum (fun a : Fin N => ν δ a.rev) i)

theorem p_ne : (p : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero

theorem norm_p_lt : ‖(p : Qp p)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (Qp p)), PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one

theorem den_ne {N : ℕ} {f : ℕ} {T : Finset (Γ p)} {π : Γ p → Qp p} (hπ : ∀ δ ∈ T, π δ ≠ 0)
    (ν : Γ p → Fin N → ℤ) (i : ℕ) :
    ((p : Qp p) ^ f) ^ (i * (i - 1) / 2) * ∏ δ ∈ T, π δ ^ partialWeightSum (fun a : Fin N => ν δ a.rev) i ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ p_ne)) (Finset.prod_ne_zero_iff.2 fun δ hδ => zpow_ne_zero _ (hπ δ hδ))

theorem norm_eq_norm_zpow_sum {B ϖ : Qp p} {T : Finset (Γ p)} {e : Γ p → ℤ} {d : ℕ} (hd : 1 ≤ d) (h0 : ϖ ≠ 0)
    (h : ‖B / ∏ δ ∈ T, δ ϖ ^ e δ - 1‖ ≤ ‖(p : Qp p)‖ ^ d) : ‖B‖ = ‖ϖ‖ ^ (∑ δ ∈ T, e δ) := by
  have hr : ‖ϖ‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have hP : ‖∏ δ ∈ T, δ ϖ ^ e δ‖ = ‖ϖ‖ ^ (∑ δ ∈ T, e δ) := by
    rw [norm_prod, Finset.prod_congr rfl fun δ _ => by rw [norm_zpow, norm_gal], NormalizedEigenvalueNormBound.prod_zpow_eq _ _ hr]
  have hP0 : ‖∏ δ ∈ T, δ ϖ ^ e δ‖ ≠ 0 := by rw [hP]; exact zpow_ne_zero _ hr
  have h1 := NormalizedEigenvalueNormBound.norm_eq_one (lt_of_le_of_lt h (pow_lt_one₀ (norm_nonneg _) norm_p_lt (by omega)))
  rw [norm_div, div_eq_one_iff_eq hP0] at h1
  rw [h1, hP]

theorem xv_mem_and_ne_zero_and_norm_le_one (hIn : IntegralFormsExist p) (hPer : NewtonAboveHodge p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n₀ mC : ℕ}
    {S : SemistableCompatibility.WeightChangeStepData p n₀ mC} {C : Fin n₀ → LRep p mC} {Hv H : Subgroup (Γ p)} {c f d : ℕ} {T : Finset (Γ p)}
    {π : Γ p → Qp p} {ϖ : Qp p} {ν : Γ p → Fin (n₀ * mC) → ℤ}
    (hok : S.Ok Hv C c) (hle : H ≤ Hv) (hrdy : StepCongruentAtDepth S C H E d) (hd : 1 ≤ d) (hB : Big H E)
    (hemb : Classicality.EmbeddingRepresentatives H f T π) (hmem : ∀ δ ∈ T, π δ ∈ E) (hϖ : SemistableCompatibility.UnifOf H ϖ) (hπ : ∀ δ ∈ T, π δ = δ ϖ)
    (hanti : ∀ δ, Antitone (ν δ))
    (hms : ∀ δ, Finset.univ.val.map (fun l : Fin (n₀ * mC) => ν δ l.rev + l.val) = Finset.univ.val.map (S.wt 0 δ))
    (hsame : ∀ δ δ', Classicality.SameFixedFieldEmbedding H δ δ' → ν δ = ν δ') {i : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ n₀ * mC) :
    xv f T π S.β ν i ∈ E ∧ xv f T π S.β ν i ≠ 0 ∧ ‖xv f T π S.β ν i‖ ≤ 1 := by
  obtain ⟨θ, ρe, ηe, hA⟩ := hIn E n₀ mC S C Hv H c f d hok hle hrdy hd hB hemb.rd
  have hcr := hA.cr i hiN
  have hϖ0 : ϖ ≠ 0 := hϖ.2.1
  have hπn : ∀ δ ∈ T, ‖π δ‖ = ‖ϖ‖ := fun δ hδ => by rw [hπ δ hδ, norm_gal]
  have hπ0 : ∀ δ ∈ T, π δ ≠ 0 := fun δ hδ => norm_ne_zero_iff.1 (by rw [hπn δ hδ]; exact norm_ne_zero_iff.2 hϖ0)
  have hden := den_ne (f := f) hπ0 ν i
  have hBE := CharacterPeriodGaloisAction.frobenius_eigenvalue_mem_field (EichlerShimuraIwahori.laws_holds p) hemb.op hemb.rd.1 hcr.2.2.1
  have hB0 : (∏ l : Fin (n₀ * mC), if l.val < i then S.β l else 1) ≠ 0 := (hok.et i hiN).2.2.1
  refine ⟨?_, div_ne_zero (pow_ne_zero _ hB0) hden, ?_⟩
  · unfold xv
    exact div_mem hBE (mul_mem (pow_mem (pow_mem (natCast_mem E p) _) _)
      (prod_mem fun δ hδ => zpow_mem (hmem δ hδ) _))
  · have hBn := norm_eq_norm_zpow_sum hd hϖ0 ((hrdy.nrm f T ϖ hemb.rd hemb.rep hϖ).2 i hiN)
    obtain ⟨δ₀, ⟨hδ₀, -⟩, -⟩ := hemb.rep 1
    have hq : ‖(p : Qp p) ^ f‖ = ‖ϖ‖ ^ T.card := by rw [norm_pow, ← hemb.abs δ₀ hδ₀, hπn δ₀ hδ₀]
    have hb := hA.base 0
    have key := hPer E H f (n₀ * mC) S.g i T π (ρe 0) (ηe 0 i) (fun σ => S.kB i (SemistableCompatibility.dOf σ))
      (fun δ l => ν δ l.rev + l.val) (S.ew i) hB hemb hmem hA.rp (hA.et i).1
      (fun δ => ⟨NormalizedEigenvalueNormBound.monotone_rev_add_index_of_antitone (hanti δ), by
        obtain ⟨σ, hσ⟩ := LinearWeightUniqueness.exists_perm_of_multiset_eq _ _ (hms δ).symm
        rw [hσ]; exact LinearWeightUniqueness.deRhamBasis_comp_perm _ δ _ σ (hb.2.2.2.1 δ)⟩)
      (fun δ => hcr.2.2.2 δ)
      (fun δ δ' h => ⟨by simp only [hsame δ δ' h], by
        have hs := ResidueDegreeRestriction.inv_mul_mem_of_sameEmbedding₂ hemb.op h
        have e := ((hok.inv δ _ (hle hs)).2.2.2.1 i).1
        rw [mul_inv_cancel_left] at e
        exact e.symm⟩) hi1 hiN (hb.2.2.2.2.2.2.2.2.2.2.1 i hi1 hiN)
    rw [Finset.sum_congr rfl fun δ _ => NormalizedEigenvalueNormBound.sw_rev_add_val (ν δ) hiN] at key
    exact NormalizedEigenvalueNormBound.norm_x_le hϖ0 hϖ.2.2.1 hπn hq hBn key

end
end EigenvalueNormalizedValue
end PeriodModule
end
section

open PadicHodge

namespace PeriodModule
namespace EigenvalueNormalizedSequence
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def xs {m : ℕ} {R Em Tp : Type} [CommRing R] (Pd : ChangeOfWeight.PlacesOverPData p m R Em Tp) (β : Pd.V → Fin m → Qp p)
    (ν₀ : Em → Fin m → ℤ) (v : Pd.V) (i : ℕ) : Qp p :=
  if i = 0 then 1 else EigenvalueNormalizedValue.xv (Pd.f v) (Pd.T v) (Pd.π v) (β v) (fun δ => ν₀ (Pd.em v δ)) i

theorem xs_mem_and_ne_zero (hIn : IntegralFormsExist p) (hPer : NewtonAboveHodge p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n₀ mC : ℕ}
    {R Em Tp : Type} [CommRing R] {Pd : ChangeOfWeight.PlacesOverPData p (n₀ * mC) R Em Tp} {d : ℕ} {S : Pd.V → SemistableCompatibility.WeightChangeStepData p n₀ mC}
    {C : Pd.V → Fin n₀ → LRep p mC} {ν₀ : Em → Fin (n₀ * mC) → ℤ} (hPd : Pd.Ok E) (hd : 1 ≤ d)
    (hSt : IsStepFamilyAtPlaces Pd E d S C) (hWt : HasHodgeTateWeightsOfStep Pd S 0 ν₀) (v : Pd.V) {i : ℕ} (hiN : i ≤ n₀ * mC) :
    xs Pd (fun v => (S v).β) ν₀ v i ∈ LocalLiftingRing.OE E ∧ xs Pd (fun v => (S v).β) ν₀ v i ≠ 0 := by
  unfold xs
  split_ifs with h0
  · exact ⟨ContinuousHomDivisibility.mem_integers_of_norm_le_one₄ (one_mem E) (by rw [norm_one]), one_ne_zero⟩
  · obtain ⟨⟨Hv, c', hle, hok⟩, hrdy, ϖv, hϖ, hπ⟩ := hSt v
    obtain ⟨h1, h2, h3⟩ := EigenvalueNormalizedValue.xv_mem_and_ne_zero_and_norm_le_one hIn hPer hok hle hrdy hd (hPd.big v) (hPd.emb v) (hPd.mem v) hϖ hπ
      (fun δ => (hWt v δ).1) (fun δ => (hWt v δ).2) (fun δ δ' h => by simp only [hPd.same v δ δ' h])
      (Nat.one_le_iff_ne_zero.2 h0) hiN
    exact ⟨ContinuousHomDivisibility.mem_integers_of_norm_le_one₄ h1 h3, h2⟩

end
end EigenvalueNormalizedSequence

theorem initialUValuesIntegral_of (p : ℕ) [Fact p.Prime] (hIn : IntegralFormsExist p) (hPer : NewtonAboveHodge p) : InitialUValuesIntegral p := by
  intro E _ n₀ mC R Em Tp _ Pd d S C ν₀ hPd hd hSt hWt hex eq_zero_of_refineMap_eq_zero_of_cocycle
  classical
  have hok := fun v (i : Fin (n₀ * mC + 1)) => EigenvalueNormalizedSequence.xs_mem_and_ne_zero hIn hPer hPd hd hSt hWt v (Nat.lt_succ_iff.1 i.2)
  let x := EigenvalueNormalizedSequence.xs Pd (fun v => (S v).β) ν₀
  let y : Pd.V → Fin (n₀ * mC + 1) → LocalLiftingRing.OE E := fun v i => ⟨x v i, (hok v i).1⟩
  let u₀ : Tp → LocalLiftingRing.OE E := fun t => ∏ v, ∏ i, y v i ^ Pd.ex t v i
  have hu : ∀ t, ((u₀ t : LocalLiftingRing.OE E) : Qp p) = ∏ v, ∏ i : Fin (n₀ * mC + 1), x v i ^ Pd.ex t v i := fun t => by
    simp only [u₀, y]; push_cast; rfl
  have hx0 : ∀ v, x v 0 = 1 := fun v => by simp [x, EigenvalueNormalizedSequence.xs]
  have hval : ∀ v (i : Fin (n₀ * mC + 1)), ((u₀ (Pd.tU v i) : LocalLiftingRing.OE E) : Qp p) = x v i := by
    intro v i
    rw [hu]
    rcases Nat.eq_zero_or_pos i.val with h | h
    · rw [show (i : ℕ) = 0 from h, hx0]; simp [eq_zero_of_refineMap_eq_zero_of_cocycle]
    · simp only [hex v i _ _ h, pow_ite, pow_one, pow_zero]
      rw [Finset.prod_eq_single v (fun v' _ hv' => by simp [hv']) (by simp),
        Finset.prod_eq_single i (fun i' _ hi' => by simp [hi']) (by simp)]
      simp
  refine ⟨u₀, fun t h => ?_, ⟨fun v => ?_, fun t => ?_⟩, fun v i hi => ?_⟩
  · exact (Finset.prod_ne_zero_iff.2 fun v _ => Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hok v i).2)
      (by rw [← hu t, h]; rfl)
  · beta_reduce; rw [hu]; simp [eq_zero_of_refineMap_eq_zero_of_cocycle]
  · beta_reduce; rw [hu]; simp only [hval]
  · have hv := hval v ⟨i, Nat.lt_succ_of_le hi⟩
    unfold ChangeOfWeight.PlacesOverPData.aU
    simp only [Equiv.Perm.one_apply]
    rw [show ((u₀ (Pd.tU v i) : LocalLiftingRing.OE E) : Qp p) = x v i from hv]
    have hR : (∏ l : Fin (n₀ * mC), if l.val < i then (S v).twistedFrobeniusEigenvalue 0 l ^ Pd.f v else 1) =
        (∏ l : Fin (n₀ * mC), if l.val < i then (S v).β l else 1) ^ Pd.f v := by
      rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun l _ => ?_
      split_ifs <;> simp [SemistableCompatibility.WeightChangeStepData.twistedFrobeniusEigenvalue]
    rw [hR]
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0; simp [hx0, partialWeightSum]
    · have hπ0 : ∀ δ ∈ Pd.T v, Pd.π v δ ≠ 0 := by
        obtain ⟨-, -, ϖv, hϖ, hπ⟩ := hSt v
        intro δ hδ; rw [hπ δ hδ]; exact (map_ne_zero _).2 hϖ.2.1
      have hden := EigenvalueNormalizedValue.den_ne (f := Pd.f v) hπ0 (fun δ => ν₀ (Pd.em v δ)) i
      simp only [x, EigenvalueNormalizedSequence.xs, h0.ne', if_false, EigenvalueNormalizedValue.xv]
      rw [mul_comm (_ ^ _) (_ / _), mul_assoc, div_mul_cancel₀ _ hden]

end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
noncomputable section
namespace EmbeddingCompatibility
variable {p : ℕ} [Fact p.Prime]

def sgI (E : PadicCoeffField p) (δ : Γ p) : Sg E := ((δ⁻¹ : Γ p) : Qp p →ₐ[ℚ_[p]] Qp p).comp E.val

theorem compatible_inducedEmbedding (E : PadicCoeffField p) (δ : Γ p) : Cmp δ (sgI E δ) := fun _ => rfl

theorem cmp_dOf {E : PadicCoeffField p} (σ : Sg E) : Cmp (SemistableCompatibility.dOf σ) σ :=
  Classical.epsilon_spec (DiagonalExactPeriod.cmp_ex σ)

theorem mem_of_cmp {E : PadicCoeffField p} {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) (hB : Big H E) {δ δ' : Γ p}
    {σ : Sg E} (h : Cmp δ σ) (h' : Cmp δ' σ) : δ⁻¹ * δ' ∈ H := by
  refine ResidueDegreeRestriction.inv_mul_mem_of_sameEmbedding₂ hH fun a ha => ?_
  have e1 := h ⟨δ' a, hB a ha δ'⟩
  have e2 := h' ⟨δ' a, hB a ha δ'⟩
  have e3 : δ⁻¹ (δ' a) = a := by
    have : δ'⁻¹ (δ' a) = a := by rw [← AlgEquiv.mul_apply, inv_mul_cancel]; rfl
    exact e1.symm.trans (e2.trans this)
  rw [← e3, ← AlgEquiv.mul_apply δ, mul_inv_cancel, e3]
  calc (1 : Γ p) (δ' a) = δ' a := rfl
    _ = _ := rfl
end EmbeddingCompatibility
open EmbeddingCompatibility

theorem wtEx (p : ℕ) [Fact p.Prime] : WtEx p := by
  intro E _ n₀ mC S C Hv H c f d θ ρe ηe hS hle hH hB hA
  have key : ∀ δ (σ : Sg E), Cmp δ σ → (S.IsB (SemistableCompatibility.dOf σ) ↔ S.IsB δ) ∧ ∀ i, S.kB i (SemistableCompatibility.dOf σ) = S.kB i δ := by
    intro δ σ h
    have hm := hle (mem_of_cmp hH hB h (cmp_dOf σ))
    obtain ⟨a1, -, -, a4, -⟩ := hS.inv δ _ hm
    rw [mul_inv_cancel_left] at a1 a4
    exact ⟨a1, fun i => (a4 i).2⟩
  refine ⟨⟨fun k hk δ hδ => ?_, fun i δ h1 h2 hδ => ?_, fun i δ hδ => ?_⟩, key⟩
  · have hb := hA.base ⟨k, by omega⟩
    exact (hb.2.2.2.2.2.1 δ _ (compatible_inducedEmbedding E δ)).1 ((key δ _ (compatible_inducedEmbedding E δ)).1.2 hδ)
  · have hb := (hA.base 0).2.2.2.2.2.2.2.2.2.1 i δ _ h1 h2 (compatible_inducedEmbedding E δ) ((key δ _ (compatible_inducedEmbedding E δ)).1.2 hδ)
    have e : S.wt 0 δ = S.w δ := by funext l; simp [SemistableCompatibility.WeightChangeStepData.wt]
    simp only [if_pos h2, (key δ _ (compatible_inducedEmbedding E δ)).2 i] at hb
    simpa [e, SemistableCompatibility.WeightChangeStepData.shiftedStepWeight] using hb
  · have hb := (hA.base 0).2.2.2.2.2.2.2.2.1 i (sgI E δ) (fun h => hδ ((key δ _ (compatible_inducedEmbedding E δ)).1.1 h))
    rw [← (key δ _ (compatible_inducedEmbedding E δ)).2 i]; exact hb

end
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

namespace PeriodModule
noncomputable section
open EmbeddingCompatibility HodgeWeightNormBound PartialEigenvalueProduct

theorem stepRing_of (p : ℕ) [Fact p.Prime] (hP : StepRingP p) (hA : IntegralFormsExist p) (hB : DirectionCharactersExist p) : StepRing p := by
  intro E _ n₀ mC D Em Tp Pd a hOk
  choose Mv hM0 hM using fun v => hB E (Pd.H v) (Pd.f v) (a + 2) (Pd.T v) (Pd.π v) (hOk.big v) (hOk.emb v) (hOk.mem v)
  refine ⟨∏ v, Mv v, Finset.prod_pos fun v _ => hM0 v, ?_⟩
  intro eV Yc r ϖ sc c d S C u₀ ν₀ dir l₀ Φ y₀ y₁ yS hD polarization_condition hU hk hPv hρ t1 t2 t3 s1 s2 s3 s4 hS hW0 hW1 hoff hdv hOrd
    hΦ hy o1 o2 o3 o4 hAt
  choose Hv c' hle hSo using fun v => (hS v).1
  have hR := fun v => (hS v).2.1
  choose ϖv hϖ hπ using fun v => (hS v).2.2
  choose θ ρe ηe hIn using fun v => hA E n₀ mC (S v) (C v) (Hv v) (Pd.H v) (c' v) (Pd.f v) d (hSo v) (hle v) (hR v)
    (by omega) (hOk.big v) (hOk.emb v).rd
  have hWt := fun v => wtEx p E n₀ mC (S v) (C v) (Hv v) (Pd.H v) (c' v) (Pd.f v) d (θ v) (ρe v) (ηe v) (hSo v) (hle v)
    (hOk.emb v).op (hOk.big v) (hIn v)
  have hw1 : ∀ e b, ChangeOfWeight.wtN ν₀ dir (Pi.single l₀ 1) e b = ν₀ e b + dir l₀ e b := fun e b => by
    unfold ChangeOfWeight.wtN
    rw [Finset.sum_eq_single l₀ (fun b _ hb => by simp [hb]) (by simp)]; simp
  have hdir : ∀ v δ b, dir l₀ (Pd.em v δ) (Fin.rev b) = (S v).dθ ((S v).blk b) δ := fun v δ b =>
    dirL (hSo v) (hWt v).1 (hW0 v δ).1 (hW1 v δ).1 (hW0 v δ).2 (hW1 v δ).2 (hw1 _) (hoff l₀ v δ) b
  choose Θ wΘ hInB using fun v => hM v n₀ mC (S v) (C v) d r l₀ (fun l δ b => dir l (Pd.em v δ) b.rev) (ϖv v) (θ v) (ρe v)
    (ηe v) s4 (by omega) (hR v) (hIn v) (hϖ v) (hπ v) (hdir v)
    (fun l δ δ' h => by simp only [hOk.same v δ δ' h])
    (fun l hl δ b => (Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem Mv (Finset.mem_univ v))).trans (hdv l hl v δ _))
  have hn : ‖(p : Qp p)‖ ^ d ≤ ‖((ϖ : LocalLiftingRing.OE E) : Qp p)‖ ^ (c + 2) := nrm_le s1 s2 (by omega)
  have hn1 : ‖(p : Qp p)‖ ^ d ≤ ‖((ϖ : LocalLiftingRing.OE E) : Qp p)‖ := hn.trans (by
    simpa using pow_le_pow_of_le_one (norm_nonneg _) hU.1.le (show 1 ≤ c + 2 by omega))
  have hA0 : ∀ v, ∀ i ≤ n₀ * mC, Pd.aU ν₀ (fun t => ((u₀ t : LocalLiftingRing.OE E) : Qp p)) v i =
      (∏ l : Fin (n₀ * mC), if l.val < i then (S v).β l else 1) ^ Pd.f v := fun v i hi =>
    (hOrd.2 v i hi).trans (prod_initial_eigenvalue_pow (S v) (Pd.f v) i)
  have hu0 : ∀ v (i : Fin (n₀ * mC + 1)), u₀ (Pd.tU v i) ≠ 0 := fun v i h0 => by
    have hi : i.val ≤ n₀ * mC := Nat.lt_succ_iff.1 i.2
    have := hA0 v i hi
    simp only [ChangeOfWeight.PlacesOverPData.aU, h0, ZeroMemClass.coe_zero, mul_zero, zero_mul] at this
    exact pow_ne_zero _ ((hSo v).et i hi).2.2.1 this.symm
  have hineq := fun n w (h : Φ n w) v δ => ineq (hSo v) (hWt v).1 n (fun l => dir l (Pd.em v δ)) (hW0 v δ).1 (hW0 v δ).2
    (fun _ => rfl) (fun hδ l => hoff l v δ hδ) (hΦ n w h (Pd.em v δ)).1 (hΦ n w h (Pd.em v δ)).2
  obtain ⟨Rt, ιR, σR, bR, J₁, dg, d₀, XP, nY, tY, cY, c1, c2, c3, c4, c5, c6, c7, rest⟩ :=
    hP E (n₀ * mC) D Em Tp Pd eV Yc r ϖ sc a c (fun v => (S v).g) (fun v σ => (S v).IsB (SemistableCompatibility.dOf σ))
      (fun v i σ => (S v).kB i (SemistableCompatibility.dOf σ)) (fun v δ => ¬ (S v).IsB δ) (fun v => (S v).lo) (fun v => (S v).hi) n₀
      (fun _ => blockIndex₃ n₀ mC) θ (fun e v => ρe v e) (fun e v => ηe v e) (fun v => (S v).ew) u₀ Θ
      (fun v i l δ => partialWeightSum (fun b => dir l (Pd.em v δ) b.rev) i) wΘ ν₀ dir (Pi.single l₀ 1)
      (fun e v => (S v).wt e.val) (fun e v i => if i ≤ n₀ * mC then (S v).shiftedStepWeight e.val i else 0) Φ y₀ y₁ yS
      hD polarization_condition hU hOk hk hPv hρ t1 t2 t3 hOrd.1 hu0 s1 s2 s3
      (fun v b => ⟨((hIn v).th b).1.1, fun h hh => (pow_dvd_pow _ s4).trans (((hIn v).th b).2 h hh).2⟩)
      (fun v => ⟨(hIn v).rp, fun h hh s t hst => (hIn v).blk h s t (by
          rw [show ((S v).pt (C v) 0 h).val s t = _ from (ent (hIn v) 0 hh s t).symm]
          exact fun h0 => hst (Subtype.ext h0)),
        fun h hh s t => by
          refine le_trans (le_of_eq ?_) ((((hR v).pt h hh s t).2).trans hn)
          rw [Matrix.sub_apply, Matrix.sub_apply, show ((S v).pt (C v) 0 h).val s t = _ from (ent (hIn v) 0 hh s t).symm]
          congr 1
          by_cases hst : s = t <;> simp [Matrix.one_apply, hst]⟩)
      (fun v h hh s t => r1 (hIn v) hh s t)
      (fun v i => ⟨((hIn v).et i).1, fun h hh => by
        rw [((hIn v).et i).2 0 h hh]
        split_ifs with hi
        · simpa [SemistableCompatibility.WeightChangeStepData.eta] using (((hR v).et i hi h hh).2).trans hn1
        · simp⟩)
      (fun v i h hh => e1 (hIn v) (hInB v) i hh)
      (fun v i _ hi => by rw [hA0 v i hi]; exact (hIn v).cr i hi)
      (fun v => (hInB v).chr) (fun v => (hInB v).cr) (fun s v => (hIn v).base s)
      ⟨Set.range (Nat.cast : ℕ → ℤ), Set.infinite_range_of_injective Nat.cast_injective, by
        rintro _ ⟨k, rfl⟩ v ρ η h1 h2
        exact curveCondition (hR v) (hOk.big v) (hIn v) (hInB v) k ρ η h1 h2⟩
      (fun n w h v => ⟨fun i δ h1 h2 => by
          have := (hineq n w h v δ).1 i h1 h2
          have h3 : (0 : ℤ) ≤ (S v).kB i δ := Int.natCast_nonneg _
          show _ ≤ _ + partialWeightSum (fun l : Fin (n₀ * mC) => w (Pd.em v δ) l.rev + (l.val : ℤ)) i
          linarith,
        fun i δ σ h1 h2 hc => by
          rw [((hWt v).2 δ σ hc).2 i]; exact (hineq n w h v δ).1 i h1 h2,
        fun δ hδ b => (hineq n w h v δ).2 hδ b⟩)
      (fun e v γ hγ => (hy e v γ hγ).trans (Matrix.ext fun s t => (ent (hIn v) e hγ s t).symm))
      o1 o2 o3 o4 hAt
  refine ⟨Rt, ιR, σR, bR, J₁, dg, d₀, XP, nY, tY, cY, c1, c2, c3, c4, c5, c6, ⟨⟨fun v => ?_, fun t => ?_⟩, fun v i hi => ?_⟩, rest⟩
  · simp [c5 v]
  · show ((dg 1 (bR t) : LocalLiftingRing.OE E) : Qp p) = _
    rw [c4 t]
    simp [map_prod, map_pow]
  · rcases Nat.eq_zero_or_pos i with rfl | h1
    · simp [ChangeOfWeight.PlacesOverPData.aU, c5 v, partialWeightSum]
    · have e := c7 v ⟨i - 1, by omega⟩
      have e' : ((⟨i - 1, by omega⟩ : Fin (n₀ * mC)).succ : ℕ) = i := by simp; omega
      have e'' : i - 1 + 1 = i := by omega
      simp only [e', e'', prod_single] at e
      have := ord1 (hInB v) (pi_ne (hOk.emb v)) h1 hi (((p : Qp p) ^ Pd.f v) ^ (i * (i - 1) / 2)) (u₀ (Pd.tU v i))
        (fun δ b => ν₀ (Pd.em v δ) b.rev) (hOrd.2 v i hi)
      simp only [ChangeOfWeight.PlacesOverPData.aU, e, hw1]
      simpa using this

end
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
noncomputable section
namespace DominantWeightExistsUnique
open MonotoneWeightCombinatorics

theorem dom_ex {m : ℕ} {a : Fin m → ℤ} (ha : Function.Injective a) : ∃ ν : Fin m → ℤ, Antitone ν ∧
    Finset.univ.val.map (fun l : Fin m => ν l.rev + (l.val : ℤ)) = Finset.univ.val.map a := by
  have hs : StrictMono (a ∘ Tuple.sort a) := (Tuple.monotone_sort a).strictMono_of_injective (ha.comp (Tuple.sort a).injective)
  have gap : ∀ (k : ℕ) (x y : Fin m), y.val = x.val + k → a (Tuple.sort a x) + k ≤ a (Tuple.sort a y) := by
    intro k
    induction k with
    | zero => intro x y h; rw [Fin.ext (show y.val = x.val by omega)]; simp
    | succ k ih =>
      intro x y h
      have h1 := ih x ⟨x.val + k, by omega⟩ rfl
      have h2 : a (Tuple.sort a ⟨x.val + k, by omega⟩) < a (Tuple.sort a y) := hs (by rw [Fin.lt_def]; simp only; omega)
      push_cast; omega
  refine ⟨fun b => a (Tuple.sort a b.rev) - (b.rev.val : ℤ), fun x y hxy => ?_, ?_⟩
  · have h3 : y.rev ≤ x.rev := Fin.rev_le_rev.2 hxy
    have h4 := gap (x.rev.val - y.rev.val) y.rev x.rev (by rw [Fin.le_def] at h3; omega)
    rw [Fin.le_def] at h3
    show a _ - _ ≤ a _ - _
    omega
  · simp only [Fin.rev_rev, sub_add_cancel]
    rw [show (fun l => a (Tuple.sort a l)) = a ∘ Tuple.sort a from rfl, ← Multiset.map_map, Multiset.map_univ_val_equiv]

theorem dom_uniq {m : ℕ} {ν ν' : Fin m → ℤ} (h : Antitone ν) (h' : Antitone ν')
    (e : Finset.univ.val.map (fun l : Fin m => ν l.rev + (l.val : ℤ)) =
      Finset.univ.val.map fun l : Fin m => ν' l.rev + (l.val : ℤ)) : ν = ν' := by
  funext b
  have := congrFun (eq_of_mono (monotone_rev_add_of_antitone h) (monotone_rev_add_of_antitone h') e) b.rev
  simpa using this
end DominantWeightExistsUnique
open DominantWeightExistsUnique EmbeddingCompatibility

theorem hasHodgeTateWeightsOfStep_uniq (p : ℕ) [Fact p.Prime] {n₀ mC : ℕ} {R Em Tp : Type} [CommRing R] (Pd : ChangeOfWeight.PlacesOverPData p (n₀ * mC) R Em Tp)
    {S S' : Pd.V → SemistableCompatibility.WeightChangeStepData p n₀ mC} {k k' : ℕ} {ν ν' : Em → Fin (n₀ * mC) → ℤ} (h : HasHodgeTateWeightsOfStep Pd S k ν) (h' : HasHodgeTateWeightsOfStep Pd S' k' ν')
    (v : Pd.V) (δ : Γ p) (e : Finset.univ.val.map ((S v).wt k δ) = Finset.univ.val.map ((S' v).wt k' δ)) :
    ν (Pd.em v δ) = ν' (Pd.em v δ) :=
  dom_uniq (h v δ).1 (h' v δ).1 ((h v δ).2.trans (e.trans (h' v δ).2.symm))

theorem hasHodgeTateWeightsOfStep_off (p : ℕ) [Fact p.Prime] {n₀ mC : ℕ} {R Em Tp : Type} [CommRing R] (Pd : ChangeOfWeight.PlacesOverPData p (n₀ * mC) R Em Tp)
    {E : PadicCoeffField p} {d : ℕ} {S : Pd.V → SemistableCompatibility.WeightChangeStepData p n₀ mC} {C : Pd.V → Fin n₀ → LRep p mC} (hS : IsStepFamilyAtPlaces Pd E d S C)
    {ν ν' : Em → Fin (n₀ * mC) → ℤ} (h : HasHodgeTateWeightsOfStep Pd S 0 ν) (h' : HasHodgeTateWeightsOfStep Pd S 1 ν') (v : Pd.V) (δ : Γ p)
    (hδ : ¬ (S v).IsB δ) : ν (Pd.em v δ) = ν' (Pd.em v δ) := by
  obtain ⟨Hv, c, -, hO⟩ := (hS v).1
  refine hasHodgeTateWeightsOfStep_uniq p Pd h h' v δ (congrArg (Finset.univ.val.map ·) (funext fun l => ?_))
  simp [SemistableCompatibility.WeightChangeStepData.wt, (hO.th _).2 δ hδ]

theorem exists_dominant_weight_of_steps (p : ℕ) [Fact p.Prime] (hA : IntegralFormsExist p) {n₀ mC : ℕ} {R Em Tp : Type} [CommRing R]
    (Pd : ChangeOfWeight.PlacesOverPData p (n₀ * mC) R Em Tp) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {d : ℕ} {S : Pd.V → SemistableCompatibility.WeightChangeStepData p n₀ mC}
    {C : Pd.V → Fin n₀ → LRep p mC} (hOk : Pd.Ok E) (hd : 1 ≤ d) (hS : IsStepFamilyAtPlaces Pd E d S C)
    (hem : ∀ v v' δ δ', Pd.em v δ = Pd.em v' δ' → v = v' ∧ Classicality.SameFixedFieldEmbedding (Pd.H v) δ δ') {k : ℕ} (hk : k ≤ 1) :
    ∃ ν : Em → Fin (n₀ * mC) → ℤ, (∀ e, Antitone (ν e)) ∧ HasHodgeTateWeightsOfStep Pd S k ν := by
  have inj : ∀ v δ, Function.Injective ((S v).wt k δ) := fun v δ => by
    obtain ⟨Hv, c, hle, hO⟩ := (hS v).1
    obtain ⟨θ, ρe, ηe, hI⟩ := hA E n₀ mC (S v) (C v) Hv (Pd.H v) c (Pd.f v) d hO hle (hS v).2.1 hd (hOk.big v) (hOk.emb v).rd
    have hb := (hI.base ⟨k, by omega⟩).2.2.2.2.2.1 δ _ (compatible_inducedEmbedding E δ)
    by_cases hB : (S v).IsB (SemistableCompatibility.dOf (sgI E δ))
    · exact (hb.1 hB).injective
    · exact hb.2 hB
  have inv : ∀ v δ δ', Classicality.SameFixedFieldEmbedding (Pd.H v) δ δ' → (S v).wt k δ' = (S v).wt k δ := fun v δ δ' h => by
    obtain ⟨Hv, c, hle, hO⟩ := (hS v).1
    obtain ⟨-, a2, a3, -⟩ := hO.inv δ _ (hle (ResidueDegreeRestriction.inv_mul_mem_of_sameEmbedding₂ (hOk.emb v).op h))
    rw [mul_inv_cancel_left] at a2 a3
    funext l
    simp only [SemistableCompatibility.WeightChangeStepData.wt, a2, a3]
  have ex : ∀ e : Em, ∃ ν : Fin (n₀ * mC) → ℤ, Antitone ν ∧ ∀ v δ, Pd.em v δ = e →
      Finset.univ.val.map (fun l : Fin (n₀ * mC) => ν l.rev + (l.val : ℤ)) = Finset.univ.val.map ((S v).wt k δ) := fun e => by
    by_cases he : ∃ v δ, Pd.em v δ = e
    · obtain ⟨v, δ, rfl⟩ := he
      obtain ⟨ν, h1, h2⟩ := dom_ex (inj v δ)
      refine ⟨ν, h1, fun v' δ' h => ?_⟩
      obtain ⟨rfl, hs⟩ := hem v' v δ' δ h
      rw [h2, inv _ _ _ hs]
    · exact ⟨0, antitone_const, fun v δ h => (he ⟨v, δ, h⟩).elim⟩
  choose ν h1 h2 using ex
  exact ⟨ν, h1, fun v δ => ⟨h1 _, h2 _ v δ rfl⟩⟩

theorem scDvd (p : ℕ) [Fact p.Prime] {E : PadicCoeffField p} {ϖ : LocalLiftingRing.OE E} (hU : FramedDeformation.Unif ϖ) {c c' c₂ : ℕ} (h2 : c₂ ≤ c)
    (h : ‖(4 : Qp p) * (p : Qp p) ^ c'‖ ≤ ‖((ϖ : LocalLiftingRing.OE E) : Qp p)‖ ^ c) : ϖ ^ (c₂ + 2) ∣ (p : LocalLiftingRing.OE E) ^ (c' + 4) := by
  have hp : ‖(p : Qp p)‖ < 1 := LocalLiftingRing.norm_l
  have hpϖ : ϖ ∣ (p : LocalLiftingRing.OE E) := hU.2 _ (by simpa using hp)
  have h0 : ((ϖ : LocalLiftingRing.OE E) : Qp p) ≠ 0 := fun h0 => by
    obtain ⟨x, hx⟩ := hpϖ
    have : (p : Qp p) = ((ϖ : LocalLiftingRing.OE E) : Qp p) * x := by exact_mod_cast congrArg (fun o : LocalLiftingRing.OE E => (o : Qp p)) hx
    rw [h0, zero_mul] at this
    exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast this)
  have h4 : ‖(p : Qp p)‖ ^ 2 ≤ ‖(4 : Qp p)‖ := by
    by_cases h2 : p = 2
    · subst h2; rw [← norm_pow]; norm_num
    · have : ‖(2 : Qp p)‖ = 1 := by
        have e : (2 : Qp p) = algebraMap ℚ_[p] (Qp p) ((2 : ℕ) : ℚ_[p]) := by rw [map_natCast]; norm_num
        rw [e, PadicAlgCl.norm_extends, Padic.norm_natCast_eq_one_iff]
        exact (Nat.coprime_primes Fact.out Nat.prime_two).2 h2
      rw [show (4 : Qp p) = 2 * 2 by norm_num, norm_mul, this, mul_one]
      exact pow_le_one₀ (norm_nonneg _) hp.le
  have h5 : ‖(p : Qp p) ^ (c' + 2)‖ ≤ ‖((ϖ : LocalLiftingRing.OE E) : Qp p) ^ c‖ := by
    rw [norm_pow, norm_pow, pow_add, mul_comm]
    refine le_trans ?_ h
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right h4 (by positivity)
  have h6 : ϖ ^ c ∣ (p : LocalLiftingRing.OE E) ^ (c' + 2) := by
    refine ⟨⟨(p : Qp p) ^ (c' + 2) / ((ϖ : LocalLiftingRing.OE E) : Qp p) ^ c, LocalLiftingRing.mem_coefficientRing_iff.2 ⟨div_mem (pow_mem (natCast_mem E p) _)
      (pow_mem (LocalLiftingRing.mem_coefficientRing_iff.1 ϖ.2).1 _), ?_⟩⟩, Subtype.ext ?_⟩
    · rw [norm_div]; exact div_le_one_of_le₀ h5 (norm_nonneg _)
    · push_cast; field_simp
  rw [pow_add, show c' + 4 = c' + 2 + 2 from rfl, pow_add (p : LocalLiftingRing.OE E) (c' + 2)]
  exact mul_dvd_mul ((pow_dvd_pow _ h2).trans h6) (pow_dvd_pow_of_dvd hpϖ 2)

end
end PeriodModule
end
