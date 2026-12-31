import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.PeriodLimit
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.CharacterLimits
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.BlockCompoundMatrix
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.Statements
section

open scoped Matrix
open PadicHodge Filter

namespace PeriodModule
namespace CrystallineDataRestriction
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem isContinuousRep_restrict {A : Type} [CommRing A] {ι : Type} [Fintype ι] [DecidableEq ι] {H H' : Subgroup (Γ p)}
    {V : Γ p → Matrix ι ι A} (hV : Rp H V) (hH : H' ≤ H) (hop : IsOpen (H' : Set (Γ p))) : Rp H' V :=
  ⟨hop, hV.one, fun a ha b hb => hV.mul a (hH ha) b (hH hb), fun k => by
    obtain ⟨U, hU, h⟩ := hV.cts k
    exact ⟨U, hU, fun g hg hgH => h g hg (hH hgH)⟩⟩

theorem isRepL_res {n : ℕ} {H H' : Subgroup (Γ p)} {ρ : LRep p n} (h : IsRepL H ρ) (hH : H' ≤ H)
    (hop : IsOpen (H' : Set (Γ p))) : IsRepL H' ρ :=
  ⟨hop, fun a ha b hb => h.2.1 a (hH ha) b (hH hb), h.2.2.mono fun _ hx => hH hx⟩

theorem crys_res {n : ℕ} {H H' : Subgroup (Γ p)} {ρ : LRep p n} (h : Crys H ρ) (hH : H' ≤ H)
    (hop : IsOpen (H' : Set (Γ p))) : Crys H' ρ := by
  obtain ⟨W, hW⟩ := h.2
  exact ⟨isRepL_res h.1 hH hop, W, fun g hg => hW g (hH hg)⟩

theorem frobeniusMatrix_restrict {n f : ℕ} {H H' : Subgroup (Γ p)} {ρ : LRep p n} {A : Matrix (Fin n) (Fin n) (Qp p)}
    (h : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f A) (hH : H' ≤ H) : EichlerShimuraIwahori.HasFrobeniusMatrix H' ρ f A := by
  obtain ⟨W, hW, h2⟩ := h
  exact ⟨W, fun g hg => hW g (hH hg), h2⟩

theorem crystallineChar_restrict {E : PadicCoeffField p} {H H' : Subgroup (Γ p)} {f : ℕ} {η : Γ p → (OE E)ˣ} {A : Qp p} {e : Γ p → ℤ}
    (h : Classicality.IsCrystallineCharacter H f η A e) (hH : H' ≤ H) (hop : IsOpen (H' : Set (Γ p))) : Classicality.IsCrystallineCharacter H' f η A e :=
  ⟨isContinuousRep_restrict h.1 hH hop, crys_res h.2.1 hH hop, frobeniusMatrix_restrict h.2.2.1 hH, h.2.2.2⟩

theorem refPt_res {N f : ℕ} {H H' : Subgroup (Γ p)} {W : Γ p → Fin N → ℤ} {α : Fin N → Qp p} {ρ : LRep p N}
    (h : Classicality.IsRefinedCrystallinePoint H f W α ρ) (hH : H' ≤ H) (hop : IsOpen (H' : Set (Γ p))) : Classicality.IsRefinedCrystallinePoint H' f W α ρ := by
  obtain ⟨⟨hrep, hn, E₀, hE₀, he⟩, hcr, hdb, hinj, A₀, hfm, hcp⟩ := h
  exact ⟨⟨isRepL_res hrep hH hop, fun g hg => hn g (hH hg), E₀, hE₀, fun g hg => he g (hH hg)⟩,
    crys_res hcr hH hop, hdb, hinj, A₀, frobeniusMatrix_restrict hfm hH, hcp⟩

theorem isContinuousRep_cyclotomic {E : PadicCoeffField p} {H : Subgroup (Γ p)} (hop : IsOpen (H : Set (Γ p))) :
    Rp H (fun h => Matrix.diagonal fun _ : Fin 1 => ((DiagonalSubsetCharacters.integralCyclotomicCharacter E h : (OE E)ˣ) : OE E)) := by
  refine ⟨hop, ?_, fun a _ b _ => ?_, fun k => ?_⟩
  · simp [DiagonalSubsetCharacters.integralCyclotomicCharacter, FirstBlockPeriod.cyclotomicCharacterUnit_one]
  · simp [DiagonalSubsetCharacters.integralCyclotomicCharacter, FirstBlockPeriod.cyclotomicCharacterUnit_mul₂, Matrix.diagonal_mul_diagonal]
  · obtain ⟨U, hU, h⟩ := FirstBlockPeriod.exists_open_p_pow_dvd_cyclotomicCharacter_zpow_sub_one (p := p) 1 k
    refine ⟨U, hU, fun g hg _ i j => ?_⟩
    have := map_dvd (algebraMap ℤ_[p] (OE E)) (h g hg)
    fin_cases i; fin_cases j
    simpa [DiagonalSubsetCharacters.integralCyclotomicCharacter] using this

theorem crystallineChar_cyclotomic (hD : PhiModuleTheory.T.DeRhamBasisLaws p) (hF : CyclotomicCharacterFrobenius.CyclotomicCrystallineFrobenius p) (E : PadicCoeffField p) {H : Subgroup (Γ p)} (f : ℕ)
    (hop : IsOpen (H : Set (Γ p))) : Classicality.IsCrystallineCharacter H f (DiagonalSubsetCharacters.integralCyclotomicCharacter E) ((p : Qp p) ^ f)⁻¹ (fun _ => -1) :=
  ⟨isContinuousRep_cyclotomic hop, CyclotomicCharacterFrobenius.cyc_chr hD E H f hop (hF H f)⟩

theorem unr_ex (hL : EichlerShimuraIwahori.Laws p) {H : Subgroup (Γ p)} {f : ℕ} (hop : IsOpen (H : Set (Γ p))) (hrd : RDx H f) :
    ∃ t₀ : ℕ, ∀ N : ℕ, 1 ≤ N → ∀ c : Qp p, ‖c - 1‖ ≤ ‖(p : Qp p)‖ ^ (t₀ * N) →
      ∃ (E₁ : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] E₁) (χ : Γ p → (OE E₁)ˣ), Classicality.IsCrystallineCharacter H f χ c 0 ∧
        ∀ g ∈ H, ‖(((χ g : (OE E₁)ˣ) : OE E₁) : Qp p) - 1‖ ≤ ‖(p : Qp p)‖ ^ N := by
  obtain ⟨g₀, hg₀, f', f'0, hd⟩ := PhiModuleTheory.G.FrobeniusDegreeOpen.ex_deg_open hop
  have hRD' := UnitValueMap.residueDegree_of_frobenius hg₀ f'0 hd
  obtain ⟨t, rfl⟩ := hrd.2 f' hRD'
  refine ⟨f * t, fun N hN c hc => ?_⟩
  obtain ⟨E₁, hE₁, χ, hch, hrp, hcl⟩ := UnramifiedPowerCharacter.unr_chr hL hop hrd.1 hRD' hg₀ hd hN hc
  exact ⟨E₁, hE₁, χ, ⟨hrp, hch⟩, hcl⟩

theorem cmp_smul {A : Type} [CommRing A] {m : ℕ} (i : ℕ) (c : A) (X : Matrix (Fin m) (Fin m) A) :
    cmp i (c • X) = c ^ i • cmp i X := by
  funext s u
  have e : ∀ Y : Matrix (Fin i) (Fin i) A, (c • Y).det = c ^ i * Y.det := fun Y => by
    rw [Matrix.det_smul, Fintype.card_fin]
  simp only [cmp, Matrix.smul_apply, smul_eq_mul]
  exact e _

theorem cyc_val {E : PadicCoeffField p} (h : Γ p) (z : ℤ) :
    ((DiagonalSubsetCharacters.integralCyclotomicCharacter E h ^ z : (OE E)ˣ) : OE E) = algebraMap ℤ_[p] (OE E) ((chU h ^ z : ℤ_[p]ˣ) : ℤ_[p]) := by
  rw [DiagonalSubsetCharacters.integralCyclotomicCharacter, ← map_zpow]; rfl

theorem wedge_cyclotomicTwist {E : PadicCoeffField p} {m : ℕ} (i : ℕ) (n : ℤ) (B : Γ p → Matrix (Fin m) (Fin m) (OE E))
    (η : Γ p → (OE E)ˣ) (h : Γ p) :
    ((((η * DiagonalSubsetCharacters.integralCyclotomicCharacter E ^ (-(n * i))) h)⁻¹ : (OE E)ˣ) : OE E) • cmp i (cyclotomicTwist₂ (-n) B h) = twistedExteriorPower₂ i B η h := by
  rw [twistedExteriorPower₂, cyclotomicTwist₂, cmp_smul, smul_smul, ← cyc_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
  congr 2
  have e : (DiagonalSubsetCharacters.integralCyclotomicCharacter E h ^ (-n)) ^ i = DiagonalSubsetCharacters.integralCyclotomicCharacter E h ^ (-(n * i)) := by
    rw [← zpow_natCast, ← zpow_mul]; ring_nf
  rw [Pi.mul_apply, Pi.pow_apply, e, mul_inv_rev, mul_comm _ (η h)⁻¹, mul_assoc, inv_mul_cancel, mul_one]

end
end CrystallineDataRestriction
end PeriodModule
end
section

open PadicHodge

namespace PeriodModule
namespace CyclotomicTwistApproximation
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open UnitValueMap

theorem norm_mul_four_sub_mul_le {a b x y : Qp p} {r : ℝ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hx : ‖x - 1‖ ≤ r) (hy : ‖y - 1‖ ≤ r)
    (hr : r < 1) : ‖a * x * y * b - a * b‖ ≤ r := by
  have e : a * x * y * b - a * b = a * b * (x * y - 1) := by ring
  rw [e, norm_mul, norm_mul]
  have := PrincipalUnitRoots.mul_near hx hy hr
  have h0 := norm_nonneg (x * y - 1)
  calc ‖a‖ * ‖b‖ * ‖x * y - 1‖ ≤ 1 * 1 * ‖x * y - 1‖ := by gcongr
    _ ≤ r := by simpa using this

theorem uval_cycE_zpow_indep_field {E E' : PadicCoeffField p} (h : Γ p) (z : ℤ) :
    unitValue (DiagonalSubsetCharacters.integralCyclotomicCharacter E h ^ z) = unitValue (DiagonalSubsetCharacters.integralCyclotomicCharacter E' h ^ z) := by
  simp only [unitValue, CrystallineDataRestriction.cyc_val]
  show (OE E).val (algebraMap ℤ_[p] (OE E) _) = (OE E').val (algebraMap ℤ_[p] (OE E') _)
  rw [AlgHom.commutes, AlgHom.commutes]

theorem eta_mk (hCL : CrystallineCharacterLaws p) (hD : PhiModuleTheory.T.DeRhamBasisLaws p) (hF : CyclotomicCharacterFrobenius.CyclotomicCrystallineFrobenius p) {H : Subgroup (Γ p)} {f : ℕ}
    (hop : IsOpen (H : Set (Γ p))) {E E' E₁ : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E']
    [FiniteDimensional ℚ_[p] E₁] (hEE' : E ≤ E') {η : Γ p → (OE E')ˣ} {Θ : Γ p → (OE E)ˣ} {u : Γ p → (OE E₁)ˣ}
    {A B c P : Qp p} {e d ew : Γ p → ℤ} (K : ℕ) (n : ℤ) (i : ℕ)
    (hη : Classicality.IsCrystallineCharacter H f η A e) (hΘ : Classicality.IsCrystallineCharacter H f Θ B d) (hu : Classicality.IsCrystallineCharacter H f u c 0)
    (hP : A * B ^ ((p ^ K : ℕ) : ℤ) * c * (((p : Qp p) ^ f)⁻¹) ^ (-(n * i)) = P)
    (hw : ∀ δ, e δ + ((p ^ K : ℕ) : ℤ) * d δ + n * i = ew δ) {r : ℝ} (hr : r < 1)
    (hΘn : ∀ h ∈ H, ‖unitValue (Θ h) ^ (p ^ K) - 1‖ ≤ r) (hun : ∀ h ∈ H, ‖unitValue (u h) - 1‖ ≤ r) :
    ∃ (F : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] F) (_ : E' ≤ F) (η' : Γ p → (OE F)ˣ), Classicality.IsCrystallineCharacter H f η' P ew ∧
      ∀ h ∈ H, ‖unitValue (η' h) - unitValue ((η * DiagonalSubsetCharacters.integralCyclotomicCharacter E' ^ (-(n * i))) h)‖ ≤ r := by
  have h1 : E' ≤ E' ⊔ E₁ := le_sup_left
  have h2 : E₁ ≤ E' ⊔ E₁ := le_sup_right
  have h3 : E ≤ E' ⊔ E₁ := hEE'.trans h1
  refine ⟨E' ⊔ E₁, inferInstance, h1, extendCharacterValues h1 η * extendCharacterValues h3 Θ ^ ((p ^ K : ℕ) : ℤ) * extendCharacterValues h2 u *
    DiagonalSubsetCharacters.integralCyclotomicCharacter (E' ⊔ E₁) ^ (-(n * i)), ?_, fun h hh => ?_⟩
  · have c1 := hCL.fld E' (E' ⊔ E₁) H f η (extendCharacterValues h1 η) A e inferInstance inferInstance (fun _ _ => rfl) hη
    have c2 := hCL.zpow _ H f _ _ _ ((p ^ K : ℕ) : ℤ)
      (hCL.fld E (E' ⊔ E₁) H f Θ (extendCharacterValues h3 Θ) B d inferInstance inferInstance (fun _ _ => rfl) hΘ)
    have c3 := hCL.fld E₁ (E' ⊔ E₁) H f u (extendCharacterValues h2 u) c 0 inferInstance inferInstance (fun _ _ => rfl) hu
    have c4 := hCL.zpow _ H f _ _ _ (-(n * i)) (CrystallineDataRestriction.crystallineChar_cyclotomic hD hF (E' ⊔ E₁) f hop)
    have c5 := hCL.mul _ H f _ _ _ _ _ _ (hCL.mul _ H f _ _ _ _ _ _ (hCL.mul _ H f _ _ _ _ _ _ c1 c2) c3) c4
    rw [hP] at c5
    convert c5 using 1
    funext δ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linarith [hw δ]
  · simp only [Pi.mul_apply, Pi.pow_apply, unitValue_mul, unitValue_extendCharacterValues]
    rw [unitValue_zpow (extendCharacterValues h3 Θ h), unitValue_extendCharacterValues, zpow_natCast, uval_cycE_zpow_indep_field h (-(n * i)) (E' := E')]
    exact norm_mul_four_sub_mul_le (norm_uval_eq_one _).le (norm_uval_eq_one _).le (hΘn h hh) (hun h hh) hr

end
end CyclotomicTwistApproximation
end PeriodModule
end
section

open PadicHodge

namespace PeriodModule
namespace ApproximatingSequenceMember
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open UnitValueMap

theorem dvd_near {E : PadicCoeffField p} {x : OE E} (h : (p : OE E) ^ 2 ∣ x - 1) : ‖(x : Qp p) - 1‖ ≤ ‖(p : Qp p)‖ ^ 2 := by
  obtain ⟨c, hc⟩ := h
  have e : (x : Qp p) - 1 = (p : Qp p) ^ 2 * (c : Qp p) := by
    have := congrArg (fun y : OE E => (y : Qp p)) hc
    simpa using this
  rw [e, norm_mul, norm_pow]
  have := WedgeCloseness.norm_coe_integers_le_one₇ c
  calc ‖(p : Qp p)‖ ^ 2 * ‖(c : Qp p)‖ ≤ ‖(p : Qp p)‖ ^ 2 * 1 := by gcongr
    _ = _ := mul_one _

theorem pow_near {E : PadicCoeffField p} {x : OE E} (h : (p : OE E) ^ 2 ∣ x - 1) {N K : ℕ} (hK : N ≤ K) :
    ‖(x : Qp p) ^ p ^ K - 1‖ ≤ ‖(p : Qp p)‖ ^ N := by
  have := CharacterLimitStep.norm_pow_pow_zpow_sub_one_le (dvd_near h) 1 K 1
  simp only [pow_one, zpow_one] at this
  exact this.trans (pow_le_pow_of_le_one (norm_nonneg _) SequenceMemberLimit.norm_natCast_p_lt_one₂.le hK)

theorem member2 (hW : WCrisK1 p) (hCL : CrystallineCharacterLaws p) (hD : PhiModuleTheory.T.DeRhamBasisLaws p) (hF : CyclotomicCharacterFrobenius.CyclotomicCrystallineFrobenius p)
    {E E' E₁ : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E'] [FiniteDimensional ℚ_[p] E₁]
    {H H' : Subgroup (Γ p)} {f N m m' i g : ℕ} (hHH : H' ≤ H) (hrd : RDx H' f) (hEE' : E ≤ E')
    (hBig : Big H' E') {η : Γ p → (OE E')ˣ} {A : Qp p} {e : Γ p → ℤ} (hη : Classicality.IsCrystallineCharacter H' f η A e)
    (hi1 : 1 ≤ i) (him : i ≤ m) {n : ℤ} {B : Qp p} {d : Γ p → ℤ} {Θ : Γ p → (OE E)ˣ} (hΘ : Classicality.IsCrystallineCharacter H f Θ B d)
    (hΘ2 : ∀ h ∈ H, (p : OE E) ^ 2 ∣ ((Θ h : (OE E)ˣ) : OE E) - 1)
    {c : Qp p} {u : Γ p → (OE E₁)ˣ} (hu : Classicality.IsCrystallineCharacter H' f u c 0)
    (hun : ∀ h ∈ H', ‖unitValue (u h) - 1‖ ≤ ‖(p : Qp p)‖ ^ (N + 1))
    {K : ℕ} (hK : N + 1 ≤ K) {wt : Γ p → Fin (m + m') → ℤ} {α : Fin (m + m') → Qp p} {r : LRep p (m + m')}
    (hr : Classicality.IsRefinedCrystallinePoint H f wt α r)
    (hP : A * B ^ ((p ^ K : ℕ) : ℤ) * c * (((p : Qp p) ^ f)⁻¹) ^ (-(n * i)) =
      ∏ l : Fin (m + m'), if l.val < i then α l else 1)
    (hew : ∀ δ, e δ + ((p ^ K : ℕ) : ℤ) * d δ + n * i ≤ g + partialWeightSum (wt δ) i) {k : Sg E' → ℕ}
    (hk : ∀ δ σ, Cmp δ σ → (k σ : ℤ) ≤ g + partialWeightSum (wt δ) i - (e δ + ((p ^ K : ℕ) : ℤ) * d δ + n * i))
    {V₀ : Γ p → Matrix (Fin (m + m')) (Fin (m + m')) (OE E')}
    (hV : ∀ h ∈ H', ∀ a b, ‖(r h).val a b - ((V₀ h a b : OE E') : Qp p)‖ ≤ ‖(p : Qp p)‖ ^ (N + 1)) :
    ∃ (F : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] F) (hEF : E' ≤ F)
      (R : Γ p → Matrix (Sub (m + m') i) (Sub (m + m') i) (OE F)), Rp H' R ∧
      (∀ h ∈ H', ∀ a b, ‖((R h a b : OE F) : Qp p) -
        ((((((η * DiagonalSubsetCharacters.integralCyclotomicCharacter E' ^ (-(n * i))) h)⁻¹ : (OE E')ˣ) : OE E') • cmp i (V₀ h)) a b : Qp p)‖ ≤
        ‖(p : Qp p)‖ ^ (N + 1)) ∧
      HasPer H' R (AlgHom.id ℤ_[p] (OE F)) g (fun σ' => k (σ'.comp (IntermediateField.inclusion hEF))) := by
  have hop : IsOpen (H' : Set (Γ p)) := hη.1.op
  have hr1 : ‖(p : Qp p)‖ ^ (N + 1) < 1 := pow_lt_one₀ (norm_nonneg _) SequenceMemberLimit.norm_natCast_p_lt_one₂ (by omega)
  have hΘn : ∀ h ∈ H', ‖unitValue (Θ h) ^ p ^ K - 1‖ ≤ ‖(p : Qp p)‖ ^ (N + 1) :=
    fun h hh => pow_near (hΘ2 h (hHH hh)) hK
  obtain ⟨F, hFd, hE'F, η', hcr, hcl⟩ := CyclotomicTwistApproximation.eta_mk hCL hD hF hop hEE' K n i hη
    (CrystallineDataRestriction.crystallineChar_restrict hΘ hHH hop) hu hP (ew := fun δ => e δ + ((p ^ K : ℕ) : ℤ) * d δ + n * i)
    (fun _ => rfl) hr1 hΘn hun
  obtain ⟨F2, hF2, hEF, ρF, ηF, hent, hηe, hrp, hper⟩ := SequenceMemberLimit.member hW hBig hrd hE'F
    (CrystallineDataRestriction.refPt_res hr hHH hop) hcr hi1 (by omega) hew k hk
  refine ⟨F2, hF2, hEF, _, hrp, fun h hh a b => ?_, hper⟩
  simp only [twistedExteriorPower₂, Matrix.smul_apply, smul_eq_mul]
  exact WedgeCloseness.norm_twisted_compound_sub_le _ _ _ _ (pow_nonneg (norm_nonneg _) _)
    (fun a' b' => by rw [hent h hh]; exact hV h hh a' b') (by rw [hηe h]; exact hcl h hh) a b

end
end ApproximatingSequenceMember
end PeriodModule
end
section

open PadicHodge Filter

namespace PeriodModule
namespace FinitePeriodLimit
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem lim2 (hW : WCrisK1 p) (hPL : PerLimE p) (hCL : CrystallineCharacterLaws p) (hD : PhiModuleTheory.T.DeRhamBasisLaws p) (hF : CyclotomicCharacterFrobenius.CyclotomicCrystallineFrobenius p)
    (hL : EichlerShimuraIwahori.Laws p) {E E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E']
    {H H' : Subgroup (Γ p)} {f m m' : ℕ} {T : Finset (Γ p)} {π : Γ p → Qp p} (hEmb : Classicality.EmbeddingRepresentatives H f T π)
    (hHH : H' ≤ H) (hrd : RDx H' f) (hEE' : E ≤ E') (hBig : Big H' E')
    {ρ : Γ p → Matrix (Fin m) (Fin m) (OE E')} {ρ' : Γ p → Matrix (Fin m') (Fin m') (OE E')}
    (hρ : Rp H' ρ) (hρ' : Rp H' ρ') {η : Γ p → (OE E')ˣ} {A : Qp p} {e : Γ p → ℤ} (hη : Classicality.IsCrystallineCharacter H' f η A e)
    {i g : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) {j n : ℤ} {M₀ M₁ : ℕ} {Θ : Γ p → (OE E)ˣ}
    {w s : Γ p → Fin (m + m') → ℤ}
    (hΘ : Classicality.IsCrystallineCharacter H f Θ (∏ δ ∈ T, π δ ^ ((M₀ : ℤ) * ((M₁ : ℤ) * partialWeightSum (s δ) i)))
      (fun δ => (M₀ : ℤ) * ((M₁ : ℤ) * partialWeightSum (s δ) i)))
    (hΘ2 : ∀ h ∈ H, (p : OE E) ^ 2 ∣ ((Θ h : (OE E)ˣ) : OE E) - 1)
    {A' : ℕ → Qp p} (hLim : Classicality.LimPts H f T π m (M₀ * M₁) (twistedBlockSum n j ρ ρ') w s A')
    (hA' : A' i = (((p : Qp p) ^ f) ^ n) ^ i * A)
    (hw : ∀ δ, e δ + n * i ≤ g + partialWeightSum (w δ) i) {k : Sg E' → ℕ}
    (hk : ∀ δ σ, Cmp δ σ → (k σ : ℤ) ≤ g + partialWeightSum (w δ) i - n * i - e δ) :
    HasPer H' (twistedExteriorPower₂ i (FirstBlockPeriod.blk ρ ρ' j) η) (AlgHom.id ℤ_[p] (OE E')) g k := by
  obtain ⟨r, kk, α, hkk, hRef, hconv, hprod⟩ := hLim
  have hop : IsOpen (H' : Set (Γ p)) := hη.1.op
  have hAne : A ≠ 0 := SequenceMemberLimit.ne_zero_of_frobeniusMatrix_scalar₂ hη.2.2.1
  have hp0 : (p : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  set q : Qp p := (((p : Qp p) ^ f) ^ n) ^ i with hq
  have hq0 : q ≠ 0 := pow_ne_zero _ (zpow_ne_zero _ (pow_ne_zero _ hp0))
  set P : ℕ → Qp p := fun t => ∏ l : Fin (m + m'), if l.val < i then α t l else 1 with hP
  set Pi : ℕ → Qp p := fun t => ∏ δ ∈ T, π δ ^ (((M₀ * M₁ * p ^ kk t : ℕ) : ℤ) * partialWeightSum (s δ) i) with hPi
  set cc : ℕ → Qp p := fun t => P t / Pi t / (A * q) with hcc
  have tcc : Tendsto cc atTop (nhds 1) := by
    have := (hprod i him).div_const (A * q)
    rwa [hA', mul_comm q A, div_self (mul_ne_zero hAne hq0)] at this
  obtain ⟨t₀, ht₀⟩ := CrystallineDataRestriction.unr_ex hL hop hrd
  have ex : ∀ N : ℕ, ∃ t, N + 1 ≤ kk t ∧ ‖cc t - 1‖ ≤ ‖(p : Qp p)‖ ^ (t₀ * (N + 1)) ∧
      ∀ h ∈ H, ∀ a b, ‖(r t h).val a b - twistedBlockSum n j ρ ρ' h a b‖ ≤ ‖(p : Qp p)‖ ^ (N + 1) := by
    intro N
    have e2 : ∀ᶠ t in atTop, ‖cc t - 1‖ ≤ ‖(p : Qp p)‖ ^ (t₀ * (N + 1)) :=
      (tcc.eventually (Metric.closedBall_mem_nhds 1 (pow_pos SequenceMemberLimit.norm_p_pos _))).mono
        fun t ht => by simpa [dist_eq_norm] using ht
    exact ((hkk.eventually_ge_atTop (N + 1)).and
      (e2.and (hconv _ (pow_pos SequenceMemberLimit.norm_p_pos (N + 1))))).exists
  choose tt htt using ex
  have key : ∀ N : ℕ, ∃ (F : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] F) (hEF : E' ≤ F)
      (R : Γ p → Matrix (Sub (m + m') i) (Sub (m + m') i) (OE F)), Rp H' R ∧
      (∀ h ∈ H', ∀ a b, ‖((R h a b : OE F) : Qp p) - ((twistedExteriorPower₂ i (FirstBlockPeriod.blk ρ ρ' j) η h a b : OE E') : Qp p)‖ ≤
        ‖(p : Qp p)‖ ^ (N + 1)) ∧
      HasPer H' R (AlgHom.id ℤ_[p] (OE F)) g (fun σ' => k (σ'.comp (IntermediateField.inclusion hEF))) := by
    intro N
    obtain ⟨h1, h2, h3⟩ := htt N
    obtain ⟨E₁, hE₁, u, hu, hun⟩ := ht₀ (N + 1) (by omega) (cc (tt N)) h2
    have hPi0 : Pi (tt N) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun δ hδ => zpow_ne_zero _ (SequenceMemberLimit.pi_ne hEmb hδ)
    have hB : (∏ δ ∈ T, π δ ^ ((M₀ : ℤ) * ((M₁ : ℤ) * partialWeightSum (s δ) i))) ^ ((p ^ kk (tt N) : ℕ) : ℤ) =
        Pi (tt N) := by
      rw [← Finset.prod_zpow]
      refine Finset.prod_congr rfl fun δ _ => ?_
      rw [← zpow_mul]
      congr 1
      push_cast
      ring
    have hfr : A * (∏ δ ∈ T, π δ ^ ((M₀ : ℤ) * ((M₁ : ℤ) * partialWeightSum (s δ) i))) ^ ((p ^ kk (tt N) : ℕ) : ℤ) *
        cc (tt N) * (((p : Qp p) ^ f)⁻¹) ^ (-(n * i)) = P (tt N) := by
      have eq : (((p : Qp p) ^ f)⁻¹) ^ (-(n * i)) = q := by
        rw [hq, inv_zpow', neg_neg, zpow_mul, zpow_natCast]
      rw [hB, eq, hcc]
      field_simp
    have hwt : ∀ δ, partialWeightSum (fun l => w δ l + ((M₀ * M₁ : ℕ) : ℤ) * (p : ℤ) ^ kk (tt N) * s δ l) i =
        partialWeightSum (w δ) i + ((M₀ * M₁ : ℕ) : ℤ) * (p : ℤ) ^ kk (tt N) * partialWeightSum (s δ) i := fun δ => SequenceMemberLimit.initialSum_add_mul _ _ _ _
    obtain ⟨F, hF', hEF, R, hR, hcl, hper⟩ := ApproximatingSequenceMember.member2 (g := g) (N := N) (i := i) (n := n) hW hCL hD hF hHH hrd hEE' hBig hη hi1 him hΘ hΘ2
      hu hun h1 (hRef (tt N)) hfr (fun δ => by rw [hwt δ]; push_cast; linarith [hw δ]) (k := k)
      (fun δ σ hc => by have := hk δ σ hc; rw [hwt δ]; push_cast; linarith)
      (V₀ := cyclotomicTwist₂ (-n) (FirstBlockPeriod.blk ρ ρ' j)) (fun h hh a b => h3 h (hHH hh) a b)
    refine ⟨F, hF', hEF, R, hR, fun h hh a b => ?_, hper⟩
    rw [← CrystallineDataRestriction.wedge_cyclotomicTwist i n (FirstBlockPeriod.blk ρ ρ' j) η h]
    exact hcl h hh a b
  choose F hF' hEF R hR hclose hper using key
  exact hPL (Sub (m + m') i) H' E' (twistedExteriorPower₂ i (FirstBlockPeriod.blk ρ ρ' j) η) F hEF R (fun N => ‖(p : Qp p)‖ ^ (N + 1)) g k
    hBig (FirstBlockPeriod.isContinuousRep_exteriorPowerTwist i (FirstBlockPeriod.isContinuousRep_blockSum_twist j hρ hρ') hη.1) hR
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) SequenceMemberLimit.norm_natCast_p_lt_one₂).comp (tendsto_add_atTop_nat 1))
    hclose hper

end
end FinitePeriodLimit

theorem perFin2_of (p : ℕ) [Fact p.Prime] (hW : WCrisK1 p) (hPL : PerLimE p) (h2 : W2m p) (hCL : CrystallineCharacterLaws p)
    (hCD : ChrDir p) (hD : PhiModuleTheory.T.DeRhamBasisLaws p) (hF : CyclotomicCharacterFrobenius.CyclotomicCrystallineFrobenius p) (hL : EichlerShimuraIwahori.Laws p) : PerFin2 p := by
  intro E _ H f T π hBig hEmb hπ
  obtain ⟨M₀, hM₀, hΘ⟩ := hCD E H f 2 T π hBig hEmb hπ
  refine ⟨M₀, hM₀, ?_⟩
  intro m m' H' E' _ ρ ρ' η A e g i hHH hrd hEE' hBig' hρ hρ' hi1 him hη
  obtain ⟨Z, hZ⟩ := h2 E' H' m m' i g ρ ρ' η (fun _ => 0) hBig' hρ hρ' hη.1
  refine ⟨Z, fun j hj n M w s A' k hM hs hLim hA' hw hk => ?_⟩
  obtain ⟨M₁, rfl⟩ := hM
  obtain ⟨Θ, hΘc, hΘ2⟩ := hΘ (fun δ => (M₁ : ℤ) * partialWeightSum (s δ) i) (fun δ δ' h => by simp only [hs δ δ' h])
  obtain ⟨x, hx, hx0⟩ := FinitePeriodLimit.lim2 hW hPL hCL hD hF hL hEmb hHH hrd hEE' hBig' hρ hρ' hη hi1 him hΘc hΘ2
    hLim hA' hw hk
  have h0 := hZ j hj x (FirstBlockPeriod.per_mono hx fun _ => Nat.zero_le _)
  exact ⟨_, FirstBlockPeriod.per_res ρ ρ' η k j x hx h0, FirstBlockPeriod.per_res_ne x hx0 h0⟩

end PeriodModule
end
