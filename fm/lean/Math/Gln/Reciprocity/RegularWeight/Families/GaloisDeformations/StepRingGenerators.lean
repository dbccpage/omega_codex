import Gln.Reciprocity.RegularWeight.Families.WeightChange.LiftingRingDerivations
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.UnramifiedPowers
import Gln.Reciprocity.RegularWeight.Families.WeightChange.DilatedPowerSeries
import Gln.Reciprocity.RegularWeight.Families.WeightChange.FramedBlocks
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.RefinedLimits
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.PeriodLimit
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.DeRhamRestriction
import Gln.Reciprocity.RegularWeight.Families.WeightChange.CurveFamilies
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.TangentBound
import Gln.Reciprocity.RegularWeight.Families.RefinedPoints.LocalLimitInvariance
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.CoboundaryLattice
import Gln.Reciprocity.RegularWeight.Families.WeightChange.DiscDensity
import Gln.Reciprocity.RegularWeight.Families.WeightChange.StepRing
import Gln.Reciprocity.RegularWeight.Families.WeightSteps.StepRing
import Gln.Reciprocity.RegularWeight.Families.GaloisDeformations.StepRingBasePoints
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.BaseAndSteps
import Gln.Reciprocity.RegularWeight.Families.GaloisDeformations.RefinedLimitFlag
import Gln.Reciprocity.RegularWeight.Families.GaloisDeformations.EndpointWeights
section

open PadicHodge IsLocalRing

namespace PeriodModule

theorem jEta_of (p : ℕ) [Fact p.Prime] (hEta : EtaAll p) (hPow : FractionalUnitPower p) : CharacterFamilyUnramifiedPart p := by
  intro E _ A k P j f a r ϖ sc η₀ Θ w σ y hInd hk hR hU hsc hη₀ hΘ hη₀b hΘb hw hσ hy
  obtain ⟨κ₀, hκ⟩ := hsc
  obtain ⟨I, hI⟩ : ∃ I : Ideal A.R, I = Ideal.span {algebraMap (LocalLiftingRing.OE E) A.R ϖ ^ 1} := ⟨_, rfl⟩
  have hσI : ∀ l, σ l ∈ I := fun l => by rw [hI]; exact Ideal.mul_le_left (hσ l)
  have hyI : y ∈ I := by rw [hI]; exact Ideal.mul_le_left hy
  obtain ⟨σ', hσ'⟩ : ∃ σ' : Fin r → A.R, σ' = fun l => algebraMap (LocalLiftingRing.OE E) A.R κ₀ * σ l := ⟨_, rfl⟩
  have hσ'I : ∀ l, σ' l ∈ I := fun l => by rw [hσ']; exact I.mul_mem_left _ (hσI l)
  choose W hW1 hWD hWx using fun l => hPow E A a (w l) (σ' l) (hw l)
  obtain ⟨Wt, hWt⟩ : ∃ Wt : A.Rˣ, Wt = ∏ l, W l := ⟨_, rfl⟩
  have hWtI : ((Wt : A.Rˣ) : A.R) - 1 ∈ I := hWt ▸ DerivationOfProducts.prod_sub_one_mem I W fun l => by
    obtain ⟨c, hc⟩ := hW1 l
    rw [hc]
    exact I.mul_mem_right _ (I.mul_mem_left _ (hσ'I l))
  obtain ⟨z, hz⟩ : ∃ z : A.R, z = (1 + y) * ((Wt⁻¹ : A.Rˣ) : A.R) := ⟨_, rfl⟩
  have hzI : z - 1 ∈ I := by
    have e : z - 1 = ((Wt⁻¹ : A.Rˣ) : A.R) * (y - ((Wt : A.R) - 1)) := by
      rw [hz]
      have := Units.inv_mul Wt
      linear_combination this
    rw [e]
    exact I.mul_mem_left _ (I.sub_mem hyI hWtI)
  subst hI
  obtain ⟨η, hm, hc, hϖ, hD, hev⟩ := hEta E A k P j f a 1 r ϖ η₀ Θ σ' z hInd hk hR le_rfl hU hη₀ hΘ
    (by simpa only [pow_one] using hη₀b) hΘb hσ'I hzI
  have hxs : ∀ (E' : PadicCoeffField p) (x : A.R →+* PadicHodge.OE E') (n : Fin r → ℤ), IsIdentityOnIntegers x →
      (∀ l, ((x (σ l) : PadicHodge.OE E') : Qp p) = ((sc : LocalLiftingRing.OE E) : Qp p) * n l) →
      ∀ l, ((x (σ' l) : PadicHodge.OE E') : Qp p) = (p : Qp p) ^ a * n l := by
    intro E' x n hO hxσ l
    have e1 : ((x (σ' l) : PadicHodge.OE E') : Qp p) =
        ((x (algebraMap (LocalLiftingRing.OE E) A.R κ₀) : PadicHodge.OE E') : Qp p) * ((x (σ l) : PadicHodge.OE E') : Qp p) := by
      simp only [hσ', map_mul, MulMemClass.coe_mul]
    rw [e1, hO, hxσ l, ← mul_assoc]
    congr 1
    have := congrArg (fun o : LocalLiftingRing.OE E => (o : Qp p)) hκ
    push_cast at this
    rw [this, mul_comm]
  have hWv : ∀ (E' : PadicCoeffField p) (x : A.R →+* PadicHodge.OE E') (n : Fin r → ℤ), E ≤ E' → FiniteDimensional ℚ_[p] E' →
      IsIdentityOnIntegers x → (∀ l, ((x (σ l) : PadicHodge.OE E') : Qp p) = ((sc : LocalLiftingRing.OE E) : Qp p) * n l) →
      ((x (Wt : A.R) : PadicHodge.OE E') : Qp p) = ∏ l, ((w l : LocalLiftingRing.OE E) : Qp p) ^ n l := by
    intro E' x n hE hfd hO hxσ
    let φ : A.R →+* Qp p := (PadicHodge.OE E').val.toRingHom.comp x
    change φ (Wt : A.R) = _
    rw [hWt, Units.coe_prod, map_prod]
    exact Finset.prod_congr rfl fun l _ => hWx l E' x (n l) hE hfd hO (hxs E' x n hO hxσ l)
  have hEv : ∀ (E' : PadicCoeffField p) (x : A.R →+* PadicHodge.OE E') (n : Fin r → ℤ), E ≤ E' → FiniteDimensional ℚ_[p] E' →
      IsIdentityOnIntegers x → (∀ l, ((x (σ l) : PadicHodge.OE E') : Qp p) = ((sc : LocalLiftingRing.OE E) : Qp p) * n l) →
      ∃ u : Γ p → (PadicHodge.OE E')ˣ, IsUnramifiedCharWithValue₂ (localGaloisComap j k P) f u
        (((x (1 + y) : PadicHodge.OE E') : Qp p) / ∏ l, ((w l : LocalLiftingRing.OE E) : Qp p) ^ n l) ∧ ∀ γ ∈ localGaloisComap j k P,
        ((x ((η (res j γ) : A.Rˣ) : A.R) : PadicHodge.OE E') : Qp p) = (((η₀ γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) *
          (∏ l, (((Θ l γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) ^ n l) * (((u γ : (PadicHodge.OE E')ˣ) : PadicHodge.OE E') : Qp p) := by
    intro E' x n hE hfd hO hxσ
    obtain ⟨u, hu, hηu⟩ := hev E' x n hE hfd hO (hxs E' x n hO hxσ)
    let φ : A.R →+* Qp p := (PadicHodge.OE E').val.toRingHom.comp x
    have hzv : ((x z : PadicHodge.OE E') : Qp p) =
        ((x (1 + y) : PadicHodge.OE E') : Qp p) / ∏ l, ((w l : LocalLiftingRing.OE E) : Qp p) ^ n l := by
      rw [← hWv E' x n hE hfd hO hxσ]
      change φ z = φ (1 + y) / φ (Wt : A.R)
      rw [hz, map_mul, div_eq_mul_inv]
      congr 1
      apply eq_inv_of_mul_eq_one_left
      rw [← map_mul, Units.inv_mul, map_one]
    refine ⟨u, ?_, hηu⟩
    rw [← hzv]
    exact hu
  refine ⟨η, hm, hc, hϖ, ?_, hEv, ?_⟩
  · intro d D hDd hσ0
    have hσ'0 : ∀ l, D (σ' l) = 0 := fun l => by
      simp only [hσ', ← Algebra.smul_def, map_smul, hσ0, smul_zero]
    obtain ⟨h1, h2⟩ := hD d D hDd hσ'0
    refine ⟨h1, fun h => ?_⟩
    have hz0 := h2 h
    have hD1 : D 1 = 0 := DerivationOfProducts.der_one hDd
    have hDW : D ((Wt : A.Rˣ) : A.R) = 0 := by
      rw [hWt, Units.coe_prod]
      exact DerivationOfProducts.der_prod hDd _ _ fun l _ => hWD l d D hDd (hσ'0 l)
    have h1y : 1 + y = z * (Wt : A.R) := by rw [hz, mul_assoc, Units.inv_mul, mul_one]
    have := congrArg D h1y
    rw [hDd, hDW, hz0, map_add, hD1] at this
    simpa using this
  · intro d n hdσ hdy γ hγ
    let x : A.R →+* PadicHodge.OE E := (TorsionFreeQuotientRing.eqv E).toRingHom.comp d.toRingHom
    have hO : IsIdentityOnIntegers (A := A) x := fun o => by
      change ((d (algebraMap (LocalLiftingRing.OE E) A.R o) : LocalLiftingRing.OE E) : Qp p) = o
      rw [d.commutes]
      rfl
    have hxσ : ∀ l, ((x (σ l) : PadicHodge.OE E) : Qp p) = ((sc : LocalLiftingRing.OE E) : Qp p) * ((n l : ℤ) : Qp p) := fun l => by
      change ((d (σ l) : LocalLiftingRing.OE E) : Qp p) = _
      rw [hdσ l]
      push_cast
      rfl
    obtain ⟨u, hu, hηu⟩ := hEv E x (fun l => (n l : ℤ)) le_rfl inferInstance hO hxσ
    have hpr := hWv E x (fun l => (n l : ℤ)) le_rfl inferInstance hO hxσ
    have h1 : ((x (1 + y) : PadicHodge.OE E) : Qp p) = ((x (Wt : A.R) : PadicHodge.OE E) : Qp p) := by
      rw [hpr]
      change ((d (1 + y) : LocalLiftingRing.OE E) : Qp p) = _
      rw [map_add, map_one, hdy, add_sub_cancel]
      push_cast
      simp only [zpow_natCast]
    have hne : ((x (Wt : A.R) : PadicHodge.OE E) : Qp p) ≠ 0 := by
      let φ : A.R →+* Qp p := (PadicHodge.OE E).val.toRingHom.comp x
      change φ (Wt : A.R) ≠ 0
      apply left_ne_zero_of_mul_eq_one (b := φ ((Wt⁻¹ : A.Rˣ) : A.R))
      rw [← map_mul, Units.mul_inv, map_one]
    rw [h1, ← hpr, div_self (hpr ▸ hne)] at hu
    have hu1 := (chrLw p).one E (localGaloisComap j k P) f u inferInstance hR hu γ hγ
    have := hηu γ hγ
    rw [hu1] at this
    simp only [zpow_natCast, Units.val_one, OneMemClass.coe_one, mul_one] at this
    exact this

end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace PeriodModule
open DilationPoints DilatedFamilyExistence DilatedUniversalRing

namespace SquareMapRepresentation
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}

theorem twoIf {α : Type} (d : Fin 2 → α) {y₀ y₁ : α} (h0 : d 0 = y₀) (h1 : d 1 = y₁) (s : Fin 2) :
    d s = if s = 0 then y₀ else y₁ := by
  fin_cases s
  · simpa using h0
  · simpa using h1

theorem sq_map {m : ℕ} {R₀ Rp Rs Rt : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {f : Rp.R →ₐ[LocalLiftingRing.OE E] R₀.R} {ιs : Rp.R →ₐ[LocalLiftingRing.OE E] Rs.R}
    {ιR : R₀.R →ₐ[LocalLiftingRing.OE E] Rt.R} {ft : Rs.R →ₐ[LocalLiftingRing.OE E] Rt.R} (h : ft.comp ιs = ιR.comp f)
    (Y : GL (Fin m) (LocalLiftingRing.OE E)) (b : Bool) (M : FramedDeformation.BlockMatrix₃ m Rp.R) :
    (frB Rs Y b (M.map ιs)).map ft = (frB R₀ Y b (M.map f)).map ιR := by
  have e : (M.map ιs).map ft = (M.map f).map ιR := by
    ext s t
    exact congrArg (fun φ : Rp.R →ₐ[LocalLiftingRing.OE E] Rt.R => φ (M s t)) h
  rw [framedBlock_map, framedBlock_map, e]

theorem rhoEx (hR : FramedBlocksOfUniversalLocalFamily p) [FiniteDimensional ℚ_[p] E] {m : ℕ} (D : FramedDeformation.GlobalLiftingData p E m) {Em Tp : Type}
    (Pd : ChangeOfWeight.PlacesOverPData p m D.R₀.R Em Tp) (eV : Pd.V ≃ D.PlacesAboveResidueChar₂ × Bool) (Yc : Pd.V → GL (Fin m) (LocalLiftingRing.OE E))
    (hk : Pd.k = D.L) (hPv : ∀ v, Pd.P v = (eV v).1.1.1)
    (hρ : ∀ v, ∀ h ∈ loc D.L (Pd.P v), Pd.ρ v h = frB D.R₀ (Yc v) (eV v).2 (D.ρ (Sum.inl (eV v).1.1) h))
    {Rp Rs Rt : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {ρp : D.PlacesAboveResidueChar₂ → G → FramedDeformation.BlockMatrix₃ m Rp.R} {f : Rp.R →ₐ[LocalLiftingRing.OE E] D.R₀.R} (hAt : D.AtL Rp ρp f)
    {ιs : Rp.R →ₐ[LocalLiftingRing.OE E] Rs.R} {ιR : D.R₀.R →ₐ[LocalLiftingRing.OE E] Rt.R} {ft : Rs.R →ₐ[LocalLiftingRing.OE E] Rt.R}
    (hft : ft.comp ιs = ιR.comp f) (𝔞 : Ideal Rs.R)
    (h𝔞 : ∀ i : D.PlacesAboveResidueChar₂, ∀ h ∈ loc D.L i.1.1, ∀ s t, ιs ((ρp i h - 1) s t) ∈ 𝔞) :
    ∃ ρs : Pd.V → G → Matrix (Fin m) (Fin m) Rs.R,
      (∀ v, ∀ g ∈ loc Pd.k (Pd.P v), ∀ g' ∈ loc Pd.k (Pd.P v), ρs v (g * g') = ρs v g * ρs v g') ∧ (∀ v, ρs v 1 = 1) ∧
      (∀ v, ∀ K : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ h ∈ loc Pd.k (Pd.P v), h ∈ Gal N → ∀ s t,
        (ρs v h - 1) s t ∈ maximalIdeal Rs.R ^ K) ∧
      (∀ v, ∀ h ∈ loc Pd.k (Pd.P v), ∀ s t, (ρs v h - 1) s t ∈ 𝔞) ∧
      (∀ (d : FramedDeformation.OPt Rs) (Dr : Rs.R →ₗ[LocalLiftingRing.OE E] Qp p), DerAt d Dr →
        (∀ v, ∀ h ∈ loc Pd.k (Pd.P v), ∀ s t, Dr (ρs v h s t) = 0) → ∀ x, Dr (ιs x) = 0) ∧
      ∀ v, ∀ h ∈ loc Pd.k (Pd.P v), (ρs v h).map ft = (Pd.ρ v h).map ιR := by
  have hloc : ∀ v, loc Pd.k (Pd.P v) = loc D.L (eV v).1.1.1 := fun v => by rw [hk, hPv]
  have hloc' : ∀ v, loc D.L (Pd.P v) = loc D.L (eV v).1.1.1 := fun v => by rw [hPv]
  simp only [hloc]
  simp only [hloc'] at hρ
  obtain ⟨r1, r2, r3, r4, r5⟩ := hR E m D.pol D.L D.a D.R' D.PlacesAboveResidueChar₂ Pd.V (fun P => P.1.1) eV Yc Rp Rs ρp ιs 𝔞
    (fun v h => frB Rs (Yc v) (eV v).2 ((ρp (eV v).1 h).map ιs)) hAt.1 (fun _ _ => rfl) h𝔞
  refine ⟨_, r1, r2, r3, r4, r5, fun v h hh => ?_⟩
  rw [hρ v h hh, ← hAt.2 (eV v).1 h hh]
  exact sq_map hft _ _ _

end SquareMapRepresentation

open SquareMapRepresentation in
theorem dilatedRingExistence_parts (p : ℕ) [Fact p.Prime] (hJ : DepthOneDilationExists p) (hG : JCg p) (hE : CharacterFamilyUnramifiedPart p) (hR : FramedBlocksOfUniversalLocalFamily p) (hT : DilatedRingTangentBound p)
    (hN : UniversalityNearIntegralPoint p) (hC : DilCong p) (hS : StepLocG p) : DilatedRingExistence p := by
  intro E _ m D Em Tp Pd eV Yc r ϖ sc a c g IsB kB IsA lo hi nB blk θ ρe ηe ew₀ u₀ Θ eΘ wΘ ν₀ dir n₁ wt ew Φ y₀ y₁ yS
    hD _ hU hP hk hPv hρ _ hex eq_zero_of_refineMap_eq_zero_of_cocycle _ hu0 hsc hsc2 hc hθ hρe0 hρe1 hη0 hη1 _ hΘ hw hB _ _ hy hoff hgen hS0 hS1 hAt
  by_contra hcon
  have hρ' : ∀ v, ∀ h ∈ loc D.L (Pd.P v), Pd.ρ v h = frB D.R₀ (Yc v) (eV v).2 (D.ρ (Sum.inl (eV v).1.1) h) := hρ
  obtain ⟨hy1, hy1S⟩ := hG E m D Em Tp Pd eV Yc ϖ sc a c nB blk θ ρe y₀ y₁ yS hD hU hP hk hPv hρ' hsc hsc2 hc
    (fun v b => (hθ v b).2) (fun v => (hρe0 v).2.2) hρe1 hy hoff hS0 hS1 hAt
  obtain ⟨Rp, ρp, f, hAt⟩ := hAt
  have hsc1 : sc ∈ FramedDeformation.spanAlgebraMapPow ϖ (c + 1) (LocalLiftingRing.OE E) := CongruentPairPoints.spanAlgebraMapPow_le_of_le₃ ϖ (by omega) hsc2
  have hpa : ∀ z : LocalLiftingRing.OE E, (p : LocalLiftingRing.OE E) ^ (a + 2) ∣ z → z ∈ FramedDeformation.spanAlgebraMapPow ϖ (c + 1) (LocalLiftingRing.OE E) := fun z hz =>
    Ideal.mem_of_dvd _ ((hsc.trans (pow_dvd_pow _ (by omega))).trans hz) hsc1
  let x₁ : Fin r ⊕ Pd.V × Fin m → LocalLiftingRing.OE E := Sum.elim (fun l => sc * (n₁ l : LocalLiftingRing.OE E))
    fun q => (fun v i => ∏ l, wΘ v i l ^ n₁ l - 1) q.1 (q.2.val + 1)
  have hx₁ : ∀ k, x₁ k ∈ FramedDeformation.spanAlgebraMapPow ϖ (c + 1) (LocalLiftingRing.OE E) := by
    rintro (l | ⟨v, i⟩)
    · exact Ideal.mul_mem_right _ _ hsc1
    · exact prod_sub_one _ _ _ fun l => hpa _ (hw v _ l (by omega) i.2).2
  obtain ⟨Rs, Rt, ιs, ιR, Xs, X, ft, dg, d₀, hRs, hRt, hft1, hft2, hdX, hd0, hd1, hdS, hcg⟩ :=
    rings hJ hC (Fin r ⊕ Pd.V × Fin m) (fun P : D.PlacesAboveResidueChar₂ => loc D.L P.1.1) (fun P => D.ρ (Sum.inl P.1)) ρp f hAt.2 hU hc
      y₀ y₁ yS x₁ hx₁ hS0 hS1 hy1 hy1S
  have hYft : ∀ v i, ft (yCoord Xs v i) = yCoord X v i := yOf_map Xs X ft (map_zero ft) hft2
  have hdY : ∀ v i, 1 ≤ i → i ≤ m → dg 0 (yCoord X v i) = 0 ∧ dg 1 (yCoord X v i) = ∏ l, wΘ v i l ^ n₁ l - 1 ∧
      d₀ (yCoord X v i) = 0 := fun v i h1 h2 => by
    refine ⟨?_, ?_, ?_⟩
    · simp only [yCoord, dif_pos (And.intro h1 h2), (hdX _).1]
    · rw [yOf_map X x₁ (dg 1) (map_zero _) fun k => (hdX k).2.1]
      exact yOf_elim _ (fun v i => ∏ l, wΘ v i l ^ n₁ l - 1) v h1 h2
    · simp only [yCoord, dif_pos (And.intro h1 h2), (hdX _).2.2]
  obtain ⟨ρs, r1, r2, r3, r4, r5, hρft⟩ := rhoEx hR D Pd eV Yc hk hPv hρ' hAt hft1
    (Ideal.span {algebraMap (LocalLiftingRing.OE E) Rs.R ϖ ^ 1}) fun i h hh s t => Ideal.mul_le_left (hRs.memS _ ⟨i, h, hh, s, t, rfl⟩)
  have hdy : ∀ s : Fin 2, (dg s).comp ιR = if s = 0 then y₀ else y₁ := twoIf (fun s => (dg s).comp ιR) hd0 hd1
  obtain ⟨η, J, f1, f2, f3, f4⟩ := famEx hE hS Pd Rs ρs (fun l => Xs (Sum.inl l)) (yCoord Xs) (fun s => (dg s).comp ft)
    ϖ sc a g IsB kB IsA lo hi ρe ηe Θ wΘ n₁ wt ew hU hP hsc hη0 hη1 hΘ (fun v i l h1 h2 => (hw v i l h1 h2).2) hB
    r1 r2 r3 r4 (fun l => hRs.memX _) (yOf_mem Xs _ hRs.memX) (fun v i h => yOf_out Xs v h)
    (fun s Dr hDr h1 h2 h3 => hRs.der _ Dr hDr (r5 _ Dr hDr h1) (by
      rintro (l | ⟨v, i⟩)
      · exact h2 l
      · rw [← yOf_succ Xs v i]; exact h3 v _))
    (fun s v γ hγ x y => by
      have e1 := congrFun (congrFun (hy s v γ hγ) x) y
      have e2 := congrFun (congrFun (hρft v _ hγ) x) y
      simp only [Matrix.map_apply] at e1 e2
      rw [← e1, ← apply_ite DFunLike.coe, ← hdy s, AlgHom.comp_apply, AlgHom.comp_apply, e2])
    (fun l => by
      simp only [AlgHom.comp_apply, hft2]
      exact ⟨(hdX _).1, (hdX _).2.1⟩)
    (fun v i h1 h2 => by
      simp only [AlgHom.comp_apply, hYft]
      exact ⟨(hdY v i h1 h2).1, (hdY v i h1 h2).2.1⟩)
  obtain ⟨bR, b1, b2, b3⟩ := exists_multiplicative_extension Pd hex eq_zero_of_refineMap_eq_zero_of_cocycle
    fun v i => algebraMap (LocalLiftingRing.OE E) Rt.R (u₀ (Pd.tU v i)) * (1 + yCoord X v i)
  let eY := (Fintype.equivFin (Pd.V × Fin m)).symm
  obtain ⟨⟨cY, u1⟩, u2⟩ := hN E D.R₀ Rt _ (Fin r) (Pd.V × Fin m) ιR X ϖ (fun q => u₀ (Pd.tU q.1 q.2.succ))
    (fun q => bR (Pd.tU q.1 q.2.succ)) hU hRt (fun q => hu0 q.1 q.2.succ) (fun q => by
      rw [Fin.val_succ, b3 q.1 _ (by omega) q.2.2, yOf_succ])
  refine hcon ⟨Rt, ιR, fun l => X (Sum.inl l), yCoord X, fun v i h => Units.map ft.toRingHom.toMonoidHom (η v i h), bR, dg, d₀,
    J.map ft, _, fun j => Pd.tU (eY j).1 (eY j).2.succ, cY, fun l => hRt.memX _, yOf_mem X _ hRt.memX,
    fun v i h => yOf_out X v h, fun l => hdX (Sum.inl l), hdY, hd0, hd1, hdS, hcg, b1, b2, b3, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, eY, fun _ => rfl⟩ <;> beta_reduce <;> clear hcon
  · intro B φ σv yv htf hφ hσ hyv hy0
    refine univ hRt B φ σv yv htf ?_ hσ hyv hy0
    rintro _ ⟨P, h, hh, s, t, rfl⟩
    exact hφ P h hh s t
  · intro v i
    rw [← hk]
    refine ⟨fun x hx y hy => by rw [(f1 v i).1 x hx y hy, map_mul], fun K => ?_⟩
    obtain ⟨N, hN1, hN2⟩ := (f1 v i).2 K
    refine ⟨N, hN1, fun h hh hh' => ?_⟩
    have := map_pow ft K (hN2 h hh hh')
    rwa [map_sub, map_one] at this
  · intro v i E' x n hE' fd hO hx
    obtain ⟨u, hu1, hu2⟩ := f2 v i E' (x.comp (ft : Rs.R →+* Rt.R)) n hE' fd
      (fun o => by rw [← hO o, RingHom.comp_apply, AlgHom.coe_toRingHom, AlgHom.commutes])
      (fun l => by rw [← hx l, RingHom.comp_apply, AlgHom.coe_toRingHom, hft2])
    refine ⟨u, ?_, hu2⟩
    have e : (x.comp (ft : Rs.R →+* Rt.R)) (1 + yCoord Xs v i) = x (1 + yCoord X v i) := by
      rw [RingHom.comp_apply, AlgHom.coe_toRingHom, map_add ft, map_one, hYft]
    rwa [e] at hu1
  · intro s
    refine hT E m D Rp Rs Rt ρp f ιs ιR ft _ Xs r _ (fun l => Xs (Sum.inl l)) (fun l => X (Sum.inl l)) J (dg s) y₀ hD hAt
      hft1 (fun l => hft2 _) (fun Dr hDr h1 h2 => hRt.der _ Dr hDr h1 fun k => hft2 k ▸ h2 k) hgen
      (fun P hPp h hh => ?_) (f3 s)
    rw [hdy s]
    split_ifs
    · rfl
    · exact hoff (Sum.inl P) (fun P' hP' => by cases hP'; exact hPp) h hh
  · intro B φ hdom hX
    rw [Ideal.map_le_iff_le_comap]
    refine f4 B (φ.comp ft) hdom fun b hb => ?_
    obtain ⟨y, hy1, hy2⟩ := hX b hb
    refine ⟨y, hy1, fun v => ?_⟩
    have := hy2 v
    rw [← hk] at this
    exact isPeriodDeRhamPoint_comp ft (hP.ind v) hP.fd (r1 v) (r2 v) (hρft v) this
  · intro s B φ σv uv _ h1 h2 h3
    obtain ⟨v, hv1, hv2, hv3⟩ := u1 (dg s) B φ σv (fun q => uv (eY.symm q)) h1 h2
      (fun q => by simpa only [Equiv.apply_symm_apply] using h3 (eY.symm q))
    exact ⟨v, hv1, hv2, fun j => by simpa only [Equiv.symm_apply_apply] using hv3 (eY j)⟩
  · intro B v v' htf h1 h2 h3
    exact u2 B v v' htf h1 h2 fun q => by simpa only [Equiv.apply_symm_apply] using h3 (eY.symm q)
  · intro B x hx
    obtain ⟨v, hv1, hv2⟩ := hRt.triv B x (by
      rintro _ ⟨P, h, hh, s, t, rfl⟩
      exact hx P h hh s t)
    refine ⟨v, hv1, fun C s hs => hv2 d₀ (fun k => (hdX k).2.2) ?_ C s (by rw [hdS]; exact hs)⟩
    rintro _ ⟨P, h, hh, s', t, rfl⟩
    have := hS1 P h hh s' t
    rwa [← hdS] at this

end PeriodModule
end
section

namespace PeriodModule

theorem dilatedRingExistence_of (p : ℕ) [Fact p.Prime] (h1 : DilationExists p) (h2 : LocDer p) (h3 : DilCong p) (h4 : StepLocG p)
    (h5 : TanAdd p) (h6 : EtaAll p) (h7 : FractionalUnitPower p) (h8 : TangentBoundFixedParameters p) (h9 : FramedDeformation.T.TanBd) : DilatedRingExistence p :=
  dilatedRingExistence_parts p (jDil_of p h1) (jCg_holds p) (jEta_of p h6 h7) (jRho_of p h2) (jTan_of p h5 h9 h8) (jUni_holds p) h3 h4

end PeriodModule
end
section

open scoped Matrix
open PadicHodge

namespace PeriodModule
namespace WeightNormalizationNonzero
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem sw_wtN_eq_add_sum {Em : Type} {m r : ℕ} (ν₀ : Em → Fin m → ℤ) (dir : Fin r → Em → Fin m → ℤ) (n : Fin r → ℕ)
    (e : Em) (i : ℕ) :
    partialWeightSum (fun b : Fin m => ChangeOfWeight.wtN ν₀ dir n e b.rev) i =
      partialWeightSum (fun b : Fin m => ν₀ e b.rev) i + ∑ l, (n l : ℤ) * partialWeightSum (fun b : Fin m => dir l e b.rev) i := by
  simp only [partialWeightSum, ChangeOfWeight.wtN, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp

theorem pi_ne {H : Subgroup (Γ p)} {f : ℕ} {T : Finset (Γ p)} {π : Γ p → Qp p} (h : Classicality.EmbeddingRepresentatives H f T π) :
    ∀ δ ∈ T, π δ ≠ 0 := by
  intro δ hδ h0
  have e := h.abs δ hδ
  rw [h0, norm_zero, zero_pow (Finset.card_ne_zero_of_mem hδ)] at e
  have hp : (p : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  exact pow_ne_zero f (norm_ne_zero_iff.2 hp) e.symm

theorem w_ne {E : PadicCoeffField p} (w : LocalLiftingRing.OE E) (k : ℕ) (hk : 1 ≤ k) (h : (p : LocalLiftingRing.OE E) ^ k ∣ w - 1) :
    ((w : LocalLiftingRing.OE E) : Qp p) ≠ 0 := by
  intro h0
  have hw : w = 0 := Subtype.ext h0
  rw [hw, zero_sub] at h
  have e := LocalLiftingRing.norm_of_dvd h
  push_cast at e
  rw [norm_neg, norm_one, norm_pow] at e
  have : ‖(p : Qp p)‖ ^ k < 1 := pow_lt_one₀ (norm_nonneg _) LocalLiftingRing.norm_l (by omega)
  linarith

theorem prod_mul_div_eq_aU_wtN {m r : ℕ} {R Em Tp : Type} [CommRing R] (Pd : ChangeOfWeight.PlacesOverPData p m R Em Tp) (v : Pd.V) (i : ℕ)
    (ν₀ : Em → Fin m → ℤ) (dir : Fin r → Em → Fin m → ℤ) (n : Fin r → ℕ) (u₀ uX : Tp → Qp p)
    (w : Fin r → Qp p) (hw : ∀ l, w l ≠ 0) (X : Qp p) (hπ : ∀ δ ∈ Pd.T v, Pd.π v δ ≠ 0)
    (hU : uX (Pd.tU v i) = u₀ (Pd.tU v i) * X) :
    Pd.aU ν₀ u₀ v i * (∏ l, (w l * ∏ δ ∈ Pd.T v, Pd.π v δ ^ partialWeightSum (fun b : Fin m => dir l (Pd.em v δ) b.rev) i) ^ (n l : ℤ)) *
      (X / ∏ l, w l ^ (n l : ℤ)) = Pd.aU (ChangeOfWeight.wtN ν₀ dir n) uX v i := by
  unfold ChangeOfWeight.PlacesOverPData.aU
  rw [hU]
  simp_rw [sw_wtN_eq_add_sum]
  exact FrobeniusProductIdentity.frob_id _ _ _ _ _ hπ _ _ _ hw n

end
end WeightNormalizationNonzero
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

namespace PeriodModule
noncomputable section

theorem periodPointLaw_of (p : ℕ) [Fact p.Prime] (hX : PeriodModule.PeriodPointLimitWithDegree p) (hCL : PeriodModule.CrystallineCharacterLaws p) (hF : PeriodModule.FinPtEx p) :
    PeriodModule.PeriodPointLaw p := by
  intro E _ m D Em Tp Pd eV Yc r ϖ sc a c g IsB kB IsA lo hi nB blk θ ρe ηe ew₀ u₀ Θ eΘ wΘ ν₀ dir n₁ wt ew Φ
    y₀ y₁ yS hD polarization_condition hU hPd hk hP hρ htU hex eq_zero_of_refineMap_eq_zero_of_cocycle hMU hu0 hsc hsc2 hc hθ hρe0 hρe1 hηe0 hηe1 hCr0 hΘ hCrΘ hBase
    hK hΦ hy hw hOne hyS hySp hLoc Rt ιR σR Y η bR dg d₀ hF1 n y x β hLR hβ hβc hσ v
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hbRY, -, -, hηv⟩ := hF1
  obtain ⟨E₁, x₁, hE1, hFin, hOv⟩ := hF E Rt x
  have hE₁ : FiniteDimensional ℚ_[p] E₁ := hFin.1
  rw [← hk]
  refine hX E m D.R₀ Rt Em Tp Pd g ιR η kB IsA lo hi (fun v i δ => ew₀ v i δ + ∑ l, (n l : ℤ) * eΘ v i l δ) (Φ n)
    (ChangeOfWeight.wtN ν₀ dir n) y x (fun t => x (bR t)) E₁ x₁ hPd hLR hE1 hFin ?_ ?_ (fun w hw' v' => hΦ n w hw' v') v
  · intro v'
    set P : D.T := (eV v').1.1 with hPdef
    have hmem : ∀ h ∈ loc Pd.k (Pd.P v'), h ∈ FramedDeformation.dgp D.F D.T D.c (Sum.inl P) := by
      intro h hh
      rw [hk, hP v'] at hh
      show h ∈ AutomorphyLiftingStatement.loc D.F P.1
      exact Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hh).1,
        IntermediateField.fixingSubgroup_antitone hD.cm.le (Subgroup.mem_inf.1 hh).2⟩
    obtain ⟨⟨h12, h21, -⟩, hbu⟩ := hβ (Sum.inl P)
    exact BlockUnitConjugation.exists_gl_intertwiner (x.comp ιR) y (Yc v') (loc Pd.k (Pd.P v')) (Pd.ρ v')
      (fun h => if (eV v').2 then (D.ρ (Sum.inl P) h).toBlocks₁₁ else (D.ρ (Sum.inl P) h).toBlocks₂₂)
      _ (BlockUnitConjugation.blk_u (eV v').2 hbu h12 h21) (fun h hh => hρ v' h (hk ▸ hh))
      (fun h hh => BlockUnitConjugation.blk_c (eV v').2 (D.ρ (Sum.inl P) h) _ _ (β (Sum.inl P)) h12 h21 (hβc _ h (hmem h hh)))
  · intro v' i h1 h2
    obtain ⟨u, hu, hval⟩ := hηv v' i E₁ x₁ (fun l => (n l : ℤ)) hE1 hE₁ hOv (fun l => by
      rw [hFin.2, hσ l]; push_cast; ring)
    rw [if_pos ⟨h1, h2⟩] at hu
    have hC := FrobeniusProductIdentity.crys_char hCL hE1 hE₁ (hPd.emb v').rd (ηe 0 v' i) _ _ (hCr0 v' i h1 h2) (Θ v' i)
      (fun l => ((wΘ v' i l : LocalLiftingRing.OE E) : Qp p) *
        ∏ δ ∈ Pd.T v', Pd.π v' δ ^ partialWeightSum (fun b : Fin m => dir l (Pd.em v' δ) b.rev) i)
      (eΘ v' i) (fun l => (hCrΘ v' i l h1 h2).1) n u _ hu
      (fun γ => Units.map x₁.toMonoidHom (η v' i (res (Pd.j v') γ))) (fun γ hγ => by
        simpa [zpow_natCast] using hval γ hγ)
    convert hC using 1
    refine (WeightNormalizationNonzero.prod_mul_div_eq_aU_wtN Pd v' i ν₀ dir n _ _ (fun l => ((wΘ v' i l : LocalLiftingRing.OE E) : Qp p))
      (fun l => WeightNormalizationNonzero.w_ne _ (a + 2) (by omega) (hCrΘ v' i l h1 h2).2) _
      (WeightNormalizationNonzero.pi_ne (hPd.emb v')) ?_).symm
    rw [hbRY v' i h1 h2, map_mul, AlgHom.commutes, hFin.2]
    rfl

end
end PeriodModule
end
section

namespace PeriodModule

theorem curveThroughDiagonalPoints_of (p : ℕ) [Fact p.Prime] (hCF : CurveFam p) (hDD : DiscDens p) (hDR : DiscRes p) (hPC : FractionalUnitPower p)
    (hCL : CrystallineCharacterLaws p) : CurveThroughDiagonalPoints p := by
  intro E _ m D Em Tp Pd eV Yc r ϖ sc a c g IsB kB IsA lo hi nB blk θ ρe ηe ew₀ u₀ Θ eΘ wΘ ν₀ dir n₁ wt ew Φ y₀ y₁ yS
    hOk polarization_condition hϖ hPd hk hPv hρPd _ _ _ _ _ hscd hsc hc hθ hρe0 hρe1 _ _ _ _ hwΘ _ hK _ hy hoff _ _ _ _
    Rt ιR σR Y η bR dg d₀ J₁ hF hK1
  obtain ⟨_, _, hYz, hdgσ, hdgY, hdg0, hdg1, _, hdd, _, _, _, hU, _, hηv⟩ := hF
  exact CurveIdealVanishing.core hCF hDD hDR hPC hCL E m D Em Tp Pd eV Yc r ϖ sc a c g kB IsA lo hi nB blk θ ρe ηe Θ wΘ n₁ y₀ y₁
    hOk polarization_condition hϖ hPd hk hPv hρPd hscd hsc hc hθ hρe0 hρe1 (fun v i l h1 h2 => (hwΘ v i l h1 h2).2) hK hy hoff
    Rt ιR σR Y η dg d₀ J₁ hYz (fun i => ⟨(hdgσ i).1, (hdgσ i).2.1⟩)
    (fun v i h1 h2 => ⟨(hdgY v i h1 h2).1, (hdgY v i h1 h2).2.1⟩) hdg0 hdg1 hdd hU hηv hK1

end PeriodModule
end
section

open IsLocalRing

namespace PeriodModule
namespace FiniteIdealGenerators
variable {p : ℕ} [Fact p.Prime] {E : LocalLiftingRing.Cf p}

theorem gens_of (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (𝒮 : Set A.R) : ∃ (n : ℕ) (a : Fin n → A.R),
    Ideal.span (Set.range a) = Ideal.span 𝒮 ∧ ∀ i, a i ∈ 𝒮 := by
  obtain ⟨s', hs', he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset 𝒮).1
    (IsNoetherian.noetherian (Ideal.span 𝒮))
  have hr : Set.range (fun i => ((s'.equivFin.symm i : s') : A.R)) = (s' : Set A.R) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact (s'.equivFin.symm i).2
    · intro hy
      exact ⟨s'.equivFin ⟨y, hy⟩, by simp⟩
  exact ⟨_, _, by rw [hr]; exact he.symm, fun i => hs' (s'.equivFin.symm i).2⟩

end FiniteIdealGenerators

open FiniteIdealGenerators in
theorem rsExHolds (p : ℕ) [Fact p.Prime] : DilationExists p := by
  intro E _ A 𝒮 κ _ ϖ c _ h𝒮
  obtain ⟨n, a, hspan, ha⟩ := gens_of A 𝒮
  let e : κ ≃ Fin (Nat.card κ) := Finite.equivFin κ
  obtain ⟨⟨R, f, x, hR⟩, -⟩ := PolarisedDeformation.C.cop p E Unit (fun _ => A) (Nat.card κ + n) inferInstance
  let ξ₀ : Fin n → R.R := fun i => x (Fin.natAdd (Nat.card κ) i)
  let J : Ideal R.R := Ideal.span (Set.range fun i => algebraMap (LocalLiftingRing.OE E) R.R (ϖ ^ c) * ξ₀ i - f () (a i))
  have hJ : J ≤ maximalIdeal R.R := Ideal.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    exact sub_mem (Ideal.mul_mem_left _ _ (hR.mem _)) (LocalLiftingRing.A.map_max (f ()) (h𝒮 _ (ha i))))
  let Rs := LocalLiftingRing.A.quotientCompleteLocal R J hJ
  let π : R.R →ₐ[LocalLiftingRing.OE E] Rs.R := Ideal.Quotient.mkₐ (LocalLiftingRing.OE E) J
  refine ⟨n, a, Rs, π.comp (f ()), fun k => π (x (Fin.castAdd n (e k))), fun i => π (ξ₀ i), hspan, ha,
    fun i => ?_, fun i => LocalLiftingRing.A.map_max π (hR.mem _), fun k => LocalLiftingRing.A.map_max π (hR.mem _), ?_, ?_⟩
  · rw [← AlgHom.commutes π, ← map_mul]
    exact Ideal.Quotient.eq.2 (Ideal.subset_span ⟨i, rfl⟩)
  · intro C v v' hι hX hξ
    refine Ideal.Quotient.algHom_ext (LocalLiftingRing.OE E) ?_
    refine (hR.up C (fun _ => (v.comp π).comp (f ())) (fun j => v (π (x j)))
      (fun j => LocalLiftingRing.A.map_max (v.comp π) (hR.mem j))).unique ⟨fun _ => rfl, fun _ => rfl⟩ ⟨fun u => ?_, fun j => ?_⟩
    · cases u
      exact AlgHom.ext fun r => (AlgHom.congr_fun hι r).symm
    · refine Fin.addCases (fun j => ?_) (fun i => ?_) j
      · have := hX (e.symm j)
        simp only [Equiv.apply_symm_apply] at this
        exact this.symm
      · exact (hξ i).symm
  · intro C φ x' w hx hw hφ
    let y : Fin (Nat.card κ + n) → C.R := Fin.append (fun j => x' (e.symm j)) w
    have hy : ∀ j, y j ∈ maximalIdeal C.R := fun j =>
      Fin.addCases (fun j => by simp only [y, Fin.append_left]; exact hx _)
        (fun i => by simp only [y, Fin.append_right]; exact hw i) j
    obtain ⟨V, ⟨hV1, hV2⟩, -⟩ := hR.up C (fun _ => φ) y hy
    have hker : ∀ r ∈ J, V r = 0 := fun r hr => by
      refine (Ideal.span_le (I := RingHom.ker V)).2 ?_ hr
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, AlgHom.commutes, hV2,
        ← AlgHom.comp_apply, hV1, hφ]
      simp only [y, Fin.append_right, sub_self]
    refine ⟨Ideal.Quotient.liftₐ J V hker, ?_, fun k => ?_, fun i => ?_⟩
    · exact AlgHom.ext fun r => (AlgHom.congr_fun (hV1 ()) r : _)
    · show V (x (Fin.castAdd n (e k))) = x' k
      rw [hV2]
      simp [y]
    · show V (ξ₀ i) = w i
      simp only [ξ₀, hV2, y, Fin.append_right]

end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

namespace PeriodModule
noncomputable section

theorem stepLocG_of (p : ℕ) [Fact p.Prime] (h1 : DiagonalTangentBound p) (h2 : PeriodIdealVanishing p) : StepLocG p := by
  intro E _ m c ι₀ _ g Rs k P j ρ η r σ ϖ IsB kB IsA lo hi d ρ₀ η₀ wt ew hk hInd hBig hc hϖ hρm hρ1 hρK hρc hηm hηK hηc
    hUnr hDet hρ0 hη0 hBase
  set J₁ : Ideal Rs.R := ⨆ i, PeriodPointIdeal Rs k (P i) (j i) (ρ i) (η i) (g i) (kB i) (IsA i) (lo i) (hi i) with hJ₁
  let Lc : ∀ i, (Rs.R →ₗ[LocalLiftingRing.OE E] Qp p) →ₗ[Qp p]
      ((loc k (P i) → Matrix (Fin m) (Fin m) (Qp p)) × (Fin m → loc k (P i) → Qp p)) := fun i =>
    { toFun := fun D => ((fun h : loc k (P i) => (ρ i h).map D),
        (fun (l : Fin m) (h : loc k (P i)) => D ((η i (l.val + 1) h : Rs.Rˣ) : Rs.R)))
      map_add' := fun D D' => by ext <;> simp [Matrix.map_apply]
      map_smul' := fun a D => by ext <;> simp [Matrix.map_apply] }
  have core : ∀ s (W : Type) [AddCommGroup W] [Module (Qp p) W] (ι : W →ₗ[Qp p] (Rs.R →ₗ[LocalLiftingRing.OE E] Qp p)),
      Function.Injective ι → (∀ w, ι w ∈ PolarisedDeformation.Tan Rs J₁ ((Algebra.ofId (LocalLiftingRing.OE E) (Qp p)).comp (d s))) →
      (∀ w l, ι w (σ l) = 0) →
      Module.finrank (Qp p) W ≤ Fintype.card ι₀ * m ^ 2 + ∑ i, (localGaloisComap (j i) k (P i)).index * (m * (m - 1) / 2) := by
    intro s W _ _ ι hι hT hσ
    have hsum := TangentFinrankBound.finrank_le_sum _ (fun i => (Lc i).comp ι)
      (fun i => m ^ 2 + (localGaloisComap (j i) k (P i)).index * (m * (m - 1) / 2)) ?_ ?_
    · simpa [Finset.sum_add_distrib] using hsum
    · intro w hw
      apply hι
      rw [map_zero]
      refine hDet s (ι w) (fun a b => (hT w).1 a b) ?_ (hσ w) ?_
      · intro i h hh a b
        have h0 := congrFun (congrFun (congrFun (congrArg Prod.fst (hw i)) ⟨h, hh⟩) a) b
        simpa [Lc, Matrix.map_apply] using h0
      · intro i l hl1 hlm h hh
        have h0 := congrFun (congrFun (congrArg Prod.snd (hw i)) ⟨l - 1, by omega⟩) ⟨h, hh⟩
        have hl : l - 1 + 1 = l := by omega
        simpa [Lc, hl] using h0
    · intro i n w hli
      have hTi : ∀ x, ι (w x) ∈ PolarisedDeformation.Tan Rs (PeriodPointIdeal Rs k (P i) (j i) (ρ i) (η i) (g i) (kB i) (IsA i) (lo i) (hi i))
          ((Algebra.ofId (LocalLiftingRing.OE E) (Qp p)).comp (d s)) := fun x =>
        TangentFinrankBound.tan_anti Rs (le_iSup (fun i => PeriodPointIdeal Rs k (P i) (j i) (ρ i) (η i) (g i) (kB i) (IsA i) (lo i) (hi i)) i) _ (hT (w x))
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩ := hBase s i
      have hK2 := h1 E m (g i) c Rs k (P i) (j i) (ρ i) (η i) r σ ϖ (IsB i) (kB i) (IsA i) (lo i) (hi i) (d s) (ρ₀ s i) (η₀ s i)
        (wt s i) (ew s i) (Fin n) (fun x => ⟨ι (w x), hTi x⟩) (hInd i) hk (hBig i) hϖ hc (hρm i) (hρ1 i) (hρK i)
        (hρc i) (hηm i) (hηK i) (hηc i) (fun D hD hX l' h hh => hUnr s D (fun a b => hD.1 a b) hX i l' h hh)
        (hρ0 s i) (hη0 s i) b1 b2 b3 b4 b5 b6 b7 b9 b10 b8 b11 b12 b13 b14 b15
        (fun x l => hσ (w x) l) hli
      simpa using hK2
  refine ⟨J₁, fun s => ?_, fun s => ?_, ?_⟩
  · show Module.finrank _ (PolarisedDeformation.Tan Rs J₁ ((Algebra.ofId (LocalLiftingRing.OE E) (Qp p)).comp (d s))) ≤ _
    let ev : Fin r → (Rs.R →ₗ[LocalLiftingRing.OE E] Qp p) →ₗ[Qp p] Qp p := fun l =>
      { toFun := fun D => D (σ l), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hrk := TangentFinrankBound.finrank_le_add (PolarisedDeformation.Tan Rs J₁ ((Algebra.ofId (LocalLiftingRing.OE E) (Qp p)).comp (d s)))
      (⨅ l, LinearMap.ker (ev l)) ev
      (fun D _ h => (Submodule.mem_iInf _).2 fun l => LinearMap.mem_ker.2 (h l))
    have hk := core s ↥(PolarisedDeformation.Tan Rs J₁ ((Algebra.ofId (LocalLiftingRing.OE E) (Qp p)).comp (d s)) ⊓ ⨅ l, LinearMap.ker (ev l))
      (Submodule.subtype _) Subtype.val_injective (fun w => (Submodule.mem_inf.1 w.2).1)
      (fun w l => LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 (Submodule.mem_inf.1 w.2).2 l))
    exact hrk.trans (Nat.add_le_add_right hk r)
  · show Module.finrank _ (PolarisedDeformation.Tan Rs _ ((Algebra.ofId (LocalLiftingRing.OE E) (Qp p)).comp (d s))) ≤ _
    exact core s (PolarisedDeformation.Tan Rs (J₁ ⊔ Ideal.span (Set.range fun l => σ l - algebraMap (LocalLiftingRing.OE E) Rs.R (d s (σ l))))
      ((Algebra.ofId (LocalLiftingRing.OE E) (Qp p)).comp (d s))) (Submodule.subtype _) Subtype.val_injective
      (fun w => TangentFinrankBound.tan_anti Rs le_sup_left _ w.2) (fun w l => TangentFinrankBound.tan_fix Rs σ (d s) w.2 l)
  · intro B f hB hy
    exact iSup_le fun i => h2 E m Rs B k (P i) (j i) (ρ i) (η i) (g i) (kB i) (IsA i) (lo i) (hi i) f hB
      (fun b hb => (hy b hb).imp fun y hy' => ⟨hy'.1, hy'.2 i⟩)

end
end PeriodModule
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

namespace PeriodModule
namespace TangentRestrictionInjective
variable {p : ℕ} [Fact p.Prime] {E : Cf p}

theorem kill_span {A : CompleteNoetherianLocalAlgebra E} (y : Pt A) (D : A.R →ₗ[OE E] Ql p)
    (hD : ∀ a b, D (a * b) = y a * D b + y b * D a) (s : Set A.R) (hs : ∀ x ∈ s, D x = 0 ∧ y x = 0)
    (a : A.R) (ha : a ∈ Ideal.span s) : D a = 0 ∧ y a = 0 := by
  induction ha using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => exact ⟨map_zero D, map_zero y⟩
  | add x z _ _ hx hz => exact ⟨by rw [map_add, hx.1, hz.1, add_zero], by rw [map_add, hx.2, hz.2, add_zero]⟩
  | smul r x _ hx =>
    rw [smul_eq_mul]
    exact ⟨by rw [hD, hx.1, hx.2]; ring, by rw [map_mul, hx.2, mul_zero]⟩

noncomputable def resT {Rs Rt : CompleteNoetherianLocalAlgebra E} (ft : Rs.R →ₐ[OE E] Rt.R) (J : Ideal Rs.R) (d : FramedDeformation.OPt Rt) :
    Tan Rt (J.map ft) d.pt →ₗ[Ql p] Tan Rs J (FramedDeformation.OPt.pt (d.comp ft)) where
  toFun D := ⟨D.1.comp ft.toLinearMap, fun a b => by
      show D.1 (ft (a * b)) = _
      rw [map_mul, D.2.1]; rfl,
    fun a ha => D.2.2 _ (Ideal.mem_map_of_mem ft ha)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem resT_apply {Rs Rt : CompleteNoetherianLocalAlgebra E} (ft : Rs.R →ₐ[OE E] Rt.R) (J : Ideal Rs.R) (d : FramedDeformation.OPt Rt)
    (D : Tan Rt (J.map ft) d.pt) (a : Rs.R) : (resT ft J d D).1 a = D.1 (ft a) := rfl

end TangentRestrictionInjective
end PeriodModule

namespace PeriodModule
namespace TangentRestrictionInjective
variable {p : ℕ} [Fact p.Prime] {E : Cf p}

noncomputable def kernelRestriction {R₀ Rp Rs Rt : CompleteNoetherianLocalAlgebra E} (f : Rp.R →ₐ[OE E] R₀.R) (ιs : Rp.R →ₐ[OE E] Rs.R)
    (ιR : R₀.R →ₐ[OE E] Rt.R) (ft : Rs.R →ₐ[OE E] Rt.R) (J : Ideal Rs.R) (d : FramedDeformation.OPt Rt)
    (hc : ft.comp ιs = ιR.comp f) :
    LinearMap.ker (resT ft J d) →ₗ[Ql p]
      Tan R₀ ((RingHom.ker ((d.comp ιR).comp f)).map f) (FramedDeformation.OPt.pt (d.comp ιR)) where
  toFun D := ⟨D.1.1.comp ιR.toLinearMap, fun a b => by
      show D.1.1 (ιR (a * b)) = _
      rw [map_mul, D.1.2.1]; rfl,
    fun a ha => by
      have hL : ∀ a b, (D.1.1.comp ιR.toLinearMap) (a * b) =
          FramedDeformation.OPt.pt (d.comp ιR) a * (D.1.1.comp ιR.toLinearMap) b +
          FramedDeformation.OPt.pt (d.comp ιR) b * (D.1.1.comp ιR.toLinearMap) a := fun a b => by
        show D.1.1 (ιR (a * b)) = _
        rw [map_mul, D.1.2.1]; rfl
      refine (kill_span (FramedDeformation.OPt.pt (d.comp ιR)) _ hL _ ?_ a ha).1
      rintro x ⟨z, hz, rfl⟩
      have h0 : (resT ft J d D.1).1 (ιs z) = 0 := by rw [LinearMap.mem_ker.1 D.2]; rfl
      rw [resT_apply] at h0
      have e : ft (ιs z) = ιR (f z) := by
        rw [← AlgHom.comp_apply, hc, AlgHom.comp_apply]
      refine ⟨show D.1.1 (ιR (f z)) = 0 by rw [← e]; exact h0, ?_⟩
      have hz' : ((d.comp ιR).comp f) z = 0 := RingHom.mem_ker.1 hz
      simp only [FramedDeformation.OPt.pt, AlgHom.comp_apply] at hz' ⊢
      rw [hz', map_zero]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem kernelRestriction_injective {R₀ Rp Rs Rt : CompleteNoetherianLocalAlgebra E} (f : Rp.R →ₐ[OE E] R₀.R) (ιs : Rp.R →ₐ[OE E] Rs.R)
    (ιR : R₀.R →ₐ[OE E] Rt.R) (ft : Rs.R →ₐ[OE E] Rt.R) {κ : Type} (Xs : κ → Rs.R) (J : Ideal Rs.R)
    (d : FramedDeformation.OPt Rt) (hc : ft.comp ιs = ιR.comp f)
    (hD : ∀ D : Rt.R →ₗ[LocalLiftingRing.OE E] Ql p, DerAt d D → (∀ a, D (ιR a) = 0) → (∀ k, D (ft (Xs k)) = 0) → D = 0) :
    Function.Injective (kernelRestriction f ιs ιR ft J d hc) := by
  intro D D' h
  have h1 : ∀ a, D.1.1 (ιR a) = D'.1.1 (ιR a) := fun a => congrArg (fun T => T.1 a) h
  have h2 : ∀ (D : LinearMap.ker (resT ft J d)) k, D.1.1 (ft (Xs k)) = 0 := fun D k =>
    congrArg (fun T => T.1 (Xs k)) (LinearMap.mem_ker.1 D.2)
  have h4 := hD (D.1.1 - D'.1.1) (fun a b => by
      have hpt : ∀ x, FramedDeformation.OPt.pt d x = ((d x : OE E) : Ql p) := fun x => rfl
      simp only [LinearMap.sub_apply, D.1.2.1 a b, D'.1.2.1 a b, hpt]
      ring)
    (fun a => by rw [LinearMap.sub_apply, h1, sub_self])
    (fun k => by rw [LinearMap.sub_apply, h2 D, h2 D', sub_self])
  exact Subtype.ext (Subtype.ext (sub_eq_zero.1 h4))

end TangentRestrictionInjective

theorem tanAddHolds (p : ℕ) [Fact p.Prime] : TanAdd p := by
  intro E _ R₀ Rp Rs Rt f ιs ιR ft κ Xs J d hc hD
  show Module.finrank (Ql p) _ ≤ Module.finrank (Ql p) _ + Module.finrank (Ql p) _
  have h1 := FramedDeformation.TangentDerivationConjugation.tanFin Rt (J.map ft) d
  have h2 := FramedDeformation.TangentDerivationConjugation.tanFin Rs J (d.comp ft)
  have h3 := FramedDeformation.TangentDerivationConjugation.tanFin R₀ ((RingHom.ker ((d.comp ιR).comp f)).map f) (d.comp ιR)
  have hrk := LinearMap.finrank_range_add_finrank_ker (K := Ql p) (V := Tan Rt (J.map ft) d.pt)
    (V₂ := Tan Rs J (FramedDeformation.OPt.pt (d.comp ft))) (TangentRestrictionInjective.resT ft J d)
  have hr := Submodule.finrank_le (LinearMap.range (TangentRestrictionInjective.resT ft J d))
  have hk := LinearMap.finrank_le_finrank_of_injective (TangentRestrictionInjective.kernelRestriction_injective f ιs ιR ft Xs J d hc hD)
  omega

end PeriodModule
end
section

open scoped Matrix
open PadicHodge ChangeOfWeight.ConjugateRefinedLimit

noncomputable section
namespace PeriodModule

theorem xPLimG_of (p : ℕ) [Fact p.Prime] (h : PeriodModule.RefinedLimitFirstBlock p) : PeriodModule.PeriodPointLimitWithDegree p := by
  intro E _ m R₀ Rt Em Tp Pd g ιR η kB IsA lo hi ew Φ lam y x u E₁ x₁ hOk hLR hE1 hFin hβ hCr hBd v
  obtain ⟨w, hΦ, hLA⟩ := hLR
  obtain ⟨Ea, hEa, ρ₁, β₁, hβ₁, hLL⟩ := hLA v
  obtain ⟨β₂, hβ₂⟩ := hβ v
  have : FiniteDimensional ℚ_[p] E₁ := hFin.1
  have hle1 : E₁ ≤ E₁ ⊔ Ea := le_sup_left
  have hle2 : Ea ≤ E₁ ⊔ Ea := le_sup_right
  let x'' : Rt.R →+* OE (E₁ ⊔ Ea) := (inc hle1).toRingHom.comp x₁
  have hFin2 : PeriodModule.FinPt Rt x (E₁ ⊔ Ea) x'' := ⟨inferInstance, fun a => hFin.2 a⟩
  let V : Γ p → Matrix (Fin m) (Fin m) (OE (E₁ ⊔ Ea)) := fun γ => ((Pd.ρ v (res (Pd.j v) γ)).map ιR).map x''
  have hc : ∀ γ ∈ Pd.H v, (V γ).map (OE (E₁ ⊔ Ea)).val =
      (β₂ * β₁).val * (ρ₁ γ).val.map (OE Ea).val * ((β₂ * β₁)⁻¹).val := by
    intro γ hγ
    have e1 : (V γ).map (OE (E₁ ⊔ Ea)).val = (Pd.ρ v (res (Pd.j v) γ)).map (x.comp ιR) := by
      ext a b; exact hFin.2 _
    rw [e1]; exact eq_conj_of_intertwiner_trans _ _ _ β₂ β₁ (hβ₂ _ hγ) (hβ₁ γ hγ)
  have hR1 : PeriodModule.Rp (Pd.H v) (fun h => (ρ₁ h).val) := by obtain ⟨-, -, -, hR1, -⟩ := hLL; exact hR1
  have hRV : PeriodModule.Rp (Pd.H v) V := rp_of_conj (β₂ * β₁) hc hR1
  obtain ⟨ρ', wt, wt', hR2, hR', hD, hlim⟩ :=
    limLoc_of_conj hle2 (β₂ * β₁) (ρ₂ := toGLFamily V) (fun γ hγ => by rw [toGLFamily_val hRV hγ]; exact hc γ hγ) hLL
  obtain ⟨M₀, hM₀, hM⟩ := h E Pd.k (Pd.P v) (Pd.j v) (Pd.f v) (Pd.T v) (Pd.π v) (hOk.ind v) hOk.fd (hOk.big v)
    (hOk.emb v) (hOk.mem v)
  obtain ⟨Z, hZ⟩ := hM m m (g v) Rt (fun h => (Pd.ρ v h).map ιR) (η v) (kB v) (IsA v) (lo v) (hi v) x (E₁ ⊔ Ea) x''
    (toGLFamily V) ρ' wt (Pd.hw w v) wt' (Pd.aU lam u v) (ew v) (hE1.trans hle1) hFin2 (fun γ hγ => toGLFamily_val hRV hγ) hR2 hR'
    hD (fun i h1 h2 => crystallineChar_liftU hle1 (hCr v i h1 h2)) (hBd w hΦ v).1 (hBd w hΦ v).2.1 (hBd w hΦ v).2.2
  obtain ⟨j, hj, n, M, w', s, A', h1, h2, h3, h4, h5, h6⟩ := hlim M₀ hM₀ Z
  exact hZ j hj n M w' s A' h1 (fun δ δ' hs => (h2 δ δ' hs).2) h3 h4 h5 h6

end PeriodModule
end
end
section

namespace PeriodModule
variable (p : ℕ) [Fact p.Prime]

theorem stepRingP_holds : StepRingP p :=
  stepRingP_of p
    (dilatedRingExistence_of p (rsExHolds p) (locDerHolds p) (dilCongHolds p) (stepLocG_of p (diagonalTangentBound_holds p) (periodIdealVanishing_holds p)) (tanAddHolds p)
      (etaAllM p) (powCM p) (tangent_bound_fixed_parameters p) FramedDeformation.tanBd_holds)
    (periodPointLaw_of p (xPLimG_of p (limX_holds p)) (crystalline_character_laws p) (finPtExM p))
    (curveThroughDiagonalPoints_of p (curveFamM p) (discDensM p) (discResHolds p) (powCM p) (crystalline_character_laws p))

theorem stepRingAll : StepRing p := stepRingM p (stepRingP_holds p)

theorem stepRingUAll : StepRingU p := stepRingU_of_stepRingP p (stepRingP_holds p)

end PeriodModule
end
section

namespace UnitaryCusps.StepRingEndpoints
theorem baseYHolds (hB : ∀ (p : ℕ) [Fact p.Prime], ChangeOfWeight.T.BaseOf p) : StepEndsAreBasePoints :=
  ChangeOfWeight.StepRingBasePoints.endsAreBasePoints_holds hB
end UnitaryCusps.StepRingEndpoints
end
section

theorem UnitaryCusps.StepRingEndpoints.genYHolds : UnitaryCusps.StepRingEndpoints.StepUValuesGeneric := ChangeOfWeight.GenericWeightParameters.genY_main
end
section

namespace ChangeOfWeight.WeightChangeSteps
theorem ringOf_holds : T.RingOf :=
  ringOf_of_aux (fun p _ => PeriodModule.stepRingUAll p) UnitaryCusps.StepRingEndpoints.stepDimEqHolds UnitaryCusps.StepRingEndpoints.vdOfHolds
    (UnitaryCusps.StepRingEndpoints.baseYHolds fun p _ => ChangeOfWeight.baseOfHolds p) UnitaryCusps.StepRingEndpoints.genYHolds
end ChangeOfWeight.WeightChangeSteps
end
