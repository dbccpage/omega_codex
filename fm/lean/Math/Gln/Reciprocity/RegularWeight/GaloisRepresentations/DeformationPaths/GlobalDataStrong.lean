import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedLifting.GaloisLayerDefs
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.GlobalDataStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.GlobalData
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

namespace T
def StrongGlobalData : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (pol : Prop) (L : Fld) (B : Finset ℕ) (a : G → Ql l)
  (R R' : G → BlockMatrix₃ m (Ql l)) (C : BlockLocalCondition l m) (tp : Fld → ℕ) (Y Z : Fld), Pair pol L B a R R' → InertiallyConjugateAwayFromEll L B R R' →
  C.Inv pol → LocalConditionAtPrime pol L a R R' C tp → FiniteDimensional ℚ Y → GalOver (kp L) Y → FiniteDimensional ℚ Z →
  ∃ (L' M : Fld) (u : ℕ) (h : Fin u → G) (δ : ℝ), FieldTower₃ L L' ∧ Fd L' ∧ LinearlyDisjointFromGalois (kp L) (kp L') Y ∧
    (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → AutomorphyLiftingStatement.loc (kp L') P ≤ Gal L' ⊓ Gal Z) ∧
    FiniteDimensional ℚ M ∧ GalOver (kp L') M ∧ L' ≤ M ∧ (∀ g ∈ Gal M, ∀ i j, ‖(R' g - 1) i j‖ < 1) ∧ (∀ i, h i ∈ CyclotomicTowerGroup l L') ∧ 0 < δ ∧
    Submodule.span (Ql l) ((fun g => (R g).toBlocks₁₁) '' CyclotomicTowerGroup l L') = ⊤ ∧
    Submodule.span (Ql l) ((fun g => (R' g).toBlocks₁₁) '' CyclotomicTowerGroup l L') = ⊤ ∧
    ∀ E₁ : Cf l, FiniteDimensional ℚ_[l] E₁ → ∃ (E : Cf l) (D : GlobalLiftingData l E m) (r : G → BlockMatrix₃ m (OE E)),
      E₁ ≤ E ∧ D.pol = pol ∧ D.F = kp L' ∧ D.L = L' ∧ D.Ok ∧ (∀ g ∈ Gal (kp L'), (D.a g : Ql l) = a g) ∧
      AgreesOn₂ (Gal (kp L')) D.R' R' ∧ AgreesOn₂ (Gal (kp L')) r R ∧
      (∀ P : Ideal Zb, P.IsMaximal → (GreenbergWilesCohomology.Out D.F D.T P ↔ Off B P)) ∧
      (∀ y : Pt D.R₀, y ∈ V D.R₀ D.J ↔
        ∀ P : D.T, (l : Zb) ∈ P.1 → C L' P.1 fun g => (D.ρ (Sum.inl P) g).map y) ∧
      ∀ (h' : Fin u → G) (K : ℕ → Fld), (∀ i, h' i ∈ CyclotomicTowerGroup l L' ∧ (h i)⁻¹ * h' i ∈ Gal M) →
        (∀ n, FiniteDimensional ℚ (K n)) →
        (∀ n, ∀ g ∈ Gal L', ∀ g' ∈ Gal L', g * g' * g⁻¹ * g'⁻¹ ∈ Gal (K n)) →
      ∃ (q : ℕ) (ι : Fin q → Fin u) (Q : ℕ → TaylorWilesPrimes q),
        (∀ n, (Q n).Ok l n D.F D.L D.T ∧ ∀ i, Dec ((Q n).P i) ≤ Gal L' ∧
          (h' (ι i))⁻¹ * (Q n).φ i ∈ Gal M ⊓ Gal (K n) ∧ δ ≤ ‖(R' ((Q n).φ i)).toBlocks₁₁.charpoly.discr‖) ∧
        ∀ (U : Ultrafilter ℕ) (Dn : ℕ → Set G) (B₀ : CompleteNoetherianLocalAlgebra E) (η : Fin q → Fin 1 → B₀.R) (X : (ℕ → G) → B₀.R)
          (z₀ : OPt B₀) (D₀ : ℕ), AutIn D U (fun _ => 1) Q Dn B₀ η X z₀ D₀ →
          D₀ + Nat.card (Omg m pol) * Module.finrank ℚ (kp L') ≤
            tp L' + omR m pol * Module.finrank ℚ (kp L') + q + (if pol then 0 else 1) ∧
          (tp L' + omR m pol * Module.finrank ℚ (kp L') + q + (if pol then 0 else 1) ≤
            D₀ + Nat.card (Omg m pol) * Module.finrank ℚ (kp L') →
          ∀ (σ : PS E (q * 1) →ₐ[OE E] B₀.R) (x : (ℕ → G) → OE E),
            (∀ i b, σ (MvPowerSeries.X (finProdFinEquiv (i, b))) = η i b) → TrLim U Dn r x →
            ∀ p : MvPolynomial {γ : ℕ → G // ∀ n, γ n ∈ Dn n} (PS E (q * 1)),
              MvPolynomial.eval₂ (σ : PS E (q * 1) →+* B₀.R) (fun γ => X γ.1) p = 0 →
              MvPolynomial.eval₂ MvPowerSeries.constantCoeff (fun γ => x γ.1) p = 0)
end T
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace Gt2St
open GtSt

def TaylorWilesPatchingFrobeniusCoset : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (pol : Prop) (L' M : Fld) (R' : G → BlockMatrix₃ m (Ql l))
  (tp : Fld → ℕ) (u : ℕ) (h : Fin u → G) (δ : ℝ) (E : Cf l) (D : GlobalLiftingData l E m) (r : G → BlockMatrix₃ m (OE E))
  (ϖ : OE E) (b c N N₀ dp : ℕ) (A Λ : CompleteNoetherianLocalAlgebra E) (t : A.R) (j : Λ.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R) (a₀ a₁ : OPt A)
  (rt : G → BlockMatrix₃ m Λ.R) (ε : G → Λ.R) (x₀ : D.R₀.R →ₐ[OE E] Λ.R) (y₀ y₁ : OPt D.R₀) (β : Λ.R) (σ₀ : G),
  IsAdmissibleGlobalData pol L' M R' tp h δ D r ϖ b c N N₀ dp A Λ t j a₀ a₁ rt ε x₀ y₀ y₁ β σ₀ →
  ∀ (h' : Fin u → G) (K : ℕ → Fld), (∀ i, h' i ∈ CyclotomicTowerGroup l L' ∧ (h i)⁻¹ * h' i ∈ Gal M) →
    (∀ n, FiniteDimensional ℚ (K n)) →
    (∀ n, ∀ g ∈ Gal L', ∀ g' ∈ Gal L', g * g' * g⁻¹ * g'⁻¹ ∈ Gal (K n)) →
  ∃ (q : ℕ) (ι : Fin q → Fin u) (Q : ℕ → TaylorWilesPrimes q),
    (∀ n, (Q n).Ok l n D.F D.L D.T ∧ ∀ i, Dec ((Q n).P i) ≤ Gal L' ∧
      (h' (ι i))⁻¹ * (Q n).φ i ∈ Gal M ⊓ Gal (K n) ∧ δ ≤ ‖(R' ((Q n).φ i)).toBlocks₁₁.charpoly.discr‖) ∧
    ∀ (U : Ultrafilter ℕ) (Dn : ℕ → Set G) (B₀ : CompleteNoetherianLocalAlgebra E) (η : Fin q → Fin 1 → B₀.R) (X : (ℕ → G) → B₀.R)
      (z₀ : OPt B₀) (D₀ : ℕ), AutIn D U (fun _ => 1) Q Dn B₀ η X z₀ D₀ →
      D₀ + Nat.card (Omg m pol) * Module.finrank ℚ (kp L') ≤
        tp L' + omR m pol * Module.finrank ℚ (kp L') + q + (if pol then 0 else 1) ∧
      (tp L' + omR m pol * Module.finrank ℚ (kp L') + q + (if pol then 0 else 1) ≤
        D₀ + Nat.card (Omg m pol) * Module.finrank ℚ (kp L') →
      ∀ (σ : PS E (q * 1) →ₐ[OE E] B₀.R) (x : (ℕ → G) → OE E),
        (∀ i b, σ (MvPowerSeries.X (finProdFinEquiv (i, b))) = η i b) → TrLim U Dn r x →
        ∀ p : MvPolynomial {γ : ℕ → G // ∀ n, γ n ∈ Dn n} (PS E (q * 1)),
          MvPolynomial.eval₂ (σ : PS E (q * 1) →+* B₀.R) (fun γ => X γ.1) p = 0 →
          MvPolynomial.eval₂ MvPowerSeries.constantCoeff (fun γ => x γ.1) p = 0)

theorem strongGlobalSetup_of_parts (h1 : GtSt.AuxiliaryFieldChoice₂) (h2 : GtSt.GlobalDataConstruction₂) (h3 : TaylorWilesPatchingFrobeniusCoset) : T.StrongGlobalData := by
  intro l _ m pol L B a R R' C tp Y Z hP hO hI hA hY hYg hZ
  obtain ⟨L', M, u, h, δ, x, a₀, s, c₁, N₀, E₀, σ₀, Np, No, Eo, T, cc, hF⟩ :=
    h1 l m pol L B a R R' C tp Y Z hP hO hA hY hYg hZ
  refine ⟨L', M, u, h, δ, hF.twr, hF.fd, hF.disj,
    fun P hP1 hP2 => (hF.locZ P hP1 hP2).trans (inf_le_left.trans inf_le_left), hF.fdM, hF.galM, hF.LM,
    fun g hg i j => ?_, hF.hinf, ?_, hF.spanR, hF.spanR', fun E₁ hE₁ => ?_⟩
  · exact lt_of_le_of_lt (hF.small g hg i j).2 (pow_lt_one₀ (norm_nonneg _) hF.xlt (by omega))
  · rw [hF.del]; exact pow_pos (norm_pos_iff.2 hF.xne) _
  · obtain ⟨E, D, r, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, ϖ, b, c, N, dp, A, Λ, t, j, a₀', a₁', rt, ε,
      x₀, y₀, y₁, β, hD⟩ := h2 l m pol L B a R R' C tp Y Z L' M u h δ x a₀ s c₁ N₀ E₀ σ₀ Np No Eo T cc
        hP hO hI hF E₁ hE₁
    exact ⟨E, D, r, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10,
      h3 l m pol L' M R' tp u h δ E D r ϖ b c N N₀ dp A Λ t j a₀' a₁' rt ε x₀ y₀ y₁ β σ₀ hD⟩

end Gt2St
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace StrongGlobalSetupConclusion

theorem taylorWilesPatchingFrobeniusCoset_holds (hTW : T.ExistsTaylorWilesPrimes) (hGP : T.GaloisPointLifting) : Gt2St.TaylorWilesPatchingFrobeniusCoset := by
  intro l _ m pol L' M R' tp u h δ E D r ϖ b c N N₀ dp A Λ t j a₀ a₁ rt ε x₀ y₀ y₁ β σ₀ hD h' K hh' hK hcomm
  have hhom : IsHom (Gal D.F) rt := hD.path.lift.gh.hom
  have h'L : ∀ i, h' i ∈ Gal D.L := fun i => by rw [hD.hL]; exact (GlobalSetupCyclotomicLemmas.mem_gal_of_mem_cyclotomicTowerGroup (hh' i).1).1
  have h'F : ∀ i, h' i ∈ Gal D.F := fun i => hD.LF _ (h'L i)
  have hF : ∀ i, h i ∈ Gal D.F := fun i => by
    have e : h i = h' i * ((h i)⁻¹ * h' i)⁻¹ := by group
    rw [e]; exact mul_mem (h'F i) (inv_mem (hD.MF _ (hh' i).2))
  have hrt : ∀ i, rt (h' i) = rt (h i) := fun i => by
    have e : h' i = h i * ((h i)⁻¹ * h' i) := by group
    rw [e]; exact GlobalSetupCyclotomicLemmas.hom_eq hhom (hF i) (hD.MF _ (hh' i).2) (hD.rtM _ (hh' i).2)
  have heW : ∀ i (b : Fin 1), eW D.pol (fun _ : Fin 1 => 1) rt (h' i) b =
      eW D.pol (fun _ : Fin 1 => 1) rt (h i) b := fun i b => by unfold eW; rw [hrt]
  obtain ⟨q, ι, Q, hQ⟩ := hTW l N₀ D.F D.L Λ.R (Omg m D.pol) (adW D.pol rt) ε D.T D.c u 1 h'
    (fun i b => eW D.pol (fun _ : Fin 1 => 1) rt (h' i) b) β σ₀ M K hD.gset hD.ok.cm hD.fdM hD.galM hD.LM
    (fun g hg => GlobalSetupCyclotomicLemmas.adjointMatrix_eq_one_of_eq_one _ _ _ (hD.rtM g hg) (hD.rtM _ (inv_mem hg))) hK
    (by rw [hD.hL]; exact hcomm) (fun i => ⟨h'L i, (GlobalSetupCyclotomicLemmas.mem_gal_of_mem_cyclotomicTowerGroup (hh' i).1).2⟩)
    (fun w => by simp only [heW]; exact hD.span w) hD.sig hD.comm hD.adS hD.epS
  have hφ : ∀ n i, (Q n).φ i ∈ Gal D.F ∧ (h' (ι i))⁻¹ * (Q n).φ i ∈ Gal M := fun n i => by
    have hm := (Subgroup.mem_inf.1 ((hQ n).2.1 i).2).1
    have e : (Q n).φ i = h' (ι i) * ((h' (ι i))⁻¹ * (Q n).φ i) := by group
    exact ⟨by rw [e]; exact mul_mem (h'F _) (hD.MF _ hm), hm⟩
  refine ⟨q, ι, Q, fun n => ⟨GlobalSetupCyclotomicLemmas.taylorWiles_mono_level _ l N₀ n _ _ _ (hQ n).1, fun i => ⟨?_, ?_, ?_⟩⟩, ?_⟩
  · rw [← hD.hL]; exact ((hQ n).2.1 i).1
  · exact ((hQ n).2.1 i).2
  · have hm : ((h (ι i))⁻¹ * h' (ι i)) * ((h' (ι i))⁻¹ * (Q n).φ i) ∈ Gal M :=
      mul_mem (hh' (ι i)).2 (hφ n i).2
    have := hD.disc (ι i) _ hm
    rwa [show h (ι i) * ((h (ι i))⁻¹ * h' (ι i) * ((h' (ι i))⁻¹ * (Q n).φ i)) = (Q n).φ i by group] at this
  · intro U Dn B₀ η X z₀ D₀ hA
    have hQ' : ∀ n, (Q n).Ok l (N₀ + n) D.F D.L D.T ∧ DualKill D.F (adW D.pol rt) ε D.T (Q n)
        (fun i => eW D.pol (fun _ : Fin 1 => 1) rt ((Q n).φ i)) ((2 * β) ^ 3) := fun n => by
      refine ⟨(hQ n).1, ?_⟩
      have e : (fun i => eW D.pol (fun _ : Fin 1 => 1) rt ((Q n).φ i)) =
          fun i => (fun i b => eW D.pol (fun _ : Fin 1 => 1) rt (h' i) b) (ι i) := by
        funext i b
        have : rt ((Q n).φ i) = rt (h' (ι i)) := by
          have e2 : (Q n).φ i = h' (ι i) * ((h' (ι i))⁻¹ * (Q n).φ i) := by group
          rw [e2]; exact GlobalSetupCyclotomicLemmas.hom_eq hhom (h'F _) (hD.MF _ (hφ n i).2) (hD.rtM _ (hφ n i).2)
        simp only [eW, this]
      rw [e]; exact (hQ n).2.2
    have hG := fun (σ : PS E (q * 1) →ₐ[OE E] B₀.R) (x : (ℕ → G) → OE E) =>
      hGP l E m D ϖ b c N N₀ (D.dim dp) q 1 D₀ r A Λ t j a₀ a₁ rt ε (fun _ => 1) Q x₀ y₀ y₁ U Dn B₀ η X z₀
        ((2 * β) ^ 3) x σ hD.ok hD.unif hD.isd hD.bc hD.cN hD.bN hD.path hD.char hD.cyc hQ' hD.dvd hD.pts
        hD.tan hD.chain hA
    have : NumberField D.F := @NumberField.mk _ _ inferInstance hD.gset.tr.1
    have h1 : Nat.card D.T = Nat.card D.PlacesAboveResidueChar₂ + Nat.card {P : D.T // (l : Zb) ∉ P.1} := by
      rw [← Nat.card_sum]; exact Nat.card_congr (Equiv.sumCompl (fun P : D.T => (l : Zb) ∈ P.1)).symm
    have hP : Nat.card (FramedPlace D.F D.T) =
        Nat.card D.PlacesAboveResidueChar₂ + Nat.card {P : D.T // (l : Zb) ∉ P.1} + Module.finrank ℚ D.F := by
      show Nat.card (D.T ⊕ InfinitePlace D.F) = _
      rw [Nat.card_sum, h1, hD.card_infinitePlace₂]
    have hdim : D.dim dp = dp + Nat.card (Omg m D.pol) * Nat.card {P : D.T // (l : Zb) ∉ P.1} +
      omR m D.pol * Module.finrank ℚ D.F := rfl
    rw [← hD.polarization_condition, ← hD.hF]
    refine ⟨?_, fun hle σ x hσ hx => (hG σ x).2 ?_ hσ hx⟩
    · have := (hG (GlobalSetupCyclotomicLemmas.ccA E _ B₀.R) (fun _ => 0)).1
      rw [hP, hdim, hD.tangentBound_eq] at this
      simp only [mul_add, mul_one] at this
      omega
    · rw [hP, hdim, hD.tangentBound_eq]
      simp only [mul_add, mul_one]
      omega
end StrongGlobalSetupConclusion
end FramedDeformation
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

namespace FramedDeformation

theorem strongGlobalSetup_holds (hGP : T.GaloisPointLifting) (hP : T.PathEx) (hTW : T.ExistsTaylorWilesPrimes) (hLo : T.LocEx) (hO : T.OffFam)
    (hC : T.ChainEx) (hF : PolarisedDeformation.K.Fl) (hT : LinearPaths.Tower) (hG : GtSt.GoodDecompositionGroups) : T.StrongGlobalData :=
  Gt2St.strongGlobalSetup_of_parts (GtSt.auxiliaryFieldChoice_of_tower hP hO hT hF) (GtSt.globalDataConstruction_of_goodDecompositionGroups hLo hC hG) (StrongGlobalSetupConclusion.taylorWilesPatchingFrobeniusCoset_holds hTW hGP)

end FramedDeformation

end
