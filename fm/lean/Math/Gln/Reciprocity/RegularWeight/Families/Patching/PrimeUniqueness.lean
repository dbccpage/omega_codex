import Gln.Reciprocity.RegularWeight.Families.GaloisDeformations.KrullIntersection
import Gln.Reciprocity.RegularWeight.Families.GaloisDeformations.ThickenedPoints
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.EndPoint
import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.SaturatedIdeal
import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.TangentSpace
import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.PointHeight
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.FullComponents
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.TangentSpaces
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.PointGluing
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.Representability
import Gln.Reciprocity.RegularWeight.Families.GaloisDeformations.PatchedRingApproximation
import Gln.Reciprocity.RegularWeight.Families.GaloisDeformations.ChartFixedPoint
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.Main
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.OneParameterDatum
import Gln.Reciprocity.RegularWeight.Families.LocalDatum.IdealIndices
import Gln.Reciprocity.RegularWeight.Families.GaloisDeformations.GenericFibrePrimes
import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.IntegralLocalization
import Gln.Reciprocity.RegularWeight.Families.Patching.TorsionFreeFiniteness
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.UnramifiedCharacters
import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.Dilation
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.AbstractStep
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.CoefficientFunctor
import Gln.Reciprocity.RegularWeight.Families.ConeFunctor.CutChain
import Gln.Reciprocity.RegularWeight.Families.GaloisDeformations.WeightStages
import Gln.Reciprocity.RegularWeight.Families.Patching.HeckeActionTransfer
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.PeriodicComplexes.CoinducedRetract
import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.IntegralExtensionDimension
import Gln.Reciprocity.RegularWeight.Families.Patching.KonigLemma
import Gln.Reciprocity.RegularWeight.Families.GaloisDeformations.GramDeterminantTraces
import Gln.Reciprocity.RegularWeight.Families.GaloisDeformations.DepthIdeals
import Gln.Reciprocity.RegularWeight.Families.GaloisDeformations.CharacteristicPolynomialCoefficients
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Refinements.Intertwiner
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation FramedDeformation.UltralimitQuotients

namespace ChangeOfWeight

theorem uniqEHolds : ChangeOfWeight.T.BigPrimeUniqueness := by
  intro l _ E ϖ b c N d G R₀ R A u J f Λ _ _ _ x j ξ a 𝔮 𝔮' fd hϖ hc hcN hN hu hQ hx ht hq hq' hJ hJ'
    h0 h0' hd hd'
  obtain ⟨dom, hl, -⟩ := disc_holds l E A u fd hu
  obtain ⟨Q⟩ := (serEx_holds l E fd).2 R₀ R f
  obtain ⟨K⟩ := existsChart_holds split_holds (proj_holds derF_holds) idem_holds l E ϖ b N G R₀ R A f Q Λ x j
    fd hϖ hN dom hl hQ
  have near : Near ϖ (2 * b + 1) N ((j.comp x).comp Q.g) (ξ.comp Q.g) a := fun s a' h =>
    FramedDeformation.PointMovingEquations.spanAlgebraMapPow_antitone₃ (by omega) (hx _ a' h)
  have h1 := FramedDeformation.smoothPointLift_holds FramedDeformation.htPt_holds
  have K1 := ChangeOfWeight.KrullIntersectionThickenedPoints.kills h1 serEx_holds (tanAdd_holds derF_holds) (relTan_holds lin_holds derF_holds)
    K J 𝔮 ξ a fd hϖ near ht hq hJ h0 hd
  have K2 := ChangeOfWeight.KrullIntersectionThickenedPoints.kills h1 serEx_holds (tanAdd_holds derF_holds) (relTan_holds lin_holds derF_holds)
    K J 𝔮' ξ a fd hϖ near ht hq' hJ' h0' hd'
  apply le_antisymm
  · exact ChangeOfWeight.KrullIntersectionThickenedPoints.krull ξ 𝔮 𝔮' h0' fun C _ _ π k1 k2 ψ k3 k4 => K1 C π k1 k2 ψ k3 (hJ'.trans k4)
  · exact ChangeOfWeight.KrullIntersectionThickenedPoints.krull ξ 𝔮' 𝔮 h0 fun C _ _ π k1 k2 ψ k3 k4 => K2 C π k1 k2 ψ k3 (hJ.trans k4)

end ChangeOfWeight

end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight

noncomputable section
namespace ChangeOfWeight.DilatedRingPoints
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem sub_max (a b c : Ql l) : ‖a - c‖ ≤ max ‖a - b‖ ‖b - c‖ := by
  have := IsUltrametricDist.norm_add_le_max (a - b) (b - c)
  rwa [sub_add_sub_cancel] at this

theorem ptMax (A : CompleteNoetherianLocalAlgebra E) (y : OPt A) (x : A.R) (hx : x ∈ maximalIdeal A.R) : ‖(y x : Ql l)‖ < 1 := by
  rw [← mem_lam]
  by_contra h
  have hu : IsUnit (y x) := by rwa [mem_maximalIdeal, mem_nonunits_iff, not_not] at h
  have h1 : x - algebraMap _ _ (y x) ∈ maximalIdeal A.R :=
    IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top y) (by simp [RingHom.mem_ker])
  have h2 : algebraMap (OE E) A.R (y x) ∈ maximalIdeal A.R := by simpa using sub_mem hx h1
  exact h2 (hu.map _)

def DilatedPointsGivePatchedPoints : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m q k D₀ : ℕ) (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ)
  (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (Z : PatchedRingCoordinates D q k) (Dn : ℕ → Set G) (B : CompleteNoetherianLocalAlgebra E) (η : Fin q → Fin k → B.R)
  (X : (ℕ → G) → B.R) (z₀ : OPt B) (ξ₀ : OPt Z.R) (ε₀ : ℝ) (ϖ : OE E), D.Ok → Z.A U → Z.C U ex Q →
  AutInP D U ex Q Dn Z B η X z₀ ξ₀ D₀ ε₀ → ε₀ < 1 →
  (∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ i j (s : OE E), IsUltrafilterLimit U (fun n => D.R' (γ n) i j) s → ‖(ξ₀ (Z.r γ i j) : Ql l) - s‖ ≤ ε₀) →
  Unif ϖ → ∃ g₀ : B.R, g₀ ≠ 0 ∧ ∃ M₀ : ℕ, ∀ M, M₀ ≤ M → ∀ (B' : CompleteNoetherianLocalAlgebra E) (ι : B.R →ₐ[OE E] B'.R),
    (∀ b, z₀ b = 0 → ι b ∈ spanAlgebraMapPow ϖ M B'.R) → ∀ w : Pt B', w (ι g₀) ≠ 0 → ∃ ψ : Pt Z.R, (∀ v, (Z.α v).map ψ = 1) ∧
      (∀ i b, ψ (Z.η i b) = w (ι (η i b))) ∧ ψ.comp Z.f ∈ V D.R₀ D.J ∧
      (∀ γ, IsSequenceInSubgroup (Gal D.F) γ → Nr ε₀ ((Z.r γ).map ψ) ((Z.r γ).map ξ₀)) ∧
      ∀ γ, (∀ n, γ n ∈ Dn n) → ψ (Z.r γ).toBlocks₁₁.trace = w (ι (X γ))

theorem dilatedPointsGivePatchedPoints_holds₂ : DilatedPointsGivePatchedPoints := by
  intro l _ E m q k D₀ D U ex Q Z Dn B η X z₀ ξ₀ ε₀ ϖ hD hA hC hI h1 hr hϖ
  obtain ⟨g, hg, ε', hε', H⟩ := hI.gal
  obtain ⟨M₀, hM⟩ := small hD.fd hϖ (lt_min hε' (show (0 : ℝ) < 1 / 2 by norm_num))
  refine ⟨g, hg, M₀, fun M hMM B' ι hι w hw => ?_⟩
  have sm : ∀ s, z₀ s = 0 → ‖w (ι s)‖ ≤ min ε' (1 / 2) := fun s hs =>
    hM M hMM B' w _ (Ideal.mem_span_singleton.1 (hι s hs))
  have hη : ∀ i b, ‖w (ι (η i b))‖ < 1 := fun i b => by
    have e0 : z₀ (η i b - algebraMap _ _ (z₀ (η i b))) = 0 := by simp
    have e1 : w (ι (η i b)) = w (ι (η i b - algebraMap _ _ (z₀ (η i b)))) + (z₀ (η i b) : Ql l) := by
      rw [map_sub, map_sub, AlgHom.commutes, AlgHom.commutes]; exact (sub_add_cancel _ _).symm
    rw [e1]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt ((sm _ e0).trans (min_le_right _ _)) (by norm_num)
    · rw [hI.eta]; exact ptMax Z.R ξ₀ _ (hA.eta i b)
  obtain ⟨ψ, a1, a2, a3, a4, a5⟩ := hC.ptG Dn ε₀ _ _ h1 hη
    (H (w.comp ι) (fun s hs => (sm s hs).trans (min_le_left _ _)) hw)
  refine ⟨ψ, a1, a2, a3, fun γ hγ i j => ?_, fun γ hγ => a5 γ hγ fun n => (hI.den n).1 (hγ n)⟩
  obtain ⟨s, hs⟩ := (uLm_holds l E U (fun n => D.R' (γ n) i j) hD.fd).1
  refine (sub_max _ (s : Ql l) _).trans (max_le (a4 γ hγ i j s hs) ?_)
  rw [← norm_neg, neg_sub]
  exact hr γ hγ i j s hs
end ChangeOfWeight.DilatedRingPoints

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements FramedDeformation.NearPointGluing FramedDeformation.FramedLiftFibre ChangeOfWeight

noncomputable section
namespace ChangeOfWeight.ZariskiDensePoints
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem fibC {m q k : ℕ} (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ) (Z : PatchedRingCoordinates D q k) (B : CompleteNoetherianLocalAlgebra E) (z₀ : OPt B)
    (ξ₀ : OPt Z.R) (c₀ : G) (h : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L) (a : (ℕ → G) → OE E) (hm : 0 < m)
    (ϖ : OE E) (K : ℕ) (B' Ω : CompleteNoetherianLocalAlgebra E) (ι : B.R →ₐ[OE E] B'.R) (z' : OPt B') (j : B'.R →ₐ[OE E] Ω.R) (y : OPt Ω)
    (xs : ConjugationFrameVariables m D.pol hm (FramedPlace D.F D.T) → Ω.R) (ρ : GaloisSequenceSubgroup₂ D → BlockMatrix₃ m B'.R) (ρc : BlockMatrix₃ m B'.R) (g g' : BlockMatrix₃ m Ω.R)
    (α : FramedPlace D.F D.T → BlockMatrix₃ m Ω.R) (ψ : Z.R.R →ₐ[OE E] Ω.R) (hC : CentraliserOverDomain) (hD : D.Ok) (hA : Z.A U) (hϖ : ϖ ≠ 0)
    (hG : GRep D.pol (thC D c₀ h) (fun γ => a γ.1) (tP Z ξ₀) (valueAtConstant Z c₀ ξ₀))
    (hS : Spans (fun γ : GaloisSequenceSubgroup₂ D => (tP Z ξ₀ γ).toBlocks₁₁))
    (hiso : ∀ P : Ideal B'.R, P.IsPrime → P ≤ RingHom.ker z' → (RingHom.ker z₀).map ι ≤ P → P = RingHom.ker z')
    (hy : y.comp j = z') (hxs : ∀ i, y (xs i) = 0)
    (hker : RingHom.ker y ≤ (RingHom.ker z').map j ⊔ Ideal.span (Set.range xs))
    (hρ : ∀ γ, (ρ γ).map z' = tP Z ξ₀ γ) (hρc : ρc.map z' = valueAtConstant Z c₀ ξ₀)
    (hg : IsIdentityComponentMultiplierOne D.pol g) (e2 : g' * g = 1)
    (cg : ∀ x, blockCoordinate₂ D.pol (g - 1) x = algebraMap (OE E) Ω.R ϖ ^ K * vg m D.pol hm xs x)
    (cα : ∀ v x, blockCoordinate₂ D.pol (α v - 1) x = algebraMap (OE E) Ω.R ϖ ^ K * xs (Sum.inr (v, x)))
    (r1 : ∀ γ : GaloisSequenceSubgroup₂ D, (Z.r γ.1).map ψ = g * (ρ γ).map j * g') (r2 : (Z.r (cst c₀)).map ψ = g * ρc.map j * g')
    (r3 : ∀ v, (Z.α v).map ψ = ((Z.α v).map ξ₀).map (algebraMap (OE E) Ω.R) * α v) :
    ∀ P : Ideal Ω.R, P.IsPrime → P ≤ RingHom.ker y → (RingHom.ker ξ₀).map ψ ≤ P →
      (RingHom.ker z₀).map (j.comp ι) ≤ P → P = RingHom.ker y := by
  intro P hP hle hmap hι
  have key : ∀ r, ψ r - algebraMap _ _ (ξ₀ r) ∈ P := fun r => by
    have : ψ (r - algebraMap _ _ (ξ₀ r)) ∈ P := hmap (Ideal.mem_map_of_mem _ (by simp))
    rwa [map_sub, AlgHom.commutes] at this
  have yj : ∀ b, y (j b) = z' b := fun b => AlgHom.congr_fun hy b
  have p1 : P.comap j = RingHom.ker z' := by
    refine hiso _ (Ideal.comap_isPrime _ _) (fun b hb => ?_) (Ideal.map_le_iff_le_comap.2 fun b hb => ?_)
    · rw [RingHom.mem_ker, ← yj]; exact hle hb
    · have := (Ideal.map_le_iff_le_comap.1 hι) hb
      exact this
  have key' : ∀ b, j b - algebraMap _ _ (z' b) ∈ P := fun b => by
    have : b - algebraMap _ _ (z' b) ∈ P.comap j := by rw [p1, RingHom.mem_ker]; simp
    rwa [Ideal.mem_comap, map_sub, AlgHom.commutes] at this
  let mk : Ω.R →+* Ω.R ⧸ P := Ideal.Quotient.mk P
  let π : (Ω.R ⧸ P) →ₐ[OE E] OE E := Ideal.Quotient.liftₐ P y fun _ h => hle h
  have com : ∀ (R : BlockMatrix₃ m Z.R.R) (Y : BlockMatrix₃ m B'.R), Y.map z' = R.map ξ₀ → R.map ψ = g * Y.map j * g' →
      (R.map ξ₀).map (algebraMap _ (Ω.R ⧸ P)) * g.map mk = g.map mk * (R.map ξ₀).map (algebraMap _ (Ω.R ⧸ P)) := by
    intro R Y h1 h2
    have s1 : (R.map ψ).map mk = (R.map ξ₀).map (algebraMap _ (Ω.R ⧸ P)) :=
      Matrix.ext fun i i' => Ideal.Quotient.eq.2 (key _)
    have s2 : (Y.map j).map mk = (R.map ξ₀).map (algebraMap _ (Ω.R ⧸ P)) := by
      rw [← h1]; exact Matrix.ext fun i i' => Ideal.Quotient.eq.2 (key' _)
    conv_lhs => rw [← s1, h2]
    rw [← Matrix.map_mul, Matrix.mul_assoc, e2, Matrix.mul_one, Matrix.map_mul, s2]
  have gy : g.map y = 1 := eq_one_of_lieCoord_sub_one_eq_zero (identityComponent_map_block (y : Ω.R →+* OE E) hg) fun x => by
    refine (lieCoord_map_sub_one (y : Ω.R →+* OE E) g x).trans ?_
    rw [cg]; unfold vg
    split_ifs
    · change y (_ * _) = 0
      rw [map_mul, hxs, mul_zero]
    · change y (_ * 0) = 0
      rw [mul_zero, map_zero]
  have g1 : g.map mk = 1 := hC l E m D.pol _ _ _ _ _ (Ω.R ⧸ P) π (g.map mk) ⟨0, hm⟩ hD.fd hG hS (identityComponent_map_block mk hg) gy
    (fun γ => com _ _ (hρ γ) (r1 γ)) (com _ _ hρc r2) fun hp => by
      have := cg (x0 m D.pol hm)
      rw [vg, dif_neg (by simp [hp]), mul_zero] at this
      have e : g (Sum.inl ⟨0, hm⟩) (Sum.inl ⟨0, hm⟩) = 1 := by simpa [blockCoordinate₂, x0, sub_eq_zero] using this
      rw [Matrix.map_apply, e, map_one]
  have mem : ∀ (Y : BlockMatrix₃ m Ω.R) x, Y.map mk = 1 → blockCoordinate₂ D.pol (Y - 1) x ∈ P := fun Y x hY => by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    refine (lieCoord_map_sub_one mk Y x).symm.trans ?_
    rw [hY, sub_self]; unfold blockCoordinate₂; split_ifs <;> rfl
  have hϖP : algebraMap (OE E) Ω.R ϖ ^ K ∉ P := fun hK => by
    have := hle hK
    rw [RingHom.mem_ker, map_pow, AlgHom.commutes] at this
    exact hϖ (pow_eq_zero_iff'.1 this).1
  have cancel : ∀ x, algebraMap (OE E) Ω.R ϖ ^ K * x ∈ P → x ∈ P := fun x hx =>
    (hP.mem_or_mem hx).resolve_left hϖP
  refine le_antisymm hle (hker.trans (sup_le (Ideal.map_le_iff_le_comap.2 p1.ge) (Ideal.span_le.2 ?_)))
  rintro _ ⟨(⟨x, hx⟩ | ⟨v, x⟩), rfl⟩
  · have := mem g x g1
    rw [cg, vg, dif_pos hx] at this
    exact cancel _ this
  · refine cancel _ ?_
    rw [← cα]
    refine mem _ x ?_
    let A0 : BlockMatrix₃ m (Ω.R ⧸ P) := ((Z.α v).map ξ₀).map (algebraMap (OE E) (Ω.R ⧸ P))
    have hu : IsUnit A0 := by
      rw [Matrix.isUnit_iff_isUnit_det]
      have : IsUnit ((Z.α v).map ξ₀).det := FramedDeformation.PolarizationScalarRelation.det_unit' _ fun i i' => by
        have := (hA.gz v).2 i i'
        have h2 : ξ₀ ((Z.α v - 1) i i') ∈ maximalIdeal (OE E) := by
          rw [mem_lam]; exact ChangeOfWeight.DilatedRingPoints.ptMax Z.R ξ₀ _ this
        simpa [Matrix.map_apply, Matrix.one_apply, apply_ite ξ₀] using h2
      have e : A0.det = algebraMap (OE E) (Ω.R ⧸ P) ((Z.α v).map ξ₀).det := (RingHom.map_det _ _).symm
      rw [e]; exact this.map _
    have s1 : ((Z.α v).map ψ).map mk = A0 := Matrix.ext fun i i' => Ideal.Quotient.eq.2 (key _)
    rw [r3, Matrix.map_mul] at s1
    have s2 : ((((Z.α v).map ξ₀).map (algebraMap (OE E) Ω.R)).map mk) = A0 := by
      ext i i'; simp [A0, mk]
    rw [s2] at s1
    exact hu.mul_left_cancel (s1.trans (Matrix.mul_one A0).symm)

end ChangeOfWeight.ZariskiDensePoints
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace ChangeOfWeight.ZariskiDensePoints
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem congGen {R Ω : CompleteNoetherianLocalAlgebra E} (ψ : R.R →ₐ[OE E] Ω.R) (ξ : R.R →ₐ[OE E] OE E) (J : Ideal Ω.R) {I : Type}
    (y : I → R.R) (hy : ∀ i, ψ (y i) - algebraMap _ _ (ξ (y i)) ∈ J)
    (hgen : ∀ (r : R.R) (N : ℕ), ∃ a ∈ Algebra.adjoin (OE E) (Set.range y), r - a ∈ maximalIdeal R.R ^ N)
    (r : R.R) : ψ r - algebraMap _ _ (ξ r) ∈ J := by
  let f : R.R →ₐ[OE E] Ω.R ⧸ J := (Ideal.Quotient.mkₐ (OE E) J).comp ψ
  let f' : R.R →ₐ[OE E] Ω.R ⧸ J := (Ideal.Quotient.mkₐ (OE E) J).comp ((Algebra.ofId (OE E) Ω.R).comp ξ)
  have hadj : Algebra.adjoin (OE E) (Set.range y) ≤ AlgHom.equalizer f f' := Algebra.adjoin_le (by
    rintro _ ⟨i, rfl⟩
    exact Ideal.Quotient.eq.2 (hy i))
  let φ : R.R →ₐ[OE E] Ω.R := (Algebra.ofId (OE E) Ω.R).comp ξ
  have h1 : maximalIdeal R.R ≤ (maximalIdeal Ω.R).comap ψ := fun x hx => LocalLiftingRing.A.map_max ψ hx
  have h2 : maximalIdeal R.R ≤ (maximalIdeal Ω.R).comap φ := fun x hx =>
    Ω.lam (ξ x) (ChangeOfWeight.DilatedRingPoints.ptMax R ξ x hx)
  have hcl : ∀ d : Ω.R, (∀ N : ℕ, ∃ e ∈ maximalIdeal Ω.R ^ N, d - e ∈ J) → d ∈ J := by
    intro d hd
    have hb := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (R := Ω.R) (M := Ω.R ⧸ J) (maximalIdeal Ω.R)
      (maximalIdeal.isMaximal Ω.R).ne_top
    have hmem : (Ideal.Quotient.mk J d : Ω.R ⧸ J) ∈ (⨅ i : ℕ, (maximalIdeal Ω.R) ^ i • ⊤ : Submodule Ω.R (Ω.R ⧸ J)) := by
      refine Submodule.mem_iInf _ |>.2 fun N => ?_
      obtain ⟨e, he, hde⟩ := hd N
      have e1 : (Ideal.Quotient.mk J d : Ω.R ⧸ J) = e • (Ideal.Quotient.mk J 1 : Ω.R ⧸ J) := by
        rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, mul_one]
        exact Ideal.Quotient.eq.2 hde
      rw [e1]
      exact Submodule.smul_mem_smul he Submodule.mem_top
    rw [hb, Submodule.mem_bot] at hmem
    exact Ideal.Quotient.eq_zero_iff_mem.1 hmem
  refine hcl _ fun N => ?_
  obtain ⟨a, ha, hra⟩ := hgen r N
  have q1 : ψ (r - a) ∈ maximalIdeal Ω.R ^ N := Ideal.le_comap_pow ψ N (Ideal.pow_right_mono h1 N hra)
  have q2 : φ (r - a) ∈ maximalIdeal Ω.R ^ N := Ideal.le_comap_pow φ N (Ideal.pow_right_mono h2 N hra)
  have q3 : f a = f' a := hadj ha
  refine ⟨ψ (r - a) - φ (r - a), sub_mem q1 q2, ?_⟩
  have q4 : ψ a - φ a ∈ J := Ideal.Quotient.eq.1 q3
  have e : ψ r - algebraMap (OE E) Ω.R (ξ r) - (ψ (r - a) - φ (r - a)) = ψ a - φ a := by
    simp only [map_sub, φ, AlgHom.comp_apply, Algebra.ofId_apply]; ring
  rw [e]; exact q4

end ChangeOfWeight.ZariskiDensePoints
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements FramedDeformation.PatchedFullnessProof ChangeOfWeight

noncomputable section
namespace ChangeOfWeight.ZariskiDensePoints
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem idMul {A : Type} [CommRing A] {m : ℕ} {I : Ideal A} {X Y : BlockMatrix₃ m A} (hX : ∀ i j, (X - 1) i j ∈ I)
    (hY : ∀ i j, (Y - 1) i j ∈ I) (i j) : (X * Y - 1) i j ∈ I := by
  have : X * Y - 1 = (X - 1) * Y + (Y - 1) := by rw [Matrix.sub_mul, Matrix.one_mul]; abel
  rw [this, Matrix.add_apply, Matrix.mul_apply]
  exact add_mem (sum_mem fun k _ => I.mul_mem_right _ (hX i k)) (hY i j)

theorem mapQ {A : Type} [CommRing A] {ι κ : Type} (J : Ideal A) {X Y : Matrix ι κ A}
    (h : X.map (Ideal.Quotient.mk J) = Y.map (Ideal.Quotient.mk J)) (i j) : X i j - Y i j ∈ J :=
  Ideal.Quotient.eq.1 (congrFun (congrFun h i) j)

theorem mapQ' {A : Type} [CommRing A] {ι κ : Type} (J : Ideal A) {X Y : Matrix ι κ A}
    (h : ∀ i j, X i j - Y i j ∈ J) : X.map (Ideal.Quotient.mk J) = Y.map (Ideal.Quotient.mk J) :=
  Matrix.ext fun i j => Ideal.Quotient.eq.2 (h i j)

set_option maxHeartbeats 3200000 in
theorem dilatedTraceCore_of_chart (hCh : Chart) (hRp : RepresentationFromDensePoints) (hCe : CentraliserOverDomain) : ChangeOfWeight.T.DilatedTraceCore := by
  intro l _ E m q k D₀ K D U ex Q Z B η z₀ ξ₀ ϖ ε₀ c₀ hc3 a Φ hOk hA hC hU hϖ hε0 hε1 hLF hc0F hc1
    hc2 hsym ha hRig hSp hReg hBd heta hdil
  have fd := hOk.fd
  have hm := hOk.pos
  obtain ⟨-, hPf, v₀, hd1, -, -⟩ := tangentCount_holds l E m D hOk
  have hGRs := patchedRingMapShape_holds l E m q k D U Z c₀ hc3 a (OE E) ξ₀ (fun γ => a γ.1) hA hLF hc0F hc1 hc2 hsym ha
    (fun γ => rfl)
  obtain ⟨c, hRep⟩ := hRp l E m ϖ D.pol (GaloisSequenceSubgroup₂ D) (thC D c₀ hc3) (fun γ => a γ.1) (tP Z ξ₀) (valueAtConstant Z c₀ ξ₀) fd
    hϖ hm (conj_sequence_involutive D c₀ hc3 hc2) hGRs hSp hReg
  obtain ⟨K₀, hK⟩ := congruenceImpliesNear_holds l E ϖ ε₀ fd hϖ hε0
  obtain ⟨B', ι, z', X', ⟨hB'd, hz'ι, hιinj, hB'dim, hιM, hiso'⟩, hX', hden⟩ := hdil (c + K₀ + K + 1)
  set M := c + K₀ + K + 1 with hMdef
  let Pr : Pt B' → Prop := fun w => ∃ ψw : Pt Z.R, Φ (w.comp ι) ψw ∧ (∀ v, (Z.α v).map ψw = 1) ∧
    (∀ i b, ψw (Z.η i b) = w (ι (η i b))) ∧ (∀ γ, IsSequenceInSubgroup (Gal D.F) γ → Nr ε₀ ((Z.r γ).map ψw) ((Z.r γ).map ξ₀)) ∧
    ∀ γ, IsSequenceInSubgroup (Gal D.L) γ → ψw (Z.r γ).toBlocks₁₁.trace = w (X' γ)
  have hDns : IsZariskiDensePoints B' Pr := fun x hx => by
    obtain ⟨w, ψw, h1, h2, h3, h4, h5, h6⟩ := hden x hx
    exact ⟨w, h1, ψw, h2, h3, h4, h5, h6⟩
  let Xv : GaloisSequenceSubgroup₂ D → B'.R := fun γ => X' γ.1
  have hγL : ∀ γ : GaloisSequenceSubgroup₂ D, IsSequenceInSubgroup (Gal D.L) γ.1 := fun γ n => γ.2 n trivial
  have hPts' : ∀ w : Pt B', Pr w → ∃ ψw : Pt Z.R, Φ (w.comp ι) ψw ∧ (∀ v, (Z.α v).map ψw = 1) ∧
      (∀ i b, ψw (Z.η i b) = w (ι (η i b))) ∧ (∀ γ, IsSequenceInSubgroup (Gal D.F) γ → Nr ε₀ ((Z.r γ).map ψw) ((Z.r γ).map ξ₀)) ∧
      ∀ γ : GaloisSequenceSubgroup₂ D, ψw (Z.r γ.1).toBlocks₁₁.trace = w (Xv γ) := by
    intro w ⟨ψw, h1, h2, h3, h4, h5⟩
    exact ⟨ψw, h1, h2, h3, h4, fun γ => h5 _ (hγL γ)⟩
  have hXv : ∀ γ : GaloisSequenceSubgroup₂ D, z' (Xv γ) = (tP Z ξ₀ γ).toBlocks₁₁.trace ∧
      Xv γ - algebraMap _ _ (tP Z ξ₀ γ).toBlocks₁₁.trace ∈ spanAlgebraMapPow ϖ M B'.R := by
    intro γ
    have e1 : (tP Z ξ₀ γ).toBlocks₁₁.trace = ξ₀ (Z.r γ.1).toBlocks₁₁.trace := by rw [trMap ξ₀]; rfl
    rw [e1]
    exact ⟨(hX' γ.1 (hγL γ)).2, (hX' γ.1 (hγL γ)).1⟩
  obtain ⟨ρ, ρc, hGRρ, hρcz, hρcC, hρ⟩ := hRep B' z' Xv Pr M (by omega) hB'd hDns hXv
    (fun w hw => by
      obtain ⟨ψ, -, -, -, -, h5⟩ := hPts' w hw
      refine ⟨tP Z ψ, valueAtConstant Z c₀ ψ, patchedRingMapShape_holds l E m q k D U Z c₀ hc3 a (Ql l) ψ (fun γ => (a γ.1 : Ql l)) hA hLF
        hc0F hc1 hc2 hsym ha (fun γ => rfl), fun γ => ?_⟩
      rw [← h5 γ, trMap ψ]; rfl)
  have hnear : ∀ w : Pt B', (∀ γ, Nr ε₀ ((ρ γ).map w) (tP Z ξ₀ γ)) ∧ Nr ε₀ (ρc.map w) (valueAtConstant Z c₀ ξ₀) :=
    fun w => ⟨fun γ => hK (M - c) (by omega) B' w _ _ (ρ γ) (tP Z ξ₀ γ) (hρ γ).2.2,
      hK _ (by omega) B' w _ _ ρc (valueAtConstant Z c₀ ξ₀) hρcC⟩
  have : Fintype (FramedPlace D.F D.T) := @Fintype.ofFinite _ hPf
  obtain ⟨hΩd, hjinj, hΩdim, hxm, hyj, hyx, hker⟩ :=
    copDomC B' z' (ConjugationFrameVariables m D.pol hm (FramedPlace D.F D.T)) D₀ hB'd hB'dim
  set n := Fintype.card (ConjugationFrameVariables m D.pol hm (FramedPlace D.F D.T)) with hn
  let Ω := FramedDeformation.PowerSeriesExtension.psC B' n
  let j : B'.R →ₐ[OE E] Ω.R := FramedDeformation.PowerSeriesExtension.powerSeriesConstants B' n
  let xs : ConjugationFrameVariables m D.pol hm (FramedPlace D.F D.T) → Ω.R := fun i => MvPowerSeries.X (Fintype.equivFin _ i)
  let y : OPt Ω := FramedDeformation.PowerSeriesExtension.yC B' n z'
  have hDΩ : IsZariskiDensePoints Ω (fun W => Pr (W.comp j)) := zariskiDense_powerSeries fd B' n Pr hDns
  have hvm : ∀ x, algebraMap (OE E) Ω.R ϖ ^ (K + 1) * vg m D.pol hm xs x ∈ maximalIdeal Ω.R := by
    intro x; refine Ideal.mul_mem_left _ _ ?_; unfold vg; split_ifs
    exacts [hxm _, zero_mem _]
  obtain ⟨g, g', hg, hg', hgg', hg'g, hcrd, hgI⟩ :=
    hCh m D.pol Ω.R (fun x => algebraMap (OE E) Ω.R ϖ ^ (K + 1) * vg m D.pol hm xs x) hvm
  choose αc αc' hα1 hα2 hα3 hα4 hα5 hα6 using fun v : FramedPlace D.F D.T =>
    hCh m D.pol Ω.R (fun x => algebraMap (OE E) Ω.R ϖ ^ (K + 1) * xs (Sum.inr (v, x)))
      (fun x => Ideal.mul_mem_left _ _ (hxm _))
  have hgm : ∀ i j, (g - 1) i j ∈ maximalIdeal Ω.R ∧ (g' - 1) i j ∈ maximalIdeal Ω.R := hgI _ le_rfl hvm
  let A0 : FramedPlace D.F D.T → BlockMatrix₃ m Ω.R := fun v => ((Z.α v).map ξ₀).map (algebraMap (OE E) Ω.R)
  let α : FramedPlace D.F D.T → BlockMatrix₃ m Ω.R := fun v => A0 v * αc v
  have hA0 : ∀ v i j, (A0 v - 1) i j ∈ maximalIdeal Ω.R := fun v i j => by
    have h1 := (hA.gz v).2 i j
    have h2 := ChangeOfWeight.DilatedRingPoints.ptMax Z.R ξ₀ _ h1
    have h3 := Ω.lam _ h2
    have e : (A0 v - 1) i j = algebraMap (OE E) Ω.R (ξ₀ ((Z.α v - 1) i j)) := by
      simp [A0, Matrix.one_apply, apply_ite ξ₀, apply_ite (algebraMap (OE E) Ω.R)]
    rw [e]; exact h3
  have hαm : ∀ v, IsIdentityComponentMultiplierOne D.pol (α v) ∧ ∀ i j, (α v - 1) i j ∈ maximalIdeal Ω.R := fun v =>
    ⟨FramedDeformation.NearPointGluing.identityComponent_mul (FramedDeformation.NearPointGluing.identityComponent_map_block _ (FramedDeformation.NearPointGluing.identityComponent_map_block (ξ₀ : Z.R.R →+* OE E) (hA.gz v).1)) (hα1 v),
      idMul (hA0 v) fun i j => (hα6 v _ le_rfl (fun x => Ideal.mul_mem_left _ _ (hxm _)) i j).1⟩
  let I := (GaloisSequenceSubgroup₂ D × (Fin m ⊕ Fin m) × (Fin m ⊕ Fin m)) ⊕ ((Fin m ⊕ Fin m) × (Fin m ⊕ Fin m)) ⊕
    (FramedPlace D.F D.T × (Fin m ⊕ Fin m) × (Fin m ⊕ Fin m)) ⊕ (Fin q × Fin k)
  let yI : I → Z.R.R := Sum.elim (fun p => Z.r p.1.1 p.2.1 p.2.2) (Sum.elim (fun p => Z.r (cst c₀) p.1 p.2)
    (Sum.elim (fun p => Z.α p.1 p.2.1 p.2.2) (fun p => Z.η p.1 p.2)))
  let vI : I → Ω.R := Sum.elim (fun p => (g * (ρ p.1).map j * g') p.2.1 p.2.2)
    (Sum.elim (fun p => (g * ρc.map j * g') p.1 p.2)
    (Sum.elim (fun p => α p.1 p.2.1 p.2.2) (fun p => j (ι (η p.1 p.2)))))
  have hgen : ∀ (r : Z.R.R) (K : ℕ), ∃ b ∈ Algebra.adjoin (OE E) (Set.range yI),
      r - b ∈ maximalIdeal Z.R.R ^ K := by
    intro r K
    obtain ⟨b, hb, hrb⟩ := hA.gen v₀ r K
    refine ⟨b, (Algebra.adjoin_le ?_) hb, hrb⟩
    have hdc : (D.c v₀ : G) * c₀ ∈ Gal D.L := hOk.cm.two _ (D.c v₀).2 _ hc0F hd1 hc1
    have hd : Z.r (fun _ => (D.c v₀ : G)) = Z.r (cst ((D.c v₀ : G) * c₀)) * Z.r (cst c₀) := by
      rw [← hA.mul (cst ((D.c v₀ : G) * c₀)) (cst c₀) (fun n => hLF hdc) (fun n => hc0F)]
      congr 1; funext n; simp [cst, mul_assoc, hc2]
    rintro x (⟨γ, hγ, i, j', rfl⟩ | ⟨i, j', rfl⟩ | ⟨v, i, j', rfl⟩ | ⟨i, b', rfl⟩)
    · exact Algebra.subset_adjoin ⟨Sum.inl (⟨γ, fun n _ => hγ n⟩, i, j'), rfl⟩
    · rw [hd, Matrix.mul_apply]
      exact Subalgebra.sum_mem _ fun k' _ => Subalgebra.mul_mem _
        (Algebra.subset_adjoin ⟨Sum.inl (⟨cst ((D.c v₀ : G) * c₀), fun n _ => hdc⟩, i, k'), rfl⟩)
        (Algebra.subset_adjoin ⟨Sum.inr (Sum.inl (k', j')), rfl⟩)
    · exact Algebra.subset_adjoin ⟨Sum.inr (Sum.inr (Sum.inl (v, i, j'))), rfl⟩
    · exact Algebra.subset_adjoin ⟨Sum.inr (Sum.inr (Sum.inr (i, b'))), rfl⟩
  have hagr : ∀ W : Pt Ω, Pr (W.comp j) → ∃ (ψw ψ' : Pt Z.R) (κ : BlockMatrix₃ m (Ql l)), Φ ((W.comp j).comp ι) ψw ∧
      (∀ v, (Z.α v).map ψw = 1) ∧ (∀ i, ψ' (yI i) = W (vI i)) ∧ IsIdentityComponentMultiplierOne D.pol κ ∧ (∀ i j, ‖(κ - 1) i j‖ < 1) ∧
      ∀ γ, IsSequenceInSubgroup (Gal D.F) γ → (Z.r γ).map ψ' * κ = κ * (Z.r γ).map ψw := by
    intro W hW
    obtain ⟨ψw, h0, h1, h2, h3, h4⟩ := hPts' (W.comp j) hW
    obtain ⟨ψ', κ, e1, e2, e3, e4, k1, k2, k3⟩ := glueW D U ex Q Z c₀ hc3 a ξ₀ ε₀ B' Ω j ρ ρc g g' α
      (fun i b => ι (η i b)) Xv hOk hA hC hLF hc0F hc1 hc2 hsym ha hRig hGRρ hnear (fun γ => (hρ γ).2.1) hg hgg'
      (fun i j => (hgm i j).1) hαm W ψw h1 h2 h3 h4
    refine ⟨ψw, ψ', κ, h0, h1, ?_, k1, k2, k3⟩
    rintro (⟨γ, i, j'⟩ | ⟨i, j'⟩ | ⟨v, i, j'⟩ | ⟨i, b'⟩)
    · exact congrFun (congrFun (e1 γ) i) j'
    · exact congrFun (congrFun e2 i) j'
    · exact congrFun (congrFun (e3 v) i) j'
    · exact e4 i b'
  obtain ⟨ψ, hψv, hψl⟩ := ptGlueD fd Z.R Ω I yI vI (fun W => Pr (W.comp j)) hΩd hDΩ hgen
    (fun W hW => by
      obtain ⟨-, ψ', -, -, -, h, -⟩ := hagr W hW
      exact ⟨ψ', h⟩)
  have hψr : ∀ γ : GaloisSequenceSubgroup₂ D, (Z.r γ.1).map ψ = g * (ρ γ).map j * g' := fun γ => by
    ext i j'; exact hψv (Sum.inl (γ, i, j'))
  have hψc : (Z.r (cst c₀)).map ψ = g * ρc.map j * g' := by
    ext i j'; exact hψv (Sum.inr (Sum.inl (i, j')))
  have hψα : ∀ v, (Z.α v).map ψ = α v := fun v => by
    ext i j'; exact hψv (Sum.inr (Sum.inr (Sum.inl (v, i, j'))))
  have hψη : ∀ i b, ψ (Z.η i b) = j (ι (η i b)) := fun i b => hψv (Sum.inr (Sum.inr (Sum.inr (i, b))))
  have hyker : RingHom.ker y ≤ maximalIdeal Ω.R := kerLe y
  have hgI' := hgI (RingHom.ker y) hyker (fun x => RingHom.mem_ker.2 (by
    rw [map_mul]; unfold vg; split_ifs
    · rw [hyx, mul_zero]
    · rw [map_zero, mul_zero]))
  have hg1 : g.map y = 1 := map_eq_one_of_sub_one_mem_ker Ω y g fun i j' => (hgI' i j').1
  have hg'1 : g'.map y = 1 := map_eq_one_of_sub_one_mem_ker Ω y g' fun i j' => (hgI' i j').2
  have hαc1 : ∀ v, (αc v).map y = 1 := fun v => map_eq_one_of_sub_one_mem_ker Ω y (αc v) fun i j' =>
    (hα6 v (RingHom.ker y) hyker (fun x => RingHom.mem_ker.2 (by rw [map_mul, hyx, mul_zero])) i j').1
  have hαy : ∀ v, (α v).map y = (Z.α v).map ξ₀ := fun v => by
    show (A0 v * αc v).map y = _
    rw [Matrix.map_mul, hαc1, Matrix.mul_one]
    ext i j'; simp [A0]
  have hyψ : (OPt.pt y).comp ψ = OPt.pt ξ₀ := by
    apply hψl
    rintro (⟨γ, i, j'⟩ | ⟨i, j'⟩ | ⟨v, i, j'⟩ | ⟨i, b'⟩)
    · have e := yConj Ω B' j y g g' (ρ γ) hg1 hg'1
      rw [hyj, (hρ γ).1] at e
      exact congrArg (Algebra.ofId (OE E) (Ql l)) (congrFun (congrFun e i) j').symm
    · have e := yConj Ω B' j y g g' ρc hg1 hg'1
      rw [hyj, hρcz] at e
      exact congrArg (Algebra.ofId (OE E) (Ql l)) (congrFun (congrFun e i) j').symm
    · exact congrArg (Algebra.ofId (OE E) (Ql l)) (congrFun (congrFun (hαy v) i) j').symm
    · have e : y (j (ι (η i b'))) = z₀ (η i b') := by rw [← hz'ι, ← hyj]; rfl
      have e2 : ξ₀ (Z.η i b') = y (j (ι (η i b'))) := by rw [e, heta]
      exact congrArg (Algebra.ofId (OE E) (Ql l)) e2
  have inj : Function.Injective (Algebra.ofId (OE E) (Ql l)) := Subtype.val_injective
  have hyψ' : y.comp ψ = ξ₀ := AlgHom.ext fun r => inj (AlgHom.congr_fun hyψ r)
  have hyι : y.comp (j.comp ι) = z₀ := AlgHom.ext fun b => by
    show y (j (ι b)) = z₀ b
    rw [show y (j (ι b)) = z' (ι b) from AlgHom.congr_fun hyj (ι b)]
    exact AlgHom.congr_fun hz'ι b
  let J := spanAlgebraMapPow ϖ (K + 1) Ω.R
  have hJm : J ≤ maximalIdeal Ω.R := Ideal.span_le.2 (Set.singleton_subset_iff.2
    (Ideal.pow_mem_of_mem _ (FramedDeformation.PolarizedTraceRelation.alg_pi_max hϖ y) _ (Nat.succ_pos K)))
  have hJx : ∀ x : Ω.R, algebraMap (OE E) Ω.R ϖ ^ (K + 1) * x ∈ J := fun x =>
    Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have hjM : ∀ b : B'.R, b ∈ spanAlgebraMapPow ϖ M B'.R → j b ∈ J := fun b hb => by
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.1 hb
    have : j b ∈ spanAlgebraMapPow ϖ M Ω.R := Ideal.mem_span_singleton.2 ⟨j d, by rw [hd, map_mul, map_pow, AlgHom.commutes]⟩
    exact FramedDeformation.PseudoRepRealisationAssembly.spanAlgebraMapPow_anti₃ ϖ Ω.R (by omega) this
  have hgJ := hgI J hJm fun x => hJx _
  have hc3' : ∀ (P : BlockMatrix₃ m B'.R) (Qm : BlockMatrix₃ m (OE E)),
      Cng (algebraMap _ B'.R ϖ ^ (M - c)) P (Qm.map (algebraMap _ _)) →
      ∀ i j', (g * P.map j * g') i j' - algebraMap _ _ (Qm i j') ∈ J := by
    intro P Qm hPQ
    have e1 : g.map (Ideal.Quotient.mk J) = (1 : BlockMatrix₃ m Ω.R).map (Ideal.Quotient.mk J) :=
      mapQ' J fun i j' => by rw [← Matrix.sub_apply]; exact (hgJ i j').1
    have e2 : g'.map (Ideal.Quotient.mk J) = (1 : BlockMatrix₃ m Ω.R).map (Ideal.Quotient.mk J) :=
      mapQ' J fun i j' => by rw [← Matrix.sub_apply]; exact (hgJ i j').2
    have e3 : (P.map j).map (Ideal.Quotient.mk J) = (Qm.map (algebraMap (OE E) Ω.R)).map (Ideal.Quotient.mk J) :=
      mapQ' J fun i j' => by
        obtain ⟨d, hd⟩ := hPQ i j'
        have h1 : j (P i j' - algebraMap _ _ (Qm i j')) ∈ spanAlgebraMapPow ϖ (M - c) Ω.R :=
          Ideal.mem_span_singleton.2 ⟨j d, by rw [Matrix.map_apply] at hd; rw [hd, map_mul, map_pow, AlgHom.commutes]⟩
        have h2 := FramedDeformation.PseudoRepRealisationAssembly.spanAlgebraMapPow_anti₃ ϖ Ω.R (show K + 1 ≤ M - c by omega) h1
        simpa [map_sub, AlgHom.commutes] using h2
    have e4 := mapQ J (X := g * P.map j * g') (Y := Qm.map (algebraMap (OE E) Ω.R)) (by
      rw [Matrix.map_mul, Matrix.map_mul, e1, e2, e3, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul,
        Matrix.mul_one])
    exact e4
  have hψJ : ∀ x, ψ x - algebraMap _ _ (ξ₀ x) ∈ J := congGen ψ ξ₀ J yI (fun i => by
    rcases i with ⟨γ, i, j'⟩ | ⟨i, j'⟩ | ⟨v, i, j'⟩ | ⟨i, b'⟩
    · rw [hψv]; exact hc3' (ρ γ) (tP Z ξ₀ γ) (hρ γ).2.2 i j'
    · rw [hψv]; exact hc3' ρc (valueAtConstant Z c₀ ξ₀) hρcC i j'
    · rw [hψv]
      show (A0 v * αc v) i j' - algebraMap (OE E) Ω.R (ξ₀ (Z.α v i j')) ∈ J
      have e : algebraMap (OE E) Ω.R (ξ₀ (Z.α v i j')) = A0 v i j' := by simp [A0]
      rw [e, ← Matrix.sub_apply, ← Matrix.mul_one (A0 v), Matrix.mul_assoc, Matrix.one_mul, ← Matrix.mul_sub,
        Matrix.mul_apply]
      exact sum_mem fun k' _ => J.mul_mem_left _ (hα6 v J hJm (fun x => hJx _) k' j').1
    · rw [hψv]
      show j (ι (η i b')) - algebraMap (OE E) Ω.R (ξ₀ (Z.η i b')) ∈ J
      rw [← heta, ← AlgHom.commutes j, ← AlgHom.commutes ι, ← map_sub, ← map_sub]
      exact hjM _ (hιM _ (by simp))) hgen
  have hιK : ∀ b, (j.comp ι) b - algebraMap _ _ (z₀ b) ∈ spanAlgebraMapPow ϖ K Ω.R := fun b => by
    refine FramedDeformation.PseudoRepRealisationAssembly.spanAlgebraMapPow_anti₃ ϖ Ω.R (Nat.le_succ K) ?_
    show j (ι b) - algebraMap (OE E) Ω.R (z₀ b) ∈ J
    rw [← AlgHom.commutes j, ← AlgHom.commutes ι, ← map_sub, ← map_sub]
    exact hjM _ (hιM _ (by simp))
  have exists_place_above₆ := fibC D U Z B z₀ ξ₀ c₀ hc3 a hm ϖ (K + 1) B' Ω ι z' j y xs ρ ρc g g' αc ψ hCe hOk hA
    (FramedDeformation.PolarizedTraceRelation.pi_ne hϖ) hGRs hSp hiso' hyj hyx hker (fun γ => (hρ γ).1) hρcz hg hg'g hcrd hα5 hψr hψc hψα
  refine ⟨Ω, ψ, j.comp ι, y, hΩd, hjinj.comp hιinj, hyι, hyψ', fun x => FramedDeformation.PseudoRepRealisationAssembly.spanAlgebraMapPow_anti₃ ϖ Ω.R (Nat.le_succ K)
    (hψJ x), hιK, fun D₁ hD₁ => ?_, exists_place_above₆, hψη, ?_⟩
  · have hcard := conjugationFrameVariableCount_holds m D.pol hm (FramedPlace D.F D.T)
    refine le_trans ?_ hΩdim
    have : D₁ + 1 ≤ D₀ + n + 1 := by
      generalize Nat.card (Omg m D.pol) * (Nat.card (FramedPlace D.F D.T) + 1) = N at hD₁ hcard
      split_ifs at hD₁ hcard <;> omega
    exact_mod_cast this
  · intro x hx
    obtain ⟨W, hWx, hW⟩ := hDΩ x hx
    obtain ⟨ψw, ψ', κ, h0, h1, h2, k1, k2, k3⟩ := hagr W hW
    have e := hψl W ψ' h2
    refine ⟨W, ψw, κ, hWx, ?_, h1, k1, k2, fun γ hγ => ?_⟩
    · have : W.comp (j.comp ι) = (W.comp j).comp ι := (AlgHom.comp_assoc _ _ _).symm
      rw [this]; exact h0
    · rw [e]; exact k3 γ hγ

end ChangeOfWeight.ZariskiDensePoints
end
end
section

theorem ChangeOfWeight.dilatedTraceCore_holds : ChangeOfWeight.T.DilatedTraceCore :=
  ChangeOfWeight.ZariskiDensePoints.dilatedTraceCore_of_chart FramedDeformation.GlobalPatchedRing.chart_holds
    (ChangeOfWeight.ZariskiDensePoints.representationFromDensePoints_of_repOneD_rigL (ChangeOfWeight.ZariskiDensePoints.repOneD FramedDeformation.PseudoRepRealisationStatements.val_holds FramedDeformation.PseudoRepRealisationStatements.eigenProductRankOne_holds
      (FramedDeformation.CharpolyRootQuotientProof.charpolyRootQuotient_of_hk_spl_hs_rk1_val FramedDeformation.HankelCharpolyStatements.hankelCharpolyFromTraces_holds FramedDeformation.HankelCharpolyStatements.spl_holds FramedDeformation.HankelCharpolyStatements.hs_holds FramedDeformation.PseudoRepRealisationStatements.eigenProductRankOne_holds
        FramedDeformation.PseudoRepRealisationStatements.val_holds)
      FramedDeformation.PseudoRepRealisationStatements.invertiblePairingChoice_holds FramedDeformation.PseudoRepIdentityAtPoints.ptId FramedDeformation.PseudoRepAdjugateGluing.glue) FramedDeformation.GlobalPatchedRing.generalLinearRigidity_holds)
    FramedDeformation.GlobalPatchedRing.centraliserOverDomain_holds
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

namespace ChangeOfWeight

theorem clFibHolds (h : ChangeOfWeight.T.FullComponentFixedWeight) : ChangeOfWeight.T.ClFib := by
  intro l _ E m q k D U ex Q Dn A Δ Tp _ _ _ _ F δ c₀ hc a ε₀ z₀ ξ₀ a₀ hOk hAt P hP hPz hSup
  obtain ⟨D₀, B, Ω, cB, ψ, ι, hdim, -, -, hΩ, -, -, -, -, hker, hJ, hkd⟩ :=
    h F δ c₀ hc a ε₀ z₀ ξ₀ a₀ hOk hAt P hP hPz hSup
  have hpr : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  have hle := dimEHolds l E F.ϖ F.b F.c F.N F.d F.G₀ D.R₀ F.Z.R F.A₀ F.u₀ F.J' F.Z.f F.Λ F.xΛ F.jΛ ξ₀ a₀
    (RingHom.ker ψ) hOk.dok.fd hOk.unif (by have := hOk.cN.1; omega) hOk.cN.2.1 hOk.cN.2.2 hOk.disc hOk.quasiProjective
    hAt.near hAt.tan hpr hJ hker
  have h2 := hkd.trans hle
  have h3 : D₀ + F.fr + 1 ≤ F.d + F.G₀ + 1 := by exact_mod_cast h2
  have h4 : D₀ ≤ δ := by have := hOk.dlt; omega
  rw [hdim]; exact_mod_cast h4

theorem HeckePointOfKernel.ptOfKer {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ}
    {A Δ Tp : Type} [CommRing A] [Algebra (OE E) A] [Monoid Δ] [One Tp] (F : FixedWeightSetting E m q k D U A Δ Tp)
    (Dn : ℕ → Set G) (P : Ideal (F.𝒜.𝔇.Tr l)) [P.IsPrime] (hSup : F.𝒜.𝒦.Sup P F.V)
    (hfin : ∀ j, IsFiniteAfterInvertingP ((F.𝒜.𝔇.alg l).comp (F.sA : F.S.R →+* A)) l (F.𝒜.𝒦.K j F.V))
    {B Ω : CompleteNoetherianLocalAlgebra E} (cB : MvPolynomial (HeckePolynomialVariable Dn m Tp) F.S.R →+* B.R) (ψ : F.Z.R.R →ₐ[OE E] Ω.R)
    (ι : B.R →ₐ[OE E] Ω.R) (hcB : ∀ p, cB p = 0 ↔ F.α Dn p ∈ P)
    (hTh : ∀ (γ : {γ : ℕ → G // ∀ n, γ n ∈ Dn n}) (i : Fin m),
      ψ ((F.Z.r γ.1).toBlocks₁₁.charpoly.coeff i) = ι (cB (MvPolynomial.X (Sum.inl (γ, i)))))
    (hS : ∀ s, ψ (F.sZ s) = ι (cB (MvPolynomial.C s))) (ξ : OPt F.Z.R) (hk : RingHom.ker ψ ≤ RingHom.ker ξ) :
    ∃ z : F.𝒜.𝔇.Tr l →+* Ql l, F.HeckeGaloisLinkedPlain Dn z (OPt.pt ξ) ∧ P ≤ RingHom.ker z := by
  obtain ⟨j, hj⟩ := hSup
  refine HeckePointOfKernel.heckePt F Dn P j hj (hfin j) ξ fun p hp => ?_
  have h0 : cB (MvPolynomial.rename Sum.inl p) = 0 := (hcB _).2 hp
  have e : ((ι : B.R →+* Ω.R).comp (cB.comp (MvPolynomial.rename Sum.inl).toRingHom)) =
      (ψ : F.Z.R.R →+* Ω.R).comp (HeckePointOfKernel.evCoef F Dn) := by
    apply MvPolynomial.ringHom_ext
    · intro s
      simp [HeckePointOfKernel.evCoef_C, hS s]
    · intro x
      simp [HeckePointOfKernel.evCoef_X, hTh x.1 x.2]
  have h1 : ψ (HeckePointOfKernel.evCoef F Dn p) = 0 := by
    have := RingHom.congr_fun e p
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
    rw [← this, h0, map_zero]
  exact hk h1

theorem plainMoveHolds (h : ChangeOfWeight.T.FullComponentFixedWeight) : ChangeOfWeight.T.PlainMove := by
  intro l _ E m q k D U ex Q Dn A Δ Tp _ _ _ _ F δ c₀ hc a ε₀ z₀ ξ₀ a₀ y₁ a₁ hOk hAt hch P hP hPz hSup hδ
  obtain ⟨D₀, B, Ω, cB, ψ, ι, hdim, -, hcB, hΩ, -, -, hTh, hS, hker, hJ, hkd⟩ :=
    h F δ c₀ hc a ε₀ z₀ ξ₀ a₀ hOk hAt P hP hPz hSup
  have hpr : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  have hδ' : δ ≤ D₀ := by rw [hdim] at hδ; exact_mod_cast hδ
  have hkd' : ((F.d + F.G₀ + 1 : ℕ) : WithBot ℕ∞) ≤ quotientKrullDim F.Z.R (RingHom.ker ψ) := by
    refine le_trans ?_ hkd
    have := hOk.dlt
    exact_mod_cast (by omega : F.d + F.G₀ + 1 ≤ D₀ + F.fr + 1)
  obtain ⟨ξ₁, hy, hk1, hnear⟩ := pathPropagationExists_holds l E F.ϖ F.b F.c F.N F.d F.G₀ D.R₀ F.Z.R F.A₀ F.u₀ F.J' F.Z.f F.Λ
    F.xΛ F.jΛ ξ₀ y₁ a₀ a₁ (RingHom.ker ψ) hOk.dok.fd hOk.unif hOk.cN.1 hOk.cN.2.1 hOk.cN.2.2 hOk.disc hOk.quasiProjective
    hAt.near hAt.tan hch hpr hJ hker hkd'
  obtain ⟨z₁, hlk, hz₁⟩ := HeckePointOfKernel.ptOfKer F Dn P hSup hOk.finS cB ψ ι hcB hTh hS ξ₁ hk1
  exact ⟨ξ₁, z₁, hy, hnear, hlk, hz₁⟩

theorem plainEndHolds (h : ChangeOfWeight.T.FullComponentFixedWeight) (hE : ChangeOfWeight.T.PathPropagationBothEnds) : ChangeOfWeight.T.PlainEnd := by
  intro l _ E m q k D U ex Q Dn A Δ Tp _ _ _ _ F δ c₀ hc a ε₀ z₀ ξ₀ a₀ ξ₁ a₁ hOk hAt hn1 hch P hP hPz hSup hδ
  obtain ⟨D₀, B, Ω, cB, ψ, ι, hdim, -, hcB, hΩ, -, -, hTh, hS, hker, hJ, hkd⟩ :=
    h F δ c₀ hc a ε₀ z₀ ξ₀ a₀ hOk hAt P hP hPz hSup
  have hpr : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  have hδ' : δ ≤ D₀ := by rw [hdim] at hδ; exact_mod_cast hδ
  have hkd' : ((F.d + F.G₀ + 1 : ℕ) : WithBot ℕ∞) ≤ quotientKrullDim F.Z.R (RingHom.ker ψ) := by
    refine le_trans ?_ hkd
    have := hOk.dlt
    exact_mod_cast (by omega : F.d + F.G₀ + 1 ≤ D₀ + F.fr + 1)
  have hk1 := hE l E F.ϖ F.b F.c F.N F.d F.G₀ D.R₀ F.Z.R F.A₀ F.u₀ F.J' F.Z.f F.Λ F.xΛ F.jΛ ξ₀ ξ₁ a₀ a₁
    (RingHom.ker ψ) hOk.dok.fd hOk.unif hOk.cN.1 hOk.cN.2.1 hOk.cN.2.2 hOk.disc hOk.quasiProjective hAt.near hn1 hAt.tan hch
    hpr hJ hker hkd'
  exact HeckePointOfKernel.ptOfKer F Dn P hSup hOk.finS cB ψ ι hcB hTh hS ξ₁ hk1

end ChangeOfWeight
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation PolarisedDeformation.ca1 FramedDeformation IsLocalRing

noncomputable section
namespace ChangeOfWeight
namespace HeckeComponentSurjection

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem exists_prime_kd_eq_ringKrullDim_add_one {Tr : Type} [CommRing Tr] (fd : FiniteDimensional ℚ_[l] E) (B : CompleteNoetherianLocalAlgebra E) (P : Ideal Tr)
    (e : Localization.Away (l : B.R) ≃+* Tr ⧸ P) (Q : Ideal B.R) (hQ : Q.IsPrime) (hlQ : (l : B.R) ∉ Q) :
    ∃ (PQ : Ideal Tr), PQ.IsPrime ∧ P ≤ PQ ∧
      (∀ b : B.R, ∀ f : Tr, e (algebraMap B.R _ b) = Ideal.Quotient.mk P f → (b ∈ Q ↔ f ∈ PQ)) ∧
      quotientKrullDim B Q = ringKrullDim (Tr ⧸ PQ) + 1 := by
  let Lq := Localization.Away (l : B.R ⧸ Q)
  have hmkl : Ideal.Quotient.mk Q (l : B.R) = (l : B.R ⧸ Q) := map_natCast _ _
  have hl' : (l : B.R ⧸ Q) ≠ 0 := fun h => hlQ (Ideal.Quotient.eq_zero_iff_mem.1 (hmkl.trans h))
  have : IsDomain (B.R ⧸ Q) := Ideal.Quotient.isDomain Q
  have hle : Submonoid.powers (l : B.R ⧸ Q) ≤ nonZeroDivisors (B.R ⧸ Q) :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hl'
  have : IsDomain Lq := IsLocalization.isDomain_of_le_nonZeroDivisors _ hle
  have hinj : Function.Injective (algebraMap (B.R ⧸ Q) Lq) := IsLocalization.injective Lq hle
  let g : B.R →+* Lq := (algebraMap (B.R ⧸ Q) Lq).comp (Ideal.Quotient.mk Q)
  have hgu : IsUnit (g (l : B.R)) := by
    simp only [g, RingHom.comp_apply, hmkl]; exact IsLocalization.Away.algebraMap_isUnit _
  let lq : Localization.Away (l : B.R) →+* Lq := IsLocalization.Away.lift (l : B.R) hgu
  have hl_ : ∀ b, lq (algebraMap B.R _ b) = g b := fun b => IsLocalization.lift_eq _ _
  have hls : Function.Surjective lq := by
    intro y
    obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (l : B.R ⧸ Q)) y
    obtain ⟨n, hn⟩ := s.2
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    let s' : Submonoid.powers (l : B.R) := ⟨(l : B.R) ^ n, n, rfl⟩
    refine ⟨IsLocalization.mk' (Localization.Away (l : B.R)) b s', ?_⟩
    have hs' : IsUnit (algebraMap (B.R ⧸ Q) Lq s) := IsLocalization.map_units Lq s
    apply hs'.mul_right_cancel
    rw [IsLocalization.mk'_spec]
    have h1 := IsLocalization.mk'_spec (Localization.Away (l : B.R)) b s'
    have h2 : algebraMap (B.R ⧸ Q) Lq s = lq (algebraMap B.R _ (s' : B.R)) := by
      rw [hl_]
      show algebraMap _ Lq (s : B.R ⧸ Q) = algebraMap _ Lq (Ideal.Quotient.mk Q ((l : B.R) ^ n))
      congr 1
      rw [map_pow, hmkl]; exact hn.symm
    rw [h2, ← map_mul, h1, hl_]
    rfl
  let Φ : Tr →+* Lq := lq.comp (e.symm.toRingHom.comp (Ideal.Quotient.mk P))
  have hΦs : Function.Surjective Φ :=
    hls.comp (e.symm.surjective.comp Ideal.Quotient.mk_surjective)
  refine ⟨RingHom.ker Φ, RingHom.ker_isPrime Φ, fun f hf => ?_, fun b f hbf => ?_, ?_⟩
  · show Φ f = 0
    simp [Φ, Ideal.Quotient.eq_zero_iff_mem.2 hf]
  · rw [RingHom.mem_ker]
    show b ∈ Q ↔ lq (e.symm (Ideal.Quotient.mk P f)) = 0
    rw [← hbf, RingEquiv.symm_apply_apply, hl_]
    simp only [g, RingHom.comp_apply]
    rw [map_eq_zero_iff _ hinj, Ideal.Quotient.eq_zero_iff_mem]
  · rw [ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hΦs),
      ChangeOfWeight.dimLocHolds l E B Q fd hQ hlQ]

end HeckeComponentSurjection
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation PolarisedDeformation.ca1 FramedDeformation IsLocalRing MvPowerSeries

noncomputable section
namespace ChangeOfWeight
namespace HeckeComponentSurjection

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem ker_pt {C : CompleteNoetherianLocalAlgebra E} (y : OPt C) : RingHom.ker y.pt = RingHom.ker y := by
  have inj : Function.Injective (Algebra.ofId (OE E) (Ql l)) := Subtype.val_injective
  ext r
  exact ⟨fun h => inj (h.trans (map_zero _).symm), fun h => by
    change Algebra.ofId (OE E) (Ql l) (y r) = 0
    rw [show y r = 0 from h, map_zero]⟩

theorem quotStep (fd : FiniteDimensional ℚ_[l] E) (ϖ : OE E) (hϖ : Unif ϖ) (B B₂ B₁ : CompleteNoetherianLocalAlgebra E) (z₀ : OPt B)
    (ι₂ : B.R →ₐ[OE E] B₂.R) (N M' M₂ : ℕ) (ψ₂ : PS E N →ₐ[OE E] B₂.R) (hψ₂ : (ψ₂ : PS E N →+* B₂.R).Finite)
    (Y : Fin N → B.R) (hY0 : ∀ i, z₀ (Y i) = 0)
    (hY : ∀ i, ι₂ (Y i) = algebraMap (OE E) B₂.R ϖ ^ M' * ψ₂ (X i))
    (hball : ∀ b, z₀ b = 0 → ι₂ b ∈ spanAlgebraMapPow ϖ M₂ B₂.R)
    (ι₁ : B.R →ₐ[OE E] B₁.R) (z₁ : OPt B₁) (hB₁ : IsDomain B₁.R) (hz₁ : z₁.comp ι₁ = z₀)
    (hι₁ : Function.Injective ι₁) (hd₁ : (N + 1 : ℕ) ≤ quotientKrullDim B₁ ⊥)
    (hmax₁ : ∀ P : Ideal B₁.R, P.IsPrime → P ≤ RingHom.ker z₁ → (RingHom.ker z₀).map ι₁ ≤ P →
      P = RingHom.ker z₁)
    (g : B₂.R →ₐ[OE E] B₁.R) (hg : g.comp ι₂ = ι₁) :
    ∃ (B' : CompleteNoetherianLocalAlgebra E) (ι : B.R →ₐ[OE E] B'.R) (z' : OPt B') (φ : PS E N →ₐ[OE E] B'.R),
      DilAt ϖ M₂ N B B' ι z₀ z' ∧ Function.Injective φ ∧ (φ : PS E N →+* B'.R).Finite ∧
      ∀ i, ι (Y i) = algebraMap (OE E) B'.R ϖ ^ M' * φ (X i) := by
  have hgι : ∀ b, g (ι₂ b) = ι₁ b := fun b => by rw [← AlgHom.comp_apply, hg]
  have hdim := FramedDeformation.fibDim_holds l E B₂ B₁ g z₁.pt N fd hB₁ hd₁ fun P hP hle hm => by
    rw [ker_pt] at hle ⊢
    refine hmax₁ P hP hle (Ideal.map_le_iff_le_comap.2 fun b hb => ?_)
    rw [Ideal.mem_comap, ← hgι]
    refine hm (Ideal.mem_map_of_mem _ ?_)
    show (z₁.pt.comp g) (ι₂ b) = 0
    rw [AlgHom.comp_apply, hgι]
    show Algebra.ofId (OE E) (Ql l) (z₁ (ι₁ b)) = 0
    rw [← AlgHom.comp_apply z₁ ι₁, hz₁, show z₀ b = 0 from hb, map_zero]
  set Kg := RingHom.ker (g : B₂.R →+* B₁.R) with hKgdef
  have hKg : Kg ≤ maximalIdeal B₂.R := fun r hr => ker_max (z₁.comp g) (by
    rw [AlgHom.comp_apply, show g r = 0 from hr, map_zero])
  let B' := LocalLiftingRing.A.quotientCompleteLocal B₂ Kg hKg
  let π : B₂.R →ₐ[OE E] B'.R := Ideal.Quotient.mkₐ (OE E) Kg
  let gb : B'.R →ₐ[OE E] B₁.R := Ideal.Quotient.liftₐ Kg g (fun r hr => hr)
  have hgbπ : ∀ r, gb (π r) = g r := fun r => rfl
  have hgb : Function.Injective gb := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact Ideal.Quotient.eq_zero_iff_mem.2 hr
  have hdom : IsDomain B'.R := hgb.isDomain (gb : B'.R →+* B₁.R)
  have hkd' : quotientKrullDim B' ⊥ = quotientKrullDim B₂ Kg := dim_self.symm
  let ι : B.R →ₐ[OE E] B'.R := π.comp ι₂
  let z' : OPt B' := z₁.comp gb
  let φ : PS E N →ₐ[OE E] B'.R := π.comp ψ₂
  have hgbι : ∀ b, gb (ι b) = ι₁ b := fun b => hgι b
  have hz' : z'.comp ι = z₀ := AlgHom.ext fun b => by
    show z₁ (gb (ι b)) = z₀ b
    rw [hgbι, ← AlgHom.comp_apply, hz₁]
  have hφfin : (φ : PS E N →+* B'.R).Finite :=
    (RingHom.Finite.of_surjective (π : B₂.R →+* B'.R) Ideal.Quotient.mk_surjective).comp hψ₂
  have hφY : ∀ i, ι (Y i) = algebraMap (OE E) B'.R ϖ ^ M' * φ (X i) := fun i => by
    show π (ι₂ (Y i)) = _
    rw [hY, map_mul, map_pow, AlgHom.commutes]
    rfl
  have hϖ0 := FramedDeformation.DilatationAssembly.unif_ne hϖ
  refine ⟨B', ι, z', φ, ⟨hdom, hz', fun a b h => hι₁ (by rw [← hgbι, ← hgbι, h]), ?_, ?_, ?_⟩, ?_, hφfin, hφY⟩
  · rw [hkd']; exact hdim
  · intro b hb
    exact FramedDeformation.DilatationAssembly.algHom_mem_spanAlgebraMapPow π ϖ M₂ (hball b hb)
  · intro P hP hPz hmap
    refine FramedDeformation.LastCoordinatePoint.lastPt l E N B'.R φ z' P fd hφfin hP hPz fun i => ?_
    have h1 : ι (Y i) ∈ P := hmap (Ideal.mem_map_of_mem _ (hY0 i))
    rw [hφY] at h1
    refine (hP.mem_or_mem h1).resolve_left fun h => ?_
    have := hPz h
    rw [RingHom.mem_ker, map_pow, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at this
    exact hϖ0 (pow_eq_zero_iff'.1 this).1
  · have : IsDomain (PS E N) := NoZeroDivisors.to_isDomain _
    let gr := φ.rangeRestrict
    have hgr : Function.Surjective gr := φ.rangeRestrict_surjective
    have : Algebra.IsIntegral φ.range B'.R := ⟨RingHom.IsIntegral.tower_top (gr : PS E N →+* φ.range)
      (algebraMap _ _) hφfin.to_isIntegral⟩
    have h1 : ((N + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim φ.range := by
      refine le_trans ?_ (dim_int (S := φ.range) (B := B'.R))
      rw [dim_self, hkd']; exact hdim
    exact fun a b h => ImprimitiveImage.inj_of_dim (gr : PS E N →+* φ.range) hgr _ (ringKrullDim_powerSeries_eq fd _) h1 (Subtype.ext h)

end HeckeComponentSurjection
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation PolarisedDeformation.ca1 FramedDeformation IsLocalRing MvPowerSeries

noncomputable section
namespace ChangeOfWeight
namespace HeckeComponentSurjection

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem spanAlgebraMapPow_antitone₄ {C : Type} [CommRing C] [Algebra (OE E) C] (ϖ : OE E) {M M₂ : ℕ} (h : M ≤ M₂) :
    spanAlgebraMapPow ϖ M₂ C ≤ spanAlgebraMapPow ϖ M C := fun r hr => by
  obtain ⟨t, rfl⟩ := power_mem_aux hr
  have : algebraMap (OE E) C ϖ ^ M₂ * t = algebraMap (OE E) C ϖ ^ M * (algebraMap (OE E) C ϖ ^ (M₂ - M) * t) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h]
  rw [this]; exact pow_mul_mem_spanAlgebraMapPow ϖ M _

end HeckeComponentSurjection
end ChangeOfWeight

theorem ChangeOfWeight.parameterRescaling_holds : ChangeOfWeight.T.ParameterRescaling := by
  intro l _ E ϖ B z₀ k d M x fd hϖ hB hdim hx H
  set 𝔭 := RingHom.ker z₀
  obtain ⟨y, hy0, hiso⟩ := ChangeOfWeight.HeckeComponentSurjection.exists_system_of_parameters_extension fd B z₀ d (Set.range x) fun P hP hle hS =>
    H P hP hle fun i => hS ⟨i, rfl⟩
  let Y : Fin (k + d) → B.R := Fin.append x y
  have hY0 : ∀ i, z₀ (Y i) = 0 := Fin.addCases (fun i => by simpa [Y] using hx i)
    (fun j => by simpa [Y] using hy0 j)
  set K := Ideal.span (Set.range Y)
  have hxK : ∀ i, x i ∈ K := fun i => Ideal.subset_span ⟨Fin.castAdd d i, by simp [Y]⟩
  have hyK : ∀ j, y j ∈ K := fun j => Ideal.subset_span ⟨Fin.natAdd k j, by simp [Y]⟩
  obtain ⟨s, n, hs0, hsK⟩ := ChangeOfWeight.HeckeComponentSurjection.sPow B z₀ K (Ideal.span_le.2 (Set.range_subset_iff.2 hY0))
    fun P hP hle hK => hiso P hP hle (Set.range_subset_iff.2 fun i => hK (hxK i)) fun j => hK (hyK j)
  obtain ⟨a, u, hu, hsu⟩ := ChangeOfWeight.HeckeComponentSurjection.valUnif fd hϖ hs0
  obtain ⟨m, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (IsNoetherian.noetherian 𝔭 : 𝔭.FG)
  have hg0 : ∀ j, z₀ (g j) = 0 := fun j => by
    have : g j ∈ 𝔭 := hg ▸ Submodule.subset_span ⟨j, rfl⟩
    exact this
  set M₂ := max M (a + 1) with hM₂
  set M' := a + n * M₂ + M₂ with hM'
  let a' : Fin (k + d + m) → B.R := Fin.append Y fun j => algebraMap (OE E) B.R ϖ ^ (M' - M₂) * g j
  have ha' : ∀ i, z₀ (a' i) = 0 := Fin.addCases (fun i => by simpa [a'] using hY0 i)
    (fun j => by simp [a', hg0 j])
  obtain ⟨B₂, ι₂, X₂, hrel, hXm, htf, hup, hgen⟩ := ChangeOfWeight.HeckeComponentSurjection.exists_dilatation_universal fd ϖ hϖ B z₀ _ M' a' ha'
  let T : Fin m → B₂.R := fun j => X₂ (Fin.natAdd (k + d) j)
  let Xp : Fin (k + d) → B₂.R := fun i => X₂ (Fin.castAdd m i)
  have hgT : ∀ j, ι₂ (g j) = algebraMap (OE E) B₂.R ϖ ^ M₂ * T j := fun j => by
    have h := hrel (Fin.natAdd (k + d) j)
    simp only [a', Fin.append_right, map_mul, map_pow, AlgHom.commutes] at h
    have h2 : algebraMap (OE E) B₂.R ϖ ^ (M' - M₂) * (ι₂ (g j) - algebraMap (OE E) B₂.R ϖ ^ M₂ * T j) = 0 := by
      rw [mul_sub, h, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : M₂ ≤ M'), sub_self]
    exact sub_eq_zero.1 (ChangeOfWeight.SaturatedIdeal.eq_zero_of_uniformizer_pow_mul_eq_zero hϖ htf _ _ h2)
  have hYX : ∀ i, ι₂ (Y i) = algebraMap (OE E) B₂.R ϖ ^ M' * Xp i := fun i => by
    have h := hrel (Fin.castAdd m i)
    simpa [a'] using h
  have hball : ∀ b, z₀ b = 0 → ι₂ b ∈ spanAlgebraMapPow ϖ M₂ B₂.R := by
    have : 𝔭 ≤ (spanAlgebraMapPow ϖ M₂ B₂.R).comap (ι₂ : B.R →+* B₂.R) := by
      rw [← hg]
      refine Ideal.span_le.2 (Set.range_subset_iff.2 fun j => ?_)
      rw [SetLike.mem_coe, Ideal.mem_comap]
      show ι₂ (g j) ∈ _
      rw [hgT]; exact ChangeOfWeight.HeckeComponentSurjection.pow_mul_mem_spanAlgebraMapPow ϖ M₂ _
    exact fun b hb => this hb
  obtain ⟨v, hv, hsv⟩ := ChangeOfWeight.HeckeComponentSurjection.unitS ϖ hϖ.1 B B₂ z₀ ι₂ M₂ a (by omega) hball s u hu hsu
  have hT : ∀ j, ∃ e : ℕ, T j ^ e ∈ Ideal.span (Set.range Xp) := fun j =>
    ⟨n, ChangeOfWeight.HeckeComponentSurjection.tPow ϖ hϖ B B₂ ι₂ htf (k + d) Y Xp M' M₂ a n (by omega) hYX s (g j) (T j) v hv hsv (hgT j)
      (hsK (g j) (hg0 j))⟩
  obtain ⟨ψ₂, hψX, hψfin⟩ := ChangeOfWeight.HeckeComponentSurjection.fin2 fd ϖ B B₂ z₀ ι₂ (k + d) m M₂ Xp T (by omega) hϖ.1
    (fun i => hXm _) hT hball fun q hq hBq hXq hTq => hgen q hq hBq (Fin.addCases hXq hTq)
  obtain ⟨B₁, ι₁, z₁, hB₁, hz₁, hι₁, hd₁, hball₁, hmax₁⟩ :=
    FramedDeformation.GlobalPatchedRing.dilInj_of FramedDeformation.dilate_holds FramedDeformation.fibDim_holds l E ϖ B z₀ (k + d) (M' + 1) fd hϖ hB hdim
  have hl₁ : (l : B₁.R) ≠ 0 := fun h => by
    have := congrArg z₁ h
    rw [map_natCast, map_zero] at this
    exact l_ne (by simpa using congrArg (fun o : OE E => (o : Ql l)) this)
  have htf₁ : ∀ r : B₁.R, (l : B₁.R) * r = 0 → r = 0 := fun r h =>
    (mul_eq_zero.1 h).resolve_left hl₁
  obtain ⟨gg, hgg⟩ := hup B₁ ι₁ htf₁ fun i => by
    obtain ⟨t, ht⟩ := ChangeOfWeight.HeckeComponentSurjection.power_mem_aux (hball₁ _ (ha' i))
    rw [ht, pow_succ, mul_assoc]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _)
      (Ideal.mul_mem_right _ _ (B₁.lam ϖ hϖ.1))
  obtain ⟨B', ι, z', φ, ⟨h1, h2, h3, h4, h5, h6⟩, hφi, hφf, hφY⟩ :=
    ChangeOfWeight.HeckeComponentSurjection.quotStep fd ϖ hϖ B B₂ B₁ z₀ ι₂ (k + d) M' M₂ ψ₂ hψfin Y hY0 (fun i => by rw [hYX, hψX])
      hball ι₁ z₁ hB₁ hz₁ hι₁ hd₁ hmax₁ gg hgg
  refine ⟨M', B', ι, z', φ, ⟨h1, h2, h3, h4, fun b hb => ChangeOfWeight.HeckeComponentSurjection.spanAlgebraMapPow_antitone₄ ϖ (le_max_left M (a + 1)) (h5 b hb),
    h6⟩, hφi, hφf, fun i => ?_⟩
  have := hφY (Fin.castAdd d i)
  simpa [Y] using this
end
end
section

noncomputable section
namespace ChangeOfWeight.FiniteFamilyNoetherian

theorem finFam {A T : Type} [CommRing A] [CommRing T] [IsNoetherianRing A] (α : A →+* T) (p : ℕ)
    (hp : IsUnit (α (p : A))) (D : ℕ) (K : ℕ → Type) [∀ j, AddCommGroup (K j)] [∀ j, Module T (K j)]
    (htop : ∀ j, D < j → Subsingleton (K j)) (hf : ∀ j, ChangeOfWeight.IsFiniteAfterInvertingP α p (K j)) :
    ∃ I : Ideal T, IsNoetherianRing (T ⧸ I) ∧
      ∀ j, Module.Finite T (K j) ∧ ∀ f ∈ I, ∀ v : K j, f • v = 0 := by
  classical
  choose s hs using hf
  set β := IsLocalization.Away.lift (S := Localization.Away (p : A)) (p : A) hp
  have hB : ∀ j (x : K j), ∃ c : K j → Localization.Away (p : A), x = ∑ y ∈ s j, β (c y) • y :=
    fun j => span_away_of_pow_smul_mem_span α p hp (s j) (hs j)
  let g : (Σ j : Fin (D + 1), (s j)) → (∀ j : Fin (D + 1), K j) := fun q => Pi.single q.1 q.2.1
  have hg : ∀ x : (∀ j : Fin (D + 1), K j), ∃ c : (Σ j : Fin (D + 1), (s j)) → Localization.Away (p : A),
      x = ∑ q, β (c q) • g q := by
    intro x
    choose c hc using fun j : Fin (D + 1) => hB j (x j)
    refine ⟨fun q => c q.1 q.2.1, ?_⟩
    funext k
    rw [Fintype.sum_sigma, Finset.sum_apply, Finset.sum_eq_single k]
    · rw [Finset.sum_apply]
      simp only [Pi.smul_apply, g, Pi.single_eq_same]
      exact (hc k).trans (Finset.sum_coe_sort (s k) _).symm
    · intro b _ hb
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun y _ => by simp [g, Ne.symm hb]
    · simp
  obtain ⟨hN, hF⟩ := noethQuot β g hg
  refine ⟨Module.annihilator T (∀ j : Fin (D + 1), K j), hN, fun j => ?_⟩
  by_cases hj : j < D + 1
  · let i : Fin (D + 1) := ⟨j, hj⟩
    have hsurj : Function.Surjective (LinearMap.proj (R := T) (φ := fun k : Fin (D + 1) => K k) i) :=
      fun v => ⟨Pi.single i v, by simp⟩
    refine ⟨Module.Finite.of_surjective _ hsurj, fun f hf v => ?_⟩
    have := congrFun ((Module.mem_annihilator.1 hf) (Pi.single i v)) i
    simpa using this
  · haveI := htop j (by omega)
    exact ⟨inferInstance, fun f _ v => Subsingleton.elim _ _⟩

end ChangeOfWeight.FiniteFamilyNoetherian

namespace ChangeOfWeight

theorem finLocHolds : ChangeOfWeight.T.FinLoc := by
  intro A _ Δ _ Tp _ U 𝔇 t₀ u p L 𝒦 hA hS hF
  have hp : IsUnit (𝔇.alg p (p : A)) := by
    rw [map_natCast]
    have := IsLocalization.Away.algebraMap_isUnit (S := 𝔇.Tr p) ((p : ℕ) : ∀ n, 𝔇.H n)
    rwa [map_natCast] at this
  obtain ⟨I, h1, h2⟩ := ChangeOfWeight.FiniteFamilyNoetherian.finFam (𝔇.alg p) p hp 𝒦.D (fun j => 𝒦.K j L.D)
    (fun j hj => 𝒦.top j L.D hj) (hF L.D L.finD)
  exact ⟨I, h1, h2⟩

end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight

theorem clLocRHolds (h : T.DeltaFunctorVanishing) : T.ClLocR := by
  intro A _ Δ _ Tp _ U 𝔇 t₀ u p r L 𝒦 m _ hS hsm
  have vsm : ∀ (N : ProfiniteCoefficientModule A Δ) (ξ : Ideal (𝔇.Tr p)) (_ : ξ.IsPrime), SmallSl 𝔇 t₀ u p N →
      ∀ j, lgP ξ (𝒦.K j N) = 0 := by
    intro N ξ _ hN j
    have := hsm N hN j
    exact CoefficientFunctorAuxiliary.localLength_eq_zero_of_subsingleton₂ ξ _
  refine ⟨fun hb => ?_, fun hb => ?_, fun e he => ?_⟩
  · obtain ⟨K, hses, hgen⟩ := L.cl₀
    have hvan : 𝒦.Van m K := by
      refine genVanHolds h A Δ _ 𝒦 m _ hS ?_ K hgen
      intro M hM
      rcases hM with hM | ⟨i, hi, rfl⟩
      · exact vsm M m ‹_› hM
      · exact hb i hi
    exact CoefficientFunctorAuxiliary.clAt_of 𝒦 K _ _ m ((hS _ _ _).2 hses) fun ξ _ hξ j => CoefficientFunctorAuxiliary.localLength_eq_zero_of_le hξ _ (hvan j)
  · obtain ⟨K, hses, hgen⟩ := L.cl₁
    have hvan : 𝒦.Van m K := by
      refine genVanHolds h A Δ _ 𝒦 m _ hS ?_ K hgen
      intro M hM
      rcases hM with hM | ⟨i, hi, rfl⟩
      · exact vsm M m ‹_› hM
      · exact hb i hi
    exact CoefficientFunctorAuxiliary.clAt_of 𝒦 K _ _ m ((hS _ _ _).2 hses) fun ξ _ hξ j => CoefficientFunctorAuxiliary.localLength_eq_zero_of_le hξ _ (hvan j)
  · obtain ⟨K, hses, hK⟩ := L.classicality₃ e he
    refine CoefficientFunctorAuxiliary.clAt_of 𝒦 K _ _ ⊤ ((hS _ _ _).2 hses) fun ξ hξ _ j => ?_
    have := hξ
    exact genVanHolds h A Δ _ 𝒦 ξ _ hS (fun M hM => vsm M ξ hξ hM) K hK j

theorem finLocRHolds : ChangeOfWeight.T.FinLocR := by
  intro A _ Δ _ Tp _ U 𝔇 t₀ u p r L 𝒦 hA hS hF k a ha
  have hp : IsUnit (𝔇.alg p (p : A)) := by
    rw [map_natCast]
    have := IsLocalization.Away.algebraMap_isUnit (S := 𝔇.Tr p) ((p : ℕ) : ∀ n, 𝔇.H n)
    rwa [map_natCast] at this
  obtain ⟨I, h1, h2⟩ := ChangeOfWeight.FiniteFamilyNoetherian.finFam (𝔇.alg p) p hp 𝒦.D (fun j => 𝒦.K j (L.Dp k a))
    (fun j hj => 𝒦.top j (L.Dp k a) hj) (hF (L.Dp k a) (L.finD k a ha))
  exact ⟨I, h1, h2⟩

end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight
namespace HeckeComponentSurjection
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A'.R Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ} (W : OneParameterSetting E m q k D U ex Q Dn A'.R Δ Tp Wt V J Ref x₀ r)

theorem ep_mem_adm (s : Fin 2) (i : Fin r) : GaloisRingLocalization.ep W s i ∈ W.L.Adm := by
  unfold GaloisRingLocalization.ep; split_ifs
  exacts [W.L.adm₀ i, W.L.adm₁ i]

theorem fibTr {δ : ℕ} {c₀ : G} {hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L} {a : (ℕ → G) → OE E} {ε₀ : ℝ}
    (h : W.Hyp δ c₀ hc a ε₀) (hV : T.DeltaFunctorVanishing) (s : Fin 2) (c' : ℕ) (ξ : OPt W.𝓔) (hc' : W.c - W.b ≤ c')
    (hξ : ξ ∈ W.DiagonalGaloisPoints s c') (z : W.𝒜.𝔇.Tr l →+* Ql l) (hlk : W.HeckeGaloisLinked z (OPt.pt ξ)) (t : ℕ) (ht : t ≤ r)
    (PQ : Ideal (W.𝒜.𝔇.Tr l)) [hPQ : PQ.IsPrime] (hle : PQ ≤ RingHom.ker z)
    (hsup : W.𝒜.𝒦.Sup PQ (W.L.Dp t (GaloisRingLocalization.pre (GaloisRingLocalization.ep W s) t ht)))
    (hx : ∀ i : Fin r, t ≤ (i : ℕ) → W.𝒜.𝔇.alg l (W.L.σ i - GaloisRingLocalization.ep W s i) ∈ PQ) :
    ringKrullDim (W.𝒜.𝔇.Tr l ⧸ PQ) ≤ (δ : WithBot ℕ∞) := by
  have hend := cutChain W h.finA h.mul (GaloisRingLocalization.ep W s) (ep_mem_adm W s) PQ t ht hsup hx
  haveI : (RingHom.ker z).IsPrime := RingHom.ker_isPrime z
  obtain ⟨h0, h1, -⟩ := clLocRHolds hV A'.R Δ Tp U W.𝒜.𝔇 W.𝒜.t W.𝒜.u l r W.L W.𝒜.𝒦 (RingHom.ker z)
    h.ses h.small
  have hbad := h.bad_modules_vanish s c' z ξ hc' hξ hlk
  apply h.fib s c' z ξ hc' hξ hlk PQ hPQ hle
  obtain ⟨j, hj⟩ := hend
  refine ⟨j, ?_⟩
  fin_cases s
  · have hcl := h0 (fun i hi => hbad i (by simpa using hi)) PQ hPQ hle j
    simp only [GaloisRingLocalization.ep] at hj
    simpa [← hcl] using hj
  · have hcl := h1 (fun i hi => hbad i (by simpa using hi)) PQ hPQ hle j
    simp only [GaloisRingLocalization.ep] at hj
    simpa [← hcl] using hj

theorem clsTr {δ : ℕ} {c₀ : G} {hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L} {a : (ℕ → G) → OE E} {ε₀ : ℝ}
    (h : W.Hyp δ c₀ hc a ε₀) (hV : T.DeltaFunctorVanishing) (e : Fin r → A'.R) (he : e ∈ W.L.Cls)
    (P : Ideal (W.𝒜.𝔇.Tr l)) [hP : P.IsPrime] (hsup : W.𝒜.𝒦.Sup P (W.L.Dp r e)) :
    W.𝒜.𝒦.Sup P (W.L.Vc e) := by
  obtain ⟨-, -, h2⟩ := clLocRHolds hV A'.R Δ Tp U W.𝒜.𝔇 W.𝒜.t W.𝒜.u l r W.L W.𝒜.𝒦 P h.ses h.small
  obtain ⟨j, hj⟩ := hsup
  exact ⟨j, by rwa [← h2 e he P hP le_top j]⟩

end
end HeckeComponentSurjection
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight
namespace HeckeComponentSurjection
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A'.R Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ} (W : OneParameterSetting E m q k D U ex Q Dn A'.R Δ Tp Wt V J Ref x₀ r)

theorem lUnit : IsUnit ((l : ℕ) : W.𝒜.𝔇.Tr l) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := W.𝒜.𝔇.Tr l) ((l : ℕ) : ∀ n, W.𝒜.𝔇.H n)
  simpa using h

theorem alphaC (a : A'.R) : W.α (MvPolynomial.C a) = W.𝒜.𝔇.alg l a := by simp [OneParameterSetting.α]

theorem beta_C_eq_aE (a : A'.R) : W.β (MvPolynomial.C a) = W.aE a := by simp [OneParameterSetting.β]

def zetaBeta (hok : W.Ok) (ξ : OPt W.𝓔) : W.PP →ₐ[OE E] OE E :=
  { (ξ : W.𝓔.R →+* OE E).comp W.β with
    commutes' := fun o => by
      show ξ (W.β (algebraMap (OE E) W.PP o)) = o
      rw [MvPolynomial.algebraMap_apply, beta_C_eq_aE, hok.aO, AlgHom.commutes, Algebra.algebraMap_self,
        RingHom.id_apply] }

theorem zetaBeta_apply (hok : W.Ok) (ξ : OPt W.𝓔) (p : W.PP) : zetaBeta W hok ξ p = ξ (W.β p) := rfl

theorem mem_prime_of_annihilates_of_support (P : Ideal (W.𝒜.𝔇.Tr l)) [P.IsPrime] (N : ProfiniteCoefficientModule A'.R Δ) (hsup : W.𝒜.𝒦.Sup P N)
    (f : W.𝒜.𝔇.Tr l) (hf : ∀ j (v : W.𝒜.𝒦.K j N), f • v = 0) : f ∈ P := by
  obtain ⟨j, hj⟩ := hsup
  exact GaloisRingLocalization.mem_of_kills W.𝒜.𝒦 P N f hf j hj

variable {W} in
theorem exists_pow_mul_sub_mem_of_support {δ : ℕ} {c₀ : G} {hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L} {a : (ℕ → G) → OE E} {ε₀ : ℝ}
    (h : W.Hyp δ c₀ hc a ε₀) (s : Fin 2) (t : ℕ) (ht : t ≤ r) (P : Ideal (W.𝒜.𝔇.Tr l)) [P.IsPrime]
    (hsup : W.𝒜.𝒦.Sup P (W.L.Dp t (GaloisRingLocalization.pre (GaloisRingLocalization.ep W s) t ht))) (f : W.𝒜.𝔇.Tr l) :
    ∃ (g : W.PP) (n : ℕ), ((l : ℕ) : W.𝒜.𝔇.Tr l) ^ n * f - W.α g ∈ P := by
  have hM : ∃ (j : ℕ) (a' : Fin j → A'.R), (∀ i, a' i ∈ W.L.Adm) ∧
      W.L.Dp t (GaloisRingLocalization.pre (GaloisRingLocalization.ep W s) t ht) = W.L.Dp j a' := ⟨t, _, fun i => ep_mem_adm W s _, rfl⟩
  obtain ⟨g, n, hg, -⟩ := h.sur _ _ (Or.inr (Or.inr hM)) (Or.inr (Or.inr hM)) f
  exact ⟨g, n, mem_prime_of_annihilates_of_support W P _ hsup _ hg⟩

end
end HeckeComponentSurjection
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight
namespace HeckeComponentSurjection
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A'.R Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ} {W : OneParameterSetting E m q k D U ex Q Dn A'.R Δ Tp Wt V J Ref x₀ r}

theorem exists_complete_ring_kd_bot_eq {δ : ℕ} {c₀ : G} {hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L} {a : (ℕ → G) → OE E} {ε₀ : ℝ}
    (h : W.Hyp δ c₀ hc a ε₀) (s : Fin 2) (ξ : OPt W.𝓔) (t : ℕ) (ht : t ≤ r) (z : W.𝒜.𝔇.Tr l →+* Ql l)
    (hlk : W.HeckeGaloisLinked z (OPt.pt ξ)) (P : Ideal (W.𝒜.𝔇.Tr l)) [hP : P.IsPrime] (hPz : P ≤ RingHom.ker z)
    (hsup : W.𝒜.𝒦.Sup P (W.L.Dp t (GaloisRingLocalization.pre (GaloisRingLocalization.ep W s) t ht))) :
    ∃ (B : CompleteNoetherianLocalAlgebra E) (cB : W.PP →ₐ[OE E] B.R) (z₀ : OPt B)
      (eqv : Localization.Away ((l : ℕ) : B.R) ≃+* W.𝒜.𝔇.Tr l ⧸ P),
      IsDomain B.R ∧ Function.Surjective cB ∧ (∀ p, cB p = 0 ↔ W.α p ∈ P) ∧
      (∀ p, z₀ (cB p) = ξ (W.β p)) ∧
      (∀ p, eqv (algebraMap B.R _ (cB p)) = Ideal.Quotient.mk P (W.α p)) ∧ ((l : ℕ) : B.R) ≠ 0 ∧
      quotientKrullDim B ⊥ = ringKrullDim (W.𝒜.𝔇.Tr l ⧸ P) + 1 := by
  classical
  have hlink : ∀ p, z (W.α p) = OPt.pt ξ (W.β p) := fun p =>
    LocalizedEulerCharacteristic.hecke_eq_of_comp_eq W z ξ (LocalizedEulerCharacteristic.comp_eq_of_linked W z ξ hlk) p
  set 𝔭 := Ideal.comap W.α P with h𝔭
  have h𝔭p : 𝔭.IsPrime := Ideal.comap_isPrime _ _
  have hfin : Module.Finite A'.R (W.PP ⧸ 𝔭) := by
    obtain ⟨sF, hsF⟩ := h.intF t (GaloisRingLocalization.pre (GaloisRingLocalization.ep W s) t ht) fun i => ep_mem_adm W s _
    refine ⟨⟨sF.image (Ideal.Quotient.mk 𝔭), ?_⟩⟩
    rw [eq_top_iff]
    intro y _
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨c, hc⟩ := hsF g
    have hin : g - ∑ x ∈ sF, MvPolynomial.C (c x) * x ∈ 𝔭 := mem_prime_of_annihilates_of_support W P _ hsup _ fun j v => hc j v
    have heq : Ideal.Quotient.mk 𝔭 g = ∑ x ∈ sF, c x • Ideal.Quotient.mk 𝔭 x := by
      have h0 : Ideal.Quotient.mk 𝔭 (g - ∑ x ∈ sF, MvPolynomial.C (c x) * x) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 hin
      rw [map_sub, map_sum, sub_eq_zero] at h0
      rw [h0]
      refine Finset.sum_congr rfl fun x _ => ?_
      exact (Algebra.smul_def (c x) (Ideal.Quotient.mk 𝔭 x)).symm
    rw [heq]
    exact Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx)))
  have hl : ((l : ℕ) : W.PP) ∉ 𝔭 := fun h' => by
    rw [Ideal.mem_comap, map_natCast] at h'
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ h' (lUnit W))
  let ζ := zetaBeta W h.ok ξ
  have h𝔭ζ : 𝔭 ≤ RingHom.ker ζ := fun p hp => by
    have h1 : z (W.α p) = 0 := hPz hp
    rw [hlink] at h1
    have h2 : W.β p ∈ RingHom.ker (OPt.pt ξ) := h1
    rw [ker_pt] at h2
    exact h2
  obtain ⟨B, cB, z₀, e, hB, hcB, hker, hz, hkd⟩ := exists_completeLocal_quotient h.ok.fd A' W.PP 𝔭 hfin hl ζ h𝔭ζ
  have hkerα : ∀ p, cB p = 0 ↔ W.α p ∈ P := fun p => by
    rw [← Ideal.mem_comap, ← h𝔭, ← hker]; rfl
  have hsur' := exists_pow_mul_sub_mem_of_support h s t ht P hsup
  obtain ⟨eqv, heqv⟩ := locEquiv W.α P (lUnit W) hsur' B (cB : W.PP →+* B.R) hcB hkerα
  have hz' : ∀ p, z₀ (cB p) = ξ (W.β p) := fun p => by
    rw [← AlgHom.comp_apply, hz]; rfl
  have hl0 : ((l : ℕ) : B.R) ≠ 0 := fun h0 => by
    have := congrArg z₀ h0
    rw [map_natCast, map_zero] at this
    exact l_ne (by simpa using congrArg (fun o : OE E => (o : Ql l)) this)
  obtain ⟨PQ, hPQ, hPPQ, hchar, hkdQ⟩ := exists_prime_kd_eq_ringKrullDim_add_one h.ok.fd B P eqv ⊥ Ideal.isPrime_bot
    (by rw [Ideal.mem_bot]; exact hl0)
  have hPQe : PQ = P := by
    refine le_antisymm (fun f hf => ?_) hPPQ
    obtain ⟨g, n, hg⟩ := hsur' f
    have hu : IsUnit (((l : ℕ) : W.𝒜.𝔇.Tr l) ^ n) := (lUnit W).pow n
    have h1 : W.α g ∈ PQ := by
      have := PQ.sub_mem (PQ.mul_mem_left (((l : ℕ) : W.𝒜.𝔇.Tr l) ^ n) hf) (hPPQ hg)
      rwa [sub_sub_cancel] at this
    have h2 : cB g = 0 := by
      have := (hchar (cB g) (W.α g) (heqv g)).2 h1
      rwa [Ideal.mem_bot] at this
    have h3 : ((l : ℕ) : W.𝒜.𝔇.Tr l) ^ n * f ∈ P := by
      have := P.add_mem hg ((hkerα g).1 h2)
      rwa [sub_add_cancel] at this
    exact (Ideal.unit_mul_mem_iff_mem P hu).1 h3
  refine ⟨B, cB, z₀, eqv, hB, hcB, hkerα, hz', heqv, hl0, ?_⟩
  rw [hkdQ, hPQe]

end
end HeckeComponentSurjection
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight
namespace HeckeComponentSurjection
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A'.R Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ} {W : OneParameterSetting E m q k D U ex Q Dn A'.R Δ Tp Wt V J Ref x₀ r}

theorem zero_of_pow {z : W.𝒜.𝔇.Tr l →+* Ql l} {f : W.𝒜.𝔇.Tr l} {n : ℕ}
    (h : z (((l : ℕ) : W.𝒜.𝔇.Tr l) ^ n * f) = 0) : z f = 0 := by
  rw [map_mul, map_pow, map_natCast] at h
  exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero))

theorem locHyp {δ : ℕ} {c₀ : G} {hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L} {a : (ℕ → G) → OE E} {ε₀ : ℝ}
    (h : W.Hyp δ c₀ hc a ε₀) (hV : T.DeltaFunctorVanishing) (s : Fin 2) (c' : ℕ) (ξ : OPt W.𝓔) (hc' : W.c - W.b ≤ c')
    (hξ : ξ ∈ W.DiagonalGaloisPoints s c') (t : ℕ) (ht : t ≤ r) (z : W.𝒜.𝔇.Tr l →+* Ql l) (hlk : W.HeckeGaloisLinked z (OPt.pt ξ))
    (P : Ideal (W.𝒜.𝔇.Tr l)) [hP : P.IsPrime] (hPz : P ≤ RingHom.ker z)
    (hsup : W.𝒜.𝒦.Sup P (W.L.Dp t (GaloisRingLocalization.pre (GaloisRingLocalization.ep W s) t ht)))
    (B : CompleteNoetherianLocalAlgebra E) (cB : W.PP →ₐ[OE E] B.R) (z₀ : OPt B)
    (eqv : Localization.Away ((l : ℕ) : B.R) ≃+* W.𝒜.𝔇.Tr l ⧸ P)
    (hz : ∀ p, z₀ (cB p) = ξ (W.β p))
    (heqv : ∀ p, eqv (algebraMap B.R _ (cB p)) = Ideal.Quotient.mk P (W.α p))
    (Qb : Ideal B.R) (hQ : Qb.IsPrime) (hQz : Qb ≤ RingHom.ker z₀)
    (hx : ∀ i : Fin r, t ≤ (i : ℕ) → cB (MvPolynomial.C (W.L.σ i - GaloisRingLocalization.ep W s i)) ∈ Qb) :
    quotientKrullDim B Qb ≤ (δ + 1 : ℕ) := by
  have hlink : ∀ p, z (W.α p) = OPt.pt ξ (W.β p) := fun p =>
    LocalizedEulerCharacteristic.hecke_eq_of_comp_eq W z ξ (LocalizedEulerCharacteristic.comp_eq_of_linked W z ξ hlk) p
  have hlQ : ((l : ℕ) : B.R) ∉ Qb := fun h' => by
    have := hQz h'
    rw [RingHom.mem_ker, map_natCast] at this
    exact l_ne (by simpa using congrArg (fun o : OE E => (o : Ql l)) this)
  obtain ⟨PQ, hPQp, hPPQ, hchar, hkdQ⟩ := exists_prime_kd_eq_ringKrullDim_add_one h.ok.fd B P eqv Qb hQ hlQ
  have hchar' : ∀ p, cB p ∈ Qb ↔ W.α p ∈ PQ := fun p => hchar (cB p) (W.α p) (heqv p)
  have hle : PQ ≤ RingHom.ker z := fun f hf => by
    obtain ⟨g, n, hg⟩ := exists_pow_mul_sub_mem_of_support h s t ht P hsup f
    have h1 : W.α g ∈ PQ := by
      have := PQ.sub_mem (PQ.mul_mem_left (((l : ℕ) : W.𝒜.𝔇.Tr l) ^ n) hf) (hPPQ hg)
      rwa [sub_sub_cancel] at this
    have h2 : z (W.α g) = 0 := by
      rw [hlink]
      have h3 : ξ (W.β g) = 0 := by rw [← hz]; exact hQz ((hchar' g).2 h1)
      show Algebra.ofId (OE E) (Ql l) (ξ (W.β g)) = 0
      rw [h3, map_zero]
    have h4 : z (((l : ℕ) : W.𝒜.𝔇.Tr l) ^ n * f - W.α g) = 0 := hPz hg
    rw [map_sub, h2, sub_zero] at h4
    exact zero_of_pow h4
  have hsupQ := GaloisRingLocalization.sup_mono W.𝒜.𝒦 _ P PQ hPPQ hsup
  have hxPQ : ∀ i : Fin r, t ≤ (i : ℕ) → W.𝒜.𝔇.alg l (W.L.σ i - GaloisRingLocalization.ep W s i) ∈ PQ := fun i hi => by
    rw [← alphaC]; exact (hchar' _).1 (hx i hi)
  have hd := fibTr W h hV s c' ξ hc' hξ z hlk t ht PQ hle hsupQ hxPQ
  rw [hkdQ]
  have := add_le_add_right hd 1
  push_cast
  exact (add_comm _ _).trans_le (this.trans_eq (add_comm _ _))

end
end HeckeComponentSurjection
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight
namespace HeckeComponentSurjection
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A'.R Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ} {W : OneParameterSetting E m q k D U ex Q Dn A'.R Δ Tp Wt V J Ref x₀ r}

theorem ep_eq_algebraMap (hok : W.Ok) (s : Fin 2) (i : Fin r) :
    GaloisRingLocalization.ep W s i = algebraMap (OE E) A'.R (W.dg s (W.σR i)) := by
  rw [← hok.ec s i]
  unfold GaloisRingLocalization.ep
  split_ifs <;> rfl

theorem xiSigma (hok : W.Ok) (s : Fin 2) (c' : ℕ) (ξ : OPt W.𝓔) (hξ : ξ ∈ W.DiagonalGaloisPoints s c') (i : Fin r) :
    ξ (W.β (MvPolynomial.C (W.L.σ i - GaloisRingLocalization.ep W s i))) = 0 := by
  rw [beta_C_eq_aE, map_sub, ep_eq_algebraMap hok, hok.aO, hok.aσ, map_sub, AlgHom.commutes, Algebra.algebraMap_self,
    RingHom.id_apply, ← AlgHom.comp_apply, hξ.1, sub_self]

theorem algHom_C_algebraMap {B : CompleteNoetherianLocalAlgebra E} (cB : W.PP →ₐ[OE E] B.R) (o : OE E) :
    cB (MvPolynomial.C (algebraMap (OE E) A'.R o)) = algebraMap (OE E) B.R o := by
  rw [← MvPolynomial.algebraMap_apply, AlgHom.commutes]

theorem pt_alg {C : CompleteNoetherianLocalAlgebra E} (w : Pt C) (o : OE E) : w (algebraMap (OE E) C.R o) = (o : Ql l) := by
  rw [AlgHom.commutes]; rfl

theorem preInP {δ : ℕ} {c₀ : G} {hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L} {a : (ℕ → G) → OE E} {ε₀ : ℝ}
    (h : W.Hyp δ c₀ hc a ε₀) (s : Fin 2) (t : ℕ) (ht : t ≤ r) (P : Ideal (W.𝒜.𝔇.Tr l)) [P.IsPrime]
    (hsup : W.𝒜.𝒦.Sup P (W.L.Dp t (GaloisRingLocalization.pre (GaloisRingLocalization.ep W s) t ht))) (i : Fin r) (hi : (i : ℕ) < t) :
    W.α (MvPolynomial.C (W.L.σ i - GaloisRingLocalization.ep W s i)) ∈ P := by
  rw [alphaC]
  refine mem_prime_of_annihilates_of_support W P _ hsup _ fun j v => ?_
  exact h.kz _ _ (SupportOfEulerCharacteristic.sigma_sub_smul_eq_zero_of_lt W.L (GaloisRingLocalization.ep W s) (ep_mem_adm W s) t ht i hi) j v

end
end HeckeComponentSurjection
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight
namespace HeckeComponentSurjection
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A'.R Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ} {W : OneParameterSetting E m q k D U ex Q Dn A'.R Δ Tp Wt V J Ref x₀ r}

def remainingParameter (s : Fin 2) (t : ℕ) {B : CompleteNoetherianLocalAlgebra E} (cB : W.PP →ₐ[OE E] B.R) (j : Fin (r - t)) : B.R :=
  cB (MvPolynomial.C (W.L.σ ⟨t + j, by omega⟩ - GaloisRingLocalization.ep W s ⟨t + j, by omega⟩))

theorem densM {δ : ℕ} {c₀ : G} {hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L} {a : (ℕ → G) → OE E} {ε₀ : ℝ}
    (h : W.Hyp δ c₀ hc a ε₀) (hV : T.DeltaFunctorVanishing) (hS : T.DensityOverDenseParameters) (s : Fin 2) (c' : ℕ) (ξ : OPt W.𝓔)
    (hc' : W.c - W.b ≤ c') (hξ : ξ ∈ W.DiagonalGaloisPoints s c') (t : ℕ) (ht : t < r) (z : W.𝒜.𝔇.Tr l →+* Ql l)
    (hlk : W.HeckeGaloisLinked z (OPt.pt ξ)) (P : Ideal (W.𝒜.𝔇.Tr l)) [hP : P.IsPrime] (hPz : P ≤ RingHom.ker z)
    (hsup : W.𝒜.𝒦.Sup P (W.L.Dp t (GaloisRingLocalization.pre (GaloisRingLocalization.ep W s) t ht.le)))
    (B : CompleteNoetherianLocalAlgebra E) (cB : W.PP →ₐ[OE E] B.R) (z₀ : OPt B)
    (eqv : Localization.Away ((l : ℕ) : B.R) ≃+* W.𝒜.𝔇.Tr l ⧸ P) (hB : IsDomain B.R)
    (hker : ∀ p, cB p = 0 ↔ W.α p ∈ P) (hz : ∀ p, z₀ (cB p) = ξ (W.β p))
    (heqv : ∀ p, eqv (algebraMap B.R _ (cB p)) = Ideal.Quotient.mk P (W.α p))
    (hkdB : ((δ + (r - t) + 1 : ℕ) : WithBot ℕ∞) ≤ quotientKrullDim B ⊥) (M : ℕ) :
    ∃ (B' : CompleteNoetherianLocalAlgebra E) (ι' : B.R →ₐ[OE E] B'.R) (z' : OPt B'), DilAt W.ϖ M (δ + (r - t)) B B' ι' z₀ z' ∧
      ∀ x : B'.R, x ≠ 0 → ∃ (w : Pt B') (z : W.𝒜.𝔇.Tr l →+* Ql l) (e : Fin r → A'.R), w x ≠ 0 ∧
        (∀ p, w (ι' (cB p)) = z (W.α p)) ∧ e ∈ W.L.Cls ∧
        (∀ i, ∃ o : OE E, e i = algebraMap (OE E) A'.R o ∧ z (W.𝒜.𝔇.alg l (W.L.σ i)) = (o : Ql l)) ∧
        W.𝒜.𝒦.Sup (RingHom.ker z) (W.L.Vc e) ∧ z W.𝒜.g ≠ 0 := by
  have hx0 : ∀ j, z₀ (remainingParameter s t cB j) = 0 := fun j => by rw [remainingParameter, hz, xiSigma h.ok s c' ξ hξ]
  have hdimR : ((r - t + δ + 1 : ℕ) : WithBot ℕ∞) ≤ quotientKrullDim B ⊥ := by
    rw [show r - t + δ = δ + (r - t) by omega]; exact hkdB
  obtain ⟨M', B', ι', z', φ, hdil, hφi, hφf, hφx⟩ := ChangeOfWeight.parameterRescaling_holds l E W.ϖ B z₀ (r - t) δ M (remainingParameter s t cB)
    h.ok.fd h.ok.unif hB hdimR hx0 fun Qb hQ hQz hxQ =>
      locHyp h hV s c' ξ hc' hξ t ht.le z hlk P hPz hsup B cB z₀ eqv hz heqv Qb hQ hQz fun i hi => by
        have := hxQ ⟨(i : ℕ) - t, by omega⟩
        unfold remainingParameter at this
        have e : (⟨t + ((i : ℕ) - t), by omega⟩ : Fin r) = i := Fin.ext (by simp; omega)
        rwa [e] at this
  rw [show r - t + δ = δ + (r - t) by omega] at hdil
  refine ⟨B', ι', z', hdil, fun x hx => ?_⟩
  have hl0 : ((l : ℕ) : Ql l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  obtain ⟨gt, n, hgt⟩ := exists_pow_mul_sub_mem_of_support h s t ht.le P hsup W.𝒜.g
  have hlink : ∀ p, z (W.α p) = OPt.pt ξ (W.β p) := fun p =>
    LocalizedEulerCharacteristic.hecke_eq_of_comp_eq W z ξ (LocalizedEulerCharacteristic.comp_eq_of_linked W z ξ hlk) p
  have hzg : z (W.α gt) ≠ 0 := by
    have h1 : z (((l : ℕ) : W.𝒜.𝔇.Tr l) ^ n * W.𝒜.g - W.α gt) = 0 := hPz hgt
    rw [map_sub, sub_eq_zero] at h1
    rw [← h1, map_mul, map_pow, map_natCast]
    exact mul_ne_zero (pow_ne_zero _ hl0) (h.gne s c' z ξ hc' hξ hlk)
  have hcg : cB gt ≠ 0 := fun h0 => hzg (by
    rw [hlink]
    have h2 := hz gt
    rw [h0, map_zero] at h2
    show Algebra.ofId (OE E) (Ql l) (ξ (W.β gt)) = 0
    rw [← h2, map_zero])
  obtain ⟨hdom', -, hι'i, -, -, -⟩ := hdil
  have hy0 : x * ι' (cB gt) ≠ 0 := mul_ne_zero hx fun h0 => hcg (hι'i (by rw [h0, map_zero]))
  let S : Set (PolarisedDeformation.PS E (r - t) →ₐ[OE E] OE E) := {y | ∃ o : Fin r → OE E,
    (fun i => algebraMap (OE E) A'.R (o i)) ∈ W.L.Cls ∧ (∀ i : Fin r, (i : ℕ) < t → o i = W.dg s (W.σR i)) ∧
    ∀ (j : Fin (r - t)) (i : Fin r), (i : ℕ) = t + j → o i - W.dg s (W.σR i) = W.ϖ ^ M' * y (MvPowerSeries.X j)}
  have hdense : ∀ f : PolarisedDeformation.PS E (r - t), f ≠ 0 → ∃ y ∈ S, y f ≠ 0 := fun f hf => by
    obtain ⟨o, y, h1, h2, h3, h4⟩ := h.acc s t M' ht f hf
    exact ⟨y, ⟨o, h1, h2, h3⟩, h4⟩
  obtain ⟨w, hw, y, ⟨o, hcls, hpre, hrel⟩, hwy⟩ := hS l E (r - t) δ B' φ S h.ok.fd hdom' hφi hφf hdense _ hy0
  rw [map_mul] at hw
  have hwx : w x ≠ 0 := left_ne_zero_of_mul hw
  have hwg : w (ι' (cB gt)) ≠ 0 := right_ne_zero_of_mul hw
  have hwl : IsUnit ((w : B'.R →+* Ql l).comp (ι' : B.R →+* B'.R) ((l : ℕ) : B.R)) := by
    rw [map_natCast]; exact isUnit_iff_ne_zero.2 hl0
  let lw : Localization.Away ((l : ℕ) : B.R) →+* Ql l := IsLocalization.Away.lift ((l : ℕ) : B.R) hwl
  let z' : W.𝒜.𝔇.Tr l →+* Ql l := lw.comp (eqv.symm.toRingHom.comp (Ideal.Quotient.mk P))
  have hz'α : ∀ p, z' (W.α p) = w (ι' (cB p)) := fun p => by
    show lw (eqv.symm (Ideal.Quotient.mk P (W.α p))) = _
    rw [← heqv, RingEquiv.symm_apply_apply]
    exact IsLocalization.lift_eq _ _
  have hPz' : P ≤ RingHom.ker z' := fun f hf => by
    show lw (eqv.symm (Ideal.Quotient.mk P f)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hf, map_zero, map_zero]
  have hz'o : ∀ o : OE E, z' (W.𝒜.𝔇.alg l (algebraMap (OE E) A'.R o)) = (o : Ql l) := fun o => by
    rw [← alphaC, hz'α, algHom_C_algebraMap, AlgHom.commutes, pt_alg]
  have hσ : ∀ i : Fin r, z' (W.𝒜.𝔇.alg l (W.L.σ i)) = (o i : Ql l) := fun i => by
    have hsplit : W.L.σ i = (W.L.σ i - GaloisRingLocalization.ep W s i) + algebraMap (OE E) A'.R (W.dg s (W.σR i)) := by
      rw [← ep_eq_algebraMap h.ok]; ring
    rw [hsplit, map_add, map_add, hz'o, ← alphaC, hz'α]
    by_cases hi : (i : ℕ) < t
    · have h0 : cB (MvPolynomial.C (W.L.σ i - GaloisRingLocalization.ep W s i)) = 0 :=
        (hker _).2 (preInP h s t ht.le P hsup i hi)
      rw [h0, map_zero, map_zero, zero_add, hpre i hi]
    · let j : Fin (r - t) := ⟨(i : ℕ) - t, by omega⟩
      have e : (⟨t + (j : ℕ), by omega⟩ : Fin r) = i := Fin.ext (by simp [j]; omega)
      have hxj : remainingParameter s t cB j = cB (MvPolynomial.C (W.L.σ i - GaloisRingLocalization.ep W s i)) := by
        unfold remainingParameter; rw [e]
      have hr := congrArg (fun o : OE E => (o : Ql l)) (hrel j i (by simp [j]; omega))
      push_cast at hr
      rw [← hxj, hφx j, map_mul, hwy j, map_pow, pt_alg]
      linear_combination -hr
  let e : Fin r → A'.R := fun i => algebraMap (OE E) A'.R (o i)
  have hpreE : GaloisRingLocalization.pre (GaloisRingLocalization.ep W s) t ht.le = GaloisRingLocalization.pre e t ht.le := funext fun i => by
    simp only [GaloisRingLocalization.pre, e]
    rw [ep_eq_algebraMap h.ok, hpre _ (by simp)]
  haveI : (RingHom.ker z').IsPrime := RingHom.ker_isPrime z'
  have hsupz : W.𝒜.𝒦.Sup (RingHom.ker z') (W.L.Dp t (GaloisRingLocalization.pre e t ht.le)) := by
    rw [← hpreE]; exact GaloisRingLocalization.sup_mono W.𝒜.𝒦 _ P _ hPz' hsup
  have hcut := cutChain W h.finA h.mul e (W.L.admC e hcls) (RingHom.ker z') t ht.le hsupz
    fun i _ => by rw [RingHom.mem_ker, map_sub, map_sub, hσ, hz'o, sub_self]
  have hcl := clsTr W h hV e hcls (RingHom.ker z') hcut
  have hz'g : z' W.𝒜.g ≠ 0 := by
    intro h0
    have h1 : z' (((l : ℕ) : W.𝒜.𝔇.Tr l) ^ n * W.𝒜.g - W.α gt) = 0 := hPz' hgt
    rw [map_sub, map_mul, h0, mul_zero, zero_sub, neg_eq_zero, hz'α] at h1
    exact hwg h1
  exact ⟨w, z', e, hwx, fun p => (hz'α p).symm, hcls, fun i => ⟨o i, rfl, hσ i⟩, hcl, hz'g⟩

end
end HeckeComponentSurjection
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight

theorem heckeBOf (hS : T.DensityOverDenseParameters) (hV : T.DeltaFunctorVanishing) : T.HeckeB := by
  intro l _ E m q k D U ex Q Dn A' Δ Tp _ _ Wt V J Ref x₀ r W δ c₀ hc a ε₀ h s c' ξ hc' hξ t ht z hlk
    P hP hPz hsup hdim
  have hsup' : W.𝒜.𝒦.Sup P (W.L.Dp t (GaloisRingLocalization.pre (GaloisRingLocalization.ep W s) t ht.le)) := hsup
  obtain ⟨B, cB, z₀, eqv, hB, hcB, hker, hz, heqv, -, hkdB⟩ :=
    HeckeComponentSurjection.exists_complete_ring_kd_bot_eq h s ξ t ht.le z hlk P hPz hsup'
  have hkdB' : ((δ + (r - t) + 1 : ℕ) : WithBot ℕ∞) ≤ quotientKrullDim B ⊥ := by
    rw [hkdB]
    have := add_le_add_right hdim 1
    push_cast at this ⊢
    exact (add_comm _ _).trans_le (this.trans_eq (add_comm _ _))
  refine ⟨B, (cB : W.PP →+* B.R), z₀, ⟨hB, hcB, fun o => HeckeComponentSurjection.algHom_C_algebraMap cB o, hz, fun M =>
    HeckeComponentSurjection.densM h hV hS s c' ξ hc' hξ t ht z hlk P hPz hsup' B cB z₀ eqv hB hker hz heqv hkdB' M⟩, hker⟩

end ChangeOfWeight
end
end
section

namespace ChangeOfWeight
theorem fullComponentCore_holds : T.FullComponentCore := fuCoreHolds dilatedTraceCore_holds
theorem fullComponentFixedWeight_holds : T.FullComponentFixedWeight := fullComponentFixedWeight_of_core fullComponentCore_holds
theorem classicalFibre_holds : T.ClFib := clFibHolds fullComponentFixedWeight_holds
theorem fibreOf_holds : T.FibOf := fibOfHolds classicalFibre_holds
theorem plainMove_holds : T.PlainMove := plainMoveHolds fullComponentFixedWeight_holds
theorem plainEnd_holds : T.PlainEnd := plainEndHolds fullComponentFixedWeight_holds engToHolds
theorem concreteWeightStep_of_heckeB (hB : T.HeckeB) : T.ConcreteWeightStep :=
  concreteStep_of_abstract_inputs (stepHHolds eulHolds longExactTwoOutOfThree_holds herbrandQuotient_holds) (stepDHolds eulHolds longExactTwoOutOfThree_holds herbrandQuotient_holds) pathPropagationExists_holds
    uniqEHolds dimCatCHolds dimLocHolds dResHolds dResLenHolds (genVanHolds (dVanHolds eulHolds longExactTwoOutOfThree_holds))
    (stageFamilyPrimeUniqueness_of_fullComponent hB (fueHolds fullComponentCore_holds))
theorem primeUniqueness_of_heckeStatement (hB : T.HeckeB) : T.P2C := cutChain_of_moves plainMove_holds plainEnd_holds (wStepPHolds (concreteWeightStep_of_heckeB hB))
theorem heckeB_holds : T.HeckeB := heckeBOf densSHolds (dVanHolds eulHolds longExactTwoOutOfThree_holds)
theorem concreteWeightStep_holds : T.ConcreteWeightStep := concreteWeightStep_of_heckeB heckeB_holds
theorem primeUniqueness_holds : T.P2C := primeUniqueness_of_heckeStatement heckeB_holds
end ChangeOfWeight
end
