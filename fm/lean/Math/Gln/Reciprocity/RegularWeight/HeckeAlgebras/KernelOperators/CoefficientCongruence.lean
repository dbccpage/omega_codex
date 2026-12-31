import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.DepthAssociatedPrimes
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Reciprocity.RegularWeight.Families.WeightChange.StepData
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.CoefficientFunctor
import Gln.Reciprocity.RegularWeight.Families.Patching.UltraproductAnnihilation
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing MvPowerSeries

noncomputable section
namespace ChangeOfWeight.PowerSeriesCongruence
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q r : ℕ}

theorem X_mem (fd : FiniteDimensional ℚ_[l] E) (j : Fin (q + r + 1)) :
    (X j : PS E (q + r + 1)) ∈ maximalIdeal (ReciprocityAssembly.T.powerSeriesCompleteLocal_holds E (q + r + 1) fd).A.R := by
  rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]
  simp

theorem C_mem (fd : FiniteDimensional ℚ_[l] E) (c : OE E) (hc : ‖(c : Ql l)‖ < 1) :
    (C c : PS E (q + r + 1)) ∈ maximalIdeal (ReciprocityAssembly.T.powerSeriesCompleteLocal_holds E (q + r + 1) fd).A.R := by
  have := (ReciprocityAssembly.T.powerSeriesCompleteLocal_holds E (q + r + 1) fd).A.lam c hc
  simpa [MvPowerSeries.algebraMap_apply] using this

theorem idl_le_maximalIdeal (fd : FiniteDimensional ℚ_[l] E) (sc : OE E) (av : Fin r → ℕ)
    (hn : ∀ i, ‖((sc * (av i : OE E) : OE E) : Ql l)‖ < 1) :
    ChangeOfWeight.PatchingLocalRings.patchingVariableIdeal q r sc av true ≤ maximalIdeal (ReciprocityAssembly.T.powerSeriesCompleteLocal_holds E (q + r + 1) fd).A.R := by
  unfold ChangeOfWeight.PatchingLocalRings.patchingVariableIdeal
  refine sup_le (Ideal.span_le.2 ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact sub_mem (X_mem fd _) (C_mem fd _ (hn i))
  · simp only [if_true]
    exact Ideal.span_le.2 (by simpa using X_mem fd _)

theorem norm_sc (sc : OE E) (hsc : ‖(sc : Ql l)‖ < 1) (n : ℕ) : ‖((sc * (n : OE E) : OE E) : Ql l)‖ < 1 := by
  rw [Subring.coe_mul, norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (LocalLiftingRing.nle _)) hsc

theorem exists_sub_rename_mem_ideal (fd : FiniteDimensional ℚ_[l] E) (sc : OE E) (hsc : ‖(sc : Ql l)‖ < 1) (av : Fin r → ℕ)
    (x : PS E (q + r + 1)) : ∃ s : PS E q, x - MvPowerSeries.rename (ChangeOfWeight.PatchingLocalRings.iη q r) s ∈ ChangeOfWeight.PatchingLocalRings.patchingVariableIdeal q r sc av true := by
  have hn : ∀ i, ‖((sc * (av i : OE E) : OE E) : Ql l)‖ < 1 := fun i => norm_sc sc hsc _
  obtain ⟨ψ, h1, h2, h3⟩ := ReciprocityAssembly.T.powerSeries_universal_enumerated (E := E) (q := q) (r := r) (fun i => sc * (av i : OE E)) fd hn
    (ReciprocityAssembly.T.powerSeriesCompleteLocal_holds E q fd).A (AlgHom.id (OE E) (PS E q)) (fun _ => 0) 0 (fun _ => zero_mem _) (zero_mem _)
  let I := ChangeOfWeight.PatchingLocalRings.patchingVariableIdeal (E := E) q r sc av true
  let Qc := LocalLiftingRing.A.quotientCompleteLocal (ReciprocityAssembly.T.powerSeriesCompleteLocal_holds E (q + r + 1) fd).A I (idl_le_maximalIdeal fd sc av hn)
  let π : PS E (q + r + 1) →ₐ[OE E] Qc.R := Ideal.Quotient.mkₐ (OE E) I
  let θ : PS E (q + r + 1) →ₐ[OE E] PS E (q + r + 1) := (ReciprocityAssembly.powerSeriesVariableInclusion (ReciprocityAssembly.PowerSeriesEnumeration.eY q r)).comp ψ
  have hθ : ∀ s, ReciprocityAssembly.powerSeriesVariableInclusion (E := E) (ReciprocityAssembly.PowerSeriesEnumeration.eY q r) s = MvPowerSeries.rename (ChangeOfWeight.PatchingLocalRings.iη q r) s := by
    intro s
    have : (fun i => ReciprocityAssembly.PowerSeriesEnumeration.eY q r (Sum.inl i)) = ChangeOfWeight.PatchingLocalRings.iη q r := funext (ReciprocityAssembly.PowerSeriesEnumeration.eY_inl q r)
    simp only [ReciprocityAssembly.powerSeriesVariableInclusion, this]
  have key : π.comp θ = π := by
    refine (ReciprocityAssembly.T.powerSeries_map_existsUnique (q + r + 1) fd Qc).2 _ _ fun j => ?_
    obtain ⟨e, rfl⟩ := (ReciprocityAssembly.PowerSeriesEnumeration.eY q r).surjective j
    rcases e with i | i | ⟨⟩
    · have e1 : ReciprocityAssembly.powerSeriesVariableInclusion (E := E) (ReciprocityAssembly.PowerSeriesEnumeration.eY q r) (X i) = X (ReciprocityAssembly.PowerSeriesEnumeration.eY q r (Sum.inl i)) :=
        MvPowerSeries.rename_X _ _
      have e2 : ψ (X (ReciprocityAssembly.PowerSeriesEnumeration.eY q r (Sum.inl i))) = X i := by
        rw [← e1, ← AlgHom.comp_apply, h1]; rfl
      change Ideal.Quotient.mk I (ReciprocityAssembly.powerSeriesVariableInclusion (E := E) (ReciprocityAssembly.PowerSeriesEnumeration.eY q r) (ψ (X (ReciprocityAssembly.PowerSeriesEnumeration.eY q r (Sum.inl i))))) =
        Ideal.Quotient.mk I (X (ReciprocityAssembly.PowerSeriesEnumeration.eY q r (Sum.inl i)))
      rw [e2, e1]
    · rw [ReciprocityAssembly.PowerSeriesEnumeration.eY_inr_inl]
      have e2 : ψ (X (ChangeOfWeight.PatchingLocalRings.iσ q r i)) = C (sc * (av i : OE E)) := by
        have := h2 i
        rw [map_sub, sub_eq_zero] at this
        rw [this]
        simpa [MvPowerSeries.algebraMap_apply] using ψ.commutes (sc * (av i : OE E))
      have e3 : ReciprocityAssembly.powerSeriesVariableInclusion (E := E) (ReciprocityAssembly.PowerSeriesEnumeration.eY q r) (C (sc * (av i : OE E))) = C (sc * (av i : OE E)) := by
        rw [hθ]; exact MvPowerSeries.rename_C _ _
      change Ideal.Quotient.mk I (ReciprocityAssembly.powerSeriesVariableInclusion (E := E) (ReciprocityAssembly.PowerSeriesEnumeration.eY q r) (ψ (X (ChangeOfWeight.PatchingLocalRings.iσ q r i)))) =
        Ideal.Quotient.mk I (X (ChangeOfWeight.PatchingLocalRings.iσ q r i))
      rw [e2, e3]
      refine Ideal.Quotient.eq.2 ?_
      rw [← neg_sub, neg_mem_iff]
      exact Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)
    · rw [ReciprocityAssembly.PowerSeriesEnumeration.eY_inr_inr]
      change Ideal.Quotient.mk I (ReciprocityAssembly.powerSeriesVariableInclusion (E := E) (ReciprocityAssembly.PowerSeriesEnumeration.eY q r) (ψ (X (ChangeOfWeight.PatchingLocalRings.iy q r)))) =
        Ideal.Quotient.mk I (X (ChangeOfWeight.PatchingLocalRings.iy q r))
      rw [h3, map_zero, map_zero]
      refine (Ideal.Quotient.eq_zero_iff_mem.2 ?_).symm
      refine Ideal.mem_sup_right ?_
      simp only [if_true]
      exact Ideal.subset_span rfl
  refine ⟨ψ x, ?_⟩
  have hx := DFunLike.congr_fun key x
  change Ideal.Quotient.mk I (ReciprocityAssembly.powerSeriesVariableInclusion (E := E) (ReciprocityAssembly.PowerSeriesEnumeration.eY q r) (ψ x)) = Ideal.Quotient.mk I x at hx
  rw [← hθ]
  exact Ideal.Quotient.eq.1 hx.symm
end ChangeOfWeight.PowerSeriesCongruence
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

noncomputable section
namespace ChangeOfWeight.FiniteIntegralGeneration
open ChangeOfWeight.PowerSeriesCongruence
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp)

theorem actAt (fd : FiniteDimensional ℚ_[l] E) (hsc : ‖(b.sc : Ql l)‖ < 1)
    (hsA : ∀ x, b.sA x = MvPowerSeries.rename (ChangeOfWeight.PatchingLocalRings.iη q r) x) (hfin : ChangeOfWeight.WeightDescent₂.StandardModulesFinite b)
    (lam : Dom b) (a : Fin r → ℕ) :
    Module.Finite b.A.R (b.Vμ (lam, a, true)).X ∧
    ∀ a' : b.A.R, ∃ s : b.kS.A.R, ∀ v : (b.Vμ (lam, a, true)).X, (a' - b.sA s) • v = 0 := by
  have hμ := hfin ⟨lam, a, true⟩
  have hF : Module.Finite b.A.R (b.Vμ (lam, a, true)).X := hμ.1
  have hK : ∀ a' ∈ patchingVariableIdeal q r b.sc a true, ∀ v : (b.Vμ (lam, a, true)).X, (a' : b.A.R) • v = 0 := hμ.2.1
  refine ⟨hF, fun a' => ?_⟩
  obtain ⟨s, hs⟩ := exists_sub_rename_mem_ideal fd b.sc hsc a a'
  refine ⟨s, fun v => hK _ ?_ v⟩
  have : (b.sA : b.kS.A.R →+* b.A.R) s = MvPowerSeries.rename (ChangeOfWeight.PatchingLocalRings.iη q r) s := hsA s
  exact this ▸ hs
end

theorem finIntGen {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {Δ Tp : Type}
    [Monoid Δ] [One Tp] (A : CompleteNoetherianLocalAlgebra E) (F : FixedWeightSetting E m q k D U A.R Δ Tp) (Dn : ℕ → Set G) (fd : FiniteDimensional ℚ_[l] E)
    (hanch : IsAnchoredToPlainComplexes F.𝒜.𝔇 l F.𝒜.𝒦) (hfin : Module.Finite A.R F.V.X)
    (hact : ∀ a : A.R, ∃ s : F.S.R, ∀ v : F.V.X, (a - F.sA s) • v = 0)
    (hTh : ∀ γ i, ∃ f : ∀ n, F.𝒜.𝔇.H n, F.𝒜.Th γ i = algebraMap _ (F.𝒜.𝔇.Tr l) f) :
    (∀ j, IsFiniteAfterInvertingP ((F.𝒜.𝔇.alg l).comp (F.sA : F.S.R →+* A.R)) l (F.𝒜.𝒦.K j F.V)) ∧
    ∃ s : Finset (MvPolynomial (HeckePolynomialVariable Dn m Tp) F.S.R), ∀ g, ∃ c : MvPolynomial (HeckePolynomialVariable Dn m Tp) F.S.R → F.S.R,
      ∀ i (v : F.𝒜.𝒦.K i F.V), F.α Dn (g - ∑ x ∈ s, MvPolynomial.C (c x) * x) • v = 0 := by
  have hres : Finite (A.R ⧸ maximalIdeal A.R) := by
    have := PolarisedDeformation.ca2.fin_pow fd A 1
    rw [pow_one] at this
    exact this
  have h := ChangeOfWeight.fin0Holds ChangeOfWeight.plainLimit_finite_holds ChangeOfWeight.anchored_killing_holds A.R Δ Tp U F.𝒜.𝔇 l Fact.out hres A.complete F.S.R
    (F.sA : F.S.R →+* A.R) F.𝒜.𝒦 F.V hanch hfin hact
  refine ⟨h.1, ?_⟩
  exact h.2 (HeckePolynomialVariable Dn m Tp) (Sum.elim (fun x : {γ : ℕ → G // ∀ n, γ n ∈ Dn n} × Fin m => F.𝒜.Th x.1.1 x.2)
    (F.𝒜.𝔇.utT l)) fun i => by
      rcases i with x | t
      · exact hTh x.1.1 x.2
      · exact ⟨_, rfl⟩
end ChangeOfWeight.FiniteIntegralGeneration
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

noncomputable section
namespace ChangeOfWeight.GaloisHypothesisUpdate
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {Δ Tp : Type}
    [Monoid Δ] [One Tp] (A : CompleteNoetherianLocalAlgebra E) (F : FixedWeightSetting E m q k D U A.R Δ Tp)
structure GaloisSideHypotheses (Z : PatchedRingCoordinates D q k) (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (Dn : ℕ → Set G) (c₀ : G) (a : (ℕ → G) → OE E)
    (ε₀ : ℝ) (J' : Ideal D.R₀.R) : Prop where
  dok : D.Ok
  za : Z.A U
  zc : Z.C U ex Q
  galoisPointsArePatched : GaloisPointsArePatchedPoints Z U ex Q
  free : (U : Filter ℕ) ≤ Filter.atTop
  patchedClosureApprox : PatchedClosureApproximation Z
  den : ∀ n, Dn n ⊆ Gal D.L
  εpos : 0 < ε₀
  εlt : ε₀ < 1
  gle : Gal D.L ≤ Gal D.F
  c₀F : c₀ ∈ Gal D.F
  c₀L : c₀ ∉ Gal D.L
  c₀sq : c₀ * c₀ = 1
  pol : D.pol → D.a c₀ = 1
  lim : ∀ γ, IsUltrafilterLimit U (fun n => D.a (γ n)) (a γ)
  isFrameInvariantIdeal₂ : FramedDeformation.IsFrameInvariantIdeal D.pol (FramedDeformation.dgp D.F D.T D.c) D.ρ J'

theorem coefficient_congruence_update (V : ProfiniteCoefficientModule A.R Δ) (J' : Ideal D.R₀.R) (c d : ℕ) (g : F.𝒜.𝔇.Tr l)
    (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (Dn : ℕ → Set G) (δ : ℕ) (c₀ : G) (a : (ℕ → G) → OE E) (ε₀ : ℝ)
    (fd : FiniteDimensional ℚ_[l] E) (hg : GaloisSideHypotheses (U := U) F.Z ex Q Dn c₀ a ε₀ J')
    (unif : FramedDeformation.Unif F.ϖ) (cN : 4 * F.b + 4 ≤ c ∧ c ≤ F.N ∧ 6 * F.b + 6 ≤ F.N) (disc : FramedDeformation.IsDisc F.A₀ F.u₀)
    (quasiProjective : FramedDeformation.QuasiProjectiveRepresenting F.Λ (FramedDeformation.DerivationsAlong (F.Z.f : D.R₀.R →+* F.Z.R.R) (F.xΛ : F.Z.R.R →+* F.Λ))
      (algebraMap _ F.Λ F.ϖ ^ F.b) F.G₀)
    (sη : ∀ i b, F.sZ (F.ηS i b) = F.Z.η i b ∧ F.sA (F.ηS i b) = F.𝒜.η i b)
    (adjoin_eta_dense : ∀ (s : F.S.R) (K : ℕ), ∃ s' ∈ Algebra.adjoin (OE E) (Set.range fun ib : Fin q × Fin k => F.ηS ib.1 ib.2),
      s - s' ∈ IsLocalRing.maximalIdeal F.S.R ^ K)
    (trX : ∀ γ, F.𝒜.X γ = - F.𝒜.Th γ (m - 1))
    (auxCountIdentity : F.fr + (if D.pol then 0 else 1) = Nat.card (FramedDeformation.Omg m D.pol) * (Nat.card (FramedDeformation.FramedPlace D.F D.T) + 1))
    (dlt : δ + F.fr = d + F.G₀)
    (hanch : IsAnchoredToPlainComplexes F.𝒜.𝔇 l F.𝒜.𝒦) (hfin : Module.Finite A.R V.X)
    (hact : ∀ a : A.R, ∃ s : F.S.R, ∀ v : V.X, (a - F.sA s) • v = 0)
    (hTh : ∀ γ i, ∃ f : ∀ n, F.𝒜.𝔇.H n, F.𝒜.Th γ i = algebraMap _ (F.𝒜.𝔇.Tr l) f) :
    (F.upd V J' c d g).Ok ex Q Dn δ c₀ a ε₀ :=
  have hfi := ChangeOfWeight.FiniteIntegralGeneration.finIntGen A (F.upd V J' c d g) Dn fd hanch hfin hact hTh
  ⟨unif, cN, disc, quasiProjective, hg.dok, hg.za, hg.zc, hg.galoisPointsArePatched, hg.free, hg.patchedClosureApprox, hg.den, hg.εpos, hg.εlt, hg.gle, hg.c₀F,
    hg.c₀L, hg.c₀sq, hg.pol, hg.lim, sη, adjoin_eta_dense, hg.isFrameInvariantIdeal₂, hfi.1, hfi.2, fun γ _ => trX γ, auxCountIdentity, dlt⟩
end
end ChangeOfWeight.GaloisHypothesisUpdate
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

noncomputable section
namespace ChangeOfWeight.PowerSeriesDenseGeneration

theorem exists_adjoin_X_sub_mem_maximalIdeal_pow {l : ℕ} [Fact l.Prime] {E : Cf l} (q : ℕ) (fd : FiniteDimensional ℚ_[l] E) (kS : PowerSeriesCompleteLocal E q) (s : kS.A.R) (K : ℕ) :
    ∃ s' ∈ Algebra.adjoin (OE E) (Set.range fun ib : Fin q × Fin 1 => (MvPowerSeries.X ib.1 : kS.A.R)),
      s - s' ∈ maximalIdeal kS.A.R ^ K := by
  have := kS.lr
  obtain ⟨s', hs', h⟩ := (ReciprocityAssembly.T.powerSeries_generators_dense (ReciprocityAssembly.PowerSeriesEnumeration.eY q 0) (fun _ => 0) fd (fun i => i.elim0)).2 s K
  refine ⟨s', Algebra.adjoin_mono ?_ hs', h⟩
  rintro _ ⟨i, rfl⟩
  exact ⟨(i, 0), rfl⟩

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp)

theorem isAnchoredToPlainComplexes_holds : IsAnchoredToPlainComplexes (PlainSetting b x).𝒜.𝔇 l (PlainSetting b x).𝒜.𝒦 := b.𝒜.anchor₀

theorem thI (γ : ℕ → G) (i : ℕ) :
    ∃ f : ∀ n, (PlainSetting b x).𝒜.𝔇.H n, (PlainSetting b x).𝒜.Th γ i = algebraMap _ ((PlainSetting b x).𝒜.𝔇.Tr l) f :=
  (b.𝒜.hTh γ i).imp fun _ h => h.2

theorem exists_adjoin_eta_sub_mem_maximalIdeal_pow (fd : FiniteDimensional ℚ_[l] E) (s : (PlainSetting b x).S.R) (K : ℕ) :
    ∃ s' ∈ Algebra.adjoin (OE E) (Set.range fun ib : Fin q × Fin 1 => (PlainSetting b x).ηS ib.1 ib.2),
      s - s' ∈ IsLocalRing.maximalIdeal (PlainSetting b x).S.R ^ K := exists_adjoin_X_sub_mem_maximalIdeal_pow q fd b.kS s K

theorem foB (fd : FiniteDimensional ℚ_[l] E) (hg : GaloisHypothesisUpdate.GaloisSideHypotheses (U := b.U) b.Z (fun _ => 1) Q b.GaloisSubsetSequence x.c₀ b.aG x.ε₀ D.J)
    (unif : FramedDeformation.Unif x.ϖ) (bN : 6 * x.bb + 6 ≤ x.N) (disc : FramedDeformation.IsDisc x.A₀ x.t)
    (quasiProjective : FramedDeformation.QuasiProjectiveRepresenting Λp.R (FramedDeformation.DerivationsAlong (b.Z.f : D.R₀.R →+* b.Z.R.R) (b.xΛ : b.Z.R.R →+* Λp.R))
      (algebraMap _ Λp.R x.ϖ ^ x.bb) b.G₀)
    (sη : ∀ i k, (PlainSetting b x).sZ ((PlainSetting b x).ηS i k) = (PlainSetting b x).Z.η i k ∧ (PlainSetting b x).sA ((PlainSetting b x).ηS i k) = (PlainSetting b x).𝒜.η i k)
    (trX : ∀ γ, b.𝒜.X γ = -b.𝒜.Th γ (Rank.r - 1))
    (auxCountIdentity : b.fr + (if D.pol then 0 else 1) = Nat.card (FramedDeformation.Omg Rank.r D.pol) * (Nat.card (FramedDeformation.FramedPlace D.F D.T) + 1))
    (dlt : x.δ + b.fr = x.dF + b.G₀) (hsc : ‖(b.sc : Ql l)‖ < 1)
    (hsA : ∀ x, b.sA x = MvPowerSeries.rename (ChangeOfWeight.PatchingLocalRings.iη q r) x) (hfin : ChangeOfWeight.WeightDescent₂.StandardModulesFinite b) : ChangeOfWeight.WeightDescent₂.FoB b x := by
  intro lam a c' h1 h2
  have hact := ChangeOfWeight.FiniteIntegralGeneration.actAt b fd hsc hsA hfin lam a
  exact GaloisHypothesisUpdate.coefficient_congruence_update b.A (PlainSetting b x) (b.Vμ (lam, a, true)) D.J c' x.dF 1 (fun _ => 1) Q b.GaloisSubsetSequence x.δ x.c₀ b.aG x.ε₀ fd hg
    unif ⟨h1, h2, bN⟩ disc quasiProjective sη (exists_adjoin_eta_sub_mem_maximalIdeal_pow b x fd) trX auxCountIdentity dlt (isAnchoredToPlainComplexes_holds b x) hact.1 hact.2 (thI b x)
end
end ChangeOfWeight.PowerSeriesDenseGeneration
end
end
