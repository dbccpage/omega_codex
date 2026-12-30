import Gln.Reciprocity.RegularWeight.Families.WeightChange.StepData
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.BaseAndSteps
import Gln.Reciprocity.RegularWeight.Families.Patching.HeckeSubringExtension
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryCohomology.LevelDescent
import Gln.Reciprocity.RegularWeight.Families.GenericRoots.DistanceFromPowers
import Gln.Reciprocity.RegularWeight.Statements.ChangeOfWeight.StandardBaseChoices
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SiegelParabolic.PickExistence
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.PrimeRepresentatives
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.AlgebraicCharacters.Statements
import Gln.Reciprocity.RegularWeight.Statements.ChangeOfWeight.DatumExistence
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField
open IwahoriModel (Rank)
open FramedDeformation.GlobalPatchedRing ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
noncomputable section
namespace ReciprocityAssembly.ClassicalWeightFiniteness
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : FramedDeformation.GlobalLiftingData l E Rank.r} {Q : ℕ → FramedDeformation.TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}

theorem finite_of_finite_comp {A B T : Type} [CommRing A] [CommRing B] [CommRing T] (α : A →+* T) (β : B →+* A) (p : ℕ)
    (K : Type) [AddCommGroup K] [Module T K] (h : ChangeOfWeight.IsFiniteAfterInvertingP (α.comp β) p K) : ChangeOfWeight.IsFiniteAfterInvertingP α p K := by
  obtain ⟨s, hs⟩ := h
  refine ⟨s, fun v => ?_⟩
  obtain ⟨N, c, hc⟩ := hs v
  exact ⟨N, fun y => β (c y), hc⟩

theorem finite_at_classical_weight {b : WeightChangeBaseData E L D Q J S r Λp} {x : Cx D Λp} (hN : Need b x) (lam : Dom b) (a : Fin r → ℕ) :
    PlainFunctorFinite b (b.Vμ (lam, a, true)) := by
  intro j
  have hck := hN.A.ck
  have h46 : 4 * x.bb ≤ (x.Kn + 6) * x.bb := Nat.mul_le_mul_right _ (by omega)
  have fo := hN.H.fo lam a x.c (by omega) hck.2
  exact finite_of_finite_comp _ (b.sA : b.kS.A.R →+* b.A.R) l _ (fo.finS j)
end ReciprocityAssembly.ClassicalWeightFiniteness
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField
open IwahoriModel (Rank)
open FramedDeformation.GlobalPatchedRing ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps ChangeOfWeight.WeightChangeData

set_option linter.unusedVariables false
noncomputable section
namespace ReciprocityAssembly

theorem locOfB_of (h : ChangeOfWeight.WeightChangeSteps.T.LocInY) : ChangeOfWeight.T.LocOfB := by
  intro L _ _ n₀ mC l _ ι E I Y s hY hs
  letI := I.rk
  exact h Y.b Y.x hY.need (fun k => (s k).R) s hs.rings (fun _ => rfl)
    (fun k => ClassicalWeightFiniteness.finite_at_classical_weight hY.need _ _)

end ReciprocityAssembly

end
end
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps ChangeOfWeight.WeightDescent₂

set_option linter.unusedVariables false
noncomputable section
namespace ReciprocityAssembly.BlockCharpolyRoots
theorem pt_apply {l : ℕ} [Fact l.Prime] {E : Cf l} {A : CompleteNoetherianLocalAlgebra E} (ψ : OPt A) (a : A.R) : (OPt.pt ψ : A.R →+* Ql l) a = ((ψ a : OE E) : Ql l) := rfl

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  (b : WeightChangeBaseData E L D Q J S r Λp)

theorem charpoly_block_eq (hA : b.Z.A b.U) (hLF : Gal D.L ≤ Gal D.F) (ψ : OPt b.Z.R) (y : OPt D.R₀)
    (hy : ψ.comp b.Z.f = y) (g τ : G) (hg : g ∈ Gal D.L) (hτ : τ ∈ Gal D.F) (P : D.T)
    (hd : τ * g * τ⁻¹ ∈ FramedDeformation.dgp D.F D.T D.c (Sum.inl P)) :
    (blkAt b (OPt.pt ψ : b.Z.R.R →+* Ql l) g).charpoly =
      (if τ ∈ Gal D.L then (((D.ρ (Sum.inl P) (τ * g * τ⁻¹)).map y).map ((↑) : OE E → Ql l)).toBlocks₁₁
        else (((D.ρ (Sum.inl P) (τ * g * τ⁻¹)).map y).map ((↑) : OE E → Ql l)).toBlocks₂₂).charpoly := by
  have hb := ChangeOfWeight.T.BlockCharpolyBaseChange.charpoly_block_conj b.Z b.U hA g τ hg hτ hLF P hd
  have hmat : ((D.ρ (Sum.inl P) (τ * g * τ⁻¹)).map y).map ((↑) : OE E → Ql l) =
      ((D.ρ (Sum.inl P) (τ * g * τ⁻¹)).map b.Z.f).map (OPt.pt ψ : b.Z.R.R →+* Ql l) := by
    ext s t
    simp only [Matrix.map_apply, pt_apply, ← hy]
    rfl
  rw [hmat, ChangeOfWeight.T.BlockCharpolyBaseChange.charpoly_ite_toBlocks_map, ← hb]
  unfold blkAt
  rw [Matrix.charpoly_map]
end

theorem rootOf_of (hRA : FramedDeformation.GlobalPatchedRing.PatchedRingGeneration) : _root_.ChangeOfWeight.WeightDescent₂.T.RootOf := by
  intro L _ _ n₀ mC l _ ι E I r b e hc hStd hSm
  letI := I.rk
  intro i hG k ξ hO
  obtain ⟨hepsG, β, hβ, hne⟩ := hG
  have hk : min k I.Ks < I.Ks + 1 := by omega
  refine ⟨β ⟨min k I.Ks, hk⟩, fun σ => ?_, fun σ σ' a a' => ?_⟩
  · obtain ⟨P, τ, hτ, hd, hcp⟩ := hβ ⟨min k I.Ks, hk⟩ σ
    have hA : b.Z.A b.U := hRA _ _ _ _ _ _ _ _ _ b.Rw I.top.ok hStd.ok.lv.free
    have hLF : Gal I.D.L ≤ Gal I.D.F := fun g hg => I.top.LF g hg
    have hg : σ * b.g₀ i * σ⁻¹ ∈ Gal I.D.L := by rw [I.top.hL]; exact hStd.ok.hk.tr.2.2 i σ
    rw [charpoly_block_eq b hA hLF ξ _ hO.2.1 _ τ hg hτ P hd]
    exact hcp
  · obtain ⟨h0, -, h2⟩ := hne ⟨min k I.Ks, hk⟩ σ σ' a a'
    have h1 := (hne ⟨min k I.Ks, hk⟩ σ σ' a' a).2.1 1 (by
      rw [abs_one]
      have h : (0 : ℤ) ≤ 2 * ((n₀ * mC : ℕ) : ℤ) := by positivity
      push_cast at h ⊢
      linarith) (Or.inr one_ne_zero)
    refine ⟨h0, fun h => h1 ?_, h2⟩
    rw [zpow_one, ← h, mul_comm]

end ReciprocityAssembly.BlockCharpolyRoots
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
noncomputable section
namespace ReciprocityAssembly
open ChangeOfWeight
namespace StandardModuleTransport

theorem std_congr {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {Lb : LocalDataAtP O} {s : ℕ} {ϖ₁ ϖ₂ : O}
    (h : ϖ₁ = ϖ₂) (h₁ : LocalHypotheses₂ Lb s ϖ₁) (h₂ : LocalHypotheses₂ Lb s ϖ₂) (lam : Lb.Emb → Fin Lb.m → ℤ) (hlam : ∀ e, Antitone (lam e))
    {A : Type} [CommRing A] [IsLocalRing A] [Algebra O A] (I : Ideal A) (V : ProfiniteCoefficientModule A Lb.IwahoriTorusMonoid)
    (H : h₁.IsStd lam hlam I V) : h₂.IsStd lam hlam I V := by
  subst h; exact H

theorem powerSeries_C_of_algebraMap {l : ℕ} [Fact l.Prime] {E : Cf l} {h : ℕ} (P : PS E h → Prop) (o : OE E)
    (H : P (algebraMap (OE E) (PS E h) o)) : P (MvPowerSeries.C o) := ReciprocityAssembly.SpanSnocSlowGrowth.amC o ▸ H

end StandardModuleTransport
open ReciprocityAssembly.SpanSnocSlowGrowth ReciprocityAssembly.PowerSeriesQuotientIso ReciprocityAssembly.StandardModuleTransport

theorem limOf_holds (hA : ChangeOfWeight.T.GaloisInputAtBasePoint) (hP : ChangeOfWeight.T.PlainLim) : ChangeOfWeight.WeightDescent₂.T.LimOf := by
  intro l q _
  obtain ⟨nA, hnA⟩ := hA l q
  obtain ⟨nP, hnP⟩ := hP l q
  refine ⟨fun k => max (nA k) (nP k), ?_⟩
  intro L _ _ n₀ mC ι E I r b e hc hq hS hSm
  subst hq
  letI := I.rk
  intro hSl hNA hF
  obtain ⟨hdvr, hagl⟩ := hS.ok.pl.discreteValuationCondition
  have hg := hagl b.s hS.ok.lo.one
  haveI := hNA.fd
  letI := b.kA.lr
  letI := b.lO
  letI := b.aO
  have hsc : ‖(((I.x b e hc).ϖ ^ (I.x b e hc).c₁ : OE E) : Ql l)‖ < 1 := by
    have h1 := hS.ok.lo.sc
    rw [hS.eq.2.1] at h1
    exact h1
  have hsA := slow_mono b.Λ (fun k => le_max_left (nA k) (nP k)) hSl
  have hsP := slow_mono b.Λ (fun k => le_max_right (nA k) (nP k)) hSl
  have KA := hnA E L b.U b.Λ b.𝒬 b.ix (iwahoriLevelAbove l I.J) I.S (I.q + r + 1) b.O' b.LocalRingAtRank b.𝒜.𝔇 b.W I.ϖ b.s hsA hg
  have KP := hnP E L b.U b.Λ b.𝒬 b.ix (iwahoriLevelAbove l I.J) I.S (I.q + r + 1) b.O' b.LocalRingAtRank b.𝒜.𝔇 b.W I.ϖ b.s hsP hg
  constructor
  · intro Sv lam a w M u 𝒦 z f y hBW hBad hAn hu hzf hfu hG hBA
    have hq := quo (E := E) (L := L) (D := I.D) (Q := I.Q) (J := I.J) (S := I.S) (Λp := I.Λ) b (I.x b e hc) hNA.fd hsc a false
    have he := hq.choose_spec.choose_spec
    have hBad' := powerSeries_C_of_algebraMap (fun t => PhiModuleTheory.O.IsBad b.LocalRingAtRank b.s b.A.R t (maximalIdeal b.A.R)
      (b.A.R ⧸ Iμ b (I.x b e hc) a false) lam.1 w M) I.ϖ hBad
    have hu' := powerSeries_C_of_algebraMap (h := I.q + r + 1) (fun t => ∃ (h : ℕ) (v : b.A.Rˣ), u = t ^ h * (v : b.A.R)) I.ϖ hu
    exact KA (b.A.R ⧸ Iμ b (I.x b e hc) a false) hq.choose hq.choose_spec.choose I.D b.cx b.Pd b.Cp b.Gl Sv lam.1 w M
      u 𝒦 z f y Ideal.Quotient.mk_surjective
      (fun o => ⟨(congrArg hq.choose_spec.choose (congrArg (Ideal.Quotient.mk _) (hS.ok.lo.alg o))).trans (he o), he o⟩)
      lam.2 hBW hBad' hAn hu' hzf hfu hG hNA.pd hBA
  · intro μ z y cj hLin hSup hcj hG hDeR
    have hq := nonempty_quotient_equiv_powerSeries (E := E) (L := L) (D := I.D) (Q := I.Q) (J := I.J) (S := I.S) (Λp := I.Λ) b (I.x b e hc) hNA.fd hsc μ.2.1 μ.2.2
    have hst := std_congr hNA.hϖ b.hL hg.loc μ.1.1 μ.1.2 (Iμ b (I.x b e hc) μ.2.1 μ.2.2) (b.Vμ μ) (hNA.std μ)
    have hL' : ∀ o : OE E, z (b.𝒜.𝔇.alg l (MvPowerSeries.C o)) = (o : Ql l) :=
      fun o => powerSeries_C_of_algebraMap (fun t => z (b.𝒜.𝔇.alg l t) = (o : Ql l)) o (hLin o)
    exact KP hg.loc (Iμ b (I.x b e hc) μ.2.1 μ.2.2) μ.1.1 μ.1.2 (b.Vμ μ) b.𝒜.𝒦₀ z hq.choose I.D b.cx b.Pd b.Cp b.Gl
      cj y hS.ok.lo.alg hq.choose_spec hst b.𝒜.anchor₀ (hF μ).2.2 hL' hSup hNA.pd hcj hG hDeR

end ReciprocityAssembly

end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open ChangeOfWeight

set_option linter.unusedVariables false
noncomputable section
namespace ReciprocityAssembly.NormRankBound
variable {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}

theorem norm_prime_eq_inv₉ (l : ℕ) [Fact l.Prime] : ‖((l : ℕ) : Ql l)‖ = (l : ℝ)⁻¹ := by
  have e : ((l : ℕ) : Ql l) = algebraMap ℚ_[l] (Ql l) (l : ℚ_[l]) := by simp
  rw [e, norm_algebraMap', Padic.norm_p]

theorem norm_prime_pos₂ (l : ℕ) [Fact l.Prime] : 0 < ‖((l : ℕ) : Ql l)‖ := by
  rw [norm_prime_eq_inv₉]
  exact inv_pos.2 (Nat.cast_pos.2 (Fact.out : l.Prime).pos)

theorem norm_prime_lt_one₄ (l : ℕ) [Fact l.Prime] : ‖((l : ℕ) : Ql l)‖ < 1 := by
  rw [norm_prime_eq_inv₉]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt)

theorem exK (l : ℕ) [Fact l.Prime] {δ₀ : ℝ} (h₀ : 0 < δ₀) : ∃ K₀ : ℕ, 0 < K₀ ∧ ‖((l : ℕ) : Ql l)‖ ^ K₀ < δ₀ := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h₀ (norm_prime_lt_one₄ l)
  exact ⟨n + 1, n.succ_pos,
    lt_of_le_of_lt (pow_le_pow_of_le_one (norm_nonneg _) (norm_prime_lt_one₄ l).le n.le_succ) hn⟩

theorem hcI (I : PatchingInputRecord L n₀ mC l ι E) : letI := I.rk; ∀ g ∈ Gal I.D.L, I.cx * g * I.cx⁻¹ ∈ Gal I.D.L := by
  intro g hg
  rw [I.top.hL] at hg ⊢
  letI := I.rk
  exact DeRhamReciprocity.F.ChainGaloisWeightsUp.conj_mem_gal_of_mem_gal_maxReal I.fd (DeRhamReciprocity.F.InductionSymmetricPowerStatements.ConjugationTraceCyclotomic.conj_mem_gal_realSubfield I.zf.1 L) hg

theorem scLt (I : PatchingInputRecord L n₀ mC l ι E) : ‖(((I.ϖ ^ (I.c + 2) : OE E)) : Ql l)‖ < 1 := by
  have h := I.top.unif.1
  have e : (((I.ϖ ^ (I.c + 2) : OE E)) : Ql l) = ((I.ϖ : OE E) : Ql l) ^ (I.c + 2) := by push_cast; rfl
  rw [e, norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) h (by omega)

theorem rk_le (m : ℕ) : m ≤ (4 * m) ^ 2 + 2 :=
  le_trans (by omega : m ≤ 4 * m) (le_trans (Nat.le_self_pow two_ne_zero _) (Nat.le_add_right _ _))

end ReciprocityAssembly.NormRankBound
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open ChangeOfWeight ChangeOfWeight.T

set_option linter.unusedVariables false
noncomputable section
namespace ReciprocityAssembly

theorem readyEx_of (hSm : WeightDescent₂.T.SmallEx) (hP : PreEx) (hS : WeightStepsThroughBasePlaces) (hB : BaseEx) (hA : NeedAOf) (hH : NeedHOf) (hG : NeedGOf)
    (hE : NeedEOf) : ReadyEx := by
  intro n₀ mC l _ δ₁ δ₀ h₁ h₀
  by_cases hm : 0 < n₀ * mC
  swap
  · exact ⟨1, one_pos, fun L _ _ ι E I _ _ _ => absurd (lt_trans Nat.zero_lt_one I.one_lt) hm⟩
  obtain ⟨εS, hεS, hS'⟩ := hSm l (n₀ * mC) δ₁ δ₀ hm h₁ h₀
  obtain ⟨εA, hεA, hA'⟩ := hA n₀ mC l δ₁ δ₀ h₁ h₀
  obtain ⟨εH, hεH, hH'⟩ := hH n₀ mC l δ₁ δ₀ h₁ h₀
  obtain ⟨εG, hεG, hG'⟩ := hG n₀ mC l δ₁ δ₀ h₁ h₀
  obtain ⟨εE, hεE, hE'⟩ := hE n₀ mC l δ₁ δ₀ h₁ h₀
  obtain ⟨K₀, hK₀, hKδ⟩ := NormRankBound.exK l h₀
  refine ⟨min (min (min εA εH) (min εG εE)) (min εS (‖((l : ℕ) : Ql l)‖ ^ K₀)),
    lt_min (lt_min (lt_min hεA hεH) (lt_min hεG hεE)) (lt_min hεS (pow_pos (NormRankBound.norm_prime_pos₂ l) _)), ?_⟩
  intro L _ _ ι E I hδ₁ hδ₀ hε
  letI := I.rk
  have e0 : I.ε₀ ≤ min (min εA εH) (min εG εE) := hε.trans (min_le_left _ _)
  have e1 : I.ε₀ ≤ min εS (‖((l : ℕ) : Ql l)‖ ^ K₀) := hε.trans (min_le_right _ _)
  have eA : I.ε₀ ≤ εA := e0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have eH : I.ε₀ ≤ εH := e0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have eG : I.ε₀ ≤ εG := e0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have eE : I.ε₀ ≤ εE := e0.trans ((min_le_right _ _).trans (min_le_right _ _))
  have eS : I.ε₀ ≤ εS := e1.trans (min_le_left _ _)
  have eK : I.ε₀ ≤ ‖((l : ℕ) : Ql l)‖ ^ K₀ := e1.trans (min_le_right _ _)
  have hsm : WeightDescent₂.Small I := by
    have h := hS' I.ε₀ I.ε₀pos eS
    rw [← hδ₁, ← hδ₀] at h
    exact h
  obtain ⟨nA, hnA⟩ := hA' L ι E I hδ₁ hδ₀ eA
  obtain ⟨nH, hnH⟩ := hH' L ι E I hδ₁ hδ₀ eH
  obtain ⟨nG, hnG⟩ := hG' L ι E I hδ₁ hδ₀ eG
  obtain ⟨nE, hnE⟩ := hE' L ι E I hδ₁ hδ₀ eE
  obtain ⟨cP, L₁, gd, gs, hpre⟩ := hP L n₀ mC l ι E I
  obtain ⟨e, j₀, hram, hind, hT⟩ := hS L n₀ mC l ι E I
  have hfix : ∀ g ∈ ({gd, gs} : Set G), (∀ σ : G, σ * g * σ⁻¹ ∈ Gal L ⊓ Gal I.K0) ∧
      ∀ k, 0 < k → k ≤ n₀ * mC → ‖((l : ℕ) : Ql l)‖ ^ (cP + 1) < ‖AutomorphyLiftingStatement.eps l g ^ (2 * k) - 1‖ := fun g hg =>
    ⟨(hpre.fix g hg).1, fun k hk hk' => (hpre.fix g hg).2 k hk (hk'.trans (NormRankBound.rk_le _))⟩
  have hKδ' : ‖((l : ℕ) : Ql l)‖ ^ K₀ < I.δ₀ := by rw [hδ₀]; exact hKδ
  have hε1 : I.ε₀ < 1 := lt_of_le_of_lt eK (pow_lt_one₀ (norm_nonneg _) (NormRankBound.norm_prime_lt_one₄ l) (by omega))
  obtain ⟨b, hok, hslow, hs, hsc, hcx, hε₀, hcP, hL₁, hj, hgd, hgs, -⟩ :=
    hB L n₀ mC l ι E I 2 (I.c + 4 + e) (I.ϖ ^ (I.c + 2))
      (fun k => max (max (nA k) (nH k)) (max (nG k) (nE k))) j₀ K₀ cP L₁ gd gs (by omega)
      (NormRankBound.scLt I) hind hK₀ hε1 eK hKδ' hpre.c₀ hpre.psi hfix
  have hpre' : I.Pre b.cP b.L₁ gd gs := by rw [hcP, hL₁]; exact hpre
  have hstd : I.Std b e := ⟨hok, le_rfl, hram, ⟨hs.ge, hsc, hcx, hε₀⟩, ⟨gd, gs, hpre', hgd, hgs⟩⟩
  obtain ⟨T, hT'⟩ := hT 2 b hstd hj
  have hc : ∀ g ∈ Gal I.D.L, b.cx * g * b.cx⁻¹ ∈ Gal I.D.L := by
    rw [hcx]; exact NormRankBound.hcI I
  have sA := hnA 2 b e hc hstd (Classicality.T.SlowGrowthMonotone.slow_mono (fun k => (le_max_left _ _).trans (le_max_left _ _)) hslow)
  have sH := hnH 2 b e hc hstd (Classicality.T.SlowGrowthMonotone.slow_mono (fun k => (le_max_right _ _).trans (le_max_left _ _)) hslow)
  have sG := hnG 2 b e hc hstd (Classicality.T.SlowGrowthMonotone.slow_mono (fun k => (le_max_left _ _).trans (le_max_right _ _)) hslow)
  have sE := hnE 2 b e hc hstd (Classicality.T.SlowGrowthMonotone.slow_mono (fun k => (le_max_right _ _).trans (le_max_right _ _)) hslow)
  exact ⟨⟨2, b, e, hc, T⟩, hstd, hsm, ⟨sA, sH, sG sA sH⟩, hT', sE sA sH⟩

theorem readyExOf_holds : ChangeOfWeight.T.ReadyExOf := readyEx_of

end ReciprocityAssembly

end
end
