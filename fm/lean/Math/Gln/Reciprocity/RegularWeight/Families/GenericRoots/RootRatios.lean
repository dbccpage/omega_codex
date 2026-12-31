import Gln.Reciprocity.RegularWeight.LocalFields.Units.PrincipalUnits
import Gln.Reciprocity.RegularWeight.Families.WeightChange.StepData
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.NonvanishingNearDiagonal
import Gln.Reciprocity.RegularWeight.Families.Patching.HeckeSubringExtension
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.PointGluing
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.CMFieldStatements
section

open Polynomial Finset

namespace ReciprocityAssembly
namespace MonicNoRootRatio
open FramedDeformation.NormProductLowerBound

variable {K : Type*} [NormedField K]

theorem natDeg_prod (m : ℕ) (lam : Fin m → K) : (∏ a, (X - C (lam a))).natDegree = m := by
  have e : (∏ a, (X - C (lam a)) : K[X]) = ((univ.val.map lam).map fun x => X - C x).prod := by
    rw [Multiset.map_map]; rfl
  rw [e, natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map]
  simp

theorem noRatio {ι : Type*} [Fintype ι] (m : ℕ) (lam : ι → Fin m → K) (e : K)
    (h : ∀ c a a', lam c a * e ≠ lam c a') :
    ∃ ε > 0, ∀ c (p : K[X]), p.Monic → p.natDegree = m →
      (∀ i, ‖p.coeff i - (∏ a, (X - C (lam c a))).coeff i‖ ≤ ε) →
      ∀ α β, p.IsRoot α → p.IsRoot β → α * e ≠ β := by
  obtain ⟨μ, hμ, hμle⟩ := exists_pos_lowerBound_of_finite (fun t : ι × Fin m × Fin m => ‖lam t.1 t.2.1 * e - lam t.1 t.2.2‖)
    (fun t => norm_pos_iff.2 (sub_ne_zero.2 (h _ _ _)))
  have hC : ∀ c, ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ‖(∏ a, (X - C (lam c a)) : K[X]).coeff i‖ ≤ B := fun c => coeffBd _
  choose Cc hCc0 hCc using hC
  set C₀ : ℝ := ∑ c, Cc c with hC₀
  have hC₀le : ∀ c, Cc c ≤ C₀ := fun c =>
    single_le_sum (f := Cc) (fun c _ => hCc0 c) (mem_univ c)
  have hC₀0 : 0 ≤ C₀ := sum_nonneg fun c _ => hCc0 c
  set T : ℝ := C₀ + 2 with hT
  have hT1 : 1 ≤ T := by linarith
  set d : ℝ := μ / (‖e‖ + 1) with hd
  have he1 : 0 < ‖e‖ + 1 := by positivity
  have hdpos : 0 < d := div_pos hμ he1
  have hK : 0 < 2 * (((m + 1 : ℕ) : ℝ) * T ^ (m + 1)) := by positivity
  set ε : ℝ := min 1 (d ^ m / (2 * (((m + 1 : ℕ) : ℝ) * T ^ (m + 1)))) with hε
  have hεpos : 0 < ε := lt_min one_pos (div_pos (pow_pos hdpos m) hK)
  refine ⟨ε, hεpos, fun c p hp hdeg hcl α β hα hβ heq => ?_⟩
  set p₀ : K[X] := ∏ a, (X - C (lam c a)) with hp₀
  have hd₀ : p₀.natDegree = m := natDeg_prod m (lam c)
  have hp0 : p ≠ 0 := hp.ne_zero
  have hcp : ∀ i, ‖p.coeff i‖ ≤ C₀ + 1 := fun i => by
    have := norm_sub_norm_le (p.coeff i) (p₀.coeff i)
    have := hcl i; have := hCc c i; have := hC₀le c; have : ε ≤ 1 := min_le_left _ _; linarith
  have hxT : ∀ x, p.IsRoot x → ‖x‖ ≤ T := fun x hx => by
    have h1 := IsRoot.norm_lt_cauchyBound hp0 hx
    have h2 := cauchyLe p hp (C₀ + 1) (by linarith) hcp
    have h3 : ‖x‖ < (cauchyBound p : ℝ) := by
      have := NNReal.coe_lt_coe.2 h1; rwa [coe_nnnorm] at this
    linarith
  have key : ∀ z : K, ‖z‖ ≤ T → ‖p.eval z - p₀.eval z‖ < d ^ m := by
    intro z hz
    have e1 := evalDiff p p₀ (m + 1) (by omega) (by omega) ε hcl z
    have e2 := sumLe (m + 1) ε ‖z‖ T hεpos.le (norm_nonneg z) hz hT1
    have e4 : ε ≤ d ^ m / (2 * (((m + 1 : ℕ) : ℝ) * T ^ (m + 1))) := min_le_right _ _
    rw [le_div_iff₀ hK] at e4
    have e5 : (((m + 1 : ℕ) : ℝ)) * (ε * T ^ (m + 1)) = ε * (2 * (((m + 1 : ℕ) : ℝ) * T ^ (m + 1))) / 2 := by
      ring
    have := pow_pos hdpos m
    linarith
  have near : ∀ x, p.IsRoot x → ∃ a, ‖x - lam c a‖ < d := by
    intro x hx
    by_contra hne
    simp only [not_exists, not_lt] at hne
    have h1 := finProd x (lam c) d hdpos.le hne
    have h2 := key x (hxT x hx)
    rw [hx.eq_zero, zero_sub, norm_neg, hp₀, eval_prod] at h2
    simp only [eval_sub, eval_X, eval_C] at h2
    linarith
  obtain ⟨a, ha⟩ := near α hα
  obtain ⟨a', ha'⟩ := near β hβ
  have hm := hμle (c, a, a')
  have e6 : lam c a * e - lam c a' = (lam c a - α) * e + (β - lam c a') := by rw [← heq]; ring
  have e7 : ‖lam c a * e - lam c a'‖ ≤ ‖lam c a - α‖ * ‖e‖ + ‖β - lam c a'‖ := by
    rw [e6, ← norm_mul]; exact norm_add_le _ _
  have e8 : ‖lam c a - α‖ * ‖e‖ ≤ d * ‖e‖ := by
    rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_right ha.le (norm_nonneg _)
  have e9 : d * (‖e‖ + 1) = μ := by rw [hd]; field_simp
  simp only at hm
  nlinarith

end MonicNoRootRatio
end ReciprocityAssembly
end
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps ChangeOfWeight.WeightDescent₂

set_option linter.unusedVariables false
noncomputable section
namespace ReciprocityAssembly
namespace TopCoefficientConjugate

theorem coeff_top {K : Type*} [Field K] (m : ℕ) (p p₀ : Polynomial K) (hp : p.Monic) (hp₀ : p₀.Monic)
    (hd : p.natDegree = m) (hd₀ : p₀.natDegree = m) (j : ℕ) (hj : m ≤ j) : p.coeff j = p₀.coeff j := by
  rcases hj.lt_or_eq with h | h
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  · subst h
    have e1 := hp.coeff_natDegree
    have e2 := hp₀.coeff_natDegree
    rw [hd] at e1; rw [hd₀] at e2; rw [e1, e2]

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp)

theorem charpoly_conj_eq_map_block {iw : Prop} {R' : AutomorphyLiftingStatement.Rep Rank.r (Ol l)} {rad : ℝ → ℝ} {K0 : Fld} (hk : b.HeckeIdealLaws iw R' rad K0)
    (hA : b.Z.A b.U) (hLF : Gal D.L ≤ Gal D.F) (hLL : ∀ g ∈ Gal L, g ∈ Gal D.L) (hden : ∀ n, b.GaloisSubsetSequence n ⊆ Gal D.L)
    (i : b.𝒜.Ig) (c : Fin b.𝒜.dL) (τ : G) (hτ : τ ∈ Gal L) (ψ : Pt b.Z.R) :
    (blkAt b (ψ : b.Z.R.R →+* Ql l) (τ * (b.σk c * b.g₀ i * (b.σk c)⁻¹) * τ⁻¹)).charpoly =
      ((b.Z.r (b.𝒜.γg i c)).toBlocks₁₁.charpoly).map (ψ : b.Z.R.R →+* Ql l) := by
  have hg' : b.σk c * b.g₀ i * (b.σk c)⁻¹ ∈ Gal L := hk.tr.2.2 i (b.σk c)
  have hγ : IsSequenceInSubgroup (Gal D.L) (b.𝒜.γg i c) := fun n => hden n (b.𝒜.γg_mem i c n)
  have hgγ : ∀ n, (b.σk c * b.g₀ i * (b.σk c)⁻¹)⁻¹ * b.𝒜.γg i c n ∈ Gal (b.Fn n) := by
    intro n
    obtain ⟨h', hh', he⟩ := (hk.gam i c n).1
    rw [he]
    have e : (b.σk c * b.g₀ i * (b.σk c)⁻¹)⁻¹ * (b.σk c * (b.g₀ i * h') * (b.σk c)⁻¹) =
        b.σk c * h' * (b.σk c)⁻¹ := by group
    rw [e]
    exact (hk.fn n).2.1.2 (b.σk c) (AutomorphyLiftingStatement.Gal_bot _) h' hh'
  exact NormFunctor.BlockCharpolyConjugation.charpoly_at hA hLF b.Fn hk.lv τ _ _ (hLL τ hτ) (hLL _ hg') hγ hgγ ψ

end
end TopCoefficientConjugate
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
namespace ReciprocityAssembly
namespace RootRatioGenericity

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp)

theorem galoisInputNearBasePoint_core (i : b.𝒜.Ig) (hG : GaloisInputAtPoint b x)
    (hgen : ∀ k, 0 < k → k ≤ (4 * Rank.r) ^ 2 + 2 → ‖(l : Ql l)‖ ^ (b.cP + 1) < ‖AutomorphyLiftingStatement.eps l (b.g₀ i) ^ (2 * k) - 1‖)
    (hA' : ∀ c (ψ : Pt b.Z.R), (blkAt b (ψ : b.Z.R.R →+* Ql l) (b.σk c * b.g₀ i * (b.σk c)⁻¹)).charpoly =
      ((b.Z.r (b.𝒜.γg i c)).toBlocks₁₁.charpoly).map (ψ : b.Z.R.R →+* Ql l))
    (hB' : ∀ σ : G, ∃ c, ∀ ψ : Pt b.Z.R, (blkAt b (ψ : b.Z.R.R →+* Ql l) (σ * b.g₀ i * σ⁻¹)).charpoly =
      ((b.Z.r (b.𝒜.γg i c)).toBlocks₁₁.charpoly).map (ψ : b.Z.R.R →+* Ql l))
    (hroot : ConjugateRootsAgree b x i)
    (hη : ∀ k ξ, Over b x k ξ → ∀ j a, ‖((ξ (b.Z.η j a) : OE E) : Ql l)‖ ≤ x.ε₀)
    (hε₀ : 0 < x.ε₀) : GaloisInputNearBasePoint b x := by
  intro k ξ hov
  have h : ∃ β : G → Fin Rank.r → Ql l, _ := hroot k ξ hov
  obtain ⟨β, hβ⟩ := h
  have hβf := hβ.1
  have hβn := hβ.2
  have hh : ∀ (c : Fin b.𝒜.dL) (a a' : Fin Rank.r), β (b.σk c) a * AutomorphyLiftingStatement.eps l (b.g₀ i) ≠ β (b.σk c) a' :=
    fun c a a' => (hβn (b.σk c) (b.σk c) a a').2.1
  have hN := ReciprocityAssembly.MonicNoRootRatio.noRatio (K := Ql l) (ι := Fin b.𝒜.dL) Rank.r (fun c => β (b.σk c))
    (AutomorphyLiftingStatement.eps l (b.g₀ i)) hh
  refine Exists.elim hN (fun ε₁ hε => ?_)
  have hε₁ : 0 < ε₁ := hε.1
  have hε₁' := hε.2
  refine ⟨min ε₁ x.ε₀, lt_min hε₁ hε₀, fun ψ z hz hnull hcf hη' hlim hut => ?_⟩
  refine hG ψ z i hz hnull hgen ?_ (fun γ hγ e he => (hcf γ hγ e he).1) (fun j a => ⟨(hη' j a).1, ?_⟩) hlim hut
  · intro σ α α' hα hα'
    obtain ⟨c, hc⟩ := hB' σ
    have hp := hc ψ
    have hp₀ : (∏ j, (Polynomial.X - Polynomial.C (β (b.σk c) j))) =
        ((b.Z.r (b.𝒜.γg i c)).toBlocks₁₁.charpoly).map (OPt.pt ξ : b.Z.R.R →+* Ql l) :=
      (hβf (b.σk c)).symm.trans (hA' c (OPt.pt ξ))
    refine hε₁' c _ (Matrix.charpoly_monic _) (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]) ?_ α α' hα hα'
    intro j
    by_cases hj : j < Rank.r
    · rw [hp, hp₀, Polynomial.coeff_map, Polynomial.coeff_map]
      exact ((hcf (b.𝒜.γg i c) (b.𝒜.γg_mem i c) j hj).2).trans (min_le_left _ _)
    · rw [TopCoefficientConjugate.coeff_top Rank.r _ _ (Matrix.charpoly_monic _)
        (Polynomial.monic_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C _)
        (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]) (MonicNoRootRatio.natDeg_prod _ _) j (by omega)]
      rw [sub_self, norm_zero]
      exact hε₁.le
  · have h1 := (hη' j a).2
    have h2 := hη k ξ hov j a
    have e : ψ (b.Z.η j a) = (ψ (b.Z.η j a) - ((ξ (b.Z.η j a) : OE E) : Ql l)) + ((ξ (b.Z.η j a) : OE E) : Ql l) := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1.trans (min_le_right _ _)) h2)

end
end RootRatioGenericity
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
namespace ReciprocityAssembly
namespace GaloisInputOfGeneric

theorem norm_coe_integer_le_one₆ {l : ℕ} [Fact l.Prime] {E : Cf l} (x : OE E) : ‖(x : Ql l)‖ ≤ 1 :=
  NormFunctor.ConjugationIntegrality.norm_coe_integers_le_one₅ x

theorem ginOf : ChangeOfWeight.WeightDescent₂.T.GaloisInputNearBaseOfGeneric := by
  intro L _ _ n₀ mC l _ ι E I r b e hc hS hSm
  let _ := I.rk
  intro hN hG hR
  refine Exists.elim hS.pre (fun gd h1 => Exists.elim h1 (fun gs h2 => Exists.elim h2.2.1 (fun i hi => ?_)))
  have hpre := h2.1
  have hgd : I.IsGenericForStepPoints (b.g₀ i) := hi ▸ hpre.hd
  have hk := hS.ok.hk
  have hA : b.Z.A b.U := FramedDeformation.GlobalPatchedRing.patchedRingGeneration_holds _ _ _ _ _ _ _ _ _ b.Rw I.top.ok hS.ok.lv.free
  have hLF : Gal I.D.L ≤ Gal I.D.F := fun g hg => I.top.LF g hg
  have hLL : ∀ g ∈ Gal L, g ∈ Gal I.D.L := fun g hg => by rw [I.top.hL]; exact hg
  have hden : ∀ n, b.GaloisSubsetSequence n ⊆ Gal I.D.L := hS.ok.ga.den.1
  refine RootRatioGenericity.galoisInputNearBasePoint_core b (I.x b e hc) i hG ?_ ?_ ?_ (hR i hgd) ?_ ?_
  · intro k hk1 hk2
    rw [hi]
    exact (hpre.fix gd (by simp)).2 k hk1 hk2
  · intro c ψ
    have h3 := TopCoefficientConjugate.charpoly_conj_eq_map_block b hk hA hLF hLL hden i c 1 (Subgroup.one_mem _) ψ
    have e3 : (1 : G) * (b.σk c * b.g₀ i * (b.σk c)⁻¹) * 1⁻¹ = b.σk c * b.g₀ i * (b.σk c)⁻¹ := by group
    rw [e3] at h3
    exact h3
  · intro σ
    refine Exists.elim (hk.tr.1 σ).exists (fun c hc' => ⟨c, fun ψ => ?_⟩)
    have h3 := TopCoefficientConjugate.charpoly_conj_eq_map_block b hk hA hLF hLL hden i c _ hc' ψ
    have e3 : σ * (b.σk c)⁻¹ * (b.σk c * b.g₀ i * (b.σk c)⁻¹) * (σ * (b.σk c)⁻¹)⁻¹ = σ * b.g₀ i * σ⁻¹ := by group
    rw [e3] at h3
    exact h3
  · intro k ξ hov j a
    have hcmN : (I.x b e hc).cm ≤ (I.x b e hc).N := by
      show I.c - (I.Ks - 1 + 2) * I.b ≤ I.N
      have := I.top.cN
      omega
    have hmem := hN.close _ ξ hcmN hov.2.2 (b.Z.η j a)
    rw [hS.ok.ga.xs.2.2.1 j a, sub_zero] at hmem
    change ξ (b.Z.η j a) ∈ Ideal.span {algebraMap (OE E) (OE E) I.ϖ ^ (I.c - (I.Ks - 1 + 2) * I.b)} at hmem
    rw [Ideal.mem_span_singleton', Algebra.algebraMap_self, RingHom.id_apply] at hmem
    refine Exists.elim hmem (fun t ht => ?_)
    rw [← ht]
    have hϖ := norm_coe_integer_le_one₆ I.ϖ
    have hball := I.ball
    have e4 : (((t * I.ϖ ^ (I.c - (I.Ks - 1 + 2) * I.b) : OE E)) : Ql l) =
        (t : Ql l) * ((I.ϖ : OE E) : Ql l) ^ (I.c - (I.Ks - 1 + 2) * I.b) := by push_cast; ring
    show _ ≤ I.ε₀
    rw [e4, norm_mul, norm_pow]
    have h5 : ‖((I.ϖ : OE E) : Ql l)‖ ^ (I.c - (I.Ks - 1 + 2) * I.b) ≤
        ‖((I.ϖ : OE E) : Ql l)‖ ^ (I.c - (I.Ks + 3) * I.b) :=
      pow_le_pow_of_le_one (norm_nonneg _) hϖ (by
        have : (I.Ks - 1 + 2) * I.b ≤ (I.Ks + 3) * I.b := Nat.mul_le_mul_right _ (by omega)
        omega)
    have h6 := norm_coe_integer_le_one₆ t
    have h7 : 0 ≤ ‖((I.ϖ : OE E) : Ql l)‖ ^ (I.c - (I.Ks - 1 + 2) * I.b) := by positivity
    calc ‖(t : Ql l)‖ * ‖((I.ϖ : OE E) : Ql l)‖ ^ (I.c - (I.Ks - 1 + 2) * I.b)
        ≤ 1 * ‖((I.ϖ : OE E) : Ql l)‖ ^ (I.c - (I.Ks - 1 + 2) * I.b) := mul_le_mul_of_nonneg_right h6 h7
      _ ≤ I.ε₀ := by rw [one_mul]; exact h5.trans (hball.trans (min_le_left _ _))
  · show 0 < I.ε₀
    rw [← hS.eq.2.2.2]
    exact hk.eps0.1

end GaloisInputOfGeneric
end ReciprocityAssembly
end
end
section

namespace ReciprocityAssembly

theorem ginOf_holds : ChangeOfWeight.WeightDescent₂.T.GaloisInputNearBaseOfGeneric := ReciprocityAssembly.GaloisInputOfGeneric.ginOf

end ReciprocityAssembly

end
