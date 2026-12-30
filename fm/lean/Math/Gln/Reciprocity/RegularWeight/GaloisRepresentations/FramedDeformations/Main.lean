import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.SelmerCoordinates
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.UltralimitOfQuotients
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.TangentSpaces
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.PointGluing
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.LieAlgebraBasis
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.SquareZeroExtension
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.Equations
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.Representability
import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.SaturatedIdeal
import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.TangentSpace
import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.PointHeight
import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.Dilation
import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.Representability
import Gln.Reciprocity.RegularWeight.GaloisCohomology.PoitouTate.Main
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation.FramedLiftTruncation
open FramedDeformation.GlobalPatchedRing FramedDeformation.FramingLevelStatements
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {B : CompleteNoetherianLocalAlgebra E} {j : Pt B} {K m q k : ℕ}

abbrev MaximalIdealPowQuotient (B : CompleteNoetherianLocalAlgebra E) (K : ℕ) (hK : K ≠ 0) : CompleteNoetherianLocalAlgebra E := LocalLiftingRing.A.quotientCompleteLocal B (maximalIdeal B.R ^ K) (Ideal.pow_le_self hK)

section
variable {A C : Type} (f : A → C)
theorem toBlocks11_map₃ (M : BlockMatrix₃ m A) : (M.map f).toBlocks₁₁ = M.toBlocks₁₁.map f := rfl
theorem toBlocks12_map₂ (M : BlockMatrix₃ m A) : (M.map f).toBlocks₁₂ = M.toBlocks₁₂.map f := rfl
theorem toBlocks21_map₂ (M : BlockMatrix₃ m A) : (M.map f).toBlocks₂₁ = M.toBlocks₂₁.map f := rfl
theorem toBlocks22_map₄ (M : BlockMatrix₃ m A) : (M.map f).toBlocks₂₂ = M.toBlocks₂₂.map f := rfl
end

theorem gdM_blk11 {M : BlockMatrix₃ m (Trc E' (K + 1))} (h : GdM E M) : GdM E M.toBlocks₁₁ := fun _ _ => h _ _
theorem gdM_tr {M : BlockMatrix₃ m (Trc E' (K + 1))} (h : GdM E M) : GdM E Mᵀ := fun _ _ => h _ _

theorem splitSymmetricForm_map_th (H : IntegralPointHypotheses B j E') : GdM E (SplitSymmetricForm m (Trc E' (K + 1))) ∧
    (SplitSymmetricForm m (Trc E' (K + 1))).map (th j K) = SplitSymmetricForm m (B.R ⧸ maximalIdeal B.R ^ K) := by
  refine ⟨fun a b => ?_, ?_⟩
  · rcases a with a | a <;> rcases b with b | b <;>
      simp only [SplitSymmetricForm, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply] <;>
      first
      | exact hasRepNearIntegers_zero
      | (split_ifs
         · exact hasRepNearIntegers_one
         · exact hasRepNearIntegers_zero)
  · ext (a | a) (b | b) <;> simp [SplitSymmetricForm, Matrix.one_apply, apply_ite (th j K), th_one H, th_zero H]

theorem zero_th (H : IntegralPointHypotheses B j E') {ι κ : Type} : (0 : Matrix ι κ (Trc E' (K + 1))).map (th j K) = 0 := by
  ext; simp [th_zero H]

theorem hasRepNearIntegers_of_near {ε : ℝ} (hε : ε < 1) {t : Trc E' (K + 1)} {w : OE E} (h : HasRepresentativeNear ε t (w : Ql l)) : Gd E t := by
  obtain ⟨o, ho, h⟩ := h
  exact ⟨o, ho, w, lt_of_le_of_lt h hε⟩

theorem ent_red (H : IntegralPointHypotheses B j E') {ε : ℝ} (hε : ε < 1) {t : Trc E' (K + 1)} {w : OE E}
    (h : HasRepresentativeNear ε t (w : Ql l)) :
    th j K t - algebraMap (OE E) (B.R ⧸ maximalIdeal B.R ^ K) w ∈
      (maximalIdeal B.R).map (Ideal.Quotient.mk _) := by
  obtain ⟨o, ho, h⟩ := h
  obtain ⟨b, hb⟩ := H.surj o ⟨w, lt_of_le_of_lt h hε⟩
  rw [th_eq H ho hb]
  have hm : b - algebraMap (OE E) B.R w ∈ maximalIdeal B.R := mem_max_of H.fd (j := j) (by
    rw [map_sub, AlgHom.commutes, hb]
    exact lt_of_le_of_lt h hε)
  exact Ideal.mem_map_of_mem (Ideal.Quotient.mk _) hm

theorem eta_max (H : IntegralPointHypotheses B j E') {t : Trc E' (K + 1)} {w : Ql l} (hw : ‖w‖ < 1)
    (h : HasRepresentativeNear 0 t w) : ∃ c, j c = w ∧ th j K t = Ideal.Quotient.mk _ c ∧
      th j K t ∈ (maximalIdeal B.R).map (Ideal.Quotient.mk (maximalIdeal B.R ^ K)) := by
  obtain ⟨o, ho, h⟩ := h
  have e : (o : Ql l) = w := by
    have := norm_le_zero_iff.1 h
    exact sub_eq_zero.1 this
  obtain ⟨c, hc⟩ := H.surj o ⟨0, by rw [e]; simpa using hw⟩
  refine ⟨c, hc.trans e, th_eq H ho hc, ?_⟩
  rw [th_eq H ho hc]
  exact Ideal.mem_map_of_mem _ (mem_max_of H.fd (j := j) (by rw [hc, e]; exact hw))

end FramedDeformation.FramedLiftTruncation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation.FramedLiftTruncation
open FramedDeformation.GlobalPatchedRing FramedDeformation.FramingLevelStatements
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {B : CompleteNoetherianLocalAlgebra E} {j : Pt B} {K m q k : ℕ}

theorem good_eta {t : Trc E' (K + 1)} {w : Ql l} (hw : ‖w‖ < 1) (h : HasRepresentativeNear 0 t w) : Gd E t := by
  obtain ⟨o, ho, h⟩ := h
  refine ⟨o, ho, 0, ?_⟩
  have e : (o : Ql l) = w := sub_eq_zero.1 (norm_le_zero_iff.1 h)
  simpa [e] using hw

theorem isFramedLift_quotient_pow (H : IntegralPointHypotheses B j E') (hK : K ≠ 0) {D : GlobalLiftingData l E m} {ex : Fin k → ℕ} {Qn : TaylorWilesPrimes q} {ε : ℝ}
    (hε : ε < 1) (hE : E ≤ E') {rn : G → BlockMatrix₃ m (Trc E' (K + 1))} {η'' : Fin q → Fin k → Trc E' (K + 1)}
    {η : Fin q → Fin k → Ql l} (hη : ∀ i b, ‖η i b‖ < 1) (hη' : ∀ i b, HasRepresentativeNear 0 (η'' i b) (η i b))
    (hgh : IsBlockInducedHom D.pol D.L (Gal D.F) (fun g => Ideal.Quotient.mk _ ⟨D.a g, hE (D.a g).2.1, (D.a g).2.2⟩) rn)
    (hsm : Sm (Gal D.F) rn) (hun : UnrO D.F D.T Qn.P rn) (htw : TaylorWilesRelation D.pol ex Qn rn η'')
    (hapx : ∀ g ∈ Gal D.F, ∀ i i', HasRepresentativeNear ε (rn g i i') (D.R' g i i'))
    (hmem : ∀ i, Qn.φ i ∈ Gal D.F ∧ Qn.τ i ∈ Gal D.F) :
    IsFramedLift D ex Qn (MaximalIdealPowQuotient B K hK) (fun g => (rn g).map (th j K)) (fun _ => 1) (fun i b => th j K (η'' i b)) := by
  have hg : ∀ g ∈ Gal D.F, GdM E (rn g) := fun g hg a b => hasRepNearIntegers_of_near hε (hapx g hg a b)
  refine ⟨⟨⟨fun g hg' g' hg'' => ?_, ?_, fun g hg' hL => ?_, fun g hg' hL => ?_, fun hp g hg' => ?_⟩,
    fun K' => ?_, fun g hg' i i' => ?_⟩, fun P hP ho hQ g hgP => ?_, fun v => ?_, fun i b => ?_, fun i => ?_⟩
  · show (rn (g * g')).map (th j K) = (rn g).map (th j K) * (rn g').map (th j K)
    rw [hgh.hom g hg' g' hg'']
    exact (gdM_mul H (hg g hg') (hg g' hg'')).2
  · show (rn 1).map (th j K) = 1
    rw [hgh.one]
    exact (gdM_one H).2
  · obtain ⟨h1, h2⟩ := hgh.ev g hg' hL
    exact ⟨by show ((rn g).map (th j K)).toBlocks₁₂ = 0; rw [toBlocks12_map₂, h1, zero_th H],
      by show ((rn g).map (th j K)).toBlocks₂₁ = 0; rw [toBlocks21_map₂, h2, zero_th H]⟩
  · obtain ⟨h1, h2⟩ := hgh.od g hg' hL
    exact ⟨by show ((rn g).map (th j K)).toBlocks₁₁ = 0; rw [toBlocks11_map₃, h1, zero_th H],
      by show ((rn g).map (th j K)).toBlocks₂₂ = 0; rw [toBlocks22_map₄, h2, zero_th H]⟩
  · show (rn g).map (th j K) * SplitSymmetricForm m (B.R ⧸ maximalIdeal B.R ^ K) * ((rn g).map (th j K))ᵀ =
      algebraMap (OE E) (B.R ⧸ maximalIdeal B.R ^ K) (D.a g) • SplitSymmetricForm m (B.R ⧸ maximalIdeal B.R ^ K)
    have hJ := splitSymmetricForm_map_th (m := m) (E := E) (K := K) H
    have m1 := gdM_mul H (hg g hg') hJ.1
    have m2 := gdM_mul H m1.1 (gdM_tr (hg g hg'))
    have ha := good_alg' (E' := E') (K := K) (D.a g) ⟨D.a g, hE (D.a g).2.1, (D.a g).2.2⟩ rfl
    rw [← hJ.2, ← Matrix.transpose_map, ← m1.2, ← m2.2, hgh.orth hp g hg', (gdM_smul H ha hJ.1).2, th_alg' H (D.a g) _ rfl]
  · obtain ⟨N, hN, h⟩ := hsm
    refine ⟨N, hN, fun g hg' hgN i i' => ?_⟩
    have e : (rn g).map (th j K) = 1 := by rw [h g hg' hgN, (gdM_one H).2]
    convert zero_mem (maximalIdeal (MaximalIdealPowQuotient B K hK).R ^ K')
    exact sub_eq_zero.2 (congrFun (congrFun e i) i')
  · rw [LocalLiftingRing.A.quot_max]
    exact ent_red H hε (hapx g hg' i i')
  · show (rn g).map (th j K) = 1
    rw [hun P hP ho hQ g hgP, (gdM_one H).2]
  · refine ⟨⟨?_, ?_, fun _ => by simp⟩, fun i i' => by simp⟩
    · ext a b; simp [Matrix.toBlocks₁₂, Matrix.one_apply]
    · ext a b; simp [Matrix.toBlocks₂₁, Matrix.one_apply]
  · show th j K (η'' i b) ∈ maximalIdeal (MaximalIdealPowQuotient B K hK).R
    rw [LocalLiftingRing.A.quot_max]
    obtain ⟨c, -, -, hc⟩ := eta_max H (hη i b) (hη' i b)
    exact hc
  · obtain ⟨hφ, hτ⟩ := hmem i
    have hB := gdM_blk11 (hg _ hφ)
    have he : ∀ b, Gd E (η'' i b) := fun b => good_eta (hη i b) (hη' i b)
    refine ⟨?_, fun hp => ?_⟩
    · show ((rn (Qn.τ i)).map (th j K)).toBlocks₁₁ =
        1 + ∑ b, th j K (η'' i b) • ((rn (Qn.φ i)).map (th j K)).toBlocks₁₁ ^ ex b
      rw [toBlocks11_map₃, toBlocks11_map₃, (htw i).1]
      have hs := gdM_sum H Finset.univ (fun b => η'' i b • (rn (Qn.φ i)).toBlocks₁₁ ^ ex b)
        (fun b => (gdM_smul H (he b) (gdM_pow H hB (ex b)).1).1)
      rw [(gdM_add H (gdM_one H).1 hs.1).2, (gdM_one H).2, hs.2]
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [(gdM_smul H (he b) (gdM_pow H hB (ex b)).1).2, (gdM_pow H hB (ex b)).2]
    · show ((rn (Qn.τ i)).map (th j K)).toBlocks₂₂ = 1
      rw [toBlocks22_map₄, (htw i).2 hp, (gdM_one H).2]

end FramedDeformation.FramedLiftTruncation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation.FramedLiftTruncation
open FramedDeformation.GlobalPatchedRing FramedDeformation.FramingLevelStatements
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {B : CompleteNoetherianLocalAlgebra E} {j : Pt B} {K m q k : ℕ}

theorem fin_lim {α : Type} [Finite α] (U : Ultrafilter ℕ) (f : ℕ → α) : ∃ a, ∀ᶠ n in (U : Filter ℕ), f n = a := by
  by_contra h
  push_neg at h
  have h1 : ∀ a, ∀ᶠ n in (U : Filter ℕ), f n ≠ a := h
  have h2 : ∀ᶠ n in (U : Filter ℕ), ∀ a, f n ≠ a := Filter.eventually_all.2 h1
  obtain ⟨n, hn⟩ := h2.exists
  exact hn (f n) rfl

theorem exists_algHom_ultralimit {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ} {Q : ℕ → TaylorWilesPrimes q} (W : Raw D U ex Q)
    (fd : FiniteDimensional ℚ_[l] E) (A : CompleteNoetherianLocalAlgebra E) [Finite A.R] (S : Set ℕ) (hS : S ∈ U)
    (φ : ∀ n ∈ S, (W.Rn n).R →ₐ[OE E] A.R) : ∃ ψ : W.R.R →ₐ[OE E] A.R, ∀ (y : ∀ n, (W.Rn n).R) (a : A.R),
      (∀ᶠ n in (U : Filter ℕ), ∀ h : n ∈ S, φ n h (y n) = a) → ψ (W.L y) = a := by
  let Φ : ∀ n, (W.Rn n).R → A.R := fun n x => if h : n ∈ S then φ n h x else 0
  choose v hv using fun y : ∀ n, (W.Rn n).R => fin_lim U fun n => Φ n (y n)
  obtain ⟨ψ, hψ⟩ := ((FramedDeformation.uLimEx_holds l E U W.P W.Rn W.π fd W.lim.surjn).2 W.R W.L W.lim).2 A Set.univ v
    fun K' => ⟨S, hS, fun n h => (Ideal.Quotient.mkₐ (OE E) (maximalIdeal A.R ^ (K' + 1))).comp (φ n h),
      fun y _ => (hv y).mono fun n hn h => by
        simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
        rw [← hn]
        simp [Φ, h]⟩
  refine ⟨ψ, fun y a ha => ?_⟩
  rw [hψ y (Set.mem_univ _)]
  obtain ⟨n, h1, h2, h3⟩ := ((hv y).and (ha.and (Ultrafilter.mem_coe.2 hS))).exists
  rw [← h1]
  simp only [Φ]
  have h4 : n ∈ S := h3
  rw [dif_pos h4]
  exact h2 h4

theorem near_rep {K : ℕ} {o o' : OE E'} (h : (Ideal.Quotient.mk (Ideal.span {(l : OE E') ^ (K + 1)}) o) =
    Ideal.Quotient.mk _ o') {w : Ql l} (hw : ‖(o' : Ql l) - w‖ < 1) : ‖(o : Ql l) - w‖ < 1 := by
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 h)
  have hu' := congrArg (fun z : OE E' => (z : Ql l)) hu
  push_cast at hu'
  have n1 : ‖((u : OE E') : Ql l) * (l : Ql l) ^ (K + 1)‖ < 1 := by
    rw [norm_mul, norm_pow]
    have a1 : ‖((u : OE E') : Ql l)‖ ≤ 1 := LocalLiftingRing.nle u
    have a2 := LocalLiftingRing.norm_l (l := l)
    have a3 : ‖(l : Ql l)‖ ^ (K + 1) < 1 := pow_lt_one₀ (norm_nonneg _) a2 (by omega)
    nlinarith [norm_nonneg ((u : OE E') : Ql l), pow_nonneg (norm_nonneg (l : Ql l)) (K + 1)]
  calc ‖(o : Ql l) - w‖ = ‖((u : OE E') : Ql l) * (l : Ql l) ^ (K + 1) + ((o' : Ql l) - w)‖ := by
        rw [hu']; ring_nf
    _ ≤ _ := ultra _ _
    _ < 1 := max_lt n1 hw

theorem exists_preimage_of_hasRepresentativeNear_zero (H : IntegralPointHypotheses B j E') {t : Trc E' (K + 1)} (hg : Gd E t) {w : Ql l} (h : HasRepresentativeNear 0 t w) :
    ∃ c, j c = w ∧ th j K t = Ideal.Quotient.mk _ c := by
  obtain ⟨o₁, ho₁, o₀, h₀⟩ := hg
  obtain ⟨o, ho, h⟩ := h
  have e : (o : Ql l) = w := sub_eq_zero.1 (norm_le_zero_iff.1 h)
  obtain ⟨c, hc⟩ := H.surj o ⟨o₀, near_rep (ho.trans ho₁.symm) h₀⟩
  exact ⟨c, hc.trans e, th_eq H ho hc⟩

end FramedDeformation.FramedLiftTruncation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation.FramedLiftTruncation
open FramedDeformation.GlobalPatchedRing FramedDeformation.FramingLevelStatements

theorem decompositionGroup_le_gal {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} {D : GlobalLiftingData l E m} (v : FramedPlace D.F D.T) :
    dgp D.F D.T D.c v ≤ Gal D.F := by
  rcases v with P | v
  · exact inf_le_right
  · exact (Subgroup.zpowers_le).2 (D.c v).2

theorem map_cls {l : ℕ} [Fact l.Prime] {E0 : Cf l} {A C : Type} [CommRing A] [CommRing C] [Algebra (OE E0) A]
    [Algebra (OE E0) C] {m : ℕ} (φ : A →ₐ[OE E0] C) (X Y Z : BlockMatrix₃ m A) (h : X * Y = Y * Z) :
    X.map φ * Y.map φ = Y.map φ * Z.map φ := by
  have e := congrArg (fun M => M.map (φ : A →+* C)) h
  rw [Matrix.map_mul, Matrix.map_mul] at e
  exact e

end FramedDeformation.FramedLiftTruncation

namespace FramedDeformation.FramingLevelStatements
open FramedDeformation.GlobalPatchedRing FramedDeformation.FramedLiftTruncation

theorem ptGLvl_holds : PtGLvl := by
  intro l _ E m q k D U ex Q W Dn ε η x E' hE y B j hD fd' hε hη hj hsurj hyV hx K
  have H : IntegralPointHypotheses B j E' := ⟨hD.fd, hj, hsurj⟩
  have hK : K + 1 ≠ 0 := by omega
  obtain ⟨r, η', hη', hev, htr⟩ := hx (K + 1 + 1)
  let S : Set ℕ := {n | IsBlockInducedHom D.pol D.L (Gal D.F) (fun g => Ideal.Quotient.mk _ ⟨D.a g, hE (D.a g).2.1, (D.a g).2.2⟩)
        (r n) ∧ Sm (Gal D.F) (r n) ∧ UnrO D.F D.T (Q n).P (r n) ∧ TaylorWilesRelation D.pol ex (Q n) (r n) η' ∧
        (∀ g ∈ Gal D.F, ∀ i j, HasRepresentativeNear ε (r n g i j) (D.R' g i j)) ∧
        ∀ v, ∀ g ∈ dgp D.F D.T D.c v, ∀ i j, HasRepresentativeNear 0 (r n g i j) (y (D.ρ v g i j))}
  have hS : S ∈ U := hev
  have ex1 : ∀ n (hn : n ∈ S), ∃ φ : (W.Rn n).R →ₐ[OE E] (MaximalIdealPowQuotient B (K + 1) hK).R,
      (∀ g ∈ Gal D.F, (W.r n g).map φ = (r n g).map (th j (K + 1))) ∧ (∀ v, (W.α n v).map φ = 1) ∧
      ∀ i b, φ (W.η n i b) = th j (K + 1) (η' i b) := fun n hn =>
    ((W.glb n).2 _ _ _ _ (isFramedLift_quotient_pow H hK hε hE hη hη' hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2.1
      fun i => W.mem n i)).exists
  choose φ hφ1 hφ2 hφ3 using ex1
  have : Finite (MaximalIdealPowQuotient B (K + 1) hK).R := PolarisedDeformation.ca2.fin_pow hD.fd B (K + 1)
  obtain ⟨ψ, hψ⟩ := exists_algHom_ultralimit W hD.fd (MaximalIdealPowQuotient B (K + 1) hK) S hS φ
  let fc : (B.R ⧸ maximalIdeal B.R ^ (K + 1)) →ₐ[OE E] B.R ⧸ maximalIdeal B.R ^ K :=
    Ideal.Quotient.factorₐ (OE E) (Ideal.pow_le_pow_right (Nat.le_succ K))
  have hfc : ∀ c : B.R, fc (Ideal.Quotient.mk _ c) = Ideal.Quotient.mk _ c := fun c => rfl
  refine ⟨fc.comp ψ, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    ext i i'
    show fc (ψ (W.L fun n => W.α n v i i')) = (1 : BlockMatrix₃ m (B.R ⧸ maximalIdeal B.R ^ K)) i i'
    rw [hψ _ ((1 : BlockMatrix₃ m (MaximalIdealPowQuotient B (K + 1) hK).R) i i') (Filter.Eventually.of_forall fun n h => by
      have e := congrFun (congrFun (hφ2 n h v) i) i'
      rwa [Matrix.map_apply] at e)]
    by_cases e : i = i' <;> simp [Matrix.one_apply, e] <;> first | exact map_zero fc | exact map_one fc
  · intro i b
    obtain ⟨c, hc, hth, -⟩ := eta_max H (hη i b) (hη' i b)
    refine ⟨c, hc, ?_⟩
    show fc (ψ (W.L fun n => W.η n i b)) = _
    rw [hψ _ (th j (K + 1) (η' i b)) (Filter.Eventually.of_forall fun n h => hφ3 n h i b), hth]
    rfl
  · intro v g hg i i'
    have hg' := decompositionGroup_le_gal v hg
    obtain ⟨n0, hn0⟩ := Filter.nonempty_of_mem hS
    obtain ⟨c, hc, -⟩ := exists_preimage_of_hasRepresentativeNear_zero H (hasRepNearIntegers_of_near hε (hn0.2.2.2.2.1 g hg' i i')) (hn0.2.2.2.2.2 v g hg i i')
    refine ⟨c, hc, ?_⟩
    have ev : ∀ᶠ n in (U : Filter ℕ), ∀ h : n ∈ S,
        φ n h (W.π n (W.f₀ (D.ρ v g i i'))) = Ideal.Quotient.mk _ c := Filter.Eventually.of_forall fun n h => by
      have e := map_cls (φ n h) _ _ _ (W.cls n v g hg)
      rw [hφ2 n h v, Matrix.mul_one, Matrix.one_mul, hφ1 n h g hg'] at e
      have e2 := congrFun (congrFun e i) i'
      simp only [Matrix.map_apply, AlgHom.comp_apply] at e2
      obtain ⟨c', hc', hth⟩ := exists_preimage_of_hasRepresentativeNear_zero H (hasRepNearIntegers_of_near hε (h.2.2.2.2.1 g hg' i i')) (h.2.2.2.2.2 v g hg i i')
      rw [e2, hth, hj (hc'.trans hc.symm)]
    show fc (ψ (W.π₀ (W.f₀ (D.ρ v g i i')))) = _
    rw [W.hπ, hψ _ _ ev]
    rfl
  · intro γ hγ i i' s hs δ hδ
    obtain ⟨a, ha⟩ := fin_lim U (fun n => if h : n ∈ S then φ n h (W.r n (γ n) i i') else 0)
    have hψa : ψ (W.L fun n => W.r n (γ n) i i') = a :=
      hψ _ a (ha.mono fun n hn h => by rw [dif_pos h] at hn; exact hn)
    have hd : ∀ᶠ n in (U : Filter ℕ), ‖(D.R' (γ n) i i' : Ql l) - s‖ < δ :=
      (Metric.tendsto_nhds.1 hs δ hδ).mono fun n hn => by rwa [dist_eq_norm] at hn
    obtain ⟨n, h1, h2, h3⟩ := (ha.and (hd.and hS)).exists
    have h3' : n ∈ S := h3
    rw [dif_pos h3'] at h1
    obtain ⟨o, ho, hoε⟩ := h3'.2.2.2.2.1 (γ n) (hγ n) i i'
    obtain ⟨b, hb⟩ := hsurj o ⟨_, lt_of_le_of_lt hoε hε⟩
    refine ⟨b, ?_, ?_⟩
    · show fc (ψ (W.L fun n => W.r n (γ n) i i')) = _
      rw [hψa, ← h1]
      have e := congrFun (congrFun (hφ1 n h3' (γ n) (hγ n)) i) i'
      rw [Matrix.map_apply, Matrix.map_apply] at e
      rw [e, th_eq H ho hb]
      rfl
    · rw [hb]
      calc ‖(o : Ql l) - s‖ = ‖((o : Ql l) - D.R' (γ n) i i') + ((D.R' (γ n) i i' : Ql l) - s)‖ := by ring_nf
        _ ≤ _ := ultra _ _
        _ ≤ max ε δ := max_le_max hoε h2.le
  · intro γ hγD hγL
    have hγ : ∀ n, γ n ∈ Gal D.F := fun n => IntermediateField.fixingSubgroup_le hD.cm.le (hγL n)
    have et : (W.pat.r γ).toBlocks₁₁.trace = W.L fun n => (W.r n (γ n)).toBlocks₁₁.trace := by
      have e1 : (W.L fun n => (W.r n (γ n)).toBlocks₁₁.trace) =
          ∑ a, W.L (fun n => W.r n (γ n) (Sum.inl a) (Sum.inl a)) := by
        rw [← map_sum]
        congr 1
        ext n
        simp [Matrix.trace, Finset.sum_apply, Matrix.toBlocks₁₁]
      rw [e1]
      rfl
    have tr_eq : ∀ n (h : n ∈ S), φ n h (W.r n (γ n)).toBlocks₁₁.trace =
        th j (K + 1) (r n (γ n)).toBlocks₁₁.trace ∧ Gd E (r n (γ n)).toBlocks₁₁.trace := fun n h => by
      have hs := th_sum H (K := K + 1) Finset.univ (fun a => (r n (γ n)).toBlocks₁₁ a a)
        (fun a => hasRepNearIntegers_of_near hε (h.2.2.2.2.1 (γ n) (hγ n) _ _))
      refine ⟨?_, hs.1⟩
      simp only [Matrix.trace, Matrix.diag]
      rw [map_sum, hs.2]
      refine Finset.sum_congr rfl fun a _ => ?_
      have e := congrFun (congrFun (hφ1 n h (γ n) (hγ n)) (Sum.inl a)) (Sum.inl a)
      exact e
    obtain ⟨n0, h0, h0'⟩ := ((htr γ hγD).and hS).exists
    obtain ⟨c, hc, -⟩ := exists_preimage_of_hasRepresentativeNear_zero H (tr_eq n0 h0').2 h0
    refine ⟨c, hc, ?_⟩
    have ev : ∀ᶠ n in (U : Filter ℕ), ∀ h : n ∈ S,
        φ n h (W.r n (γ n)).toBlocks₁₁.trace = Ideal.Quotient.mk _ c := (htr γ hγD).mono fun n hn h => by
      obtain ⟨c', hc', hth⟩ := exists_preimage_of_hasRepresentativeNear_zero H (tr_eq n h).2 hn
      rw [(tr_eq n h).1, hth, hj (hc'.trans hc.symm)]
    show fc (ψ (W.pat.r γ).toBlocks₁₁.trace) = _
    rw [et, hψ _ _ ev]
    rfl

end FramedDeformation.FramingLevelStatements

end
end
section

namespace FramedDeformation.GlobalPatchedRing
theorem repOne_holds : RepOne :=
  PseudoRepRealisation.repOne_of_charpolyRootQuotient (CharpolyRootQuotientProof.charpolyRootQuotient_of_hk_spl_hs_rk1_val HankelCharpolyStatements.hankelCharpolyFromTraces_holds HankelCharpolyStatements.spl_holds HankelCharpolyStatements.hs_holds PseudoRepRealisationStatements.eigenProductRankOne_holds PseudoRepRealisationStatements.val_holds)
theorem of_lvl (h2 : FramingLevelStatements.PtGLvl) : T.GaloisPointLifting :=
  globalPatchedRing_of_poitouTate (existsPatchedRing_holds (existsUniversalFramedLift_holds FramedDeformation.repr_holds)) patchedRingGeneration_holds
    (patchedRingTangent_of_derivationsEqSelmer_qTr (derivationsEqSelmer_holds FramedDeformation.GreenbergWiles₄.qTr_holds) FramedDeformation.GreenbergWiles₄.qTr_holds) (patchedRingPoints_of_ptGLvl h2)
    (full_holds ptGlue_holds copDom_holds chart_holds blockGroupRigidity_holds (blockRepresentationFromTraces_of_generalLinear repOne_holds) centraliserOverDomain_holds FramedDeformation.dilate_holds
      FramedDeformation.fibDim_holds)
    (FramedDeformation.saturatedIdeal_of_smoothPointLift (FramedDeformation.smoothPointLift_holds FramedDeformation.htPt_holds)) FramedDeformation.primeDimensionBound_holds FramedDeformation.poitouTateModPrimePow_holds
theorem patchedRingPoints_holds : PatchedRingPoints := patchedRingPoints_of_ptGLvl FramingLevelStatements.ptGLvl_holds
end FramedDeformation.GlobalPatchedRing
theorem FramedDeformation.globalPatchedRing_holds : FramedDeformation.T.GaloisPointLifting := FramedDeformation.GlobalPatchedRing.of_lvl FramedDeformation.FramingLevelStatements.ptGLvl_holds
end
