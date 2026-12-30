import Gln.Reciprocity.RegularWeight.Families.GaloisDeformations.UnramifiedTaylorWilesBlock
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.CoefficientFunctor
import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.IntegralLocalization
import Gln.Reciprocity.RegularWeight.Families.Patching.TorsionFreeFiniteness
import Gln.Reciprocity.RegularWeight.Families.GaloisDeformations.BlockDiagonalConjugation
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.OneParameterDatum
import Gln.Reciprocity.RegularWeight.Algebra.Patching.ExtendingPoints
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight.FrobeniusSequenceCongruence
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m}

theorem dil_cong {ϖ : OE E} {M D₀ : ℕ} {B B' : CompleteNoetherianLocalAlgebra E} {ι : B.R →ₐ[OE E] B'.R} {z₀ : OPt B} {z' : OPt B'}
    (hD : DilAt ϖ M D₀ B B' ι z₀ z') (b : B.R) : ι b - algebraMap _ _ (z₀ b) ∈ spanAlgebraMapPow ϖ M B'.R := by
  have := hD.2.2.2.2.1 (b - algebraMap _ _ (z₀ b)) (by simp)
  simpa using this

def frobeniusSequenceValue {Z : PatchedRingCoordinates D q k} {B : CompleteNoetherianLocalAlgebra E} (Dn : ℕ → Set G) (X : (ℕ → G) → B.R) (δ : ℕ → G) : B.R :=
  if hδ : ∃ δ', (∀ n, δ' n ∈ Dn n) ∧ Z.r δ' = Z.r δ then X hδ.choose else 0

theorem frobeniusSequenceValue_spec {Z : PatchedRingCoordinates D q k} {B : CompleteNoetherianLocalAlgebra E} {L₁ : Fld} {Dn : ℕ → Set G} (hW : FrobeniusSetsDense D L₁ Dn) (hP : PatchedClosureApproximation Z)
    (X : (ℕ → G) → B.R) {δ : ℕ → G} (hδ : AwayFromResidueChar.InGalOutsideSubextension D.L L₁ δ) :
    ∃ δ', (∀ n, δ' n ∈ Dn n) ∧ Z.r δ' = Z.r δ ∧ frobeniusSequenceValue (Z := Z) Dn X δ = X δ' := by
  have hex : ∃ δ', (∀ n, δ' n ∈ Dn n) ∧ Z.r δ' = Z.r δ :=
    hP Dn δ (fun n => ⟨(hW.den n).1, (hW.den n).2 ⟨(hδ n).1, (hδ n).2⟩⟩) (fun n => (hδ n).1)
  exact ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2, by rw [frobeniusSequenceValue, dif_pos hex]⟩

end ChangeOfWeight.FrobeniusSequenceCongruence

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight.SingleTraceQuotient
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m}

theorem one_trace {Z : PatchedRingCoordinates D q k} {U : Ultrafilter ℕ} (hA : Z.A U) (hLF : Gal D.L ≤ Gal D.F) {L₁ : Fld}
    {Dn : ℕ → Set G} (hW : FrobeniusSetsDense D L₁ Dn) (hP : PatchedClosureApproximation Z) {B B' : CompleteNoetherianLocalAlgebra E} (X : (ℕ → G) → B.R) (z₀ : OPt B)
    (ξ₀ : OPt Z.R) (htr : ∀ γ, (∀ n, γ n ∈ Dn n) → z₀ (X γ) = ξ₀ (Z.r γ).toBlocks₁₁.trace) {ϖ : OE E}
    (hϖ : Unif ϖ) {c : ℕ → G} {h : Fin m × Fin m → ℕ → G} (hc : AwayFromResidueChar.InGalOutsideSubextension D.L L₁ c)
    (hh : ∀ i, IsSequenceInSubgroup (Gal L₁) (h i)) {a : ℕ} {e₀ : OE E} (hd : ξ₀ (BlockRepresentation.patchedTraceGramMatrix Z c h).det ≠ 0)
    (hde : ξ₀ (BlockRepresentation.patchedTraceGramMatrix Z c h).det * e₀ = ϖ ^ a) {M D₀ : ℕ} {ι' : B.R →ₐ[OE E] B'.R} {z' : OPt B'}
    (hD : DilAt ϖ (a + M + 1) D₀ B B' ι' z₀ z') {γ : ℕ → G} (hγ : IsSequenceInSubgroup (Gal D.L) γ) :
    ∃ x : B'.R, (x - algebraMap _ _ (ξ₀ (Z.r γ).toBlocks₁₁.trace) ∈ spanAlgebraMapPow ϖ M B'.R ∧
      z' x = ξ₀ (Z.r γ).toBlocks₁₁.trace) ∧ ∀ (w : Pt B') (ψw : Pt Z.R),
      (∀ δ, (∀ n, δ n ∈ Dn n) → ψw (Z.r δ).toBlocks₁₁.trace = w (ι' (X δ))) →
      ψw (Z.r γ).toBlocks₁₁.trace = w x := by
  have h1 : Gal L₁ ≤ Gal D.L := AwayFromResidueChar.gal_le hW.norm
  have hcL : IsSequenceInSubgroup (Gal D.L) c := fun n => (hc n).1
  have hhL : ∀ i, IsSequenceInSubgroup (Gal D.L) (h i) := fun i n => h1 (hh i n)
  have hs : ∀ n, ∃ s ∈ Gal D.L, s ∉ Gal L₁ ∧ s * (γ n * c n) ∉ Gal L₁ :=
    fun n => hW.three _ (mul_mem (hγ n) (hc n).1)
  choose σ hσL hσ1 hσc using hs
  have hσ : AwayFromResidueChar.InGalOutsideSubextension D.L L₁ σ := fun n => ⟨hσL n, hσ1 n⟩
  set Xo := FrobeniusSequenceCongruence.frobeniusSequenceValue (Z := Z) Dn X with hXo
  have hP1 : ∀ j i, AwayFromResidueChar.InGalOutsideSubextension D.L L₁ (c * (h j * h i)) := fun j i => AwayFromResidueChar.off_gam h1 hc (hh j) (hh i)
  have hPa : ∀ i, AwayFromResidueChar.InGalOutsideSubextension D.L L₁ (σ⁻¹ * h i) := fun i => AwayFromResidueChar.off_a h1 hσ (hh i)
  have hPb : ∀ j, AwayFromResidueChar.InGalOutsideSubextension D.L L₁ (c * (h j * (σ * γ))) := fun j => AwayFromResidueChar.off_b hW.norm hc (hh j) hσL hγ hσc
  have hfz : ∀ δ, AwayFromResidueChar.InGalOutsideSubextension D.L L₁ δ →
      (z₀ : B.R →+* OE E) (Xo δ) = (ξ₀ : Z.R.R →+* OE E) (BlockRepresentation.patchedRepUpperBlock Z δ).trace := fun δ hδ => by
    obtain ⟨δ', hδ', hr, hx⟩ := FrobeniusSequenceCongruence.frobeniusSequenceValue_spec hW hP X hδ
    show z₀ (Xo δ) = ξ₀ (Z.r δ).toBlocks₁₁.trace
    rw [hXo, hx, htr δ' hδ', hr]
  have hzd : z₀ (GramDeterminantValue.valueGramMatrix Xo c h).det = ξ₀ (BlockRepresentation.patchedTraceGramMatrix Z c h).det :=
    GramDeterminantValue.val_det (z₀ : B.R →+* OE E) (ξ₀ : Z.R.R →+* OE E) Xo _ hfz hP1
  have hzn : z₀ (GramDeterminantValue.valueGramAdjugateNumerator Xo c h σ γ) = ξ₀ (BlockRepresentation.patchedTraceGramMatrix Z c h).det * ξ₀ (Z.r γ).toBlocks₁₁.trace :=
    GramDeterminantValue.val_num hA hLF (z₀ : B.R →+* OE E) (ξ₀ : Z.R.R →+* OE E) Xo _ hfz hcL hσL hγ hhL hP1 hPa hPb
  have hx := FrobeniusSequenceCongruence.dil_cong hD (GramDeterminantValue.valueGramMatrix Xo c h).det
  have hy := FrobeniusSequenceCongruence.dil_cong hD (GramDeterminantValue.valueGramAdjugateNumerator Xo c h σ γ)
  rw [hzd] at hx
  rw [hzn] at hy
  obtain ⟨qv, u, hu, hxu, hxq, hq⟩ := FwD.exists_unit_quotient_congr_mod_pow B' hϖ.1 hde hx hy
  have hz : ∀ b, z' (ι' b) = z₀ b := fun b => by rw [← hD.2.1]; rfl
  refine ⟨qv, ⟨hq, ?_⟩, ?_⟩
  · have e := congrArg z' hxq
    rw [map_mul, hz, hz, hzd, hzn] at e
    exact mul_left_cancel₀ hd e
  · intro w ψw hw
    have hfw : ∀ δ, AwayFromResidueChar.InGalOutsideSubextension D.L L₁ δ →
        (w.comp ι').toRingHom (Xo δ) = (ψw : Z.R.R →+* Ql l) (BlockRepresentation.patchedRepUpperBlock Z δ).trace := fun δ hδ => by
      obtain ⟨δ', hδ', hr, hx⟩ := FrobeniusSequenceCongruence.frobeniusSequenceValue_spec hW hP X hδ
      show w (ι' (Xo δ)) = ψw (Z.r δ).toBlocks₁₁.trace
      rw [hXo, hx, ← hr, hw δ' hδ']
    have hwd : w (ι' (GramDeterminantValue.valueGramMatrix Xo c h).det) = ψw (BlockRepresentation.patchedTraceGramMatrix Z c h).det :=
      GramDeterminantValue.val_det (w.comp ι').toRingHom (ψw : Z.R.R →+* Ql l) Xo _ hfw hP1
    have hwn : w (ι' (GramDeterminantValue.valueGramAdjugateNumerator Xo c h σ γ)) = ψw (BlockRepresentation.patchedTraceGramMatrix Z c h).det * ψw (Z.r γ).toBlocks₁₁.trace :=
      GramDeterminantValue.val_num hA hLF (w.comp ι').toRingHom (ψw : Z.R.R →+* Ql l) Xo _ hfw hcL hσL hγ hhL hP1 hPa hPb
    have hne : w (ι' (GramDeterminantValue.valueGramMatrix Xo c h).det) ≠ 0 := by
      rw [hxu, map_mul, AlgHom.commutes]
      refine mul_ne_zero (fun h0 => hd (Subtype.ext h0)) (hu.map w).ne_zero
    have e := congrArg w hxq
    rw [map_mul, hwn] at e
    rw [hwd] at hne e
    exact (mul_left_cancel₀ hne e).symm

end ChangeOfWeight.SingleTraceQuotient

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section

theorem ChangeOfWeight.fuCoreHolds (h : ChangeOfWeight.T.DilatedTraceCore) : ChangeOfWeight.T.FullComponentCore := by
  intro l _ E m q k D₀ K D U ex Q Z Dn B η X z₀ ξ₀ ϖ ε₀ c₀ hc₀ a Φ L₁ hD hA hC hU hP hW hS hϖ hε0 hε1 hLF
    hc₀F hc₀L hc₀2 polarization_condition hlim hRig hSp hReg hBd hη htr hdil
  obtain ⟨c1, hc1L, hc11, -⟩ := hW.three 1 (one_mem _)
  have hc : ChangeOfWeight.AwayFromResidueChar.InGalOutsideSubextension D.L L₁ (fun _ => c1) := fun _ => ⟨hc1L, hc11⟩
  obtain ⟨hs, hsS, hli, hsp⟩ := ChangeOfWeight.TraceBallBasis.basis_of (K := Ql l) {γ : ℕ → G | IsSequenceInSubgroup (Gal L₁) γ}
    (fun γ => ((Z.r γ).map ξ₀).toBlocks₁₁.map ((↑) : OE E → Ql l)) hS
  have hh : ∀ i, IsSequenceInSubgroup (Gal L₁) (hs i) := hsS
  have hd := ChangeOfWeight.BlockTraceMap.gam_ne hA hLF ξ₀ (fun n => (hc n).1) (fun i n => ChangeOfWeight.AwayFromResidueChar.gal_le hW.norm (hh i n)) hli hsp
  obtain ⟨a₀, e₀, hde⟩ := ChangeOfWeight.FwD.val_ex hϖ hd
  obtain ⟨Ω, ψ, ι, y₀, hΩ, hι, hy₀ι, hy₀ψ, hψK, hιK, hdim, exists_place_above₆, hηΩ, hdense⟩ :=
    h l E m q k D₀ K D U ex Q Z B η z₀ ξ₀ ϖ ε₀ c₀ hc₀ a
      (fun w ψw => Φ w ψw ∧ ∀ γ, (∀ n, γ n ∈ Dn n) → ψw (Z.r γ).toBlocks₁₁.trace = w (X γ))
      hD hA hC hU hϖ hε0 hε1 hLF hc₀F hc₀L hc₀2 polarization_condition hlim hRig hSp hReg hBd hη (by
    intro M
    obtain ⟨B', ι', z', hDil, hden⟩ := hdil (a₀ + M + 1)
    have hex : ∀ γ, ∃ x : B'.R, IsSequenceInSubgroup (Gal D.L) γ →
        (x - algebraMap _ _ (ξ₀ (Z.r γ).toBlocks₁₁.trace) ∈ spanAlgebraMapPow ϖ M B'.R ∧
          z' x = ξ₀ (Z.r γ).toBlocks₁₁.trace) ∧ ∀ (w : Pt B') (ψw : Pt Z.R),
          (∀ δ, (∀ n, δ n ∈ Dn n) → ψw (Z.r δ).toBlocks₁₁.trace = w (ι' (X δ))) →
          ψw (Z.r γ).toBlocks₁₁.trace = w x := fun γ =>
      if hγ : IsSequenceInSubgroup (Gal D.L) γ then
        (ChangeOfWeight.SingleTraceQuotient.one_trace hA hLF hW hP X z₀ ξ₀ htr hϖ hc hh hd hde hDil hγ).imp fun _ hx _ => hx
      else ⟨0, fun h' => absurd h' hγ⟩
    choose X' hX' using hex
    refine ⟨B', ι', z', X', ChangeOfWeight.FwD.dil_mono hDil (by omega), fun γ hγ => (hX' γ hγ).1, fun x hx => ?_⟩
    obtain ⟨w, ψw, hwx, hΦ, hv, hηw, hNr, htrw⟩ := hden x hx
    exact ⟨w, ψw, hwx, ⟨hΦ, htrw⟩, hv, hηw, hNr, fun γ hγ => (hX' γ hγ).2 w ψw htrw⟩)
  refine ⟨Ω, ψ, ι, y₀, hΩ, hι, hy₀ι, hy₀ψ, hψK, hιK, hdim, exists_place_above₆, hηΩ, ?_, fun x hx => ?_⟩
  · intro γ hγ
    by_contra hne
    obtain ⟨y, ψw, g, hyx, hΦ, -, hg0, hg1, hconj⟩ := hdense _ (sub_ne_zero.2 hne)
    apply hyx
    have hγF : IsSequenceInSubgroup (Gal D.F) γ := fun n => hLF ((hW.den n).1 (hγ n))
    have e1 := ChangeOfWeight.TraceBallBasis.tr_conj hg0 (ChangeOfWeight.TraceBallBasis.det_blk_ne g hg1) (hconj γ hγF)
    have e2 : y (ψ (Z.r γ).toBlocks₁₁.trace) = ((Z.r γ).map (y.comp ψ)).toBlocks₁₁.trace := by
      simp [Matrix.trace, Matrix.toBlocks₁₁, map_sum]
    have e3 : ψw (Z.r γ).toBlocks₁₁.trace = ((Z.r γ).map ψw).toBlocks₁₁.trace := by
      simp [Matrix.trace, Matrix.toBlocks₁₁, map_sum]
    rw [map_sub, sub_eq_zero, e2, e1, ← e3, hΦ.2 γ hγ]
    rfl
  · obtain ⟨y, ψw, g, hyx, hΦ, rest⟩ := hdense x hx
    exact ⟨y, ψw, g, hyx, hΦ.1, rest⟩

end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation

noncomputable section
namespace ChangeOfWeight.IntegralAwayDimension
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem natDim (d k : WithBot ℕ∞) (h : d + 1 = k) (hk : k ≠ ⊤) (hd : d ≠ ⊥) :
    ∃ n : ℕ, d = n ∧ k = ((n + 1 : ℕ) : WithBot ℕ∞) := by
  obtain ⟨a, rfl⟩ := WithBot.ne_bot_iff_exists.1 hd
  induction a with
  | top => exact absurd (h.symm.trans rfl) hk
  | coe n => exact ⟨n, rfl, by rw [← h]; rfl⟩

theorem bData (fd : FiniteDimensional ℚ_[l] E) (S : CompleteNoetherianLocalAlgebra E) {ι T : Type} [CommRing T] (P : Ideal T) [P.IsPrime]
    (α : MvPolynomial ι S.R →+* T) (s : Finset (MvPolynomial ι S.R))
    (hfin : ∀ g, ∃ c : MvPolynomial ι S.R → S.R, α (g - ∑ x ∈ s, MvPolynomial.C (c x) * x) ∈ P)
    (z : T →+* Ql l) (hP : P ≤ RingHom.ker z) (hzO : ∀ p, ∃ o : OE E, z (α p) = o)
    (hzS : ∀ o : OE E, z (α (MvPolynomial.C (algebraMap _ _ o))) = o)
    (hl : IsUnit (l : T)) (M : Type) [AddCommGroup M] [Module T M]
    (hM : ∃ s : Finset M, ∀ x : M, ∃ (N : ℕ) (c : M → S.R),
      ((l : T) ^ N) • x = ∑ y ∈ s, α (MvPolynomial.C (c y)) • y)
    (hann : ∀ t : T, (∀ v : M, t • v = 0) → t ∈ P) (g : T) (hg : z g ≠ 0) :
    ∃ (D₀ : ℕ) (B : CompleteNoetherianLocalAlgebra E) (cB : MvPolynomial ι S.R →+* B.R) (z₀ : OPt B) (g₀ : B.R),
      Function.Surjective cB ∧ (∀ p, cB p = 0 ↔ α p ∈ P) ∧ IsDomain B.R ∧
      (∀ p, ((z₀ (cB p) : OE E) : Ql l) = z (α p)) ∧
      (∀ o : OE E, cB (MvPolynomial.C (algebraMap _ _ o)) = algebraMap _ B.R o) ∧
      (cB.comp MvPolynomial.C).Finite ∧ ringKrullDim (T ⧸ P) = D₀ ∧ quotientKrullDim B ⊥ = ((D₀ + 1 : ℕ) : WithBot ℕ∞) ∧
      g₀ ≠ 0 ∧ ∀ w : B.R →+* Ql l, w g₀ ≠ 0 → ∃ z' : T →+* Ql l, P ≤ RingHom.ker z' ∧ z' g ≠ 0 ∧
        ∀ p, z' (α p) = w (cB p) := by
  obtain ⟨B, cB, j, z₀, hsurj, hjinj, hj, hdom, hz, halg, hfinB⟩ := exists_completeLocal_image S P α s hfin z hP hzO hzS
  let e : B.R ⧸ (⊥ : Ideal B.R) ≃+* B.R := RingEquiv.quotientBot B.R
  have he : ∀ b, e (Ideal.Quotient.mk ⊥ b) = b := fun b => rfl
  let j' : B.R ⧸ (⊥ : Ideal B.R) →+* T ⧸ P := j.comp e.toRingHom
  have hj'inj : Function.Injective j' := hjinj.comp e.injective
  let σ : S.R →+* B.R ⧸ (⊥ : Ideal B.R) := (Ideal.Quotient.mk ⊥).comp (cB.comp MvPolynomial.C)
  obtain ⟨ψ, hψinj, hψ, hint⟩ := intAway P (α.comp MvPolynomial.C) σ j' (fun x => hj _) hj'inj l hl M hM hann
  have hlQ : ((l : ℕ) : Ql l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have hlB : ((l : ℕ) : B.R) ≠ 0 := fun h => by
    have := congrArg (fun x => ((z₀ x : OE E) : Ql l)) h
    simp only [map_natCast, map_zero] at this
    exact hlQ (by exact_mod_cast this)
  have : IsDomain B.R := hdom
  have : Nontrivial (Localization.Away ((l : ℕ) : B.R ⧸ (⊥ : Ideal B.R))) := ψ.domain_nontrivial
  have hdim1 := dimEqInt ψ hψinj hint
  have hlbot : ((l : ℕ) : B.R) ∉ (⊥ : Ideal B.R) := fun h => hlB ((Submodule.mem_bot _).1 h)
  have hdim2 := ChangeOfWeight.dimLocHolds l E B ⊥ fd Ideal.isPrime_bot hlbot
  have hne_top : quotientKrullDim B ⊥ ≠ ⊤ := by
    unfold quotientKrullDim
    rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot B.R)]
    exact ringKrullDim_ne_top
  have hnb : ringKrullDim (Localization.Away ((l : ℕ) : B.R ⧸ (⊥ : Ideal B.R))) ≠ ⊥ := fun h => by
    have := ringKrullDim_nonneg_of_nontrivial (R := Localization.Away ((l : ℕ) : B.R ⧸ (⊥ : Ideal B.R)))
    rw [h] at this
    exact absurd this (by simp)
  obtain ⟨n, hn1, hn2⟩ := natDim _ _ hdim2 hne_top hnb
  have hgP : Ideal.Quotient.mk P g ≠ 0 := fun h => hg (hP (Ideal.Quotient.eq_zero_iff_mem.1 h))
  obtain ⟨b, hb0, c, hbc⟩ := nzMul l ψ hψinj hint _ hgP
  refine ⟨n, B, cB, z₀, e b, hsurj, ?_, hdom, hz, halg, hfinB, hdim1.trans hn1, hn2, ?_, ?_⟩
  · intro p
    rw [← map_eq_zero_iff j hjinj, hj, Ideal.Quotient.eq_zero_iff_mem]
  · exact fun h => hb0 (e.injective (h.trans e.map_zero.symm))
  · intro w hw
    have hwl : IsUnit ((w.comp e.toRingHom) ((l : ℕ) : B.R ⧸ (⊥ : Ideal B.R))) := by
      rw [map_natCast]; exact isUnit_iff_ne_zero.2 hlQ
    let w' : Localization.Away ((l : ℕ) : B.R ⧸ (⊥ : Ideal B.R)) →+* Ql l := IsLocalization.Away.lift _ hwl
    have hw' : ∀ x, w' (algebraMap _ _ x) = w (e x) := fun x => IsLocalization.Away.lift_eq _ hwl x
    obtain ⟨y, hy⟩ := extPt ψ hψinj hint w'
    refine ⟨y.comp (Ideal.Quotient.mk P), fun a ha => ?_, ?_, fun p => ?_⟩
    · rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]
    · intro h0
      apply hw
      have : w (e b) = y (ψ (algebraMap _ _ b)) := by rw [hy, hw']
      rw [this, hbc, map_mul]
      simp only [RingHom.comp_apply] at h0
      rw [h0, zero_mul]
    · have : Ideal.Quotient.mk P (α p) = ψ (algebraMap _ _ (Ideal.Quotient.mk ⊥ (cB p))) := by
        rw [hψ, ← hj]; rfl
      simp only [RingHom.comp_apply]
      rw [this, hy, hw', he]

end ChangeOfWeight.IntegralAwayDimension

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.IntegralAwayDimension

theorem ChangeOfWeight.fullComponentFixedWeight_of_core (hF : ChangeOfWeight.T.FullComponentCore) : ChangeOfWeight.T.FullComponentFixedWeight := by
  intro l _ E m q k D U ex Q Dn A Δ Tp _ _ _ _ F δ c₀ hc a ε₀ z₀ ξ₀ a₀ hOk hAt P hP hPz hSup
  have fd := hOk.dok.fd
  have hm := hOk.dok.pos
  obtain ⟨s, hs⟩ := hOk.intF
  obtain ⟨j, hj⟩ := id hSup
  have hfin : ∀ g, ∃ c : MvPolynomial (HeckePolynomialVariable Dn m Tp) F.S.R → F.S.R,
      F.α Dn (g - ∑ x ∈ s, MvPolynomial.C (c x) * x) ∈ P := fun g => by
    obtain ⟨c, hc'⟩ := hs g
    exact ⟨c, TraceFromCharpoly.supKill F.𝒜.𝒦 P F.V hSup _ hc'⟩
  have hzO : ∀ p, ∃ o : OE E, z₀ (F.α Dn p) = o := by
    intro p
    induction p using MvPolynomial.induction_on
    next c' =>
      exact ⟨ξ₀ (F.sZ c'), by rw [alC, hAt.lk.2]; rfl⟩
    next p₁ p₂ h₁ h₂ =>
      obtain ⟨o₁, h₁⟩ := h₁
      obtain ⟨o₂, h₂⟩ := h₂
      exact ⟨o₁ + o₂, by rw [map_add, map_add, h₁, h₂]; rfl⟩
    next p₁ n h₁ =>
      obtain ⟨o₁, h₁⟩ := h₁
      obtain ⟨o₂, h₂⟩ : ∃ o : OE E, z₀ (F.α Dn (MvPolynomial.X n)) = o := by
        rcases n with x | t
        · exact ⟨ξ₀ ((F.Z.r x.1.1).toBlocks₁₁.charpoly.coeff x.2), by
            rw [alL, hAt.lk.1 x.1.1 x.1.2 x.2]; rfl⟩
        · obtain ⟨o, ho⟩ := hAt.zO t
          exact ⟨o, by rw [alR, ho]⟩
      exact ⟨o₁ * o₂, by rw [map_mul, map_mul, h₁, h₂]; rfl⟩
  have hzS : ∀ o : OE E, z₀ (F.α Dn (MvPolynomial.C (algebraMap _ _ o))) = o := by
    intro o
    rw [alC, hAt.lk.2]
    show ((ξ₀ (F.sZ (algebraMap _ _ o)) : OE E) : Ql l) = o
    rw [AlgHom.commutes, AlgHom.commutes]; rfl
  have hl : IsUnit ((l : ℕ) : F.𝒜.𝔇.Tr l) := by
    have := IsLocalization.Away.algebraMap_isUnit (S := F.𝒜.𝔇.Tr l) ((l : ℕ) : ∀ n, F.𝒜.𝔇.H n)
    rwa [map_natCast] at this
  have hM : ∃ s' : Finset (F.𝒜.𝒦.K j F.V), ∀ x, ∃ (N : ℕ) (c : F.𝒜.𝒦.K j F.V → F.S.R),
      (((l : ℕ) : F.𝒜.𝔇.Tr l) ^ N) • x = ∑ y ∈ s', F.α Dn (MvPolynomial.C (c y)) • y := by
    obtain ⟨s', hs'⟩ := hOk.finS j
    refine ⟨s', fun x => ?_⟩
    obtain ⟨N, c, h⟩ := hs' x
    refine ⟨N, c, h.trans (Finset.sum_congr rfl fun y _ => ?_)⟩
    rw [alC]; rfl
  have hann : ∀ t : F.𝒜.𝔇.Tr l, (∀ v : F.𝒜.𝒦.K j F.V, t • v = 0) → t ∈ P := by
    intro t ht
    by_contra htP
    apply hj
    unfold lgP
    rw [Module.length_eq_zero_iff, LocalizedModule.subsingleton_iff]
    intro v
    exact ⟨t, htP, ht v⟩
  obtain ⟨D₀, B, cB, z₀B, g₀, hsurj, hker, hdom, hcB, hcBo, hfinB, hdimT, hkd, hg₀, hext⟩ :=
    bData fd F.S P (F.α Dn) s hfin z₀ hPz hzO hzS hl _ hM hann F.𝒜.g hAt.gne
  have hTr : ∀ M : Matrix (Fin m) (Fin m) F.Z.R.R, M.trace = -M.charpoly.coeff (m - 1) := fun M => by
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    rw [Matrix.trace_eq_neg_charpoly_coeff, Fintype.card_fin]
  have hη : ∀ i b, z₀B (ηB F Dn cB i b) = ξ₀ (F.Z.η i b) := fun i b => Subtype.ext (by
    show ((z₀B (ηB F Dn cB i b) : OE E) : Ql l) = ((ξ₀ (F.Z.η i b) : OE E) : Ql l)
    rw [ηB, hcB, alC, hAt.lk.2, (hOk.sη i b).1]; rfl)
  have htr : ∀ γ, (∀ n, γ n ∈ Dn n) → z₀B (BlockTrace₂ F Dn cB γ) = ξ₀ (F.Z.r γ).toBlocks₁₁.trace := fun γ hγ => by
    apply Subtype.ext
    show ((z₀B (BlockTrace₂ F Dn cB γ) : OE E) : Ql l) = ((ξ₀ (F.Z.r γ).toBlocks₁₁.trace : OE E) : Ql l)
    have e := hcB (MvPolynomial.X (Sum.inl (⟨γ, hγ⟩, ⟨m - 1, by omega⟩)))
    rw [alL, hAt.lk.1 γ hγ] at e
    rw [BlockTrace₂, dif_pos ⟨hγ, hm⟩, map_neg, hTr, map_neg]
    push_cast
    rw [e]; rfl
  obtain ⟨L₁, hW, hSp⟩ := hAt.frobeniusDensity₆
  obtain ⟨Ω, ψ, ι, y₀, hΩd, hιinj, hy₀ι, hy₀ψ, -, -, hΩdim, exists_place_above₆, hψη, -, hdense⟩ :=
    hF l E m q k D₀ 0 D U ex Q F.Z Dn B (ηB F Dn cB) (BlockTrace₂ F Dn cB) z₀B ξ₀ F.ϖ ε₀ c₀ hc a (Phi F Dn cB) L₁
      hOk.dok hOk.za hOk.zc hOk.free hOk.patchedClosureApprox hW hSp hOk.unif hOk.εpos hOk.εlt hOk.gle hOk.c₀F hOk.c₀L
      hOk.c₀sq hOk.pol hOk.lim hAt.rig hAt.spans hAt.reg hdom hη htr
      (dens F Dn hOk hAt P hSup D₀ cB z₀B g₀ hcB hcBo hdom hkd.ge hg₀ hext)
  have hden : ∀ n, Dn n ⊆ Gal D.F := fun n x hx => hOk.gle (hOk.den n hx)
  have hS := sOut F Dn cB ψ ι (fun i b => (hOk.sη i b).1) hψη hcBo hOk.adjoin_eta_dense
  refine ⟨D₀, B, Ω, cB, ψ, ι, hdimT, hsurj, hker, hΩd, fun h => ?_, hιinj,
    fun γ i => charpoly_coeff_eq_of_denseAt F Dn cB ψ ι hden hdense γ i, hS, fun x hx => ?_,
    jOut F Dn cB ψ ι hOk.za hOk.jinv hdense, ?_⟩
  · have := congrArg (fun t => ((y₀ t : OE E) : Ql l)) h
    simp only [map_natCast, map_zero] at this
    exact (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero : ((l : ℕ) : Ql l) ≠ 0) (by exact_mod_cast this)
  · rw [RingHom.mem_ker] at hx ⊢
    rw [← hy₀ψ, AlgHom.comp_apply, hx, map_zero]
  · exact fibOut fd ψ ι F.sZ (cB.comp MvPolynomial.C) hfinB y₀ z₀B ξ₀ hy₀ι hy₀ψ hS hΩd (D₀ + F.fr)
      (hΩdim (D₀ + F.fr) (by rw [add_assoc, hOk.auxCountIdentity])) exists_place_above₆
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight.HeckePointOfKernel

abbrev CoeffVariable (Dn : ℕ → Set G) (m : ℕ) : Type := {γ : ℕ → G // ∀ n, γ n ∈ Dn n} × Fin m

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {A Δ Tp : Type}
  [CommRing A] [Algebra (OE E) A] [Monoid Δ] [One Tp] (F : FixedWeightSetting E m q k D U A Δ Tp) (Dn : ℕ → Set G)

def evCoef : MvPolynomial (CoeffVariable Dn m) F.S.R →+* F.Z.R.R :=
  MvPolynomial.eval₂Hom (F.sZ : F.S.R →+* F.Z.R.R) (fun x => (F.Z.r x.1.1).toBlocks₁₁.charpoly.coeff x.2)

def coeffToHecke : MvPolynomial (CoeffVariable Dn m) F.S.R →+* F.𝒜.𝔇.Tr l :=
  (F.α Dn).comp (MvPolynomial.rename Sum.inl).toRingHom

theorem coeffToHecke_C (s : F.S.R) : coeffToHecke F Dn (MvPolynomial.C s) = F.𝒜.𝔇.alg l (F.sA s) := by
  simp [coeffToHecke, FixedWeightSetting.α]

theorem coeffToHecke_X (x : CoeffVariable Dn m) : coeffToHecke F Dn (MvPolynomial.X x) = F.𝒜.Th x.1.1 x.2 := by
  simp [coeffToHecke, FixedWeightSetting.α]

theorem evCoef_C (s : F.S.R) : evCoef F Dn (MvPolynomial.C s) = F.sZ s := by
  simp [evCoef]

theorem evCoef_X (x : CoeffVariable Dn m) : evCoef F Dn (MvPolynomial.X x) = (F.Z.r x.1.1).toBlocks₁₁.charpoly.coeff x.2 := by
  simp [evCoef]

theorem isUnit_prime_heckeRing : IsUnit (((l : ℕ) : F.𝒜.𝔇.Tr l)) := by
  rw [← map_natCast (algebraMap (∀ n, F.𝒜.𝔇.H n) (F.𝒜.𝔇.Tr l))]
  exact IsLocalization.Away.algebraMap_isUnit _

theorem isUnit_coeffToHecke_prime : IsUnit (coeffToHecke F Dn ((l : ℕ) : MvPolynomial (CoeffVariable Dn m) F.S.R)) := by
  rw [map_natCast]; exact isUnit_prime_heckeRing F

end ChangeOfWeight.HeckePointOfKernel
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight.HeckePointOfKernel

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {A Δ Tp : Type}
  [CommRing A] [Algebra (OE E) A] [Monoid Δ] [One Tp] (F : FixedWeightSetting E m q k D U A Δ Tp) (Dn : ℕ → Set G)

abbrev CoeffRingAwayPrime : Type := Localization.Away ((l : ℕ) : MvPolynomial (CoeffVariable Dn m) F.S.R)

def coeffToHeckeAway : CoeffRingAwayPrime F Dn →+* F.𝒜.𝔇.Tr l := IsLocalization.Away.lift _ (isUnit_coeffToHecke_prime F Dn)

theorem coeffToHeckeAway_algebraMap (p : MvPolynomial (CoeffVariable Dn m) F.S.R) : coeffToHeckeAway F Dn (algebraMap _ (CoeffRingAwayPrime F Dn) p) = coeffToHecke F Dn p :=
  IsLocalization.Away.lift_eq _ _ _

theorem isIntegral_mk_comp_coeffToHeckeAway (P : Ideal (F.𝒜.𝔇.Tr l)) [P.IsPrime] (j : ℕ) (hj : lgP P (F.𝒜.𝒦.K j F.V) ≠ 0)
    (hfin : IsFiniteAfterInvertingP ((F.𝒜.𝔇.alg l).comp (F.sA : F.S.R →+* A)) l (F.𝒜.𝒦.K j F.V)) :
    ((Ideal.Quotient.mk P).comp (coeffToHeckeAway F Dn)).IsIntegral := by
  obtain ⟨s, hs⟩ := hfin
  refine intMod (coeffToHeckeAway F Dn) P (fun x hx => ?_) s (fun x => ?_)
  · by_contra hxP
    exact hj ((CoefficientFunctorAuxiliary.localLength_eq_zero_iff_exists_smul_eq_zero P _).2 fun v => ⟨x, hxP, hx v⟩)
  · obtain ⟨N, c, hc⟩ := hs x
    let u := IsLocalization.Away.invSelf (S := CoeffRingAwayPrime F Dn) ((l : ℕ) : MvPolynomial (CoeffVariable Dn m) F.S.R)
    have hv : coeffToHeckeAway F Dn u * ((l : ℕ) : F.𝒜.𝔇.Tr l) = 1 := by
      rw [← map_natCast (coeffToHecke F Dn), ← coeffToHeckeAway_algebraMap, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
    refine ⟨fun y => u ^ N * algebraMap (MvPolynomial (CoeffVariable Dn m) F.S.R) (CoeffRingAwayPrime F Dn) (MvPolynomial.C (c y)), ?_⟩
    calc x = (coeffToHeckeAway F Dn u ^ N * ((l : ℕ) : F.𝒜.𝔇.Tr l) ^ N) • x := by
          rw [← mul_pow, hv, one_pow, one_smul]
      _ = coeffToHeckeAway F Dn u ^ N • (((l : ℕ) : F.𝒜.𝔇.Tr l) ^ N • x) := mul_smul _ _ _
      _ = _ := by
          rw [hc, Finset.smul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [map_mul, map_pow, coeffToHeckeAway_algebraMap, coeffToHecke_C, mul_smul]
          rfl

end ChangeOfWeight.HeckePointOfKernel
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight.HeckePointOfKernel

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {A Δ Tp : Type}
  [CommRing A] [Algebra (OE E) A] [Monoid Δ] [One Tp] (F : FixedWeightSetting E m q k D U A Δ Tp) (Dn : ℕ → Set G)

theorem ptApp (ξ : OPt F.Z.R) (r : F.Z.R.R) : OPt.pt ξ r = ((ξ r : OE E) : Ql l) := rfl

theorem lNeZero : ((l : ℕ) : Ql l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero

def zPol (ξ : OPt F.Z.R) : MvPolynomial (CoeffVariable Dn m) F.S.R →+* Ql l :=
  ((OPt.pt ξ : F.Z.R.R →ₐ[OE E] Ql l) : F.Z.R.R →+* Ql l).comp (evCoef F Dn)

theorem zPol_l (ξ : OPt F.Z.R) : IsUnit (zPol F Dn ξ ((l : ℕ) : MvPolynomial (CoeffVariable Dn m) F.S.R)) := by
  rw [map_natCast]; exact isUnit_iff_ne_zero.2 lNeZero

def zLoc (ξ : OPt F.Z.R) : CoeffRingAwayPrime F Dn →+* Ql l := IsLocalization.Away.lift _ (zPol_l F Dn ξ)

theorem zLoc_alg (ξ : OPt F.Z.R) (p : MvPolynomial (CoeffVariable Dn m) F.S.R) :
    zLoc F Dn ξ (algebraMap _ (CoeffRingAwayPrime F Dn) p) = zPol F Dn ξ p :=
  IsLocalization.Away.lift_eq _ _ _

theorem kerLe (P : Ideal (F.𝒜.𝔇.Tr l)) [P.IsPrime] (ξ : OPt F.Z.R)
    (hker : ∀ p, coeffToHecke F Dn p ∈ P → ξ (evCoef F Dn p) = 0) :
    (⊥ : Ideal (F.𝒜.𝔇.Tr l ⧸ P)).comap ((Ideal.Quotient.mk P).comp (coeffToHeckeAway F Dn)) ≤ RingHom.ker (zLoc F Dn ξ) := by
  intro a ha
  rw [Ideal.mem_comap, Ideal.mem_bot] at ha
  rw [RingHom.mem_ker]
  obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective
    (Submonoid.powers ((l : ℕ) : MvPolynomial (CoeffVariable Dn m) F.S.R)) a
  obtain ⟨n, hn⟩ := s.2
  have hspec := IsLocalization.mk'_spec (CoeffRingAwayPrime F Dn) p s
  have h1 : coeffToHecke F Dn p ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← coeffToHeckeAway_algebraMap, ← hspec, map_mul]
    have : Ideal.Quotient.mk P (coeffToHeckeAway F Dn (IsLocalization.mk' (CoeffRingAwayPrime F Dn) p s)) = 0 := ha
    rw [map_mul, this]
    exact zero_mul (M₀ := F.𝒜.𝔇.Tr l ⧸ P) _
  have h2 := congrArg (zLoc F Dn ξ) hspec
  rw [map_mul, zLoc_alg, zLoc_alg] at h2
  have h3 : zPol F Dn ξ p = 0 := by
    simp only [zPol, RingHom.comp_apply]
    rw [RingHom.coe_coe, ptApp, hker p h1]; simp
  rw [h3, ← hn, map_pow, map_natCast] at h2
  exact (mul_eq_zero.1 h2).resolve_right (pow_ne_zero _ lNeZero)

end ChangeOfWeight.HeckePointOfKernel
end
end
