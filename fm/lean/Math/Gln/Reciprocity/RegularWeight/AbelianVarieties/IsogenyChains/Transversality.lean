import Gln.Reciprocity.RegularWeight.Lattices.Flags.FlagAdaptedLatticeBasis
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LevelStructures.AdjugateCorankOne
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.EtaleCountsAlongIsogenies
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.ChainsOverLocalRing
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.FrobeniusKernel
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HomomorphismBaseChange
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.MapInFrame
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyKernels.AdjointComputation
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModels.SubgroupSchemeMap
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.PlacesAndUnits
import Gln.Reciprocity.RegularWeight.ModuliSpaces.ExtremeCell.OrdinaryLocus
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.AdmissibleGeometricPoints
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.Defs
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModels.BaseSchemes
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HodgeBundleFrames
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.RelationCalculus
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.Degrees
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.SchemeCriteria
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LevelStructures.MovingMarkings
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.SpecialFibre
section
noncomputable section
namespace UnitaryVanishing
open Matrix CyclicChainProduct CyclicProductLinearAlgebra

theorem covZ : CovZ := by
  intro κ _ M _ _ _ _ r h p _ _ _ d A b₀ B hb hA hz hI hk1 hB hdet
  have L := FrobeniusVectorKernel.keyL hA (hz b₀ hb) hI hb
  let F : TrivSqZeroExt κ M →+* κ := (TrivSqZeroExt.fstHom κ κ M).toRingHom
  have hBF : F.mapMatrix B = A b₀ := hB
  have hdA : (A b₀).det = 0 := by
    rw [← hBF, ← RingHom.map_det, hdet, map_zero]
  have hsurj : ∀ y : Fin r → κ, ∃ x, FrobeniusVectorKernel.entrywiseFrobenius₂ p x = y := fun y =>
    ⟨fun i => (frobeniusEquiv κ p).symm (y i), by funext i; simp [FrobeniusVectorKernel.entrywiseFrobenius₂]⟩
  obtain ⟨y0, hy0, hAy0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdA
  obtain ⟨ζ, rfl⟩ := hsurj y0
  have hζ0 : ζ ≠ 0 := fun h0 => hy0 (by rw [h0, FrobeniusVectorKernel.frobeniusVec_zero])
  have hdζ : d b₀ *ᵥ ζ = 0 := L ζ (by rw [hAy0, mulVec_zero])
  have hspan : ∀ w, d b₀ *ᵥ w = 0 → ∃ t : κ, w = t • ζ := by
    intro w hw
    obtain ⟨v, hv⟩ := finrank_le_one_iff.1 hk1
    obtain ⟨c0, hc0⟩ := hv ⟨ζ, LinearMap.mem_ker.2 (by simpa using hdζ)⟩
    obtain ⟨c, hc⟩ := hv ⟨w, LinearMap.mem_ker.2 (by simpa using hw)⟩
    have e1 := congrArg Subtype.val hc0
    have e2 := congrArg Subtype.val hc
    simp only [SetLike.val_smul] at e1 e2
    have hyp375 : c0 ≠ 0 := by
      rintro rfl
      apply hζ0
      rw [← e1, zero_smul]
    refine ⟨c / c0, ?_⟩
    rw [← e2, ← e1, smul_smul, div_mul_cancel₀ _ hyp375]
  have hkerA : ∀ z, A b₀ *ᵥ z = 0 → ∃ t : κ, z = t • FrobeniusVectorKernel.entrywiseFrobenius₂ p ζ := by
    intro z hz0
    obtain ⟨x, rfl⟩ := hsurj z
    obtain ⟨t, rfl⟩ := hspan x (L x (by rw [hz0, mulVec_zero]))
    exact ⟨frobenius κ p t, FrobeniusVectorKernel.frobeniusVec_smul p t ζ⟩
  have hnr : ∀ y, A b₀ *ᵥ y ≠ ζ := by
    intro y hy
    obtain ⟨x, rfl⟩ := hsurj y
    obtain ⟨t, rfl⟩ := hspan x (L x (by rw [hy, hdζ]))
    apply hζ0
    rw [← hy, FrobeniusVectorKernel.frobeniusVec_smul, mulVec_smul, hAy0, smul_zero]
  obtain ⟨f, hfζ, hfr⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (p := LinearMap.range (A b₀).mulVecLin) (x := ζ) (by rintro ⟨y, hy⟩; exact hnr y hy) inferInstance
  let ρ : Fin r → κ := fun i => f (Pi.single i 1)
  have hρf : ∀ v, ρ ⬝ᵥ v = f v := by
    intro v
    conv_rhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : Pi.single i (v i) = v i • (Pi.single i (1 : κ) : Fin r → κ) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [this, map_smul, smul_eq_mul, mul_comm]
  have hρA : ∀ y, ρ ⬝ᵥ (A b₀ *ᵥ y) = 0 := by
    intro y
    rw [hρf]
    have hm := Submodule.mem_map_of_mem (f := f) (LinearMap.mem_range_self (A b₀).mulVecLin y)
    rw [hfr, Submodule.mem_bot] at hm
    simpa using hm
  have hρζ : ρ ⬝ᵥ ζ ≠ 0 := by rw [hρf]; exact hfζ
  refine ⟨?_, ρ, ?_, ?_⟩
  · have hmem : FrobeniusVectorKernel.entrywiseFrobenius₂ p ζ ∈ LinearMap.ker (A b₀).mulVecLin := LinearMap.mem_ker.2 (by simpa using hAy0)
    rw [finrank_eq_one_iff_of_nonzero' (⟨FrobeniusVectorKernel.entrywiseFrobenius₂ p ζ, hmem⟩ : LinearMap.ker (A b₀).mulVecLin)
      (fun h0 => hy0 (congrArg Subtype.val h0))]
    rintro ⟨z, hz⟩
    obtain ⟨t, rfl⟩ := hkerA z (by simpa using hz)
    exact ⟨t, rfl⟩
  · intro z hz0 hρz
    obtain ⟨t, rfl⟩ := hspan z hz0
    rw [dotProduct_smul, smul_eq_mul] at hρz
    rw [(mul_eq_zero.1 hρz).resolve_right hρζ, zero_smul]
  · intro z hzA
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hy0
    have hupd : ((A b₀).updateCol j ζ).det ≠ 0 := by
      intro h0
      obtain ⟨y, hy, hy'⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
      rw [CovectorLinearAlgebra.updateCol_mulVec'] at hy'
      by_cases hyj : y j = 0
      · rw [hyj, zero_smul, add_zero, ← hyj, Function.update_eq_self] at hy'
        obtain ⟨s, rfl⟩ := hkerA y hy'
        apply hy
        have : s * FrobeniusVectorKernel.entrywiseFrobenius₂ p ζ j = 0 := by simpa using hyj
        rw [(mul_eq_zero.1 this).resolve_right hj, zero_smul]
      · apply hnr (-(y j)⁻¹ • Function.update y j 0)
        rw [mulVec_smul, eq_neg_of_add_eq_zero_left hy', smul_neg, neg_smul, neg_neg, smul_smul,
          inv_mul_cancel₀ hyj, one_smul]
    let v := (A b₀).adjugate *ᵥ ζ
    have hv0 : v ≠ 0 := by
      intro h0
      apply hupd
      rw [← cramer_apply, cramer_eq_adjugate_mulVec]
      exact congrFun h0 j
    have hvA : A b₀ *ᵥ v = 0 := by
      simp only [v]
      rw [mulVec_mulVec, mul_adjugate, hdA, zero_smul, zero_mulVec]
    obtain ⟨s, hs⟩ := hkerA v hvA
    have hs0 : s ≠ 0 := by
      rintro rfl
      apply hv0
      rw [hs, zero_smul]
    let u : Fin r → TrivSqZeroExt κ M := B.adjugate *ᵥ fun i => TrivSqZeroExt.inl (ζ i)
    have hu : B *ᵥ u = 0 := by
      simp only [u]
      rw [mulVec_mulVec, mul_adjugate, hdet, zero_smul, zero_mulVec]
    have hadj : B.adjugate.map F = (A b₀).adjugate := by
      rw [← hBF]
      exact RingHom.map_adjugate F B
    have hufst : ∀ i, (u i).fst = v i := by
      intro i
      have := RingHom.map_mulVec F B.adjugate (fun i => TrivSqZeroExt.inl (ζ i)) i
      rw [hadj] at this
      simpa [F, Function.comp_def] using this
    have hρ' : ∀ i, ∑ k, ρ k * (B k i).fst = 0 := by
      intro i
      have := hρA (Pi.single i 1)
      rw [dotProduct_mulVec, dotProduct_single_one] at this
      rw [← this]
      simp only [vecMul, dotProduct]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hB]
      rfl
    have hcv := CovectorLinearAlgebra.cov_snd B u hu ρ hρ'
    simp only [hufst] at hcv
    obtain ⟨t, rfl⟩ := hkerA z hzA
    have hz' : t • FrobeniusVectorKernel.entrywiseFrobenius₂ p ζ = (t / s) • v := by rw [hs, smul_smul, div_mul_cancel₀ _ hs0]
    rw [hz', CovectorLinearAlgebra.cov_lin, hcv, smul_zero]

end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace CoordinateUniqueness
section
variable {R : Type} [CommRing R] {U : Type} [CommRing U] [Algebra R U] {V : Type} [AddCommGroup V] [Module R V]
  {ι : Type} [Fintype ι] [DecidableEq ι]
theorem coord_uniq (I : Ideal U) (β : Module.Basis ι R V) (c c' : ι → I)
    (h : ∑ b, c b ⊗ₜ[R] β b = ∑ b, c' b ⊗ₜ[R] β b) : c = c' := by
  funext i
  have := congrArg (fun z => TensorProduct.equivFinsuppOfBasisRight β z i) h
  simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
    TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, Module.Basis.repr_self,
    Finsupp.single_apply] at this
  simpa using this
end
section
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] (L : SplitPlaceIdempotents O W)
theorem isUnitAt_e_self (u : W) : L.IsUnitAtPlace u (L.e u) := by
  intro b' h
  classical
  obtain ⟨b, hb⟩ := L.e_sum
  have ho : ∀ v, ∃ c : O, v ≠ u → L.e u * L.e v = (L.l : O) * c := fun v => by
    by_cases hv : v = u
    · exact ⟨0, fun h => (h hv).elim⟩
    · obtain ⟨c, hc⟩ := L.e_orth u v (Ne.symm hv)
      exact ⟨c, fun _ => hc⟩
  choose c hc using ho
  apply L.e_ne u (b' + ∑ v ∈ Finset.univ.erase u, c v - b * L.e u)
  have h1 : L.e u * ∑ v, L.e v = L.e u * (1 + (L.l : O) * b) := by rw [hb]
  rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ u), h,
    Finset.sum_congr rfl (fun v hv => hc v (Finset.ne_of_mem_erase hv)), ← Finset.mul_sum] at h1
  linear_combination -h1
variable {T : Type} [CommRing T]
theorem chi_e (E : PlaceEmbeddings L T) (hl : (L.l : T) = 0) {u w : W} (h : u ≠ w) : E.χ u (L.e w) = 0 := by
  obtain ⟨b, hb⟩ := L.e_orth w u (Ne.symm h)
  have h1 : E.χ u (L.e w) * E.χ u (L.e u) = 0 := by
    rw [← map_mul, hb, map_mul, map_natCast, hl, zero_mul]
  exact (E.un u _ (isUnitAt_e_self L u)).mul_left_eq_zero.1 h1
theorem chi_pow (E : PlaceEmbeddings L T) (hl : (L.l : T) = 0) {u w : W} (h : u ≠ w) (n : ℕ) :
    E.χ u ((1 - L.e w) ^ n) = 1 := by
  rw [map_pow, map_sub, map_one, chi_e L E hl h, sub_zero, one_pow]
end
section
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {T : Type} [CommRing T]
theorem act_tau (hF : FrCalc) {E : PlaceEmbeddings L T} (w : W) {X : AbelianSchemeWithAction O T g} (F : Frm E X) (b : O) (I : Ideal T)
    (hI : I * I = ⊥) (c : W × Fin Rank.r → I) :
    Hom.app (End.h (X.i b)) _ (F.d.τ T I hI (∑ p, c p ⊗ₜ F.β p)) =
      F.d.τ T I hI (∑ p, (E.χ p.1 b • c p) ⊗ₜ F.β p) := by
  have hD := ((hF O W L g T E w).1 X X F F (End.h (X.i b))).1
  simp only [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨u, i⟩ := p
  rw [hD T I hI, F.eig b u i, ← TensorProduct.smul_tmul]
end
section
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] {L : SplitPlaceIdempotents O W} {g : ℕ}
  {κ : Type} [Field κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M]
  {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g}
theorem kE_app_end_comm (D : SquareZeroDeformation L X) (U : Type) [CommRing U] [Algebra (TrivSqZeroExt κ M) U] [Algebra κ U]
    [IsScalarTower κ (TrivSqZeroExt κ M) U] (b : O) (x : D.X'.X.P U) :
    SpecialFibreTangentEquiv.kE D U (Hom.app (End.h (D.X'.i b)) _ x) = Hom.app (End.h (D.X₀'.i b)) _ (SpecialFibreTangentEquiv.kE D U x) := by
  apply Subtype.ext
  rw [SpecialFibreTangentEquiv.kE_val_eq_comp, Hom.app_val, Hom.app_val, SpecialFibreTangentEquiv.kE_val_eq_comp, Category.assoc, D.isBaseChange₂.lin b, Category.assoc]
end
section
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M]
  [IsCentralScalar κ M] {E : PlaceEmbeddings L (TrivSqZeroExt κ M)} {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g}
theorem l_zero (hl : (L.l : κ) = 0) : (L.l : TrivSqZeroExt κ M) = 0 := by
  rw [← map_natCast (inT κ M), hl, map_zero]
theorem v_lin (K : LocalIsogenyCalculus) [Module.Finite κ M] (hl : (L.l : κ) = 0) (D : SquareZeroDeformation L X) : IsOrderLinearHom D.X'.i X.i D.τ.V := by
  have : Module.Finite κ (TrivSqZeroExt κ M) := Module.Finite.prod
  have : IsNoetherianRing (TrivSqZeroExt κ M) := isNoetherian_of_tower κ inferInstance
  exact ((K.tw O W L g (TrivSqZeroExt κ M) (l_zero hl)).2.2 1 X D.X' D.τ).2.1.1
theorem lift_tau (D : SquareZeroDeformation L X) (F : Frm E X) (w : W) (y : D.X₀'.X.P κ) (hy : L.KernelAtPlace w D.τ₀.V κ y) :
    ∃ (x : D.X'.X.P (TrivSqZeroExt κ M)) (c : W × Fin Rank.r → RingHom.ker (fsT κ M)),
      SpecialFibreTangentEquiv.kE D _ x = P.map D.X₀'.X (Algebra.ofId κ (TrivSqZeroExt κ M)) y ∧
      Hom.app D.τ.V _ x = F.d.τ (TrivSqZeroExt κ M) (RingHom.ker (fsT κ M)) UniversalTangentRing.ker_sq (∑ p, c p ⊗ₜ F.β p) := by
  classical
  obtain ⟨hV0, n, hn1, hn⟩ := hy
  obtain ⟨x, hx⟩ := SpecialFibreTangentEquiv.kE_surjective D (TrivSqZeroExt κ M) (P.map D.X₀'.X (Algebra.ofId κ _) y)
  have hn' : Hom.app (End.h (D.X₀'.i ((1 - L.e w) ^ n))) _ y = 0 := hn
  have hK : L.KernelAtPlace w D.τ₀.V _ (P.map D.X₀'.X (DualNumberIdealAndGroupGenerators.iota κ) y) := by
    refine ⟨by rw [TangentAnnihilationCoordinates.app_map, hV0, map_zero], n, by rw [← map_nsmul, hn1, map_zero], ?_⟩
    show Hom.app (End.h (D.X₀'.i ((1 - L.e w) ^ n))) _ _ = 0
    rw [TangentAnnihilationCoordinates.app_map, hn', map_zero]
  obtain ⟨z, hz⟩ := TangentAnnihilationCoordinates.v_tau (U := TrivSqZeroExt κ M) D w F.d ((Algebra.ofId κ _).comp (DualNumberIdealAndGroupGenerators.proj κ))
    (RingHom.ker (fsT κ M)) UniversalTangentRing.ker_sq (fun a ha => by simpa using ha) x (P.map D.X₀'.X (DualNumberIdealAndGroupGenerators.iota κ) y)
    (by rw [← TangentAnnihilationCoordinates.map_comp, ← SpecialFibreTangentEquiv.kE_val_eq_comp, hx]; congr 2) hK
  obtain ⟨c, rfl⟩ := TangentAnnihilationCoordinates.tensor_basis_sum (RingHom.ker (fsT κ M)) F.β z
  exact ⟨x, c, hx, hz.symm⟩
theorem exists_isVerschiebungTangentCoord (K : LocalIsogenyCalculus) (hF : FrCalc) [Module.Finite κ M] (hl : (L.l : κ) = 0) (D : SquareZeroDeformation L X) (F : Frm E X)
    (w : W) (y : D.X₀'.X.P κ) (hy : L.KernelAtPlace w D.τ₀.V κ y) : ∃ m, IsVerschiebungTangentCoord D F w y m := by
  classical
  obtain ⟨x, c, hx, hVx⟩ := lift_tau D F w y hy
  obtain ⟨-, n, -, hn⟩ := hy
  have hn' : Hom.app (End.h (D.X₀'.i ((1 - L.e w) ^ n))) _ y = 0 := hn
  have hx0 : Hom.app (End.h (D.X'.i ((1 - L.e w) ^ n))) _ x = 0 :=
    SpecialFibreTangentEquiv.kE_injective D _ (by rw [kE_app_end_comm, hx, TangentAnnihilationCoordinates.app_map, hn', map_zero, map_zero])
  have h1 : F.d.τ (TrivSqZeroExt κ M) (RingHom.ker (fsT κ M)) UniversalTangentRing.ker_sq (∑ p, (E.χ p.1 ((1 - L.e w) ^ n) • c p) ⊗ₜ F.β p) =
      F.d.τ (TrivSqZeroExt κ M) (RingHom.ker (fsT κ M)) UniversalTangentRing.ker_sq (∑ p, (0 : W × Fin Rank.r → RingHom.ker (fsT κ M)) p ⊗ₜ F.β p) := by
    have h3 := act_tau hF w F ((1 - L.e w) ^ n) (RingHom.ker (fsT κ M)) UniversalTangentRing.ker_sq c
    have h4 : Hom.app (End.h (X.i ((1 - L.e w) ^ n))) _ (Hom.app D.τ.V _ x) = 0 := by
      rw [← Hom.comp_app, ← v_lin K hl D ((1 - L.e w) ^ n), Hom.comp_app, hx0, map_zero]
    rw [← h3, ← hVx, h4]
    simp only [Pi.zero_apply, TensorProduct.zero_tmul, Finset.sum_const_zero, map_zero]
  have h2 := congrFun (CoordinateUniqueness.coord_uniq _ F.β _ _ (F.d.inj _ _ _ h1))
  have hc : ∀ u i, u ≠ w → c (u, i) = 0 := fun u i hu => by
    have := h2 (u, i)
    rwa [CoordinateUniqueness.chi_pow L E (l_zero hl) hu, one_smul] at this
  refine ⟨fun i => ((c (w, i) : TrivSqZeroExt κ M)).snd, x, by rw [← SpecialFibreTangentEquiv.kE_val_eq_comp, hx], ?_⟩
  rw [hVx]
  congr 1
  rw [Fintype.sum_prod_type, Finset.sum_eq_single w]
  · refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    apply Subtype.ext
    ext
    · exact (c (w, i)).2
    · rfl
  · intro u _ hu
    exact Finset.sum_eq_zero fun i _ => by rw [hc u i hu, TensorProduct.zero_tmul]
  · intro h
    exact (h (Finset.mem_univ w)).elim
end
section
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] {L : SplitPlaceIdempotents O W} {g : ℕ}
  {κ : Type} [Field κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M]
  {E : PlaceEmbeddings L (TrivSqZeroExt κ M)} {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g}
theorem sum_w [DecidableEq W] (F : Frm E X) (w : W) (a : Fin Rank.r → RingHom.ker (fsT κ M)) :
    ∑ i, a i ⊗ₜ F.β (w, i) = ∑ p, (if p.1 = w then a p.2 else 0) ⊗ₜ[TrivSqZeroExt κ M] F.β p := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single w]
  · simp
  · intro u _ hu
    simp only [hu, if_false]
    exact Finset.sum_eq_zero fun i _ => TensorProduct.zero_tmul _ _
  · intro h
    exact (h (Finset.mem_univ w)).elim
theorem isVerschiebungTangentCoord_unique (D : SquareZeroDeformation L X) (F : Frm E X) (w : W) (y : D.X₀'.X.P κ) (m m' : Fin Rank.r → M)
    (h : IsVerschiebungTangentCoord D F w y m) (h' : IsVerschiebungTangentCoord D F w y m') : m = m' := by
  classical
  obtain ⟨x, hx, hV⟩ := h
  obtain ⟨x', hx', hV'⟩ := h'
  have e : x = x' := TangentAnnihilationCoordinates.lift_uniq D x x' (by rw [hx, hx'])
  subst e
  rw [hV, sum_w, sum_w] at hV'
  have h2 := congrFun (CoordinateUniqueness.coord_uniq _ F.β _ _ (F.d.inj _ _ _ hV'))
  funext i
  have := h2 (w, i)
  simp only at this
  exact TrivSqZeroExt.inr_injective (congrArg Subtype.val this)
theorem inM_add (m m' : M) : (inM (m + m') : RingHom.ker (fsT κ M)) = inM m + inM m' :=
  Subtype.ext (TrivSqZeroExt.inr_add κ m m')
theorem kE_eq_map_ofId (D : SquareZeroDeformation L X) {x : D.X'.X.P (TrivSqZeroExt κ M)} {y : D.X₀'.X.P κ}
    (hx : x.1 ≫ D.k = (P.map D.X₀'.X (Algebra.ofId κ (TrivSqZeroExt κ M)) y).1) :
    SpecialFibreTangentEquiv.kE D _ x = P.map D.X₀'.X (Algebra.ofId κ (TrivSqZeroExt κ M)) y :=
  Subtype.ext (by rw [SpecialFibreTangentEquiv.kE_val_eq_comp, hx])
theorem isVerschiebungTangentCoord_add (D : SquareZeroDeformation L X) (F : Frm E X) (w : W) (y y' : D.X₀'.X.P κ) (m m' : Fin Rank.r → M)
    (h : IsVerschiebungTangentCoord D F w y m) (h' : IsVerschiebungTangentCoord D F w y' m') : IsVerschiebungTangentCoord D F w (y + y') (m + m') := by
  obtain ⟨x, hx, hV⟩ := h
  obtain ⟨x', hx', hV'⟩ := h'
  refine ⟨x + x', ?_, ?_⟩
  · rw [← SpecialFibreTangentEquiv.kE_val_eq_comp, map_add, kE_eq_map_ofId D hx, kE_eq_map_ofId D hx', ← map_add]
  · rw [map_add, hV, hV', ← map_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.add_apply, inM_add, TensorProduct.add_tmul]
end
section
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] {L : SplitPlaceIdempotents O W} {g : ℕ}
  {κ : Type} [Field κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M]
  {E : PlaceEmbeddings L (TrivSqZeroExt κ M)} {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g}
theorem gd_kerI_map_iota (D : SquareZeroDeformation L X) (F : Frm E X) (w : W) (y : D.X₀'.X.P κ) (m : Fin Rank.r → M) (l : M →ₗ[κ] κ)
    (h : IsVerschiebungTangentCoord D F w y m) (hl : ∀ i, l (m i) = 0) : SpecialFibreTangentEquiv.Gd D (linearFormKerIdeal l) (P.map D.X₀'.X (DualNumberIdealAndGroupGenerators.iota κ) y) := by
  obtain ⟨x, hx, hV⟩ := h
  intro A _ _ _ _ ψ hI x' hx'
  let φ : TrivSqZeroExt κ M →ₐ[TrivSqZeroExt κ M] A := Algebra.ofId _ A
  have e1 : SpecialFibreTangentEquiv.kE D A (P.map D.X'.X φ x) = P.map D.X₀'.X (φ.restrictScalars κ) (SpecialFibreTangentEquiv.kE D _ x) := by
    apply Subtype.ext
    rw [SpecialFibreTangentEquiv.kE_val_eq_comp]
    show (spm φ.toRingHom ≫ x.1) ≫ D.k = spm (φ.restrictScalars κ).toRingHom ≫ (SpecialFibreTangentEquiv.kE D _ x).1
    rw [SpecialFibreTangentEquiv.kE_val_eq_comp, Category.assoc]
    rfl
  have e : x' = P.map D.X'.X φ x := SpecialFibreTangentEquiv.kE_injective D A (by
    rw [hx', e1, kE_eq_map_ofId D hx, ← TangentAnnihilationCoordinates.map_comp, ← TangentAnnihilationCoordinates.map_comp,
      show ψ.comp (DualNumberIdealAndGroupGenerators.iota κ) = (φ.restrictScalars κ).comp (Algebra.ofId κ _) from Subsingleton.elim _ _])
  rw [e, TangentAnnihilationCoordinates.app_map, hV, map_sum (F.d.τ (TrivSqZeroExt κ M) (RingHom.ker (fsT κ M)) UniversalTangentRing.ker_sq), map_sum (P.map X.X φ)]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hb : (⊥ : Ideal A) * ⊥ = ⊥ := by simp
  rw [F.d.nat (TrivSqZeroExt κ M) A φ (RingHom.ker (fsT κ M)) ⊥ UniversalTangentRing.ker_sq hb (inM (m i)) 0 (F.β (w, i)) ?_,
    TensorProduct.zero_tmul, map_zero]
  show algebraMap (TrivSqZeroExt κ M) A (TrivSqZeroExt.inr (m i)) = 0
  apply hI
  show (TrivSqZeroExt.map l).toRingHom (TrivSqZeroExt.inr (m i)) = 0
  simp [hl i]
end
section
variable {κ : Type} [Field κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M]
theorem mul_inr' (a : TrivSqZeroExt κ M) (m : M) :
    a * TrivSqZeroExt.inr m = TrivSqZeroExt.inr (a.fst • m) := by
  ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul]
theorem sum_smul_inM_eq_inM_mvN (d : Matrix (Fin Rank.r) (Fin Rank.r) (TrivSqZeroExt κ M)) (m : Fin Rank.r → M) (k : Fin Rank.r) :
    ∑ i, d k i • inM (m i) = (inM (CyclicChainProduct.mvN (d.map (fsT κ M)) m k) : RingHom.ker (fsT κ M)) := by
  apply Subtype.ext
  simp only [Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul, inM, mul_inr']
  ext <;> simp [CyclicChainProduct.mvN, TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum]
end
section
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M]
  [IsCentralScalar κ M] {E : PlaceEmbeddings L (TrivSqZeroExt κ M)} {X Y : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g}
theorem isVerschiebungTangentCoord_app (K : LocalIsogenyCalculus) (hF : FrCalc) [Module.Finite κ M] (hl : (L.l : κ) = 0) (D : SquareZeroDeformation L X) (F : Frm E X)
    (w : W) (D' : SquareZeroDeformation L Y) (F' : Frm E Y) (ρ : Hom X.X Y.X) (ρ₀' : Hom D.X₀'.X D'.X₀'.X) (ρ' : Hom D.X'.X D'.X'.X)
    (hρ : IsOrderLinearHom X.i Y.i ρ) (hM : D.τ.Map D'.τ ρ ρ') (hk : Hom.m ρ' ≫ D'.k = D.k ≫ Hom.m ρ₀') (y : D.X₀'.X.P κ)
    (m : Fin Rank.r → M) (h : IsVerschiebungTangentCoord D F w y m) :
    IsVerschiebungTangentCoord D' F' w (Hom.app ρ₀' _ y) (CyclicChainProduct.mvN ((F.mat F' w ρ).map (fsT κ M)) m) := by
  have : Module.Finite κ (TrivSqZeroExt κ M) := Module.Finite.prod
  have : IsNoetherianRing (TrivSqZeroExt κ M) := isNoetherian_of_tower κ inferInstance
  have hcomm : Hom.comp ρ D.τ.V = Hom.comp D'.τ.V ρ' :=
    ((((K.tw O W L g (TrivSqZeroExt κ M) (CoordinateUniqueness.l_zero hl)).2.2 1 X D.X' D.τ).2.2.2.2.2.2.2 Y D'.X' D'.τ).2.2
      ρ ρ' hM).2.1
  obtain ⟨x, hx, hV⟩ := h
  have hD := (hF O W L g (TrivSqZeroExt κ M) E w).1 X Y F F' ρ
  refine ⟨Hom.app ρ' _ x, ?_, ?_⟩
  · rw [Hom.app_val, Category.assoc, hk, ← Category.assoc, hx, ← TangentAnnihilationCoordinates.app_map]
    rfl
  · rw [← Hom.comp_app, ← hcomm, Hom.comp_app, hV,
      map_sum (F.d.τ (TrivSqZeroExt κ M) (RingHom.ker (fsT κ M)) UniversalTangentRing.ker_sq), map_sum (Hom.app ρ _)]
    simp only [hD.1 (TrivSqZeroExt κ M) _ UniversalTangentRing.ker_sq, (hD.2.2 hρ).1, TensorProduct.tmul_sum,
      ← TensorProduct.smul_tmul]
    rw [← map_sum (F'.d.τ (TrivSqZeroExt κ M) (RingHom.ker (fsT κ M)) UniversalTangentRing.ker_sq), Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← TensorProduct.sum_tmul, sum_smul_inM_eq_inM_mvN]
end
end CoordinateUniqueness
theorem pointParameters_of_frameCalculus (K : IwahoriModel.LocalIsogenyCalculus) (hF : FrCalc) : PointParameters := by
  intro O _ _ _ _ _ W _ L g κ _ _ M _ _ _ _ _ hl E w X D F
  exact ⟨fun y hy => CoordinateUniqueness.exists_isVerschiebungTangentCoord K hF hl D F w y hy, fun y m m' h h' => CoordinateUniqueness.isVerschiebungTangentCoord_unique D F w y m m' h h',
    fun y y' m m' h h' => CoordinateUniqueness.isVerschiebungTangentCoord_add D F w y y' m m' h h', fun y m l h hm => CoordinateUniqueness.gd_kerI_map_iota D F w y m l h hm,
    fun Y D' F' ρ ρ₀' ρ' hρ hM hk y m h => CoordinateUniqueness.isVerschiebungTangentCoord_app K hF hl D F w D' F' ρ ρ₀' ρ' hρ hM hk y m h⟩
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace VerschiebungKernelMap
open SpecialFibreTangentEquiv DualNumberIdealAndGroupGenerators TangentGeneratorBound
section
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]
theorem pr_app_of_oLin {X Y : AbelianSchemeWithAction O κ g} (f : Hom X.X Y.X) (hf : IsOrderLinearHom X.i Y.i f) {w : W} {y : X.X.P κ}
    (h : L.IsPrimaryPoint X w y) : L.IsPrimaryPoint Y w (Hom.app f _ y) := by
  obtain ⟨n, h1, h2⟩ := h
  refine ⟨n, by rw [← map_nsmul, h1, map_zero], ?_⟩
  have := congrArg (fun φ => Hom.app φ _ y) (hf ((1 - L.e w) ^ n))
  simp only [orderActionOnPoints, Hom.comp_app] at h2 this ⊢
  rw [← this, h2, map_zero]
end
section
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]
  {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M]
theorem tanK_eq_kernelTangentSubmodule (hl : (L.l : κ) = 0) {X : AbelianSchemeWithAction O κ g} {Z : AbS κ g} (V : Hom X.X Z) (w : W) (d : X.X.Lie) :
    L.TangentKernelAt w X d V = kernelTangentSubmodule L V w d :=
  Submodule.ext fun v => (DifferentialTangentAction.mem_tangentKernelAt_iff L hl X d V w v).trans (mem_kernelTangentSubmodule V w d v).symm
theorem app_mem_verschiebung_kernel (K : LocalIsogenyCalculus) (hl : (L.l : κ) = 0) (w : W) {X Y : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} (D : SquareZeroDeformation L X) (D' : SquareZeroDeformation L Y)
    (ρ₀ : Hom D.X₀.X D'.X₀.X) (ρ₀' : Hom D.X₀'.X D'.X₀'.X) (hlin : IsOrderLinearHom D.X₀.i D'.X₀.i ρ₀)
    (hm : D.τ₀.Map D'.τ₀ ρ₀ ρ₀') (y : D.X₀'.X.P κ) (hy : L.KernelAtPlace w D.τ₀.V κ y) :
    L.KernelAtPlace w D'.τ₀.V κ (Hom.app ρ₀' _ y) := by
  have hs : D'.τ₀.σ = D.τ₀.σ := RingHom.ext fun z => by rw [D.τ₀.hσ, D'.τ₀.hσ]
  have oa : IsActionBaseChange D.τ₀.σ D.X₀ D.X₀' D.τ₀.gA := ⟨D.τ₀.bc, D.τ₀.lin⟩
  have ob : IsActionBaseChange D.τ₀.σ D'.X₀ D'.X₀' D'.τ₀.gA := ⟨hs ▸ D'.τ₀.bc, D'.τ₀.lin⟩
  have hlin' : IsOrderLinearHom D.X₀'.i D'.X₀'.i ρ₀' := DivisibilityAtPlaceDescent.orderLinear_baseChange oa ob hm hlin
  have hV : Hom.comp ρ₀ D.τ₀.V = Hom.comp D'.τ₀.V ρ₀' :=
    ((((K.tw O W L g κ hl).2.2 1 D.X₀ D.X₀' D.τ₀).2.2.2.2.2.2.2 D'.X₀ D'.X₀' D'.τ₀).2.2 ρ₀ ρ₀' hm).2.1
  refine ⟨?_, pr_app_of_oLin ρ₀' hlin' hy.2⟩
  have := congrArg (fun φ => Hom.app φ _ y) hV
  simp only [Hom.comp_app, hy.1, map_zero] at this
  exact this.symm
end
end VerschiebungKernelMap
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace TangentGeneratorsAnnihilated
open SpecialFibreTangentEquiv DualNumberIdealAndGroupGenerators TangentGeneratorBound VerschiebungKernelMap
section
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]
  {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M]
theorem gens (K : LocalIsogenyCalculus) (hl : (L.l : κ) = 0) (w : W) {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} (D : SquareZeroDeformation L X)
    (d : D.X₀'.X.Lie) (hrk : L.HasHeightAndDimension D.X₀) :
    ∃ G : Finset (D.X₀'.X.P κ), G.card + Module.finrank κ (L.TangentKernelAt w D.X₀' d D.τ₀.V) ≤ Rank.r ∧
    (∀ y ∈ G, L.KernelAtPlace w D.τ₀.V κ y) ∧ ∀ y, L.KernelAtPlace w D.τ₀.V κ y → y ∈ AddSubgroup.closure (G : Set (D.X₀'.X.P κ)) := by
  classical
  have hN : L.HasKernelDegreeAtPlace w D.τ₀.V Rank.r := by
    have := (((rank_calculus_of_localIsogenyCalculus K) O W L g κ hl D.X₀).2 hrk).2.2 w 1 D.X₀' D.τ₀
    simpa using this.2.1
  have fs := K.fs κ g D.X₀'.X d _ _ hN
  have : Finite (ptS L D.τ₀.V w) := fs.2.1
  haveI : Fact L.l.Prime := ⟨L.prime⟩
  have hk : ∀ h : ptS L D.τ₀.V w, L.l • h = 0 := fun h => Subtype.ext (by
    rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero]; exact kill_l K hl w D.τ₀ h.2)
  obtain ⟨e, bH, hcard, hgen⟩ := gens_ex L.l (ptS L D.τ₀.V w) hk
  let bT := Module.finBasis κ (kernelTangentSubmodule L D.τ₀.V w d)
  have hli : LinearIndependent κ (fun i => (bT i : d.V)) :=
    bT.linearIndependent.map' (kernelTangentSubmodule L D.τ₀.V w d).subtype (Submodule.ker_subtype _)
  have hob := OrdinaryTangentBound.ord_bound K hl w D.τ₀ hrk d _ hli (fun i => (bT i).2)
  have hes : e + Module.finrank κ (kernelTangentSubmodule L D.τ₀.V w d) ≤ Rank.r := by
    have h2 : L.l ^ (e + Module.finrank κ (kernelTangentSubmodule L D.τ₀.V w d)) ≤ L.l ^ Rank.r := by
      rw [pow_add, ← hcard]; exact hob
    exact (Nat.pow_le_pow_iff_right L.prime.one_lt).1 h2
  refine ⟨Finset.univ.image (fun i => (bH i : D.X₀'.X.P κ)), ?_, ?_, ?_⟩
  · rw [tanK_eq_kernelTangentSubmodule hl]
    refine le_trans (Nat.add_le_add_right ?_ _) hes
    exact (Finset.card_image_le).trans (by rw [Finset.card_univ, Fintype.card_fin])
  · intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    exact (bH i).2
  · intro y hy
    have := hgen ((AddSubgroup.closure (Finset.univ.image (fun i => (bH i : D.X₀'.X.P κ)) : Set (D.X₀'.X.P κ))).comap
      (ptS L D.τ₀.V w).subtype) (fun i => AddSubgroup.subset_closure (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i)))) ⟨y, hy⟩
    exact this
theorem kill (hl : (L.l : κ) = 0) (w : W) {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} (D : SquareZeroDeformation L X) (d : D.X₀'.X.Lie)
    (I : Ideal (TrivSqZeroExt κ M))
    (hP : ∀ y, L.KernelAtPlace w D.τ₀.V κ y → SpecialFibreTangentEquiv.Gd D I (AbS.P.map D.X₀'.X (iota κ) y))
    (hT : ∀ v ∈ L.TangentKernelAt w D.X₀' d D.τ₀.V, SpecialFibreTangentEquiv.Gd D I (tv d v)) : D.KillsTangentKernel w I := by
  intro A _ _ _ _ x x₁ ψ hI hx hK
  obtain ⟨v, hv⟩ := decomp d x₁
  have hy : L.KernelAtPlace w D.τ₀.V κ (P.map D.X₀'.X (proj κ) x₁) := kernelAt_map _ w (proj κ) hK
  have hvT : v ∈ L.TangentKernelAt w D.X₀' d D.τ₀.V := by
    rw [tanK_eq_kernelTangentSubmodule hl, mem_kernelTangentSubmodule]; intro h
    have e1 : tv d v = x₁ - P.map D.X₀'.X (iota κ) (P.map D.X₀'.X (proj κ) x₁) := eq_sub_of_add_eq' hv.symm
    have := ((IwahoriModel.AdelicLattices.LevelSubgroupIntegrality.isGrp_kernelAt_over_field L D.X₀' w D.τ₀.V) (DualNumber κ)).2 _ _ hK (kernelAt_map _ w (iota κ) hy)
    rw [← e1] at this; exact this
  have hmem := isCompatibleDualPoint_add D I (hP _ hy) (hT v hvT)
  rw [← hv] at hmem
  exact (cond_iff D I x₁).2 hmem A x ψ hI hx
end
end TangentGeneratorsAnnihilated
open TangentGeneratorsAnnihilated VerschiebungKernelMap in
theorem xiG_of (K : IwahoriModel.LocalIsogenyCalculus) (rk : IwahoriModel.RkCalc) : XiG := by
  intro O _ _ _ _ _ W _ L g κ _ _ M _ _ _ _ _ hl w X D d hrk
  exact ⟨gens K hl w D d hrk, IwahoriModel.FrobeniusKernelOrder.kernelAt_isGrp L D.X₀' w D.τ₀.V,
    fun Y D' ρ₀ ρ₀' hlin hm y hy => app_mem_verschiebung_kernel K hl w D D' ρ₀ ρ₀' hlin hm y hy,
    fun I hP hT => kill hl w D d I hP hT⟩
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct Matrix
noncomputable section
namespace UnitaryVanishing
namespace TangentBaseChange
section
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS

theorem tangent_baseChange_comp {T T' T'' : Type} [CommRing T] [CommRing T'] [CommRing T''] (φ : T →+* T') (φ' : T' →+* T'')
    {g : ℕ} {X : AbS T g} {X' : AbS T' g} {X'' : AbS T'' g} (d : X.Lie) (d' : X'.Lie) (d'' : X''.Lie)
    (a : X'.A ⟶ X.A) (a' : X''.A ⟶ X'.A) {I : Type} (f : I → d.V) (f' : I → d'.V) (f'' : I → d''.V)
    (h1 : IsTangentBaseChange φ d d' a f f') (h2 : IsTangentBaseChange φ' d' d'' a' f' f'') : IsTangentBaseChange (φ'.comp φ) d d'' (a' ≫ a) f f'' := by
  intro A _ _ J h x j
  let _ : Algebra T' A := ((algebraMap T'' A).comp φ').toAlgebra
  have e2 := h2 A J h x j
  have e1 := h1 A J h x j
  rw [← Category.assoc, e2]
  exact e1

theorem tau_inst {T : Type} [CommRing T] {g : ℕ} {X : AbS T g} (d : X.Lie) (A : Type) [CommRing A]
    (i1 i2 : Algebra T A) (e : i1 = i2) (J : Ideal A) (h : J * J = ⊥) (x : J) (v : d.V) :
    (letI := i1; d.τ A J h (x ⊗ₜ v)).1 = (letI := i2; d.τ A J h (x ⊗ₜ v)).1 := by
  subst e; rfl

theorem tangent_baseChange_id {T : Type} [CommRing T] {g : ℕ} {X : AbS T g} (d : X.Lie) {I : Type} (f : I → d.V) :
    IsTangentBaseChange (RingHom.id T) d d (𝟙 _) f f := by
  intro A _ inst J h x j
  have e : inst = ((algebraMap T A).comp (RingHom.id T)).toAlgebra := Algebra.algebra_ext _ _ (fun r => rfl)
  exact (Category.comp_id _).trans (tau_inst d A inst _ e J h x (f j))

end
section
open IwahoriModel (Rank)
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel UnitaryCusps.DifferentialBaseChangeFrame
variable [Rank] {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type}
  [Fintype W] {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M]
  [IsCentralScalar κ M] [Module.Finite κ M]
  (hB : FrB) (hl : (L.l : κ) = 0) (p : ℕ) [Fact p.Prime] [CharP κ p] (hp : p = L.l) (E : PlaceEmbeddings L (TrivSqZeroExt κ M))

theorem natCast_prime_trivSqZeroExt_eq_zero (hl : (L.l : κ) = 0) : (L.l : TrivSqZeroExt κ M) = 0 :=
  TrivSqZeroExt.ext (by simp [hl]) (by simp)

include hl hp in
theorem sig_eq {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} (D : SquareZeroDeformation L X) : D.τ₀.σ = frobenius κ p :=
  RingHom.ext fun y => by rw [D.τ₀.hσ, frobenius_def, hp, pow_one]

include hl hp in
theorem specialFibre_frobenius_baseChange {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} (D : SquareZeroDeformation L X) : IsActionBaseChange (frobenius κ p) D.X₀ D.X₀' D.τ₀.gA := by
  rw [← sig_eq hl p hp D]; exact ⟨D.τ₀.bc, D.τ₀.lin⟩

def specialFibreFrame (X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g) (D : SquareZeroDeformation L X) (F : Frm E X) : Frm (E.map (fsT κ M)) D.X₀ :=
  Classical.choose ((hB O W L g _ κ (fsT κ M) E (E.map (fsT κ M))).2 (fun _ _ => rfl) X D.X₀ D.e₀ F D.bc₀).1

theorem specialFibreFrame_isBaseChange (X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g) (D : SquareZeroDeformation L X) (F : Frm E X) :
    IsFrameBaseChange (fsT κ M) F (specialFibreFrame hB E X D F) D.e₀ :=
  Classical.choose_spec ((hB O W L g _ κ (fsT κ M) E (E.map (fsT κ M))).2 (fun _ _ => rfl) X D.X₀ D.e₀ F D.bc₀).1

def frobeniusTwistFrame (X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g) (D : SquareZeroDeformation L X) (F : Frm E X) : Frm (E.map (fsT κ M)) D.X₀' :=
  Classical.choose ((hB O W L g κ κ (frobenius κ p) (E.map (fsT κ M)) (E.map (fsT κ M))).2
    ((hB O W L g κ κ (frobenius κ p) (E.map (fsT κ M)) (E.map (fsT κ M))).1 hl) D.X₀ D.X₀' D.τ₀.gA
    (specialFibreFrame hB E X D F) (specialFibre_frobenius_baseChange hl p hp D)).1

theorem frobeniusTwistFrame_isBaseChange (X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g) (D : SquareZeroDeformation L X) (F : Frm E X) :
    IsFrameBaseChange (frobenius κ p) (specialFibreFrame hB E X D F) (frobeniusTwistFrame hB hl p hp E X D F) D.τ₀.gA :=
  Classical.choose_spec ((hB O W L g κ κ (frobenius κ p) (E.map (fsT κ M)) (E.map (fsT κ M))).2
    ((hB O W L g κ κ (frobenius κ p) (E.map (fsT κ M)) (E.map (fsT κ M))).1 hl) D.X₀ D.X₀' D.τ₀.gA
    (specialFibreFrame hB E X D F) (specialFibre_frobenius_baseChange hl p hp D)).1

include hB hl in
theorem emb_in : ∀ u b, E.χ u b = inT κ M ((E.map (fsT κ M)).χ u b) :=
  (hB O W L 0 κ (TrivSqZeroExt κ M) (inT κ M) (E.map (fsT κ M)) E).1 (natCast_prime_trivSqZeroExt_eq_zero hl)

def constantTwistFrame (X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g) (D : SquareZeroDeformation L X) (F : Frm E X) : Frm E D.X' :=
  Classical.choose ((hB O W L g κ (TrivSqZeroExt κ M) (inT κ M) (E.map (fsT κ M)) E).2 (emb_in hB hl E) D.X₀' D.X' D.k
    (frobeniusTwistFrame hB hl p hp E X D F) D.isBaseChange₂).1

theorem constantTwistFrame_isBaseChange (X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g) (D : SquareZeroDeformation L X) (F : Frm E X) :
    IsFrameBaseChange (inT κ M) (frobeniusTwistFrame hB hl p hp E X D F) (constantTwistFrame hB hl p hp E X D F) D.k :=
  Classical.choose_spec ((hB O W L g κ (TrivSqZeroExt κ M) (inT κ M) (E.map (fsT κ M)) E).2 (emb_in hB hl E) D.X₀'
    D.X' D.k (frobeniusTwistFrame hB hl p hp E X D F) D.isBaseChange₂).1

def verschiebungFrameMatrix (w : W) (X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g) (D : SquareZeroDeformation L X) (F : Frm E X) :
    Matrix (Fin Rank.r) (Fin Rank.r) (TrivSqZeroExt κ M) := (constantTwistFrame hB hl p hp E X D F).mat F w D.τ.V

end
section
open IwahoriModel (Rank)
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel UnitaryCusps.DifferentialBaseChangeFrame TangentBaseChange 
variable [Rank] {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type}
  [Fintype W] {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M]
  [IsCentralScalar κ M] [Module.Finite κ M]
  (K : LocalIsogenyCalculus) (hB : FrB) (hl : (L.l : κ) = 0) (p : ℕ) [Fact p.Prime] [CharP κ p] (hp : p = L.l)
  (E : PlaceEmbeddings L (TrivSqZeroExt κ M))
include K hl hp

theorem oLinear_specialFibre {X Y : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} {D : SquareZeroDeformation L X} {D' : SquareZeroDeformation L Y} {ρ : Hom X.X Y.X}
    {ρ₀ : Hom D.X₀.X D'.X₀.X} (hρ : IsOrderLinearHom X.i Y.i ρ) (h : Hom.m ρ₀ ≫ D'.e₀ = D.e₀ ≫ Hom.m ρ) :
    IsOrderLinearHom D.X₀.i D'.X₀.i ρ₀ := by
  have : Module.Finite κ (TrivSqZeroExt κ M) := Module.Finite.prod
  have : IsNoetherianRing (TrivSqZeroExt κ M) := isNoetherian_of_tower κ inferInstance
  exact (((K.bc O W L g (TrivSqZeroExt κ M) κ (fsT κ M)).2 X Y X D.X₀ D'.X₀ D.X₀ D.e₀ D'.e₀ D.e₀ D.bc₀ D'.bc₀
    D.bc₀).2.2 ρ ρ₀ h).1 hρ

theorem oLinear_specialFibre_twist {X Y : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} {D : SquareZeroDeformation L X} {D' : SquareZeroDeformation L Y} {ρ₀ : Hom D.X₀.X D'.X₀.X}
    {ρ₀' : Hom D.X₀'.X D'.X₀'.X} (hρ : IsOrderLinearHom D.X₀.i D'.X₀.i ρ₀) (hm : D.τ₀.Map D'.τ₀ ρ₀ ρ₀') :
    IsOrderLinearHom D.X₀'.i D'.X₀'.i ρ₀' :=
  (((K.bc O W L g κ κ (frobenius κ p)).2 D.X₀ D'.X₀ D.X₀ D.X₀' D'.X₀' D.X₀' D.τ₀.gA D'.τ₀.gA D.τ₀.gA
    (specialFibre_frobenius_baseChange hl p hp D) (specialFibre_frobenius_baseChange hl p hp D') (specialFibre_frobenius_baseChange hl p hp D)).2.2 ρ₀ ρ₀' hm).1 hρ

theorem oLinear_deformation_twist {X Y : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} {D : SquareZeroDeformation L X} {D' : SquareZeroDeformation L Y} {ρ₀' : Hom D.X₀'.X D'.X₀'.X}
    {ρ' : Hom D.X'.X D'.X'.X} (hρ : IsOrderLinearHom D.X₀'.i D'.X₀'.i ρ₀') (hk : Hom.m ρ' ≫ D'.k = D.k ≫ Hom.m ρ₀') :
    IsOrderLinearHom D.X'.i D'.X'.i ρ' := by
  have : Module.Finite κ (TrivSqZeroExt κ M) := Module.Finite.prod
  have : IsNoetherianRing (TrivSqZeroExt κ M) := isNoetherian_of_tower κ inferInstance
  exact (((K.bc O W L g κ (TrivSqZeroExt κ M) (inT κ M)).2 D.X₀' D'.X₀' D.X₀' D.X' D'.X' D.X' D.k D'.k D.k D.isBaseChange₂
    D'.isBaseChange₂ D.isBaseChange₂).2.2 ρ₀' ρ' hk).1 hρ

theorem oLinear_verschiebung_sqZero {X X' : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} (τ : L.FrobeniusTwistData₃ 1 X X') : IsOrderLinearHom X'.i X.i τ.V := by
  have : Module.Finite κ (TrivSqZeroExt κ M) := Module.Finite.prod
  have : IsNoetherianRing (TrivSqZeroExt κ M) := isNoetherian_of_tower κ inferInstance
  exact ((K.tw O W L g (TrivSqZeroExt κ M) (natCast_prime_trivSqZeroExt_eq_zero hl)).2.2 1 X X' τ).2.1.1

theorem oLinear_verschiebung {X X' : AbelianSchemeWithAction O κ g} (τ : L.FrobeniusTwistData₃ 1 X X') : IsOrderLinearHom X'.i X.i τ.V :=
  ((K.tw O W L g κ hl).2.2 1 X X' τ).2.1.1

theorem comp_verschiebung_eq_verschiebung_comp {X Y : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} (D : SquareZeroDeformation L X) (D' : SquareZeroDeformation L Y) (ρ : Hom X.X Y.X)
    (ρ' : Hom D.X'.X D'.X'.X) (hm : D.τ.Map D'.τ ρ ρ') : Hom.comp ρ D.τ.V = Hom.comp D'.τ.V ρ' := by
  have : Module.Finite κ (TrivSqZeroExt κ M) := Module.Finite.prod
  have : IsNoetherianRing (TrivSqZeroExt κ M) := isNoetherian_of_tower κ inferInstance
  exact ((((K.tw O W L g (TrivSqZeroExt κ M) (natCast_prime_trivSqZeroExt_eq_zero hl)).2.2 1 X D.X' D.τ).2.2.2.2.2.2.2 Y D'.X' D'.τ).2.2 ρ ρ' hm).2.1

end
end TangentBaseChange
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct Matrix
noncomputable section
namespace UnitaryVanishing
namespace VerschiebungMatrixFunctoriality
section
open IwahoriModel (Rank)
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel UnitaryCusps.DifferentialBaseChangeFrame TangentBaseChange 
variable [Rank] {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type}
  [Fintype W] {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M]
  [IsCentralScalar κ M] [Module.Finite κ M]
  (K : LocalIsogenyCalculus) (hB : FrB) (hl : (L.l : κ) = 0) (p : ℕ) [Fact p.Prime] [CharP κ p] (hp : p = L.l)
  (E : PlaceEmbeddings L (TrivSqZeroExt κ M))
include K hl hp

theorem frameMatrix_verschiebung_natural (X Y : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g) (D : SquareZeroDeformation L X) (D' : SquareZeroDeformation L Y) (F : Frm E X) (F' : Frm E Y)
    (ρ : Hom X.X Y.X) (ρ₀ : Hom D.X₀.X D'.X₀.X) (ρ₀' : Hom D.X₀'.X D'.X₀'.X) (ρ' : Hom D.X'.X D'.X'.X)
    (hρ : IsOrderLinearHom X.i Y.i ρ) (h0 : Hom.m ρ₀ ≫ D'.e₀ = D.e₀ ≫ Hom.m ρ) (hm0 : D.τ₀.Map D'.τ₀ ρ₀ ρ₀')
    (hm : D.τ.Map D'.τ ρ ρ') (hk : Hom.m ρ' ≫ D'.k = D.k ≫ Hom.m ρ₀') (w : W) :
    IsOrderLinearHom D.X₀.i D'.X₀.i ρ₀ ∧
    (frobeniusTwistFrame hB hl p hp E X D F).mat (frobeniusTwistFrame hB hl p hp E Y D' F') w ρ₀' =
      ((F.mat F' w ρ).map (fsT κ M)).map (frobenius κ p) ∧
    F.mat F' w ρ * verschiebungFrameMatrix hB hl p hp E w X D F =
      verschiebungFrameMatrix hB hl p hp E w Y D' F' * (((F.mat F' w ρ).map (fsT κ M)).map (frobenius κ p)).map (inT κ M) := by
  have l0 := oLinear_specialFibre K hl p hp hρ h0
  have h5 : (specialFibreFrame hB E X D F).mat (specialFibreFrame hB E Y D' F') w ρ₀ = (F.mat F' w ρ).map (fsT κ M) :=
    ((hB O W L g _ κ (fsT κ M) E (E.map (fsT κ M))).2 (fun _ _ => rfl) X D.X₀ D.e₀ F D.bc₀).2 (specialFibreFrame hB E X D F) Y
      D'.X₀ D'.e₀ F' (specialFibreFrame hB E Y D' F') ρ ρ₀ w D'.bc₀ (specialFibreFrame_isBaseChange hB E X D F) (specialFibreFrame_isBaseChange hB E Y D' F') h0
  have h4 : (frobeniusTwistFrame hB hl p hp E X D F).mat (frobeniusTwistFrame hB hl p hp E Y D' F') w ρ₀' =
      ((specialFibreFrame hB E X D F).mat (specialFibreFrame hB E Y D' F') w ρ₀).map (frobenius κ p) :=
    ((hB O W L g κ κ (frobenius κ p) (E.map (fsT κ M)) (E.map (fsT κ M))).2
      ((hB O W L g κ κ (frobenius κ p) (E.map (fsT κ M)) (E.map (fsT κ M))).1 hl) D.X₀ D.X₀' D.τ₀.gA
      (specialFibreFrame hB E X D F) (specialFibre_frobenius_baseChange hl p hp D)).2 (frobeniusTwistFrame hB hl p hp E X D F) D'.X₀ D'.X₀' D'.τ₀.gA (specialFibreFrame hB E Y D' F')
      (frobeniusTwistFrame hB hl p hp E Y D' F') ρ₀ ρ₀' w (specialFibre_frobenius_baseChange hl p hp D') (frobeniusTwistFrame_isBaseChange hB hl p hp E X D F) (frobeniusTwistFrame_isBaseChange hB hl p hp E Y D' F') hm0
  have h3 : (constantTwistFrame hB hl p hp E X D F).mat (constantTwistFrame hB hl p hp E Y D' F') w ρ' =
      ((frobeniusTwistFrame hB hl p hp E X D F).mat (frobeniusTwistFrame hB hl p hp E Y D' F') w ρ₀').map (inT κ M) :=
    ((hB O W L g κ (TrivSqZeroExt κ M) (inT κ M) (E.map (fsT κ M)) E).2 (emb_in hB hl E) D.X₀' D.X' D.k
      (frobeniusTwistFrame hB hl p hp E X D F) D.isBaseChange₂).2 (constantTwistFrame hB hl p hp E X D F) D'.X₀' D'.X' D'.k (frobeniusTwistFrame hB hl p hp E Y D' F')
      (constantTwistFrame hB hl p hp E Y D' F') ρ₀' ρ' w D'.isBaseChange₂ (constantTwistFrame_isBaseChange hB hl p hp E X D F) (constantTwistFrame_isBaseChange hB hl p hp E Y D' F') hk
  refine ⟨l0, by rw [h4, h5], ?_⟩
  have l1 := oLinear_deformation_twist K hl p hp (oLinear_specialFibre_twist K hl p hp l0 hm0) hk
  unfold verschiebungFrameMatrix
  rw [← mat_comp (constantTwistFrame hB hl p hp E X D F) F F' w ρ D.τ.V (oLinear_verschiebung_sqZero K hl p hp D.τ), comp_verschiebung_eq_verschiebung_comp K hl p hp D D' ρ ρ' hm,
    mat_comp (constantTwistFrame hB hl p hp E X D F) (constantTwistFrame hB hl p hp E Y D' F') F' w D'.τ.V ρ' l1, h3, h4, h5]

theorem dets (X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g) (D : SquareZeroDeformation L X) (F : Frm E X) (w : W)
    (Y' : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g) (τ : L.FrobeniusTwistData₃ 1 X Y') (δ : TrivSqZeroExt κ M) (hδ : IsDifferentialDetAt E w τ.V δ) :
    Associated δ (verschiebungFrameMatrix hB hl p hp E w X D F).det := by
  have : Module.Finite κ (TrivSqZeroExt κ M) := Module.Finite.prod
  have : IsNoetherianRing (TrivSqZeroExt κ M) := isNoetherian_of_tower κ inferInstance
  obtain ⟨θ, hiso, hlin, -, -, hV⟩ := ((K.tw O W L g (TrivSqZeroExt κ M) (natCast_prime_trivSqZeroExt_eq_zero hl)).2.2 1 X D.X' D.τ).2.2.2.2.1 Y' τ
  obtain ⟨ψ, h1, -⟩ := IwahoriModel.ModuliPoints.ClosedPointObjects.inv_hom θ hiso
  obtain ⟨F1, F2, rfl⟩ := hδ
  have hu : IsUnit ((constantTwistFrame hB hl p hp E X D F).mat F1 w θ).det := by
    have e : F1.mat (constantTwistFrame hB hl p hp E X D F) w ψ * (constantTwistFrame hB hl p hp E X D F).mat F1 w θ = 1 := by
      rw [← mat_comp _ _ _ w ψ θ hlin, h1, mat_id]
    have := congrArg Matrix.det e
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, by rw [mul_comm]; exact this⟩
  unfold verschiebungFrameMatrix
  rw [← hV, mat_comp (constantTwistFrame hB hl p hp E X D F) F1 F w τ.V θ hlin, Matrix.det_mul]
  exact (isDifferentialDetAt_assoc w τ.V (oLinear_verschiebung_sqZero K hl p hp τ) _ _ ⟨F1, F2, rfl⟩ ⟨F1, F, rfl⟩).trans (associated_mul_unit_right _ _ hu)

end
section
open IwahoriModel (Rank)
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel UnitaryCusps.DifferentialBaseChangeFrame TangentBaseChange 
variable [Rank] {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type}
  [Fintype W] {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M]
  [IsCentralScalar κ M] [Module.Finite κ M]
  (K : LocalIsogenyCalculus) (hB : FrB) (hl : (L.l : κ) = 0) (p : ℕ) [Fact p.Prime] [CharP κ p] (hp : p = L.l)
  (E : PlaceEmbeddings L (TrivSqZeroExt κ M))

theorem object_baseChange_id (X : AbelianSchemeWithAction O κ g) : IsActionBaseChange (RingHom.id κ) X X (Hom.m (Hom.id X.X)) :=
  ⟨UnitaryShimuraModels.ShimuraModelExistence.isBaseChange_id_of_isIso (Hom.id X.X) (by show IsIso (𝟙 _); infer_instance), fun b => by
    show _ ≫ 𝟙 _ = 𝟙 _ ≫ _; simp⟩

theorem verschiebungFrameMatrix_map_fst (X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g) (D : SquareZeroDeformation L X) (F : Frm E X) (w : W) :
    (verschiebungFrameMatrix hB hl p hp E w X D F).map TrivSqZeroExt.fst = (frobeniusTwistFrame hB hl p hp E X D F).mat (specialFibreFrame hB E X D F) w D.τ₀.V := by
  obtain ⟨G1, hG1⟩ := ((hB O W L g (TrivSqZeroExt κ M) κ (fsT κ M) E (E.map (fsT κ M))).2 (fun _ _ => rfl) D.X'
    D.X₀' D.s (constantTwistFrame hB hl p hp E X D F) D.baseChangeStatement₂).1
  have m1 : G1.mat (specialFibreFrame hB E X D F) w D.τ₀.V = ((constantTwistFrame hB hl p hp E X D F).mat F w D.τ.V).map (fsT κ M) :=
    ((hB O W L g (TrivSqZeroExt κ M) κ (fsT κ M) E (E.map (fsT κ M))).2 (fun _ _ => rfl) D.X' D.X₀' D.s
      (constantTwistFrame hB hl p hp E X D F) D.baseChangeStatement₂).2 G1 X D.X₀ D.e₀ F (specialFibreFrame hB E X D F) D.τ.V D.τ₀.V w D.bc₀ hG1
      (specialFibreFrame_isBaseChange hB E X D F) D.sV.symm
  have hc : IsFrameBaseChange (RingHom.id κ) (frobeniusTwistFrame hB hl p hp E X D F) G1 (Hom.m (Hom.id D.X₀'.X)) := by
    have h := tangent_baseChange_comp (inT κ M) (fsT κ M) _ _ G1.d D.k D.s _ _ G1.β (constantTwistFrame_isBaseChange hB hl p hp E X D F) hG1
    have e1 : (fsT κ M).comp (inT κ M) = RingHom.id κ := RingHom.ext fun _ => rfl
    rw [e1, D.sk] at h
    exact h
  have hid : IsFrameBaseChange (RingHom.id κ) (frobeniusTwistFrame hB hl p hp E X D F) (frobeniusTwistFrame hB hl p hp E X D F) (Hom.m (Hom.id D.X₀'.X)) :=
    tangent_baseChange_id _ _
  have m2 : (frobeniusTwistFrame hB hl p hp E X D F).mat G1 w (Hom.id _) =
      ((frobeniusTwistFrame hB hl p hp E X D F).mat (frobeniusTwistFrame hB hl p hp E X D F) w (Hom.id _)).map (RingHom.id κ) :=
    ((hB O W L g κ κ (RingHom.id κ) (E.map (fsT κ M)) (E.map (fsT κ M))).2 (fun _ _ => rfl) D.X₀' D.X₀' _
      (frobeniusTwistFrame hB hl p hp E X D F) (object_baseChange_id D.X₀')).2 (frobeniusTwistFrame hB hl p hp E X D F) D.X₀' D.X₀' _ (frobeniusTwistFrame hB hl p hp E X D F) G1
      (Hom.id _) (Hom.id _) w (object_baseChange_id D.X₀') hid hc rfl
  rw [mat_id] at m2
  have m3 := mat_comp (frobeniusTwistFrame hB hl p hp E X D F) G1 (specialFibreFrame hB E X D F) w D.τ₀.V (Hom.id _) (orderLinear_id₃ _)
  rw [hom_comp_id, m2] at m3
  unfold verschiebungFrameMatrix
  rw [m3, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, m1]
  rfl

include K in
theorem finrank_eq_finrank_ker_verschiebungFrameMatrix (hF : FrCalc) (X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g) (D : SquareZeroDeformation L X) (F : Frm E X) (w : W) :
    Module.finrank κ (L.TangentKernelAt w D.X₀' (frobeniusTwistFrame hB hl p hp E X D F).d D.τ₀.V) =
      Module.finrank κ (LinearMap.ker ((verschiebungFrameMatrix hB hl p hp E w X D F).map TrivSqZeroExt.fst).mulVecLin) := by
  rw [verschiebungFrameMatrix_map_fst hB hl p hp E X D F w]
  exact (TangentKernelRank.finrank_ker hl (fun u => IwahoriModel.PlacesAboveResidueChar.unitAt_idempotent L u) hF _ _ w D.τ₀.V (oLinear_verschiebung K hl p hp D.τ₀)).symm

end
section
open IwahoriModel (Rank)
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
variable [Rank] {κ : Type} [Field κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M]
  [IsCentralScalar κ M]

theorem coef_ker (l : M →ₗ[κ] κ) (B : Matrix (Fin Rank.r) (Fin Rank.r) (TrivSqZeroExt κ M)) (z : Fin Rank.r → κ)
    (hz : B.map TrivSqZeroExt.fst *ᵥ z = 0) (k : Fin Rank.r) (hk : l (∑ i, z i • (B k i).snd) = 0) :
    (∑ i, B k i * TrivSqZeroExt.inl (z i)) ∈ linearFormKerIdeal l := by
  have h1 := congrFun hz k
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at h1
  show alT l _ = 0
  ext
  · simpa [TrivSqZeroExt.fst_sum] using h1
  · simpa [TrivSqZeroExt.snd_sum, op_smul_eq_smul, mul_comm] using hk

section
open TangentBaseChange SpecialFibreTangentEquiv TangentKernelRank UnitaryCusps.DifferentialBaseChangeFrame
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type}
  [Fintype W] {L : SplitPlaceIdempotents O W} {g : ℕ} [Module.Finite κ M]
  (K : LocalIsogenyCalculus) (hB : FrB) (hl : (L.l : κ) = 0) (p : ℕ) [Fact p.Prime] [CharP κ p] (hp : p = L.l)
  (E : PlaceEmbeddings L (TrivSqZeroExt κ M))

theorem kE_tau_tmul_constantTwistFrame (X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g) (D : SquareZeroDeformation L X) (F : Frm E X) (A : Type) [CommRing A]
    [Algebra (TrivSqZeroExt κ M) A] [Algebra κ A] [IsScalarTower κ (TrivSqZeroExt κ M) A] (J : Ideal A)
    (hJ : J * J = ⊥) (c : J) (j : W × Fin Rank.r) :
    kE D A ((constantTwistFrame hB hl p hp E X D F).d.τ A J hJ (c ⊗ₜ (constantTwistFrame hB hl p hp E X D F).β j)) =
      (frobeniusTwistFrame hB hl p hp E X D F).d.τ A J hJ (c ⊗ₜ (frobeniusTwistFrame hB hl p hp E X D F).β j) := by
  apply Subtype.ext
  rw [kE_val_eq_comp]
  have e : (((algebraMap (TrivSqZeroExt κ M) A).comp (inT κ M)).toAlgebra : Algebra κ A) = ‹Algebra κ A› :=
    Algebra.algebra_ext _ _ fun r => (IsScalarTower.algebraMap_apply κ (TrivSqZeroExt κ M) A r).symm
  exact (constantTwistFrame_isBaseChange hB hl p hp E X D F A J hJ c j).trans (tau_inst _ A _ _ e J hJ c _)

end
end
section
open IwahoriModel (Rank)
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel TangentBaseChange SpecialFibreTangentEquiv TangentKernelRank UnitaryCusps.DifferentialBaseChangeFrame
variable [Rank] {κ : Type} [Field κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M]
  [IsCentralScalar κ M]
  {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type}
  [Fintype W] {L : SplitPlaceIdempotents O W} {g : ℕ} [Module.Finite κ M]
  (K : LocalIsogenyCalculus) (hB : FrB) (hl : (L.l : κ) = 0) (p : ℕ) [Fact p.Prime] [CharP κ p] (hp : p = L.l)
  (E : PlaceEmbeddings L (TrivSqZeroExt κ M))
include K

theorem gd_tangentVector_of_mem_tanK (hF : FrCalc) (X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g) (D : SquareZeroDeformation L X) (F : Frm E X) (w : W)
    (l : M →ₗ[κ] κ) (hlz : ∀ z : Fin Rank.r → κ, (verschiebungFrameMatrix hB hl p hp E w X D F).map TrivSqZeroExt.fst *ᵥ z = 0 → ∀ k,
      l (∑ i, z i • (verschiebungFrameMatrix hB hl p hp E w X D F k i).snd) = 0)
    (v : (frobeniusTwistFrame hB hl p hp E X D F).d.V) (hv : v ∈ L.TangentKernelAt w D.X₀' (frobeniusTwistFrame hB hl p hp E X D F).d D.τ₀.V) :
    Gd D (linearFormKerIdeal l) (DualNumberIdealAndGroupGenerators.tv (frobeniusTwistFrame hB hl p hp E X D F).d v) := by
  rw [← ker_map hl (fun u => IwahoriModel.PlacesAboveResidueChar.unitAt_idempotent L u) hF _ _ w D.τ₀.V (oLinear_verschiebung K hl p hp D.τ₀)] at hv
  obtain ⟨z, hz, rfl⟩ := hv
  have hz' : (verschiebungFrameMatrix hB hl p hp E w X D F).map TrivSqZeroExt.fst *ᵥ z = 0 := by
    rw [verschiebungFrameMatrix_map_fst hB hl p hp E X D F w]; exact hz
  intro A _ _ _ _ ψ hI x hx
  have hJ : Ideal.span {ψ DualNumber.eps} * Ideal.span {ψ DualNumber.eps} = ⊥ := by
    rw [Ideal.span_singleton_mul_span_singleton, ← map_mul, DualNumber.eps_mul_eps, map_zero,
      Ideal.span_singleton_eq_bot]
  let a : Ideal.span {ψ DualNumber.eps} := ⟨ψ DualNumber.eps, Ideal.mem_span_singleton_self _⟩
  have hx1 : P.map D.X₀'.X ψ (DualNumberIdealAndGroupGenerators.tv (frobeniusTwistFrame hB hl p hp E X D F).d (iota (frobeniusTwistFrame hB hl p hp E X D F) w z)) =
      (frobeniusTwistFrame hB hl p hp E X D F).d.τ A _ hJ (a ⊗ₜ[κ] iota (frobeniusTwistFrame hB hl p hp E X D F) w z) :=
    (frobeniusTwistFrame hB hl p hp E X D F).d.nat _ _ ψ _ _ _ hJ _ a _ rfl
  let c : Fin Rank.r → Ideal.span {ψ DualNumber.eps} := fun i => z i • a
  have ht : a ⊗ₜ[κ] iota (frobeniusTwistFrame hB hl p hp E X D F) w z = ∑ i, c i ⊗ₜ[κ] (frobeniusTwistFrame hB hl p hp E X D F).β (w, i) := by
    rw [iota_apply, TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun i _ => (TensorProduct.smul_tmul _ _ _).symm
  have hy : kE D A (∑ i, (constantTwistFrame hB hl p hp E X D F).d.τ A _ hJ (c i ⊗ₜ[TrivSqZeroExt κ M] (constantTwistFrame hB hl p hp E X D F).β (w, i))) =
      P.map D.X₀'.X ψ (DualNumberIdealAndGroupGenerators.tv (frobeniusTwistFrame hB hl p hp E X D F).d (iota (frobeniusTwistFrame hB hl p hp E X D F) w z)) := by
    rw [hx1, ht, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => kE_tau_tmul_constantTwistFrame hB hl p hp E X D F A _ hJ (c i) (w, i)
  have hxy := kE_injective D A (hx.trans hy.symm)
  subst hxy
  rw [map_sum]
  have hD := (hF O W L g (TrivSqZeroExt κ M) E w).1 D.X' X (constantTwistFrame hB hl p hp E X D F) F D.τ.V
  have hexp := (hD.2.2 (oLinear_verschiebung_sqZero K hl p hp D.τ)).1
  have h1 : ∀ i, Hom.app D.τ.V _ ((constantTwistFrame hB hl p hp E X D F).d.τ A _ hJ
      (c i ⊗ₜ[TrivSqZeroExt κ M] (constantTwistFrame hB hl p hp E X D F).β (w, i))) =
      F.d.τ A _ hJ (c i ⊗ₜ[TrivSqZeroExt κ M] ∑ k, verschiebungFrameMatrix hB hl p hp E w X D F k i • F.β (w, k)) := fun i => by
    rw [hD.1 A _ hJ (c i) _, hexp i]; rfl
  rw [Finset.sum_congr rfl fun i _ => h1 i, ← map_sum]
  have hval : ∀ k, ((∑ i, verschiebungFrameMatrix hB hl p hp E w X D F k i • c i : Ideal.span {ψ DualNumber.eps}) : A) =
      algebraMap (TrivSqZeroExt κ M) A (∑ i, verschiebungFrameMatrix hB hl p hp E w X D F k i * TrivSqZeroExt.inl (z i)) *
        ψ DualNumber.eps := by
    intro k
    rw [Submodule.coe_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, Algebra.smul_def, Algebra.smul_def, map_mul,
      IsScalarTower.algebraMap_apply κ (TrivSqZeroExt κ M) A (z i), mul_assoc]
    rfl
  have hc : ∀ k, ∑ i, verschiebungFrameMatrix hB hl p hp E w X D F k i • c i = 0 := fun k => by
    apply Subtype.ext
    have hm := hI (coef_ker l (verschiebungFrameMatrix hB hl p hp E w X D F) z hz' k (hlz z hz' k))
    rw [RingHom.mem_ker] at hm
    rw [hval, hm, zero_mul]; rfl
  have h0 : ∑ i, c i ⊗ₜ[TrivSqZeroExt κ M] ∑ k, verschiebungFrameMatrix hB hl p hp E w X D F k i • F.β (w, k) = 0 := by
    simp_rw [TensorProduct.tmul_sum, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    rw [Finset.sum_comm]
    simp_rw [← TensorProduct.sum_tmul, hc, TensorProduct.zero_tmul, Finset.sum_const_zero]
  rw [h0, map_zero]

end
end VerschiebungMatrixFunctoriality
open IwahoriModel (Rank)
variable [Rank]
open TangentBaseChange VerschiebungMatrixFunctoriality

theorem xiT_of (K : IwahoriModel.LocalIsogenyCalculus) (hF : FrCalc) (hB : FrB) : XiT := by
  intro O _ _ _ _ _ W _ L g κ _ _ M _ _ _ _ _ hl E w p _ _ hp
  refine ⟨specialFibreFrame hB E, frobeniusTwistFrame hB hl p hp E, fun X D F => verschiebungFrameMatrix hB hl p hp E w X D F, ?_, ?_⟩
  · intro X Y D D' F F' ρ ρ₀ ρ₀' ρ' hρ h0 hm0 hm hk
    exact frameMatrix_verschiebung_natural K hB hl p hp E X Y D D' F F' ρ ρ₀ ρ₀' ρ' hρ h0 hm0 hm hk w
  · intro X D F
    exact ⟨fun Y' τ δ hδ => dets K hB hl p hp E X D F w Y' τ δ hδ, verschiebungFrameMatrix_map_fst hB hl p hp E X D F w,
      finrank_eq_finrank_ker_verschiebungFrameMatrix K hB hl p hp E hF X D F w, fun l hlz v hv => gd_tangentVector_of_mem_tanK K hB hl p hp E hF X D F w l hlz v hv⟩

end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
namespace StepTypeTransfer
variable {c : AllPlacesAboveLSetting}
theorem locallyOfFiniteType_structureMap {S : Set (c.ι × ℕ)} (X : FlagLevelScheme c S) : LocallyOfFiniteType X.toXL₀.f := by
  have : IsProper X.π := X.isProperProj
  have h1 : LocallyOfFiniteType X.π := inferInstance
  have := c.S.cl
  have := _root_.UnitaryShimuraModels.ShimuraModelExistence.locallyOfFiniteType_of_qProj c.S.π c.S.qp
  have h2 : LocallyOfFiniteType c.S.f := inferInstanceAs (LocallyOfFiniteType (c.S.c ≫ c.S.π))
  show LocallyOfFiniteType (X.π ≫ c.S.f)
  infer_instance
theorem okA : OkJ (fun _ : c.ι => jA) := fun _ => ⟨by simp, by simp, le_rfl⟩
theorem up_f {S : Set (c.ι × ℕ)} {X : FlagLevelScheme c S} (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (y : M.A.Pt) :
    M.up y ≫ X.toXL₀.f = spm c.r := by
  rw [ModelBaseChange₃.up, Category.assoc, M.sq.w, ← Category.assoc, y.2, Category.id_comp]
theorem specMap_comp₂₂ {R S U : Type} [CommRing R] [CommRing S] [CommRing U] (f : R →+* S) (g : S →+* U) :
    spm (g.comp f) = spm g ≫ spm f := by
  simp [spm, CommRingCat.ofHom_comp, Spec.map_comp]
theorem spm_residue_comp_eq_uq_red {S : Set (c.ι × ℕ)} {X : FlagLevelScheme c S} (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (y : M.A.Pt) {T : Type} [CommRing T]
    (ρ : T →+* c.𝒪) (z : Sp T ⟶ X.C) (hz : spm ρ ≫ z = M.up y) :
    spm ((residue c.𝒪).comp ρ) ≫ z = M.uq y.red := by
  rw [specMap_comp₂₂, Category.assoc, hz]; rfl
theorem l_nonunit (ν : NearbyCycles.TraitValuation c.𝒪) (hν : ν.v c.L.l = 1) : ¬ IsUnit (c.L.l : c.𝒪) := by
  intro hu
  have h1 : ν.v 1 = 0 := by have := ν.mul 1 1 one_ne_zero one_ne_zero; simp at this; linarith
  have hne : (c.L.l : c.𝒪) ≠ 0 := by
    intro h0; have := congrArg (fun x : c.𝒪 => (x : c.Ω)) h0; simp at this; exact c.lne this
  have := (ν.dvd _ 1 hne one_ne_zero).1 (isUnit_iff_dvd_one.1 hu)
  linarith

theorem etale_multiplicative_step_iff_jump (h5 : StepTypesFromSubspaces) {c : AllPlacesAboveLSetting} (R : GoodReductionInfiniteLevelPoints c) (X : FlagLevelScheme c (sJ fun _ => jA)) (M : ModelBaseChange₃ c.toCy X.toXL₀.f)
    (pt : R.P → M.A.Pt) (hpt : R.IsPtM M pt) (p : R.P) {s : c.O₀ →+* c.κ} {z : Sp c.κ ⟶ X.C} (K : IsogenyChainsAtPoint X s z)
    (hs : s = c.sκ) (hz : z = M.uq (pt p).red) (a : c.ι) (b : Ixh) :
    ((K.C a).StE c.κ b (b + 1) ↔ ¬ Jmp (R.W₂ p a) b) ∧ ((K.C a).StM c.κ b (b + 1) ↔ Jmp (R.W₁ p a) b) := by
  subst hs hz
  exact h5 c R _ X M pt okA hpt p K a b (by simp) (by simp)
end StepTypeTransfer

theorem degP_of (h : ModuliProblemHypotheses) (hd : DK) (hm : ModelSchemeHypotheses) (h5 : StepTypesFromSubspaces) : IwahoriLevelDegrees := by
  intro c R X M pt ν Δ hν hpt hΔ p a b
  obtain ⟨E, hE, -⟩ := hd.frEx c.k c.D c.L c.O₀ c.s₀ c.ov c.ok.2.2
  have := StepTypeTransfer.locallyOfFiniteType_structureMap X
  obtain ⟨T, _, _, _, ρ, s, z, hloc, hinj, hρs, hz, hzf⟩ :=
    hm.dvrPoint c.toCy X.C X.toXL₀.f (M.up (pt p)) (StepTypeTransfer.up_f M (pt p))
  obtain ⟨K⟩ := (hm.chainExists c (fun _ => jA) X T s StepTypeTransfer.okA).1 z hzf
  obtain ⟨⟨F⟩, hF⟩ := K.fr E hE
  let F' : ∀ j ∈ jA, Frm (E.map s) ((K.C a).y j).Y := fun j hj => Classical.choice (hF a j hj)
  let δ : ℕ → T := fun j => if hj : j ∈ jA then (F.mat (F' j hj) (c.w a) ((K.C a).y j).f).det else 0
  have hDet : (K.C a).Det (E.map s) (c.w a) δ := fun j hj => ⟨F, F' j hj, by simp only [δ, dif_pos hj]⟩
  letI : Algebra T c.𝒪 := ρ.toAlgebra
  letI : Algebra T c.Ω := (c.𝒪.subtype.comp ρ).toAlgebra
  haveI : IsScalarTower T c.𝒪 c.Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsLocalHom (algebraMap T c.𝒪) := hloc
  haveI : FaithfulSMul T c.Ω := (faithfulSMul_iff_algebraMap_injective T c.Ω).2 (Subtype.val_injective.comp hinj)
  have hl : (c.L.l : T) ∈ maximalIdeal T := by
    intro hu
    exact StepTypeTransfer.l_nonunit ν hν (by simpa using hu.map ρ)
  have hV : IsNormalisedAddValuation ν.v c.L.l := ⟨ν.mul, ν.dvd, hν⟩
  obtain ⟨-, h0, h2, hst⟩ := hd.degC c.D.O c.D.I c.L c.D.g c.Ω c.𝒪 T (E.map s) (c.w a) hl ν.v c.i.t (toAbelianSchemeWithAction K.u) (pcl K.u)
    (K.C a) δ hV c.ht (fun j hj => hF a j hj) hDet
  have hdg : ∀ j ≤ 2 * Rank.r, dgx Δ (pt p) a j = ν.v (ρ (δ j)) := by
    intro j hj
    unfold dgx
    split_ifs with g1 g2
    · exact hΔ E hE T ρ s z K (pt p) (a, ⟨j - 1, by omega⟩) (δ j) hρs hz (by
        have e : j - 1 + 1 = j := by omega
        show IsDifferentialDetAt (E.map s) (c.w a) ((K.C a).y (j - 1 + 1)).f (δ j)
        rw [e]; exact hDet j (by simp; omega))
    · subst g2; exact h0.symm
    · have : j = 2 * Rank.r := by omega
      subst this; exact h2.symm
  have hb : (b : ℕ) < 2 * Rank.r := b.2
  obtain ⟨K', e, -, hBC⟩ := (hm.chainExists c (fun _ => jA) X T s StepTypeTransfer.okA).2.1 z K c.κ ((residue c.𝒪).comp ρ)
  obtain ⟨ea, hea⟩ := hBC a
  have hTy := hd.stepTypeBaseChange₂ c.D.O c.D.I c.L c.D.g T c.κ c.κ ((residue c.𝒪).comp ρ) (c.w a) c.i.t jA (toAbelianSchemeWithAction K.u) (pcl K.u)
    (K.C a) (toAbelianSchemeWithAction K'.u) (pcl K'.u) (K'.C a) e ea rfl hea
  have hTr := StepTypeTransfer.etale_multiplicative_step_iff_jump h5 R X M pt hpt p K' (by rw [RingHom.comp_assoc, hρs]) (StepTypeTransfer.spm_residue_comp_eq_uq_red M (pt p) ρ z hz) a b
  have hS := (hTy.2 b (by simp) (b + 1) (by simp))
  obtain ⟨s1, s2, s3, s4⟩ := hst b hb
  rw [hdg b hb.le, hdg (b + 1) hb]
  exact ⟨s1, s2, s3.trans (hS.1.trans hTr.1), s4.trans (hS.2.trans hTr.2)⟩
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
namespace SameKernelIwahori
variable {c : AllPlacesAboveLSetting}
theorem sJ_subset_iwahoriIndexSet : sJ (fun _ : c.ι => jA) ⊆ SIw c.ι := fun _ hx => ⟨hx.1, hx.2.1⟩
theorem sΩ_inj : Function.Injective c.sΩ := Subtype.val_injective.comp c.rinj
theorem one_mem_levelSubgroup₂ (S : Set (c.ι × ℕ)) : (1 : c.D.G) ∈ c.SchemeLevelSubgroup S := by
  refine ⟨one_mem _, ?_⟩
  have : (fun a => (c.lw a).cw (1 : c.D.G)) = 1 := funext fun a => map_one _
  rw [this]; exact one_mem _
theorem gen_eq (hm : ModelSchemeHypotheses) {S : Set (c.ι × ℕ)} (hS : S ⊆ SIw c.ι) (X : FlagLevelScheme c S) (z z' : Sp c.Ω ⟶ X.C)
    (q : InfiniteLevelPoint c.D (c.sΩ.comp c.s₀)) (h1 : X.toXL₀.IsLevelPointOf c.sΩ z q) (h2 : X.toXL₀.IsLevelPointOf c.sΩ z' q) : z = z' := by
  obtain ⟨e1, e2⟩ := ((hm.levelModelPoints c S hS c.Ω c.sΩ sΩ_inj).2 _ _ _ _ _ _ h1 h2).2 ⟨1, one_mem_levelSubgroup₂ S, IwahoriModel.SG.HeckeRelationCalculus.rel_refl q⟩
  exact X.ext _ z z' e1 fun x hx => congrFun (congrFun e2 x) hx
theorem sepX {S : Set (c.ι × ℕ)} (X : FlagLevelScheme c S) : IsSeparated X.toXL₀.f := by
  have : IsProper X.π := X.isProperProj
  have : IsSeparated c.S.f := IwahoriModel.SG.sh_sep c.S
  show IsSeparated (X.π ≫ c.S.f)
  infer_instance
theorem exists_lift_valuationRing_point {X Y : SmallScheme₄} (f : X ⟶ Y) [IsProper f] (y : Sp c.𝒪 ⟶ Y) (t : Sp c.Ω ⟶ X)
    (h : t ≫ f = spm c.𝒪.subtype ≫ y) : ∃ t' : Sp c.𝒪 ⟶ X, t' ≫ f = y ∧ spm c.𝒪.subtype ≫ t' = t := by
  have hE : (ValuativeCriterion ⊓ @QuasiCompact ⊓ @QuasiSeparated ⊓ @LocallyOfFiniteType) f := by
    rw [← IsProper.eq_valuativeCriterion]; infer_instance
  let S : ValuativeCommSq f := ⟨c.𝒪, c.Ω, t, y, ⟨h⟩⟩
  obtain ⟨l⟩ := (hE.1.1.1 S)
  exact ⟨l.default.l, l.default.fac_right, l.default.fac_left⟩
theorem uniq_sep {X Y : SmallScheme₄} (f : X ⟶ Y) [IsSeparated f] (y : Sp c.𝒪 ⟶ Y) (t₁ t₂ : Sp c.𝒪 ⟶ X)
    (h1 : t₁ ≫ f = y) (h2 : t₂ ≫ f = y) (h : spm c.𝒪.subtype ≫ t₁ = spm c.𝒪.subtype ≫ t₂) : t₁ = t₂ := by
  have hU := IsSeparated.valuativeCriterion f
  let S : ValuativeCommSq f := ⟨c.𝒪, c.Ω, spm c.𝒪.subtype ≫ t₁, y, ⟨by rw [Category.assoc, h1]; rfl⟩⟩
  have := hU S
  have e := this.elim (⟨t₁, rfl, h1⟩ : S.commSq.LiftStruct) ⟨t₂, h.symm, h2⟩
  exact congrArg CommSq.LiftStruct.l e
theorem exists_integral_correspondence_point (hm : ModelSchemeHypotheses) (R : GoodReductionInfiniteLevelPoints c) (X : FlagLevelScheme c (sJ fun _ => jA)) (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (pt : R.P → M.A.Pt)
    (hpt : R.IsPtM M pt) (p : R.P) (a : c.ι) (j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ 2 * Rank.r) (g : LocalGL₃ (c.v a))
    (hg : g ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ (c.v a) (2 * Rank.r) j) :
    ∃ (γX : HeckeCorrespondenceScheme₃ X X a j hj g) (T : Type) (_ : CommRing T) (_ : IsDomain T) (_ : IsDiscreteValuationRing T)
      (ρ : T →+* c.𝒪) (s : c.O₀ →+* T) (zγ : Sp T ⟶ γX.C), IsLocalHom ρ ∧ Function.Injective ρ ∧ ρ.comp s = c.r ∧
      spm ρ ≫ zγ ≫ γX.c₂ = M.up (pt p) ∧ spm ρ ≫ zγ ≫ γX.c₁ = M.up (pt (R.mv p a g)) ∧
      zγ ≫ γX.c₂ ≫ X.toXL₀.f = spm s ∧
      γX.toXC₀.IsCorrespondencePointOf g c.sΩ (spm (c.𝒪.subtype.comp ρ) ≫ zγ) (R.tpt p) (R.tpt (R.mv p a g)) := by
  obtain ⟨γX⟩ := hm.correspondenceModelExists c _ _ X X a j hj sJ_subset_iwahoriIndexSet sJ_subset_iwahoriIndexSet hj1 g hg
  have hrel : Rel ((c.lw a).inc g) (R.tpt p) (R.tpt (R.mv p a g)) := by
    have := R.rel p (Pi.mulSingle a g); rwa [c.inc_one] at this
  obtain ⟨t, ht⟩ := γX.ex c.Ω c.sΩ (R.tpt p) (R.tpt (R.mv p a g)) sΩ_inj hrel
  have e2 : t ≫ γX.c₂ = spm c.𝒪.subtype ≫ M.up (pt p) := gen_eq hm sJ_subset_iwahoriIndexSet X _ _ _ ht.1 (hpt p).2
  have e1 : t ≫ γX.c₁ = spm c.𝒪.subtype ≫ M.up (pt (R.mv p a g)) := gen_eq hm sJ_subset_iwahoriIndexSet X _ _ _ ht.2.1 (hpt _).2
  have := γX.pr₂
  obtain ⟨t', ht'2, ht't⟩ := exists_lift_valuationRing_point γX.c₂ (M.up (pt p)) t e2
  have := sepX X
  have h1' : t' ≫ γX.c₁ = M.up (pt (R.mv p a g)) := uniq_sep X.toXL₀.f (spm c.r) _ _
    (by rw [Category.assoc, γX.ov, ← Category.assoc, ht'2, StepTypeTransfer.up_f]) (StepTypeTransfer.up_f M _)
    (by rw [← Category.assoc, ht't, e1])
  have : LocallyOfFiniteType (γX.c₂ ≫ X.toXL₀.f) := by have := StepTypeTransfer.locallyOfFiniteType_structureMap X; infer_instance
  obtain ⟨T, _, _, _, ρ, s, zγ, hloc, hinj, hρs, hz, hzf⟩ := hm.dvrPoint c.toCy γX.C (γX.c₂ ≫ X.toXL₀.f) t'
    (by rw [← Category.assoc, ht'2, StepTypeTransfer.up_f])
  refine ⟨γX, T, ‹_›, ‹_›, ‹_›, ρ, s, zγ, hloc, hinj, hρs, ?_, ?_, hzf, ?_⟩
  · rw [← Category.assoc, hz, ht'2]
  · rw [← Category.assoc, hz, h1']
  · rw [StepTypeTransfer.specMap_comp₂₂, Category.assoc, hz, ht't]; exact ht
theorem exists_isogeny_kernel_in_markings (h : ModuliProblemHypotheses) (hd : DK) (hm : ModelSchemeHypotheses) (hh : LocalHeckeResults) (R : GoodReductionInfiniteLevelPoints c) (X : FlagLevelScheme c (sJ fun _ => jA)) (M : ModelBaseChange₃ c.toCy X.toXL₀.f)
    (pt : R.P → M.A.Pt) (hpt : R.IsPtM M pt) (p : R.P) (a : c.ι) (j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ 2 * Rank.r)
    (γX : HeckeCorrespondenceScheme₃ X X a j hj (c.lm a j)) (T : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T]
    (ρ : T →+* c.𝒪) (s : c.O₀ →+* T) (zγ : Sp T ⟶ γX.C) (hloc : IsLocalHom ρ) (hinj : Function.Injective ρ)
    (hρs : ρ.comp s = c.r) (h2 : spm ρ ≫ zγ ≫ γX.c₂ = M.up (pt p))
    (h1 : spm ρ ≫ zγ ≫ γX.c₁ = M.up (pt (R.mv p a (c.lm a j)))) (hzf : zγ ≫ γX.c₂ ≫ X.toXL₀.f = spm s)
    (hC : γX.toXC₀.IsCorrespondencePointOf (c.lm a j) c.sΩ (spm (c.𝒪.subtype.comp ρ) ≫ zγ) (R.tpt p) (R.tpt (R.mv p a (c.lm a j))))
    (K : IsogenyChainsAtPoint X s (zγ ≫ γX.c₂)) (K' : IsogenyChainsAtPoint X s (zγ ≫ γX.c₁)) :
    ∃ γ : Hom (toAbelianSchemeWithAction K.u).X (toAbelianSchemeWithAction K'.u).X,
      (letI : Algebra T c.Ω := (c.𝒪.subtype.comp ρ).toAlgebra; IsUCorrespondencePoint (K.C a) (K'.C a) γ j c.Ω) := by
  letI : Algebra T c.Ω := (c.𝒪.subtype.comp ρ).toAlgebra
  obtain ⟨γ, hq, H⟩ := ChainInMarking.exists_isogeny_kernel_at_all_places (Ω := c.Ω) h hm hj1 ((hm.grpM c).1 a j hj).2 γX.toXC₀ zγ K K' c.sΩ
    (congrArg c.𝒪.subtype.comp hρs) sΩ_inj _ _ hC
  obtain ⟨η, η', r, r', e⟩ := H a
  rw [ChainInMarking.gg_apply_self] at e
  exact ⟨γ, ValuationBoundedLatticeFlag.isUCorrespondencePoint_of_level_compat (c.lw a).deg.2 c.lne r r' γ hq j hj e⟩
def KerSame {X : FlagLevelScheme c (sJ fun _ => jA)} {T : Type} [CommRing T] (ρ : T →+* c.𝒪) {s : c.O₀ →+* T} {z z' : Sp T ⟶ X.C}
    (K : IsogenyChainsAtPoint X s z) (K' : IsogenyChainsAtPoint X s z') (a' : c.ι) (γ : Hom (toAbelianSchemeWithAction K.u).X (toAbelianSchemeWithAction K'.u).X) : Prop :=
  letI : Algebra T c.Ω := (c.𝒪.subtype.comp ρ).toAlgebra
  ∀ x : (toAbelianSchemeWithAction K.u).X.P c.Ω, c.L.IsPrimaryPoint (toAbelianSchemeWithAction K.u) (c.w a') x → ∀ b ∈ jA,
    (Hom.app ((K'.C a').y b).f _ (Hom.app γ _ (c.L.l ^ 0 • x)) = 0 ↔ Hom.app ((K.C a').y b).f _ (c.L.l ^ 1 • x) = 0)
theorem kerS (h : ModuliProblemHypotheses) (hd : DK) (hm : ModelSchemeHypotheses) (hh : LocalHeckeResults) (R : GoodReductionInfiniteLevelPoints c) (X : FlagLevelScheme c (sJ fun _ => jA)) (M : ModelBaseChange₃ c.toCy X.toXL₀.f)
    (pt : R.P → M.A.Pt) (hpt : R.IsPtM M pt) (p : R.P) (a : c.ι) (j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ 2 * Rank.r)
    (g : LocalGL₃ (c.v a)) (hg : g ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ (c.v a) (2 * Rank.r) j) (a' : c.ι) (ha : a' ≠ a)
    (γX : HeckeCorrespondenceScheme₃ X X a j hj g) (T : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T]
    (ρ : T →+* c.𝒪) (s : c.O₀ →+* T) (zγ : Sp T ⟶ γX.C) (hloc : IsLocalHom ρ) (hinj : Function.Injective ρ)
    (hρs : ρ.comp s = c.r) (h2 : spm ρ ≫ zγ ≫ γX.c₂ = M.up (pt p))
    (h1 : spm ρ ≫ zγ ≫ γX.c₁ = M.up (pt (R.mv p a g))) (hzf : zγ ≫ γX.c₂ ≫ X.toXL₀.f = spm s)
    (hC : γX.toXC₀.IsCorrespondencePointOf g c.sΩ (spm (c.𝒪.subtype.comp ρ) ≫ zγ) (R.tpt p) (R.tpt (R.mv p a g)))
    (K : IsogenyChainsAtPoint X s (zγ ≫ γX.c₂)) (K' : IsogenyChainsAtPoint X s (zγ ≫ γX.c₁)) :
    ∃ γ : Hom (toAbelianSchemeWithAction K.u).X (toAbelianSchemeWithAction K'.u).X, IwahoriModel.IsLinearQuasiInvertible γ ∧ KerSame ρ K K' a' γ := by
  letI : Algebra T c.Ω := (c.𝒪.subtype.comp ρ).toAlgebra
  obtain ⟨γ, hq, H⟩ := ChainInMarking.exists_isogeny_kernel_at_all_places (Ω := c.Ω) h hm hj1 hg γX.toXC₀ zγ K K' c.sΩ
    (congrArg c.𝒪.subtype.comp hρs) sΩ_inj _ _ hC
  obtain ⟨η, η', r, r', e⟩ := H a'
  refine ⟨γ, hq, fun x hx b hb => ValuationBoundedLatticeFlag.same_of r r' γ (fun y => ?_) x hx b hb⟩
  rw [e, ChainInMarking.gg_apply_of_ne a a' g ha, inv_one, Units.val_one, Matrix.one_mulVec]
end SameKernelIwahori
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
namespace DiscreteValuationPointPairs
variable {c : AllPlacesAboveLSetting}
theorem dgx_eq_rank_of_lt {O K : Type} [CommRing O] [Field K] [Algebra O K] [EtaleCohomologyTheory.Trait O K] {ν : NearbyCycles.TraitValuation O} {A : NearbyCycles.IntegralModel₂ O K}
    {ι : Type} (Δ : NearbyCycles.DegreeFunctions ν A (InnerVertexIndex ι)) (y : A.Pt) (a : ι) (j : ℕ) (hj : 2 * Rank.r < j) : dgx Δ y a j = Rank.r := by
  unfold dgx; rw [dif_neg (by omega), if_neg (by omega)]
theorem frDet {X : FlagLevelScheme c (sJ fun _ => jA)} {T : Type} [CommRing T] {s : c.O₀ →+* T} {z : Sp T ⟶ X.C} (K : IsogenyChainsAtPoint X s z)
    (E : PlaceEmbeddings c.L c.O₀) (hE : ∀ j, E.χ j = c.s₀.comp (c.D.τ j)) (a : c.ι) :
    ∃ δ : ℕ → T, (K.C a).Det (E.map s) (c.w a) δ ∧ ∀ b ∈ jA, Nonempty (Frm (E.map s) ((K.C a).y b).Y) := by
  obtain ⟨⟨F⟩, hF⟩ := K.fr E hE
  let F' : ∀ j ∈ jA, Frm (E.map s) ((K.C a).y j).Y := fun j hj => Classical.choice (hF a j hj)
  refine ⟨fun j => if hj : j ∈ jA then (F.mat (F' j hj) (c.w a) ((K.C a).y j).f).det else 0,
    fun j hj => ⟨F, F' j hj, by simp only [dif_pos hj]⟩, hF a⟩
theorem dgx_eq_valuation {X : FlagLevelScheme c (sJ fun _ => jA)} {M : ModelBaseChange₃ c.toCy X.toXL₀.f} {ν : NearbyCycles.TraitValuation c.𝒪} {Δ : NearbyCycles.DegreeFunctions ν M.A (InnerVertexIndex c.ι)}
    (hΔ : IsChainDegreeSystem M indexVertex Δ) (E : PlaceEmbeddings c.L c.O₀) (hE : ∀ j, E.χ j = c.s₀.comp (c.D.τ j)) {T : Type} [CommRing T]
    [IsNoetherianRing T] [IsLocalRing T] (ρ : T →+* c.𝒪) (s : c.O₀ →+* T) (z : Sp T ⟶ X.C) (K : IsogenyChainsAtPoint X s z)
    (y : M.A.Pt) (a : c.ι) (δ : ℕ → T) (hρs : ρ.comp s = c.r) (hz : spm ρ ≫ z = M.up y)
    (hDet : (K.C a).Det (E.map s) (c.w a) δ) (h0 : ν.v (ρ (δ 0)) = 0)
    (h2 : ν.v (ρ (δ (2 * Rank.r))) = Rank.r) : ∀ j ≤ 2 * Rank.r, dgx Δ y a j = ν.v (ρ (δ j)) := by
  intro j hj
  unfold dgx
  split_ifs with g1 g2
  · exact hΔ E hE T ρ s z K y (a, ⟨j - 1, by omega⟩) (δ j) hρs hz (by
      have e : j - 1 + 1 = j := by omega
      show IsDifferentialDetAt (E.map s) (c.w a) ((K.C a).y (j - 1 + 1)).f (δ j)
      rw [e]; exact hDet j (by simp; omega))
  · subst g2; exact h0.symm
  · have : j = 2 * Rank.r := by omega
    subst this; exact h2.symm
theorem lm_zero (a : c.ι) : c.lm a 0 = 1 := by
  ext i k; simp [AllPlacesAboveLSetting.lm, lam, diagonalPrimePowers, Matrix.one_apply]
theorem exists_point_pair_with_chains_isogeny (h : ModuliProblemHypotheses) (hd : DK) (hm : ModelSchemeHypotheses) (hh : LocalHeckeResults) {c : AllPlacesAboveLSetting} (R : GoodReductionInfiniteLevelPoints c) (X : FlagLevelScheme c (sJ fun _ => jA))
    (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (pt : R.P → M.A.Pt) (hpt : R.IsPtM M pt) (p : R.P) (a : c.ι) (j : ℕ)
    (hj1 : 1 ≤ j) (hj : j ≤ 2 * Rank.r) :
    ∃ (T : Type) (_ : CommRing T) (_ : IsDomain T) (_ : IsDiscreteValuationRing T) (ρ : T →+* c.𝒪) (s : c.O₀ →+* T)
      (z z' : Sp T ⟶ X.C) (K : IsogenyChainsAtPoint X s z) (K' : IsogenyChainsAtPoint X s z') (γ : Hom (toAbelianSchemeWithAction K.u).X (toAbelianSchemeWithAction K'.u).X), IsLocalHom ρ ∧
      Function.Injective ρ ∧ ρ.comp s = c.r ∧ spm ρ ≫ z = M.up (pt p) ∧
      spm ρ ≫ z' = M.up (pt (R.mv p a (c.lm a j))) ∧
      (letI : Algebra T c.Ω := (c.𝒪.subtype.comp ρ).toAlgebra; IsUCorrespondencePoint (K.C a) (K'.C a) γ j c.Ω) := by
  obtain ⟨γX, T, _, _, _, ρ, s, zγ, hloc, hinj, hρs, h2, h1, hzf, hC⟩ :=
    SameKernelIwahori.exists_integral_correspondence_point hm R X M pt hpt p a j hj1 hj (c.lm a j) ((hm.grpM c).1 a j hj).2
  obtain ⟨K⟩ := (hm.chainExists c (fun _ => jA) X T s StepTypeTransfer.okA).1 (zγ ≫ γX.c₂) (by rw [Category.assoc, hzf])
  obtain ⟨K'⟩ := (hm.chainExists c (fun _ => jA) X T s StepTypeTransfer.okA).1 (zγ ≫ γX.c₁) (by rw [Category.assoc, γX.ov, hzf])
  obtain ⟨γ, hU⟩ := SameKernelIwahori.exists_isogeny_kernel_in_markings h hd hm hh R X M pt hpt p a j hj1 hj γX T ρ s zγ hloc hinj hρs h2 h1 hzf hC K K'
  exact ⟨T, ‹_›, ‹_›, ‹_›, ρ, s, _, _, K, K', γ, hloc, hinj, hρs, by rw [← Category.assoc] at h2; simpa using h2,
    by rw [← Category.assoc] at h1; simpa using h1, hU⟩
theorem exists_point_pair_same_kernel (h : ModuliProblemHypotheses) (hd : DK) (hm : ModelSchemeHypotheses) (hh : LocalHeckeResults) {c : AllPlacesAboveLSetting} (R : GoodReductionInfiniteLevelPoints c) (X : FlagLevelScheme c (sJ fun _ => jA))
    (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (pt : R.P → M.A.Pt) (hpt : R.IsPtM M pt) (p : R.P) (a : c.ι) (j : ℕ)
    (hj1 : 1 ≤ j) (hj : j ≤ 2 * Rank.r) (g : LocalGL₃ (c.v a)) (hg : g ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ (c.v a) (2 * Rank.r) j) (a' : c.ι)
    (ha : a' ≠ a) :
    ∃ (T : Type) (_ : CommRing T) (_ : IsDomain T) (_ : IsDiscreteValuationRing T) (ρ : T →+* c.𝒪) (s : c.O₀ →+* T)
      (z z' : Sp T ⟶ X.C) (K : IsogenyChainsAtPoint X s z) (K' : IsogenyChainsAtPoint X s z') (γ : Hom (toAbelianSchemeWithAction K.u).X (toAbelianSchemeWithAction K'.u).X), IsLocalHom ρ ∧
      Function.Injective ρ ∧ ρ.comp s = c.r ∧ spm ρ ≫ z = M.up (pt p) ∧ spm ρ ≫ z' = M.up (pt (R.mv p a g)) ∧
      IwahoriModel.IsLinearQuasiInvertible γ ∧ SameKernelIwahori.KerSame ρ K K' a' γ := by
  obtain ⟨γX, T, i1, i2, i3, ρ, s, zγ, hloc, hinj, hρs, h2, h1, hzf, hC⟩ :=
    SameKernelIwahori.exists_integral_correspondence_point hm R X M pt hpt p a j hj1 hj g hg
  obtain ⟨K⟩ := (hm.chainExists c (fun _ => jA) X T s StepTypeTransfer.okA).1 (zγ ≫ γX.c₂) (by rw [Category.assoc, hzf])
  obtain ⟨K'⟩ := (hm.chainExists c (fun _ => jA) X T s StepTypeTransfer.okA).1 (zγ ≫ γX.c₁) (by rw [Category.assoc, γX.ov, hzf])
  obtain ⟨γ, hq, hk⟩ :=
    SameKernelIwahori.kerS h hd hm hh R X M pt hpt p a j hj1 hj g hg a' ha γX T ρ s zγ hloc hinj hρs h2 h1 hzf hC K K'
  exact ⟨T, i1, i2, i3, ρ, s, zγ ≫ γX.c₂, zγ ≫ γX.c₁, K, K', γ, hloc, hinj, hρs, h2, h1, hq, hk⟩
end DiscreteValuationPointPairs

theorem monoP_of (h : ModuliProblemHypotheses) (hd : DK) (hm : ModelSchemeHypotheses) (hh : LocalHeckeResults) : IwahoriLevelMonotonicity := by
  intro c R X M pt ν Δ hν hpt hΔ p a
  obtain ⟨E, hE, -⟩ := hd.frEx c.k c.D c.L c.O₀ c.s₀ c.ov c.ok.2.2
  have hV : IsNormalisedAddValuation ν.v c.L.l := ⟨ν.mul, ν.dvd, hν⟩
  refine ⟨fun j hj => ?_, fun j hj1 hj g hg a' ha b => ?_⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hj1
    · have e0 : R.mv p a (c.lm a 0) = p := by
        rw [DiscreteValuationPointPairs.lm_zero, GoodReductionInfiniteLevelPoints.mv, Pi.mulSingle_one, R.act_one]
      rw [e0]
      refine ⟨fun b => le_rfl, fun _ => ⟨0, by simp [dgx]⟩⟩
    obtain ⟨T, _, _, _, ρ, s, z, z', K, K', γ, hloc, hinj, hρs, hz, hz', hU⟩ :=
      DiscreteValuationPointPairs.exists_point_pair_with_chains_isogeny h hd hm hh R X M pt hpt p a j hj1 hj
    letI : Algebra T c.𝒪 := ρ.toAlgebra
    letI : Algebra T c.Ω := (c.𝒪.subtype.comp ρ).toAlgebra
    haveI : IsScalarTower T c.𝒪 c.Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
    haveI : IsLocalHom (algebraMap T c.𝒪) := hloc
    haveI : FaithfulSMul T c.Ω := (faithfulSMul_iff_algebraMap_injective T c.Ω).2 (Subtype.val_injective.comp hinj)
    have hl : (c.L.l : T) ∈ maximalIdeal T := fun hu => StepTypeTransfer.l_nonunit ν hν (by simpa using hu.map ρ)
    obtain ⟨δ, hD, hF⟩ := DiscreteValuationPointPairs.frDet K E hE a
    obtain ⟨δ', hD', hF'⟩ := DiscreteValuationPointPairs.frDet K' E hE a
    obtain ⟨-, h0, h2, -⟩ := hd.degC c.D.O c.D.I c.L c.D.g c.Ω c.𝒪 T (E.map s) (c.w a) hl ν.v c.i.t (toAbelianSchemeWithAction K.u)
      (pcl K.u) (K.C a) δ hV c.ht hF hD
    obtain ⟨-, h0', h2', -⟩ := hd.degC c.D.O c.D.I c.L c.D.g c.Ω c.𝒪 T (E.map s) (c.w a) hl ν.v c.i.t (toAbelianSchemeWithAction K'.u)
      (pcl K'.u) (K'.C a) δ' hV c.ht hF' hD'
    have e1 := DiscreteValuationPointPairs.dgx_eq_valuation hΔ E hE ρ s z K (pt p) a δ hρs hz hD h0 h2
    have e2 := DiscreteValuationPointPairs.dgx_eq_valuation hΔ E hE ρ s z' K' _ a δ' hρs hz' hD' h0' h2'
    obtain ⟨m1, m2⟩ := hd.monoC c.D.O c.D.I c.L c.D.g c.Ω c.𝒪 T (E.map s) (c.w a) hl ν.v c.i.t (toAbelianSchemeWithAction K.u) (toAbelianSchemeWithAction K'.u)
      (pcl K.u) (pcl K'.u) (K.C a) (K'.C a) γ j δ δ' hV c.ht hU hD hD'
    refine ⟨fun b => ?_, fun heq => ?_⟩
    · by_cases hb : b ≤ 2 * Rank.r
      · rw [e1 b hb, e2 b hb]; exact m1 b hb
      · rw [DiscreteValuationPointPairs.dgx_eq_rank_of_lt _ _ _ _ (by omega), DiscreteValuationPointPairs.dgx_eq_rank_of_lt _ _ _ _ (by omega)]
    · rw [e1 j hj, e2 j hj] at heq
      obtain ⟨m, hm'⟩ := m2 heq
      exact ⟨m, by rw [e1 j hj]; exact hm'⟩
  · by_cases hb : b ≤ 2 * Rank.r
    swap
    · rw [DiscreteValuationPointPairs.dgx_eq_rank_of_lt _ _ _ _ (by omega), DiscreteValuationPointPairs.dgx_eq_rank_of_lt _ _ _ _ (by omega)]
    obtain ⟨T, _, _, _, ρ, s, z, z', K, K', γ, hloc, hinj, hρs, hz, hz', hQ, hS⟩ :=
      DiscreteValuationPointPairs.exists_point_pair_same_kernel h hd hm hh R X M pt hpt p a j hj1 hj g hg a' ha
    letI : Algebra T c.𝒪 := ρ.toAlgebra
    letI : Algebra T c.Ω := (c.𝒪.subtype.comp ρ).toAlgebra
    haveI : IsScalarTower T c.𝒪 c.Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
    haveI : IsLocalHom (algebraMap T c.𝒪) := hloc
    haveI : FaithfulSMul T c.Ω := (faithfulSMul_iff_algebraMap_injective T c.Ω).2 (Subtype.val_injective.comp hinj)
    have hl : (c.L.l : T) ∈ maximalIdeal T := fun hu => StepTypeTransfer.l_nonunit ν hν (by simpa using hu.map ρ)
    obtain ⟨δ, hD, hF⟩ := DiscreteValuationPointPairs.frDet K E hE a'
    obtain ⟨δ', hD', hF'⟩ := DiscreteValuationPointPairs.frDet K' E hE a'
    obtain ⟨-, h0, h2, -⟩ := hd.degC c.D.O c.D.I c.L c.D.g c.Ω c.𝒪 T (E.map s) (c.w a') hl ν.v c.i.t (toAbelianSchemeWithAction K.u)
      (pcl K.u) (K.C a') δ hV c.ht hF hD
    obtain ⟨-, h0', h2', -⟩ := hd.degC c.D.O c.D.I c.L c.D.g c.Ω c.𝒪 T (E.map s) (c.w a') hl ν.v c.i.t (toAbelianSchemeWithAction K'.u)
      (pcl K'.u) (K'.C a') δ' hV c.ht hF' hD'
    have e1 := DiscreteValuationPointPairs.dgx_eq_valuation hΔ E hE ρ s z K (pt p) a' δ hρs hz hD h0 h2
    have e2 := DiscreteValuationPointPairs.dgx_eq_valuation hΔ E hE ρ s z' K' _ a' δ' hρs hz' hD' h0' h2'
    have hsame := hd.sameC c.D.O c.D.I c.L c.D.g c.Ω c.𝒪 T (E.map s) (c.w a') hl ν.v c.i.t (toAbelianSchemeWithAction K.u) (toAbelianSchemeWithAction K'.u)
      (pcl K.u) (pcl K'.u) jA jA (K.C a') (K'.C a') γ δ δ' 0 b 0 b 1 0 hV hQ hD hD' (by simp) (by simp; omega)
      (by simp) (by simp; omega) (fun x hx => ⟨hS x hx 0 (by simp), hS x hx b (by simp; omega)⟩)
    rw [e1 b hb, e2 b hb]
    change ν.v (ρ (δ 0)) = 0 at h0
    change ν.v (ρ (δ' 0)) = 0 at h0'
    change ν.v (ρ (δ' b)) - ν.v (ρ (δ' 0)) = ν.v (ρ (δ b)) - ν.v (ρ (δ 0)) at hsame
    linarith
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace FibreEtaleRank
section
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M]
  [IsCentralScalar κ M] [Module.Finite κ M]
theorem fib_et (K : IwahoriModel.LocalIsogenyCalculus) (rk : IwahoriModel.RkCalc) (hF : FrCalc) (hT : StepTypeClassification) (hB : StepTypeBaseChange) (hD : DeformationDataExists) (hK : SmK)
    (hC : SmC) (hO : StepCorankLeOne) (hl : (L.l : κ) = 0) {t : ℕ} {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} {c : Cl.Pic X.X.A}
    {ι : Type} (Φ : Fam L t X c ι) (ht : ¬ L.l ∣ t) (v : ι) (DX : SquareZeroDeformation L X) (DY : ∀ a, SquareZeroDeformation L ((Φ.C v).y a).Y) :
    L.l ^ (Rank.r - 1) ≤ primaryTorsionPointCard L (Φ.w v) DX.X₀ κ ∧ ∀ a ∈ Φ.J v, L.l ^ (Rank.r - 1) ≤ primaryTorsionPointCard L (Φ.w v) (DY a).X₀ κ :=
  FibreEtaleCount.fib_et K rk hF hT hB hD hK hC hO hl Φ ht v DX DY
theorem fib_rk (K : IwahoriModel.LocalIsogenyCalculus) (rk : IwahoriModel.RkCalc) (hF : FrCalc) (hT : StepTypeClassification) (hB : StepTypeBaseChange) (hD : DeformationDataExists) (hK : SmK)
    (hC : SmC) (hO : StepCorankLeOne) (hl : (L.l : κ) = 0) {t : ℕ} {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} {c : Cl.Pic X.X.A}
    {ι : Type} (Φ : Fam L t X c ι) (ht : ¬ L.l ∣ t) (v : ι) (DX : SquareZeroDeformation L X) (DY : ∀ a, SquareZeroDeformation L ((Φ.C v).y a).Y) : ∀ a ∈ Φ.J v, L.HasHeightAndDimension (DY a).X₀ := by
  intro a ha
  have : Module.Finite κ (TrivSqZeroExt κ M) := Module.Finite.prod
  have : IsNoetherianRing (TrivSqZeroExt κ M) := isNoetherian_of_tower κ inferInstance
  have hq : IsLinearQuasiInvertible ((Φ.C v).y a).f :=
    ((K.atPlace₃ O W L g _ (Φ.w v) X _ _ c ((Φ.C v).y a).c ((Φ.C v).y a).c).2 1 _ ((Φ.C v).typ a ha).2.toAtW).1
  obtain ⟨f₀, -, -, hf₀, -⟩ := (hD O W L g κ M hl).2 X _ DX (DY a) ((Φ.C v).y a).f
  have hq₀ : IsLinearQuasiInvertible f₀ :=
    ((((K.bc O W L g _ κ (fsT κ M)).2 X _ _ DX.X₀ _ _ _ _ _ DX.bc₀ (DY a).bc₀ (DY a).bc₀).2.2 _ f₀ hf₀).2.1 hq)
  exact ((rk O W L g κ hl DX.X₀).2 (Φ.rk _ _ DX.bc₀)).1 _ f₀ hq₀
theorem fib_rk_et (K : IwahoriModel.LocalIsogenyCalculus) (rk : IwahoriModel.RkCalc) (hF : FrCalc) (hT : StepTypeClassification) (hB : StepTypeBaseChange) (hD : DeformationDataExists) (hK : SmK)
    (hC : SmC) (hO : StepCorankLeOne) (hl : (L.l : κ) = 0) {t : ℕ} {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} {c : Cl.Pic X.X.A}
    {ι : Type} (Φ : Fam L t X c ι) (ht : ¬ L.l ∣ t) (v : ι) (DX : SquareZeroDeformation L X) (DY : ∀ a, SquareZeroDeformation L ((Φ.C v).y a).Y) :
    L.l ^ (Rank.r - 1) ≤ primaryTorsionPointCard L (Φ.w v) DX.X₀ κ ∧
    ∀ a ∈ Φ.J v, L.HasHeightAndDimension (DY a).X₀ ∧ L.l ^ (Rank.r - 1) ≤ primaryTorsionPointCard L (Φ.w v) (DY a).X₀ κ := by
  obtain ⟨h1, h2⟩ := fib_et K rk hF hT hB hD hK hC hO hl Φ ht v DX DY
  exact ⟨h1, fun a ha => ⟨fib_rk K rk hF hT hB hD hK hC hO hl Φ ht v DX DY a ha, h2 a ha⟩⟩
theorem par_ex_T (K : IwahoriModel.LocalIsogenyCalculus) (rk : IwahoriModel.RkCalc) (hF : FrCalc) (hT : StepTypeClassification) (hB : StepTypeBaseChange) (hD : DeformationDataExists) (hK : SmK)
    (hC : SmC) (hO : StepCorankLeOne) (hl : (L.l : κ) = 0) {t : ℕ} {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} {c : Cl.Pic X.X.A}
    {ι : Type} (Φ : Fam L t X c ι) (ht : ¬ L.l ∣ t) (v : ι) (DX : SquareZeroDeformation L X) (DY : ∀ a, SquareZeroDeformation L ((Φ.C v).y a).Y) :
    ∃ s : Finset M, s.card ≤ Rank.r ^ 2 ∧ ∀ l : M →ₗ[κ] κ, (∀ m ∈ s, l m = 0) →
      DX.KillsTangentKernel (Φ.w v) (linearFormKerIdeal l) ∧ ∀ a ∈ Φ.J v, (DY a).KillsTangentKernel (Φ.w v) (linearFormKerIdeal l) :=
  TangentParametrization.exists_finset_killsTangentKernel K rk hF hD (pointParameters_of_frameCalculus K hF) (xiG_of K rk) (xiT_of K hF (frB_holds K)) (cycEx_of K rk hF hT hB hO) hl Φ ht v DX DY
theorem exists_parameters_of_hasseInvariant_zero (K : IwahoriModel.LocalIsogenyCalculus) (rk : IwahoriModel.RkCalc) (hF : FrCalc) (hT : StepTypeClassification) (hB : StepTypeBaseChange) (hD : DeformationDataExists) (hK : SmK)
    (hC : SmC) (hO : StepCorankLeOne) (hl : (L.l : κ) = 0) {t : ℕ} {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} {c : Cl.Pic X.X.A}
    {ι : Type} (Φ : Fam L t X c ι) (ht : ¬ L.l ∣ t) (v : ι) (i : ℕ) (I : Finset ℕ)
    (Y' : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g) (τ : L.FrobeniusTwistData₃ 1 ((Φ.C v).y i).Y Y')
    (hW : letI := (fsT κ M).toAlgebra; (Φ.C v).WdP κ i I) (h0 : IsDifferentialDetAt Φ.E (Φ.w v) τ.V 0)
    (DX : SquareZeroDeformation L X) (DY : ∀ a, SquareZeroDeformation L ((Φ.C v).y a).Y) :
    ∃ s : Finset M, s.card + 1 ≤ Rank.r ^ 2 ∧ ∀ l : M →ₗ[κ] κ, (∀ m ∈ s, l m = 0) →
      DX.KillsTangentKernel (Φ.w v) (linearFormKerIdeal l) ∧ ∀ a ∈ Φ.J v, (DY a).KillsTangentKernel (Φ.w v) (linearFormKerIdeal l) :=
  TangentParametrization.parZ K rk hF hD (pointParameters_of_frameCalculus K hF) (xiG_of K rk) (xiT_of K hF (frB_holds K)) (cycEx_of K rk hF hT hB hO) covZ hl Φ ht v i I
    Y' τ hW h0 DX DY
theorem killsConstantKernel_of_killsTangentKernel (K : IwahoriModel.LocalIsogenyCalculus) (rk : IwahoriModel.RkCalc) (hF : FrCalc) (hT : StepTypeClassification) (hB : StepTypeBaseChange) (hD : DeformationDataExists) (hK : SmK)
    (hC : SmC) (hO : StepCorankLeOne) (hl : (L.l : κ) = 0) {t : ℕ} {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} {c : Cl.Pic X.X.A}
    {ι : Type} (Φ : Fam L t X c ι) (ht : ¬ L.l ∣ t) (v : ι) (DX : SquareZeroDeformation L X) (DY : ∀ a, SquareZeroDeformation L ((Φ.C v).y a).Y) (I : Ideal (TrivSqZeroExt κ M)) :
    (DX.KillsTangentKernel (Φ.w v) I ∧ ∀ a ∈ Φ.J v, (DY a).KillsTangentKernel (Φ.w v) I) →
      DX.KillsConstantKernel₂ (Φ.w v) I ∧ ∀ a ∈ Φ.J v, (DY a).KillsConstantKernel₂ (Φ.w v) I := by
  obtain ⟨hX, hY⟩ := fib_rk_et K rk hF hT hB hD hK hC hO hl Φ ht v DX DY
  rintro ⟨kX, kY⟩
  exact ⟨hK O W L g κ M hl X DX (Φ.w v) I (Φ.rk _ _ DX.bc₀) hX kX,
    fun a ha => hK O W L g κ M hl _ (DY a) (Φ.w v) I (hY a ha).1 (hY a ha).2 (kY a ha)⟩
theorem par_ex (K : IwahoriModel.LocalIsogenyCalculus) (rk : IwahoriModel.RkCalc) (hF : FrCalc) (hT : StepTypeClassification) (hB : StepTypeBaseChange) (hD : DeformationDataExists) (hK : SmK)
    (hC : SmC) (hO : StepCorankLeOne) (hl : (L.l : κ) = 0) {t : ℕ} {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} {c : Cl.Pic X.X.A}
    {ι : Type} (Φ : Fam L t X c ι) (ht : ¬ L.l ∣ t) (v : ι) (DX : SquareZeroDeformation L X) (DY : ∀ a, SquareZeroDeformation L ((Φ.C v).y a).Y) :
    ∃ s : Finset M, s.card ≤ Rank.r ^ 2 ∧ ∀ l : M →ₗ[κ] κ, (∀ m ∈ s, l m = 0) →
      DX.KillsConstantKernel₂ (Φ.w v) (linearFormKerIdeal l) ∧ ∀ a ∈ Φ.J v, (DY a).KillsConstantKernel₂ (Φ.w v) (linearFormKerIdeal l) := by
  obtain ⟨s, hs, h⟩ := par_ex_T K rk hF hT hB hD hK hC hO hl Φ ht v DX DY
  exact ⟨s, hs, fun l hl' => killsConstantKernel_of_killsTangentKernel K rk hF hT hB hD hK hC hO hl Φ ht v DX DY _ (h l hl')⟩
theorem par_ex_z (K : IwahoriModel.LocalIsogenyCalculus) (rk : IwahoriModel.RkCalc) (hF : FrCalc) (hT : StepTypeClassification) (hB : StepTypeBaseChange) (hD : DeformationDataExists) (hK : SmK)
    (hC : SmC) (hO : StepCorankLeOne) (hl : (L.l : κ) = 0) {t : ℕ} {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} {c : Cl.Pic X.X.A}
    {ι : Type} (Φ : Fam L t X c ι) (ht : ¬ L.l ∣ t) (v : ι) (i : ℕ) (I : Finset ℕ)
    (Y' : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g) (τ : L.FrobeniusTwistData₃ 1 ((Φ.C v).y i).Y Y')
    (hW : letI := (fsT κ M).toAlgebra; (Φ.C v).WdP κ i I) (h0 : IsDifferentialDetAt Φ.E (Φ.w v) τ.V 0)
    (DX : SquareZeroDeformation L X) (DY : ∀ a, SquareZeroDeformation L ((Φ.C v).y a).Y) :
    ∃ s : Finset M, s.card + 1 ≤ Rank.r ^ 2 ∧ ∀ l : M →ₗ[κ] κ, (∀ m ∈ s, l m = 0) →
      DX.KillsConstantKernel₂ (Φ.w v) (linearFormKerIdeal l) ∧ ∀ a ∈ Φ.J v, (DY a).KillsConstantKernel₂ (Φ.w v) (linearFormKerIdeal l) := by
  obtain ⟨s, hs, h⟩ := exists_parameters_of_hasseInvariant_zero K rk hF hT hB hD hK hC hO hl Φ ht v i I Y' τ hW h0 DX DY
  exact ⟨s, hs, fun l hl' => killsConstantKernel_of_killsTangentKernel K rk hF hT hB hD hK hC hO hl Φ ht v DX DY _ (h l hl')⟩
theorem transp (K : IwahoriModel.LocalIsogenyCalculus) (rk : IwahoriModel.RkCalc) (hF : FrCalc) (hD : DeformationDataExists) (hl : (L.l : κ) = 0) {t : ℕ}
    {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} {c : Cl.Pic X.X.A} {ι : Type} (Φ : Fam L t X c ι) (ht : ¬ L.l ∣ t) (v : ι)
    (DX : SquareZeroDeformation L X) (a : ℕ) (ha : a ∈ Φ.J v) (DY : SquareZeroDeformation L ((Φ.C v).y a).Y) (u : W) (hu : u ≠ Φ.w v)
    (hu' : u ≠ L.c (Φ.w v)) (I : Ideal (TrivSqZeroExt κ M)) : DX.KillsConstantKernel₂ u I → DY.KillsConstantKernel₂ u I :=
  ConstantKernelTransport.kill_off K hD hl Φ v DX a ha DY u hu hu' I
end
end FibreEtaleRank
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace TransversalityAssembly
theorem places_nonempty {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O]
    {W : Type} [Fintype W] (L : SplitPlaceIdempotents O W) : Nonempty W := by
  by_contra hW
  rw [not_nonempty_iff] at hW
  obtain ⟨b, hb⟩ := L.e_sum
  rw [Finset.univ_eq_empty, Finset.sum_empty] at hb
  have hu : (L.l : O) * (-b) = 1 := by linear_combination hb
  set f : O →ₗ[ℤ] O := LinearMap.mulLeft ℤ (-b)
  have hf : (L.l : ℤ) • f = LinearMap.id := by
    ext x
    simp only [f, LinearMap.smul_apply, LinearMap.mulLeft_apply, LinearMap.id_coe, id_eq]
    rw [zsmul_eq_mul, ← mul_assoc]
    push_cast
    rw [hu, one_mul]
  have hd := congrArg LinearMap.det hf
  rw [LinearMap.det_smul, LinearMap.det_id] at hd
  have hn : 0 < Module.finrank ℤ O := Module.finrank_pos
  have h1 : IsUnit ((L.l : ℤ) ^ Module.finrank ℤ O) := ⟨⟨_, _, hd, by rw [mul_comm]; exact hd⟩, rfl⟩
  have h2 : IsUnit (L.l : ℤ) := (isUnit_pow_iff hn.ne').1 h1
  rw [Int.isUnit_iff] at h2
  have := L.prime.two_le
  omega
section
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M]
  [IsCentralScalar κ M] [Module.Finite κ M]
theorem assemble (K : IwahoriModel.LocalIsogenyCalculus) (rk : IwahoriModel.RkCalc) (hF : FrCalc) (hD : DeformationDataExists) (hC : SmC) (hl : (L.l : κ) = 0) {t : ℕ}
    {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} {c : Cl.Pic X.X.A} {ι : Type} [Fintype ι] (Φ : Fam L t X c ι) (ht : ¬ L.l ∣ t)
    (DX : SquareZeroDeformation L X) (DY : ∀ v a, SquareZeroDeformation L ((Φ.C v).y a).Y) (s : ι → Finset M)
    (hs : ∀ v (l : M →ₗ[κ] κ), (∀ m ∈ s v, l m = 0) →
      DX.KillsConstantKernel₂ (Φ.w v) (linearFormKerIdeal l) ∧ ∀ a ∈ Φ.J v, (DY v a).KillsConstantKernel₂ (Φ.w v) (linearFormKerIdeal l))
    (hcard : ∑ v, (s v).card < Module.finrank κ M) : ∃ l : M →ₗ[κ] κ, l ≠ 0 ∧ Φ.Cst l := by
  classical
  obtain ⟨l, hl0, hlS⟩ := CyclicChainProduct.exists_kill (Finset.univ.biUnion s)
    (lt_of_le_of_lt Finset.card_biUnion_le hcard)
  have kv : ∀ v, DX.KillsConstantKernel₂ (Φ.w v) (linearFormKerIdeal l) ∧ ∀ a ∈ Φ.J v, (DY v a).KillsConstantKernel₂ (Φ.w v) (linearFormKerIdeal l) := fun v =>
    hs v l fun m hm => hlS m (Finset.mem_biUnion.2 ⟨v, Finset.mem_univ _, hm⟩)
  have hX : ∀ u, DX.KillsConstantKernel₂ u (linearFormKerIdeal l) ∨ DX.KillsConstantKernel₂ (L.c u) (linearFormKerIdeal l) := by
    intro u
    obtain ⟨v, hv⟩ := Φ.all u
    rcases hv with h | h
    · exact Or.inl (h ▸ (kv v).1)
    · right; rw [h, L.cc]; exact (kv v).1
  have := places_nonempty L
  obtain ⟨v₀, -⟩ := Φ.all (Classical.arbitrary W)
  refine ⟨l, hl0, (hC O W L g κ M hl l X c).1 t DX ht (Φ.C v₀).pol hX, fun v a ha => ?_⟩
  refine (hC O W L g κ M hl l _ _).1 t (DY v a) ht ((Φ.C v).y a).pol fun u => ?_
  by_cases hu : u = Φ.w v
  · exact Or.inl (hu ▸ (kv v).2 a ha)
  by_cases hu' : u = L.c (Φ.w v)
  · right; rw [hu', L.cc]; exact (kv v).2 a ha
  rcases hX u with h | h
  · exact Or.inl (FibreEtaleRank.transp K rk hF hD hl Φ ht v DX a ha (DY v a) u hu hu' _ h)
  · refine Or.inr (FibreEtaleRank.transp K rk hF hD hl Φ ht v DX a ha (DY v a) (L.c u) (fun e => hu' ?_) (fun e => hu ?_) _ h)
    · rw [← e, L.cc]
    · rw [← L.cc u, e, L.cc]
end
end TransversalityAssembly
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
theorem smP (K : IwahoriModel.LocalIsogenyCalculus) (rk : IwahoriModel.RkCalc) (hF : FrCalc) (hT : StepTypeClassification) (hB : StepTypeBaseChange) (hD : DeformationDataExists) (hK : SmK)
    (hC : SmC) (hO : StepCorankLeOne) : SmP := by
  intro O _ _ _ _ _ W _ L g κ _ _ M _ _ _ _ _ hl t X c ι _ Φ ht hcard
  have DX : SquareZeroDeformation L X := ((hD O W L g κ M hl).1 X).some
  have DY : ∀ v a, SquareZeroDeformation L ((Φ.C v).y a).Y := fun v a => ((hD O W L g κ M hl).1 _).some
  choose s hs1 hs2 using fun v => FibreEtaleRank.par_ex K rk hF hT hB hD hK hC hO hl Φ ht v DX (DY v)
  refine TransversalityAssembly.assemble K rk hF hD hC hl Φ ht DX DY s hs2 (lt_of_le_of_lt ?_ hcard)
  calc ∑ v, (s v).card ≤ ∑ _v : ι, Rank.r ^ 2 := Finset.sum_le_sum fun v _ => hs1 v
    _ = Rank.r ^ 2 * Fintype.card ι := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
theorem smZ (K : IwahoriModel.LocalIsogenyCalculus) (rk : IwahoriModel.RkCalc) (hF : FrCalc) (hT : StepTypeClassification) (hB : StepTypeBaseChange) (hD : DeformationDataExists) (hK : SmK)
    (hC : SmC) (hO : StepCorankLeOne) : HasseZeroParameterDrop := by
  intro O _ _ _ _ _ W _ L g κ _ _ M _ _ _ _ _ hl t X c ι _ Φ v i I Y' τ ht hW h0 hcard
  classical
  have DX : SquareZeroDeformation L X := ((hD O W L g κ M hl).1 X).some
  have DY : ∀ v a, SquareZeroDeformation L ((Φ.C v).y a).Y := fun v a => ((hD O W L g κ M hl).1 _).some
  choose s hs1 hs2 using fun v => FibreEtaleRank.par_ex K rk hF hT hB hD hK hC hO hl Φ ht v DX (DY v)
  obtain ⟨s₀, hs₀, hs₀'⟩ := FibreEtaleRank.par_ex_z K rk hF hT hB hD hK hC hO hl Φ ht v i I Y' τ hW h0 DX (DY v)
  let s' : ι → Finset M := fun v' => if v' = v then s₀ else s v'
  refine TransversalityAssembly.assemble K rk hF hD hC hl Φ ht DX DY s' (fun v' l hl' => ?_) (lt_of_lt_of_le ?_ hcard)
  · by_cases e : v' = v
    · subst e; exact hs₀' l (by simpa [s'] using hl')
    · exact hs2 v' l (by simpa [s', e] using hl')
  calc ∑ v', (s' v').card < ∑ _v' : ι, Rank.r ^ 2 :=
        Finset.sum_lt_sum (fun v' _ => by have := hs1 v'; by_cases e : v' = v <;> simp [s', e] <;> omega)
          ⟨v, Finset.mem_univ _, by simp [s']; omega⟩
    _ = Rank.r ^ 2 * Fintype.card ι := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
end UnitaryVanishing
end
end
