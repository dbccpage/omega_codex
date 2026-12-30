import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.FiniteAlgebraLocalisation
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.EtaleCountsAlongIsogenies
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.SchemeCriteria
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.HasseInvariant
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyKernels.AdjointComputation
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct Matrix
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel CyclicChainProduct DualNumberIdealAndGroupGenerators
section
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] {L : SplitPlaceIdempotents O W} {g : ℕ}
def IsFrameBaseChange {T T' : Type} [CommRing T] [CommRing T'] (σ : T →+* T') {E : PlaceEmbeddings L T} {E' : PlaceEmbeddings L T'} {X : AbelianSchemeWithAction O T g}
    {X' : AbelianSchemeWithAction O T' g} (F : Frm E X) (F' : Frm E' X') (a : X'.X.A ⟶ X.X.A) : Prop := IsTangentBaseChange σ F.d F'.d a F.β F'.β
variable {κ : Type} [Field κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M]
  [Module.Finite κ M] {E : PlaceEmbeddings L (TrivSqZeroExt κ M)} {Y : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g}
open Classical in
def xiC (D : SquareZeroDeformation L Y) (F : Frm E Y) (p : W × Fin Rank.r) (j : Fin (Module.finrank κ M)) (x : D.X₀'.X.P (DualNumber κ)) :
    DualNumber κ := TangentMapAdditive.co D (Module.finBasis κ M).equivFun.toLinearMap F.d F.β p j (DualNumber κ) x
def xiM (D : SquareZeroDeformation L Y) (F : Frm E Y) (w : W) (x : D.X₀'.X.P (DualNumber κ)) : Fin Rank.r → M := fun i =>
  ∑ j, ((xiC D F (w, i) j x).fst + (xiC D F (w, i) j x).snd) • Module.finBasis κ M j
end
def FrB : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (T T' : Type) [CommRing T] [CommRing T'] (σ : T →+* T') (E : PlaceEmbeddings L T) (E' : PlaceEmbeddings L T'),
  ((L.l : T') = 0 → ∀ u b, E'.χ u b = σ (E.χ u b)) ∧ ((∀ u b, E'.χ u b = σ (E.χ u b)) →
  ∀ (X : AbelianSchemeWithAction O T g) (X' : AbelianSchemeWithAction O T' g) (a : X'.X.A ⟶ X.X.A) (F : Frm E X), IsActionBaseChange σ X X' a →
    (∃ F' : Frm E' X', IsFrameBaseChange σ F F' a) ∧ ∀ (F' : Frm E' X') (Y : AbelianSchemeWithAction O T g) (Y' : AbelianSchemeWithAction O T' g) (b : Y'.X.A ⟶ Y.X.A)
      (G : Frm E Y) (G' : Frm E' Y') (φ : Hom X.X Y.X) (φ' : Hom X'.X Y'.X) (u : W), IsActionBaseChange σ Y Y' b → IsFrameBaseChange σ F F' a →
      IsFrameBaseChange σ G G' b → Hom.m φ' ≫ b = a ≫ Hom.m φ → F'.mat G' u φ' = (F.mat G u φ).map σ)
def VerschiebungKernelGenerators : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ], (L.l : κ) = 0 →
  ∀ (E : PlaceEmbeddings L κ) (w : W) (X X' : AbelianSchemeWithAction O κ g) (τ : L.FrobeniusTwistData₃ 1 X X') (F : Frm E X) (G : Frm E X'), L.HasHeightAndDimension X →
  (∀ z : Fin Rank.r → κ, (L.KernelAtPlace w τ.V _ (tv G.d (∑ i, z i • G.β (w, i))) ↔ G.mat F w τ.V *ᵥ z = 0) ∧
    (tv G.d (∑ i, z i • G.β (w, i)) = 0 → z = 0)) ∧
  ∃ (e : ℕ) (a : Fin e → X'.X.P κ), e + Module.finrank κ (LinearMap.ker (G.mat F w τ.V).mulVecLin) ≤ Rank.r ∧
    (∀ i, L.KernelAtPlace w τ.V _ (P.map X'.X (iota κ) (a i))) ∧ ∀ x : X'.X.P (DualNumber κ), L.KernelAtPlace w τ.V _ x →
      ∃ (n : Fin e → ℕ) (z : Fin Rank.r → κ), G.mat F w τ.V *ᵥ z = 0 ∧
        x = ∑ i, n i • P.map X'.X (iota κ) (a i) + tv G.d (∑ i, z i • G.β (w, i))
def XiAdditiveDetectsAnnihilation : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ] (M : Type) [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M]
  [Module.Finite κ M], (L.l : κ) = 0 →
  ∀ (E : PlaceEmbeddings L (TrivSqZeroExt κ M)) (w : W) (Y : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g) (D : SquareZeroDeformation L Y) (F : Frm E Y),
  (∀ x y, L.KernelAtPlace w D.τ₀.V _ x → L.KernelAtPlace w D.τ₀.V _ y → xiM D F w (x + y) = xiM D F w x + xiM D F w y) ∧
  ∀ l : M →ₗ[κ] κ, (∀ x, L.KernelAtPlace w D.τ₀.V _ x → ∀ i, l (xiM D F w x i) = 0) → D.KillsTangentKernel w (linearFormKerIdeal l)
def XiSt : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ] (M : Type) [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M]
  [Module.Finite κ M], (L.l : κ) = 0 →
  ∀ (E : PlaceEmbeddings L (TrivSqZeroExt κ M)) (w : W) (Y Y' : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g) (D : SquareZeroDeformation L Y) (D' : SquareZeroDeformation L Y') (F : Frm E Y)
    (F' : Frm E Y') (ρ : Hom Y.X Y'.X) (ρ₀ : Hom D.X₀.X D'.X₀.X) (ρ₀' : Hom D.X₀'.X D'.X₀'.X) (ρ' : Hom D.X'.X D'.X'.X),
  IsOrderLinearHom Y.i Y'.i ρ → Hom.m ρ₀ ≫ D'.e₀ = D.e₀ ≫ Hom.m ρ → D.τ₀.Map D'.τ₀ ρ₀ ρ₀' → D.τ.Map D'.τ ρ ρ' →
  Hom.m ρ' ≫ D'.k = D.k ≫ Hom.m ρ₀' → ∀ x, L.KernelAtPlace w D.τ₀.V _ x → L.KernelAtPlace w D'.τ₀.V _ (Hom.app ρ₀' _ x) ∧
    xiM D' F' w (Hom.app ρ₀' _ x) = mvN ((F.mat F' w ρ).map (fsT κ M)) (xiM D F w x)
def XiTangentFirstOrder : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ] (M : Type) [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M]
  [Module.Finite κ M], (L.l : κ) = 0 →
  ∀ (E : PlaceEmbeddings L (TrivSqZeroExt κ M)) (E₀ : PlaceEmbeddings L κ) (w : W) (Y : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g) (D : SquareZeroDeformation L Y) (F : Frm E Y)
    (F₀ : Frm E₀ D.X₀) (G₀ : Frm E₀ D.X₀') (G : Frm E D.X'), IsFrameBaseChange (fsT κ M) F F₀ D.e₀ → IsFrameBaseChange (inT κ M) G₀ G D.k →
  (G.mat F w D.τ.V).map TrivSqZeroExt.fst = G₀.mat F₀ w D.τ₀.V ∧
  ∀ z : Fin Rank.r → κ, G₀.mat F₀ w D.τ₀.V *ᵥ z = 0 →
    xiM D F w (tv G₀.d (∑ i, z i • G₀.β (w, i))) = fun k => ∑ i, z i • (G.mat F w D.τ.V k i).snd
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace UnitaryVanishing
namespace CharacterAtPlaceUniqueness
open IwahoriModel (Rank)
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Lie IwahoriModel UnitaryCusps.DifferentialBaseChangeFrame
variable [Rank] {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] (L : SplitPlaceIdempotents O W)

theorem isUnitAt_e (w : W) : L.IsUnitAtPlace w (L.e w) := by
  intro b' h
  obtain ⟨c, hc⟩ := L.e_sum
  have h1 : (L.l : O) ∣ L.e w * ∑ v, L.e v := by
    rw [Finset.mul_sum]
    apply Finset.dvd_sum
    intro v _
    by_cases hv : v = w
    · subst hv; exact ⟨b', h⟩
    · obtain ⟨d, hd⟩ := L.e_orth w v (Ne.symm hv); exact ⟨d, hd⟩
  rw [hc, mul_add, mul_one] at h1
  have h2 : (L.l : O) ∣ L.e w * ((L.l : O) * c) := ⟨L.e w * c, by ring⟩
  obtain ⟨d, hd⟩ := (dvd_add_left h2).mp h1
  exact L.e_ne w d hd

theorem e_one {T' : Type} [CommRing T'] (hl : (L.l : T') = 0) (ψ : O →+* T') (w : W)
    (hu : IsUnit (ψ (L.e w))) : ψ (L.e w) = 1 := by
  obtain ⟨c, hc⟩ := L.e_sum
  have hs : ∑ v, ψ (L.e v) = 1 := by
    rw [← map_sum, hc, map_add, map_mul, map_natCast, hl, zero_mul, add_zero, map_one]
  have h2 : ψ (L.e w) * ∑ v, ψ (L.e v) = ψ (L.e w) * ψ (L.e w) := by
    rw [Finset.mul_sum, Finset.sum_eq_single w]
    · intro v _ hv
      obtain ⟨d, hd⟩ := L.e_orth w v (Ne.symm hv)
      rw [← map_mul, hd, map_mul, map_natCast, hl, zero_mul]
    · intro h; exact absurd (Finset.mem_univ w) h
  rw [hs, mul_one] at h2
  have h3 : ψ (L.e w) * ψ (L.e w) = ψ (L.e w) * 1 := by rw [mul_one]; exact h2.symm
  exact hu.mul_left_cancel h3

theorem chi_nat {T' : Type} [CommRing T'] (hl : (L.l : T') = 0) (ψ : O →+* T') (w : W)
    (hu : IsUnit (ψ (L.e w))) (b : O) (n : ℤ) (b' : O) (hb : b * L.e w = n * L.e w + (L.l : O) * b') :
    ψ b = n := by
  have h := congrArg ψ hb
  rw [map_mul, map_add, map_mul, map_mul, map_intCast, map_natCast, hl, zero_mul, add_zero, e_one L hl ψ w hu,
    mul_one, mul_one] at h
  exact h

theorem chi_uniq {T' : Type} [CommRing T'] (hl : (L.l : T') = 0) (ψ ψ' : O →+* T') (w : W)
    (hu : IsUnit (ψ (L.e w))) (hu' : IsUnit (ψ' (L.e w))) (b : O) : ψ b = ψ' b := by
  obtain ⟨n, b', hb⟩ := L.split w b
  rw [chi_nat L hl ψ w hu b n b' hb, chi_nat L hl ψ' w hu' b n b' hb]

end CharacterAtPlaceUniqueness
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace UnitaryVanishing
namespace FrameBasisBaseChange
open IwahoriModel (Rank)
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Lie IwahoriModel UnitaryCusps.DifferentialBaseChangeFrame
variable [Rank] {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] {L : SplitPlaceIdempotents O W} {g : ℕ}

theorem beta_eq {T T' : Type} [CommRing T] [CommRing T'] [Algebra T T'] {E : PlaceEmbeddings L T} {E' : PlaceEmbeddings L T'}
    {X : AbelianSchemeWithAction O T g} {X' : AbelianSchemeWithAction O T' g} {a : X'.X.A ⟶ X.X.A} (HX : IsBC (algebraMap T T') X.X X'.X a)
    (F : Frm E X) (F' : Frm E' X') (h : IsFrameBaseChange (algebraMap T T') F F' a) (eX : T' ⊗[T] F.d.V ≃ₗ[T'] F'.d.V)
    (hX : ∀ (A : Type) [CommRing A] [Algebra T A] [Algebra T' A] [IsScalarTower T T' A]
      (I : Ideal A) (h : I * I = ⊥) (c : I) (v : F.d.V), (F'.d.τ A I h (c ⊗ₜ eX (1 ⊗ₜ v))).1 ≫ a = (F.d.τ A I h (c ⊗ₜ v)).1)
    (p : W × Fin Rank.r) : F'.β p = eX (1 ⊗ₜ F.β p) := by
  have h3 : tS F'.d T' (1 ⊗ₜ F'.β p) = tS F'.d T' (1 ⊗ₜ eX (1 ⊗ₜ F.β p)) := by
    rw [tS_tmul_eq_tau_tmul, tS_tmul_eq_tau_tmul]
    apply UnitaryAlgebraSetting.pt_ext HX
    letI : Algebra T (Ex T' T') := ((algebraMap T' (Ex T' T')).comp (algebraMap T T')).toAlgebra
    haveI : IsScalarTower T T' (Ex T' T') := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    rw [hX (Ex T' T') (Ex.J T' T') Ex.J_sq]
    exact h (Ex T' T') (Ex.J T' T') Ex.J_sq _ p
  have h4 := congrArg (TensorProduct.lid T' F'.d.V) (tangentPoint_injective F'.d T' h3)
  simpa using h4

end FrameBasisBaseChange

open IwahoriModel (Rank)
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Lie IwahoriModel UnitaryCusps.DifferentialBaseChangeFrame FrameBasisBaseChange in
theorem frB_holds [Rank] (K : IwahoriModel.LocalIsogenyCalculus) : FrB := by
  intro O _ _ _ _ _ W _ L g T T' _ _ σ E E'
  refine ⟨fun hl u b => ?_, fun hχ X X' a F HX => ?_⟩
  · exact CharacterAtPlaceUniqueness.chi_uniq L hl (E'.χ u) (σ.comp (E.χ u)) u (E'.un u _ (CharacterAtPlaceUniqueness.isUnitAt_e L u))
      ((E.un u _ (CharacterAtPlaceUniqueness.isUnitAt_e L u)).map σ) b
  let _ : Algebra T T' := σ.toAlgebra
  refine ⟨?_, fun F' Y Y' b G G' φ φ' u HY hF hG hφ => ?_⟩
  · obtain ⟨dX'⟩ := (UnitaryShimuraModels.lieEx_holds T' g X'.X).1
    obtain ⟨eX, hX⟩ := UnitaryShimuraModels.lieBC_holds T T' g X.X X'.X a HX.bc F.d dX'
    have eigX : ∀ (c : O) v i, dif dX' dX' (End.h (X'.i c)) (((F.β.baseChange T').map eX) (v, i)) =
        E'.χ v c • ((F.β.baseChange T').map eX) (v, i) := fun c v i => by
      rw [hχ, Module.Basis.map_apply, Module.Basis.baseChange_apply,
        differential_baseChange_one_tmul HX.bc F.d F.d dX' dX' eX eX hX hX _ _ (HX.lin c), F.eig, TensorProduct.tmul_smul,
        ← algebraMap_smul T', LinearEquiv.map_smul]
      rfl
    refine ⟨⟨dX', (F.β.baseChange T').map eX, eigX⟩, ?_⟩
    intro A _ _ J hJ c j
    let _ : Algebra T A := ((algebraMap T' A).comp σ).toAlgebra
    haveI : IsScalarTower T T' A := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    show (dX'.τ A J hJ (c ⊗ₜ ((F.β.baseChange T').map eX) j)).1 ≫ a = _
    rw [Module.Basis.map_apply, Module.Basis.baseChange_apply]
    exact hX A J hJ c (F.β j)
  · obtain ⟨eX, hX⟩ := UnitaryShimuraModels.lieBC_holds T T' g X.X X'.X a HX.bc F.d F'.d
    obtain ⟨eY, hY⟩ := UnitaryShimuraModels.lieBC_holds T T' g Y.X Y'.X b HY.bc G.d G'.d
    have hFb := beta_eq HX.bc F F' hF eX hX
    have hGb : G'.β = (G.β.baseChange T').map eY := Module.Basis.eq_of_apply_eq (fun p => by
      rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, beta_eq HY.bc G G' hG eY hY p])
    ext k i
    simp only [Frm.mat, Matrix.of_apply, Matrix.map_apply]
    rw [hFb, hGb, differential_baseChange_one_tmul HY.bc F.d G.d F'.d G'.d eX eY hX hY φ φ' hφ, Module.Basis.map_repr,
      LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, Module.Basis.baseChange_repr_tmul,
      Algebra.smul_def, mul_one]
    rfl

end UnitaryVanishing
end
end
