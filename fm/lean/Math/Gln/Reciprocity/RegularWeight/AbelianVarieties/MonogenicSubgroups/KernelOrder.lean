import Gln.Reciprocity.RegularWeight.AbelianVarieties.MonogenicSubgroups.EtaleOrMonogenic
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.AmbientScheme
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ObjectDescent
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.Degrees
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BirigidifiedClasses
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.PlacesAndUnits
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.FrobeniusKernel
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.OrdersAndHeight
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryCorrespondences.InvariantDerivations
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.ValuationExtensions.ResidueFieldAlgebraicallyClosed
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HomomorphismBaseChange
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace PrimaryKernelSubgroup
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W] (L : SplitPlaceIdempotents O W) {g : ℕ}
theorem zero_mem_primaryKernel {R : Type} [CommRing R] (w : W) {X : AbelianSchemeWithAction O R g} {Y : AbS R g} (f : Hom X.X Y) (A : Type) [CommRing A]
    [Algebra R A] : L.KernelAtPlace w f A 0 :=
  ⟨map_zero _, 0, by simp, by simp only [pow_zero]; exact map_zero _⟩
def primaryKernelAddSubgroup {R : Type} [CommRing R] (w : W) {X : AbelianSchemeWithAction O R g} {Y : AbS R g} (f : Hom X.X Y) (A : Type) [CommRing A]
    [Algebra R A] : AddSubgroup (X.X.P A) where
  carrier := {x | L.KernelAtPlace w f A x}
  zero_mem' := zero_mem_primaryKernel L w f A
  add_mem' := fun {x y} hx hy => by
    have h0 := IwahoriModel.DivisibilityDegreeOnPoints.localKernel_sub L f A 0 y (zero_mem_primaryKernel L w f A) hy
    have := IwahoriModel.DivisibilityDegreeOnPoints.localKernel_sub L f A x (0 - y) hx h0
    simpa using this
  neg_mem' := fun {x} hx => by
    have := IwahoriModel.DivisibilityDegreeOnPoints.localKernel_sub L f A 0 x (zero_mem_primaryKernel L w f A) hx
    simpa using this
theorem kill {R : Type} [CommRing R] (w : W) {X : AbelianSchemeWithAction O R g} {Y : AbS R g} (f : Hom X.X Y) (A : Type) [CommRing A]
    [Algebra R A] (h : Nat.card {x : X.X.P A // L.KernelAtPlace w f A x} = L.l) (x : X.X.P A) (hx : L.KernelAtPlace w f A x) :
    L.l • x = 0 := by
  have hc : Nat.card (primaryKernelAddSubgroup L w f A) = L.l := h
  have h1 : addOrderOf (⟨x, hx⟩ : primaryKernelAddSubgroup L w f A) ∣ L.l := hc ▸ addOrderOf_dvd_natCard _
  have h2 := addOrderOf_dvd_iff_nsmul_eq_zero.1 h1
  exact congrArg Subtype.val h2
theorem step_dvd_mul_l_of_order_l (hG : KernelsOnGeometricGenericFibre) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (T : Type) [CommRing T] [IsDomain T]
    [IsNoetherianRing T] [IsLocalRing T] [Algebra T Ω] [FaithfulSMul T Ω] (w : W) (Y Z : AbelianSchemeWithAction O T g)
    (ρ : Hom Y.X Z.X) (hq : IsLinearQuasiInvertible ρ) (hd : L.HasKernelDegreeAtPlace w ρ 1) : L.DividesAtPlace w ρ (L.mul Y 1) := by
  have hc := (hG O W L g Ω T w Y Z ρ hq).1 1 hd
  rw [pow_one] at hc
  refine (hG O W L g Ω T w Y Z ρ hq).2 Y (L.mul Y 1) (IwahoriModel.IsogenyDegreeFrobenius.lin_mul L Y 1) fun x hx => ?_
  rw [UnitaryShimuraModels.Cl.app_nsmul_id, pow_one]
  exact kill L w ρ Ω hc x hx
end PrimaryKernelSubgroup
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
namespace PrimaryKernelFunctoriality
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents O W) {g : ℕ} {R : Type} [CommRing R]
theorem app_pmap {g' : ℕ} {X : AbS R g} {Y : AbS R g'} (f : Hom X Y) {A A' : Type} [CommRing A] [Algebra R A]
    [CommRing A'] [Algebra R A'] (u : A →ₐ[R] A') (x : X.P A) :
    Hom.app f _ (P.map X u x) = P.map Y u (Hom.app f _ x) := Hom.app_res f _ _ x
theorem primaryKernel_map (w : W) {X : AbelianSchemeWithAction O R g} {Y : AbS R g} (f : Hom X.X Y) {A A' : Type} [CommRing A] [Algebra R A]
    [CommRing A'] [Algebra R A'] (u : A →ₐ[R] A') (x : X.X.P A) (h : L.KernelAtPlace w f A x) :
    L.KernelAtPlace w f A' (P.map X.X u x) := by
  obtain ⟨h1, n, h2, h3⟩ := h
  refine ⟨?_, n, ?_, ?_⟩
  · rw [app_pmap, h1, map_zero]
  · rw [← map_nsmul, h2, map_zero]
  · have := app_pmap (End.h (X.i ((1 - L.e w) ^ n))) u x
    exact this.trans (by rw [show Hom.app (End.h (X.i ((1 - L.e w) ^ n))) _ x = 0 from h3, map_zero])
theorem kernel_at_place_map_iff (w : W) {X : AbelianSchemeWithAction O R g} {Y : AbS R g} (f : Hom X.X Y) {A A' : Type} [CommRing A] [Algebra R A]
    [CommRing A'] [Algebra R A'] (u : A →ₐ[R] A') (hX : Function.Injective (P.map X.X u))
    (hY : Function.Injective (P.map Y u)) (x : X.X.P A) :
    L.KernelAtPlace w f A' (P.map X.X u x) ↔ L.KernelAtPlace w f A x := by
  refine ⟨fun h => ?_, primaryKernel_map L w f u x⟩
  obtain ⟨h1, n, h2, h3⟩ := h
  refine ⟨hY (by rw [← app_pmap, h1, map_zero]), n, hX (by rw [map_nsmul, h2, map_zero]), hX ?_⟩
  rw [map_zero, ← app_pmap]
  exact h3
end PrimaryKernelFunctoriality
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct Matrix
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace EigenvectorRankOverField
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W}
theorem chi_e {T : Type} [CommRing T] (E : PlaceEmbeddings L T) {κ : Type} [Field κ] (σ : T →+* κ) (hl : (L.l : κ) = 0) (w : W) :
    σ (E.χ w (L.e w)) = 1 := by
  set ψ := σ.comp (E.χ w)
  have hl' : ψ (L.l : O) = 0 := by rw [map_natCast]; exact hl
  have hsum : ∑ u, ψ (L.e u) = 1 := by
    obtain ⟨b, hb⟩ := L.e_sum
    rw [← map_sum, hb, map_add, map_one, map_mul, hl', zero_mul, add_zero]
  have horth : ∀ u, u ≠ w → ψ (L.e w) * ψ (L.e u) = 0 := fun u hu => by
    obtain ⟨b, hb⟩ := L.e_orth w u (Ne.symm hu)
    rw [← map_mul, hb, map_mul, hl', zero_mul]
  have hsq : ψ (L.e w) = ψ (L.e w) * ψ (L.e w) := by
    conv_lhs => rw [← mul_one (ψ (L.e w)), ← hsum, Finset.mul_sum]
    rw [Finset.sum_eq_single w (fun u _ hu => horth u hu) (by simp)]
  have hne : ψ (L.e w) ≠ 0 := ((E.un w (L.e w) (IwahoriModel.PlacesAboveResidueChar.unitAt_idempotent L w)).map σ).ne_zero
  have := mul_left_cancel₀ hne (hsq.symm.trans (mul_one _).symm)
  exact this
section
variable {g : ℕ} {κ : Type} [Field κ] {E₀ : PlaceEmbeddings L κ}
def wVec {X : AbelianSchemeWithAction O κ g} (F : Frm E₀ X) (w : W) (x : Fin Rank.r → κ) : F.d.V := ∑ i, x i • F.β (w, i)
theorem dif_vec (hF : FrCalc) {X Y : AbelianSchemeWithAction O κ g} (F : Frm E₀ X) (F' : Frm E₀ Y) (w : W) (φ : Hom X.X Y.X)
    (hφ : IsOrderLinearHom X.i Y.i φ) (x : Fin Rank.r → κ) (hx : F.mat F' w φ *ᵥ x = 0) : dif F.d F'.d φ (wVec F w x) = 0 := by
  have hd := (((hF O W L g κ E₀ w).1 X Y F F' φ).2.2 hφ).1
  simp only [wVec, map_sum, map_smul, hd, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [← Finset.sum_smul]
  have : ∑ i, x i * F.mat F' w φ k i = (F.mat F' w φ *ᵥ x) k := by
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [this, hx, Pi.zero_apply, zero_smul]
theorem dif_act {X : AbelianSchemeWithAction O κ g} (F : Frm E₀ X) (w : W) (b : O) (hb : E₀.χ w b = 0)
    (x : Fin Rank.r → κ) : dif F.d F.d (End.h (X.i b)) (wVec F w x) = 0 := by
  simp only [wVec, map_sum, map_smul, F.eig, hb, zero_smul, smul_zero, Finset.sum_const_zero]
theorem tan_in (hF : FrCalc) (hl : (L.l : κ) = 0) (w : W) (hχ : E₀.χ w (L.e w) = 1) {Y Z : AbelianSchemeWithAction O κ g}
    (F : Frm E₀ Y) (G : Frm E₀ Z) (ρ : Hom Y.X Z.X) (hρ : IsOrderLinearHom Y.i Z.i ρ) (x : Fin Rank.r → κ)
    (hx : F.mat G w ρ *ᵥ x = 0) : TanIn F.d (L.KernelAtPlace w ρ) (wVec F w x) := by
  intro h
  have hIsD := ((hF O W L g κ E₀ w).1 Y Z F G ρ).1
  have hIsD' := ((hF O W L g κ E₀ w).1 Y Y F F (End.h (Y.i (1 - L.e w)))).1
  refine ⟨?_, 1, ?_, ?_⟩
  · rw [hIsD, dif_vec hF F G w ρ hρ x hx, TensorProduct.tmul_zero, map_zero]
  · rw [pow_one, ← map_nsmul, ← TensorProduct.tmul_smul, ← Nat.cast_smul_eq_nsmul κ, hl, zero_smul,
      TensorProduct.tmul_zero, map_zero]
  · show Hom.app (End.h (Y.i ((1 - L.e w) ^ 1))) _ _ = 0
    rw [pow_one, hIsD', dif_act F w _ (by rw [map_sub, map_one, hχ, sub_self]) x, TensorProduct.tmul_zero, map_zero]
def wLin {X : AbelianSchemeWithAction O κ g} (F : Frm E₀ X) (w : W) : (Fin Rank.r → κ) →ₗ[κ] F.d.V where
  toFun := wVec F w
  map_add' x y := by simp [wVec, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [wVec, smul_smul, Finset.smul_sum]
theorem wLin_inj {X : AbelianSchemeWithAction O κ g} (F : Frm E₀ X) (w : W) : Function.Injective (wLin F w) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  funext i
  have hx' : wVec F w x = 0 := hx
  have := congrArg (fun v => F.β.repr v (w, i)) hx'
  simp only [wVec, map_sum, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.finsetSum_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
  rw [Pi.zero_apply]
  rw [Finset.sum_eq_single i (fun j _ hj => Finsupp.single_apply_eq_zero.2 fun h => absurd (Prod.ext_iff.1 h).2 (Ne.symm hj))
    (by simp), Finsupp.single_eq_same] at this
  exact this
theorem rank_field (hF : FrCalc) (hl : (L.l : κ) = 0) (w : W) (hχ : E₀.χ w (L.e w) = 1) {Y Z : AbelianSchemeWithAction O κ g}
    (F : Frm E₀ Y) (G : Frm E₀ Z) (ρ : Hom Y.X Z.X) (hρ : IsOrderLinearHom Y.i Z.i ρ) (hO : Ord Y.X (L.KernelAtPlace w ρ) (L.l ^ 1)) :
    Module.finrank κ (LinearMap.ker (F.mat G w ρ).mulVecLin) ≤ 1 := by
  set K := LinearMap.ker (F.mat G w ρ).mulVecLin
  set b := Module.finBasis κ K
  have hli : LinearIndependent κ (fun i => wLin F w (b i : Fin Rank.r → κ)) :=
    (b.linearIndependent.map' K.subtype (Submodule.ker_subtype K)).map' (wLin F w)
      (LinearMap.ker_eq_bot.2 (wLin_inj F w))
  have hT : ∀ i, TanIn F.d (L.KernelAtPlace w ρ) (wLin F w (b i : Fin Rank.r → κ)) := fun i =>
    tan_in hF hl w hχ F G ρ hρ _ (b i).2
  have := DerivedPatching.tangent_lowerBound_holds κ L.l g (L.l ^ 1) _ Y.X F.d (L.KernelAtPlace w ρ) _ L.prime hl
    (IwahoriModel.FrobeniusKernelOrder.kernelAt_isGrp L Y w ρ) hO hli hT
  exact (Nat.pow_le_pow_iff_right L.prime.one_lt).1 this
end
end EigenvectorRankOverField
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
namespace TangentKernelLine
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ]
theorem tan_line (hl : (L.l : κ) = 0) (w : W) {Y Z : AbelianSchemeWithAction O κ g} (d : Y.X.Lie) (ρ : Hom Y.X Z.X)
    (hO : Ord Y.X (L.KernelAtPlace w ρ) (L.l ^ 1)) (v v' : d.V) (hv : TanIn d (L.KernelAtPlace w ρ) v) (hv' : TanIn d (L.KernelAtPlace w ρ) v') :
    ¬ LinearIndependent κ ![v, v'] := fun hli => by
  have h := DerivedPatching.tangent_lowerBound_holds κ L.l g (L.l ^ 1) 2 Y.X d (L.KernelAtPlace w ρ) ![v, v'] L.prime hl
    (IwahoriModel.FrobeniusKernelOrder.kernelAt_isGrp L Y w ρ) hO hli (fun i => by fin_cases i <;> assumption)
  have := (Nat.pow_le_pow_iff_right L.prime.one_lt).1 h
  omega
end TangentKernelLine
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel UnitaryShimuraModels.FiniteAlgebraDimension
namespace TangentDependenceOverField
variable {κ : Type} [Field κ] {g : ℕ} {A : Type} [CommRing A] [Algebra κ A]

def kk2 (ε : A →ₐ[κ] κ) (G : Fin 2 → A →ₐ[κ] DualNumber κ) (hG : ∀ i u, (G i u).fst = ε u) :
    A →ₐ[κ] TrivSqZeroExt κ (Fin 2 → κ) where
  toFun u := TrivSqZeroExt.inl (ε u) + TrivSqZeroExt.inr (fun i => (G i u).snd)
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext i
    · simp
    · simp [TrivSqZeroExt.snd_mul, hG, smul_eq_mul, MulOpposite.smul_eq_mul_unop]
      ring
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp
  commutes' c := by
    ext i
    · simp [TrivSqZeroExt.algebraMap_eq_inl]
    · have := congrArg TrivSqZeroExt.snd ((G i).commutes c)
      simp [TrivSqZeroExt.algebraMap_eq_inl] at this
      simp [TrivSqZeroExt.algebraMap_eq_inl]
theorem proj_comp_dualNumber_pair (ε : A →ₐ[κ] κ) (G : Fin 2 → A →ₐ[κ] DualNumber κ) (hG : ∀ i u, (G i u).fst = ε u) (i : Fin 2) :
    (TrivSqZeroExt.map (LinearMap.proj i : (Fin 2 → κ) →ₗ[κ] κ)).comp (kk2 ε G hG) = G i := by
  refine AlgHom.ext fun u => ?_
  ext
  · simp [kk2, hG]
  · simp [kk2]

theorem depField {X : AbS κ g} (d : X.Lie) (S : IwahoriModel.PointSubfunctor X) (x₀ : X.P A)
    (hinj : ∀ h h' : A →ₐ[κ] DualNumber κ, P.map X h x₀ = P.map X h' x₀ → h = h')
    (hmem : ∀ h : A →ₐ[κ] DualNumber κ, S _ (P.map X h x₀)) (ε : A →ₐ[κ] κ) (hε : P.map X ε x₀ = 0)
    (hline : ∀ v v' : d.V, TanIn d S v → TanIn d S v' → ¬ LinearIndependent κ ![v, v'])
    (g₁ g₂ : A →ₐ[κ] DualNumber κ) (h₁ : ∀ u, (g₁ u).fst = ε u) (h₂ : ∀ u, (g₂ u).fst = ε u) :
    ∃ a₁ a₂ : κ, (a₁ ≠ 0 ∨ a₂ ≠ 0) ∧ ∀ u, a₁ * (g₁ u).snd + a₂ * (g₂ u).snd = 0 := by
  set G : Fin 2 → A →ₐ[κ] DualNumber κ := ![g₁, g₂]
  have hG : ∀ i u, (G i u).fst = ε u := fun i u => by fin_cases i <;> simp [G, h₁, h₂]
  set k := kk2 ε G hG
  have hy : P.map X (T' := TrivSqZeroExt κ (Fin 2 → κ) ⧸ DerivedPatching.DerivationMonomials.sI κ 2) (Ideal.Quotient.mkₐ κ (DerivedPatching.DerivationMonomials.sI κ 2))
      (P.map X k x₀) = 0 := by
    have : (Ideal.Quotient.mkₐ κ (DerivedPatching.DerivationMonomials.sI κ 2)).comp k = (Algebra.ofId κ _).comp ε := by
      refine AlgHom.ext fun t => Ideal.Quotient.eq.2 ?_
      simp [RingHom.mem_ker, TrivSqZeroExt.algebraMap_eq_inl, k, kk2]
    rw [map_map, this, ← map_map, hε, map_zero]
  obtain ⟨Lm, hL⟩ := DerivedPatching.DerivationMonomials.tan_lin d (DerivedPatching.DerivationMonomials.sI κ 2) DerivedPatching.DerivationMonomials.squareZeroIdeal_mul_self _ hy (fun c => TrivSqZeroExt.map c)
    DerivedPatching.DerivationMonomials.sJ (fun c a => by
      have : (a : TrivSqZeroExt κ (Fin 2 → κ)).fst = 0 := a.2
      ext <;> simp [this, DerivedPatching.DerivationMonomials.sJ])
  have hv : ∀ i, tv d (Lm (LinearMap.proj i)) = P.map X (G i) x₀ := fun i => by
    rw [← hL, map_map, proj_comp_dualNumber_pair]
  have hT : ∀ i, TanIn d S (Lm (LinearMap.proj i)) := fun i h => by
    rw [MiddleDegreeVanishing.DifferentialTangentAction.tan_eq, hv]; exact hmem _
  have hnd := hline _ _ (hT 0) (hT 1)
  rw [Fintype.not_linearIndependent_iff] at hnd
  obtain ⟨c, hc, i₀, hi₀⟩ := hnd
  refine ⟨c 0, c 1, ?_, fun u => ?_⟩
  · fin_cases i₀
    · exact Or.inl hi₀
    · exact Or.inr hi₀
  · let cc : (Fin 2 → κ) →ₗ[κ] κ := ∑ i, c i • LinearMap.proj i
    have h2 : Lm cc = 0 := by
      rw [← hc]; simp [cc, Fin.sum_univ_two]
    have h3 : (TrivSqZeroExt.map cc).comp k = (TrivSqZeroExt.inlAlgHom κ κ κ).comp ε :=
      hinj _ _ (by rw [← map_map, hL, h2, map_zero, ← map_map, hε, map_zero])
    have := congrArg TrivSqZeroExt.snd (DFunLike.congr_fun h3 u)
    simpa [k, kk2, cc, G, Fin.sum_univ_two] using this
end TangentDependenceOverField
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
namespace TangentRankLowerBound
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {𝒪 : ValuationSubring Ω} {T : Type} [CommRing T]
  [IsDomain T] [IsDiscreteValuationRing T] [Algebra T 𝒪] [Algebra T Ω] [IsScalarTower T 𝒪 Ω] [IsLocalHom (algebraMap T 𝒪)]
  [FaithfulSMul T Ω] {E : PlaceEmbeddings L T} {w : W}

theorem rankLow (K : LocalIsogenyCalculus) (hF : FrCalc) (hl : (L.l : T) ∈ maximalIdeal T)
    (Y Z : AbelianSchemeWithAction O T g) (ρ : Hom Y.X Z.X) (hq : IsLinearQuasiInvertible ρ) (hd : L.HasKernelDegreeAtPlace w ρ 1) (F : Frm E Y) (F' : Frm E Z) :
    Module.finrank (ResidueField 𝒪) (LinearMap.ker ((F.mat F' w ρ).map (algebraMap T (ResidueField 𝒪))).mulVecLin) ≤ 1 := by
  set σ := algebraMap T (ResidueField 𝒪)
  have hB := K.bc O W L g T (ResidueField 𝒪) σ
  obtain ⟨Y₀, a, ha⟩ := hB.1 Y
  obtain ⟨Z₀, b, hb⟩ := hB.1 Z
  obtain ⟨bh, hbh⟩ := UnitaryShimuraModels.bcHom_holds T (ResidueField 𝒪) σ g g Y.X Y₀.X a Z.X Z₀.X b ha.bc hb.bc
  have hm := (hbh ρ).1
  have hq₀ : IsLinearQuasiInvertible (bh ρ) := ((hB.2 Y Z Z Y₀ Z₀ Z₀ a b b ha hb hb).2.2 ρ (bh ρ) hm).2.1 hq
  obtain ⟨F₀, G₀, hmat⟩ := (hF O W L g T E w).2.2 (ResidueField 𝒪) σ Y Z Y₀ Z₀ a b ha hb F F'
  have hO := IwahoriModel.OrderAtPlaceMultiplicativity.order_kernelAt_baseChange L σ ha hb hm w hd
  have hl₀ : (L.l : ResidueField 𝒪) = 0 := EtaleKernelFrobenius.res_l_zero hl
  have hχ : (E.map σ).χ w (L.e w) = 1 := EigenvectorRankOverField.chi_e E σ hl₀ w
  have := EigenvectorRankOverField.rank_field hF hl₀ w hχ F₀ G₀ (bh ρ) hq₀.1 hO
  rwa [hmat ρ (bh ρ) hm w] at this
end TangentRankLowerBound
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace UnitTangentCase
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {𝒪 : ValuationSubring Ω} {T : Type} [CommRing T]
  [IsDomain T] [IsDiscreteValuationRing T] [Algebra T 𝒪] [Algebra T Ω] [IsScalarTower T 𝒪 Ω] [IsLocalHom (algebraMap T 𝒪)]
  [FaithfulSMul T Ω] {E : PlaceEmbeddings L T} {w : W}

theorem unitCase (K : LocalIsogenyCalculus) (hF : FrCalc) (hG : KernelsOnGeometricGenericFibre) (hS : IntegralPointsReduction) (hl : (L.l : T) ∈ maximalIdeal T)
    (Y Z : AbelianSchemeWithAction O T g) (ρ : Hom Y.X Z.X) (hq : IsLinearQuasiInvertible ρ) (hd : L.HasKernelDegreeAtPlace w ρ 1)
    (hinj : ∀ z : Y.X.P 𝒪, L.KernelAtPlace w ρ 𝒪 z → AbS.P.map Y.X (IsScalarTower.toAlgHom T 𝒪 (ResidueField 𝒪)) z = 0 → z = 0) :
    ∀ δ, IsDifferentialDetAt E w ρ δ → IsUnit δ := by
  have : IsAlgClosed (ResidueField 𝒪) := ValuationSubring.isAlgClosed_residueField 𝒪
  set σ := algebraMap T (ResidueField 𝒪)
  have hB := K.bc O W L g T (ResidueField 𝒪) σ
  obtain ⟨Y₀, a, ha⟩ := hB.1 Y
  obtain ⟨Z₀, b, hb⟩ := hB.1 Z
  obtain ⟨bh, hbh⟩ := UnitaryShimuraModels.bcHom_holds T (ResidueField 𝒪) σ g g Y.X Y₀.X a Z.X Z₀.X b ha.bc hb.bc
  have hm := (hbh ρ).1
  have hq₀ : IsLinearQuasiInvertible (bh ρ) := ((hB.2 Y Z Z Y₀ Z₀ Z₀ a b b ha hb hb).2.2 ρ (bh ρ) hm).2.1 hq
  have hO := IwahoriModel.OrderAtPlaceMultiplicativity.order_kernelAt_baseChange L σ ha hb hm w hd
  have hl₀ : (L.l : ResidueField 𝒪) = 0 := EtaleKernelFrobenius.res_l_zero hl
  have hχ : (E.map σ).χ w (L.e w) = 1 := EigenvectorRankOverField.chi_e E σ hl₀ w
  set red := IsScalarTower.toAlgHom T 𝒪 (ResidueField 𝒪)
  have hc𝒪 : Nat.card {z : Y.X.P 𝒪 // L.KernelAtPlace w ρ 𝒪 z} = L.l := by
    have hc := (hG O W L g Ω T w Y Z ρ hq).1 1 hd
    rw [pow_one] at hc
    have hY := (hS Ω 𝒪 T g Y.X).1
    have hZ := (hS Ω 𝒪 T g Z.X).1
    rw [← hc]
    exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.ofBijective _ hY)
      fun z => (PrimaryKernelFunctoriality.kernel_at_place_map_iff L w ρ _ hY.1 hZ.1 z).symm)
  have hcκ : Nat.card {x : Y.X.P (ResidueField 𝒪) // L.KernelAtPlace w ρ _ x} = L.l := by
    rw [← hc𝒪]
    symm
    refine Nat.card_eq_of_bijective (fun z => ⟨P.map Y.X red z.1, PrimaryKernelFunctoriality.primaryKernel_map L w ρ red z.1 z.2⟩) ⟨?_, ?_⟩
    · intro z z' h
      have h' : P.map Y.X red (z.1 - z'.1) = 0 := by
        rw [map_sub]; exact sub_eq_zero.2 (congrArg Subtype.val h)
      exact Subtype.ext (sub_eq_zero.1 (hinj _ ((PrimaryKernelSubgroup.primaryKernelAddSubgroup L w ρ (𝒪 : Type)).sub_mem z.2 z'.2) h'))
    · intro x
      obtain ⟨z, hz, hzx⟩ := (hS Ω 𝒪 T g Y.X).2 (L.KernelAtPlace w ρ) (L.l ^ 1) hd x.1 x.2
      exact ⟨⟨z, hz⟩, Subtype.ext hzx⟩
  have ht : spm (algebraMap (ResidueField 𝒪) (ResidueField 𝒪)) ≫ spm σ = spm (algebraMap T (ResidueField 𝒪)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hc₀ : Nat.card {x : Y₀.X.P (ResidueField 𝒪) // L.KernelAtPlace w (bh ρ) _ x} = L.l ^ 1 := by
    rw [pow_one, ← hcκ]
    refine Nat.card_eq_of_bijective (fun x => ⟨KernelBaseChangePoints.toP ha.bc ht x.1, (KernelBaseChangePoints.kernel_primary_iff_baseChangePoint ha hb hm w ht x.1).1 x.2⟩)
      ⟨fun x y h => Subtype.ext (KernelBaseChangePoints.baseChangePoint_injective ha.bc ht (congrArg Subtype.val h)), fun x => ?_⟩
    obtain ⟨x', hx'⟩ := KernelBaseChangePoints.baseChangePoint_surjective ha.bc ht x.1
    exact ⟨⟨x', (KernelBaseChangePoints.kernel_primary_iff_baseChangePoint ha hb hm w ht x').2 (hx' ▸ x.2)⟩, Subtype.ext hx'⟩
  rintro δ ⟨F, F', hδ⟩
  obtain ⟨F₀, G₀, hmat⟩ := (hF O W L g T E w).2.2 (ResidueField 𝒪) σ Y Z Y₀ Z₀ a b ha hb F F'
  have hnt' := ((K.fs (ResidueField 𝒪) g Y₀.X F₀.d (L.KernelAtPlace w (bh ρ)) (L.l ^ 1) hO).2.2.2.1
    (IwahoriModel.FrobeniusKernelOrder.kernelAt_isGrp L Y₀ w (bh ρ))).1 hc₀
  have hker : ∀ x, (F₀.mat G₀ w (bh ρ)) *ᵥ x = 0 → x = 0 := fun x hx =>
    EigenvectorRankOverField.wLin_inj F₀ w ((hnt' _ (EigenvectorRankOverField.tan_in hF hl₀ w hχ F₀ G₀ (bh ρ) hq₀.1 x hx)).trans (map_zero _).symm)
  have hdet : (F₀.mat G₀ w (bh ρ)).det ≠ 0 := fun h0 => by
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    exact hv (hker v hv0)
  have e : ((F.mat F' w ρ).map σ).det = σ (F.mat F' w ρ).det := (RingHom.map_det σ _).symm
  rw [hmat ρ (bh ρ) hm w, e, ← hδ] at hdet
  have h1 : σ δ = IsLocalRing.residue 𝒪 (algebraMap T 𝒪 δ) := IsScalarTower.algebraMap_apply T 𝒪 (ResidueField 𝒪) δ
  rw [h1] at hdet
  have hu : IsUnit (algebraMap T 𝒪 δ) := by
    by_contra hn
    exact hdet ((IsLocalRing.residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 hn))
  exact (isUnit_map_iff (algebraMap T 𝒪) δ).1 hu
end UnitTangentCase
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
namespace DualIsogenyDivisibility
section unit
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] (L : SplitPlaceIdempotents O W) {R : Type} [CommRing R] {g : ℕ}
theorem dvd_comp_unit_iff {u : W} {X Y Z : AbelianSchemeWithAction O R g} {f : Hom X.X Y.X} {k : Hom X.X Z.X} {b : O} (hf : IsOrderLinearHom X.i Y.i f)
    (hb : L.IsUnitAtPlace u b) : L.DividesAtPlace u (Hom.comp f (End.h (X.i b))) k ↔ L.DividesAtPlace u f k := by
  constructor
  · rintro ⟨b₁, σ, hU, E⟩
    refine ⟨b₁, Hom.comp σ (End.h (Y.i b)), hU, ?_⟩
    rw [E, hf b, Hom.comp_assoc]
  · rintro ⟨b₁, σ, hU, E⟩
    refine ⟨b₁ * b, σ, IwahoriModel.PlacesAboveResidueChar.unitAt_mul₂ L u hU hb, ?_⟩
    rw [IwahoriModel.OrderActionQuasiInverse.act_mul, ← Hom.comp_assoc, E, Hom.comp_assoc]
end unit
section main
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {𝒪 : ValuationSubring Ω} {T : Type}
  [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Algebra T 𝒪] [Algebra T Ω] [IsScalarTower T 𝒪 Ω]
  [IsLocalHom (algebraMap T 𝒪)] [FaithfulSMul T Ω] {E : PlaceEmbeddings L T} {w : W}

theorem l_zero : ((L.l : ℕ) : T ⧸ Ideal.span {((L.l : ℕ) : T)}) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {((L.l : ℕ) : T)}))]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)

theorem dual_main (K : LocalIsogenyCalculus) (hA : ConjugatePlaceDvdReversal) (hSS : StepDegreeOneIffFrobeniusKills) (hV : StepHasNonzeroResiduePoint) (hl : (L.l : T) ∈ maximalIdeal T) {t : ℕ}
    (ht : ¬ L.l ∣ t) {X : AbelianSchemeWithAction O T g}
    {c : Cl.Pic X.X.A} (C : IsogenyChainAtPlace L w t X c jA) {a : ℕ} (ha : a < 2 * Rank.r) {b : O}
    {ρ : Hom (C.y a).Y.X (C.y (a + 1)).Y.X} (hb : L.IsUnitAtPlace w b)
    (e : Hom.comp (C.y (a + 1)).f (End.h (X.i b)) = Hom.comp ρ (C.y a).f) (hq : IsLinearQuasiInvertible ρ) (hd : L.HasKernelDegreeAtPlace w ρ 1)
    {b' : O} {ρc : Hom (C.y (a + 1)).Y.X (C.y a).Y.X} (hb' : L.IsUnitAtPlace (L.c w) b')
    (e' : Hom.comp (C.y a).f (End.h (X.i b')) = Hom.comp ρc (C.y (a + 1)).f) (hqc : IsLinearQuasiInvertible ρc)
    (hdc : L.HasKernelDegreeAtPlace (L.c w) ρc 1) (F : Frm E (C.y a).Y) (F' : Frm E (C.y (a + 1)).Y) :
    (L.l : T) ∣ (F.mat F' w ρ).det ↔ ∃ y : (C.y (a + 1)).Y.X.P (ResidueField 𝒪), L.KernelAtPlace (L.c w) ρc _ y ∧ y ≠ 0 := by
  set R := T ⧸ Ideal.span {((L.l : ℕ) : T)}
  let σ : T →+* R := Ideal.Quotient.mk _
  have hl0 : ((L.l : ℕ) : R) = 0 := l_zero
  have m0 : a ∈ (jA : Finset ℕ) := Finset.mem_range.2 (by omega)
  have m1 : a + 1 ∈ (jA : Finset ℕ) := Finset.mem_range.2 (by omega)
  have wa := (C.typ a m0).2.toAtW
  have wb := (C.typ (a + 1) m1).2.toAtW
  obtain ⟨X₀, aX, oX⟩ := IwahoriModel.OrderAtPlaceMultiplicativity.exists_isActionBaseChange σ X
  obtain ⟨Ya, ea, oa⟩ := IwahoriModel.OrderAtPlaceMultiplicativity.exists_isActionBaseChange σ (C.y a).Y
  obtain ⟨Yb, eb, ob⟩ := IwahoriModel.OrderAtPlaceMultiplicativity.exists_isActionBaseChange σ (C.y (a + 1)).Y
  obtain ⟨fa, hfa⟩ := IwahoriModel.OrderAtPlaceMultiplicativity.exists_hom_of_isActionBaseChange σ oX oa (C.y a).f
  obtain ⟨fb, hfb⟩ := IwahoriModel.OrderAtPlaceMultiplicativity.exists_hom_of_isActionBaseChange σ oX ob (C.y (a + 1)).f
  obtain ⟨ρ₀, hρ₀⟩ := IwahoriModel.OrderAtPlaceMultiplicativity.exists_hom_of_isActionBaseChange σ oa ob ρ
  obtain ⟨ρc₀, hρc₀⟩ := IwahoriModel.OrderAtPlaceMultiplicativity.exists_hom_of_isActionBaseChange σ ob oa ρc
  obtain ⟨Ya', ⟨τ⟩⟩ := (K.tw O W L g R hl0).1 1 Ya
  have qτ : IsLinearQuasiInvertible τ.F := ((K.tw O W L g R hl0).2.2 1 Ya Ya' τ).1
  have qa : IsLinearQuasiInvertible fa := IwahoriModel.DivisibilityAtPlaceDescent.isLinearQuasiInvertible_baseChange oX oa hfa (IwahoriModel.IsogenyAtPlaceCancellation.isQuasiInvertible_of_isogenyAtPlace (L := L) wa)
  have qb : IsLinearQuasiInvertible fb := IwahoriModel.DivisibilityAtPlaceDescent.isLinearQuasiInvertible_baseChange oX ob hfb (IwahoriModel.IsogenyAtPlaceCancellation.isQuasiInvertible_of_isogenyAtPlace (L := L) wb)
  have e₀ : Hom.comp fb (End.h (X₀.i b)) = Hom.comp ρ₀ fa :=
    IwahoriModel.OrderAtPlaceMultiplicativity.hom_ext_of_isActionBaseChange σ oX ob (u := Hom.comp (C.y (a + 1)).f (End.h (X.i b)))
      (IwahoriModel.OrderAtPlaceMultiplicativity.hom_comp_commute_baseChange (oX.lin b) hfb) (by rw [e]; exact IwahoriModel.OrderAtPlaceMultiplicativity.hom_comp_commute_baseChange hfa hρ₀)
  have e₀' : Hom.comp fa (End.h (X₀.i b')) = Hom.comp ρc₀ fb :=
    IwahoriModel.OrderAtPlaceMultiplicativity.hom_ext_of_isActionBaseChange σ oX oa (u := Hom.comp (C.y a).f (End.h (X.i b')))
      (IwahoriModel.OrderAtPlaceMultiplicativity.hom_comp_commute_baseChange (oX.lin b') hfa) (by rw [e']; exact IwahoriModel.OrderAtPlaceMultiplicativity.hom_comp_commute_baseChange hfb hρc₀)
  let ya : Tgt X₀ t := ⟨Ya, Cl.pbc ea (C.y a).c, IwahoriModel.DivisibilityAtPlaceDescent.isPolarisation_baseChange oa (C.y a).pol, fa⟩
  let yb : Tgt X₀ t := ⟨Yb, Cl.pbc eb (C.y (a + 1)).c, IwahoriModel.DivisibilityAtPlaceDescent.isPolarisation_baseChange ob (C.y (a + 1)).pol, fb⟩
  have hAd := (hA O W L g R w t X₀ (Cl.pbc aX c) ya yb ht (IwahoriModel.DivisibilityAtPlaceDescent.isPolarisation_baseChange oX C.pol)
    (IwahoriModel.DivisibilityAtPlaceDescent.isogenyAt_baseChange L w 1 oX oa hfa wa) (IwahoriModel.DivisibilityAtPlaceDescent.isogenyAt_baseChange L w 1 oX ob hfb wb)).2 hl0 Ya' τ
  have s1 := hSS O W L g Ω 𝒪 T E w hl _ _ ρ _ hq hd ⟨F, F', rfl⟩ Ya Yb Ya' ea eb ρ₀ τ oa ob hρ₀
  have s2 := hV O W L g Ω 𝒪 T E (L.c w) hl _ _ ρc hqc hdc Yb Ya Ya' eb ea ρc₀ τ ob oa hρc₀
  rw [s1, ← s2]
  have hm : Hom.comp (L.mul Yb 1) fb = L.l • fb := by
    unfold SplitPlaceIdempotents.mul; rw [Hom.nsmul_id_comp, pow_one]
  have lG : IsOrderLinearHom X₀.i Ya'.i (Hom.comp τ.F fa) := (IwahoriModel.OrderActionQuasiInverse.q_comp qa qτ).1
  refine (IwahoriModel.OrderActionQuasiInverse.dividesAt_comp_right_iff L qa).symm.trans ?_
  rw [← e₀, dvd_comp_unit_iff L qb.1 hb]
  refine hAd.trans ?_
  rw [← IwahoriModel.OrderActionQuasiInverse.dividesAt_comp_right_iff L qb, hm, Hom.comp_assoc, ← e₀', ← Hom.comp_assoc, dvd_comp_unit_iff L lG hb']
end main
end DualIsogenyDivisibility
end UnitaryVanishing
end
end
