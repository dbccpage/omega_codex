import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyKernels.IntegralPointLifts
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.FrobeniusKernel
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.HasseMatrixOrdinary
import Gln.Reciprocity.RegularWeight.AbelianVarieties.MonogenicSubgroups.KernelOrder
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.CompositeDeterminants
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ValuativeReduction
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.Degrees
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.GL4Generation
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.SpecialisationMaps
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryCusps
namespace EtaleDualStepExclusion
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel UnitaryVanishing

theorem lieDifferential_nsmul {κ : Type} [Field κ] {g g' : ℕ} {X : AbS κ g} {Y : AbS κ g'} {d : X.Lie} {d' : Y.Lie}
    {φ : Hom X Y} {D : d.V →ₗ[κ] d'.V} (h : Lie.IsDifferentialOf d d' φ D) (n : ℕ) : Lie.IsDifferentialOf d d' (n • φ) (n • D) := by
  induction n with
  | zero => rw [zero_nsmul, zero_nsmul]; exact DifferentialTangentAction.isDifferential_zero d d'
  | succ n ih => rw [succ_nsmul, succ_nsmul]; exact DifferentialTangentAction.isDifferential_add ih h

theorem orderLinear_comp₃ {O : Type} [CommRing O] [StarRing O] {R : Type} [CommRing R] {g : ℕ} {X Y Z : AbelianSchemeWithAction O R g}
    {f : Hom X.X Y.X} {f' : Hom Y.X Z.X} (h : IsOrderLinearHom X.i Y.i f) (h' : IsOrderLinearHom Y.i Z.i f') :
    IsOrderLinearHom X.i Z.i (Hom.comp f' f) := fun b => by
  rw [Hom.comp_assoc, h b, ← Hom.comp_assoc, h' b, Hom.comp_assoc]

theorem orderLinear_action {O : Type} [CommRing O] [StarRing O] {R : Type} [CommRing R] {g : ℕ} (X : AbelianSchemeWithAction O R g) (b : O) :
    IsOrderLinearHom X.i X.i (End.h (X.i b)) := fun _ => OrderActionQuasiInverse.act_comm _ _ _

end EtaleDualStepExclusion
end UnitaryCusps

namespace UnitaryCusps
namespace EtaleDualStepExclusion
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.FiniteAlgebraDimension IwahoriModel UnitaryVanishing KernelPointGroupAtPlace
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]
  {w : W} {t : ℕ} {X : AbelianSchemeWithAction O κ g} {c : Cl.Pic X.X.A} {J : Finset ℕ}

theorem step_et (K : LocalIsogenyCalculus) (C : IsogenyChainAtPlace L w t X c J) (a : ℕ) (ha : a ∈ J) (ha1 : a + 1 ∈ J) (b : O)
    (ρ : Hom (C.y a).Y.X (C.y (a + 1)).Y.X) (hb : L.IsUnitAtPlace w b)
    (hc : Hom.comp (C.y (a + 1)).f (End.h (X.i b)) = Hom.comp ρ (C.y a).f) (x : X.X.P κ) (hxP : L.IsPrimaryPoint X w x)
    (hx1 : Hom.app (C.y (a + 1)).f _ x = 0) (hx0 : Hom.app (C.y a).f _ x ≠ 0) (d : (C.y a).Y.X.Lie) :
    ∀ v, TanIn d (L.KernelAtPlace w ρ) v → v = 0 := by
  have qa := chain_hasQuasiInverse K C a ha
  have q1 := chain_hasQuasiInverse K C (a + 1) ha1
  have qb : IsLinearQuasiInvertible (X := X) (Y := X) (End.h (X.i b)) := OrderActionQuasiInverse.q_act X (PlacesAboveResidueChar.ne_zero_of_unitAt L w hb)
  have qρ : IsLinearQuasiInvertible ρ := OrderActionQuasiInverse.q_cancel qa (hc ▸ OrderActionQuasiInverse.q_comp qb q1)
  obtain ⟨d₀, hd⟩ := (K.dg O W L g κ w (C.y a).Y (C.y (a + 1)).Y (C.y (a + 1)).Y ρ qρ).1
  have e1 := (K.dg O W L g κ w X (C.y a).Y (C.y (a + 1)).Y (C.y a).f qa).2.2.1 ρ a d₀ qρ (chain_degree C a ha) hd
  have hb0 := (K.dg O W L g κ w X X X (End.h (X.i b)) qb).2.2.2.2.2 b hb
  have e2 := (K.dg O W L g κ w X X (C.y (a + 1)).Y (End.h (X.i b)) qb).2.2.1 (C.y (a + 1)).f 0 (a + 1) q1 hb0
    (chain_degree C (a + 1) ha1)
  rw [hc] at e2
  have hq := OrderActionQuasiInverse.q_comp qa qρ
  have := (K.dg O W L g κ w X (C.y (a + 1)).Y (C.y (a + 1)).Y (Hom.comp ρ (C.y a).f) hq).2.1 _ _ e1 e2
  have hd1 : d₀ = 1 := by omega
  subst hd1
  have FS := K.fs κ g (C.y a).Y.X d (L.KernelAtPlace w ρ) (L.l ^ 1) hd
  have hy0 : L.KernelAtPlace w ρ κ (Hom.app (C.y a).f _ x) := by
    refine ⟨?_, PointsAtPlaceDichotomy.primaryAt_map_of_orderLinear L (C.typ a ha).2.lin hxP⟩
    rw [← Hom.comp_app, ← hc, Hom.comp_app]
    show Hom.app (C.y (a + 1)).f _ (Hom.app (End.h (X.i b)) _ x) = 0
    rw [← Hom.comp_app, (C.typ _ ha1).2.lin b, Hom.comp_app, hx1, map_zero]
  have hcard : Nat.card {y // L.KernelAtPlace w ρ κ y} = L.l ^ 1 := by
    have hle : Nat.card {y // L.KernelAtPlace w ρ κ y} ≤ L.l ^ 1 := FS.2.2.1
    have : Finite (kernelPointGroup L w ρ) := FS.2.1
    let y : kernelPointGroup L w ρ := ⟨_, hy0⟩
    have hy : y ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
    obtain ⟨n, hn, -⟩ := hy0.2
    have hyn : L.l ^ n • y = 0 := Subtype.ext (by simpa using hn)
    obtain ⟨m, -, hm'⟩ := (Nat.dvd_prime_pow L.prime).1 (addOrderOf_dvd_of_nsmul_eq_zero hyn)
    have hm0 : m ≠ 0 := by
      rintro rfl
      have h5 := addOrderOf_nsmul_eq_zero y
      rw [hm', pow_zero, one_nsmul] at h5
      exact hy h5
    have h3 : L.l ∣ Nat.card (kernelPointGroup L w ρ) := (dvd_pow_self L.l hm0).trans (hm' ▸ addOrderOf_dvd_natCard y)
    have pos : 0 < Nat.card (kernelPointGroup L w ρ) := Nat.card_pos
    have h4 := Nat.le_of_dvd pos h3
    change Nat.card (kernelPointGroup L w ρ) ≤ L.l ^ 1 at hle
    change Nat.card (kernelPointGroup L w ρ) = L.l ^ 1
    rw [pow_one] at hle ⊢
    omega
  exact (FS.2.2.2.1 (ModuliPoints.OrdinaryEtalePointCount.isGrp_kernelAt L w ρ)).1 hcard


theorem frobenius_divides_of_no_tangent (K : LocalIsogenyCalculus) (hRc : RkCalc) (hl : (L.l : κ) = 0) {Y Z Z' : AbelianSchemeWithAction O κ g} (hY : L.HasHeightAndDimension Y) (hZ : L.HasHeightAndDimension Z)
    (ρ : Hom Y.X Z.X) (qρ : IsOrderLinearHom Y.i Z.i ρ) (σ : Hom Z.X Y.X) (lσ : IsOrderLinearHom Z.i Y.i σ) (ψ : Hom Y.X Y.X)
    (hσρ : Hom.comp σ ρ = L.l • ψ) (dY : Y.X.Lie) (het : ∀ v, TanIn dY (L.KernelAtPlace w ρ) v → v = 0)
    (τ : L.FrobeniusTwistData₃ 1 Z Z') : L.DividesAtPlace w τ.F σ := by
  let dZ := Classical.choice (PointsAtPlaceDichotomy.lie_ex Z.X)
  refine ((K.dz O W L g κ hl w Z Z' τ dZ).2.1 Y σ lσ).2.2 ?_
  obtain ⟨Dρ, hDρ⟩ := DifferentialTangentAction.exists_isDifferential₂ dY dZ ρ
  have hin : ∀ u ∈ L.LieAlgebraPart w Y dY, Dρ u ∈ L.LieAlgebraPart w Z dZ := fun u hu => by
    rw [DifferentialTangentAction.mem_lieAlgebraPart_iff L hl Y dY w _ (DifferentialTangentAction.isDifferential_actionDifferential Y.i dY)] at hu
    rw [DifferentialTangentAction.mem_lieAlgebraPart_iff L hl Z dZ w _ (DifferentialTangentAction.isDifferential_actionDifferential Z.i dZ)]
    have h2 := DifferentialTangentAction.isDifferential_comp₃ hDρ (DifferentialTangentAction.isDifferential_actionDifferential Z.i dZ (L.e w))
    rw [← qρ (L.e w)] at h2
    have e := DifferentialTangentAction.isDifferential_unique₃ (DifferentialTangentAction.isDifferential_comp₃ (DifferentialTangentAction.isDifferential_actionDifferential Y.i dY (L.e w)) hDρ) h2
    have := LinearMap.congr_fun e u
    simp only [LinearMap.comp_apply] at this
    rw [← this, hu]
  let φ : L.LieAlgebraPart w Y dY →ₗ[κ] L.LieAlgebraPart w Z dZ := (Dρ.domRestrict _).codRestrict _ (fun u => hin u.1 u.2)
  have inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have hu' : Dρ u.1 = 0 := congrArg Subtype.val hu
    have hT : u.1 ∈ L.TangentKernelAt w Y dY ρ := (FrobeniusKernelOrder.mem_tangentKernel_iff_derivative_eq_zero L hl dY ρ w).2 ⟨u.2, fun d₂ D₂ hD₂ =>
      tangentVector_injective d₂ (by rw [← app_tv_eq_tv_of_isD hD₂ u.1, app_tv_eq_tv_of_isD hDρ u.1, hu', map_zero, map_zero])⟩
    exact Subtype.ext (het _ ((DifferentialTangentAction.mem_tangentKernelAt_iff L hl Y dY ρ w _).1 hT))
  have fY : Module.finrank κ (L.LieAlgebraPart w Y dY) = Rank.r := ((hRc O W L g κ hl Y).1 dY (fun u => (hY u).1)).2 hY w
  have fZ : Module.finrank κ (L.LieAlgebraPart w Z dZ) = Rank.r := ((hRc O W L g κ hl Z).1 dZ (fun u => (hZ u).1)).2 hZ w
  have surj : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (fY.trans fZ.symm)).1 inj
  refine le_antisymm inf_le_left fun v hv => (FrobeniusKernelOrder.mem_tangentKernel_iff_derivative_eq_zero L hl dZ σ w).2 ⟨hv, fun d'' D hD => ?_⟩
  obtain ⟨u, hu⟩ := surj ⟨v, hv⟩
  have hv' : Dρ u.1 = v := congrArg Subtype.val hu
  rw [← hv']
  obtain ⟨E, hE⟩ := DifferentialTangentAction.exists_isDifferential₂ dY d'' ψ
  have h0 := DifferentialTangentAction.isDifferential_comp₃ hDρ hD
  rw [hσρ] at h0
  have e := DifferentialTangentAction.isDifferential_unique₃ h0 (lieDifferential_nsmul hE L.l)
  have := LinearMap.congr_fun e u.1
  rw [LinearMap.comp_apply] at this
  rw [this, LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul κ, hl, zero_smul]


theorem not_etale_and_dualEtale (K : LocalIsogenyCalculus) (hRc : RkCalc) (hA : ConjugatePlaceDvdReversal) (hl : (L.l : κ) = 0) (C : IsogenyChainAtPlace L w t X c J) (ht : ¬ L.l ∣ t)
    (hR : L.HasHeightAndDimension X) (a : ℕ) (ha : a ∈ J) (ha1 : a + 1 ∈ J) : ¬ (C.StE κ a (a + 1) ∧ C.StM κ a (a + 1)) := by
  rintro ⟨⟨x, hxP, hx1, hx0⟩, ⟨x', hx'P, hx'0, hx'1⟩⟩
  obtain ⟨b, ρ, hb, hc⟩ := C.dv a ha (a + 1) ha1 (Nat.le_succ a)
  have qa := chain_hasQuasiInverse K C a ha
  have q1 := chain_hasQuasiInverse K C (a + 1) ha1
  have qb : IsLinearQuasiInvertible (X := X) (Y := X) (End.h (X.i b)) := OrderActionQuasiInverse.q_act X (PlacesAboveResidueChar.ne_zero_of_unitAt L w hb)
  have qρ : IsLinearQuasiInvertible ρ := OrderActionQuasiInverse.q_cancel qa (hc ▸ OrderActionQuasiInverse.q_comp qb q1)
  have het := step_et K C a ha ha1 b ρ hb hc x hxP hx1 hx0 (Classical.choice (PointsAtPlaceDichotomy.lie_ex _))
  obtain ⟨b₁, σ₁, hb₁, hc₁⟩ := (C.typ (a + 1) ha1).2.dv
  have lσ₁ : IsOrderLinearHom (C.y (a + 1)).Y.i X.i σ₁ :=
    OrderActionQuasiInverse.lin_cancel q1 (hc₁ ▸ orderLinear_comp₃ (orderLinear_action X b₁) (IsogenyAtPlaceCancellation.mul_lin L X 1))
  have lσ := orderLinear_comp₃ lσ₁ (C.typ a ha).2.lin
  have hσρ : Hom.comp (Hom.comp (C.y a).f σ₁) ρ = L.l • End.h ((C.y a).Y.i (b₁ * b)) := by
    apply OrderActionQuasiInverse.cancel qa.2
    rw [Hom.comp_assoc, ← hc, Hom.comp_assoc, ← Hom.comp_assoc σ₁, ← hc₁, Hom.nsmul_comp, Hom.id_comp,
      Hom.nsmul_comp, Hom.comp_nsmul, ← OrderActionQuasiInverse.act_mul, (C.typ a ha).2.lin, Hom.nsmul_comp, pow_one]
  have RkA : L.HasHeightAndDimension (C.y a).Y := ((hRc O W L g κ hl X).2 hR).1 _ _ qa
  have RkB : L.HasHeightAndDimension (C.y (a + 1)).Y := ((hRc O W L g κ hl X).2 hR).1 _ _ q1
  obtain ⟨Y', ⟨τ⟩⟩ := (K.tw O W L g κ hl).1 1 (C.y (a + 1)).Y
  have hDv := frobenius_divides_of_no_tangent K hRc hl RkA RkB ρ qρ.1 _ lσ _ hσρ _ het τ
  have hD1 : L.DividesAtPlace w (Hom.comp τ.F (C.y (a + 1)).f) (L.l • (C.y a).f) := by
    refine OrderActionQuasiInverse.dividesAt_trans L (OrderActionQuasiInverse.dividesAt_comp_right L (C.typ _ ha1).2.lin hDv) ⟨b₁, Hom.id _, hb₁, ?_⟩
    rw [Hom.id_comp, Hom.comp_assoc, ← hc₁, Hom.nsmul_id_comp, Hom.comp_nsmul, Hom.nsmul_comp, pow_one]
  have atA := ((K.atPlace₃ O W L g κ w X (C.y a).Y (C.y a).Y c (C.y a).c (C.y a).c).2 1 (C.y a).f
    (C.typ a ha).2.toAtW).2.1
  have atB := ((K.atPlace₃ O W L g κ w X (C.y (a + 1)).Y (C.y (a + 1)).Y c (C.y (a + 1)).c (C.y (a + 1)).c).2 1
    (C.y (a + 1)).f (C.typ (a + 1) ha1).2.toAtW).2.1
  have key := ((hA O W L g κ (L.c w) t X c (C.y (a + 1)) (C.y a) ht C.pol atB atA).2 hl Y' τ).2
    (by rw [L.cc]; exact hD1)
  have qF := ((K.tw O W L g κ hl).2.2 1 _ _ τ).1
  have hk := OrderActionQuasiInverse.kernelAt_le_of_dividesAt L (orderLinear_comp₃ (C.typ _ ha1).2.lin qF.1) key κ x' ⟨hx'0, hx'P⟩
  apply hx'1
  have hk1 := hk.1
  rw [Hom.comp_app] at hk1
  refine (_root_.IwahoriModel.SG.HasseMatrixOrdinary.frob_bij (σ := τ.σ) (ℓ := L.l ^ 1) τ.hσ (by rw [pow_one]; exact L.prime) τ.bc τ.frob).1 ?_
  rw [map_zero]
  exact hk1

end EtaleDualStepExclusion
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Polynomial
open scoped Matrix
noncomputable section
namespace UnitaryCusps
namespace AdjugateDeterminantTangent
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS

theorem adj_ne {K : Type} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (hd : A.det = 0)
    (hk : Module.finrank K (LinearMap.ker A.mulVecLin) ≤ 1) : ∃ i j, A.adjugate i j ≠ 0 := by
  have hnu : ¬ IsUnit A := by rw [Matrix.isUnit_iff_isUnit_det, hd]; exact not_isUnit_zero
  have hni : ¬ Function.Injective A.mulVec := fun h => hnu (Matrix.mulVec_injective_iff_isUnit.1 h)
  have hns : ¬ Function.Surjective A.mulVec := fun h => hnu (Matrix.mulVec_surjective_iff_isUnit.1 h)
  obtain ⟨x, hx0, hx⟩ : ∃ x, x ≠ 0 ∧ A *ᵥ x = 0 := by
    by_contra hc; push Not at hc
    refine hni fun a b e => ?_
    by_contra hab
    have := hc (a - b) (sub_ne_zero.2 hab)
    rw [Matrix.mulVec_sub, e, sub_self] at this; exact this rfl
  obtain ⟨b, hb⟩ : ∃ b, ∀ y, A *ᵥ y ≠ b := by
    by_contra hc; push Not at hc; exact hns hc
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.1 hx0
  by_contra hall; push Not at hall
  have hadj : A.adjugate = 0 := Matrix.ext hall
  have hdi : (A.updateCol i b).det = 0 := by
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, hadj, Matrix.zero_mulVec]; rfl
  have hnu' : ¬ IsUnit (A.updateCol i b) := by rw [Matrix.isUnit_iff_isUnit_det, hdi]; exact not_isUnit_zero
  obtain ⟨y, hy0, hy⟩ : ∃ y, y ≠ 0 ∧ (A.updateCol i b) *ᵥ y = 0 := by
    by_contra hc; push Not at hc
    refine hnu' (Matrix.mulVec_injective_iff_isUnit.1 fun a c e => ?_)
    by_contra hac
    have := hc (a - c) (sub_ne_zero.2 hac)
    rw [Matrix.mulVec_sub, e, sub_self] at this; exact this rfl
  have key : (A.updateCol i b) *ᵥ y = A *ᵥ (Function.update y i 0) + y i • b := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.updateCol_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Function.update_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have e : ∀ j ∈ Finset.univ.erase i, (if j = i then b k else A k j) * y j =
        A k j * (if j = i then 0 else y j) := fun j hj => by simp [Finset.ne_of_mem_erase hj]
    rw [Finset.sum_congr rfl e]
    simp only [if_true, mul_zero, zero_add]
    ring
  have hyi : y i = 0 := by
    by_contra hyi
    refine hb ((y i)⁻¹ • -(Function.update y i 0)) ?_
    rw [Matrix.mulVec_smul, Matrix.mulVec_neg]
    have h2 : A *ᵥ Function.update y i 0 = -(y i • b) := by rw [hy] at key; exact eq_neg_of_add_eq_zero_left key.symm
    rw [h2, neg_neg, smul_smul, inv_mul_cancel₀ hyi, one_smul]
  have hyk : A *ᵥ y = 0 := by
    rw [hy, Function.update_eq_self_iff.2 hyi.symm, hyi, zero_smul, add_zero] at key
    exact key.symm
  obtain ⟨v, hv⟩ := finrank_le_one_iff.1 hk
  obtain ⟨a, ha⟩ := hv ⟨x, hx⟩
  obtain ⟨c, hc⟩ := hv ⟨y, hyk⟩
  have ha' : a * (v : Fin n → K) i = x i := by
    have := congrArg (fun u : LinearMap.ker A.mulVecLin => (u : Fin n → K) i) ha; simpa using this
  have hc' : c * (v : Fin n → K) i = y i := by
    have := congrArg (fun u : LinearMap.ker A.mulVecLin => (u : Fin n → K) i) hc; simpa using this
  have hvi : (v : Fin n → K) i ≠ 0 := fun h => hi (by rw [← ha', h, mul_zero])
  have hc0 : c = 0 := by
    rw [hyi] at hc'; exact (mul_eq_zero.1 hc').resolve_right hvi
  apply hy0
  have := congrArg Subtype.val hc
  rw [hc0, zero_smul] at this
  exact this.symm

theorem det_dvd {T K : Type} [CommRing T] [Field K] {n : ℕ} (f : T →+* K) (hf : ∀ x, f x ≠ 0 → IsUnit x)
    (M M' : Matrix (Fin n) (Fin n) T) {c : T} (h : M' * M = c • (1 : Matrix (Fin n) (Fin n) T))
    (hk : Module.finrank K (LinearMap.ker (M.map f).mulVecLin) ≤ 1) : M.det ∣ c := by
  by_cases hd : (M.map f).det = 0
  · obtain ⟨i, j, hij⟩ := adj_ne _ hd hk
    have e1 : (M.map f).adjugate = (M.adjugate).map f := (RingHom.map_adjugate f M).symm
    rw [e1, Matrix.map_apply] at hij
    have hu := hf _ hij
    have e2 : M.det • M' = c • M.adjugate := by
      calc M.det • M' = M' * (M * M.adjugate) := by rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
        _ = (M' * M) * M.adjugate := by rw [Matrix.mul_assoc]
        _ = c • M.adjugate := by rw [h, Matrix.smul_mul, Matrix.one_mul]
    have e3 : M.det * M' i j = c * M.adjugate i j := by
      have := congrFun (congrFun e2 i) j; simpa using this
    exact (hu.dvd_mul_right).1 ⟨M' i j, by rw [e3]⟩
  · have : f M.det ≠ 0 := by rw [RingHom.map_det]; exact hd
    exact (hf _ this).dvd

theorem pt_eq {R : Type} [CommRing R] {g : ℕ} (X : AbS R g) (A : Type) [CommRing A] [Algebra R A] [Subsingleton A]
    (x y : X.P A) : x = y := by
  apply Subtype.ext
  have : IsEmpty (Sp A) := inferInstanceAs (IsEmpty (PrimeSpectrum A))
  exact (cancel_epi (Scheme.emptyTo _)).1 (Scheme.empty_ext _ _)

theorem cong_unit {R : Type} [CommRing R] {g : ℕ} {X : AbS R g} {A : Type} [CommRing A] [Algebra R A] {a : A}
    (ha : IsUnit a) (z : X.P A) : UnitaryVanishing.Cong a z := by
  have : Subsingleton (A ⧸ Ideal.span {a}) :=
    Ideal.Quotient.subsingleton_iff.2 (Ideal.span_singleton_eq_top.2 ha)
  exact pt_eq X _ _ _

theorem red_of_cong {R : Type} [CommRing R] {g : ℕ} {X : AbS R g} {B : Type} [CommRing B] [IsLocalRing B] [Algebra R B]
    {a : B} (ha : ¬ IsUnit a) {z : X.P B} (h : UnitaryVanishing.Cong a z) :
    P.map X (IsScalarTower.toAlgHom R B (ResidueField B)) z = 0 := by
  have hm : a ∈ maximalIdeal B := ha
  let φ : (B ⧸ Ideal.span {a}) →ₐ[R] ResidueField B :=
    Ideal.Quotient.liftₐ (Ideal.span {a}) (IsScalarTower.toAlgHom R B (ResidueField B)) (fun x hx => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
      show residue B (c * a) = 0
      rw [map_mul, (residue_eq_zero_iff a).2 hm, mul_zero])
  have e : φ.comp (Ideal.Quotient.mkₐ R (Ideal.span {a})) = IsScalarTower.toAlgHom R B (ResidueField B) :=
    AlgHom.ext fun x => rfl
  rw [← e, ← UnitaryShimuraModels.ReductionValuativeLifting.P_map_comp]
  unfold UnitaryVanishing.Cong at h
  rw [h, map_zero]

theorem card_ne {G : Type} [AddCommGroup G] (p : G → Prop) (h0 : p 0) {n : ℕ} (hn : Nat.card {z // p z} = n) :
    Nat.card {z // p z ∧ z ≠ 0} = n - 1 := by
  have e1 : Nat.card {z // p z ∧ z ≠ 0} = ({z | p z} \ {0} : Set G).ncard := by
    rw [← Nat.card_coe_set_eq]; rfl
  rw [e1, Set.ncard_sdiff_singleton_of_mem (show (0 : G) ∈ {z | p z} from h0), ← Nat.card_coe_set_eq]
  exact congrArg (· - 1) hn

theorem coeff_one_assoc {B : Type} [CommRing B] [IsDomain B] {ι : Type} [Fintype ι] (Q : B[X]) (hm : Q.Monic)
    (hdeg : Q.natDegree = Fintype.card ι + 1) (t : ι → B) (ht : Function.Injective t) (h0 : ∀ i, t i ≠ 0)
    (hr0 : Q.eval 0 = 0) (hr : ∀ i, Q.eval (t i) = 0) : Associated (Q.coeff 1) (∏ i, t i) := by
  classical
  set R : B[X] := X * ∏ i, (X - C (t i)) with hRdef
  have hP : (∏ i, (X - C (t i))).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hR : R.Monic := monic_X.mul hP
  have hRd : R.natDegree = Fintype.card ι + 1 := by
    rw [hRdef, monic_X.natDegree_mul hP, natDegree_X, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp [add_comm]
  set s : Finset B := insert 0 (Finset.univ.image t)
  have hs : s.card = Fintype.card ι + 1 := by
    rw [Finset.card_insert_of_notMem (by simp [h0]), Finset.card_image_of_injective _ ht, Finset.card_univ]
  have hQR : Q = R := by
    apply Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq s
    · rw [hs]
      calc (Q - R).degree < Q.degree := degree_sub_lt_left (by rw [degree_eq_natDegree hm.ne_zero,
              degree_eq_natDegree hR.ne_zero, hdeg, hRd]) hm.ne_zero (by rw [hm.leadingCoeff, hR.leadingCoeff])
        _ = ((Fintype.card ι + 1 : ℕ) : WithBot ℕ) := by rw [degree_eq_natDegree hm.ne_zero, hdeg]
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · simp [hRdef, hr0]
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        rw [hr i, hRdef, eval_mul, eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp), mul_zero]
  rw [hQR, hRdef, coeff_X_mul, coeff_zero_eq_eval_zero, eval_prod]
  simp only [eval_sub, eval_X, eval_C, zero_sub]
  rw [Finset.prod_neg]
  exact associated_unit_mul_left _ _ ((isUnit_neg_one).pow _)

end AdjugateDeterminantTangent
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Polynomial
open scoped Matrix
noncomputable section
namespace UnitaryCusps
namespace AdjugateDeterminantTangent
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel UnitaryVanishing

section
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {𝒪 : ValuationSubring Ω} {T : Type} [CommRing T]
  [IsDomain T] [IsDiscreteValuationRing T] [Algebra T 𝒪] [Algebra T Ω] [IsScalarTower T 𝒪 Ω] [IsLocalHom (algebraMap T 𝒪)]
  [FaithfulSMul T Ω] {w : W}
theorem card_int (hG : KernelsOnGeometricGenericFibre) (hS : IntegralPointsReduction) (Y Z : AbelianSchemeWithAction O T g) (ρ : Hom Y.X Z.X) (hq : IsLinearQuasiInvertible ρ) (hd : L.HasKernelDegreeAtPlace w ρ 1) :
    Nat.card {z : Y.X.P 𝒪 // L.KernelAtPlace w ρ 𝒪 z} = L.l := by
  have hc := (hG O W L g Ω T w Y Z ρ hq).1 1 hd
  rw [pow_one] at hc
  have hY := (hS Ω 𝒪 T g Y.X).1
  have hZ := (hS Ω 𝒪 T g Z.X).1
  rw [← hc]
  exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.ofBijective _ hY)
    fun z => (PrimaryKernelFunctoriality.kernel_at_place_map_iff L w ρ _ hY.1 hZ.1 z).symm)
end

theorem stepD_core (hF : FrCalc) (hG : KernelsOnGeometricGenericFibre) (hS : IntegralPointsReduction) (hM : StepKernelEtaleOrMonogenic) : StepDetEqProdValuations := by
  intro O _ _ _ _ _ W _ L g Ω _ _ _ 𝒪 T _ _ _ _ _ _ _ _ E w hl Y Z F F' ρ hρ hd
  obtain ⟨hDv, hc, hker⟩ := hM O W L g Ω 𝒪 T E w hl Y Z ρ hρ hd
  have hcard := card_int (𝒪 := 𝒪) (w := w) hG hS Y Z ρ hρ hd
  have hcard' := card_ne (fun z => L.KernelAtPlace w ρ 𝒪 z) (PrimaryKernelSubgroup.zero_mem_primaryKernel L w ρ 𝒪) hcard
  have hres : ∀ x : T, algebraMap T (ResidueField 𝒪) x ≠ 0 → IsUnit x := fun x hx => by
    rw [IsScalarTower.algebraMap_apply T 𝒪 (ResidueField 𝒪)] at hx
    exact isUnit_of_map_unit (algebraMap T 𝒪) x ((residue_ne_zero_iff_isUnit _).1 hx)
  have hdl : (F.mat F' w ρ).det ∣ (L.l : T) := by
    obtain ⟨b, ρ', hb, e⟩ := hDv
    have hrel : F'.mat F w ρ' * F.mat F' w ρ = ((L.l : T) * E.χ w b) • (1 : Matrix _ _ T) := by
      rw [← FrameDeterminantComposite.mat_comp hF F F' F hρ.1 ρ', ← e, FrameDeterminantComposite.mat_comp hF F F F (FrameDeterminantComposite.act_lin Y b),
        ((hF O W L g T E w).2.1 Y F).2 b,
        show L.mul Y 1 = (L.l ^ 1) • Hom.id Y.X from rfl, ((hF O W L g T E w).1 Y Y F F _).2.1,
        FrameDeterminantComposite.mat_id hF F, ← Nat.cast_smul_eq_nsmul T]
      simp [smul_smul]
      rw [mul_comm]
    have h1 := det_dvd (algebraMap T (ResidueField 𝒪)) hres _ _ hrel (hker F F')
    exact ((E.un w b hb).dvd_mul_right).1 h1
  rcases hc with ⟨hinj, -, hu⟩ | ⟨-, Q, x₀, hP, hδP⟩
  · refine ⟨⟨fun _ => 1, hcard', fun z => ⟨one_ne_zero, fun a => ⟨fun h => ?_,
      fun h => cong_unit (isUnit_of_dvd_one h) _⟩⟩, ?_⟩, hker F F', hDv, hdl⟩
    · by_contra hna
      exact z.2.2 (hinj z.1 z.2.1 (red_of_cong (fun hu' => hna hu'.dvd) h))
    · rw [finprod_one]
      exact associated_one_iff_isUnit.2 ((hu _ ⟨F, F', rfl⟩).map _)
  · classical
    have hrep := fun (z : {z : Y.X.P 𝒪 // L.KernelAtPlace w ρ 𝒪 z ∧ z ≠ 0}) => ((hP.rep 𝒪 z.1).1.1 z.2.1)
    let hz := fun z => Classical.choose (hrep z)
    have hzs : ∀ z, AbS.P.map Y.X (hz z) x₀ = z.1 := fun z => Classical.choose_spec (hrep z)
    let τ := fun z => hz z (AdjoinRoot.root Q)
    have hτ0 : ∀ z, τ z ≠ 0 := fun z h0 => z.2.2 (by rw [← hzs z]; exact ((hP.rep 𝒪 z.1).2.2 (hz z)).2 h0)
    have hcong : ∀ z (a : 𝒪), Cong a z.1 ↔ a ∣ τ z := fun z a => by
      unfold Cong
      rw [← hzs z, UnitaryShimuraModels.ReductionValuativeLifting.P_map_comp, (hP.rep (𝒪 ⧸ Ideal.span {a}) 0).2.2, AlgHom.comp_apply,
        Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have hinj : Function.Injective τ := fun z z' e => by
      have : hz z = hz z' := AdjoinRoot.algHom_ext e
      exact Subtype.ext (by rw [← hzs z, ← hzs z', this])
    have hroot : ∀ z, (Q.map (algebraMap T 𝒪)).eval (τ z) = 0 := fun z => by
      rw [eval_map_algebraMap, aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
    have h2 := L.prime.two_le
    have hfin : Finite {z : Y.X.P 𝒪 // L.KernelAtPlace w ρ 𝒪 z ∧ z ≠ 0} :=
      Nat.finite_of_card_ne_zero (by rw [hcard']; omega)
    letI := Fintype.ofFinite {z : Y.X.P 𝒪 // L.KernelAtPlace w ρ 𝒪 z ∧ z ≠ 0}
    have hca : Fintype.card {z : Y.X.P 𝒪 // L.KernelAtPlace w ρ 𝒪 z ∧ z ≠ 0} = L.l - 1 := by
      rw [← Nat.card_eq_fintype_card, hcard']
    have hmon := hP.monic.map (algebraMap T 𝒪)
    have hdeg : (Q.map (algebraMap T 𝒪)).natDegree = Fintype.card {z : Y.X.P 𝒪 // L.KernelAtPlace w ρ 𝒪 z ∧ z ≠ 0} + 1 := by
      rw [hP.monic.natDegree_map, hP.deg, hca]; omega
    have hr0 : (Q.map (algebraMap T 𝒪)).eval 0 = 0 := by
      rw [← coeff_zero_eq_eval_zero, coeff_map, hP.zero, map_zero]
    have hA := coeff_one_assoc _ hmon hdeg τ hinj hτ0 hr0 hroot
    rw [coeff_map] at hA
    refine ⟨⟨τ, hcard', fun z => ⟨hτ0 z, hcong z⟩, ?_⟩, hker F F', hDv, hdl⟩
    rw [finprod_eq_prod_of_fintype]
    exact ((hδP _ ⟨F, F', rfl⟩).map (algebraMap T 𝒪)).trans hA

end AdjugateDeterminantTangent
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Polynomial
open scoped Matrix
noncomputable section
namespace UnitaryCusps
namespace AdjugateDeterminantTangent
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel UnitaryVanishing
section mono
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {𝒪 : ValuationSubring Ω} {T : Type} [CommRing T]
  [IsDomain T] [IsDiscreteValuationRing T] [Algebra T 𝒪] [Algebra T Ω] [IsScalarTower T 𝒪 Ω] [IsLocalHom (algebraMap T 𝒪)]
  [FaithfulSMul T Ω] {E : PlaceEmbeddings L T} {w : W}


theorem fac_ker {K : Type} [Field K] {n : ℕ} (M N : Matrix (Fin n) (Fin n) K) (h : ∀ v, M *ᵥ v = 0 → N *ᵥ v = 0) :
    ∃ C : Matrix (Fin n) (Fin n) K, N = C * M := by
  have hk : LinearMap.ker M.mulVecLin ≤ LinearMap.ker N.mulVecLin := fun v hv => h v hv
  let g0 := (LinearMap.ker M.mulVecLin).liftQ N.mulVecLin hk
  let g1 : LinearMap.range M.mulVecLin →ₗ[K] (Fin n → K) :=
    g0.comp (M.mulVecLin.quotKerEquivRange.symm : LinearMap.range M.mulVecLin →ₗ[K] _)
  obtain ⟨g2, hg2⟩ := LinearMap.exists_extend g1
  have key : ∀ v, g2 (M *ᵥ v) = N *ᵥ v := fun v => by
    have e := congrArg (fun φ => φ ⟨M.mulVecLin v, LinearMap.mem_range_self _ v⟩) hg2
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at e
    have e2 : g1 ⟨M.mulVecLin v, LinearMap.mem_range_self _ v⟩ = N *ᵥ v := by
      show g0 (M.mulVecLin.quotKerEquivRange.symm ⟨M.mulVecLin v, _⟩) = _
      rw [LinearMap.quotKerEquivRange_symm_apply_image]; rfl
    rw [← e2, ← e]; rfl
  refine ⟨LinearMap.toMatrix' g2, ?_⟩
  ext i j
  have e1 : (N *ᵥ Pi.single j 1) i = N i j := by simp
  have e2 : ((LinearMap.toMatrix' g2 * M) *ᵥ Pi.single j 1) i = (LinearMap.toMatrix' g2 * M) i j := by simp
  rw [← e1, ← e2, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, key]

theorem gcd_ex {Ω : Type} [Field Ω] {𝒪 : ValuationSubring Ω} (t : 𝒪) (ht : t ≠ 0) (ht' : t ∈ maximalIdeal 𝒪)
    {ι : Type} [Finite ι] (d : ι → 𝒪) (hd : ∀ i, d i ∈ maximalIdeal 𝒪) :
    ∃ a : 𝒪, a ∈ maximalIdeal 𝒪 ∧ a ≠ 0 ∧ a ∣ t ∧ ∀ i, a ∣ d i := by
  set J : Ideal 𝒪 := Ideal.span (insert t (Set.range d))
  have hfg : J.FG := Submodule.fg_span ((Set.finite_range d).insert t)
  obtain ⟨a, ha⟩ := (IsBezout.isPrincipal_of_FG J hfg).principal
  have hmem : ∀ x, x ∈ J ↔ a ∣ x := fun x => by
    rw [ha]; exact Ideal.mem_span_singleton
  have hle : J ≤ maximalIdeal 𝒪 := Ideal.span_le.2 (by
    rintro x (rfl | ⟨i, rfl⟩)
    · exact ht'
    · exact hd i)
  have haJ : a ∈ J := (hmem a).2 dvd_rfl
  have htJ : t ∈ J := Ideal.subset_span (Set.mem_insert _ _)
  refine ⟨a, hle haJ, fun h0 => ht ?_, (hmem t).1 htJ, fun i => (hmem _).1 (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))⟩
  obtain ⟨c, hc⟩ := (hmem t).1 htJ
  rw [hc, h0, zero_mul]

theorem ker_sub {K : Type} [Field K] {n : ℕ} (M N : Matrix (Fin n) (Fin n) K)
    (hker : Module.finrank K (LinearMap.ker M.mulVecLin) ≤ 1) (x : Fin n → K) (hx : x ≠ 0)
    (h1 : M *ᵥ x = 0) (h2 : N *ᵥ x = 0) (v : Fin n → K) (hv : M *ᵥ v = 0) : N *ᵥ v = 0 := by
  obtain ⟨v₀, hv₀⟩ := finrank_le_one_iff.1 hker
  obtain ⟨a, ha⟩ := hv₀ ⟨x, h1⟩
  obtain ⟨b, hb⟩ := hv₀ ⟨v, hv⟩
  have ha' : a • (v₀ : Fin n → K) = x := congrArg Subtype.val ha
  have hb' : b • (v₀ : Fin n → K) = v := congrArg Subtype.val hb
  have ha0 : a ≠ 0 := fun h => hx (by rw [← ha', h, zero_smul])
  have : v = (b * a⁻¹) • x := by rw [← ha', smul_smul, mul_assoc, inv_mul_cancel₀ ha0, mul_one, hb']
  rw [this, Matrix.mulVec_smul, h2, smul_zero]

theorem lift_fac {B : Type} [CommRing B] [IsLocalRing B] {n : ℕ} (M N : Matrix (Fin n) (Fin n) B)
    (Cb : Matrix (Fin n) (Fin n) (ResidueField B)) (h : N.map (residue B) = Cb * M.map (residue B)) :
    ∃ C : Matrix (Fin n) (Fin n) B, ∀ i j, (N - C * M) i j ∈ maximalIdeal B := by
  classical
  let C : Matrix (Fin n) (Fin n) B := fun i j => Classical.choose (residue_surjective (Cb i j))
  have hC : C.map (residue B) = Cb := Matrix.ext fun i j => Classical.choose_spec (residue_surjective (Cb i j))
  refine ⟨C, fun i j => ?_⟩
  rw [← residue_eq_zero_iff, Matrix.sub_apply, map_sub, RingHom.map_matrix_mul, hC, ← h, Matrix.map_apply, sub_self]

theorem sq_zero {B : Type} [CommRing B] {t a : B} (hat : a ∣ t) :
    Ideal.span {Ideal.Quotient.mk (Ideal.span {t * a}) t} * Ideal.span {Ideal.Quotient.mk (Ideal.span {t * a}) t} = ⊥ := by
  rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_eq_bot, ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact mul_dvd_mul_left t hat

theorem red_zero {R : Type} [CommRing R] {g : ℕ} {X : AbS R g} {B : Type} [CommRing B] [Algebra R B] {t a : B}
    {z : X.P B} (hz : UnitaryVanishing.Cong t z) :
    AbS.P.map X (Ideal.Quotient.mkₐ R (Ideal.span {Ideal.Quotient.mk (Ideal.span {t * a}) t}))
      (AbS.P.map X (Ideal.Quotient.mkₐ R (Ideal.span {t * a})) z) = 0 := by
  let q := Ideal.Quotient.mkₐ R (Ideal.span {t * a})
  let φ : (B ⧸ Ideal.span {t}) →ₐ[R] _ :=
    Ideal.Quotient.liftₐ (Ideal.span {t})
      ((Ideal.Quotient.mkₐ R (Ideal.span {Ideal.Quotient.mk (Ideal.span {t * a}) t})).comp q) (fun s hs => by
        obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hs
        show Ideal.Quotient.mk _ (q (y * t)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, map_mul]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
  have e : φ.comp (Ideal.Quotient.mkₐ R (Ideal.span {t})) =
      (Ideal.Quotient.mkₐ R (Ideal.span {Ideal.Quotient.mk (Ideal.span {t * a}) t})).comp q := AlgHom.ext fun s => rfl
  rw [UnitaryShimuraModels.ReductionValuativeLifting.P_map_comp, ← e, ← UnitaryShimuraModels.ReductionValuativeLifting.P_map_comp]
  unfold UnitaryVanishing.Cong at hz
  rw [hz, map_zero]

theorem mat_cond {B : Type} [CommRing B] [IsDomain B] {n : ℕ} {t a : B} (ht0 : t ≠ 0) (M N C : Matrix (Fin n) (Fin n) B)
    (had : ∀ i j, a ∣ (N - C * M) i j) (y : Fin n → B ⧸ Ideal.span {t * a})
    (hy : ∀ k, Ideal.Quotient.mk _ t * (M.map (Ideal.Quotient.mk (Ideal.span {t * a})) *ᵥ y) k = 0) (k : Fin n) :
    Ideal.Quotient.mk _ t * (N.map (Ideal.Quotient.mk (Ideal.span {t * a})) *ᵥ y) k = 0 := by
  classical
  obtain ⟨yy, rfl⟩ : ∃ yy : Fin n → B, (fun i => Ideal.Quotient.mk (Ideal.span {t * a}) (yy i)) = y :=
    ⟨fun i => Classical.choose (Ideal.Quotient.mk_surjective (y i)),
      funext fun i => Classical.choose_spec (Ideal.Quotient.mk_surjective (y i))⟩
  have hmkt : ∀ s : B, Ideal.Quotient.mk (Ideal.span {t * a}) t * Ideal.Quotient.mk _ s = 0 ↔ a ∣ s := fun s => by
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, mul_dvd_mul_iff_left ht0]
  have hmv : ∀ (P : Matrix (Fin n) (Fin n) B) k,
      (P.map (Ideal.Quotient.mk (Ideal.span {t * a})) *ᵥ fun i => Ideal.Quotient.mk (Ideal.span {t * a}) (yy i)) k =
        Ideal.Quotient.mk _ ((P *ᵥ yy) k) := fun P k => by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]
  have hy' : ∀ k, a ∣ (M *ᵥ yy) k := fun k => (hmkt _).1 (by rw [← hmv]; exact hy k)
  rw [hmv, hmkt]
  have e : N = C * M + (N - C * M) := by abel
  rw [e, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Pi.add_apply]
  refine dvd_add ?_ ?_
  · simp only [Matrix.mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hy' j) _
  · simp only [Matrix.mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (had k j) _

theorem tan_core (hF : FrCalc) (hl : (L.l : T) ∈ maximalIdeal T) {Y Z Y' : AbelianSchemeWithAction O T g} (F : Frm E Y) (F' : Frm E Z)
    (G : Frm E Y') {ρ : Hom Y.X Z.X} {ψ : Hom Y.X Y'.X} (hρ : IsOrderLinearHom Y.i Z.i ρ) (hψ : IsOrderLinearHom Y.i Y'.i ψ)
    {A : Type} [CommRing A] [Algebra T A] (c : A) (hI : Ideal.span {c} * Ideal.span {c} = ⊥)
    (z : Y.X.P A) (hz : L.KernelAtPlace w ρ A z) (h0 : AbS.P.map Y.X (Ideal.Quotient.mkₐ T (Ideal.span {c})) z = 0)
    (hMN : ∀ y : Fin Rank.r → A, (∀ k, c * ((F.mat F' w ρ).map (algebraMap T A) *ᵥ y) k = 0) →
      ∀ k, c * ((F.mat G w ψ).map (algebraMap T A) *ᵥ y) k = 0) : Hom.app ψ _ z = 0 := by
  classical
  obtain ⟨ξ, rfl⟩ := (F.d.range A (Ideal.span {c}) hI z).2 h0
  obtain ⟨b, rfl⟩ := TensorProduct.eq_repr_basis_right F.β ξ
  have happ : ∀ {Y₂ : AbelianSchemeWithAction O T g} (d₂ : Y₂.X.Lie) (φ : Hom Y.X Y₂.X) (D : F.d.V →ₗ[T] d₂.V), Lie.IsDifferentialOf F.d d₂ φ D →
      ∀ ζ, Hom.app φ _ (F.d.τ A _ hI ζ) = d₂.τ A _ hI (LinearMap.lTensor _ D ζ) := fun d₂ φ D hD ζ => by
    induction ζ using TensorProduct.induction_on with
    | zero => simp
    | tmul a v => exact hD A _ hI a v
    | add x y hx hy => simp only [map_add, hx, hy]
  have hsum : ∀ {V₂ : Type} [AddCommGroup V₂] [Module T V₂] (D : F.d.V →ₗ[T] V₂),
      LinearMap.lTensor (Ideal.span {c}) D (b.sum fun i m => m ⊗ₜ F.β i) = ∑ p, b p ⊗ₜ D (F.β p) := fun D => by
    rw [Finsupp.sum_fintype _ _ (fun i => by simp), map_sum]
    simp [LinearMap.lTensor_tmul]
  have coef : ∀ {Y₂ : AbelianSchemeWithAction O T g} (F₂ : Frm E Y₂) (f : W × Fin Rank.r → Ideal.span {c}),
      ∑ q, f q ⊗ₜ[T] F₂.β q = 0 → ∀ q, f q = 0 := fun F₂ f h q => by
    have := TensorProduct.sum_tmul_basis_right_eq_zero F₂.β (Finsupp.equivFunOnFinite.symm f)
      (by rw [Finsupp.sum_fintype _ _ (fun i => by simp)]; simpa using h)
    simpa using congrArg (fun u => u q) this
  have hoff : ∀ p : W × Fin Rank.r, p.1 ≠ w → b p = 0 := fun p hp => by
    obtain ⟨-, n, -, hn⟩ := hz
    set s := (1 - L.e w) ^ n
    have hD := ((hF O W L g T E w).1 Y Y F F (End.h (Y.i s))).1
    have e1 := happ F.d _ _ hD (b.sum fun i m => m ⊗ₜ F.β i)
    rw [show Hom.app (End.h (Y.i s)) _ _ = orderActionOnPoints Y.i s _ from rfl, hn, hsum] at e1
    have e2 : ∑ q, b q ⊗ₜ[T] dif F.d F.d (End.h (Y.i s)) (F.β q) = 0 := F.d.inj A _ hI (by rw [← e1, map_zero])
    simp only [F.eig, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul'] at e2
    have e3 := coef F (fun q => E.χ q.1 s • b q) e2 p
    have hu : IsUnit (E.χ p.1 s) := by
      have hm : E.χ p.1 (L.e w) ∈ maximalIdeal T := by
        obtain ⟨b', hb'⟩ := L.e_orth p.1 w hp
        have h1 := congrArg (E.χ p.1) hb'
        rw [map_mul, map_mul, map_natCast] at h1
        have hu1 := E.un p.1 _ (IwahoriModel.PlacesAboveResidueChar.unitAt_idempotent L p.1)
        have : E.χ p.1 (L.e w) = hu1.unit⁻¹ * ((L.l : T) * E.χ p.1 b') := by
          rw [← h1, ← mul_assoc, IsUnit.val_inv_mul, one_mul]
        rw [this]; exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hl)
      simp only [s, map_pow, map_sub, map_one]
      exact (isUnit_one_sub_self_of_mem_nonunits _ hm).pow n
    exact (hu.smul_eq_zero).1 e3
  have hred : ∀ {Y₂ : AbelianSchemeWithAction O T g} (F₂ : Frm E Y₂) (φ : Hom Y.X Y₂.X), IsOrderLinearHom Y.i Y₂.i φ →
      ∑ p, b p ⊗ₜ[T] dif F.d F₂.d φ (F.β p) =
        ∑ q, (if q.1 = w then ∑ i, F.mat F₂ w φ q.2 i • b (w, i) else 0) ⊗ₜ[T] F₂.β q := fun F₂ φ hφ => by
    have hm := (((hF O W L g T E w).1 Y _ F F₂ φ).2.2 hφ).1
    have eL : ∑ p, b p ⊗ₜ[T] dif F.d F₂.d φ (F.β p) = ∑ i, b (w, i) ⊗ₜ[T] dif F.d F₂.d φ (F.β (w, i)) := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_eq_single w (fun u _ hu => Finset.sum_eq_zero fun i _ => by
        rw [hoff (u, i) hu, TensorProduct.zero_tmul]) (by simp)
    have eR : ∑ q, (if q.1 = w then ∑ i, F.mat F₂ w φ q.2 i • b (w, i) else 0) ⊗ₜ[T] F₂.β q =
        ∑ k, (∑ i, F.mat F₂ w φ k i • b (w, i)) ⊗ₜ[T] F₂.β (w, k) := by
      rw [Fintype.sum_prod_type]
      refine (Finset.sum_eq_single w (fun u _ hu => Finset.sum_eq_zero fun k _ => by
        rw [if_neg hu, TensorProduct.zero_tmul]) (by simp)).trans ?_
      simp
    rw [eL, eR]
    simp only [hm, TensorProduct.tmul_sum, TensorProduct.sum_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    rw [Finset.sum_comm]
  have hρ0 : ∀ k, ∑ i, (F.mat F' w ρ) k i • b (w, i) = 0 := by
    have e1 := happ F'.d ρ _ ((hF O W L g T E w).1 Y Z F F' ρ).1 (b.sum fun i m => m ⊗ₜ F.β i)
    rw [hz.1, hsum, hred F' ρ hρ] at e1
    have e2 := F'.d.inj A _ hI (e1.symm.trans (map_zero _).symm)
    intro k
    have := coef F' _ e2 (w, k)
    simpa using this
  have hy : ∀ i, ∃ yi : A, yi * c = (b (w, i) : A) := fun i => Ideal.mem_span_singleton'.1 (b (w, i)).2
  choose y hy using hy
  have hcoe : ∀ (P : Matrix (Fin Rank.r) (Fin Rank.r) T) k,
      ((∑ i, P k i • b (w, i) : Ideal.span {c}) : A) = c * (P.map (algebraMap T A) *ᵥ y) k := fun P k => by
    simp only [Submodule.coe_sum, Submodule.coe_smul, ← hy, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Algebra.smul_def]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Submodule.coe_smul_of_tower, Algebra.smul_def, ← hy]; ring
  have hN : ∀ k, ∑ i, (F.mat G w ψ) k i • b (w, i) = 0 := fun k => Subtype.ext (by
    rw [hcoe, hMN y (fun k => by rw [← hcoe, hρ0 k]; rfl) k]; rfl)
  rw [happ G.d ψ _ ((hF O W L g T E w).1 Y Y' F G ψ).1, hsum, hred G ψ hψ]
  simp [hN]

theorem eq_zero_of_mulVec_eq_zero_of_monogenic (hF : FrCalc) (hG : KernelsOnGeometricGenericFibre) (hS : IntegralPointsReduction) (hl : (L.l : T) ∈ maximalIdeal T)
    {Y Z Y' : AbelianSchemeWithAction O T g} (F : Frm E Y) (F' : Frm E Z) (G : Frm E Y') {ρ : Hom Y.X Z.X} {ψ : Hom Y.X Y'.X}
    (hρ : IsLinearQuasiInvertible ρ) (hd : L.HasKernelDegreeAtPlace w ρ 1) (hψ : IsOrderLinearHom Y.i Y'.i ψ)
    (hc : ∀ (z : Y.X.P 𝒪) (a : 𝒪), L.KernelAtPlace w ρ 𝒪 z → Cong a (Hom.app ψ _ z) → Cong a z)
    (hker : Module.finrank (ResidueField 𝒪)
      (LinearMap.ker ((F.mat F' w ρ).map (algebraMap T (ResidueField 𝒪))).mulVecLin) ≤ 1)
    (hnone : ∀ x : Y.X.P (ResidueField 𝒪), L.KernelAtPlace w ρ _ x → x = 0) {Q : T[X]} {x₀ : Y.X.P (AdjoinRoot Q)}
    (hP : IsMono Y.X (L.KernelAtPlace w ρ) L.l Q x₀) (x : Fin Rank.r → ResidueField 𝒪)
    (h1 : (F.mat F' w ρ).map (algebraMap T _) *ᵥ x = 0) (h2 : (F.mat G w ψ).map (algebraMap T _) *ᵥ x = 0) :
    x = 0 := by
  classical
  by_contra hx
  obtain ⟨Cb, hCb⟩ := fac_ker _ _ (ker_sub _ _ hker x hx h1 h2)
  have hres : ∀ s : T, residue 𝒪 (algebraMap T 𝒪 s) = algebraMap T (ResidueField 𝒪) s := fun s =>
    (IsScalarTower.algebraMap_apply T 𝒪 (ResidueField 𝒪) s).symm
  have hmap : ∀ P : Matrix (Fin Rank.r) (Fin Rank.r) T,
      (P.map (algebraMap T 𝒪)).map (residue 𝒪) = P.map (algebraMap T (ResidueField 𝒪)) := fun P =>
    Matrix.ext fun i j => hres _
  obtain ⟨C, hC⟩ := lift_fac ((F.mat F' w ρ).map (algebraMap T 𝒪)) ((F.mat G w ψ).map (algebraMap T 𝒪)) Cb
    (by rw [hmap, hmap]; exact hCb)
  have hcard := card_int (𝒪 := 𝒪) (w := w) hG hS Y Z ρ hρ hd
  have hcard' := card_ne (fun z => L.KernelAtPlace w ρ 𝒪 z) (PrimaryKernelSubgroup.zero_mem_primaryKernel L w ρ 𝒪) hcard
  have h2l := L.prime.two_le
  obtain ⟨⟨z, hzk, hz0⟩⟩ : Nonempty {z : Y.X.P 𝒪 // L.KernelAtPlace w ρ 𝒪 z ∧ z ≠ 0} :=
    (Nat.card_pos_iff.1 (by rw [hcard']; omega)).1
  obtain ⟨h, hh⟩ := (hP.rep 𝒪 z).1.1 hzk
  have ht0 : h (AdjoinRoot.root Q) ≠ 0 := fun h0 => hz0 (by rw [← hh]; exact ((hP.rep 𝒪 z).2.2 h).2 h0)
  have hcong : ∀ a : 𝒪, Cong a z ↔ a ∣ h (AdjoinRoot.root Q) := fun a => by
    unfold Cong
    rw [← hh, UnitaryShimuraModels.ReductionValuativeLifting.P_map_comp, (hP.rep (𝒪 ⧸ Ideal.span {a}) 0).2.2, AlgHom.comp_apply,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have htm : h (AdjoinRoot.root Q) ∈ maximalIdeal 𝒪 := by
    have hk := PrimaryKernelFunctoriality.primaryKernel_map L w ρ (IsScalarTower.toAlgHom T 𝒪 (ResidueField 𝒪)) z hzk
    have e0 := hnone _ hk
    rw [← hh, UnitaryShimuraModels.ReductionValuativeLifting.P_map_comp, ((hP.rep (ResidueField 𝒪) 0).2.2 _)] at e0
    rw [← residue_eq_zero_iff]; exact e0
  generalize h (AdjoinRoot.root Q) = t at ht0 hcong htm
  obtain ⟨a, ham, -, hat, had⟩ := gcd_ex t ht0 htm (fun p : Fin Rank.r × Fin Rank.r =>
    ((F.mat G w ψ).map (algebraMap T 𝒪) - C * (F.mat F' w ρ).map (algebraMap T 𝒪)) p.1 p.2) (fun p => hC p.1 p.2)
  have hψz := tan_core hF hl F F' G hρ.1 hψ (Ideal.Quotient.mk (Ideal.span {t * a}) t) (sq_zero hat) _
    (PrimaryKernelFunctoriality.primaryKernel_map L w ρ (Ideal.Quotient.mkₐ T (Ideal.span {t * a})) z hzk) (red_zero ((hcong t).2 dvd_rfl))
    (fun y hy k => mat_cond ht0 _ _ C (fun i j => had (i, j)) y hy k)
  rw [PrimaryKernelFunctoriality.app_pmap] at hψz
  have := (hcong _).1 (hc z (t * a) hzk hψz)
  have hu : a ∣ 1 := by rw [← mul_dvd_mul_iff_left ht0, mul_one]; exact this
  exact ham (isUnit_of_dvd_one hu)

end mono
end AdjugateDeterminantTangent
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Polynomial
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel

theorem stepD_of (hF : FrCalc) (hG : KernelsOnGeometricGenericFibre) (hS : IntegralPointsReduction) (hM : StepKernelEtaleOrMonogenic) : StepDetEqProdValuations :=
  UnitaryCusps.AdjugateDeterminantTangent.stepD_core hF hG hS hM

theorem stepI_of (hF : FrCalc) (hG : KernelsOnGeometricGenericFibre) (hS : IntegralPointsReduction) (hM : StepKernelEtaleOrMonogenic) : StepMapTangentInjective := by
  intro O _ _ _ _ _ W _ L g Ω _ _ _ 𝒪 T _ _ _ _ _ _ _ _ E w hl Y Z Y' F F' G ρ ψ hρ hd hψ hc x h1 h2
  obtain ⟨-, hs, hker⟩ := hM O W L g Ω 𝒪 T E w hl Y Z ρ hρ hd
  rcases hs with ⟨-, -, hu⟩ | ⟨hnone, Q, x₀, hP, -⟩
  · have hdet : ((F.mat F' w ρ).map (algebraMap T (ResidueField 𝒪))).det ≠ 0 := by
      intro h0
      apply ((hu _ ⟨F, F', rfl⟩).map (algebraMap T (ResidueField 𝒪))).ne_zero
      rw [RingHom.map_det]; exact h0
    exact Matrix.eq_zero_of_mulVec_eq_zero hdet h1
  · exact UnitaryCusps.AdjugateDeterminantTangent.eq_zero_of_mulVec_eq_zero_of_monogenic hF hG hS hl F F' G hρ hd hψ hc (hker F F') hnone hP x h1 h2

end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsLocalRing
open scoped Matrix
noncomputable section
namespace UnitaryCusps
namespace KernelLatticeInclusion
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom orderActionOnPoints)
open _root_.UnitaryShimuraModels.AbS IwahoriModel
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E}
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]

theorem primaryTorsionPointCard_eq_pow_sub_finrank_conn (hd : DegOne u L.l) {w : W} {X : AbelianSchemeWithAction O κ g} {s : VLf u →+ X.X.P κ} (h : IsPrimaryPointsMarking L w X s) :
    UnitaryVanishing.primaryTorsionPointCard L w X κ = L.l ^ (2 * Rank.r - Module.finrank (DefiniteUnitaryGroup.Ew E u) (conn s)) := by
  obtain ⟨B, B', I, hA⟩ := AdaptedIntegralMatrices.exists_adapted (conn s)
  rw [UnitaryVanishing.primaryTorsionPointCard, ReductionSubspaceTransport.torsion_card_kernelAt_mul_eq_pow_card_compl L hd h hA, Finset.card_compl, Fintype.card_fin, hA.finrank]

theorem primaryTorsionPointCard_eq_pow_finrank_perp (hd : DegOne u L.l) {w : W} {X : AbelianSchemeWithAction O κ g} {s : VLf u →+ X.X.P κ} (h : IsPrimaryPointsMarking L w X s) :
    UnitaryVanishing.primaryTorsionPointCard L w X κ = L.l ^ Module.finrank (DefiniteUnitaryGroup.Ew E u) (perp (conn s)) := by
  obtain ⟨B, B', I, hA⟩ := AdaptedIntegralMatrices.exists_adapted (conn s)
  rw [UnitaryVanishing.primaryTorsionPointCard, ReductionSubspaceTransport.torsion_card_kernelAt_mul_eq_pow_card_compl L hd h hA, hA.perp.finrank]


theorem kernel_le_iff_lattice_image_subset (hd : DegOne u L.l) {w : W} {t : ℕ} {S : ReductionSystem κ g L w u t} {p : S.P} {δ δ' : LocalGL₃ u} {r : ℕ}
    {φ : Hom (S.ob p).X (S.ob (S.act p δ)).X} {φ' : Hom (S.ob p).X (S.ob (S.act p δ')).X}
    (hφ : S.Red p δ r φ) (hφ' : S.Red p δ' r φ')
    (hz : ∀ y, S.s₁ (S.act p δ) y = 0 ↔ ∃ a ∈ S.W₂ (S.act p δ), IsIntegralLocalVector (y - a))
    (hz' : ∀ y, S.s₁ (S.act p δ') y = 0 ↔ ∃ a ∈ S.W₂ (S.act p δ'), IsIntegralLocalVector (y - a))
    (hW : S.W₂ (S.act p δ) = (S.W₂ p).comap δ.val.mulVecLin) (hW' : S.W₂ (S.act p δ') = (S.W₂ p).comap δ'.val.mulVecLin) :
    (∀ x : (S.ob p).X.P κ, L.IsPrimaryPoint (S.ob p) w x → Hom.app φ' _ x = 0 → Hom.app φ _ x = 0) ↔
      (S.W₂ p).mkQ '' UnitarySimilitudeShimura.lat u (2 * Rank.r) δ' ⊆ (S.W₂ p).mkQ '' UnitarySimilitudeShimura.lat u (2 * Rank.r) δ := by
  have k := IwahoriModel.AdelicLattices.AdaptedLatticeKernels.ker₁ hφ hz hW
  have k' := IwahoriModel.AdelicLattices.AdaptedLatticeKernels.ker₁ hφ' hz' hW'
  constructor
  · rintro H _ ⟨m, hm, rfl⟩
    have e := ReductionSubspaceTransport.pow_inv_smul hd r m
    have h1 := H _ ((S.sp₁ p).pr (((L.l : DefiniteUnitaryGroup.Ew E u) ^ r)⁻¹ • m)) ((k' _).2 ⟨m, hm, by rw [e]⟩)
    rw [k, e] at h1
    exact h1
  · intro H x hx h0
    obtain ⟨n, hn, -⟩ := id hx
    obtain ⟨y, -, rfl⟩ := (S.sp₁ p).surj n x hx hn
    rw [k' y] at h0
    rw [k y]
    exact H h0

theorem dot_tr (M : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E u)) (a b : VLf u) :
    (Mᵀ *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (M *ᵥ b) := by
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

theorem conj_kernel_le_iff_lattice_inter_subset (hd : DegOne u L.l) {w : W} {t : ℕ} {S : ReductionSystem κ g L w u t} {p : S.P} {δ δ' : LocalGL₃ u} {r : ℕ}
    {φ : Hom (S.ob p).X (S.ob (S.act p δ)).X} {φ' : Hom (S.ob p).X (S.ob (S.act p δ')).X}
    (hφ : S.Red p δ r φ) (hφ' : S.Red p δ' r φ')
    (hz : ∀ y, S.s₂ (S.act p δ) y = 0 ↔ ∃ a ∈ conn (S.s₂ (S.act p δ)), IsIntegralLocalVector (y - a))
    (hz' : ∀ y, S.s₂ (S.act p δ') y = 0 ↔ ∃ a ∈ conn (S.s₂ (S.act p δ')), IsIntegralLocalVector (y - a))
    (hU : S.W₁ (S.act p δ) = (S.W₁ p).comap δ.val.mulVecLin) (hU' : S.W₁ (S.act p δ') = (S.W₁ p).comap δ'.val.mulVecLin) :
    (∀ x : (S.ob p).X.P κ, L.IsPrimaryPoint (S.ob p) (L.c w) x → Hom.app φ _ x = 0 → Hom.app φ' _ x = 0) ↔
      UnitarySimilitudeShimura.lat u (2 * Rank.r) δ' ∩ S.W₁ p ⊆ UnitarySimilitudeShimura.lat u (2 * Rank.r) δ ∩ S.W₁ p := by
  have k : ∀ y, Hom.app φ _ (S.s₂ p y) = 0 ↔ ∀ m ∈ UnitarySimilitudeShimura.lat u (2 * Rank.r) δ ∩ (S.W₁ p : Set (VLf u)),
      Valued.v ((L.l ^ r • y) ⬝ᵥ m) ≤ 1 := fun y => by
    rw [IwahoriModel.AdelicLattices.AdaptedLatticeKernels.ker₂ hφ hz, IwahoriModel.AdelicLattices.AdaptedLatticeKernels.dual_iff hU]
  have k' : ∀ y, Hom.app φ' _ (S.s₂ p y) = 0 ↔ ∀ m ∈ UnitarySimilitudeShimura.lat u (2 * Rank.r) δ' ∩ (S.W₁ p : Set (VLf u)),
      Valued.v ((L.l ^ r • y) ⬝ᵥ m) ≤ 1 := fun y => by
    rw [IwahoriModel.AdelicLattices.AdaptedLatticeKernels.ker₂ hφ' hz', IwahoriModel.AdelicLattices.AdaptedLatticeKernels.dual_iff hU']
  constructor
  · intro H m ⟨hm, hmW⟩
    refine ⟨⟨(δ⁻¹).val *ᵥ m, fun i => ?_, by rw [Matrix.mulVec_mulVec, ReductionSubspaceTransport.localGL_val_mul_inv_val, Matrix.one_mulVec]⟩, hmW⟩
    set y := ((L.l : DefiniteUnitaryGroup.Ew E u) ^ r)⁻¹ • ((δ⁻¹).valᵀ *ᵥ Pi.single i 1)
    have e : L.l ^ r • y = (δ⁻¹).valᵀ *ᵥ Pi.single i 1 := ReductionSubspaceTransport.pow_inv_smul hd r _
    have h0 : Hom.app φ _ (S.s₂ p y) = 0 := by
      rw [k, e]
      rintro _ ⟨⟨n, hn, rfl⟩, -⟩
      rw [dot_tr, Matrix.mulVec_mulVec, ReductionSubspaceTransport.gl_im, Matrix.one_mulVec]
      simpa using hn i
    have h1 := (k' y).1 (H _ ((S.sp₂ p).pr y) h0) m ⟨hm, hmW⟩
    rw [e, dot_tr] at h1
    simpa using h1
  · intro H x hx h0
    obtain ⟨n, hn, -⟩ := id hx
    obtain ⟨y, -, rfl⟩ := (S.sp₂ p).surj n x hx hn
    rw [k y] at h0
    rw [k' y]
    exact fun m hm => h0 m (H hm)

end KernelLatticeInclusion
end UnitaryCusps
end
end
