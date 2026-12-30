import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.Degrees
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.PointsBaseChange
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HomomorphismBaseChange
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.FrobeniusKernel
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HodgeBundleFrames
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ObjectDescent
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryCusps
namespace FiniteFreeSubfunctorPointLifts
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS

theorem lift_res (Ω : Type) [Field Ω] [IsAlgClosed Ω] (𝒪 : ValuationSubring Ω) (T : Type) [CommRing T] [Algebra T 𝒪]
    (𝒯 : Type) [CommRing 𝒯] [Algebra T 𝒯] [Module.Finite T 𝒯] [Module.Free T 𝒯] (h : 𝒯 →ₐ[T] ResidueField 𝒪) :
    ∃ h' : 𝒯 →ₐ[T] 𝒪, (IsScalarTower.toAlgHom T 𝒪 (ResidueField 𝒪)).comp h' = h := by
  let hB : 𝒪 ⊗[T] 𝒯 →ₐ[𝒪] ResidueField 𝒪 :=
    Algebra.TensorProduct.lift (Algebra.ofId 𝒪 _) h (fun _ _ => Commute.all _ _)
  have hBt : ∀ t, hB (1 ⊗ₜ t) = h t := fun t => by simp [hB]
  haveI hm : (RingHom.ker hB).IsPrime := RingHom.ker_isPrime _
  haveI : (RingHom.ker hB).LiesOver (maximalIdeal 𝒪) := ⟨by
    ext a
    simp only [Ideal.under, Ideal.mem_comap, RingHom.mem_ker, AlgHom.commutes]
    exact (residue_eq_zero_iff a).symm⟩
  obtain ⟨𝔮, h𝔮, h𝔮p, h𝔮o⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := (⊥ : Ideal 𝒪)) (q := maximalIdeal 𝒪)
    (RingHom.ker hB) bot_le
  haveI := h𝔮p
  let Q := (𝒪 ⊗[T] 𝒯) ⧸ 𝔮
  have hinjQ : Function.Injective (algebraMap 𝒪 Q) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have : a ∈ 𝔮.under 𝒪 := by
      rw [Ideal.under, Ideal.mem_comap]; exact Ideal.Quotient.eq_zero_iff_mem.1 ha
    rw [← h𝔮o.over] at this
    exact this
  haveI : FaithfulSMul 𝒪 Q := (faithfulSMul_iff_algebraMap_injective 𝒪 Q).2 hinjQ
  haveI hQd : IsDomain Q := Ideal.Quotient.isDomain 𝔮
  haveI : Module.IsTorsionFree 𝒪 Q := FaithfulSMul.to_isTorsionFree 𝒪 Q
  haveI : Algebra.IsIntegral 𝒪 Q := ⟨fun x => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (Algebra.IsIntegral.isIntegral b).map (Ideal.Quotient.mkₐ 𝒪 𝔮)⟩
  let φ : Q →ₐ[𝒪] Ω := IsAlgClosed.lift
  have hinjΩ : Function.Injective (algebraMap 𝒪 Ω) := Subtype.val_injective
  have φinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    have hb : RingHom.ker φ.toRingHom = ⊥ := Ideal.eq_bot_of_comap_eq_bot (R := 𝒪) (by
      ext a
      simp only [Ideal.mem_comap, RingHom.mem_ker, Ideal.mem_bot]
      show φ (algebraMap 𝒪 Q a) = 0 ↔ a = 0
      rw [φ.commutes]
      exact ⟨fun e => hinjΩ (e.trans (map_zero _).symm), fun e => by rw [e, map_zero]⟩)
    have : q ∈ RingHom.ker φ.toRingHom := hq
    rwa [hb] at this
  have hmem : ∀ q, φ q ∈ 𝒪 := fun q => by
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((Algebra.IsIntegral.isIntegral (R := 𝒪) q).map φ)
    rw [← hy]; exact y.2
  let ψ : Q →ₐ[𝒪] 𝒪 :=
    { toRingHom := (φ.toRingHom).codRestrict 𝒪.toSubring hmem
      commutes' := fun r => Subtype.ext (φ.commutes r) }
  refine ⟨((ψ.comp (Ideal.Quotient.mkₐ 𝒪 𝔮)).restrictScalars T).comp Algebra.TensorProduct.includeRight,
    AlgHom.ext fun t => ?_⟩
  have key : Ideal.Quotient.mk 𝔮 (1 ⊗ₜ t) = algebraMap 𝒪 Q (ψ (Ideal.Quotient.mk 𝔮 (1 ⊗ₜ t))) :=
    φinj (by rw [φ.commutes]; rfl)
  have hd : (1 ⊗ₜ t : 𝒪 ⊗[T] 𝒯) - algebraMap 𝒪 _ (ψ (Ideal.Quotient.mk 𝔮 (1 ⊗ₜ t))) ∈ RingHom.ker hB :=
    h𝔮 (Ideal.Quotient.eq.1 key)
  rw [RingHom.mem_ker, map_sub, sub_eq_zero, hBt, AlgHom.commutes] at hd
  show algebraMap 𝒪 (ResidueField 𝒪) (ψ (Ideal.Quotient.mk 𝔮 (1 ⊗ₜ t))) = h t
  exact hd.symm

end FiniteFreeSubfunctorPointLifts
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace UnitaryCusps
namespace FiniteFreeSubfunctorPointLifts
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.FiniteSubgroupOrder IwahoriModel

theorem eps_tmul {Ω : Type} [Field Ω] {V : Type} [AddCommGroup V] [Module Ω V] (w : V)
    (h : (⟨DualNumber.eps, Ideal.mem_span_singleton_self _⟩ : Ideal.span {(DualNumber.eps : DualNumber Ω)}) ⊗ₜ[Ω] w = 0) :
    w = 0 := by
  let φ : Ideal.span {(DualNumber.eps : DualNumber Ω)} →ₗ[Ω] Ω :=
    { toFun := fun a => (a : DualNumber Ω).snd
      map_add' := fun a b => by simp
      map_smul' := fun r a => by
        show ((r • (a : DualNumber Ω)) : DualNumber Ω).snd = r * (a : DualNumber Ω).snd
        simp }
  have := congrArg (fun z => TensorProduct.lid Ω V (TensorProduct.map φ LinearMap.id z)) h
  simpa [φ] using this

theorem sq_eps (Ω : Type) [Field Ω] :
    Ideal.span {(DualNumber.eps : DualNumber Ω)} * Ideal.span {DualNumber.eps} = ⊥ := by
  rw [Ideal.span_singleton_mul_span_singleton, DualNumber.eps_mul_eps, Ideal.span_singleton_eq_bot]

end FiniteFreeSubfunctorPointLifts
end UnitaryCusps

namespace UnitaryCusps
namespace FiniteFreeSubfunctorPointLifts
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.FiniteSubgroupOrder IwahoriModel
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents O W) {g : ℕ} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {T : Type} [CommRing T] [IsDomain T]
  [IsNoetherianRing T] [IsLocalRing T] [Algebra T Ω] [FaithfulSMul T Ω]

theorem app_points_map {R : Type} [CommRing R] {g g' : ℕ} {X : AbS R g} {Y : AbS R g'} (φ : Hom X Y) {A B : Type} [CommRing A]
    [Algebra R A] [CommRing B] [Algebra R B] (u : A →ₐ[R] B) (x : X.P A) :
    Hom.app φ _ (P.map X u x) = P.map Y u (Hom.app φ _ x) := Hom.app_res φ _ _ x

theorem divides_of_kernel_geometricPoints (K : IwahoriModel.LocalIsogenyCalculus) (w : W) (X Y Z : AbelianSchemeWithAction O T g) (f : Hom X.X Y.X) (hf : IsLinearQuasiInvertible f) (f' : Hom X.X Z.X)
    (hl : IsOrderLinearHom X.i Z.i f') (h : ∀ x : X.X.P Ω, L.KernelAtPlace w f Ω x → Hom.app f' _ x = 0) : L.DividesAtPlace w f f' := by
  obtain ⟨d, hd⟩ := (K.dg O W L g T w X Y Y f hf).1
  obtain ⟨𝒯, _, _, x₀, hfin, hfree, -, hrep⟩ := hd
  have hx₀ : L.KernelAtPlace w f 𝒯 x₀ := (hrep 𝒯 x₀).1.2 ⟨AlgHom.id T 𝒯, UnitaryShimuraModels.Lie.map_id x₀⟩
  obtain ⟨m, hm, -⟩ := hx₀.2
  have hi : Function.Injective (algebraMap T Ω) := FaithfulSMul.algebraMap_injective T Ω
  have key : Hom.app f' _ x₀ = 0 := by
    obtain ⟨J, hJ⟩ := UnitaryShimuraModels.IntegralPointsContraction.zero_ideal (Hom.app f' _ x₀)
    have hJ0 : J ≤ RingHom.ker (AlgHom.id T 𝒯).toRingHom := by
      intro a ha
      have := UnitaryShimuraModels.IntegralPointsContraction.sep_pts (X := X.X) hi x₀ (L.l ^ m) (pow_pos L.prime.pos m) hm
        (fun T' _ _ u u' e => (hrep T' (P.map X.X u x₀)).2 u u' e) a (fun u => by
          have e1 : P.map Z.X u (Hom.app f' _ x₀) = 0 := by
            rw [← app_points_map]
            exact h _ ((hrep Ω _).1.2 ⟨u, rfl⟩)
          exact (hJ Ω u).1 e1 ha)
      simpa using this
    have := (hJ 𝒯 (AlgHom.id T 𝒯)).2 hJ0
    rwa [UnitaryShimuraModels.Lie.map_id] at this
  refine ((K.dv O W L g T).2.2.2.2.2 w X Y Z f f' hf hl).1.2 fun A _ _ x hx => ?_
  obtain ⟨u, rfl⟩ := (hrep A x).1.1 hx
  refine ⟨?_, hx.2⟩
  show Hom.app f' _ (P.map X.X u x₀) = 0
  rw [app_points_map, key, map_zero]

end FiniteFreeSubfunctorPointLifts
end UnitaryCusps

namespace UnitaryCusps
namespace FiniteFreeSubfunctorPointLifts
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.FiniteSubgroupOrder IwahoriModel
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents O W) {g : ℕ} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {T : Type} [CommRing T] [IsDomain T]
  [IsNoetherianRing T] [IsLocalRing T] [Algebra T Ω] [FaithfulSMul T Ω]

theorem card_gen (K : IwahoriModel.LocalIsogenyCalculus) (w : W) (X Y : AbelianSchemeWithAction O T g) (f : Hom X.X Y.X) (d : ℕ) (hd : L.HasKernelDegreeAtPlace w f d) :
    Nat.card {x : X.X.P Ω // L.KernelAtPlace w f Ω x} = L.l ^ d := by
  obtain ⟨X', a, oa⟩ := (K.bc O W L g T Ω (algebraMap T Ω)).1 X
  obtain ⟨Y', b, ob⟩ := (K.bc O W L g T Ω (algebraMap T Ω)).1 Y
  obtain ⟨f', hf'⟩ := IwahoriModel.DivisibilityAtPlaceDescent.exists_baseChange_hom oa.bc ob.bc f
  have hd' : L.HasKernelDegreeAtPlace w f' d := IwahoriModel.DivisibilityAtPlaceDescent.degree_baseChange L w oa ob hf' hd
  obtain ⟨dL⟩ := (UnitaryShimuraModels.lieEx_holds Ω g X'.X).1
  have hc := ((K.fs Ω g X'.X dL (L.KernelAtPlace w f') (L.l ^ d) hd').2.2.2.1 (IwahoriModel.FrobeniusKernelOrder.kernelAt_isGrp L X' w f')).2 (by
    intro v hv
    obtain ⟨m, hm, -⟩ := (hv (sq_eps Ω)).2
    have e2 : ((⟨DualNumber.eps, Ideal.mem_span_singleton_self _⟩ : Ideal.span {(DualNumber.eps : DualNumber Ω)})
        ⊗ₜ[Ω] (L.l ^ m • v)) = L.l ^ m • ((⟨DualNumber.eps, Ideal.mem_span_singleton_self _⟩ :
        Ideal.span {(DualNumber.eps : DualNumber Ω)}) ⊗ₜ[Ω] v) :=
      map_nsmul (TensorProduct.mk Ω _ dL.V _) _ _
    rw [← map_nsmul, ← e2] at hm
    have h3 := eps_tmul _ (dL.inj _ _ (sq_eps Ω) (hm.trans (map_zero _).symm))
    rw [← Nat.cast_smul_eq_nsmul Ω, smul_eq_zero] at h3
    exact h3.resolve_left (by exact_mod_cast pow_ne_zero _ L.prime.ne_zero))
  have hX := oa.bc
  have hY := ob.bc
  have hiff : ∀ x' : X'.X.P Ω, L.KernelAtPlace w f' Ω x' ↔ L.KernelAtPlace w f Ω (bx bcPt_holds hX Ω x') := fun x' => by
    have e1 := app_algebraPointBaseChange bcPt_holds hX hY Ω f f' hf' x'
    have injY := algebraPointBaseChange_injective bcPt_holds hY Ω
    exact and_congr ⟨fun h => by rw [e1, h, map_zero], fun h => injY (by rw [← e1, h, map_zero])⟩
      (IwahoriModel.DivisibilityAtPlaceDescent.primaryAt_iff_primaryAt_baseChange L w hX oa.lin Ω x')
  rw [← hc]
  exact Nat.card_congr ((Equiv.ofBijective _ ⟨algebraPointBaseChange_injective bcPt_holds hX Ω, bx_surjective bcPt_holds hX Ω⟩).subtypeEquiv hiff).symm

end FiniteFreeSubfunctorPointLifts
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryCusps
namespace FiniteFreeSubfunctorPointLifts
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS

theorem pts_bij (Ω : Type) [Field Ω] [IsAlgClosed Ω] (𝒪 : ValuationSubring Ω) (T : Type) [CommRing T] [Algebra T 𝒪]
    [Algebra T Ω] [IsScalarTower T 𝒪 Ω] (g : ℕ) (X : AbS T g) :
    Function.Bijective (P.map X (IsScalarTower.toAlgHom T 𝒪 Ω)) := by
  refine ⟨UnitaryShimuraModels.IntegralPointsContraction.map_inj _ (fun a b e => Subtype.ext e), fun y => ?_⟩
  haveI := X.bundle.proper
  have hv : ValuativeCriterion X.f := by
    have := (IsProper.eq_valuativeCriterion ▸ (inferInstance : IsProper X.f) :
      (ValuativeCriterion ⊓ @QuasiCompact ⊓ @QuasiSeparated ⊓ @LocallyOfFiniteType) X.f)
    exact this.1.1.1
  have hw : y.1 ≫ X.f = Spec.map (CommRingCat.ofHom (algebraMap 𝒪 Ω)) ≫ spm (algebraMap T 𝒪) := by
    rw [y.2]
    exact (UnitaryShimuraModels.FiniteSubgroupOrder.specMap_algebraMap_tower₂ (R := T) (R' := 𝒪) Ω).symm
  let S : ValuativeCommSq X.f := ⟨𝒪, Ω, y.1, spm (algebraMap T 𝒪), ⟨hw⟩⟩
  obtain ⟨u⟩ := hv S
  exact ⟨⟨u.default.l, u.default.fac_right⟩, Subtype.ext u.default.fac_left⟩

end FiniteFreeSubfunctorPointLifts
end UnitaryCusps

namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel

theorem genK_of (K : IwahoriModel.LocalIsogenyCalculus) : KernelsOnGeometricGenericFibre := by
  intro O _ _ _ _ _ W _ L g Ω _ _ _ T _ _ _ _ _ _ w X Y f hf
  exact ⟨fun d hd => UnitaryCusps.FiniteFreeSubfunctorPointLifts.card_gen L K w X Y f d hd,
    fun Z f' hl h => UnitaryCusps.FiniteFreeSubfunctorPointLifts.divides_of_kernel_geometricPoints L K w X Y Z f hf f' hl h⟩

theorem spPts_of : IntegralPointsReduction := by
  intro Ω _ _ 𝒪 T _ _ _ _ g X
  refine ⟨UnitaryCusps.FiniteFreeSubfunctorPointLifts.pts_bij Ω 𝒪 T g X, fun S n hS x hx => ?_⟩
  obtain ⟨𝒯, _, _, x₀, hfin, hfree, -, hrep⟩ := hS
  obtain ⟨h, rfl⟩ := (hrep _ x).1.1 hx
  obtain ⟨h', e⟩ := UnitaryCusps.FiniteFreeSubfunctorPointLifts.lift_res Ω 𝒪 T 𝒯 h
  exact ⟨P.map X h' x₀, (hrep 𝒪 _).1.2 ⟨h', rfl⟩, by rw [UnitaryShimuraModels.Lie.map_map, e]⟩

end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryCusps
namespace KernelPointGroupAtPlace
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel UnitaryVanishing
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]
  {w : W} {t : ℕ} {X : AbelianSchemeWithAction O κ g} {c : Cl.Pic X.X.A} {J : Finset ℕ}

variable (L) in
def kernelPointGroup (u : W) {X : AbelianSchemeWithAction O κ g} {Y : AbS κ g} (f : Hom X.X Y) : AddSubgroup (X.X.P κ) :=
  AddSubgroup.ofSub {x | L.KernelAtPlace u f κ x} ⟨0, ((ModuliPoints.OrdinaryEtalePointCount.isGrp_kernelAt L u f) κ).1⟩ (fun x hx y hy => by
    rw [← sub_eq_add_neg]; exact ((ModuliPoints.OrdinaryEtalePointCount.isGrp_kernelAt L u f) κ).2 x y hx hy)

theorem mem_kernelPointGroup {u : W} {X : AbelianSchemeWithAction O κ g} {Y : AbS κ g} {f : Hom X.X Y} {x : X.X.P κ} :
    x ∈ kernelPointGroup L u f ↔ L.KernelAtPlace u f κ x := Iff.rfl

theorem kernelPointGroup_le_of_divides {u : W} {X Y₁ Y₂ : AbelianSchemeWithAction O κ g} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} (hl : IsOrderLinearHom X.i Y₂.i f₂)
    (h : L.DividesAtPlace u f₁ f₂) : kernelPointGroup L u f₁ ≤ kernelPointGroup L u f₂ := fun x hx => OrderActionQuasiInverse.kernelAt_le_of_dividesAt L hl h κ x hx

theorem fin_mul (K : LocalIsogenyCalculus) (hR : L.HasHeightAndDimension X) (u : W) : Finite (kernelPointGroup L u (L.mul X 1)) :=
  (K.fs κ g X.X (Classical.choice (PointsAtPlaceDichotomy.lie_ex X.X)) (L.KernelAtPlace u (L.mul X 1)) (L.l ^ (2 * Rank.r)) (hR u).1).2.1

theorem tor_pt (u : W) (y : X.X.P κ) (hy : L.KernelAtPlace u (L.mul X 1) κ y) : L.l • y = 0 := by
  have := hy.1
  rw [show L.mul X 1 = L.l • Hom.id X.X by unfold SplitPlaceIdempotents.mul; rw [pow_one], ← pow_one L.l, PointsAtPlaceDichotomy.nsmul_id_apply_point] at this
  simpa using this

theorem tor_mul (u : W) (x : kernelPointGroup L u (L.mul X 1)) : L.l • x = 0 := Subtype.ext (by
  simpa using tor_pt u x.1 x.2)

theorem card_lt {G : Type} [AddCommGroup G] {l : ℕ} (hp : l.Prime) {M H H' : AddSubgroup G} [Finite M]
    (tor : ∀ x ∈ M, ∃ k, l ^ k • x = 0) (h : H < H') (h' : H' ≤ M) : l * Nat.card H ≤ Nat.card H' := by
  have : Fact l.Prime := ⟨hp⟩
  have : Finite H' := Finite.of_injective (AddSubgroup.inclusion h') (AddSubgroup.inclusion_injective h')
  have hc : Nat.card H * H.relIndex H' = Nat.card H' := by
    rw [AddSubgroup.relIndex, ← Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe h.le).toEquiv, AddSubgroup.card_mul_index]
  have hpg : IsPGroup l (Multiplicative H') := fun x => by
    obtain ⟨k, hk⟩ := tor (Multiplicative.toAdd x).1 (h' (Multiplicative.toAdd x).2)
    exact ⟨k, Multiplicative.toAdd.injective (by rw [toAdd_pow, toAdd_one]; exact Subtype.ext (by simpa using hk))⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hpg
  have hk : Nat.card H' = l ^ n := hn
  have hd : H.relIndex H' ∣ l ^ n := hk ▸ Dvd.intro_left _ hc
  obtain ⟨j, -, e⟩ := (Nat.dvd_prime_pow hp).1 hd
  have h1 : H.relIndex H' ≠ 1 := fun e1 => h.not_ge (AddSubgroup.relIndex_eq_one.1 e1)
  have hj0 : j ≠ 0 := by rintro rfl; exact h1 (by simpa using e)
  rw [← hc, e, mul_comm]
  exact Nat.mul_le_mul_left _ (le_self_pow₀ hp.one_lt.le hj0)

theorem chain_cnt {G : Type} [AddCommGroup G] {l : ℕ} (hp : l.Prime) {M : AddSubgroup G} [Finite M]
    (tor : ∀ x ∈ M, ∃ k, l ^ k • x = 0) (H : ℕ → AddSubgroup G) (mono : Monotone H) (hM : ∀ m, H m ≤ M) (A : Finset ℕ)
    (hA : ∀ a ∈ A, H a < H (a + 1)) (m : ℕ) : l ^ (A.filter (· < m)).card * Nat.card (H 0) ≤ Nat.card (H m) := by
  have fin : ∀ m, Finite (H m) := fun m =>
    Finite.of_injective (AddSubgroup.inclusion (hM m)) (AddSubgroup.inclusion_injective (hM m))
  induction m with
  | zero =>
    rw [show A.filter (· < 0) = ∅ from Finset.filter_false_of_mem (fun a _ => Nat.not_lt_zero a), Finset.card_empty,
      pow_zero, one_mul]
  | succ m ih =>
    by_cases hm : m ∈ A
    · have e : A.filter (· < m + 1) = insert m (A.filter (· < m)) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
        · rintro ⟨h1, h2⟩; rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | h
          · exact Or.inr ⟨h1, h⟩
          · exact Or.inl h
        · rintro (rfl | ⟨h1, h2⟩); exacts [⟨hm, Nat.lt_succ_self _⟩, ⟨h1, Nat.lt_succ_of_lt h2⟩]
      rw [e, Finset.card_insert_of_notMem (by simp), pow_succ]
      calc _ = l * (l ^ (A.filter (· < m)).card * Nat.card (H 0)) := by ring
        _ ≤ l * Nat.card (H m) := Nat.mul_le_mul_left _ ih
        _ ≤ _ := card_lt hp tor (hA m hm) (hM _)
    · have e : A.filter (· < m + 1) = A.filter (· < m) := by
        ext a; simp only [Finset.mem_filter]; constructor
        · rintro ⟨h1, h2⟩; rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | h
          · exact ⟨h1, h⟩
          · exact absurd (h ▸ h1) hm
        · rintro ⟨h1, h2⟩; exact ⟨h1, Nat.lt_succ_of_lt h2⟩
      rw [e]; exact ih.trans (AddSubgroup.card_le_of_le (mono (Nat.le_succ m)))

theorem pow_card_etaleSteps_le_torsionCard (K : LocalIsogenyCalculus) (C : IsogenyChainAtPlace L w t X c J) (hR : L.HasHeightAndDimension X)
    (A : Finset ℕ) (hA : ∀ a ∈ A, a ∈ J ∧ a + 1 ∈ J) (hE : ∀ a ∈ A, C.StE κ a (a + 1)) :
    L.l ^ A.card ≤ primaryTorsionPointCard L w X κ := by
  have : Finite (kernelPointGroup L w (L.mul X 1)) := fin_mul K hR w
  let H : ℕ → AddSubgroup (X.X.P κ) := fun m => ⨆ a ∈ J.filter (· ≤ m), kernelPointGroup L w (C.y a).f
  have mono : Monotone H := fun m m' hm => iSup₂_le fun a ha =>
    le_iSup₂_of_le (f := fun a (_ : a ∈ J.filter (· ≤ m')) => kernelPointGroup L w (C.y a).f) a
      (by simp only [Finset.mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.trans hm⟩) le_rfl
  have hM : ∀ m, H m ≤ kernelPointGroup L w (L.mul X 1) := fun m => iSup₂_le fun a ha =>
    kernelPointGroup_le_of_divides (IsogenyAtPlaceCancellation.mul_lin L X 1) (C.typ a (Finset.mem_filter.1 ha).1).2.dv
  have hup : ∀ a ∈ J, kernelPointGroup L w (C.y a).f ≤ H a := fun a ha =>
    le_iSup₂_of_le (f := fun b (_ : b ∈ J.filter (· ≤ a)) => kernelPointGroup L w (C.y b).f) a
      (Finset.mem_filter.2 ⟨ha, le_rfl⟩) le_rfl
  have hdn : ∀ a ∈ J, H a ≤ kernelPointGroup L w (C.y a).f := fun a ha => iSup₂_le fun b hb =>
    kernelPointGroup_le_of_divides (C.typ a ha).2.lin (C.dv b (Finset.mem_filter.1 hb).1 a ha (Finset.mem_filter.1 hb).2)
  have hA' : ∀ a ∈ A, H a < H (a + 1) := fun a haA => by
    obtain ⟨x, hp, h1, h0⟩ := hE a haA
    refine lt_of_le_of_ne (mono (Nat.le_succ a)) fun e => h0 ?_
    have : x ∈ H (a + 1) := hup (a + 1) (hA a haA).2 ⟨h1, hp⟩
    rw [← e] at this
    exact (hdn a (hA a haA).1 this).1
  have key := chain_cnt L.prime (fun x hx => ⟨1, by rw [pow_one]; exact tor_pt w x hx⟩) H mono hM A hA' (A.sup id + 1)
  have e : A.filter (· < A.sup id + 1) = A := Finset.filter_true_of_mem fun a ha =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)
  rw [e] at key
  have : Finite (H 0) := Finite.of_injective (AddSubgroup.inclusion (hM 0)) (AddSubgroup.inclusion_injective (hM 0))
  exact (Nat.le_mul_of_pos_right _ Nat.card_pos).trans (key.trans (AddSubgroup.card_le_of_le (hM _)))

end KernelPointGroupAtPlace
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryCusps
namespace KernelPointGroupAtPlace
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel UnitaryVanishing
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]
  {w : W} {t : ℕ} {X : AbelianSchemeWithAction O κ g} {c : Cl.Pic X.X.A} {J : Finset ℕ}

theorem app_mul (n : ℕ) (x : X.X.P κ) : Hom.app (L.mul X n) _ x = L.l ^ n • x := PointsAtPlaceDichotomy.nsmul_id_apply_point _ x

theorem chain_divides_conj (hA : ConjugatePlaceDvdReversal) (ht : ¬ L.l ∣ t) (C : IsogenyChainAtPlace L w t X c J) (a : ℕ) (ha : a ∈ J) (b : ℕ) (hb : b ∈ J)
    (hab : a ≤ b) : L.DividesAtPlace (L.c w) (C.y b).f (C.y a).f :=
  ((hA O W L g κ w t X c (C.y a) (C.y b) ht C.pol (C.typ a ha).2.toAtW (C.typ b hb).2.toAtW).1).1
    (C.dv a ha b hb hab)

theorem chain_divides_mul (K : LocalIsogenyCalculus) (hA : ConjugatePlaceDvdReversal) (ht : ¬ L.l ∣ t) (C : IsogenyChainAtPlace L w t X c J) :
    L.DividesAtPlace (L.c w) (L.mul X 1) (C.y (2 * Rank.r)).f :=
  ((hA O W L g κ w t X c (C.y (2 * Rank.r)) ⟨X, c, C.pol, L.mul X 1⟩ ht C.pol (C.typ _ C.top).2.toAtW
    ((K.atPlace₃ O W L g κ w X X X c c c).1 1)).1).1 (C.typ _ C.top).2.dv

theorem pow_card_multiplicativeSteps_le_conj_torsionCard (K : LocalIsogenyCalculus) (hA' : ConjugatePlaceDvdReversal) (C : IsogenyChainAtPlace L w t X c J) (ht : ¬ L.l ∣ t) (hR : L.HasHeightAndDimension X)
    (A : Finset ℕ) (hA : ∀ a ∈ A, a ∈ J ∧ a + 1 ∈ J) (hE : ∀ a ∈ A, C.StM κ a (a + 1)) :
    L.l ^ A.card ≤ primaryTorsionPointCard L (L.c w) X κ := by
  set N := 2 * Rank.r with hN
  let Kd : ℕ → AddSubgroup (X.X.P κ) := fun n => ⨆ a ∈ J.filter (n ≤ ·), kernelPointGroup L (L.c w) (C.y a).f
  have anti : Antitone Kd := fun m m' hm => iSup₂_le fun a ha =>
    le_iSup₂_of_le (f := fun a (_ : a ∈ J.filter (m ≤ ·)) => kernelPointGroup L (L.c w) (C.y a).f) a
      (by simp only [Finset.mem_filter] at ha ⊢; exact ⟨ha.1, hm.trans ha.2⟩) le_rfl
  have hup : ∀ a ∈ J, kernelPointGroup L (L.c w) (C.y a).f ≤ Kd a := fun a ha =>
    le_iSup₂_of_le (f := fun b (_ : b ∈ J.filter (a ≤ ·)) => kernelPointGroup L (L.c w) (C.y b).f) a
      (Finset.mem_filter.2 ⟨ha, le_rfl⟩) le_rfl
  have hdn : ∀ a ∈ J, Kd a ≤ kernelPointGroup L (L.c w) (C.y a).f := fun a ha => iSup₂_le fun b hb =>
    kernelPointGroup_le_of_divides (C.typ a ha).2.lin (chain_divides_conj hA' ht C a ha b (Finset.mem_filter.1 hb).1 (Finset.mem_filter.1 hb).2)
  have fin0 : Finite (kernelPointGroup L (L.c w) (C.y 0).f) :=
    (K.fs κ g X.X (Classical.choice (PointsAtPlaceDichotomy.lie_ex X.X)) (L.KernelAtPlace (L.c w) (C.y 0).f) _ (C.typ 0 C.bot).2.dgc).2.1
  let H : ℕ → AddSubgroup (X.X.P κ) := fun m => Kd (N - m)
  have mono : Monotone H := fun m m' h => anti (Nat.sub_le_sub_left h N)
  have hM : ∀ m, H m ≤ kernelPointGroup L (L.c w) (C.y 0).f := fun m => (anti (Nat.zero_le _)).trans (hdn 0 C.bot)
  have tor : ∀ x ∈ kernelPointGroup L (L.c w) (C.y 0).f, ∃ k, L.l ^ k • x = 0 := fun x hx => by
    obtain ⟨n, h1, -⟩ := hx.2; exact ⟨n, h1⟩
  have hlt : ∀ a ∈ A, a + 1 ≤ N := fun a ha => (C.typ (a + 1) (hA a ha).2).1
  have hA2 : ∀ b ∈ A.image (fun a => N - 1 - a), H b < H (b + 1) := fun b hb => by
    obtain ⟨a, haA, rfl⟩ := Finset.mem_image.1 hb
    have e1 : N - (N - 1 - a) = a + 1 := by have := hlt a haA; omega
    have e2 : N - (N - 1 - a + 1) = a := by have := hlt a haA; omega
    show Kd (N - (N - 1 - a)) < Kd (N - (N - 1 - a + 1))
    rw [e1, e2]
    obtain ⟨x, hp, h0, h1⟩ := hE a haA
    refine lt_of_le_of_ne (anti (Nat.le_succ a)) fun e => h1 ?_
    have : x ∈ Kd a := hup a (hA a haA).1 ⟨h0, hp⟩
    rw [← e] at this
    exact (hdn (a + 1) (hA a haA).2 this).1
  have key := chain_cnt L.prime tor H mono hM _ hA2 N
  have ef : (A.image (fun a => N - 1 - a)).filter (· < N) = A.image (fun a => N - 1 - a) :=
    Finset.filter_true_of_mem fun b hb => by
      obtain ⟨a, haA, rfl⟩ := Finset.mem_image.1 hb; have := hlt a haA; omega
  have ec : (A.image (fun a => N - 1 - a)).card = A.card := Finset.card_image_of_injOn fun a ha a' ha' e => by
    have := hlt a ha; have := hlt a' ha'; omega
  rw [ef, ec] at key
  have eH0 : H 0 = Kd N := by simp [H]
  have eHN : H N = Kd 0 := by simp [H]
  rw [eH0, eHN] at key
  have finN : Finite (kernelPointGroup L (L.c w) (C.y N).f) :=
    Finite.of_injective (AddSubgroup.inclusion ((hup N C.top).trans (hM 0)))
      (AddSubgroup.inclusion_injective ((hup N C.top).trans (hM 0)))
  have finK : Finite (Kd N) := Finite.of_injective (AddSubgroup.inclusion (hM 0)) (AddSubgroup.inclusion_injective (hM 0))
  have fP : Finite {x // L.KernelAtPlace (L.c w) (C.y 0).f κ x} := fin0
  let φ : X.X.P κ →+ X.X.P κ := { toFun := fun x => L.l • x, map_zero' := smul_zero _, map_add' := smul_add _ }
  obtain ⟨r, e1, h2⟩ := ModuliPoints.OrdinaryEtalePointCount.cnt φ (fun x => L.KernelAtPlace (L.c w) (C.y 0).f κ x) ((ModuliPoints.OrdinaryEtalePointCount.isGrp_kernelAt L _ _) κ).1
    (fun x y hx hy => ((ModuliPoints.OrdinaryEtalePointCount.isGrp_kernelAt L _ _) κ).2 x y hx hy)
  have fQ : Finite {x // L.KernelAtPlace (L.c w) (L.mul X 1) κ x} := fin_mul K hR (L.c w)
  have hr : r ≤ primaryTorsionPointCard L (L.c w) X κ := (h2 (fun y => L.KernelAtPlace (L.c w) (L.mul X 1) κ y) fun x hx => by
    refine ⟨?_, ?_⟩
    · obtain ⟨f', hf'⟩ := (C.typ 0 C.bot).2.qi
      have : Hom.app (L.mul X (2 * 1)) _ x = 0 := by rw [← hf', Hom.comp_app, hx.1, map_zero]
      rw [app_mul] at this
      show Hom.app (L.mul X 1) _ (L.l • x) = 0
      rw [app_mul, pow_one, smul_smul, ← pow_two]; simpa using this
    · have := PointsAtPlaceDichotomy.primaryAt_map_of_orderLinear L (IsogenyAtPlaceCancellation.mul_lin L X 1) hx.2
      rw [app_mul, pow_one] at this; exact this).1
  have hs : Nat.card {x // L.KernelAtPlace (L.c w) (C.y 0).f κ x ∧ φ x = 0} ≤ Nat.card (kernelPointGroup L (L.c w) (C.y N).f) :=
    Nat.card_le_card_of_injective (fun x => ⟨x.1, OrderActionQuasiInverse.kernelAt_le_of_dividesAt L (C.typ N C.top).2.lin (chain_divides_mul K hA' ht C) κ x.1
      ⟨by rw [app_mul, pow_one]; exact x.2.2, x.2.1.2⟩⟩) fun x y e => Subtype.ext (by have := congrArg Subtype.val e; simpa using this)
  have h0 : Nat.card (Kd 0) ≤ Nat.card {x // L.KernelAtPlace (L.c w) (C.y 0).f κ x} :=
    AddSubgroup.card_le_of_le (hdn 0 C.bot)
  have hpos : 0 < Nat.card (Kd N) := Nat.card_pos
  have hKN : Nat.card (kernelPointGroup L (L.c w) (C.y N).f) ≤ Nat.card (Kd N) := AddSubgroup.card_le_of_le (hup N C.top)
  have : L.l ^ A.card * Nat.card (Kd N) ≤ primaryTorsionPointCard L (L.c w) X κ * Nat.card (Kd N) := by
    calc _ ≤ Nat.card (Kd 0) := key
      _ ≤ _ := h0
      _ = _ := e1
      _ ≤ Nat.card (Kd N) * r := Nat.mul_le_mul (hs.trans hKN) le_rfl
      _ ≤ Nat.card (Kd N) * primaryTorsionPointCard L (L.c w) X κ := Nat.mul_le_mul_left _ hr
      _ = _ := mul_comm _ _
  exact Nat.le_of_mul_le_mul_right this hpos

end KernelPointGroupAtPlace
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryCusps
namespace KernelPointGroupAtPlace
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel UnitaryVanishing
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]
  {w : W} {t : ℕ} {X : AbelianSchemeWithAction O κ g} {c : Cl.Pic X.X.A} {J : Finset ℕ}

theorem chain_hasQuasiInverse (K : LocalIsogenyCalculus) (C : IsogenyChainAtPlace L w t X c J) (a : ℕ) (ha : a ∈ J) : IsLinearQuasiInvertible (C.y a).f :=
  ((K.atPlace₃ O W L g κ w X (C.y a).Y (C.y a).Y c (C.y a).c (C.y a).c).2 1 (C.y a).f (C.typ a ha).2.toAtW).1

theorem chain_degree (C : IsogenyChainAtPlace L w t X c J) (a : ℕ) (ha : a ∈ J) : L.HasKernelDegreeAtPlace w (C.y a).f a := by
  have h := (C.typ a ha).2.dg
  rwa [Nat.sub_sub_self (C.typ a ha).1] at h

theorem step_le (K : LocalIsogenyCalculus) (hR : L.HasHeightAndDimension X) (C : IsogenyChainAtPlace L w t X c J) (a : ℕ) (ha : a ∈ J) (ha1 : a + 1 ∈ J) :
    Nat.card (kernelPointGroup L w (C.y (a + 1)).f) ≤ Nat.card (kernelPointGroup L w (C.y a).f) * L.l := by
  obtain ⟨b, ρ, hb, hc⟩ := C.dv a ha (a + 1) ha1 (Nat.le_succ a)
  have qa := chain_hasQuasiInverse K C a ha
  have q1 := chain_hasQuasiInverse K C (a + 1) ha1
  have qb : IsLinearQuasiInvertible (X := X) (Y := X) (End.h (X.i b)) := OrderActionQuasiInverse.q_act X (PlacesAboveResidueChar.ne_zero_of_unitAt L w hb)
  have qρ : IsLinearQuasiInvertible ρ := OrderActionQuasiInverse.q_cancel qa (hc ▸ OrderActionQuasiInverse.q_comp qb q1)
  obtain ⟨d, hd⟩ := (K.dg O W L g κ w (C.y a).Y (C.y (a + 1)).Y (C.y (a + 1)).Y ρ qρ).1
  have e1 := (K.dg O W L g κ w X (C.y a).Y (C.y (a + 1)).Y (C.y a).f qa).2.2.1 ρ a d qρ (chain_degree C a ha) hd
  have hb0 := (K.dg O W L g κ w X X X (End.h (X.i b)) qb).2.2.2.2.2 b hb
  have e2 := (K.dg O W L g κ w X X (C.y (a + 1)).Y (End.h (X.i b)) qb).2.2.1 (C.y (a + 1)).f 0 (a + 1) q1 hb0
    (chain_degree C (a + 1) ha1)
  rw [hc] at e2
  have hq := OrderActionQuasiInverse.q_comp qa qρ
  have := (K.dg O W L g κ w X (C.y (a + 1)).Y (C.y (a + 1)).Y (Hom.comp ρ (C.y a).f) hq).2.1 _ _ e1 e2
  have hd1 : d = 1 := by omega
  subst hd1
  have FS := K.fs κ g (C.y a).Y.X (Classical.choice (PointsAtPlaceDichotomy.lie_ex _)) (L.KernelAtPlace w ρ) (L.l ^ 1) hd
  have : Finite (kernelPointGroup L w (L.mul X 1)) := fin_mul K hR w
  have hle : kernelPointGroup L w (C.y (a + 1)).f ≤ kernelPointGroup L w (L.mul X 1) := kernelPointGroup_le_of_divides (IsogenyAtPlaceCancellation.mul_lin L X 1) (C.typ _ ha1).2.dv
  have fP : Finite {x // L.KernelAtPlace w (C.y (a + 1)).f κ x} :=
    Finite.of_injective (AddSubgroup.inclusion hle) (AddSubgroup.inclusion_injective hle)
  have fQ : Finite {y // L.KernelAtPlace w ρ κ y} := FS.2.1
  obtain ⟨r, e3, h3⟩ := ModuliPoints.OrdinaryEtalePointCount.cnt (Hom.app (C.y a).f _) (fun x => L.KernelAtPlace w (C.y (a + 1)).f κ x)
    ((ModuliPoints.OrdinaryEtalePointCount.isGrp_kernelAt L _ _) κ).1 (fun x y hx hy => ((ModuliPoints.OrdinaryEtalePointCount.isGrp_kernelAt L _ _) κ).2 x y hx hy)
  have hr : r ≤ L.l := by
    refine ((h3 (fun y => L.KernelAtPlace w ρ κ y) fun x hx => ⟨?_, PointsAtPlaceDichotomy.primaryAt_map_of_orderLinear L (C.typ a ha).2.lin hx.2⟩).1).trans ?_
    · rw [← Hom.comp_app, ← hc, Hom.comp_app]
      show Hom.app (C.y (a + 1)).f _ (Hom.app (End.h (X.i b)) _ x) = 0
      rw [← Hom.comp_app, (C.typ _ ha1).2.lin b, Hom.comp_app, hx.1, map_zero]
    · simpa using FS.2.2.1
  have hle0 : kernelPointGroup L w (C.y a).f ≤ kernelPointGroup L w (L.mul X 1) := kernelPointGroup_le_of_divides (IsogenyAtPlaceCancellation.mul_lin L X 1) (C.typ _ ha).2.dv
  have : Finite (kernelPointGroup L w (C.y a).f) := Finite.of_injective (AddSubgroup.inclusion hle0) (AddSubgroup.inclusion_injective hle0)
  have hs : Nat.card {x // L.KernelAtPlace w (C.y (a + 1)).f κ x ∧ Hom.app (C.y a).f _ x = 0} ≤ Nat.card (kernelPointGroup L w (C.y a).f) :=
    Nat.card_le_card_of_injective (fun x => ⟨x.1, x.2.2, x.2.1.2⟩)
      fun x y e => Subtype.ext (by have := congrArg Subtype.val e; simpa using this)
  calc Nat.card (kernelPointGroup L w (C.y (a + 1)).f) = _ := e3
    _ ≤ _ := Nat.mul_le_mul hs hr

theorem fin_f (K : LocalIsogenyCalculus) (hR : L.HasHeightAndDimension X) (C : IsogenyChainAtPlace L w t X c J) (a : ℕ) (ha : a ∈ J) : Finite (kernelPointGroup L w (C.y a).f) := by
  have : Finite (kernelPointGroup L w (L.mul X 1)) := fin_mul K hR w
  have hle0 : kernelPointGroup L w (C.y a).f ≤ kernelPointGroup L w (L.mul X 1) := kernelPointGroup_le_of_divides (IsogenyAtPlaceCancellation.mul_lin L X 1) (C.typ _ ha).2.dv
  exact Finite.of_injective (AddSubgroup.inclusion hle0) (AddSubgroup.inclusion_injective hle0)

theorem primaryTorsionPointCard_eq_pow_etaleSteps (K : LocalIsogenyCalculus) (C : IsogenyChainAtPlace L w t X c jA) (hR : L.HasHeightAndDimension X) :
    primaryTorsionPointCard L w X κ = L.l ^ Nat.card {a // a < 2 * Rank.r ∧ C.StE κ a (a + 1)} := by
  classical
  set N := 2 * Rank.r with hN
  have memJ : ∀ a, a ≤ N → a ∈ (jA : Finset ℕ) := fun a h => Finset.mem_range.2 (by omega)
  let F : ℕ → Finset ℕ := fun m => (Finset.range m).filter (fun a => C.StE κ a (a + 1))
  have ecard : Nat.card {a // a < N ∧ C.StE κ a (a + 1)} = (F N).card := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun a => by simp [F])
  rw [ecard]
  refine le_antisymm ?_ (pow_card_etaleSteps_le_torsionCard K C hR (F N) (fun a ha => by
    have := (Finset.mem_range.1 (Finset.mem_filter.1 ha).1); exact ⟨memJ a (by omega), memJ (a + 1) (by omega)⟩)
    (fun a ha => (Finset.mem_filter.1 ha).2))
  have qm : IsLinearQuasiInvertible (L.mul X 1) :=
    ((K.atPlace₃ O W L g κ w X X X c c c).2 1 (L.mul X 1) ((K.atPlace₃ O W L g κ w X X X c c c).1 1)).1
  have hNJ := memJ N le_rfl
  have hmN : L.DividesAtPlace w (L.mul X 1) (C.y N).f :=
    ((K.dg O W L g κ w X (C.y N).Y X (C.y N).f (chain_hasQuasiInverse K C N hNJ)).2.2.2.1 (L.mul X 1) N N qm (chain_degree C N hNJ)
      (hR w).1 (C.typ N hNJ).2.dv).2 rfl
  have hM : kernelPointGroup L w (L.mul X 1) ≤ kernelPointGroup L w (C.y N).f := kernelPointGroup_le_of_divides (C.typ N hNJ).2.lin hmN
  have ind : ∀ m, m ≤ N → Nat.card (kernelPointGroup L w (C.y m).f) ≤ L.l ^ (F m).card := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0J := memJ 0 (Nat.zero_le _)
      have hd : L.DividesAtPlace w (C.y 0).f (Hom.id X.X) :=
        ((K.dg O W L g κ w X (C.y 0).Y X (C.y 0).f (chain_hasQuasiInverse K C 0 h0J)).2.2.2.2.1).1 (chain_degree C 0 h0J)
      have hb : kernelPointGroup L w (C.y 0).f = ⊥ := by
        refine eq_bot_iff.2 fun x hx => ?_
        have h1 := (kernelPointGroup_le_of_divides (PointsAtPlaceDichotomy.lin_id X) hd hx).1
        have e := PointsAtPlaceDichotomy.nsmul_id_apply_point (X := X.X) 1 x
        rw [one_smul, one_smul] at e
        rw [AddSubgroup.mem_bot, ← e]; exact h1
      rw [hb, AddSubgroup.card_bot]; exact Nat.one_le_pow _ _ L.prime.pos
    | succ m ih =>
      intro hm
      have ih := ih (by omega)
      have hmJ := memJ m (by omega)
      have hm1J := memJ (m + 1) hm
      have := fin_f K hR C m hmJ
      have eF : F (m + 1) = if C.StE κ m (m + 1) then insert m (F m) else F m := by
        simp only [F, Finset.range_add_one, Finset.filter_insert]
      by_cases hs : C.StE κ m (m + 1)
      · rw [eF, if_pos hs, Finset.card_insert_of_notMem (by simp [F]), pow_succ]
        exact (step_le K hR C m hmJ hm1J).trans (Nat.mul_le_mul ih le_rfl)
      · rw [eF, if_neg hs]
        refine le_trans (AddSubgroup.card_le_of_le fun x hx => ?_) ih
        by_contra hn
        exact hs ⟨x, hx.2, hx.1, fun h0 => hn ⟨h0, hx.2⟩⟩
  have := fin_f K hR C N hNJ
  exact (AddSubgroup.card_le_of_le hM).trans (ind N le_rfl)

end KernelPointGroupAtPlace
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryCusps
namespace KernelPointGroupAtPlace
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel UnitaryVanishing
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]
  {w : W} {t : ℕ} {X : AbelianSchemeWithAction O κ g} {c : Cl.Pic X.X.A} {J : Finset ℕ}

theorem div_pt (K : LocalIsogenyCalculus) (hl : (L.l : κ) = 0) (hR : L.HasHeightAndDimension X) (u : W) (x : X.X.P κ) (hx : L.KernelAtPlace u (L.mul X 1) κ x) :
    ∃ y, L.KernelAtPlace u (L.mul X 2) κ y ∧ L.l • y = x := by
  obtain ⟨z, hz, e⟩ := ModuliPoints.OrdinarityUnderIsogeny.lift_pt L K (m := 1) hx
  rw [app_mul, pow_one] at e
  exact ⟨z, hz, e⟩

theorem finite_kernelPointGroup_conj (K : LocalIsogenyCalculus) (C : IsogenyChainAtPlace L w t X c J) (a : ℕ) (ha : a ∈ J) : Finite (kernelPointGroup L (L.c w) (C.y a).f) :=
  (K.fs κ g X.X (Classical.choice (PointsAtPlaceDichotomy.lie_ex X.X)) (L.KernelAtPlace (L.c w) (C.y a).f) _ (C.typ a ha).2.dgc).2.1

theorem card_kernelPointGroup_conj_le_succ_mul (K : LocalIsogenyCalculus) (hA : ConjugatePlaceDvdReversal) (ht : ¬ L.l ∣ t) (C : IsogenyChainAtPlace L w t X c J) (a : ℕ) (ha : a ∈ J)
    (ha1 : a + 1 ∈ J) : Nat.card (kernelPointGroup L (L.c w) (C.y a).f) ≤ Nat.card (kernelPointGroup L (L.c w) (C.y (a + 1)).f) * L.l := by
  obtain ⟨b, ρ, hb, hc⟩ := chain_divides_conj hA ht C a ha (a + 1) ha1 (Nat.le_succ a)
  have qa := chain_hasQuasiInverse K C a ha
  have q1 := chain_hasQuasiInverse K C (a + 1) ha1
  have qb : IsLinearQuasiInvertible (X := X) (Y := X) (End.h (X.i b)) := OrderActionQuasiInverse.q_act X (PlacesAboveResidueChar.ne_zero_of_unitAt L (L.c w) hb)
  have qρ : IsLinearQuasiInvertible ρ := OrderActionQuasiInverse.q_cancel q1 (hc ▸ OrderActionQuasiInverse.q_comp qb qa)
  obtain ⟨d, hd⟩ := (K.dg O W L g κ (L.c w) (C.y (a + 1)).Y (C.y a).Y (C.y a).Y ρ qρ).1
  have e1 := (K.dg O W L g κ (L.c w) X (C.y (a + 1)).Y (C.y a).Y (C.y (a + 1)).f q1).2.2.1 ρ _ d qρ
    (C.typ (a + 1) ha1).2.dgc hd
  have hb0 := (K.dg O W L g κ (L.c w) X X X (End.h (X.i b)) qb).2.2.2.2.2 b hb
  have e2 := (K.dg O W L g κ (L.c w) X X (C.y a).Y (End.h (X.i b)) qb).2.2.1 (C.y a).f 0 _ qa hb0
    (C.typ a ha).2.dgc
  rw [hc] at e2
  have hq := OrderActionQuasiInverse.q_comp q1 qρ
  have := (K.dg O W L g κ (L.c w) X (C.y a).Y (C.y a).Y (Hom.comp ρ (C.y (a + 1)).f) hq).2.1 _ _ e1 e2
  have h1 := (C.typ (a + 1) ha1).1
  have hd1 : d = 1 := by omega
  subst hd1
  have FS := K.fs κ g (C.y (a + 1)).Y.X (Classical.choice (PointsAtPlaceDichotomy.lie_ex _)) (L.KernelAtPlace (L.c w) ρ) (L.l ^ 1) hd
  have fP : Finite {x // L.KernelAtPlace (L.c w) (C.y a).f κ x} := finite_kernelPointGroup_conj K C a ha
  have fQ : Finite {y // L.KernelAtPlace (L.c w) ρ κ y} := FS.2.1
  have := finite_kernelPointGroup_conj K C (a + 1) ha1
  obtain ⟨r, e3, h3⟩ := ModuliPoints.OrdinaryEtalePointCount.cnt (Hom.app (C.y (a + 1)).f _) (fun x => L.KernelAtPlace (L.c w) (C.y a).f κ x)
    ((ModuliPoints.OrdinaryEtalePointCount.isGrp_kernelAt L _ _) κ).1 (fun x y hx hy => ((ModuliPoints.OrdinaryEtalePointCount.isGrp_kernelAt L _ _) κ).2 x y hx hy)
  have hr : r ≤ L.l := by
    refine ((h3 (fun y => L.KernelAtPlace (L.c w) ρ κ y) fun x hx => ⟨?_, PointsAtPlaceDichotomy.primaryAt_map_of_orderLinear L (C.typ _ ha1).2.lin hx.2⟩).1).trans ?_
    · rw [← Hom.comp_app, ← hc, Hom.comp_app]
      show Hom.app (C.y a).f _ (Hom.app (End.h (X.i b)) _ x) = 0
      rw [← Hom.comp_app, (C.typ _ ha).2.lin b, Hom.comp_app, hx.1, map_zero]
    · simpa using FS.2.2.1
  have hs : Nat.card {x // L.KernelAtPlace (L.c w) (C.y a).f κ x ∧ Hom.app (C.y (a + 1)).f _ x = 0} ≤
      Nat.card (kernelPointGroup L (L.c w) (C.y (a + 1)).f) :=
    Nat.card_le_card_of_injective (fun x => ⟨x.1, x.2.2, x.2.1.2⟩)
      fun x y e => Subtype.ext (by have := congrArg Subtype.val e; simpa using this)
  calc Nat.card (kernelPointGroup L (L.c w) (C.y a).f) = _ := e3
    _ ≤ _ := Nat.mul_le_mul hs hr

theorem primaryTorsionPointCard_conj_eq_pow_multiplicativeSteps (K : LocalIsogenyCalculus) (hA : ConjugatePlaceDvdReversal) (hl : (L.l : κ) = 0) (C : IsogenyChainAtPlace L w t X c jA) (ht : ¬ L.l ∣ t) (hR : L.HasHeightAndDimension X) :
    primaryTorsionPointCard L (L.c w) X κ = L.l ^ Nat.card {a // a < 2 * Rank.r ∧ C.StM κ a (a + 1)} := by
  classical
  set N := 2 * Rank.r with hN
  have memJ : ∀ a, a ≤ N → a ∈ (jA : Finset ℕ) := fun a h => Finset.mem_range.2 (by omega)
  let F : ℕ → Finset ℕ := fun m => (Finset.range m).filter (fun a => C.StM κ a (a + 1))
  have ecard : Nat.card {a // a < N ∧ C.StM κ a (a + 1)} = (F N).card := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun a => by simp [F])
  rw [ecard]
  refine le_antisymm ?_ (pow_card_multiplicativeSteps_le_conj_torsionCard K hA C ht hR (F N) (fun a ha => by
    have := (Finset.mem_range.1 (Finset.mem_filter.1 ha).1); exact ⟨memJ a (by omega), memJ (a + 1) (by omega)⟩)
    (fun a ha => (Finset.mem_filter.1 ha).2))
  have h0J := memJ 0 (Nat.zero_le _)
  have hNJ := memJ N le_rfl
  have ind : ∀ m, m ≤ N → Nat.card (kernelPointGroup L (L.c w) (C.y 0).f) ≤
      Nat.card (kernelPointGroup L (L.c w) (C.y m).f) * L.l ^ (F m).card := by
    intro m
    induction m with
    | zero => intro _; simp [F]
    | succ m ih =>
      intro hm
      have ih := ih (by omega)
      have hmJ := memJ m (by omega)
      have hm1J := memJ (m + 1) hm
      have := finite_kernelPointGroup_conj K C (m + 1) hm1J
      have eF : F (m + 1) = if C.StM κ m (m + 1) then insert m (F m) else F m := by
        simp only [F, Finset.range_add_one, Finset.filter_insert]
      by_cases hs : C.StM κ m (m + 1)
      · rw [eF, if_pos hs, Finset.card_insert_of_notMem (by simp [F]), pow_succ]
        calc _ ≤ _ := ih
          _ ≤ Nat.card (kernelPointGroup L (L.c w) (C.y (m + 1)).f) * L.l * L.l ^ (F m).card :=
            Nat.mul_le_mul (card_kernelPointGroup_conj_le_succ_mul K hA ht C m hmJ hm1J) le_rfl
          _ = _ := by ring
      · rw [eF, if_neg hs]
        refine ih.trans (Nat.mul_le_mul (AddSubgroup.card_le_of_le fun x hx => ?_) le_rfl)
        by_contra hn
        exact hs ⟨x, hx.2, hx.1, fun h0 => hn ⟨h0, hx.2⟩⟩
  have qm : IsLinearQuasiInvertible (L.mul X 1) :=
    ((K.atPlace₃ O W L g κ w X X X c c c).2 1 (L.mul X 1) ((K.atPlace₃ O W L g κ w X X X c c c).1 1)).1
  have hdN : L.HasKernelDegreeAtPlace (L.c w) (C.y N).f N := by have := (C.typ N hNJ).2.dgc; simpa [N] using this
  have hNm : L.DividesAtPlace (L.c w) (C.y N).f (L.mul X 1) :=
    ((K.dg O W L g κ (L.c w) X X (C.y N).Y (L.mul X 1) qm).2.2.2.1 (C.y N).f N N (chain_hasQuasiInverse K C N hNJ)
      (hR (L.c w)).1 hdN (chain_divides_mul K hA ht C)).2 rfl
  have q2 : IsLinearQuasiInvertible (L.mul X 2) := OrderActionQuasiInverse.q_comp qm qm |> fun h => by rwa [IsogenyAtPlaceCancellation.mul_mul'] at h
  have hm2 : L.HasKernelDegreeAtPlace (L.c w) (L.mul X 2) (2 * Rank.r + 2 * Rank.r) := by
    have := (K.dg O W L g κ (L.c w) X X X (L.mul X 1) qm).2.2.1 (L.mul X 1) _ _ qm (hR (L.c w)).1 (hR (L.c w)).1
    rwa [IsogenyAtPlaceCancellation.mul_mul'] at this
  obtain ⟨f', hf'⟩ := (C.typ 0 h0J).2.qi
  have h02 : L.DividesAtPlace (L.c w) (C.y 0).f (L.mul X 2) :=
    ⟨1, f', PlacesAboveResidueChar.unitAt_one₂ L (L.c w), by rw [OrderActionQuasiInverse.act_one, Hom.comp_id, hf']⟩
  have h20 : L.DividesAtPlace (L.c w) (L.mul X 2) (C.y 0).f :=
    ((K.dg O W L g κ (L.c w) X (C.y 0).Y X (C.y 0).f (chain_hasQuasiInverse K C 0 h0J)).2.2.2.1 (L.mul X 2) _ _ q2
      (C.typ 0 h0J).2.dgc hm2 h02).2 (by omega)
  have := finite_kernelPointGroup_conj K C 0 h0J
  have := finite_kernelPointGroup_conj K C N hNJ
  have fP : Finite {x // L.KernelAtPlace (L.c w) (C.y 0).f κ x} := finite_kernelPointGroup_conj K C 0 h0J
  have fQ : Finite {x // L.KernelAtPlace (L.c w) (L.mul X 1) κ x} := fin_mul K hR (L.c w)
  let φ : X.X.P κ →+ X.X.P κ := { toFun := fun x => L.l • x, map_zero' := smul_zero _, map_add' := smul_add _ }
  obtain ⟨r, e1, h2⟩ := ModuliPoints.OrdinaryEtalePointCount.cnt φ (fun x => L.KernelAtPlace (L.c w) (C.y 0).f κ x) ((ModuliPoints.OrdinaryEtalePointCount.isGrp_kernelAt L _ _) κ).1
    (fun x y hx hy => ((ModuliPoints.OrdinaryEtalePointCount.isGrp_kernelAt L _ _) κ).2 x y hx hy)
  have hsub : ∀ x, L.KernelAtPlace (L.c w) (C.y 0).f κ x → L.KernelAtPlace (L.c w) (L.mul X 1) κ (φ x) := fun x hx => by
    refine ⟨?_, ?_⟩
    · have : Hom.app (L.mul X (2 * 1)) _ x = 0 := by rw [← hf', Hom.comp_app, hx.1, map_zero]
      rw [app_mul] at this
      show Hom.app (L.mul X 1) _ (L.l • x) = 0
      rw [app_mul, pow_one, smul_smul, ← pow_two]; simpa using this
    · have := PointsAtPlaceDichotomy.primaryAt_map_of_orderLinear L (IsogenyAtPlaceCancellation.mul_lin L X 1) hx.2
      rw [app_mul, pow_one] at this; exact this
  have hr : r = primaryTorsionPointCard L (L.c w) X κ := ((h2 (fun y => L.KernelAtPlace (L.c w) (L.mul X 1) κ y) hsub).2 fun y hy => by
    obtain ⟨z, hz, rfl⟩ := div_pt K hl hR (L.c w) y hy
    exact ⟨z, OrderActionQuasiInverse.kernelAt_le_of_dividesAt L (C.typ 0 h0J).2.lin h20 κ z hz, rfl⟩)
  have : Finite {x // L.KernelAtPlace (L.c w) (C.y 0).f κ x ∧ φ x = 0} :=
    Finite.of_injective (fun x => (⟨x.1, x.2.1⟩ : {x // L.KernelAtPlace (L.c w) (C.y 0).f κ x}))
      fun x y e => Subtype.ext (by have := congrArg Subtype.val e; simpa using this)
  have hs : Nat.card (kernelPointGroup L (L.c w) (C.y N).f) ≤ Nat.card {x // L.KernelAtPlace (L.c w) (C.y 0).f κ x ∧ φ x = 0} :=
    Nat.card_le_card_of_injective (fun x => ⟨x.1, OrderActionQuasiInverse.kernelAt_le_of_dividesAt L (C.typ 0 h0J).2.lin
      (chain_divides_conj hA ht C 0 h0J N hNJ (Nat.zero_le _)) κ x.1 x.2, by
        have := (OrderActionQuasiInverse.kernelAt_le_of_dividesAt L (IsogenyAtPlaceCancellation.mul_lin L X 1) hNm κ x.1 x.2).1
        rw [app_mul, pow_one] at this; exact this⟩)
      fun x y e => Subtype.ext (by have := congrArg Subtype.val e; simpa using this)
  have hpos : 0 < Nat.card (kernelPointGroup L (L.c w) (C.y N).f) := Nat.card_pos
  have key : primaryTorsionPointCard L (L.c w) X κ * Nat.card (kernelPointGroup L (L.c w) (C.y N).f) ≤
      L.l ^ (F N).card * Nat.card (kernelPointGroup L (L.c w) (C.y N).f) := by
    calc _ ≤ Nat.card {x // L.KernelAtPlace (L.c w) (C.y 0).f κ x ∧ φ x = 0} * r := by rw [hr, mul_comm]; exact Nat.mul_le_mul hs le_rfl
      _ = Nat.card (kernelPointGroup L (L.c w) (C.y 0).f) := e1.symm
      _ ≤ _ := ind N le_rfl
      _ = _ := mul_comm _ _
  exact Nat.le_of_mul_le_mul_right key hpos

end KernelPointGroupAtPlace
end UnitaryCusps
end
end
