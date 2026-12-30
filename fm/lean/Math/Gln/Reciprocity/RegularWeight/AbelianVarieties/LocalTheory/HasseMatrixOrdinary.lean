import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.FrobeniusKernel
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HodgeBundleHasseInvariant
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.PairingsIsogenyAdjoints
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.OrdersAndHeight
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Isogenies
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HodgeBundleFrames
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.FiniteAlgebraDimension
namespace HasseMatrixOrdinary
variable {κ : Type} [Field κ] {g : ℕ} {X X' : AbS κ g} {σ : κ →+* κ} {gA : X'.A ⟶ X.A} {F : Hom X X'}
  {ℓ : ℕ}

theorem ker_ord (hF : IsIsog F) : ∃ n, Ord X (fun _ _ _ x => Hom.app F _ x = 0) n := by
  obtain ⟨hf, hfl, -⟩ := hF
  haveI := hf
  haveI := hfl
  obtain ⟨𝒦, _, _, k₀, h1, h2, h3, h4⟩ := FiniteSubgroupOrder.ker_rep X X' F (X'.L.one (𝟙 (Sp κ))).1
    (X'.L.one (𝟙 (Sp κ))).2 fun T _ _ => (congrArg Subtype.val (X'.L.one_natural (𝟙 _)
      (spm (algebraMap κ T)) (spm (algebraMap κ T)) (Category.comp_id _))).symm
  exact ⟨_, 𝒦, _, _, k₀, h1, h2, rfl, fun T _ _ x => ⟨h3 T x, h4 T⟩⟩

theorem frob_tan (hp : ℓ.Prime) (hℓ : (ℓ : κ) = 0) (hb : IsBC σ X X' gA) (hF : IsFrob gA ℓ F) (d : X.Lie)
    (v : d.V) : Hom.app F _ (tv d v) = 0 := by
  obtain ⟨σ₂, hσ₂⟩ := FrobeniusKernelOrder.frob_ex hp hℓ (DualNumber κ)
  refine FrobeniusKernelOrder.frob_tau hb hF hσ₂ d (FiniteAlgebraDimension.dualNumberEpsIdeal κ) FiniteAlgebraDimension.dualNumberEpsIdeal_mul_self₂ (fun t ht => ?_) _
  have h2 : t * t = 0 := by
    have := Ideal.mul_mem_mul ht ht
    rwa [FiniteAlgebraDimension.dualNumberEpsIdeal_mul_self₂, Ideal.mem_bot] at this
  rw [hσ₂, ← Nat.sub_add_cancel hp.two_le, pow_add, pow_two, h2, mul_zero]

theorem ker_grp {Y : AbS κ g} (φ : Hom X Y) : PointSubfunctor.IsGrp (X := X) (fun _ _ _ x => Hom.app φ _ x = 0) :=
  fun T _ _ => ⟨map_zero _, fun x y hx hy => (map_sub (Hom.app φ _) x y).trans (by rw [hx, hy, sub_self])⟩

theorem frob_ord (hp : ℓ.Prime) (hℓ : (ℓ : κ) = 0) (hb : IsBC σ X X' gA) (hF : IsFrob gA ℓ F)
    (hFi : IsIsog F) (d : X.Lie) (bs : Module.Basis (Fin g) κ d.V) :
    Ord X (fun _ _ _ x => Hom.app F _ x = 0) (ℓ ^ g) := by
  obtain ⟨n, hn⟩ := ker_ord hFi
  obtain ⟨A, _, _, x₀, _, hA, r⟩ := ord_rep hn
  obtain ⟨ε, hε⟩ := r.ex (T := κ) (x := 0) (map_zero _)
  obtain ⟨σ', hσ'⟩ := FrobeniusKernelOrder.frob_ex hp hℓ A
  have hq : ∀ u, ε u = 0 → u ^ ℓ = 0 := fun u hu => by
    have := FrobeniusKernelOrder.frob_rep hb hF hσ' r hε (AlgHom.id κ A) (by rw [map_id]; exact r.self) u hu
    simpa using this
  have hup := MiddleDegreeVanishing.DualNumberTangentRankBound.upper d r ε hε hp.pos hq ⊤ (fun v _ => Submodule.mem_top)
  have hlow := IwahoriModel.ModuliPoints.tangent_lower_bound_holds κ ℓ g n g X d _ bs hp hℓ (ker_grp F) hn bs.linearIndependent
    (fun i h => by rw [DifferentialTangentAction.tan_eq d h]; exact frob_tan hp hℓ hb hF d _)
  rw [hA, finrank_top, Module.finrank_eq_card_basis bs, Fintype.card_fin] at hup
  rwa [le_antisymm hup hlow] at hn

theorem exists_basis_of_tangent_baseChange {T T' : Type} [CommRing T] [CommRing T'] {ψ : T →+* T'} {Y : AbS T g} {Y' : AbS T' g}
    {a : Y'.A ⟶ Y.A} (hb : IsBC ψ Y Y' a) (d : Y.Lie) (d' : Y'.Lie) {I : Type} (b : Module.Basis I T d.V)
    (b' : I → d'.V) (h : IsTangentBaseChange ψ d d' a b b') : ∃ B : Module.Basis I T' d'.V, ∀ j, B j = b' j := by
  letI : Algebra T T' := ψ.toAlgebra
  obtain ⟨e, he, -⟩ := Om.tan_e (X := Y) (X₁ := Y') (gA := a) hb d d'
  refine ⟨(Algebra.TensorProduct.basis T' b).map e, fun j => ?_⟩
  rw [Module.Basis.map_apply, Algebra.TensorProduct.basis_apply]
  exact Om.tan_uniq hb (he _) (Om.tangentBaseChange_iff_forall.1 h j)

theorem frob_bij [IsAlgClosed κ] (hσ : ∀ y, σ y = y ^ ℓ) (hp : ℓ.Prime) (hb : IsBC σ X X' gA)
    (hF : IsFrob gA ℓ F) : Function.Bijective (Hom.app F (spm (algebraMap κ κ))) := by
  have hsj : Function.Surjective σ := fun y => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq y hp.pos
    exact ⟨z, by rw [hσ, hz]⟩
  let e := RingEquiv.ofBijective σ ⟨σ.injective, hsj⟩
  have h4 : spm e.symm.toRingHom ≫ spm σ = 𝟙 _ := by
    rw [← Cl.specMap_comp_eq₁₃]
    have : e.symm.toRingHom.comp σ = RingHom.id κ := RingHom.ext fun y => e.symm_apply_apply y
    rw [this]; simp [spm]
  have h5 : spm σ ≫ spm e.symm.toRingHom = 𝟙 _ := by
    rw [← Cl.specMap_comp_eq₁₃]
    have : σ.comp e.symm.toRingHom = RingHom.id κ := RingHom.ext fun y => e.apply_symm_apply y
    rw [this]; simp [spm]
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · have e1 := hF κ σ x hσ
    have e2 := hF κ σ (0 : X.P κ) hσ
    rw [hx] at e1
    rw [map_zero] at e2
    have h3 : spm σ ≫ x.1 = spm σ ≫ (0 : X.P κ).1 := e1.symm.trans e2
    refine Subtype.ext ?_
    have := congrArg (spm e.symm.toRingHom ≫ ·) h3
    simpa only [← Category.assoc, h4, Category.id_comp] using this
  · have hy : (spm e.symm.toRingHom ≫ y.1 ≫ gA) ≫ X.f = spm (algebraMap κ κ) := by
      have h6 : spm (algebraMap κ κ) = 𝟙 (Sp κ) := by simp [spm]
      rw [Category.assoc, Category.assoc, hb.pb.w, ← Category.assoc y.1, y.2, h6, Category.id_comp, h4]
    let x : X.P κ := ⟨spm e.symm.toRingHom ≫ y.1 ≫ gA, hy⟩
    refine ⟨x, Subtype.ext (hb.pb.hom_ext ?_ ?_)⟩
    · rw [hF κ σ x hσ]
      show spm σ ≫ spm e.symm.toRingHom ≫ y.1 ≫ gA = _
      rw [← Category.assoc, h5, Category.id_comp]
    · rw [(Hom.app F _ x).2, y.2]

theorem det_iff {V₁ V₂ : Type} [AddCommGroup V₁] [Module κ V₁] [AddCommGroup V₂] [Module κ V₂]
    (B : Module.Basis (Fin g) κ V₁) (b : Module.Basis (Fin g) κ V₂) (D : V₁ →ₗ[κ] V₂)
    (M : Matrix (Fin g) (Fin g) κ) (hM : ∀ j, D (B j) = ∑ l, M l j • b l) :
    M.det ≠ 0 ↔ ∀ v, D v = 0 → v = 0 := by
  have hm : LinearMap.toMatrix B b D = M := by
    ext l j
    simp [LinearMap.toMatrix_apply, hM j, Finsupp.single_apply]
  have key : ∀ v, M.mulVec (B.repr v) = b.repr (D v) := fun v => by
    rw [← hm]; exact LinearMap.toMatrix_mulVec_repr B b D v
  refine ⟨fun h v hv => ?_, fun h h0 => ?_⟩
  · by_contra hne
    refine h (Matrix.exists_mulVec_eq_zero_iff.1 ⟨B.repr v, fun e => hne ?_, ?_⟩)
    · exact B.repr.injective (by ext j; simpa using congrFun e j)
    · rw [key, hv]; simp
  · obtain ⟨c, hc, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have e1 : (B.repr (B.equivFun.symm c) : Fin g → κ) = c := B.equivFun.apply_symm_apply c
    have e2 := key (B.equivFun.symm c)
    rw [e1, hc0] at e2
    have e3 : D (B.equivFun.symm c) = 0 := b.repr.injective (by
      ext l; simpa using (congrFun e2 l).symm)
    have e4 := h _ e3
    exact hc (by rw [← e1, e4]; simp)
end HasseMatrixOrdinary
open HasseMatrixOrdinary
theorem hasseOrd_loc : HasseOrd := by
  intro κ _ _ g ℓ X e b M hp hl ⟨σ, X', gA, F, V, e', b', DV, hσ, bc, hF, hVF, ht, hD, hM⟩
  have hℓ := hp.pos
  obtain ⟨hFi, hFV⟩ := isogOf_holds κ g X X' F V ℓ hℓ hVF
  obtain ⟨hVi, -⟩ := isogOf_holds κ g X' X V F ℓ hℓ hFV
  have hFo := frob_ord hp hl bc hF hFi e b
  obtain ⟨n, hn⟩ := ker_ord hVi
  haveI := hFi.1
  haveI := hFi.2.1
  have tor : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.P T),
      Hom.app V _ (Hom.app F _ x) = Hom.app (ℓ • Hom.id X) _ x := fun T _ _ x => by
    rw [← hVF, Hom.comp_app]
  have h2 : Ord X (fun _ _ _ x => Hom.app (ℓ • Hom.id X) _ x = 0) (ℓ ^ g * n) := by
    have := MiddleDegreeVanishing.PreimageOrderFiniteFlat.ord_pre_field X X' F _ _ hFo _ hn
    simpa only [tor] using this
  have h3 := FiniteSubgroupOrder.ord_unique X h2 (IwahoriModel.OrderAtPlaceMultiplicativity.ord_tors X hℓ)
  have hn' : n = ℓ ^ g := by
    have hpos : 0 < ℓ ^ g := pow_pos hℓ g
    refine Nat.eq_of_mul_eq_mul_left hpos ?_
    rw [h3, ← pow_add, two_mul]
  subst hn'
  have hfs := (finiteSubgroup_holds κ g X' e' _ _ hn).2.2.2.1 (ker_grp V)
  obtain ⟨B, hB⟩ := exists_basis_of_tangent_baseChange bc e e' b b' ht
  have hc : Nat.card {x : X.P κ // ℓ • x = 0} = Nat.card {y : X'.P κ // Hom.app V _ y = 0} :=
    Nat.card_congr (Equiv.subtypeEquiv (Equiv.ofBijective _ (frob_bij hσ hp bc hF)) fun x => by
      show _ ↔ Hom.app V _ (Hom.app F _ x) = 0
      rw [tor, Cl.app_nsmul_id])
  rw [hc, hfs, det_iff B b DV M (fun j => by rw [hB]; exact hM j)]
  refine forall_congr' fun v => imp_congr_left ?_
  refine ⟨fun h h' => ?_, fun h => tangentVector_injective e ?_⟩
  · rw [DifferentialTangentAction.tan_eq e' h']
    show Hom.app V _ (tv e' v) = 0
    rw [app_tv_eq_tv_of_isD hD, h, map_zero]
  · have h1 := h DifferentialTangentAction.span_sq
    rw [DifferentialTangentAction.tan_eq e' DifferentialTangentAction.span_sq] at h1
    rw [← app_tv_eq_tv_of_isD hD, map_zero]
    exact h1
end IwahoriModel.SG
