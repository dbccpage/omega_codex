import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.WeilCohomology
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IntegralReduced.ReducedOfSmooth
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.GaloisRingAutomorphism
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.GenericFibre
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.ModelsOverTrait
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.DegreeIdentity
import Gln.Functoriality.SmallRank.EtaleCohomology.ShimuraTower.SmoothProjectiveBaseChange
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
namespace DecompositionGroupAction
theorem sepProj {R : Type} [CommRing R] {X : SmallScheme₃} {f : X ⟶ Sp R} (h : IsProj f) : X.IsSeparated := by
  obtain ⟨n, i, hi, -⟩ := h
  have : IsSeparated i := IsSeparated.of_isAffineHom i
  refine ⟨?_⟩
  rw [show terminal.from X = i ≫ terminal.from _ from terminal.hom_ext _ _]
  infer_instance
theorem hom_ext_of_algebraicClosure_points {X Y : SmallScheme₃} (p : X ⟶ Sp Qb) [Smooth p] [Y.IsSeparated] (Φ Ψ : X ⟶ Y)
    (h : ∀ P : Sp Qb ⟶ X, P ≫ p = 𝟙 _ → P ≫ Φ = P ≫ Ψ) : Φ = Ψ := by
  have : IsReduced X := isReduced_of_smooth_of_field p
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace p
  refine ext_of_fromSpecResidueField_eq Φ Ψ (terminal.from Y) (closedPoints X)
    (dense_iff_closure_eq.2 closure_closedPoints) (fun x hx => ?_) (terminal.hom_ext _ _)
  have e := h (pointOfClosedPoint p x hx) (pointOfClosedPoint_comp p x hx)
  simp only [pointOfClosedPoint, Category.assoc] at e
  exact (cancel_epi _).1 e
end DecompositionGroupAction
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical Pointwise
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure
namespace DecompositionGroupAction
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}
theorem ptDense (Z : ITower M) {K' J : Subgroup (UnitarySimilitudeGroupType B C)} (hK' : T.sm K') (hJ : IsOpenCompactConjugateInto K J)
    (Φ Ψ : bc (T.f K') (algebraMap k Qb) ⟶ Z.Z J) (hq : Φ ≫ Z.f J = Ψ ≫ Z.f J)
    (h : ∀ p, pullback.lift (T.pt K' p).1 (𝟙 _) (by rw [(T.pt K' p).2]; simp) ≫ Φ =
      pullback.lift (T.pt K' p).1 (𝟙 _) (by rw [(T.pt K' p).2]; simp) ≫ Ψ) : Φ = Ψ := by
  have : SmoothOfRelativeDimension (N - 1) (T.f K') := (T.sp K' hK').1
  have : Smooth (T.f K') := SmoothOfRelativeDimension.smooth (N - 1) _
  have : (Z.Z J).IsSeparated := sepProj (Z.proj J hJ)
  refine hom_ext_of_algebraicClosure_points (pullback.snd (T.f K') (spectrumMap₂ (algebraMap k Qb))) Φ Ψ fun P hP => ?_
  obtain ⟨p, hp⟩ := T.pt_surj K' hK' ⟨P ≫ pullback.fst _ _, by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hP, Category.id_comp]⟩
  have e : P = pullback.lift (T.pt K' p).1 (𝟙 _) (by rw [(T.pt K' p).2]; simp) :=
    pullback.hom_ext (by rw [pullback.lift_fst, hp]) (by rw [pullback.lift_snd, hP])
  rw [e]
  exact h p
theorem toQbar_comp_toValuationRing (v : Over k w) : (ClosureValuationRing.toQ v.P).comp v.toO = (algebraMap k Qb).comp (LocalizedIntegers.toK w) := by
  apply IsLocalization.ringHom_ext w.asIdeal.primeCompl
  ext x
  simp [Over.toO, ClosureValuationRing.toQ, LocalizedIntegers.toK, Localization.localRingHom_to_map, IsLocalization.lift_eq]
  rfl
theorem galMap_eq {X : SmallScheme₃} (f : X ⟶ Sp k) {g : G} (hk : g ∈ Gal k) :
    galMap f (algebraMap k Qb) (g : Qb →+* Qb) = pullback.map _ _ _ _ (𝟙 _) (spectrumMap₂ (g : Qb →+* Qb)) (𝟙 _) (by simp)
      (by rw [Category.comp_id, specMap_comp₄, show (g : Qb →+* Qb).comp (algebraMap k Qb) = algebraMap k Qb from
        RingHom.ext fun x => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hk _ x.2]) := by
  have h : (g : Qb →+* Qb).comp (algebraMap k Qb) = algebraMap k Qb :=
    RingHom.ext fun x => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hk _ x.2
  rw [galMap, dif_pos h]
variable [∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb] {Z : ITower M} {KI : Subgroup (UnitarySimilitudeGroupType B C)} {v : Over k w}
@[reassoc] theorem projection_comp_genericFibre_comp_structureMap (b : IwahoriBase Z KI v) :
    b.π ≫ b.X.g ≫ b.X.f = pullback.snd _ _ ≫ spectrumMap₂ (algebraMap (ClosureValuationRing v.P) Qb) := by
  rw [b.X.sq.w, ← Category.assoc, b.ovπ]
theorem twBase_gal (hLv : IsOpenCompactConjugateInto K KI) (hIK : KI ≤ K) (b : IwahoriBase Z KI v) (g : G) (hg : g ∈ loc k v.P) :
    galMap (T.f b.K') (algebraMap k Qb) (g : Qb →+* Qb) ≫ b.π = b.π ≫ (twBase b g hg).τG := by
  have hk : g ∈ Gal k := (Subgroup.mem_inf.1 hg).2
  have hK'L : IsOpenCompactConjugateInto K b.K' := ⟨(T.small_isOpen_isCompact _ b.smK').1, (T.small_isOpen_isCompact _ b.smK').2, 1, fun a ha => by simpa using hIK (b.le ha)⟩
  have h3 : ∀ a ∈ b.K', (1 : UnitarySimilitudeGroupType B C)⁻¹ * a * 1 ∈ KI := fun a ha => by simpa using b.le ha
  have hΦ : b.π ≫ b.X.g ≫ b.e = pullback.fst _ _ ≫ Z.j b.K' b.smK' hK'L ≫ Z.τ 1 b.K' KI hK'L hLv h3 := by
    apply ptDense Z b.smK' hLv
    · simp only [Category.assoc]
      rw [b.e_isPullback.w, ← Category.assoc b.X.g, ← Category.assoc b.π, projection_comp_genericFibre_comp_structureMap, Category.assoc, Z.τ_over, (Z.j_isPullback _ _ _).w, ← Category.assoc (pullback.fst _ _), pullback.condition,
        Category.assoc, specMap_comp₄, specMap_comp₄]
      congr 2
      exact toQbar_comp_toValuationRing v
    · intro p
      rw [← Category.assoc, ← b.ptI_gen, pullback.lift_fst_assoc, ← Category.assoc (T.pt b.K' p).1,
        ← Z.pt_j, Category.assoc, Z.pt_τ, T.act_one]
      show (b.X.sq.lift _ _ _ ≫ b.X.g) ≫ b.e = _
      rw [b.X.sq.lift_fst, Category.assoc, b.ptI_e]
  apply b.X.sq.hom_ext
  · rw [Category.assoc, Category.assoc, (twBase b g hg).w]
    apply b.e_isPullback.hom_ext
    · simp only [Category.assoc]
      rw [twBase_comp_proj, hΦ, galMap_eq _ hk]
      simp only [pullback.map, pullback.lift_fst_assoc, Category.comp_id]
    · simp only [Category.assoc, twBase_comp_structureMap, projection_comp_genericFibre_comp_structureMap_assoc]
      rw [galMap_eq _ hk]
      simp only [pullback.map, projection_comp_genericFibre_comp_structureMap, pullback.lift_snd_assoc, Category.assoc, specMap_comp₄]
      congr 2
      ext a
      exact (toQ_twBase_apply b g hg a).symm
  · rw [Category.assoc, Category.assoc, b.ovπ]
    show _ = b.π ≫ b.X.sq.lift _ _ _ ≫ b.X.fG
    rw [b.X.sq.lift_snd, ← Category.assoc, b.ovπ, galMap_eq _ hk]
    simp only [pullback.map, pullback.lift_snd]
end DecompositionGroupAction
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical Pointwise
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure
namespace DecompositionGroupAction
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}
  [∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb] {Z : ITower M} {KI : Subgroup (UnitarySimilitudeGroupType B C)} {v : Over k w}
theorem genInj (hLv : IsOpenCompactConjugateInto K KI) (b : IwahoriBase Z KI v) (y y' : b.X.Pt) (h : y.gen = y'.gen) : y = y' := by
  have hZ : IsSeparated (Z.f KI) := by
    obtain ⟨m, i, hfin, hi⟩ := Z.proj KI hLv
    rw [← hi]; infer_instance
  have hX : IsSeparated b.X.f := MorphismProperty.of_isPullback (P := @IsSeparated) b.e_isPullback hZ
  haveI : IsDomain (ClosureValuationRing v.P) := (inferInstance : EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb).dom
  haveI : IsFractionRing (ClosureValuationRing v.P) Qb := (inferInstance : EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb).fr
  haveI : IsDominant (spectrumMap₂ (algebraMap (ClosureValuationRing v.P) Qb)) := ⟨by
    rw [AlgebraicGeometry.Spec.map_base]
    exact (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (algebraMap (ClosureValuationRing v.P) Qb)).2 (fun a ha => by
      rw [RingHom.mem_ker] at ha
      have : a = 0 := IsFractionRing.injective (ClosureValuationRing v.P) Qb (by rw [ha, map_zero])
      rw [this]; exact zero_mem _)⟩
  apply Subtype.ext
  refine ext_of_isDominant_of_isSeparated b.X.f (by rw [y.2, y'.2]) (spectrumMap₂ (algebraMap (ClosureValuationRing v.P) Qb)) ?_
  have := congrArg (· ≫ b.X.g) h
  simpa [NearbyCycles.IntegralModel₂.Pt.gen, b.X.sq.lift_fst] using this
theorem inv_comp_eq_ringHom_id (g : G) : ((g⁻¹ : G) : Qb →+* Qb).comp (g : Qb →+* Qb) = RingHom.id Qb :=
  RingHom.ext fun x => by simp
theorem g_inv (g : G) : (g : Qb →+* Qb).comp ((g⁻¹ : G) : Qb →+* Qb) = RingHom.id Qb :=
  RingHom.ext fun x => by simp
theorem fix_k {g : G} (hk : g ∈ Gal k) : (g : Qb →+* Qb).comp (algebraMap k Qb) = algebraMap k Qb :=
  RingHom.ext fun x => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hk _ x.2
theorem gen_pt (b : IwahoriBase Z KI v) (g : G) (hg : g ∈ loc k v.P) (y : b.X.Pt) :
    ((twBase b g hg).pt y).gen = spectrumMap₂ ((g⁻¹ : G) : Qb →+* Qb) ≫ y.gen ≫ (twBase b g hg).τG := by
  apply b.X.sq.hom_ext
  · show b.X.sq.lift _ _ _ ≫ b.X.g = _
    rw [b.X.sq.lift_fst, Category.assoc, Category.assoc, (twBase b g hg).w]
    show _ = spectrumMap₂ _ ≫ (b.X.sq.lift _ _ _ ≫ b.X.g) ≫ _
    rw [b.X.sq.lift_fst]
    show spectrumMap₂ (algebraMap (ClosureValuationRing v.P) Qb) ≫ spectrumMap₂ _ ≫ y.1 ≫ _ = _
    simp only [← Category.assoc, specMap_comp₄]
    congr 3
    ext a
    show ClosureValuationRing.toQ v.P ((twBase b g hg).σ.symm a) = (g⁻¹ : G) (ClosureValuationRing.toQ v.P a)
    have := toQ_twBase_apply b g hg ((twBase b g hg).σ.symm a)
    rw [RingEquiv.apply_symm_apply] at this
    rw [this]; simp
  · show b.X.sq.lift _ _ _ ≫ b.X.fG = _
    rw [b.X.sq.lift_snd]
    show _ = spectrumMap₂ _ ≫ y.gen ≫ b.X.sq.lift _ _ _ ≫ b.X.fG
    rw [b.X.sq.lift_snd]
    show _ = spectrumMap₂ _ ≫ b.X.sq.lift _ _ _ ≫ b.X.fG ≫ _
    rw [← Category.assoc (b.X.sq.lift _ _ _), b.X.sq.lift_snd, Category.id_comp, specMap_comp₄, inv_comp_eq_ringHom_id, specMap_id₂]
theorem integralPoint_eq_galoisTwist (hLv : IsOpenCompactConjugateInto K KI) (hIK : KI ≤ K) (b : IwahoriBase Z KI v) (g : G) (hg : g ∈ loc k v.P) (q q' : T.Pt)
    (h : (T.pt b.K' q').1 = spectrumMap₂ ((g⁻¹ : G) : Qb →+* Qb) ≫ (T.pt b.K' q).1) :
    b.ptI q' = (twBase b g hg).pt (b.ptI q) := by
  have hk : g ∈ Gal k := (Subgroup.mem_inf.1 hg).2
  apply genInj hLv b
  rw [gen_pt, b.ptI_gen, b.ptI_gen, Category.assoc, ← twBase_gal hLv hIK b g hg]
  simp only [← Category.assoc]
  congr 1
  rw [galMap_eq _ hk]
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, pullback.map, pullback.lift_fst, Category.assoc, pullback.lift_fst_assoc,
      Category.comp_id, h]
  · rw [pullback.lift_snd, Category.assoc, pullback.map, pullback.lift_snd, Category.assoc, pullback.lift_snd_assoc,
      Category.id_comp, specMap_comp₄, inv_comp_eq_ringHom_id, specMap_id₂]
end DecompositionGroupAction
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical Pointwise
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure
namespace DecompositionGroupAction
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I}
theorem ptGal_ex {L : Subgroup (UnitarySimilitudeGroupType B C)} (sL : T.sm L) {g : G} (hk : g ∈ Gal k) (q : T.Pt) :
    ∃ q', (T.pt L q').1 = spectrumMap₂ ((g⁻¹ : G) : Qb →+* Qb) ≫ (T.pt L q).1 := by
  have hk' : g⁻¹ ∈ Gal k := inv_mem hk
  obtain ⟨q', hq'⟩ := T.pt_surj L sL ⟨spectrumMap₂ ((g⁻¹ : G) : Qb →+* Qb) ≫ (T.pt L q).1, by
    rw [Category.assoc, (T.pt L q).2, specMap_comp₄, fix_k hk']⟩
  exact ⟨q', congrArg Subtype.val hq'⟩
theorem lvl_act {L K' : Subgroup (UnitarySimilitudeGroupType B C)} (sL : T.sm L) (sK' : T.sm K') (δ : UnitarySimilitudeGroupType B C)
    (h₃ : ∀ a ∈ L, δ⁻¹ * a * δ ∈ K') (σ : Qb →+* Qb) (q q' : T.Pt)
    (h : (T.pt L q').1 = spectrumMap₂ σ ≫ (T.pt L q).1) :
    (T.pt K' (T.act q' δ)).1 = spectrumMap₂ σ ≫ (T.pt K' (T.act q δ)).1 := by
  rw [← T.pt_t δ L K' sL sK' h₃, h, Category.assoc, T.pt_t]
theorem lvl_down {L K' : Subgroup (UnitarySimilitudeGroupType B C)} (sL : T.sm L) (sK' : T.sm K') (hle : L ≤ K')
    (σ : Qb →+* Qb) (q q' : T.Pt) (h : (T.pt L q').1 = spectrumMap₂ σ ≫ (T.pt L q).1) :
    (T.pt K' q').1 = spectrumMap₂ σ ≫ (T.pt K' q).1 := by
  have := lvl_act sL sK' 1 (fun a ha => by simpa using hle ha) σ q q' h
  simpa [T.act_one] using this
theorem lvl_fin (K' : Subgroup (UnitarySimilitudeGroupType B C)) (sK' : T.sm K') (S : Finset (UnitarySimilitudeGroupType B C)) (L₀ : Subgroup (UnitarySimilitudeGroupType B C))
    (s₀ : T.sm L₀) : ∃ L, T.sm L ∧ L ≤ L₀ ∧ ∀ δ ∈ S, ∀ a ∈ L, δ⁻¹ * a * δ ∈ K' := by
  induction S using Finset.induction_on with
  | empty => exact ⟨L₀, s₀, le_rfl, by simp⟩
  | insert δ S _ ih =>
    obtain ⟨L₁, s₁, h₁, h₁'⟩ := ih
    obtain ⟨L, hL, sL, -⟩ := T.small_cofinal L₁ (K'.map (MulAut.conj δ).toMonoidHom) s₁
      (T.small_isOpen_isCompact _ (T.sm_conj K' δ sK')).1
    refine ⟨L, sL, (hL.trans inf_le_left).trans h₁, fun d hd a ha => ?_⟩
    rcases Finset.mem_insert.1 hd with rfl | hd
    · obtain ⟨b, hb, hba⟩ := Subgroup.mem_map.1 ((hL.trans inf_le_right) ha)
      rw [← hba]; simpa [MulAut.conj_apply, mul_assoc] using hb
    · exact h₁' d hd a ((hL.trans inf_le_left) ha)
end DecompositionGroupAction
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical Pointwise
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure
namespace DecompositionGroupAction
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}
  [∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb] {Z : ITower M} {KI : Subgroup (UnitarySimilitudeGroupType B C)} {v : Over k w}
theorem support_smul_single_one {α β : Type} (f : α → ℤ) (a : α → β) :
    Function.support (fun x => f x • Finsupp.single (a x) (1 : ℤ)) = Function.support f := by
  ext x; simp [Finsupp.smul_single]
theorem twEqv (hLv : IsOpenCompactConjugateInto K KI) (hIK : KI ≤ K) (b : IwahoriBase Z KI v) (c : UnitarySimilitudeGroupType B C)
    (U : Fin (N + 1) × Bool → NearbyCycles.ModelCorrespondence b.X b.X) (hU : ActsByHeckeFunctions b c U) (g : G) (hg : g ∈ loc k v.P) :
    (twBase b g hg).Eqv U := by
  intro o y
  obtain ⟨q, rfl⟩ := b.ptI_surj y
  have hk : g ∈ Gal k := (Subgroup.mem_inf.1 hg).2
  set f : UnitarySimilitudeGroupType B C ⧸ KI → ℤ := fun δ => EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c o.1 o.2 δ.out with hf
  by_cases hfin : (Function.support f).Finite
  · obtain ⟨L, sL, hLK, hS⟩ := lvl_fin b.K' b.smK' (hfin.toFinset.image Quotient.out) b.K' b.smK'
    obtain ⟨q', hq'⟩ := ptGal_ex sL hk q
    have e0 : b.ptI q' = (twBase b g hg).pt (b.ptI q) :=
      integralPoint_eq_galoisTwist hLv hIK b g hg q q' (lvl_down sL b.smK' hLK _ q q' hq')
    rw [← e0, hU.1, hU.1]
    have hfs : (Function.support fun δ : UnitarySimilitudeGroupType B C ⧸ KI => f δ • Finsupp.single (b.ptI (T.act q δ.out)) (1 : ℤ)).Finite := by
      rw [support_smul_single_one]; exact hfin
    have hm := (Finsupp.mapDomain.addMonoidHom (twBase b g hg).pt : (b.X.Pt →₀ ℤ) →+ (b.X.Pt →₀ ℤ)).map_finsum hfs
    simp only [Finsupp.mapDomain.addMonoidHom_apply] at hm
    rw [hm]
    apply finsum_congr
    intro δ
    by_cases h0 : f δ = 0
    · simp only [hf] at h0 ⊢
      simp [h0]
    · rw [Finsupp.mapDomain_smul, Finsupp.mapDomain_single]
      congr 2
      apply integralPoint_eq_galoisTwist hLv hIK b g hg
      apply lvl_act sL b.smK' δ.out (hS _ (Finset.mem_image.2 ⟨δ, hfin.mem_toFinset.2 h0, rfl⟩)) _ q q' hq'
  · have h1 := finsum_of_infinite_support (show (Function.support fun δ : UnitarySimilitudeGroupType B C ⧸ KI =>
      f δ • Finsupp.single (b.ptI (T.act q δ.out)) (1 : ℤ)).Infinite by rw [support_smul_single_one]; exact hfin)
    obtain ⟨q', hq'⟩ := ptGal_ex b.smK' hk q
    rw [← integralPoint_eq_galoisTwist hLv hIK b g hg q q' hq', hU.1, hU.1, h1, Finsupp.mapDomain_zero]
    exact finsum_of_infinite_support (by rw [support_smul_single_one]; exact hfin)
end DecompositionGroupAction
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical Pointwise
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
namespace DecompositionGroupAction
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}
theorem f_npow (f : Qb → ℝ) (hmul : ∀ a b, a ≠ 0 → b ≠ 0 → f (a * b) = f a + f b) (z : Qb) (hz : z ≠ 0) :
    ∀ n : ℕ, f (z ^ n) = n * f z
  | 0 => by
    have h := hmul 1 1 one_ne_zero one_ne_zero
    simp only [mul_one] at h
    simp; linarith
  | n + 1 => by
    rw [pow_succ, hmul _ _ (pow_ne_zero _ hz) hz, f_npow f hmul z hz n]; push_cast; ring
theorem nu_not_lt (f f' : Qb → ℝ) (hmul : ∀ a b, a ≠ 0 → b ≠ 0 → f (a * b) = f a + f b)
    (hmul' : ∀ a b, a ≠ 0 → b ≠ 0 → f' (a * b) = f' a + f' b) (hpos : ∀ a, a ≠ 0 → 0 ≤ f' a → 0 ≤ f a)
    (c : ℤ → Qb) (hc0 : ∀ m, c m ≠ 0) (hc : ∀ m, f (c m) = m) (hc' : ∀ m, f' (c m) = m) (z : Qb) (hz : z ≠ 0) :
    ¬ f z < f' z := by
  intro hlt
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn hlt
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hq : (q : ℝ) * q.den = q.num := by
    rw [Rat.cast_def]; field_simp
  have hu : z ^ q.den * c (-q.num) ≠ 0 := mul_ne_zero (pow_ne_zero _ hz) (hc0 _)
  have e' : f' (z ^ q.den * c (-q.num)) = q.den * f' z - q.num := by
    rw [hmul' _ _ (pow_ne_zero _ hz) (hc0 _), f_npow f' hmul' z hz, hc']; push_cast; ring
  have e : f (z ^ q.den * c (-q.num)) = q.den * f z - q.num := by
    rw [hmul _ _ (pow_ne_zero _ hz) (hc0 _), f_npow f hmul z hz, hc]; push_cast; ring
  have h3 : 0 ≤ f' (z ^ q.den * c (-q.num)) := by
    rw [e']; nlinarith
  have h4 := hpos _ hu h3
  rw [e] at h4
  nlinarith
theorem range_gal (v : Over k w) {g : G} (hd : g ∈ Dec v.P) (a : Qb) :
    (g : Qb →+* Qb) a ∈ (ClosureValuationRing.toQ v.P).range ↔ a ∈ (ClosureValuationRing.toQ v.P).range := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨galoisLocalRingHom v.P (inv_mem hd) b, ?_⟩
    rw [toQ_galoisLocalRingHom, hb]
    exact RingHom.congr_fun (inv_comp_eq_ringHom_id g) a
  · rintro ⟨b, rfl⟩
    exact ⟨galoisLocalRingHom v.P hd b, toQ_galoisLocalRingHom v.P hd b⟩
theorem nuGal (D : TorsionValuationDeterminantData M) (v : Over k w) {g : G} (hg : g ∈ loc k v.P) (z : Qb) (hz : z ≠ 0) :
    D.ν v ((g : Qb →+* Qb) z) = D.ν v z := by
  obtain ⟨π, hπ⟩ := IntegralBaseValuation.exists_uniformiser_at_place k w
  have hπ0 : π ≠ 0 := by
    rintro rfl; rw [map_zero, map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have hd : g ∈ Dec v.P := (Subgroup.mem_inf.1 hg).1
  have hk : g ∈ Gal k := (Subgroup.mem_inf.1 hg).2
  have hvc : ∀ m : ℤ, Valued.v (algebraMap k (Ew k w) (π ^ m)) = WithZero.exp (-m) := by
    intro m; rw [map_zpow₀, map_zpow₀, hπ, ← WithZero.exp_zsmul]; congr 1; simp
  let c : ℤ → Qb := fun m => ((π ^ m : k) : Qb)
  have hc0 : ∀ m, c m ≠ 0 := fun m => by simp only [c, ne_eq, ZeroMemClass.coe_eq_zero]; exact zpow_ne_zero _ hπ0
  have hcn : ∀ m, D.ν v (c m) = m := fun m => D.ν_w v (π ^ m) m (hvc m)
  have hcg : ∀ m, (g : Qb →+* Qb) (c m) = c m := fun m => RingHom.congr_fun (fix_k hk) (π ^ m)
  have hgz : ∀ a : Qb, a ≠ 0 → (g : Qb →+* Qb) a ≠ 0 := fun a ha => (map_ne_zero _).2 ha
  have hm1 : ∀ a b, a ≠ 0 → b ≠ 0 → D.ν v ((g : Qb →+* Qb) (a * b)) =
      D.ν v ((g : Qb →+* Qb) a) + D.ν v ((g : Qb →+* Qb) b) := fun a b ha hb => by
    rw [map_mul]; exact D.ν_mul v _ _ (hgz a ha) (hgz b hb)
  have hp : ∀ a, a ≠ 0 → (0 ≤ D.ν v ((g : Qb →+* Qb) a) ↔ 0 ≤ D.ν v a) := fun a ha => by
    rw [D.ν_int v _ (hgz a ha), D.ν_int v _ ha]; exact range_gal v hd a
  refine le_antisymm (not_lt.1 ?_) (not_lt.1 ?_)
  · exact nu_not_lt (D.ν v) (fun a => D.ν v ((g : Qb →+* Qb) a)) (D.ν_mul v) hm1 (fun a ha h => (hp a ha).1 h) c hc0 hcn
      (fun m => by rw [hcg, hcn]) z hz
  · exact nu_not_lt (fun a => D.ν v ((g : Qb →+* Qb) a)) (D.ν v) hm1 (D.ν_mul v) (fun a ha h => (hp a ha).2 h) c hc0 (fun m => by rw [hcg, hcn])
      hcn z hz
end DecompositionGroupAction
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical Pointwise
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
namespace DecompositionGroupAction
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}
theorem top_pre {X Y Z : SmallScheme₃} (a : X ⟶ Y) (x : Y ⟶ Z) {U : Z.Opens} (h : ⊤ ≤ x ⁻¹ᵁ U) : ⊤ ≤ (a ≫ x) ⁻¹ᵁ U :=
  fun _ _ => h trivial
theorem evQ_spm_comp_eq_conj {Y : SmallScheme₃} (σ : Qb →+* Qb) (x : Sp Qb ⟶ Y) {U : Y.Opens} (h : ⊤ ≤ x ⁻¹ᵁ U)
    (h' : ⊤ ≤ (spectrumMap₂ σ ≫ x) ⁻¹ᵁ U) (s : Γ(Y, U)) : evQ (spectrumMap₂ σ ≫ x) h' s = σ (evQ x h s) := by
  unfold evQ
  rw [← Scheme.Hom.appLE_comp_appLE (spectrumMap₂ σ) x U ⊤ ⊤ h (fun t _ => trivial)]
  have e1 : (spectrumMap₂ σ).appLE ⊤ ⊤ (fun t _ => trivial) = (spectrumMap₂ σ).appTop := by
    simp only [Scheme.Hom.appLE]
    rw [show (homOfLE (fun t _ => trivial) : (⊤ : (Sp Qb).Opens) ⟶ (spectrumMap₂ σ) ⁻¹ᵁ ⊤) = 𝟙 _ from Subsingleton.elim _ _]
    erw [(Sp Qb).presheaf.map_id, Category.comp_id]
  have e2 := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom σ)
  rw [CommRingCat.comp_apply, e1, ← CommRingCat.comp_apply, e2]
  rfl
theorem redChart (v : Over k w) {g : G} (hg : g ∈ loc k v.P) (p p' : T.Pt)
    (hp : (T.pt K p').1 = spectrumMap₂ ((g⁻¹ : G) : Qb →+* Qb) ≫ (T.pt K p).1) (U : M.X.Opens)
    (h : ⊤ ≤ (M.red v p).1 ⁻¹ᵁ U) : ⊤ ≤ (M.red v p').1 ⁻¹ᵁ U := by
  have hd : g⁻¹ ∈ Dec v.P := inv_mem (Subgroup.mem_inf.1 hg).1
  have hk : g⁻¹ ∈ Gal k := inv_mem (Subgroup.mem_inf.1 hg).2
  let e := galoisLocalRingEquiv v.P hd
  have hx : ∀ q : T.Pt, ((T.pt K q).1 ≫ M.j) ≫ M.f = spectrumMap₂ (LocalizedIntegers.toQ w) := fun q => by
    rw [Category.assoc, M.pb.w, ← Category.assoc, (T.pt K q).2]
    simp only [spectrumMap₂, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
  obtain ⟨y, hy1, hy2⟩ := M.red_spec v p ⟨_, hx p⟩ rfl
  have : IsLocalHom e.toRingHom := ⟨fun a ha => (isUnit_map_iff e a).1 ha⟩
  let eb := IsLocalRing.ResidueField.map e.toRingHom
  have hres : (IsLocalRing.residue (ClosureValuationRing v.P)).comp e.toRingHom = eb.comp (IsLocalRing.residue _) := by
    ext a; simp [eb, IsLocalRing.ResidueField.map_residue]
  have hQ : (ClosureValuationRing.toQ v.P).comp e.toRingHom = ((g⁻¹ : G) : Qb →+* Qb).comp (ClosureValuationRing.toQ v.P) := by
    ext a; exact toQ_galoisLocalRingHom v.P hd a
  have hO : e.toRingHom.comp v.toO = v.toO := galoisLocalRingEquiv_comp_toO v hd hk
  have hz : (spectrumMap₂ eb ≫ (M.red v p).1) ≫ M.f = spectrumMap₂ v.toRes := by
    rw [Category.assoc, (M.red v p).2, specMap_comp₄, Over.toRes, ← RingHom.comp_assoc, ← hres, RingHom.comp_assoc, hO]
  have hr : M.red v p' = ⟨spectrumMap₂ eb ≫ (M.red v p).1, hz⟩ := by
    refine ShimuraTowerCohomology.red_unique v M.sp.2 (M.red_spec v p' ⟨_, hx p'⟩ rfl)
      ⟨⟨spectrumMap₂ e.toRingHom ≫ y.1, by rw [Category.assoc, y.2, specMap_comp₄, hO]⟩, ?_, ?_⟩
    · show spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ spectrumMap₂ e.toRingHom ≫ y.1 = (T.pt K p').1 ≫ M.j
      rw [← Category.assoc, specMap_comp₄, hQ, ← specMap_comp₄, Category.assoc, hy1, hp, Category.assoc]
    · show spectrumMap₂ (IsLocalRing.residue (ClosureValuationRing v.P)) ≫ spectrumMap₂ e.toRingHom ≫ y.1 = spectrumMap₂ eb ≫ (M.red v p).1
      rw [← Category.assoc, specMap_comp₄, hres, ← specMap_comp₄, Category.assoc, hy2]
  rw [hr]
  exact top_pre _ _ h
end DecompositionGroupAction
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical Pointwise
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}
namespace DecompositionGroupAction
theorem evalAtPoint_congr {Y : SmallScheme₃} {x x' : Sp Qb ⟶ Y} (e : x = x') {U : Y.Opens} (hx : ⊤ ≤ x ⁻¹ᵁ U) (hx' : ⊤ ≤ x' ⁻¹ᵁ U)
    (s : Γ(Y, U)) : evQ x hx s = evQ x' hx' s := by subst e; rfl
theorem valGal (D : TorsionValuationDeterminantData M) {KI : Subgroup (UnitarySimilitudeGroupType B C)} (v : Over k w) (hs : IsStandardIwahoriSetup E₀ T K KI ψ) (g : G)
    (hg : g ∈ loc k v.P) : ∃ L₀ : Subgroup (UnitarySimilitudeGroupType B C), T.sm L₀ ∧ ∀ L, T.sm L → L ≤ L₀ → ∀ q q' : T.Pt,
      (T.pt L q').1 = spectrumMap₂ ((g⁻¹ : G) : Qb →+* Qb) ≫ (T.pt L q).1 →
      ∀ i, ∑ᶠ x ∈ TorsionFlagSubgroup k w N i, D.val v q' x = ∑ᶠ x ∈ TorsionFlagSubgroup k w N i, D.val v q x := by
  have hK : T.sm K := hs.1
  obtain ⟨L₀, hL₀, s₀, -⟩ := T.small_cofinal K KI hK hs.2.2.2.1.1.1
  obtain ⟨π, hπ⟩ := IntegralBaseValuation.exists_uniformiser_at_place k w
  refine ⟨L₀, s₀, fun L sL hL q q' hq i => ?_⟩
  have hLK : ∀ a ∈ L, a ∈ K := fun a ha => (Subgroup.mem_inf.1 (hL₀ (hL ha))).1
  have hLKI : ∀ a ∈ L, a ∈ KI := fun a ha => (Subgroup.mem_inf.1 (hL₀ (hL ha))).2
  obtain ⟨δ, hδ, hI, hKδ⟩ := IntegralBaseValuation.exists_diag_element_conj_mem hs _ hπ i
  rw [← IntegralBaseValuation.kerS_eq_Hf (ψ := ψ) (δ := δ) (j := i) (hϖ := hπ) (hδ := hδ)]
  have h1 : ∀ a ∈ L, (1 : UnitarySimilitudeGroupType B C)⁻¹ * a * 1 ∈ K := fun a ha => by simpa using hLK a ha
  have h2 : ∀ a ∈ L, δ⁻¹ * a * δ ∈ K := fun a ha => hKδ a (hLKI a ha)
  set σ := ((g⁻¹ : G) : Qb →+* Qb) with hσ
  have eK : ∀ (d : UnitarySimilitudeGroupType B C) (hd : ∀ a ∈ L, d⁻¹ * a * d ∈ K),
      (T.pt K (T.act q' d)).1 = spectrumMap₂ σ ≫ (T.pt K (T.act q d)).1 := by
    intro d hd; rw [← T.pt_t d L K sL hK hd, hq, Category.assoc, T.pt_t]
  have e0 : (T.pt K q').1 = spectrumMap₂ σ ≫ (T.pt K q).1 := by simpa [T.act_one] using eK 1 h1
  obtain ⟨a, ha⟩ := IntegralTowerCharts.chart D (M.red v q).1
  obtain ⟨a', ha'⟩ := IntegralTowerCharts.chart D (M.red v (T.act q δ)).1
  have hb := redChart v hg q q' e0 _ ha
  have hb' := redChart v hg _ _ (eK δ h2) _ ha'
  have e1 := D.θ_val v q δ a a' hI ha ha'
  have e2 := D.θ_val v q' δ a a' hI hb hb'
  obtain ⟨Θ, hΘ⟩ := D.θ_reg δ L sL hK h1 h2 a a'
  have gq : ⊤ ≤ (T.pt L q).1 ⁻¹ᵁ ((T.t 1 L K sL hK h1 ≫ M.j) ⁻¹ᵁ D.U a ⊓
      (T.t δ L K sL hK h2 ≫ M.j) ⁻¹ᵁ D.U a') := by
    have c1 := TorsionFlagValuationIntegrality.chart_gen D v q a ha
    have c2 := TorsionFlagValuationIntegrality.chart_gen D v _ a' ha'
    have t1 := T.pt_t 1 L K sL hK h1 q
    rw [T.act_one] at t1
    rw [← t1] at c1
    rw [← T.pt_t δ L K sL hK h2 q] at c2
    intro t _
    exact ⟨c1 trivial, c2 trivial⟩
  have gq' : ⊤ ≤ (T.pt L q').1 ⁻¹ᵁ ((T.t 1 L K sL hK h1 ≫ M.j) ⁻¹ᵁ D.U a ⊓
      (T.t δ L K sL hK h2 ≫ M.j) ⁻¹ᵁ D.U a') := by
    rw [hq]; exact top_pre _ _ gq
  have eθ : D.θ q' δ a a' = σ (D.θ q δ a a') := by
    rw [← hΘ q gq, ← hΘ q' gq', ← evQ_spm_comp_eq_conj σ _ gq (top_pre _ _ gq)]
    exact evalAtPoint_congr hq _ _ _
  have hne : D.θ q δ a a' ≠ 0 :=
    D.θ_ne q δ a a' (TorsionFlagValuationIntegrality.chart_gen D v q a ha) (TorsionFlagValuationIntegrality.chart_gen D v _ a' ha')
  rw [eθ, hσ, nuGal D v (inv_mem hg) _ hne, e1] at e2
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  exact (mul_left_cancel₀ hN e2).symm
variable [∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb] {Z : ITower M} {KI : Subgroup (UnitarySimilitudeGroupType B C)} {v : Over k w}
theorem twDeg (D : TorsionValuationDeterminantData M) (hs : IsStandardIwahoriSetup E₀ T K KI ψ) (b : IwahoriBase Z KI v) {ν : NearbyCycles.TraitValuation (ClosureValuationRing v.P)}
    (Δ : NearbyCycles.DegreeFunctions ν b.X (Fin (N - 1))) (hΔ : DegF D b Δ) (g : G) (hg : g ∈ loc k v.P) (j : Fin (N - 1))
    (y : b.X.Pt) : Δ.deg j ((twBase b g hg).pt y) = Δ.deg j y := by
  obtain ⟨q, rfl⟩ := b.ptI_surj y
  have hk : g ∈ Gal k := (Subgroup.mem_inf.1 hg).2
  have hIK : KI ≤ K := fun δ hδ => ((hs.2.2.1 δ).1 hδ).1
  obtain ⟨L₀, s₀, hL₀⟩ := valGal D v hs g hg
  obtain ⟨L, hL, sL, -⟩ := T.small_cofinal L₀ b.K' s₀ (T.small_isOpen_isCompact _ b.smK').1
  obtain ⟨q', hq'⟩ := ptGal_ex sL hk q
  rw [← integralPoint_eq_galoisTwist hs.2.2.2.1.1 hIK b g hg q q' (lvl_down sL b.smK' (hL.trans inf_le_right) _ q q' hq'), hΔ, hΔ]
  exact hL₀ L sL (hL.trans inf_le_left) q q' hq' _
end DecompositionGroupAction
open DecompositionGroupAction in
theorem twEx_holds₂ [∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb] (Z : ITower M) (KI : Subgroup (UnitarySimilitudeGroupType B C)) (v : Over k w)
    (c : UnitarySimilitudeGroupType B C) (D : TorsionValuationDeterminantData M) : TwEx Z KI v c D := by
  intro hs b ν Bd Δ U Cl Y mono strict comm card rounding₂ lim ext hU hΔ
  have hIK : KI ≤ K := fun δ hδ => ((hs.1.2.2.1 δ).1 hδ).1
  have hLv : IsOpenCompactConjugateInto K KI := hs.1.2.2.2.1.1
  exact ⟨fun g hg => twBase b g hg, fun g hg a => toQ_twBase_apply b g hg a, fun g hg => twBase_gal hLv hIK b g hg,
    fun g hg => ⟨fun j y => twDeg D hs.1 b Δ hΔ g hg j y, twEqv hLv hIK b c U hU g hg⟩,
    fun g hg hi => twBase_fr_zero_of_inertia b g hg hi⟩
end IwahoriModel.IwahoriLevelModel₂
end
end
