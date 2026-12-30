import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.CellRelation
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.WeightsUnderBaseChange
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.GenericFibre
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.DegreeIdentity
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.Rank
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.DoubleCosetSum
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.ModelsOverTrait
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RegularElements.CyclotomicCharacterOpenImage
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace IwahoriModel.FrobeniusReducedCount

theorem pt_ext {O K : Type} [CommRing O] [Field K] [Algebra O K] [hO : EtaleCohomologyTheory.Trait O K] {A : NearbyCycles.IntegralModel₂ O K}
    (hA : EtaleCohomologyTheory.IsProj A.f) {y₁ y₂ : A.Pt} (h : specMapOfRingHom₂ (algebraMap O K) ≫ y₁.1 = specMapOfRingHom₂ (algebraMap O K) ≫ y₂.1) :
    y₁ = y₂ := by
  have := hO.dom
  have := NearbyCycles.FibreFinitenessCriterion.dominant_gen (O := O) (K := K)
  have hsep : A.M.IsSeparated := by
    obtain ⟨n, i, hi, -⟩ := hA
    have : IsSeparated i := IsSeparated.of_isAffineHom i
    refine ⟨?_⟩
    rw [show terminal.from A.M = i ≫ terminal.from _ from terminal.hom_ext _ _]
    infer_instance
  exact Subtype.ext (ext_of_isDominant_of_isSeparated (terminal.from A.M) (terminal.hom_ext _ _) _ h)

theorem pt_ext_gen {O K : Type} [CommRing O] [Field K] [Algebra O K] [EtaleCohomologyTheory.Trait O K] {A : NearbyCycles.IntegralModel₂ O K}
    (hA : EtaleCohomologyTheory.IsProj A.f) {y₁ y₂ : A.Pt} (h : y₁.gen = y₂.gen) : y₁ = y₂ := by
  apply pt_ext hA
  have e : ∀ y : A.Pt, y.gen ≫ A.g = specMapOfRingHom₂ (algebraMap O K) ≫ y.1 := fun y => A.sq.lift_fst _ _ _
  rw [← e, ← e, h]
end IwahoriModel.FrobeniusReducedCount
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} {C : AdConj k} {I : Inf k B N} {T : Tower C I}

theorem FrobeniusReducedCount.fix_k {P : Ideal Zb} {g : G} (hg : g ∈ loc k P) :
    (g : Qb →+* Qb).comp (algebraMap k Qb) = algebraMap k Qb := by
  have h := hg.2
  ext x
  exact (mem_fixingSubgroup_iff _).1 h x x.2

theorem FrobeniusReducedCount.tw_pt {P : Ideal Zb} {g : G} (hg : g ∈ loc k P) {J : Subgroup (UnitarySimilitudeGroupType B C)} (hJ : T.sm J) (p : T.Pt) :
    ∃ p' : T.Pt, (T.pt J p').1 = spectrumMap₂ (g : Qb →+* Qb) ≫ (T.pt J p).1 := by
  obtain ⟨p', hp'⟩ := T.pt_surj J hJ ⟨spectrumMap₂ (g : Qb →+* Qb) ≫ (T.pt J p).1, by
    rw [Category.assoc, (T.pt J p).2, ← Spec.map_comp, ← CommRingCat.ofHom_comp, FrobeniusReducedCount.fix_k hg]⟩
  exact ⟨p', congrArg Subtype.val hp'⟩

variable {E₀ : Fld} [NeZero N] {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}
variable [∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb]
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure

theorem FrobeniusReducedCount.spm_toQ_comp_galois {v : Over k w} (σ : ClosureValuationRing v.P ≃+* ClosureValuationRing v.P) (g : G)
    (h : ∀ a, ClosureValuationRing.toQ v.P (σ a) = (g : Qb →+* Qb) (ClosureValuationRing.toQ v.P a)) :
    spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ spectrumMap₂ σ.symm.toRingHom = spectrumMap₂ ((g⁻¹ : G) : Qb →+* Qb) ≫ spectrumMap₂ (ClosureValuationRing.toQ v.P) := by
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext a
  have e := h (σ.symm a)
  rw [RingEquiv.apply_symm_apply] at e
  simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  rw [e]
  exact (AlgEquiv.symm_apply_apply g _).symm

theorem FrobeniusReducedCount.sep_of {R : Type} [CommRing R] {X : SmallScheme₃} {f : X ⟶ Sp R} (h : IsProj f) : X.IsSeparated := by
  obtain ⟨n, i, hi, -⟩ := h
  have : IsSeparated i := IsSeparated.of_isAffineHom i
  refine ⟨?_⟩
  rw [show terminal.from X = i ≫ terminal.from _ from terminal.hom_ext _ _]
  infer_instance

theorem FrobeniusReducedCount.lift_tw {X : SmallScheme₃} (f : X ⟶ Sp k) (a a' : Sp Qb ⟶ X) (ha : a ≫ f = 𝟙 _ ≫ spectrumMap₂ (algebraMap k Qb))
    (ha' : a' ≫ f = 𝟙 _ ≫ spectrumMap₂ (algebraMap k Qb)) (g : G) (hg : (g : Qb →+* Qb).comp (algebraMap k Qb) = algebraMap k Qb)
    (h : a' = spectrumMap₂ ((g⁻¹ : G) : Qb →+* Qb) ≫ a) :
    pullback.lift a' (𝟙 _) ha' = spectrumMap₂ ((g⁻¹ : G) : Qb →+* Qb) ≫ pullback.lift a (𝟙 _) ha ≫ galMap f (algebraMap k Qb) g := by
  rw [UnitarySimilitudeShimura.galMap, dif_pos hg]
  apply pullback.hom_ext
  · simp only [pullback.lift_fst, Category.assoc, Category.comp_id]
    exact h
  · simp only [pullback.lift_snd, Category.assoc, pullback.lift_snd_assoc, Category.id_comp]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have : ((g⁻¹ : G) : Qb →+* Qb).comp (g : Qb →+* Qb) = RingHom.id Qb := by
      ext x; simp
    rw [this, CommRingCat.ofHom_id, Spec.map_id]

theorem FrobeniusReducedCount.twistedPointTranslates_holds (Z : ITower M) (KI : Subgroup (UnitarySimilitudeGroupType B C)) (v : Over k w) (c : UnitarySimilitudeGroupType B C) : TwistedPointTranslates Z KI v c := by
  intro hs b ν Bd Δ U Cl Y mono strict comm card rounding₂ lim ext tw htw g hg p S
  have hKI : KI ≤ K := fun δ hδ => ((hs.1.2.2.1 δ).1 hδ).1
  have hLvI : IsOpenCompactConjugateInto K KI := hs.1.2.2.2.1.1
  have hoc := T.small_isOpen_isCompact b.K' b.smK'
  have hLv' : IsOpenCompactConjugateInto K b.K' := ⟨hoc.1, hoc.2, 1, fun a ha => by simpa using hKI (b.le ha)⟩
  have h31 : ∀ a ∈ b.K', (1 : UnitarySimilitudeGroupType B C)⁻¹ * a * 1 ∈ KI := fun a ha => by simpa using b.le ha
  have hU₀ : IsOpen ((S.inf (fun δ => b.K'.map (MulAut.conj δ).toMonoidHom) ⊓ b.K' : Subgroup (UnitarySimilitudeGroupType B C)) :
      Set (UnitarySimilitudeGroupType B C)) := by
    rw [Subgroup.coe_inf]
    refine IsOpen.inter ?_ hoc.1
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s _ ih =>
      rw [Finset.inf_insert, Subgroup.coe_inf]
      exact IsOpen.inter (T.small_isOpen_isCompact _ (T.sm_conj b.K' a b.smK')).1 ih
  obtain ⟨L, hLle, hLsm, -⟩ := T.small_cofinal b.K' _ b.smK' hU₀
  have hLδ : ∀ δ ∈ S, ∀ a ∈ L, δ⁻¹ * a * δ ∈ b.K' := by
    intro δ hδ a ha
    have h1 := (Finset.inf_le hδ : S.inf (fun δ => b.K'.map (MulAut.conj δ).toMonoidHom) ≤ _)
      (Subgroup.mem_inf.1 (hLle ha).2).1
    obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.1 h1
    simpa [MulAut.conj_apply, mul_assoc] using hy
  obtain ⟨p', hp'⟩ := FrobeniusReducedCount.tw_pt (inv_mem hg) hLsm p
  have hK' : ∀ δ (h₃ : ∀ a ∈ L, δ⁻¹ * a * δ ∈ b.K'), (T.pt b.K' (T.act p' δ)).1 =
      spectrumMap₂ ((g⁻¹ : G) : Qb →+* Qb) ≫ (T.pt b.K' (T.act p δ)).1 := by
    intro δ h₃
    rw [← T.pt_t δ L b.K' hLsm b.smK' h₃, ← T.pt_t δ L b.K' hLsm b.smK' h₃, hp', Category.assoc]
  have hri := FrobeniusReducedCount.spm_toQ_comp_galois (tw g hg).σ g (htw.1 g hg)
  refine ⟨p', ?_, fun δ hδ => ?_⟩
  · have e1 : ∀ q, spectrumMap₂ (algebraMap (ClosureValuationRing v.P) Qb) ≫ (b.ptI q).1 = (b.ptI q).gen ≫ b.X.g :=
      fun q => (b.X.sq.lift_fst _ _ _).symm
    have hgen : (b.ptI p').gen = spectrumMap₂ ((g⁻¹ : G) : Qb →+* Qb) ≫ (b.ptI p).gen ≫ (tw g hg).τG := by
      have h1 := hK' 1 (fun a ha => by simpa using (hLle ha).1)
      simp only [T.act_one] at h1
      rw [b.ptI_gen, b.ptI_gen, Category.assoc, ← htw.2.1 g hg, FrobeniusReducedCount.lift_tw (T.f b.K') _ _
        (by rw [(T.pt b.K' p).2, Category.id_comp]) (by rw [(T.pt b.K' p').2, Category.id_comp]) g (FrobeniusReducedCount.fix_k hg) h1]
      simp only [Category.assoc]
    apply FrobeniusReducedCount.pt_ext b.proj
    rw [e1 p', hgen]
    show spectrumMap₂ (algebraMap (ClosureValuationRing v.P) Qb) ≫ (spectrumMap₂ (tw g hg).σ.symm.toRingHom ≫ (b.ptI p).1 ≫ (tw g hg).τ) = _
    simp only [Category.assoc]
    rw [(tw g hg).w, reassoc_of% hri, ← reassoc_of% (e1 p)]
  · have hZ : (Z.pt KI v (T.act p' δ)).1 = spectrumMap₂ (tw g hg).σ.symm.toRingHom ≫ (Z.pt KI v (T.act p δ)).1 := by
      have : IsDominant (spectrumMap₂ (ClosureValuationRing.toQ v.P)) := NearbyCycles.FibreFinitenessCriterion.dominant_gen (O := ClosureValuationRing v.P) (K := Qb)
      have := FrobeniusReducedCount.sep_of (Z.proj KI hLvI)
      refine ext_of_isDominant_of_isSeparated (terminal.from _) (terminal.hom_ext _ _) (spectrumMap₂ (ClosureValuationRing.toQ v.P)) ?_
      have e2 : ∀ q, (Z.pt KI v q).1 = (Z.pt b.K' v q).1 ≫ Z.τ 1 b.K' KI hLv' hLvI h31 := fun q => by
        rw [Z.pt_τ, T.act_one]
      rw [e2, e2]
      rw [reassoc_of% (Z.pt_j b.K' b.smK' hLv' v (T.act p' δ)), hK' δ (hLδ δ hδ), reassoc_of% hri,
        reassoc_of% (Z.pt_j b.K' b.smK' hLv' v (T.act p δ))]
      simp only [Category.assoc]
    rw [hZ, ← Category.assoc, ← Category.assoc]
    congr 1
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 2
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura IntegralTowerCharts
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}

def FrobeniusReducedCount.HasLastUnitCoordAt (i : Fin N) (a : Fin N → Ew k w) : Prop := ∃ s : Ew k w, s ≠ 0 ∧
  (∀ l, Valued.v ((s • a) l) ≤ 1) ∧ (s • a) i = 1 ∧ ∀ l : Fin N, i < l → Valued.v ((s • a) l) < 1

theorem FrobeniusReducedCount.hasLastUnitCoordAt_iwahori_mulVec {g h : Matrix (Fin N) (Fin N) (Ew k w)} (hhg : h * g = 1) (gi : ∀ r s, Valued.v (g r s) ≤ 1)
    (gl : ∀ r s : Fin N, s < r → Valued.v (g r s) < 1) (hi : ∀ r s, Valued.v (h r s) ≤ 1)
    (hl : ∀ r s : Fin N, s < r → Valued.v (h r s) < 1) {i : Fin N} {a : Fin N → Ew k w} (ha : FrobeniusReducedCount.HasLastUnitCoordAt i a) :
    FrobeniusReducedCount.HasLastUnitCoordAt i (g *ᵥ a) := by
  obtain ⟨s, hs, hint, h1, hlt⟩ := ha
  set b := s • a with hb
  have hgb : s • (g *ᵥ a) = g *ᵥ b := by rw [hb, Matrix.mulVec_smul]
  have hgint : ∀ l, Valued.v ((g *ᵥ b) l) ≤ 1 := by
    intro l
    simp only [Matrix.mulVec, dotProduct]
    refine Valuation.map_sum_le _ fun m _ => ?_
    rw [map_mul]; exact mul_le_one' (gi l m) (hint m)
  have hgl : ∀ l : Fin N, i < l → Valued.v ((g *ᵥ b) l) < 1 := by
    intro l hl'
    simp only [Matrix.mulVec, dotProduct]
    refine Valuation.map_sum_lt _ one_ne_zero fun m _ => ?_
    rw [map_mul]
    by_cases hm : i < m
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' (gi l m)) (hlt m hm)
    · exact lt_of_le_of_lt (mul_le_of_le_one_right' (hint m)) (gl l m (lt_of_le_of_lt (not_lt.1 hm) hl'))
  have hgi : Valued.v ((g *ᵥ b) i) = 1 := by
    refine le_antisymm (hgint i) (not_lt.1 fun hlt1 => ?_)
    have e : h *ᵥ (g *ᵥ b) = b := by rw [Matrix.mulVec_mulVec, hhg, Matrix.one_mulVec]
    have hbi : Valued.v (b i) < 1 := by
      rw [← e]
      simp only [Matrix.mulVec, dotProduct]
      refine Valuation.map_sum_lt _ one_ne_zero fun m _ => ?_
      rw [map_mul]
      rcases lt_trichotomy m i with hm | hm | hm
      · exact lt_of_le_of_lt (mul_le_of_le_one_right' (hgint m)) (hl i m hm)
      · subst hm; exact lt_of_le_of_lt (mul_le_of_le_one_left' (hi _ _)) hlt1
      · exact lt_of_le_of_lt (mul_le_of_le_one_left' (hi i m)) (hgl m hm)
    rw [h1, map_one] at hbi
    exact lt_irrefl _ hbi
  set t := (g *ᵥ b) i with ht
  have ht0 : t ≠ 0 := fun h0 => by rw [h0, map_zero] at hgi; exact zero_ne_one hgi
  have hvt : Valued.v t⁻¹ = 1 := by rw [map_inv₀, hgi, inv_one]
  have e2 : (t⁻¹ * s) • (g *ᵥ a) = t⁻¹ • (g *ᵥ b) := by rw [mul_smul, hgb]
  refine ⟨t⁻¹ * s, mul_ne_zero (inv_ne_zero ht0) hs, fun l => ?_, ?_, fun l hl' => ?_⟩
  · rw [e2, Pi.smul_apply, smul_eq_mul, map_mul, hvt, one_mul]; exact hgint l
  · rw [e2, Pi.smul_apply, smul_eq_mul, ← ht, inv_mul_cancel₀ ht0]
  · rw [e2, Pi.smul_apply, smul_eq_mul, map_mul, hvt, one_mul]; exact hgl l hl'

theorem FrobeniusReducedCount.hasLastUnitCoordAt_mulVec_of_iwahori {KI : Subgroup (UnitarySimilitudeGroupType B C)} (hK : GoodAt E₀ K ψ) (hI : IsIwahoriSubgroup K KI ψ) {x : UnitarySimilitudeGroupType B C} (hx : x ∈ KI)
    {i : Fin N} {a : Fin N → Ew k w} (ha : FrobeniusReducedCount.HasLastUnitCoordAt i a) : FrobeniusReducedCount.HasLastUnitCoordAt i (cw ψ x *ᵥ a) := by
  have hx' := (hI x).1 hx
  have hxi := (hI x⁻¹).1 (KI.inv_mem hx)
  have e : cw ψ x⁻¹ * cw ψ x = 1 := by have := cw_mul_cw_inv (ψ := ψ) x⁻¹; rwa [inv_inv] at this
  exact FrobeniusReducedCount.hasLastUnitCoordAt_iwahori_mulVec e (hK.1 x hx'.1) hx'.2 (hK.1 _ hxi.1) hxi.2 ha

theorem FrobeniusReducedCount.hasLastUnitCoordAt_coset_iff {KI : Subgroup (UnitarySimilitudeGroupType B C)} (hK : GoodAt E₀ K ψ) (hI : IsIwahoriSubgroup K KI ψ) {x : UnitarySimilitudeGroupType B C} (hx : x ∈ KI)
    (δ : UnitarySimilitudeGroupType B C) (i : Fin N) (u : Fin N → Ew k w) :
    FrobeniusReducedCount.HasLastUnitCoordAt i (cw ψ (δ * x)⁻¹ *ᵥ u) ↔ FrobeniusReducedCount.HasLastUnitCoordAt i (cw ψ δ⁻¹ *ᵥ u) := by
  have hm : cw ψ (x⁻¹ * δ⁻¹) = cw ψ x⁻¹ * cw ψ δ⁻¹ := by
    show (cwG ψ (x⁻¹ * δ⁻¹)).val = (cwG ψ x⁻¹).val * (cwG ψ δ⁻¹).val
    rw [map_mul, Units.val_mul]
  rw [_root_.mul_inv_rev, hm, ← Matrix.mulVec_mulVec]
  constructor
  · intro h
    have h2 := FrobeniusReducedCount.hasLastUnitCoordAt_mulVec_of_iwahori hK hI hx h
    rwa [Matrix.mulVec_mulVec, cw_mul_cw_inv, Matrix.one_mulVec] at h2
  · exact FrobeniusReducedCount.hasLastUnitCoordAt_mulVec_of_iwahori hK hI (KI.inv_mem hx)

attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure
variable [∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb]

theorem FrobeniusReducedCount.mem_cell_iff_hasLastUnitCoordAt (hC : LocalComponentSurjective C ψ) {Z : ITower M} {KI : Subgroup (UnitarySimilitudeGroupType B C)} {v : Over k w} (b : IwahoriBase Z KI v)
    {ν : NearbyCycles.TraitValuation (ClosureValuationRing v.P)} {Δ : NearbyCycles.DegreeFunctions ν b.X (Fin (N - 1))} (D : TorsionValuationDeterminantData M) (hD : DegF D b Δ) {d : Fin (N - 1) → ℕ}
    {Y : b.X.M.Opens} (hL : Δ.Lim (N - 1) d Y) (p : T.Pt) (hp : (b.ptI p).red.pt ∈ (Y : Set b.X.M))
    {u : Fin N → Ew k w} (hW : M.W v p = Submodule.span (Ew k w) {u}) (hint : ∀ l, Valued.v (u l) ≤ 1) {i : Fin N}
    (hui : u i = 1) (hlt : ∀ l : Fin N, i < l → Valued.v (u l) < 1) (δ : UnitarySimilitudeGroupType B C) :
    (b.ptI (T.act p δ)).red.pt ∈ (Y : Set b.X.M) ↔ FrobeniusReducedCount.HasLastUnitCoordAt i (cw ψ δ⁻¹ *ᵥ u) := by
  constructor
  · intro hm
    have ha : cw ψ δ⁻¹ *ᵥ u ≠ 0 := by
      intro h0
      have h1 := congrArg (fun a => cw ψ δ *ᵥ a) h0
      simp only [Matrix.mulVec_mulVec, cw_mul_cw_inv δ, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      have h2 := congrFun h1 i
      rw [hui] at h2
      exact one_ne_zero h2
    obtain ⟨l₀, s, hs, h1, hIV, hlt'⟩ := FrobeniusReducedCount.pivot_norm ha
    have he := (FrobeniusReducedCount.tgt_cell_iff hC b D hD hL p hp hW hint hui hlt δ hs hIV h1 hlt').1 hm
    subst he
    exact ⟨s, hs, hIV, h1, hlt'⟩
  · rintro ⟨s, hs, hIV, h1, hlt'⟩
    exact (FrobeniusReducedCount.tgt_cell_iff hC b D hD hL p hp hW hint hui hlt δ hs hIV h1 hlt').2 rfl

section
variable (Z : ITower M) (KI : Subgroup (UnitarySimilitudeGroupType B C)) (v : Over k w) (c : UnitarySimilitudeGroupType B C) (D : TorsionValuationDeterminantData M)
def CellFrobeniusMatching₂ : Prop := IsStandardIwahoriCentralSetup E₀ T K KI ψ c → ReductionFrobeniusMatching E₀ M → EtOne → ∀ (b : IwahoriBase Z KI v) (ν : NearbyCycles.TraitValuation (ClosureValuationRing v.P)) Bd
  (Δ : NearbyCycles.DegreeFunctions ν b.X (Fin (N - 1))) U Cl Y mono strict comm card rounding₂ lim ext, ActsByHeckeFunctions b c U → DegF D b Δ → ∀ tw,
  IsCompatibleGaloisTwist b Bd Δ U Cl Y mono strict comm card rounding₂ lim ext tw → ∀ (g : G) hg, IsFrob k v.P g⁻¹ → ∀ d ∈ Cl,
  ∀ p : T.Pt, (b.ptI p).red.pt ∈ (Y d : Set b.X.M) → ∀ tq : b.X.SpecialFibrePoints₂ → b.X.SpecialFibrePoints₂,
  (∀ δ : UnitarySimilitudeGroupType B C, (tq (b.ptI (T.act p δ)).red).1 ≫ b.e =
    spectrumMap₂ (IsLocalRing.ResidueField.mapEquiv (tw g hg).σ.symm).toRingHom ≫ (b.ptI (T.act p δ)).red.1 ≫ b.e) →
  ∃ φ : UnitarySimilitudeGroupType B C ⧸ KI → UnitarySimilitudeGroupType B C ⧸ KI,
    (∀ δ : UnitarySimilitudeGroupType B C ⧸ KI, EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c ((FrobeniusReducedCount.cellIndex₂ d).succ, false).1 ((FrobeniusReducedCount.cellIndex₂ d).succ, false).2 δ.out ≠ 0 →
      (b.ptI (T.act p δ.out)).red.pt ∈ (Y d : Set b.X.M) →
      EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c ((FrobeniusReducedCount.cellIndex₂ d).castSucc, true).1 ((FrobeniusReducedCount.cellIndex₂ d).castSucc, true).2 (φ δ).out ≠ 0 ∧
      (b.ptI (T.act p (φ δ).out)).red.pt ∈ (Y d : Set b.X.M) ∧
      tq (b.ptI (T.act p δ.out)).red = (b.ptI (T.act p (φ δ).out)).red) ∧
    ∀ δ₀ : UnitarySimilitudeGroupType B C ⧸ KI, EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c ((FrobeniusReducedCount.cellIndex₂ d).castSucc, true).1 ((FrobeniusReducedCount.cellIndex₂ d).castSucc, true).2 δ₀.out ≠ 0 →
      (b.ptI (T.act p δ₀.out)).red.pt ∈ (Y d : Set b.X.M) →
      ({δ : UnitarySimilitudeGroupType B C ⧸ KI | EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c ((FrobeniusReducedCount.cellIndex₂ d).succ, false).1 ((FrobeniusReducedCount.cellIndex₂ d).succ, false).2 δ.out ≠ 0 ∧
        (b.ptI (T.act p δ.out)).red.pt ∈ (Y d : Set b.X.M) ∧ φ δ = δ₀}.ncard : ℤ) =
        (qw w : ℤ) ^ (N - 1 - (FrobeniusReducedCount.cellIndex₂ d : ℕ))

theorem FrobeniusReducedCount.twist_mem_cell_iff (b : IwahoriBase Z KI v) (ν : NearbyCycles.TraitValuation (ClosureValuationRing v.P)) Bd (Δ : NearbyCycles.DegreeFunctions ν b.X (Fin (N - 1))) U Cl Y mono strict
    comm card rounding₂ lim ext tw (htw : IsCompatibleGaloisTwist b Bd Δ U Cl Y mono strict comm card rounding₂ lim ext tw) (hs : IsStandardIwahoriCentralSetup E₀ T K KI ψ c)
    (g : G) hg (d : Fin (N - 1) → ℕ) (hd : d ∈ Cl) (p : T.Pt) (tq : b.X.SpecialFibrePoints₂ → b.X.SpecialFibrePoints₂)
    (htq : ∀ δ : UnitarySimilitudeGroupType B C, (tq (b.ptI (T.act p δ)).red).1 ≫ b.e =
      spectrumMap₂ (IsLocalRing.ResidueField.mapEquiv (tw g hg).σ.symm).toRingHom ≫ (b.ptI (T.act p δ)).red.1 ≫ b.e)
    (δ : UnitarySimilitudeGroupType B C) : (tq (b.ptI (T.act p δ)).red).pt ∈ (Y d : Set b.X.M) ↔
      (b.ptI (T.act p δ)).red.pt ∈ (Y d : Set b.X.M) := by
  have hred : ∀ q : T.Pt, (b.ptI q).red.1 ≫ b.e = spectrumMap₂ (IsLocalRing.residue _) ≫ (Z.pt KI v q).1 := fun q => by
    simp only [NearbyCycles.IntegralModel₂.Pt.red, Category.assoc, b.ptI_e]
  have hext : ∀ x x' : b.X.SpecialFibrePoints₂, x.1 ≫ b.e = x'.1 ≫ b.e → x = x' := fun x x' h =>
    Subtype.ext (b.e_isPullback.hom_ext h (by rw [x.2, x'.2]))
  obtain ⟨p₁, hp₁, h2⟩ := FrobeniusReducedCount.twistedPointTranslates_holds Z KI v c hs b ν Bd Δ U Cl Y mono strict comm card rounding₂ lim ext tw htw g hg
    (T.act p δ) {1}
  have h2' := h2 1 (Finset.mem_singleton_self _)
  rw [T.act_one, T.act_one] at h2'
  have he : tq (b.ptI (T.act p δ)).red = (b.ptI p₁).red := by
    apply hext
    rw [htq, hred, hred, h2']
  rw [he]
  refine ((lim d hd).mem _).trans ((forall_congr' fun j => ?_).trans ((lim d hd).mem _).symm)
  have h3 := (htw.2.2.1 g hg).1 j (b.ptI (T.act p δ))
  rw [← hp₁]
  exact ⟨fun h => h3.symm.trans h, fun h => h3.trans h⟩

theorem FrobeniusReducedCount.cellCosetCount_of (hM : CellFrobeniusMatching₂ Z KI v c D) : CellCosetCount Z KI v c D := by
  intro hs hX het b ν Bd Δ U Cl Y mono strict comm card rounding₂ lim ext hU hΔ tw htw g hg hf d hd p hy tq htq
  obtain ⟨φ, hφ, hn⟩ :=
    hM hs hX het b ν Bd Δ U Cl Y mono strict comm card rounding₂ lim ext hU hΔ tw htw g hg hf d hd p hy tq htq
  have htm := FrobeniusReducedCount.twist_mem_cell_iff Z KI v c b ν Bd Δ U Cl Y mono strict comm card rounding₂ lim ext tw htw hs g hg d hd p tq htq
  refine ⟨φ, fun δ h1 h2 => hφ δ h1 ((htm _).1 h2), fun δ₀ h1 h2 => ?_⟩
  rw [← hn δ₀ h1 h2]
  congr 3
  ext δ
  simp only [htm]

theorem FrobeniusReducedCount.cellTwistedTargetCount_of (hF : HeckeFunctionFiniteSupport (E₀ := E₀) (T := T) (K := K) (ψ := ψ) KI c) (hM : CellFrobeniusMatching₂ Z KI v c D) :
    CellTwistedTargetCount Z KI v c D :=
  FrobeniusReducedCount.cellTwistedTargetCount_of_finiteSupport Z KI v c D hF (FrobeniusReducedCount.cellCosetCount_of Z KI v c D hM)
end
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}
variable [∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb]

theorem FrobeniusReducedCount.exists_integralPoint_red_eq {Z : ITower M} {KI : Subgroup (UnitarySimilitudeGroupType B C)} {v : Over k w} (hLv : IsOpenCompactConjugateInto K KI) (b : IwahoriBase Z KI v)
    (x : b.X.SpecialFibrePoints₂) : ∃ y : b.X.Pt, y.red = x := by
  have hz : (x.1 ≫ b.e) ≫ Z.f KI = spectrumMap₂ v.toRes := by
    rw [Category.assoc, b.e_isPullback.w, ← Category.assoc, x.2]
    show Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
  obtain ⟨p, hp⟩ := Z.lift KI v hLv ⟨x.1 ≫ b.e, hz⟩
  refine ⟨b.ptI p, Subtype.ext (b.e_isPullback.hom_ext ?_ ?_)⟩
  · change (spectrumMap₂ (IsLocalRing.residue _) ≫ (b.ptI p).1) ≫ b.e = x.1 ≫ b.e
    rw [Category.assoc, b.ptI_e]; exact hp
  · change (spectrumMap₂ (IsLocalRing.residue _) ≫ (b.ptI p).1) ≫ b.X.f = x.1 ≫ b.X.f
    rw [Category.assoc, (b.ptI p).2, x.2, Category.comp_id]

section
variable (Z : ITower M) (KI : Subgroup (UnitarySimilitudeGroupType B C)) (v : Over k w) (c : UnitarySimilitudeGroupType B C) (D : TorsionValuationDeterminantData M)
def CellReducedCountInvarianceFrobenius : Prop := IsStandardIwahoriCentralSetup E₀ T K KI ψ c → ReductionFrobeniusMatching E₀ M → EtOne → ∀ (b : IwahoriBase Z KI v) (ν : NearbyCycles.TraitValuation (ClosureValuationRing v.P)) Bd
  (Δ : NearbyCycles.DegreeFunctions ν b.X (Fin (N - 1))) U Cl Y mono strict comm card rounding₂ lim ext, ActsByHeckeFunctions b c U → DegF D b Δ → ∀ tw,
  IsCompatibleGaloisTwist b Bd Δ U Cl Y mono strict comm card rounding₂ lim ext tw → ∀ (g : G) hg, IsFrob k v.P g⁻¹ → ∀ d ∈ Cl, ∃ i : Fin N,
    FrobeniusReducedCount.ReducedCountsCompatible (mkIwahoriSystem b Bd Δ U Cl Y mono strict comm card rounding₂ lim ext) (tw g hg) d (i.succ, false) (i.castSucc, true)
      ((qw w : ℤ) ^ (N - 1 - (i : ℕ)))

theorem frCnt_of (hc : CellReducedCountInvarianceFrobenius Z KI v c D) : FrCnt Z KI v c D := by
  intro s hX _ het b ν Bd Δ U Cl Y mono strict comm card rounding₂ lim ext hU hΔ tw htw g hg hf
  refine ⟨?_, fun d hd => ?_⟩
  · obtain ⟨p, r, hp, hm, hq⟩ := FrobeniusReducedCount.exists_prime_pow_eq_residueCard v
    refine ⟨p, r, ⟨hp, hm, fun a => ?_⟩, hq⟩
    rw [hq]
    exact FrobeniusReducedCount.frob_cong v (tw g hg).σ g hg hf (htw.1 g hg) a
  · obtain ⟨i, W₁, W₂, R⟩ := hc s hX het b ν Bd Δ U Cl Y mono strict comm card rounding₂ lim ext hU hΔ tw htw g hg hf d hd
    refine ⟨i, FrobeniusReducedCount.cell_relation_of_reduced_counts (mkIwahoriSystem b Bd Δ U Cl Y mono strict comm card rounding₂ lim ext) (tw g hg) d (i.succ, false) (i.castSucc, true) _ (fun x _ => FrobeniusReducedCount.exists_integralPoint_red_eq s.1.2.2.2.1.1 b x) (fun y hy => ?_) W₁ W₂ R⟩
    have hm := (lim d hd).mem
    exact (hm _).2 fun j => ((htw.2.2.1 g hg).1 j y).trans ((hm y).1 hy j)
theorem cellReducedCountInvarianceFrobenius_of (hR : CellReducedFrobeniusCount Z KI v c D) : CellReducedCountInvarianceFrobenius Z KI v c D := by
  intro hs hX het b ν Bd Δ U Cl Y mono strict comm card rounding₂ lim ext hU hΔ tw htw g hg hf d hd
  have hKI : KI ≤ K := fun δ hδ => ((hs.1.2.2.1 δ).1 hδ).1
  refine ⟨FrobeniusReducedCount.cellIndex₂ d, fun y y₂ he _ => FrobeniusReducedCount.wd_all hs.1.1 hs.1.2.2.2.1 hKI b c U hU _ _ y y₂ he,
    fun y y₂ he _ => FrobeniusReducedCount.wd_all hs.1.1 hs.1.2.2.2.1 hKI b c U hU _ _ y y₂ he, fun y hy => ?_⟩
  exact hR hs hX het b ν Bd Δ U Cl Y mono strict comm card rounding₂ lim ext hU hΔ tw htw g hg hf d hd y hy

theorem frCnt_of_R (hR : CellReducedFrobeniusCount Z KI v c D) : FrCnt Z KI v c D :=
  frCnt_of Z KI v c D (cellReducedCountInvarianceFrobenius_of Z KI v c D hR)
theorem frobeniusCount_of_translates_of_heckeSum (h1 : TwistedPointTranslates Z KI v c) (h2 : CellFrobeniusTwistedHeckeSum Z KI v c D) : FrCnt Z KI v c D :=
  frCnt_of_R Z KI v c D (cellReducedFrobeniusCount_of Z KI v c D h1 h2)
theorem frCnt_of_R2 (h2 : CellFrobeniusTwistedHeckeSum Z KI v c D) : FrCnt Z KI v c D :=
  frobeniusCount_of_translates_of_heckeSum Z KI v c D (FrobeniusReducedCount.twistedPointTranslates_holds Z KI v c) h2
end
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
open IwahoriModel (Rank)
noncomputable section
variable [Rank]
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}
variable [∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb]
section
variable (Z : ITower M) (KI : Subgroup (UnitarySimilitudeGroupType B C)) (v : Over k w) (c : UnitarySimilitudeGroupType B C) (D : TorsionValuationDeterminantData M)
theorem frobeniusCount_of_cellFrobeniusMatching (hM : CellFrobeniusMatching₂ Z KI v c D) : FrCnt Z KI v c D :=
  frCnt_of_R2 Z KI v c D (FrobeniusReducedCount.cellTwistedHeckeSum_of_targetCount Z KI v c D (FrobeniusReducedCount.cellTwistedTargetCount_of Z KI v c D (FrobeniusReducedCount.ufFin KI c) hM))
end
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry EtaleCohomologyTheory NearbyCycles
noncomputable section
variable [Rank]
namespace IwahoriModel.DegreeCellExistence
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem restrictionHom_injective_of_le_of_ge {X : SmallScheme₂} {A B : X.Opens} (h : A ≤ B) (h' : B ≤ A) : Function.Injective (restrictionHom h) := by
  intro p q hpq
  have e := congrArg (restrictionHom h') hpq
  rw [restrictionHom_restrictionHom, restrictionHom_restrictionHom] at e
  have hid : ∀ r : Γ(X, B), restrictionHom (h'.trans h) r = r := by
    intro r
    simp only [restrictionHom]
    rw [show (homOfLE (h'.trans h)).op = 𝟙 (Opposite.op B) from Subsingleton.elim _ _, CategoryTheory.Functor.map_id]
    rfl
  rwa [hid, hid] at e

theorem reg_aff (A : IntegralModel₂ O K) (n : ℕ) {V U' : A.M.Opens} (hle : U' ≤ V) (hU' : IsAffineOpen U')
    (hV : SmoothOfRelativeDimension n (V.ι ≫ A.f)) (t : O) (ht : t ≠ 0) (s : Γ(A.M, U'))
    (h : A.cst U' t * s = 0) : s = 0 := by
  have := Trait.dom (O := O) (K := K)
  have : SmoothOfRelativeDimension n (U'.ι ≫ A.f) := smoothOfRelativeDimension_of_le A.f n hle hV
  have : Smooth (U'.ι ≫ A.f) := SmoothOfRelativeDimension.smooth n _
  have : IsAffine U'.toScheme := hU'
  have e : (⊤ : U'.toScheme.Opens) ≤ (U'.ι ≫ A.f) ⁻¹ᵁ ⊤ := by simp
  have hfl := HasRingHomProperty.appLE (P := @Flat) (U'.ι ≫ A.f) inferInstance
    ⟨⊤, isAffineOpen_top _⟩ ⟨⊤, isAffineOpen_top _⟩ e
  let g := ((U'.ι ≫ A.f).appLE ⊤ ⊤ e).hom
  let _ := g.toAlgebra
  have : Module.Flat Γ(Sp O, ⊤) Γ(U'.toScheme, ⊤) := hfl
  let tt : Γ(Sp O, ⊤) := (Scheme.ΓSpecIso (.of O)).inv t
  have hreg : IsRegular tt := by
    have hinj : ∀ a b : Γ(Sp O, ⊤), tt * a = tt * b → a = b := by
      intro a b hab
      have e1 := congrArg (Scheme.ΓSpecIso (.of O)).hom.hom hab
      simp only [map_mul, tt] at e1
      have e2 : (Scheme.ΓSpecIso (.of O)).hom.hom ((Scheme.ΓSpecIso (.of O)).inv.hom t) = t := by
        rw [← CommRingCat.comp_apply, Iso.inv_hom_id]; rfl
      rw [e2] at e1
      have e3 := mul_left_cancel₀ ht e1
      have e4 := congrArg (Scheme.ΓSpecIso (.of O)).inv.hom e3
      rwa [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Iso.hom_inv_id] at e4
    exact ⟨fun a b hab => hinj a b hab, fun a b hab => hinj a b (by rw [mul_comm, mul_comm tt b]; exact hab)⟩
  have hsm := Module.Flat.isSMulRegular_of_isRegular (M := Γ(U'.toScheme, ⊤)) hreg
  have e2 : (U'.ι ⁻¹ᵁ U') ≥ ⊤ := by simp
  let ψ := (U'.ι.appLE U' ⊤ e2).hom
  have hcomp : ψ (A.cst U' t) = g tt := by
    have : A.f.appLE ⊤ U' le_top ≫ U'.ι.appLE U' ⊤ e2 = (U'.ι ≫ A.f).appLE ⊤ ⊤ e :=
      Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _
    simp only [IntegralModel₂.cst, ψ, g, tt]
    rw [← CommRingCat.comp_apply, this]
  have hψ : ψ (A.cst U' t) * ψ s = 0 := by rw [← map_mul, h, map_zero]
  rw [hcomp] at hψ
  have hψ' : tt • ψ s = 0 := by rw [Algebra.smul_def]; exact hψ
  have hs0 : ψ s = 0 := hsm (show tt • ψ s = tt • 0 by rw [hψ', smul_zero])
  have hinj : Function.Injective ψ := by
    have hI : U'.ι ''ᵁ ⊤ ≤ U' := by simp
    have hI' : U' ≤ U'.ι ''ᵁ ⊤ := by simp
    have : ψ = restrictionHom hI := by
      simp only [ψ, Scheme.Opens.ι_appLE]
      rfl
    rw [this]; exact restrictionHom_injective_of_le_of_ge hI hI'
  exact hinj (by rw [hs0, map_zero])

theorem reg_cst (A : IntegralModel₂ O K) (n : ℕ) {V W : A.M.Opens} (hW : W ≤ V)
    (hV : SmoothOfRelativeDimension n (V.ι ≫ A.f)) (t : O) (ht : t ≠ 0) (s : Γ(A.M, W))
    (h : A.cst W t * s = 0) : s = 0 := by
  have hb : ∀ x : W, ∃ U' ∈ A.M.affineOpens, x.1 ∈ U' ∧ U' ≤ W := fun x =>
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp A.M.isBasis_affineOpens x.2
  choose F hFa hxF hFW using hb
  have hcov : W ≤ iSup F := fun y hy => TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hxF ⟨y, hy⟩⟩
  apply eq_fam F hFW hcov s 0
  intro i
  rw [map_zero]
  apply reg_aff A n ((hFW i).trans hW) (hFa i) hV t ht
  have e := congrArg (restrictionHom (hFW i)) h
  rwa [map_mul, map_zero, show restrictionHom (hFW i) (A.cst W t) = A.cst (F i) t from restrict_const₂ A (hFW i) t] at e

theorem cst_mul (A : IntegralModel₂ O K) (W : A.M.Opens) (a b : O) : A.cst W (a * b) = A.cst W a * A.cst W b := by
  simp only [IntegralModel₂.cst, map_mul]

theorem cst_assoc (A : IntegralModel₂ O K) (W : A.M.Opens) {a b : O} (h : Associated a b) : Associated (A.cst W a) (A.cst W b) := by
  obtain ⟨u, hu⟩ := h
  have hu' : IsUnit (A.cst W (u : O)) := by
    refine ⟨⟨A.cst W (u : O), A.cst W ((u⁻¹ : Oˣ) : O), ?_, ?_⟩, rfl⟩
    · rw [← cst_mul, Units.mul_inv]; simp only [IntegralModel₂.cst, map_one]
    · rw [← cst_mul, Units.inv_mul]; simp only [IntegralModel₂.cst, map_one]
  exact ⟨hu'.unit, by rw [IsUnit.unit_spec, ← cst_mul, hu]⟩

theorem assoc_of_v [IsDomain O] (ν : TraitValuation O) {a b : O} (ha : a ≠ 0) (hb : b ≠ 0) (h : ν.v a = ν.v b) : Associated a b := by
  exact associated_of_dvd_dvd ((ν.dvd a b ha hb).mpr h.le) ((ν.dvd b a hb ha).mpr h.ge)

theorem exists_cell_of_smooth_open (A : IntegralModel₂ O K) {ν : TraitValuation O} {J : Type} [Fintype J] (Δ : DegreeFunctions ν A J) (n : ℕ) (d : J → ℕ)
    (V₀ : A.M.Opens) (sm0 : SmoothOfRelativeDimension n (V₀.ι ≫ A.f))
    (mem0 : ∀ y : A.Pt, (∀ j, Δ.deg j y = d j) → y.red.pt ∈ V₀)
    (hloc : ∀ y : A.Pt, (∀ j, Δ.deg j y = d j) → ∀ a j (t : O) (hU : y.red.pt ∈ Δ.U a),
      Associated (y.ev (top_of_red A y _ hU) (Δ.δ a j)) t → ∃ W : A.M.Opens, ∃ h : W ≤ Δ.U a ⊓ V₀, y.red.pt ∈ W ∧
        Associated (rsF (h.trans inf_le_left) (Δ.δ a j)) (A.cst W t)) :
    ∃ V : A.M.Opens, SmoothOfRelativeDimension n (V.ι ≫ A.f) ∧
      (∀ y : A.Pt, (∀ j, Δ.deg j y = d j) → y.red.pt ∈ V) ∧
      ∀ a j (t : O), t ≠ 0 → ν.v t = d j →
        Associated (rsF (inf_le_left : Δ.U a ⊓ V ≤ _) (Δ.δ a j)) (A.cst _ t) := by
  have := Trait.dom (O := O) (K := K)
  choose τ hτ0 hτv using fun j => ν.sur (d j) (Nat.cast_nonneg _)
  let G : J → A.M.Opens := fun j => sSup {W | W ≤ V₀ ∧ ∃ a, ∃ h : W ≤ Δ.U a,
    Associated (rsF h (Δ.δ a j)) (A.cst W (τ j))}
  let V := V₀ ⊓ Finset.univ.inf G
  have hmem : ∀ x, x ∈ Finset.univ.inf G ↔ ∀ j, x ∈ G j := by
    intro x
    rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_finset_inf]
    simp [Finset.inf_eq_iInf]
  have hV0 : V ≤ V₀ := inf_le_left
  refine ⟨V, smoothOfRelativeDimension_of_le A.f n hV0 sm0, ?_, ?_⟩
  · intro y hy
    refine ⟨mem0 y hy, (hmem _).mpr fun j => ?_⟩
    obtain ⟨a, ha⟩ := Δ.cov y.red.pt
    obtain ⟨t₀, ht₀, hdv⟩ := Δ.dv a j
    have hU := top_of_red A y _ ha
    have hne : y.ev hU (Δ.δ a j) ≠ 0 := by
      obtain ⟨g, hg⟩ := hdv
      intro h0
      have e := congrArg (y.ev hU) hg
      rw [ev_mul, ev_cst, h0, zero_mul] at e
      exact ht₀ e
    have hass : Associated (y.ev hU (Δ.δ a j)) (τ j) := by
      apply assoc_of_v ν hne (hτ0 j)
      rw [← Δ.deg_eq a j y hU, hy j, hτv j]; push_cast; rfl
    obtain ⟨W, h, hx, hA⟩ := hloc y hy a j (τ j) ha hass
    exact TopologicalSpace.Opens.mem_sSup.mpr ⟨W, ⟨h.trans inf_le_right, a, h.trans inf_le_left, hA⟩, hx⟩
  · intro a j t ht hv
    have htj : Associated (τ j) t := assoc_of_v ν (hτ0 j) ht (by rw [hτv j, hv]; push_cast; rfl)
    have key := assoc_loc (X := A.M) (U := Δ.U a) (W := Δ.U a ⊓ V) inf_le_left (Δ.δ a j) (fun W' => A.cst W' t)
      (fun W₁ W₂ h => restrict_const₂ A h t)
      (fun W' hW' s hs => reg_cst A n (hW'.trans (inf_le_right.trans hV0)) sm0 t ht s hs) ?_
    · exact key
    intro x hx
    obtain ⟨W, ⟨hW0, b, hb, hA⟩, hxW⟩ := TopologicalSpace.Opens.mem_sSup.mp ((hmem x).mp hx.2.2 j)
    let W' := W ⊓ (Δ.U a ⊓ V)
    have h1 : W' ≤ W := inf_le_left
    have h2 : W' ≤ Δ.U a ⊓ Δ.U b := le_inf (inf_le_right.trans inf_le_left) (h1.trans hb)
    refine ⟨W', inf_le_right, ⟨hxW, hx⟩, ?_⟩
    have e1 : Associated (restrictionHom ((inf_le_right : W' ≤ Δ.U a ⊓ V).trans inf_le_left) (Δ.δ a j))
        (restrictionHom (h1.trans hb) (Δ.δ b j)) := by
      have := (Δ.ass a b j).map (restrictionHom h2)
      rw [show rsF (inf_le_left : Δ.U a ⊓ Δ.U b ≤ _) (Δ.δ a j) = restrictionHom inf_le_left (Δ.δ a j) from rfl,
        show rsF (inf_le_right : Δ.U a ⊓ Δ.U b ≤ _) (Δ.δ b j) = restrictionHom inf_le_right (Δ.δ b j) from rfl,
        restrictionHom_restrictionHom, restrictionHom_restrictionHom] at this
      exact this
    have e2 : Associated (restrictionHom (h1.trans hb) (Δ.δ b j)) (A.cst W' (τ j)) := by
      have := hA.map (restrictionHom h1)
      rw [show rsF hb (Δ.δ b j) = restrictionHom hb (Δ.δ b j) from rfl, restrictionHom_restrictionHom] at this
      rwa [show restrictionHom h1 (A.cst W (τ j)) = A.cst W' (τ j) from restrict_const₂ A h1 (τ j)] at this
    exact e1.trans (e2.trans (cst_assoc A W' htj))
end IwahoriModel.DegreeCellExistence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix NearbyCycles
open scoped Classical
noncomputable section
variable [Rank]
namespace IwahoriModel.DegreeCellExistence
open UnitarySimilitudeShimura IwahoriModel.IwahoriLevelModel₂

variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure
variable [∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb]

theorem ev_assoc {O K : Type} [CommRing O] [Field K] [Algebra O K] [EtaleCohomologyTheory.Trait O K] (A : NearbyCycles.IntegralModel₂ O K) (y : A.Pt)
    {W : A.M.Opens} (h : ⊤ ≤ y.1 ⁻¹ᵁ W) {a b : Γ(A.M, W)} (hab : Associated a b) :
    Associated (y.ev h a) (y.ev h b) := by
  obtain ⟨u, hu⟩ := hab
  refine ⟨⟨y.ev h u, y.ev h ↑u⁻¹, ?_, ?_⟩, ?_⟩
  · rw [← ev_mul, Units.mul_inv, ev_one]
  · rw [← ev_mul, Units.inv_mul, ev_one]
  · show y.ev h a * y.ev h u = y.ev h b
    rw [← hu, ev_mul]

theorem local_content_pullback_associated {Z : ITower M} {KI : Subgroup (UnitarySimilitudeGroupType B C)} {v : Over k w} (b : IwahoriBase Z KI v) (n : ℕ)
    (W : (Z.Z KI).Opens) (hW : SmoothOfRelativeDimension n (W.ι ≫ Z.f KI)) {V : (Z.Z KI).Opens} {U : b.X.M.Opens}
    (hUV : U ≤ b.e ⁻¹ᵁ V) (δ₀ : Γ(Z.Z KI, V)) (c : LocalizedIntegers w) (hc : c ≠ 0)
    (hdz : δ₀ ∣ (Z.f KI).appLE ⊤ V le_top ((Scheme.ΓSpecIso (.of (LocalizedIntegers w))).inv c)) (y : b.X.Pt) (hU : y.red.pt ∈ U)
    (hyW : y.red.pt ∈ b.e ⁻¹ᵁ W) (t : ClosureValuationRing v.P)
    (ht : Associated (y.ev (top_of_red b.X y U hU) (b.e.appLE V U hUV δ₀)) t) :
    ∃ W' : b.X.M.Opens, ∃ h : W' ≤ U ⊓ b.e ⁻¹ᵁ W, y.red.pt ∈ W' ∧
      Associated (rsF (h.trans inf_le_left) (b.e.appLE V U hUV δ₀)) (b.X.cst W' t) := by
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 k) w.ne_bot (LocalizedIntegers w)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (LocalizedIntegers w)
  have hsm : Smooth (W.ι ≫ Z.f KI) := SmoothOfRelativeDimension.smooth n _
  obtain ⟨W₀, h₀, hx, e, hA⟩ := EichlerShimuraIwahori.local_content_localization_integers hϖ (Z.f KI) hsm δ₀ c hc hdz (b.e.base y.red.pt) (hUV hU) hyW
  let W' : b.X.M.Opens := U ⊓ b.e ⁻¹ᵁ W₀
  have hle' : W' ≤ b.e ⁻¹ᵁ W₀ := inf_le_right
  have hW' : W' ≤ U ⊓ b.e ⁻¹ᵁ W := inf_le_inf_left _ fun z hz => (h₀ hz).2
  refine ⟨W', hW', ⟨hU, hx⟩, ?_⟩
  have hA' := hA.map (b.e.appLE W₀ W' hle').hom
  have hL : (b.e.appLE W₀ W' hle').hom ((Z.Z KI).presheaf.map (homOfLE (h₀.trans inf_le_left)).op δ₀) =
      rsF (hW'.trans inf_le_left) (b.e.appLE V U hUV δ₀) := by
    simp only [NearbyCycles.rsF]
    rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
  have hR : (b.e.appLE W₀ W' hle').hom ((Z.f KI).appLE ⊤ W₀ le_top ((Scheme.ΓSpecIso (.of (LocalizedIntegers w))).inv (ϖ ^ e))) =
      b.X.cst W' (v.toO (ϖ ^ e)) := by
    have h1 := IntegralBaseValuation.app_constSection_pullback b.e b.X.f (Z.f KI) v.toO b.e_isPullback.w W₀ (ϖ ^ e)
    have h2 : b.e.appLE W₀ W' hle' = b.e.app W₀ ≫ b.X.M.presheaf.map (homOfLE hle').op := rfl
    rw [h2, CommRingCat.comp_apply, h1]
    exact restrict_const₂ b.X hle' _
  rw [hL, hR] at hA'
  have hev : Associated t (v.toO (ϖ ^ e)) := by
    have h3 := ev_assoc b.X y (top_of_red b.X y W' ⟨hU, hx⟩) hA'
    rw [ev_res b.X y _ (top_of_red b.X y U hU), ev_cst] at h3
    exact ht.symm.trans h3
  exact hA'.trans (cst_assoc b.X W' hev.symm)
end IwahoriModel.DegreeCellExistence
end
end
