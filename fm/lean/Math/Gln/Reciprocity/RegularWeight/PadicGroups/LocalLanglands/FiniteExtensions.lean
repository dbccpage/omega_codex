import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Models
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.Completions
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.IsometricExtensions
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.EpsilonMonomial
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglandsSpectral.ConvolutionOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.ParabolicSubgroups
section
open NumberField LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions
open scoped IntermediateField Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCorrespondence
namespace PointAboveExtension
variable {x y : LF}
theorem ext_b (f : x.K →+* y.K) (hf : f.Finite) :
    ∃ b : x.Kb ≃+* y.Kb, ∀ a, b (algebraMap _ _ a) = algebraMap _ _ (f a) := by
  let _ : Algebra x.K y.K := f.toAlgebra
  have : Module.Finite x.K y.K := hf
  have : Algebra.IsAlgebraic x.K y.Kb := Algebra.IsAlgebraic.trans x.K y.K y.Kb
  have : IsAlgClosure x.K y.Kb := ⟨inferInstance, inferInstance⟩
  refine ⟨(IsAlgClosure.equiv x.K x.Kb y.Kb).toRingEquiv, fun a => ?_⟩
  have := (IsAlgClosure.equiv x.K x.Kb y.Kb).commutes a
  rw [IsScalarTower.algebraMap_apply x.K y.K y.Kb] at this
  exact this
theorem topologyPreserving_refl (z : WeilDeligneTheory.Pt) : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso (RingEquiv.refl z.K) := ⟨fun _ => rfl, rfl⟩
theorem ext_f {pt z : WeilDeligneTheory.Pt} (c : pt.K ≃+* x.K) (tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c) (hle : pt.IsLocalExtension z) :
    ∃ f : x.K →+* (lf z.v).K, Continuous f ∧ f.Finite ∧ pt.IsExt z (f.comp c.toRingHom) := by
  obtain ⟨F, hF, -⟩ := WeilDeligneTheory.F.ext pt z hle
  have hfin : F.Finite := WeilDeligneTheory.F.fin_ext hle.1 hF
  refine ⟨F.comp c.symm.toRingHom, hF.1.comp tp.symm.cont,
    hfin.comp (RingHom.Finite.of_surjective _ c.symm.surjective), ?_⟩
  have : (F.comp c.symm.toRingHom).comp c.toRingHom = F := RingHom.ext fun a => by simp
  rw [this]; exact hF
theorem dec_mem {pt : WeilDeligneTheory.Pt} {c : pt.K ≃+* x.K} {ι ι₀ : Qb →+* x.Kb} (hP : Pre x pt c ι) (h0 : Pre x pt c ι₀)
    (s : G) (hs : ∀ w, ι w = ι₀ (s w)) : s ∈ pt.D := by
  refine ⟨?_, ?_⟩
  · change s • pt.P = pt.P
    have key : ∀ w : Zb, s • w ∈ pt.P ↔ w ∈ pt.P := fun w => by
      rw [h0.ind, hP.ind, hs]; rfl
    ext w
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← key, smul_inv_smul]
  · change s ∈ pt.k.fixingSubgroup
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro a ha
    apply ι₀.injective
    rw [← hs, hP.alg ⟨a, ha⟩, h0.alg ⟨a, ha⟩]
theorem up_aux (h0 : EmbeddingsConjugate) (h1 : GaloisDecompositionGroupIso) (h2 : EXn) (h4 : PremodelExistence) : PointAboveIsExtension := by
  intro x pt c ι z hP hle
  obtain ⟨f, hfc, hfin, hF⟩ := ext_f c hP.tp hle
  obtain ⟨b₀, hb₀⟩ := ext_b f hfin
  let e₀ : Ext x (lf z.v) := ⟨f, hfc, b₀, hb₀⟩
  obtain ⟨ι', hι'⟩ := h4.1 (lf z.v) z (RingEquiv.refl _) (topologyPreserving_refl z)
  let ι₀ : Qb →+* x.Kb := e₀.dn ι'
  have hι₀ : ∀ w, b₀ (ι₀ w) = ι' w := fun w => b₀.apply_symm_apply _
  have pre0 : Pre x pt c ι₀ := by
    refine ⟨hP.tp, fun a => ?_, fun w => ?_⟩
    · apply b₀.injective
      rw [hι₀, hb₀, hι'.alg ⟨a, hle.1 a.2⟩]
      exact congrArg _ (hF.2 a ⟨a, hle.1 a.2⟩ rfl).symm
    · rw [hle.2, hι'.ind, ← hι₀]
      exact h2 x (lf z.v) e₀ (ι₀ w)
  obtain ⟨s, hs⟩ := h0 x ι ι₀
  have hsD := dec_mem hP pre0 s hs
  obtain ⟨res, hres, -, -⟩ := h1 x pt c ι₀ pre0
  let γ := res.symm ⟨s, hsD⟩
  have hγ : ∀ w, ι w = γ (ι₀ w) := fun w => by
    rw [hs, ← hres γ w]; simp [γ]
  let b : x.Kb ≃+* (lf z.v).Kb := γ.symm.toRingEquiv.trans b₀
  have hb : ∀ w, b (ι w) = ι' w := fun w => by
    simp only [b, RingEquiv.trans_apply, hγ]
    rw [AlgEquiv.coe_ringEquiv, AlgEquiv.symm_apply_apply, hι₀]
  have hc : ∀ a, b (algebraMap x.K x.Kb a) = algebraMap _ _ (f a) := fun a => by
    simp only [b, RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv, AlgEquiv.commutes]
    exact hb₀ a
  refine ⟨⟨f, hfc, b, hc⟩, ?_⟩
  have : (⟨f, hfc, b, hc⟩ : Ext x (lf z.v)).up ι = ι' := RingHom.ext hb
  rw [this]; exact hι'
def img (e : Ext x y) : IntermediateField x.K x.Kb :=
  { ((algebraMap y.K y.Kb).fieldRange.comap e.b.toRingHom) with
    algebraMap_mem' := fun a => ⟨e.f a, (e.comm a).symm⟩ }
theorem mem_img (e : Ext x y) (u : x.Kb) : u ∈ img e ↔ ∃ a : y.K, e.b u = algebraMap _ _ a := by
  change e.b u ∈ (algebraMap y.K y.Kb).fieldRange ↔ _
  rw [RingHom.mem_fieldRange]
  exact ⟨fun ⟨a, h⟩ => ⟨a, h.symm⟩, fun ⟨a, h⟩ => ⟨a, h.symm⟩⟩
theorem isExt_e {pt z : WeilDeligneTheory.Pt} {c : pt.K ≃+* x.K} {ι : Qb →+* x.Kb} (hP : Pre x pt c ι)
    (e : Ext x (lf z.v)) (he : Pre (lf z.v) z (RingEquiv.refl _) (e.up ι)) :
    pt.IsExt z (e.f.comp c.toRingHom) := by
  refine ⟨e.cont.comp hP.tp.cont, fun a b hab => ?_⟩
  apply (algebraMap z.K (lf z.v).Kb).injective
  have h1 := he.alg b
  rw [← hab] at h1
  change e.b (ι a) = _ at h1
  rw [RingHom.comp_apply, ← e.comm]
  exact (congrArg e.b (hP.alg a)).symm.trans h1
theorem finiteExtensionFromPoint_of_pointAbove (h0 : COF) (h1 : PointAboveIsExtension) : FiniteExtensionFromPoint := by
  intro x pt c ι L hP hL
  obtain ⟨β, rfl⟩ := h0 x ι L hL
  have hβ : IsIntegral ℚ β := Algebra.IsIntegral.isIntegral β
  let k' : Fld := (IntermediateField.adjoin pt.k {β}).restrictScalars ℚ
  have fd : FiniteDimensional ℚ k' := by
    have : FiniteDimensional pt.k (IntermediateField.adjoin pt.k {β}) :=
      IntermediateField.adjoin.finiteDimensional hβ.tower_top
    have := pt.fd
    exact Module.Finite.trans pt.k (IntermediateField.adjoin pt.k {β})
  let z := WeilDeligneTheory.ptP k' fd pt.P pt.max
  have hk : ∀ a ∈ pt.k, a ∈ k' := fun a ha =>
    (IntermediateField.mem_restrictScalars _).2 ((IntermediateField.adjoin pt.k {β}).algebraMap_mem ⟨a, ha⟩)
  have hβk : β ∈ k' := (IntermediateField.mem_restrictScalars _).2 (IntermediateField.mem_adjoin_simple_self _ _)
  have hle : pt.IsLocalExtension z := ⟨hk, rfl⟩
  obtain ⟨e, he⟩ := h1 x pt c ι z hP hle
  refine ⟨z, hle, e, he, fun u => ?_⟩
  rw [← mem_img]
  suffices h : x.K⟮ι β⟯ = img e by rw [h]
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff, mem_img]
    exact ⟨algebraMap z.k z.K ⟨β, hβk⟩, he.alg ⟨β, hβk⟩⟩
  intro u hu
  obtain ⟨a, ha⟩ := (mem_img e u).1 hu
  rw [← e.b.eq_symm_apply] at ha
  rw [ha]
  let Ts : Subfield z.K :=
    ((x.K⟮ι β⟯).toSubfield.comap e.b.symm.toRingHom).comap (algebraMap z.K (lf z.v).Kb)
  have hmem : ∀ a', a' ∈ Ts ↔ e.b.symm (algebraMap z.K (lf z.v).Kb a') ∈ x.K⟮ι β⟯ := fun _ => Iff.rfl
  have hg := isExt_e hP e he
  have stA : ∀ r : pt.K, e.f (c r) ∈ Ts := fun r => by
    rw [hmem, ← e.comm, RingEquiv.symm_apply_apply]
    exact IntermediateField.algebraMap_mem _ _
  have stB : ∀ y : z.k, algebraMap z.k z.K y ∈ Ts := by
    let Tq : Subfield Qb := (Ts.comap (algebraMap z.k z.K)).map k'.val.toRingHom
    have hq : k'.toSubfield ≤ Tq := by
      change (IntermediateField.adjoin pt.k {β}).toSubfield ≤ Tq
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro _ (⟨a, rfl⟩ | h)
      · refine ⟨⟨a, hk a a.2⟩, ?_, rfl⟩
        change algebraMap z.k z.K ⟨a, hk a a.2⟩ ∈ Ts
        rw [← hg.2 a ⟨a, hk a a.2⟩ rfl]
        exact stA _
      · rw [Set.mem_singleton_iff.1 h]
        refine ⟨⟨β, hβk⟩, ?_, rfl⟩
        change algebraMap z.k z.K ⟨β, hβk⟩ ∈ Ts
        rw [hmem]
        convert IntermediateField.mem_adjoin_simple_self x.K (ι β)
        exact e.b.symm_apply_eq.2 (he.alg ⟨β, hβk⟩).symm
    intro y
    obtain ⟨y', hy', hyy⟩ := hq y.2
    rw [← Subtype.ext hyy]
    exact hy'
  let _ : Algebra pt.K z.K := (e.f.comp c.toRingHom).toAlgebra
  have : ContinuousSMul pt.K z.K := ((WeilDeligneTheory.F.isExt_iff hle.1).1 hg).smul
  have : Module.Finite pt.K z.K := WeilDeligneTheory.F.fin_ext hle.1 hg
  let T : Submodule pt.K z.K :=
    { carrier := Ts
      add_mem' := Ts.add_mem
      zero_mem' := Ts.zero_mem
      smul_mem' := fun r a ha => by
        rw [Algebra.smul_def]
        exact Ts.mul_mem (stA r) ha }
  have hT : IsClosed (T : Set z.K) := T.closed_of_finiteDimensional
  exact (IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap z.k z.v).induction_on
    (p := fun a => a ∈ Ts) a hT stB
end PointAboveExtension
theorem up (h0 : EmbeddingsConjugate) (h1 : GaloisDecompositionGroupIso) (h2 : EXn) (h4 : PremodelExistence) : PointAboveIsExtension := PointAboveExtension.up_aux h0 h1 h2 h4
theorem kr (h0 : COF) (h1 : PointAboveIsExtension) : FiniteExtensionFromPoint := PointAboveExtension.finiteExtensionFromPoint_of_pointAbove h0 h1
theorem all (h1 : FiniteExtensionFromPoint) (h4 : PremodelExistence) (h5 : PadicFieldIsLocalField) : All := by
  refine ⟨h5, fun x L hL => ?_⟩
  obtain ⟨pt, c, tp⟩ := h4.2 x
  obtain ⟨ι, hι⟩ := h4.1 x pt c tp
  obtain ⟨z, -, e, -, h⟩ := h1 x pt c ι L hι hL
  exact ⟨lf z.v, e, h⟩
end LocalCorrespondence
end
end
section
open NumberField LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions
noncomputable section
namespace LocalCorrespondence
namespace ArtinMapNormTransport
variable {x : LF}

lemma g_ext {E : Type} [Field E] (ι : Qb →+* E) {h1 h2 : G} (h : ∀ q, ι (h1 q) = ι (h2 q)) : h1 = h2 :=
  AlgEquiv.ext fun q => ι.injective (h q)
lemma fin_tr {A A' B : Type} [Field A] [Field A'] [Field B] (f : A →+* B) (f' : A' →+* B) (c : A ≃+* A')
    (h : ∀ a, f' (c a) = f a) (hf : letI := f.toAlgebra; Module.Finite A B) :
    let _ := f'.toAlgebra; Module.Finite A' B := by
  let _ := f.toAlgebra
  let _ := f'.toAlgebra
  have hr := rank_eq_of_equiv_equiv (R := A) (R' := A') (M := B) (M₁ := B) c (AddEquiv.refl B) c.bijective
    (fun r m => by
      show f r * m = f' (c r) * m
      rw [h])
  rw [← Module.rank_lt_aleph0_iff, ← hr]
  exact Module.rank_lt_aleph0 A B
lemma norm_transport_ringEquiv {A A' B : Type} [Field A] [Field A'] [Field B] (f : A →+* B) (f' : A' →+* B) (c : A ≃+* A')
    (h : ∀ a, f' (c a) = f a) (b : B) :
    c (letI := f.toAlgebra; Algebra.norm A b) = (letI := f'.toAlgebra; Algebra.norm A' b) := by
  let _ := f.toAlgebra
  let _ := f'.toAlgebra
  exact Algebra.norm_eq_of_ringEquiv c (RingHom.ext h) b
lemma ab_iff {K E : Type} [Field K] [Field E] [Algebra K E] [IsGalois K E] (L : IntermediateField K E) :
    IsAbelianGalois K L ↔ ∀ γ δ : E ≃ₐ[K] E, ∀ u ∈ L, (γ * δ * γ⁻¹ * δ⁻¹) u = u := by
  constructor
  · intro h γ δ u hu
    have hk : γ * δ * γ⁻¹ * δ⁻¹ ∈ (AlgEquiv.restrictNormalHom (F := K) (K₁ := E) L).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv,
        (IsMulCommutative.is_comm (M := Gal(L/K))).comm (AlgEquiv.restrictNormalHom (F := K) (K₁ := E) L γ)]
      group
    rw [IntermediateField.restrictNormalHom_ker] at hk
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hk u hu
  · intro h
    have hn : (L.fixingSubgroup).Normal := ⟨fun n hn g => by
      rw [IntermediateField.mem_fixingSubgroup_iff] at hn ⊢
      intro u hu
      have e1 : g * n * g⁻¹ = (g * n * g⁻¹ * n⁻¹) * n := by group
      rw [e1, AlgEquiv.mul_apply, hn u hu, h g n u hu]⟩
    have hg := IsGalois.of_fixedField_normal_subgroup (L.fixingSubgroup)
    rw [InfiniteGalois.fixedField_fixingSubgroup] at hg
    refine { toIsGalois := hg, is_comm := ⟨fun σ τ => ?_⟩ }
    obtain ⟨γ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) (E := E) σ
    obtain ⟨δ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) (E := E) τ
    have hk : γ * δ * γ⁻¹ * δ⁻¹ ∈ (AlgEquiv.restrictNormalHom (F := K) (K₁ := E) L).ker := by
      rw [IntermediateField.restrictNormalHom_ker, IntermediateField.mem_fixingSubgroup_iff]
      exact h γ δ
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv] at hk
    exact mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 hk)

section core
variable (M : LocalFieldModel x) {z : WeilDeligneTheory.Pt} (e : Ext x (lf z.v)) (hp : Pre (lf z.v) z (RingEquiv.refl _) (e.up M.ι))
  {L : IntermediateField x.K x.Kb} (hL : ∀ u, u ∈ L ↔ ∃ a : (lf z.v).K, e.b u = algebraMap _ _ a)
include hp hL
lemma mem_z (a : z.k) : M.ι a ∈ L := (hL _).2 ⟨_, hp.alg a⟩
lemma fix_iff (h3 : GaloisDecompositionGroupIso) (hz : M.pt.IsLocalExtension z) (res : (x.Kb ≃ₐ[x.K] x.Kb) ≃* M.pt.D)
    (hr : ∀ g q, M.ι ((res g : G) q) = g (M.ι q)) (γ : x.Kb ≃ₐ[x.K] x.Kb) :
    (∀ u ∈ L, γ u = u) ↔ (res γ : G) ∈ z.D := by
  have hD : ∀ g : G, g ∈ z.D ↔ g ∈ Dec M.pt.P ∧ g ∈ Gal z.k := by
    intro g
    simp only [WeilDeligneTheory.Pt.D, AutomorphyLiftingStatement.loc, Subgroup.mem_inf, hz.2]
  constructor
  · intro h
    have h0 : (res γ : G) ∈ Dec M.pt.P ⊓ Gal M.pt.k := (res γ).2
    rw [Subgroup.mem_inf] at h0
    refine (hD _).2 ⟨h0.1, mem_Gal.2 fun a ha => M.ι.injective ?_⟩
    rw [hr]
    exact h _ (mem_z M e hp hL ⟨a, ha⟩)
  · intro h u hu
    obtain ⟨res', hr', -⟩ := h3 _ _ _ _ hp
    set γ' := res'.symm ⟨res γ, h⟩ with hγ'
    have k1 : ∀ q, e.b (γ (M.ι q)) = γ' (e.b (M.ι q)) := by
      intro q
      have := hr' γ' q
      rw [hγ', MulEquiv.apply_symm_apply] at this
      rw [← hr]
      exact this
    have k2 : ∀ k : x.K, (e.b.trans (γ'.toRingEquiv.trans e.b.symm)) (algebraMap x.K x.Kb k) =
        algebraMap x.K x.Kb k := by
      intro k
      show e.b.symm (γ' (e.b (algebraMap x.K x.Kb k))) = _
      rw [e.comm, AlgEquiv.commutes, ← e.comm, RingEquiv.symm_apply_apply]
    let ε : x.Kb ≃ₐ[x.K] x.Kb := AlgEquiv.ofRingEquiv k2
    have k3 : ε = γ := by
      refine res.injective (Subtype.ext (g_ext M.ι fun q => ?_))
      rw [hr, hr]
      show e.b.symm (γ' (e.b (M.ι q))) = _
      rw [← k1, RingEquiv.symm_apply_apply]
    obtain ⟨a, ha⟩ := (hL u).1 hu
    rw [← k3]
    show e.b.symm (γ' (e.b u)) = u
    rw [ha, AlgEquiv.commutes, ← ha, RingEquiv.symm_apply_apply]
lemma fix_w (h3 : GaloisDecompositionGroupIso) (hz : M.pt.IsLocalExtension z) (w : x.W) : (∀ u ∈ L, w.1.1 u = u) ↔ (M.θ w : G) ∈ z.D := by
  obtain ⟨res, hr, -⟩ := h3 _ _ _ _ M.pre
  have : (res w.1.1 : G) = M.θ w := g_ext M.ι fun q => by rw [hr, M.eq]
  rw [← this]
  exact fix_iff M e hp hL h3 hz res hr _
lemma ab_z (h3 : GaloisDecompositionGroupIso) (hz : M.pt.IsLocalExtension z) : IsAbelianGalois x.K L ↔ M.pt.Ab z := by
  obtain ⟨res, hr, -⟩ := h3 _ _ _ _ M.pre
  rw [ab_iff, WeilDeligneTheory.Pt.Ab, and_iff_right hz]
  constructor
  · intro h a ha b hb
    have e1 : a * b * a⁻¹ * b⁻¹ = (res (res.symm ⟨a, ha⟩ * res.symm ⟨b, hb⟩ * (res.symm ⟨a, ha⟩)⁻¹ *
        (res.symm ⟨b, hb⟩)⁻¹) : G) := by
      simp only [map_mul, map_inv, MulEquiv.apply_symm_apply, Subgroup.coe_mul, Subgroup.coe_inv]
    rw [e1, ← fix_iff M e hp hL h3 hz res hr]
    exact h _ _
  · intro h γ δ
    rw [fix_iff M e hp hL h3 hz res hr]
    simpa only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv] using h _ (res γ).2 _ (res δ).2
end core

section core2
variable (M : LocalFieldModel x) {z : WeilDeligneTheory.Pt} (e : Ext x (lf z.v)) (hp : Pre (lf z.v) z (RingEquiv.refl _) (e.up M.ι))
  {L : IntermediateField x.K x.Kb} (hL : ∀ u, u ∈ L ↔ ∃ a : (lf z.v).K, e.b u = algebraMap _ _ a)
include hp hL
lemma finiteDimensional_and_norm_iff_mem_normGroup (h1 : EXc) (h4 : WeilGroupIso) (hz : M.pt.IsLocalExtension z) :
    FiniteDimensional x.K L ∧ ∀ a : M.pt.Kˣ, (∃ b : L, M.c a = Algebra.norm x.K b) ↔ a ∈ M.pt.LocalNormGroup z := by
  obtain ⟨f0, hf0, -⟩ := WeilDeligneTheory.F.ext M.pt z hz
  have he : ∀ a, e.f (M.c a) = f0 a := (h1 x (lf z.v) e M (hp.toModel₂ h4) hz fun _ => rfl).1 f0 hf0
  have hfin := fin_tr f0 e.f M.c he (WeilDeligneTheory.F.fin_ext hz.1 hf0)
  have hnm : ∀ b : z.K, M.c (M.pt.nm z b) = (let _ := e.f.toAlgebra; Algebra.norm x.K b) := fun b => by
    rw [WeilDeligneTheory.F.localNorm_eq₂ hz.1 ((WeilDeligneTheory.F.isExt_iff hz.1).1 hf0)]
    exact norm_transport_ringEquiv f0 e.f M.c he b
  let _ := e.f.toAlgebra
  have : Module.Finite x.K (lf z.v).K := hfin
  let φ : (lf z.v).K →ₐ[x.K] x.Kb :=
    { toRingHom := e.b.symm.toRingHom.comp (algebraMap _ _)
      commutes' := fun k => by
        show e.b.symm (algebraMap _ _ (e.f k)) = _
        rw [← e.comm, RingEquiv.symm_apply_apply] }
  have hLφ : L = φ.fieldRange := by
    ext u
    rw [hL, AlgHom.mem_fieldRange]
    exact ⟨fun ⟨a, ha⟩ => ⟨a, by show e.b.symm _ = u; rw [← ha, RingEquiv.symm_apply_apply]⟩,
      fun ⟨a, ha⟩ => ⟨a, by rw [← ha]; exact e.b.apply_symm_apply _⟩⟩
  subst hLφ
  let φ' : (lf z.v).K →ₐ[x.K] φ.fieldRange :=
    { toFun := fun a => ⟨φ a, a, rfl⟩
      map_one' := Subtype.ext φ.map_one
      map_mul' := fun a b => Subtype.ext (φ.map_mul a b)
      map_zero' := Subtype.ext φ.map_zero
      map_add' := fun a b => Subtype.ext (φ.map_add a b)
      commutes' := fun k => Subtype.ext (φ.commutes k) }
  let ψ := AlgEquiv.ofBijective φ' ⟨fun a b h => φ.injective (congrArg Subtype.val h),
    fun ⟨u, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩
  have hn : ∀ b : (lf z.v).K, Algebra.norm x.K (ψ b) = Algebra.norm x.K b := Algebra.norm_eq_of_algEquiv ψ
  refine ⟨LinearEquiv.finiteDimensional ψ.toLinearEquiv, fun a => ⟨?_, ?_⟩⟩
  · rintro ⟨b, hb⟩
    obtain ⟨b', rfl⟩ := ψ.surjective b
    rw [hn] at hb
    have hne : b' ≠ 0 := by
      rintro rfl
      rw [Algebra.norm_zero, ← map_zero M.c] at hb
      exact a.ne_zero (M.c.injective hb)
    exact ⟨Units.mk0 b' hne, M.c.injective (by rw [hb, hnm]; rfl)⟩
  · rintro ⟨b, hb⟩
    exact ⟨ψ b, by rw [hn, hb, hnm]⟩
lemma core (h1 : EXc) (h3 : GaloisDecompositionGroupIso) (h4 : WeilGroupIso) (hz : M.pt.IsLocalExtension z) : Cor M z L :=
  ⟨hz, (finiteDimensional_and_norm_iff_mem_normGroup M e hp hL h1 h4 hz).1, fix_w M e hp hL h3 hz, (finiteDimensional_and_norm_iff_mem_normGroup M e hp hL h1 h4 hz).2, ab_z M e hp hL h3 hz⟩
end core2
end ArtinMapNormTransport
theorem arc (h1 : PointAboveIsExtension) (h2 : FiniteExtensionFromPoint) (h3 : GaloisDecompositionGroupIso) (h4 : WeilGroupIso) (h5 : EXc) : ARc := by
  intro x M
  refine ⟨fun z hz => ?_, fun L hL => ?_⟩
  · obtain ⟨e, hp⟩ := h1 x M.pt M.c M.ι z M.pre hz
    let φ : (lf z.v).K →+* x.Kb := e.b.symm.toRingHom.comp (algebraMap _ _)
    let L : IntermediateField x.K x.Kb :=
      { φ.fieldRange with
        algebraMap_mem' := fun k => ⟨e.f k, by
          show e.b.symm _ = _
          rw [← e.comm, RingEquiv.symm_apply_apply]⟩ }
    have hL : ∀ u, u ∈ L ↔ ∃ a : (lf z.v).K, e.b u = algebraMap _ _ a := fun u => by
      show u ∈ φ.fieldRange ↔ _
      rw [RingHom.mem_fieldRange]
      exact ⟨fun ⟨a, ha⟩ => ⟨a, by rw [← ha]; exact e.b.apply_symm_apply _⟩,
        fun ⟨a, ha⟩ => ⟨a, by show e.b.symm _ = u; rw [← ha, RingEquiv.symm_apply_apply]⟩⟩
    exact ⟨L, ArtinMapNormTransport.core M e hp hL h5 h3 h4 hz⟩
  · obtain ⟨z, hz, e, hp, hL'⟩ := h2 x M.pt M.c M.ι L M.pre hL
    exact ⟨z, ArtinMapNormTransport.core M e hp hL' h5 h3 h4 hz⟩
end LocalCorrespondence
end
end
section
open NumberField IsDedekindDomain LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions
open scoped Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCorrespondence.ArtinMapUniqueness
open WeilDeligneTheory WeilDeligneTheory.F

theorem eq_unif {pt : WeilDeligneTheory.Pt} {H : Type} [Group H] (f g : H →* pt.Kˣ)
    (hN : ∀ w z, pt.Ab z → (f w ∈ pt.LocalNormGroup z ↔ g w ∈ pt.LocalNormGroup z)) (hod : ∀ w, od (f w) = od (g w))
    (w : H) (h1 : od (g w) = 1) : f w = g w := by
  by_contra hn
  have hd : f w * (g w)⁻¹ ≠ 1 := fun e => hn (mul_inv_eq_one.1 e)
  obtain ⟨n, hn'⟩ := exists_principalUnits_subset (v := pt.v) (isOpen_compl_singleton.mem_nhds
    (Ne.symm hd : (1 : pt.Kˣ) ∈ ({f w * (g w)⁻¹}ᶜ : Set _)))
  have ho := Subgroup.isOpen_mono (le_sup_left : PrincipalUnits₅ pt.v n ≤ PrincipalUnits₅ pt.v n ⊔ Subgroup.zpowers (g w))
    (isOpen_principalUnits₃ pt.v n)
  have hg : g w ∈ PrincipalUnits₅ pt.v n ⊔ Subgroup.zpowers (g w) := Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
  have hfi := finiteIndex_of_isOpen_of_uniformizer_mem₂ ho h1 hg
  obtain ⟨z, hz, e⟩ := ((ClassFieldsTheory.classFieldTheory_of_reciprocity.le pt _).2 ⟨ho, hfi⟩)
  have hf : f w ∈ PrincipalUnits₅ pt.v n ⊔ Subgroup.zpowers (g w) := by
    rw [← SetLike.mem_coe, e] at hg ⊢
    exact (hN w z hz).2 hg
  obtain ⟨u, hu, _, ⟨k, rfl⟩, he⟩ := Subgroup.mem_sup.1 hf
  have hu0 : od u = 0 := mem_completionUnits_iff_valued.2 hu.1
  have hk : k = 1 := by
    have := hod w
    rw [← he, completion_ord_mul, completion_ord_zpow, hu0, h1] at this
    simpa using this
  subst hk
  apply hn' (show u ∈ (PrincipalUnits₅ pt.v n : Set pt.Kˣ) from hu)
  rw [Set.mem_singleton_iff, ← he]; simp

theorem eq_all {pt : WeilDeligneTheory.Pt} {H : Type} [Group H] (f g : H →* pt.Kˣ) (hg : Function.Surjective g)
    (hN : ∀ w z, pt.Ab z → (f w ∈ pt.LocalNormGroup z ↔ g w ∈ pt.LocalNormGroup z)) (hod : ∀ w, od (f w) = od (g w)) : f = g := by
  ext1 w
  obtain ⟨π, hπ⟩ := ex_pi pt.v
  obtain ⟨w1, e1⟩ := hg π
  have h1 : f w1 = g w1 := eq_unif f g hN hod w1 (by rw [e1, hπ])
  have h2 := eq_unif f g hN hod (w * w1 ^ (1 - od (g w))) (by
    rw [map_mul, map_zpow, completion_ord_mul, completion_ord_zpow, e1, hπ]; ring)
  rw [map_mul, map_mul, map_zpow, map_zpow, h1] at h2
  exact mul_right_cancel h2

theorem rec_mem (pt : WeilDeligneTheory.Pt) (w : pt.W) (z : WeilDeligneTheory.Pt) (hz : pt.Ab z) :
    (w : G) ∈ z.D ↔ weilReciprocityMap pt w ∈ pt.LocalNormGroup z := by
  have h := phi_spec ClassFieldsTheory.classFieldTheory_of_reciprocity.lr pt
  have := (h.2 z hz).1 (weilReciprocityMap pt w) (weilGroupInclusion pt w)⁻¹ (by rw [localArtinMap_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity, toAb_inv])
  rw [← this]
  exact (inv_mem_iff (x := (w : G))).symm

theorem od_eq_of_norm_eq {pt : WeilDeligneTheory.Pt} {u u' : pt.Kˣ} (h : ‖(u : pt.K)‖ = ‖(u' : pt.K)‖) : od u = od u' := by
  rw [SymplecticTransfer.norm_of_val pt.v (completion_valued_eq_exp_neg_ord₂ u), SymplecticTransfer.norm_of_val pt.v (completion_valued_eq_exp_neg_ord₂ u')] at h
  have h1 : (1 : ℝ) < SymplecticTransfer.qv pt.v := by exact_mod_cast SymplecticTransfer.one_lt_residueCard₇ pt.v
  exact neg_inj.1 (zpow_right_injective₀ (by linarith) h1.ne' h)

end LocalCorrespondence.ArtinMapUniqueness
namespace LocalCorrespondence
open WeilDeligneTheory WeilDeligneTheory.F ArtinMapUniqueness
theorem artin_reciprocity_aux_of_aux (h : ARc) : ARu := by
  intro a ha x M
  set f : M.pt.W →* M.pt.Kˣ :=
    (Units.map M.c.symm.toRingHom.toMonoidHom).comp ((a x).comp M.θ.symm.toMonoidHom) with hfd
  have hf : ∀ w, M.c (f w : M.pt.K) = (a x (M.θ.symm w) : x.K) := fun w => by simp [f]
  have hN : ∀ w z, M.pt.Ab z → (f w ∈ M.pt.LocalNormGroup z ↔ weilReciprocityMap M.pt w ∈ M.pt.LocalNormGroup z) := by
    intro w z hz
    rw [← rec_mem _ w z hz]
    obtain ⟨L, -, fd, hfix, hnm, hab⟩ := (h x M).1 z hz.1
    have := fd
    have := hab.2 hz
    rw [← hnm, hf, ← (ha x).2.2 L (M.θ.symm w), hfix, MulEquiv.apply_symm_apply]
  have hod : ∀ w, od (f w) = od (weilReciprocityMap M.pt w) := by
    intro w
    apply od_eq_of_norm_eq
    rw [← M.tp.nrm, hf, (ha x).2.1, ← M.deg, MulEquiv.apply_symm_apply,
      SymplecticTransfer.norm_of_val M.pt.v (rec_val ClassFieldsTheory.classFieldTheory_of_reciprocity _ w), M.tp.q]
    rfl
  have e0 := eq_all f (weilReciprocityMap M.pt) (rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity _) hN hod
  intro w
  have e := congrArg (fun u : M.pt.Kˣ => M.c (u : M.pt.K)) (DFunLike.congr_fun e0 (M.θ w))
  rw [hf, MulEquiv.symm_apply_apply] at e
  exact e
end LocalCorrespondence
end
end
section
namespace LocalCorrespondence.Fin0
theorem dw1 : GaloisDecompositionGroupIso := LocalCorrespondence.dw1 cof emb resInj
theorem dw2 : FrobeniusComparison := LocalCorrespondence.dw2 emb
theorem dw3 : WeilGroupIso := LocalCorrespondence.dw3 dw1 dw2
theorem modelNonempty_holds : ModelNonempty := LocalCorrespondence.modelNonempty_of_weilGroupIso dw3
theorem modelExistsAtPoint_holds : ModelExistsAtPoint := LocalCorrespondence.modelExistsAtPoint_of_weilGroupIso dw3
theorem mv : PremodelTransport := LocalCorrespondence.mv emb
theorem up : PointAboveIsExtension := LocalCorrespondence.up emb dw1 model_extension_aux_holds dw4
theorem kr : FiniteExtensionFromPoint := LocalCorrespondence.kr cof up
theorem all : All := LocalCorrespondence.all kr dw4 qp1
theorem ex1 : PremodelUnderIsomorphism := LocalCorrespondence.ex1 model_aux_statement_holds model_extension_aux_holds
variable (o : ModelExtensionCompat)
include o
theorem exc : EXc := LocalCorrespondence.exc o
theorem finite_extension_statement_holds : EXz := LocalCorrespondence.extension_statement_of_pointAboveIsExtension up (exc o) dw3 model_extension_aux_holds dw1
theorem exAll : CompatibleModelsExist := LocalCorrespondence.exAll dw4 mv (finite_extension_statement_holds o) dw3 (exc o)
theorem arc : ARc := LocalCorrespondence.arc up kr dw1 dw3 (exc o)
theorem are : ARe := LocalCorrespondence.are (arc o)
theorem artin_reciprocity_aux_holds : ARu := LocalCorrespondence.artin_reciprocity_aux_of_aux (arc o)
end LocalCorrespondence.Fin0
end
section
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc
open scoped Pointwise TensorProduct
noncomputable section
namespace LocalCorrespondence
variable {x y : LF} {l m n : ℕ}
def RR : Prop := ∀ pt, AutomorphicRepresentationsGL.IsRec pt (AutomorphicRepresentationsGL.rec' pt)
def MsE : Prop := ∀ x : LF, (∃ ψ : AddChar x.K Circle, Continuous ψ ∧ ψ ≠ 1) ∧
  ∀ ψ : AddChar x.K Circle, Continuous ψ → ψ ≠ 1 → ∃ D : Ms x, D.ψ = ψ
def JPi : Prop := ∀ x (D : Ms x) m, ∃ c : ℂ, c ≠ 0 ∧ ∀ f : x.G m → ℂ, iwasawaIntegral₂ D f = c * AutomorphicRepresentationsGL.intN f
def JPm : Prop := ∀ x (D : Ms x), (∀ j m (f : (Fin j × Fin m → x.K) → ℂ), (∫ u, f u ∂Measure.pi fun _ => D.dx) =
    (AutomorphicRepresentationsGL.selfDualVolume₂ D.ψ ^ (j * m) : ℝ) * ∫ u : Fin j → Fin m → AdelicSymplecticBasics.Fv x.F x.v, f (fun p => u p.1 p.2)
      ∂SymplecticTransfer.normalizedAddHaar _ {u | ∀ a b, ‖u a b‖ ≤ 1}) ∧ ∀ n (φ : (Fin n → x.K) → ℂ), hat D φ = AutomorphicRepresentationsGL.hat D.ψ φ
def LEo (ψ : AddChar x.K Circle) (σ : Irr x n) (τ : Irr x m) (P Pd ε : ℂ → ℂ) : Prop := ∀ ω, τ.IsCentralCharacter ω →
  (m < n → HasLocalFactors x {Ψ | ∃ W ∈ AutomorphicRepresentationsGL.Wh σ.rp ψ, ∃ W' ∈ AutomorphicRepresentationsGL.Wh τ.rp ψ⁻¹, Ψ = (AutomorphicRepresentationsGL.PsiJ ψ 0 W W',
    AutomorphicRepresentationsGL.PsiJ ψ (n - m - 1) (SymplecticTransfer.rt (AutomorphicRepresentationsGL.partialLongWeylElement₂ n m x.v) (AutomorphicRepresentationsGL.tilde W)) (AutomorphicRepresentationsGL.tilde W'))} P Pd fun s => ω (-1) ^ (n - 1) * ε s) ∧
  ∀ k (h : n = k + 1) (h' : m = k + 1), HasLocalFactors x {Ψ | ∃ W ∈ AutomorphicRepresentationsGL.Wh (h ▸ σ : Irr x (k + 1)).rp ψ,
    ∃ W' ∈ AutomorphicRepresentationsGL.Wh (h' ▸ τ : Irr x (k + 1)).rp ψ⁻¹, ∃ φ ∈ SymplecticTransfer.SchwartzBruhatSpace (k + 1) x.v,
    Ψ = (AutomorphicRepresentationsGL.PsiE W W' φ, AutomorphicRepresentationsGL.PsiE (AutomorphicRepresentationsGL.tilde W) (AutomorphicRepresentationsGL.tilde W') (AutomorphicRepresentationsGL.hat ψ φ))} P Pd fun s => ω (-1) ^ (n - 1) * ε s
def JPt : Prop := ∀ x (D : Ms x) n m (σ : Irr x n) (τ : Irr x m) P Pd ε, HasLocalLAndEpsilonFactors D σ τ P Pd ε ↔ LEo D.ψ σ τ P Pd ε
def JPa : Prop := ∀ x (ψ : AddChar x.K Circle) n m (σ : Irr x n) (τ : Irr x m) P Pd ε, Continuous ψ → ψ ≠ 1 → 0 < m →
  σ.Generic → τ.Generic → AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors σ.rp τ.rp ψ P Pd ε → LEo ψ σ τ (AutomorphicRepresentationsGL.evq x.v P) (AutomorphicRepresentationsGL.evq x.v Pd) ε
def FEu : Prop := ∀ x (ψ : AddChar x.K Circle) n m (σ : Irr x n) (τ : Irr x m) (P Pd Q Qd : Polynomial ℂ) (ε η : ℂ → ℂ), 0 < m → m ≤ n →
  LEo ψ σ τ (AutomorphicRepresentationsGL.evq x.v P) (AutomorphicRepresentationsGL.evq x.v Pd) ε → LEo ψ σ τ (AutomorphicRepresentationsGL.evq x.v Q) (AutomorphicRepresentationsGL.evq x.v Qd) η →
  P.eval 0 = 1 → Pd.eval 0 = 1 → Q.eval 0 = 1 → Qd.eval 0 = 1 → (∀ s, ε s ≠ 0) → (∀ s, η s ≠ 0) → P = Q ∧ Pd = Qd ∧ ε = η
structure GenericInducedData : Prop where
  good : ∀ x n (σ : Irr x n), σ.rp.Good
  ex : ∀ (x : LF) n (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) x.v)), ρ.Good → ∃ σ : Irr x n, σ.rp = ρ
  exM : ∀ x (M : LocalFieldModel x) n (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) M.pt.v)), ρ.Good → ∃ σ : Irr x n, AutomorphicRepresentationsGL.Ld.pull M.c σ.rp = ρ
  tw : ∀ x n (σ τ : Irr x n) χ, σ.IsDetCharacterTwist χ τ ↔ AutomorphicRepresentationsGL.IsIsomorphicRep (AutomorphicRepresentationsGL.twC σ.rp (χ.comp GeneralLinearGroup.det)) τ.rp
  iso : ∀ x n (σ τ : Irr x n), σ.Iso τ ↔ AutomorphicRepresentationsGL.IsIsomorphicRep σ.rp τ.rp
  isoM : ∀ x (M : LocalFieldModel x) n (σ τ : Irr x n), σ.Iso τ ↔ AutomorphicRepresentationsGL.IsIsomorphicRep (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp) (AutomorphicRepresentationsGL.Ld.pull M.c τ.rp)
  dual : ∀ x n (σ τ : Irr x n), σ.IsDual τ ↔ AutomorphicRepresentationsGL.IsDual σ.rp τ.rp
  cc : ∀ x n (σ : Irr x n) ω, σ.IsCentralCharacter ω ↔ AutomorphicRepresentationsGL.IsLocalCentralCharacter σ.rp ω
  auxiliary_fact₂ : ∀ x n (σ : Irr x n), ∃ ω : x.Kˣ →* ℂˣ, Continuous ω ∧ σ.IsCentralCharacter ω
  sc : ∀ x n (σ : Irr x n), σ.SC ↔ AutomorphicRepresentationsGL.SCusp σ.rp
  scM : ∀ x (M : LocalFieldModel x) n (σ : Irr x n), σ.SC ↔ AutomorphicRepresentationsGL.SCusp (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp)
  wh : ∀ x n (σ : Irr x n) ψ, σ.Wh ψ = AutomorphicRepresentationsGL.Wh σ.rp ψ
  gen : ∀ x n (σ : Irr x n) (ψ : AddChar x.K Circle), Continuous ψ → ψ ≠ 1 → (σ.Generic ↔ AutomorphicRepresentationsGL.Generic σ.rp ψ)
  genM : ∀ x (M : LocalFieldModel x) n (σ : Irr x n) ψ, WeilDeligneTheory.GoodPsi M.pt ψ → (σ.Generic ↔ AutomorphicRepresentationsGL.Generic (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp) ψ)
  one : ∀ (x : LF) (χ : x.Kˣ →* ℂˣ), Continuous χ → ∃ σ : Irr x 1, σ.IsCentralCharacter χ
  gen1 : ∀ x (σ : Irr x 1), σ.Generic
def QuotientToBlocks : Prop := ∀ (x : LF) n r (d : Fin r → ℕ) (σ : ∀ i, Irr x (d i)) z (τ : Irr x n), (∀ i, 0 < d i) → IsQuotientOfInduced σ z τ →
  ∃ (b : Fin n → Fin r) (hm : Monotone b) (hs : Function.Surjective b)
    (f : ∀ i, (⟨r, b, hm, hs⟩ : SymplecticTransfer.Blocks n).B i ≃ Fin (d i)),
    AutomorphicComparison.Quo (AutomorphicComparison.ParabolicInducedSpace ⟨r, b, hm, hs⟩ (fun i => AutomorphicRepresentationsGL.reidx (f i) (σ i).rp) z) τ.rp
def BlocksToQuotient : Prop := ∀ (x : LF) n (β : SymplecticTransfer.Blocks n) (d : Fin β.r → ℕ) (σ : ∀ i, Irr x (d i)) (f : ∀ i, β.B i ≃ Fin (d i)) z
  (τ : Irr x n), AutomorphicComparison.Quo (AutomorphicComparison.ParabolicInducedSpace β (fun i => AutomorphicRepresentationsGL.reidx (f i) (σ i).rp) z) τ.rp → IsQuotientOfInduced σ z τ
structure EpsilonFactorProperties : Prop where
  good : ∀ x (M : LocalFieldModel x) (ψ : AddChar x.K Circle), Continuous ψ → ψ ≠ 1 → WeilDeligneTheory.GoodPsi M.pt (AutomorphicRepresentationsGL.Ld.pψ M.c ψ)
  goodx : ∀ x (M : LocalFieldModel x) ψ', WeilDeligneTheory.GoodPsi M.pt ψ' → ∃ D : Ms x, AutomorphicRepresentationsGL.Ld.pψ M.c D.ψ = ψ'
  isCh : ∀ x (M : LocalFieldModel x) n (V : WD x n), WeilDeligneTheory.IsCh M.pt.k M.pt.P n (M.ch V.tr)
  existsRepOfCharacter : ∀ x (M : LocalFieldModel x) n t, WeilDeligneTheory.IsCh M.pt.k M.pt.P n t → ∃ V : WD x n, M.ch V.tr = t ∧ V.tr = fun w => t (M.θ w)
  tws : ∀ x n (V : WD x n) s, ∃ U : WD x n, U.tr = V.tr * nrm s
  chn : ∀ x (M : LocalFieldModel x) t s, M.ch (t * nrm s) = M.ch t * WeilDeligneTheory.nrm M.pt.k M.pt.P s
  lin : ∀ pt (φ : WeilDeligneTheory.Par pt), ∃ Q : Polynomial ℂ, Q.eval 0 = 1 ∧ ∀ s, AutomorphicRepresentationsGL.evq pt.v Q s = ParameterLFactorInv φ s
  linM : ∀ x (M : LocalFieldModel x) (φ : WeilDeligneTheory.Par M.pt), ∃ Q : Polynomial ℂ, Q.eval 0 = 1 ∧ ∀ s, AutomorphicRepresentationsGL.evq x.v Q s = ParameterLFactorInv φ s
  epsne : ∀ pt ψ (φ : WeilDeligneTheory.Par pt) s, WeilDeligneTheory.GoodPsi pt ψ → WeilDeligneTheory.epsPsi pt ψ φ s ≠ 0
  dual : ∀ x n (V : WD x n), ∃ U, V.IsDual U
  ten : ∀ x n m (V : WD x n) (V' : WD x m), ∃ U : WD x (n * m), V.IsTensorProductWD V' U
  eps : ∀ x (M : LocalFieldModel x) ε (D : Ms x) n (V : WD x n) Φ s, AgE ε M → deg Φ = -1 →
    V.eps ε Φ D.ψ s = WeilDeligneTheory.epsPsi M.pt (AutomorphicRepresentationsGL.Ld.pψ M.c D.ψ) (M.par V) s
  phi : ∀ x : LF, ∃ Φ : x.W, deg Φ = -1
def CHi : Prop := ∀ x y (e : Ext x y) (M : LocalFieldModel x) (M' : LocalFieldModel y), M.pt.IsLocalExtension M'.pt → (∀ z, e.b (M.ι z) = M'.ι z) →
  ∀ m (V : WD y m), (∃ U : WD x (e.deg * m), WD.IsInd (fun _ : Unit => e) (fun _ => V) U) ∧
    ∀ n (U : WD x n), WD.IsInd (fun _ : Unit => e) (fun _ => V) U → M.ch U.tr = WeilDeligneTheory.induceCharacter M.pt.W M'.pt.W (M'.ch V.tr)
def PairStatementForModels : Prop := RR → ∀ x (M : LocalFieldModel x) (ψ : AddChar x.K Circle) n m (σ : Irr x n) (τ : Irr x m), Continuous ψ → ψ ≠ 1 →
  0 < n → 0 < m → σ.Generic → τ.Generic → ∃ P Pd ε, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors σ.rp τ.rp ψ P Pd ε ∧ P.eval 0 = 1 ∧ Pd.eval 0 = 1 ∧ ∀ s,
    AutomorphicRepresentationsGL.evq x.v P s = ParameterLFactorInv (tenP (M.rc σ) (M.rc τ)) s ∧ AutomorphicRepresentationsGL.evq x.v Pd s = ParameterLFactorInv (dualP (tenP (M.rc σ) (M.rc τ))) s ∧
    ε s = WeilDeligneTheory.epsPsi M.pt (AutomorphicRepresentationsGL.Ld.pψ M.c ψ) (tenP (M.rc σ) (M.rc τ)) s
def TateFactorsGL1 : Prop := RR → ∀ x (M : LocalFieldModel x) (D : Ms x) (σ τ : Irr x 1) (χ : x.Kˣ →* ℂˣ) (V V' : WD x 1) Φ, σ.IsCentralCharacter χ → τ.IsCentralCharacter 1 →
  (∀ w (u : x.Kˣ), (u : x.K) = M.c (WeilDeligneTheory.weilReciprocityMap M.pt (M.θ w)) → (V.ρ w).det = χ u) → V.IsDual V' → deg Φ = -1 →
  HasLocalLAndEpsilonFactors D σ τ (V.WeilDeligneLFactorInv Φ) (V'.WeilDeligneLFactorInv Φ) fun s => M.e0 D.ψ (V.tr * nrm s)
def EPe : Prop := RR → ∀ a ε, (∀ x (M : LocalFieldModel x), ArtinMapAgrees a M) → (∀ x (M : LocalFieldModel x), AgE ε M) → IsEps a ε
def EpsilonRankOneCompat : Prop := RR → ∀ a ε, IsEps a ε → ∀ x (M : LocalFieldModel x), ArtinMapAgrees a M → ∀ (D : Ms x) (V : WD x 1), ε x D.ψ V.tr = M.e0 D.ψ V.tr
def EpsilonExtensionInvariance : Prop := RR → ∀ a ε, IsEps a ε → (∀ x (M : LocalFieldModel x), ArtinMapAgrees a M) → ∀ x y (e : Ext x y) (D : Ms x) (D' : Ms y) m n
  (V : WD y m) (U : WD x n), e.deg = 1 → (∀ b, D'.ψ b = D.ψ (e.tr b)) → WD.IsInd (fun _ : Unit => e) (fun _ => V) U →
  ε x D.ψ U.tr = ε y D'.ψ V.tr
def EpsilonAgreementAtRefl : Prop := RR → ∀ a ε, IsEps a ε → (∀ x (M : LocalFieldModel x), ArtinMapAgrees a M) → ∀ (H : WeilGroupIso) (pt : WeilDeligneTheory.Pt) ι
  (h : Pre (lf pt.v) pt (RingEquiv.refl _) ι), AgE ε (h.toModel₂ H)
def EPu : Prop := RR → ∀ a ε, IsEps a ε → (∀ x (M : LocalFieldModel x), ArtinMapAgrees a M) → ∀ x (M : LocalFieldModel x), AgE ε M
def LLa : Prop := RR → ∀ (a : ArtinMapFamily) (r : Rec) x (M : LocalFieldModel x), ArtinMapAgrees a M → AgR r M →
    (∀ n (σ τ : Irr x n), σ.Iso τ ↔ (r x n σ).Iso (r x n τ)) ∧
    (∀ n (V : WD x n), ∃ σ, (r x n σ).Iso V) ∧
    (∀ n (σ : Irr x n) ω, σ.IsCentralCharacter ω → ∀ w, ((r x n σ).ρ w).det = ω (a x w)) ∧
    (∀ n (σ τ : Irr x n) (χ : x.Kˣ →* ℂˣ), Continuous χ → σ.IsDetCharacterTwist χ τ → ∃ X : GL (Fin n) ℂ, (r x n τ).N * X.val = X.val * (r x n σ).N ∧
      ∀ w, (r x n τ).ρ w * X.val = (χ (a x w) : ℂ) • (X.val * (r x n σ).ρ w)) ∧
    (∀ n (σ τ : Irr x n), σ.IsDual τ → (r x n σ).IsDual (r x n τ)) ∧
    (∀ n (σ : Irr x n), 0 < n → (σ.SC ↔ (r x n σ).Irr))
def LLb : Prop := RR → ∀ (ε : EpsilonFactorFunction) (r : Rec) x (M : LocalFieldModel x), AgE ε M → AgR r M →
    (∀ (D : Ms x) n m (σ : Irr x n) (τ : Irr x m) (U U' : WD x (n * m)) Φ, 0 < m → σ.Generic → τ.Generic →
      (r x n σ).IsTensorProductWD (r x m τ) U → U.IsDual U' → deg Φ = -1 → HasLocalLAndEpsilonFactors D σ τ (U.WeilDeligneLFactorInv Φ) (U'.WeilDeligneLFactorInv Φ) (U.eps ε Φ D.ψ)) ∧
    (∀ m n k (σ : Irr x m) (τ : Irr x n), 0 < m → σ.SC → IsQuotientOfInduced (fun _ : Fin (k + 1) => σ) (fun i => i - k / 2) τ →
      (r x m σ).IsSpecialTwist k (r x n τ)) ∧
    (∀ n k (d : Fin k → ℕ) (σ : ∀ i, Irr x (d i)) (t : Fin k → ℝ) (τ : Irr x n), Antitone t →
      (∀ i, (r x _ (σ i)).IsEssentiallyDiscreteParameter (t i)) → IsQuotientOfInduced σ 0 τ → WD.IsSum (fun i => r x _ (σ i)) 0 (r x n τ))
section weak
open AutomorphicRepresentationsGL AutomorphicComparison WeilDeligneTheory
structure IsWeakReciprocity (pt : Pt) (r : ∀ n, Rp (GLv (Fin n) pt.v) → Par pt) : Prop where
  iso : ∀ n ρ ρ', Rp.Good ρ → IsIsomorphicRep ρ ρ' → r n ρ = r n ρ'
  inj : ∀ n ρ ρ', Rp.Good ρ → Rp.Good ρ' → r n ρ = r n ρ' → IsIsomorphicRep ρ ρ'
  dim : ∀ n ρ, Rp.Good ρ → parameterDim (r n ρ) = n
  surj : ∀ n (φ : Par pt), parameterDim φ = n → ∃ ρ, Rp.Good ρ ∧ r n ρ = φ
  gl1 : ∀ χ : pt.Kˣ →* ℂˣ, Continuous χ → r 1 (twC (AutomorphicRepresentationsGL.triv _) (χ.comp GeneralLinearGroup.det)) = parameterOfQuasicharacter pt χ
  sc : ∀ n ρ, 0 < n → Rp.Good ρ → (SCusp ρ ↔ ∃ a t, r n ρ = {((a, 0), t)})
  pairE : ∀ n m ρ ρ' ψ P Pd ε, m < n → SC ρ → SC ρ' → GoodPsi pt ψ → AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε →
    ∀ s, ε s = epsPsi pt ψ (tenP (r n ρ) (r m ρ')) s
  seg : ∀ m n σ k Δ a (t : ℝ), IsSeg σ k Δ → r m σ = {((a, 0), t)} → r n Δ = {((a, k), t)}
  lang : ∀ n (β : SymplecticTransfer.Blocks n) (d : Fin β.r → ℕ) (π : ∀ i, Rp (GLv (Fin (d i)) pt.v)) (f : ∀ i, β.B i ≃ Fin (d i))
    (a : Fin β.r → IrrF pt × ℝ) ρ, (∀ i, (π i).Good ∧ r _ (π i) = {a i}) → (Antitone fun i => (a i).2) → Rp.Good ρ →
    AutomorphicComparison.Quo (AutomorphicComparison.ParabolicInducedSpace β (fun i => reidx (f i) (π i)) 0) ρ → r n ρ = ∑ i, {a i}
def UNa : Prop := ∀ pt, (∀ r r', IsWeakReciprocity pt r → IsWeakReciprocity pt r' → ∀ n ρ, Rp.Good ρ → r n ρ = r' n ρ) ∧
  ∀ R, IsRec pt R → IsWeakReciprocity pt fun n => R (Fin n)
open Classical in
def LocalFieldModel.rb (M : LocalFieldModel x) (r : Rec) (n : ℕ) (ρ : Rp (GLv (Fin n) M.pt.v)) : Par M.pt :=
  if h : ∃ σ : Irr x n, IsIsomorphicRep (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp) ρ then M.par (r x n h.choose) else 0
def LLCParameterWellDefined : Prop := ∀ a ε r, IsLocalLanglandsCorrespondence a ε r → ∀ x (M : LocalFieldModel x) n (σ : Irr x n) ρ, IsIsomorphicRep (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp) ρ →
  M.rb r n ρ = M.par (r x n σ)
def UNb : Prop := ∀ a ε r, IsLocalLanglandsCorrespondence a ε r → ∀ x (M : LocalFieldModel x), ArtinMapAgrees a M → AgE ε M → IsWeakReciprocity M.pt (M.rb r)
end weak
end LocalCorrespondence
end
end
section
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCorrespondence
namespace EpsilonInductivity
variable {x : LF} {n : ℕ}

theorem up_self (ι : Qb →+* x.Kb) : (Ext.self x).up ι = ι := RingHom.ext fun _ => rfl

theorem mem_D (h5 : GaloisDecompositionGroupIso) {pt c} {ι : Qb →+* x.Kb} (h : Pre x pt c ι) (g : CharactersWithLocalConditions.G) :
    g ∈ pt.D ↔ ∃ γ : x.Kb ≃ₐ[x.K] x.Kb, ∀ z, ι (g z) = γ (ι z) := by
  obtain ⟨res, hr, -, -⟩ := h5 x pt c ι h
  constructor
  · intro hg
    refine ⟨res.symm ⟨g, hg⟩, fun z => ?_⟩
    rw [← hr, MulEquiv.apply_symm_apply]
  · rintro ⟨γ, hγ⟩
    have : g = (res γ : CharactersWithLocalConditions.G) := AlgEquiv.ext fun z => ι.injective ((hγ z).trans (hr γ z).symm)
    rw [this]
    exact (res γ).2

theorem D_eq (h5 : GaloisDecompositionGroupIso) {pt pt' c c'} {ι : Qb →+* x.Kb} (h : Pre x pt c ι) (h' : Pre x pt' c' ι) : pt.D = pt'.D :=
  Subgroup.ext fun g => (mem_D h5 h g).trans (mem_D h5 h' g).symm

theorem th_eq (M M' : LocalFieldModel x) (hι : M.ι = M'.ι) (w : x.W) : (M.θ w : CharactersWithLocalConditions.G) = M'.θ w :=
  AlgEquiv.ext fun z => M.ι.injective ((M.eq w z).trans (by rw [hι, M'.eq w z]))

theorem model_character_eq_of_embedding_eq (M M' : LocalFieldModel x) (hι : M.ι = M'.ι) (hW : M.pt.W = M'.pt.W) (t : x.W → ℂ) : M.ch t = M'.ch t := by
  funext g
  unfold LocalFieldModel.ch WeilDeligneTheory.subgroupExtendByZero₃
  by_cases hg : g ∈ M.pt.W
  · have hg' : g ∈ M'.pt.W := hW ▸ hg
    rw [dif_pos hg, dif_pos hg']
    refine congrArg t (M'.θ.injective ?_)
    rw [MulEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [← th_eq M M' hι, MulEquiv.apply_symm_apply]
  · have hg' : g ∉ M'.pt.W := hW ▸ hg
    rw [dif_neg hg, dif_neg hg']

theorem e0_le (h3 : EXc) (K : EpsilonFactorProperties) (M M' : LocalFieldModel x) (hι : M.ι = M'.ι) (hL : M.pt.IsLocalExtension M'.pt) (hD : M.pt.D = M'.pt.D)
    (ψ : AddChar x.K Circle) (hc : Continuous ψ) (hn : ψ ≠ 1) (V : WD x n) : M.e0 ψ V.tr = M'.e0 ψ V.tr := by
  obtain ⟨f, hf, -⟩ := WeilDeligneTheory.F.ext _ _ hL
  have hcc := (h3 x x (Ext.self x) M M' hL (fun z => by rw [← hι]; rfl)).1 f hf
  have G0 := K.good x M' ψ hc hn
  have hp : AutomorphicRepresentationsGL.Ld.pψ (LocalLanglandsCorrespondence.tr.eqv hL hD hf) (AutomorphicRepresentationsGL.Ld.pψ M'.c ψ) = AutomorphicRepresentationsGL.Ld.pψ M.c ψ :=
    DFunLike.ext _ _ fun a => congrArg ψ (hcc a).symm
  have e := LocalLanglandsCorrespondence.tr.eps_e hL hD hf _ G0 (K.isCh x M' n V)
  rw [hp] at e
  change WeilDeligneTheory.deligneEpsilon M.pt _ _ (M.ch V.tr) = WeilDeligneTheory.deligneEpsilon M'.pt _ _ (M'.ch V.tr)
  rw [model_character_eq_of_embedding_eq M M' hι (LocalLanglandsCorrespondence.tr.W_eq hL hD)]
  exact e

theorem e0_same (h2 : EXz) (h3 : EXc) (h4 : WeilGroupIso) (h5 : GaloisDecompositionGroupIso) (K : EpsilonFactorProperties) (M M' : LocalFieldModel x) (hι : M.ι = M'.ι)
    (ψ : AddChar x.K Circle) (hc : Continuous ψ) (hn : ψ ≠ 1) (V : WD x n) : M.e0 ψ V.tr = M'.e0 ψ V.tr := by
  have p' : Pre x M'.pt M'.c ((Ext.self x).up M.ι) := by rw [up_self, hι]; exact M'.pre
  obtain ⟨z, c', l1, l2, hD, hz, -⟩ := h2 x x (Ext.self x) M.pt M.c M.ι M'.pt M'.c M.pre p'
  rw [up_self] at hz
  have d1 : M.pt.D = z.D := D_eq h5 M.pre hz
  exact (e0_le h3 K M (hz.toModel₂ h4) rfl l1 d1 ψ hc hn V).trans
    (e0_le h3 K M' (hz.toModel₂ h4) hι.symm l2 hD ψ hc hn V).symm

section
open WeilDeligneTheory WeilDeligneTheory.A AutomorphicRepresentationsGL.Ld
variable {a b : Pt} {s : CharactersWithLocalConditions.G} {σ : a.k ≃+* b.k} {F : a.K ≃+* b.K}
theorem sd_map (t : Tp a b s σ F) {ψ} (g : GoodPsi b ψ) : (sd b ψ).map F.symm = sd a (pψ F ψ) := by
  have : BorelSpace a.K := ⟨rfl⟩
  have h1 := psi'.sd _ _ g
  have h2 := psi'.sd _ _ (transport_goodPsi t g)
  have := transport_isAddHaarMeasure t h1.1
  have := h2.1
  have k : ∀ μ : Measure a.K, μ.IsAddHaarMeasure → μ a.O ≠ ⊤ := fun μ _ => (WeilDeligneTheory.F.compact_O a.v).measure_lt_top.ne
  refine SymplecticTransfer.addHaar_unique _ _ (B := a.O) ((ENNReal.toReal_eq_toReal_iff' (k _ ‹_›) (k _ ‹_›)).1 ?_)
    ((WeilDeligneTheory.F.open_le a.v 0).measure_ne_zero _ ⟨0, by simp⟩) (k _ ‹_›)
  exact (tO t _).trans (h1.2.trans (by rw [← transport_addChar_conductor t, ← tq t]; exact h2.2.symm))
end

theorem e0_mv (h1 : PremodelTransport) (h4 : WeilGroupIso) (K : EpsilonFactorProperties) (M : LocalFieldModel x) (ι' : Qb →+* x.Kb)
    (ψ : AddChar x.K Circle) (hc : Continuous ψ) (hn : ψ ≠ 1) (V : WD x n) :
    ∃ M₁ : LocalFieldModel x, M₁.ι = ι' ∧ M.e0 ψ V.tr = M₁.e0 ψ V.tr := by
  obtain ⟨pt', s, σ, F, t, hs, hp⟩ := h1 x M.pt M.c M.ι ι' M.pre
  refine ⟨hp.toModel₂ h4, rfl, ?_⟩
  have th : ∀ w : x.W, (((hp.toModel₂ h4).θ w : (hp.toModel₂ h4).pt.W) : CharactersWithLocalConditions.G) = s * M.θ w * s⁻¹ := fun w =>
    AlgEquiv.ext fun z => ι'.injective (by
      refine ((hp.toModel₂ h4).eq w z).trans ?_
      change w.1.1 (ι' z) = ι' (s ((M.θ w : CharactersWithLocalConditions.G) (s⁻¹ z)))
      rw [← hs, M.eq, hs]
      exact congrArg (fun u => w.1.1 (ι' u)) (AlgEquiv.apply_symm_apply s z).symm)
  have hch : (hp.toModel₂ h4).ch V.tr = AutomorphicRepresentationsGL.Ld.cj s (M.ch V.tr) := by
    funext g
    unfold AutomorphicRepresentationsGL.Ld.cj LocalFieldModel.ch WeilDeligneTheory.subgroupExtendByZero₃
    by_cases hg : g ∈ pt'.W
    · have hg' : s⁻¹ * g * s ∈ M.pt.W := (AutomorphicRepresentationsGL.Ld.tW t).1 hg
      rw [dif_pos (show g ∈ (hp.toModel₂ h4).pt.W from hg), dif_pos hg']
      refine congrArg V.tr (M.θ.injective ?_)
      rw [MulEquiv.apply_symm_apply]
      apply Subtype.ext
      have := th ((hp.toModel₂ h4).θ.symm ⟨g, hg⟩)
      rw [MulEquiv.apply_symm_apply] at this
      change g = _ at this
      change _ = s⁻¹ * g * s
      refine Eq.trans ?_ (congrArg (fun u => s⁻¹ * u * s) this).symm
      simp [mul_assoc]
    · rw [dif_neg (show g ∉ (hp.toModel₂ h4).pt.W from hg), dif_neg (mt (AutomorphicRepresentationsGL.Ld.tW t).2 hg)]
  have G0 : WeilDeligneTheory.GoodPsi pt' (AutomorphicRepresentationsGL.Ld.pψ (F.symm.trans M.c) ψ) := K.good x (hp.toModel₂ h4) ψ hc hn
  have hq : AutomorphicRepresentationsGL.Ld.pψ F (AutomorphicRepresentationsGL.Ld.pψ (F.symm.trans M.c) ψ) = AutomorphicRepresentationsGL.Ld.pψ M.c ψ :=
    DFunLike.ext _ _ fun a => congrArg ψ (congrArg M.c (F.symm_apply_apply a))
  have e := AutomorphicRepresentationsGL.Ld.transport_epsilon_character ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.deligne41 t G0 (WeilDeligneTheory.psi'.sd _ _ G0).1 (K.isCh x M n V)
  rw [sd_map t G0, hq] at e
  exact e.symm.trans (by rw [← hch]; rfl)
end EpsilonInductivity

theorem ei (h1 : PremodelTransport) (h2 : EXz) (h3 : EXc) (h4 : WeilGroupIso) (h5 : GaloisDecompositionGroupIso) (K : EpsilonFactorProperties) : EpsilonModelIndependence := by
  intro x M M' ψ n V hc hn
  obtain ⟨M₁, hι, e⟩ := EpsilonInductivity.e0_mv h1 h4 K M M'.ι ψ hc hn V
  exact e.trans (EpsilonInductivity.e0_same h2 h3 h4 h5 K M₁ M' hι ψ hc hn V)
end LocalCorrespondence
end
end
section
open NumberField MeasureTheory LocalCorrespondence LocalCorrespondence.LF
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCorrespondence
namespace SelfDualMeasureBoxes
open SymplecticTransfer
variable {x : LF}
theorem ball_eq {ψ : AddChar x.K Circle} {c : ℤ} (h : LocalHarmonicAnalysis.WeilRepresentationPresentation.Cond (F := x.F) (v := x.v) ψ c) :
    {b : x.K | ∀ a : x.K, ‖a‖ ≤ 1 → ψ (a * b) = 1} = {b | ‖b‖ ≤ qv x.v ^ c} := by
  ext b
  constructor
  · intro hb
    by_contra l
    have l' : qv x.v ^ c < ‖b‖ := not_le.1 l
    have b0 : b ≠ 0 := by
      rintro rfl
      rw [norm_zero] at l'
      exact absurd l' (not_lt.2 (zpow_pos (residueCard_pos₃ x.v) c).le)
    obtain ⟨k, hk⟩ := exists_norm_zpow b0
    obtain ⟨y, a, e⟩ := h.2
    have hck : c + 1 ≤ k := by
      rw [hk] at l'
      exact (zpow_lt_zpow_iff_right₀ (one_lt_residueCard₇ x.v)).1 l'
    refine e ?_
    have := hb (y / b) (by
      rw [norm_div, div_le_one (norm_pos_iff.2 b0), hk]
      exact a.trans (zpow_le_zpow_right₀ (one_lt_residueCard₇ x.v).le hck))
    rwa [div_mul_cancel₀ _ b0] at this
  · intro hb a ha
    refine h.1 _ ?_
    rw [norm_mul]
    calc ‖a‖ * ‖b‖ ≤ 1 * ‖b‖ := by gcongr
      _ ≤ _ := by rw [one_mul]; exact hb
theorem selfDualVolume_pos {ψ : AddChar x.K Circle} {c : ℤ} (h : LocalHarmonicAnalysis.WeilRepresentationPresentation.Cond (F := x.F) (v := x.v) ψ c) :
    0 < AutomorphicRepresentationsGL.selfDualVolume₂ (K := x.F) (v := x.v) ψ := by
  have e := LocalHarmonicAnalysis.RankinSelbergGammaFactors.selfDualVolume_sq_mul_zpow h
  have n0 : 0 ≤ AutomorphicRepresentationsGL.selfDualVolume₂ (K := x.F) (v := x.v) ψ := Real.rpow_nonneg (Real.sSup_nonneg (by
    rintro _ ⟨y, rfl, -⟩; exact norm_nonneg _)) _
  refine lt_of_le_of_ne n0 fun z => ?_
  rw [← z] at e
  simp at e
theorem smul_self {ψ : AddChar x.K Circle} {k : ℤ} (h : LocalHarmonicAnalysis.WeilRepresentationPresentation.Cond (F := x.F) (v := x.v) ψ k) (c : NNReal) :
    (c • localFieldHaar x.v : Measure x.K) {a | ‖a‖ ≤ 1} * (c • localFieldHaar x.v : Measure x.K) {b | ∀ a, ‖a‖ ≤ 1 → ψ (a * b) = 1} =
      ENNReal.ofReal ((c : ℝ) ^ 2 * qv x.v ^ k) := by
  have q0 := zpow_pos (residueCard_pos₃ x.v) k
  rw [ball_eq h]
  have a1 : localFieldHaar x.v {a | ‖a‖ ≤ 1} = 1 := localVolume_unitBall
  have a2 : localFieldHaar x.v {b | ‖b‖ ≤ qv x.v ^ k} = ENNReal.ofReal (qv x.v ^ k) := localVolume_ball k
  simp only [Measure.smul_apply, a1, a2, ENNReal.smul_def, smul_eq_mul, mul_one]
  rw [ENNReal.ofReal_mul (by positivity), pow_two, ENNReal.ofReal_mul (NNReal.coe_nonneg c), ENNReal.ofReal_coe_nnreal, mul_assoc]
theorem exists_nnreal_eq_selfDualVolume (D : Ms x) : ∃ c : NNReal, (c : ℝ) = AutomorphicRepresentationsGL.selfDualVolume₂ (K := x.F) (v := x.v) D.ψ ∧
    D.dx = c • localFieldHaar x.v := by
  obtain ⟨k, a, b⟩ := exists_conductor (F := x.F) (v := x.v) D.ψ D.cont D.ne
  have h : LocalHarmonicAnalysis.WeilRepresentationPresentation.Cond (F := x.F) (v := x.v) D.ψ k := ⟨a, b⟩
  have _ : D.dx.IsAddHaarMeasure := D.haar
  have _ : BorelSpace x.K := ⟨rfl⟩
  obtain ⟨c, -, e⟩ := addHaar_eq_smul D.dx (localFieldHaar x.v)
  have s := D.self
  rw [e, smul_self h] at s
  have q0 := zpow_pos (residueCard_pos₃ x.v) k
  have s' : (c : ℝ) ^ 2 * qv x.v ^ k = 1 := (ENNReal.ofReal_eq_one).1 s
  have t := LocalHarmonicAnalysis.RankinSelbergGammaFactors.selfDualVolume_sq_mul_zpow h
  have u : (c : ℝ) ^ 2 = AutomorphicRepresentationsGL.selfDualVolume₂ (K := x.F) (v := x.v) D.ψ ^ 2 := mul_right_cancel₀ q0.ne' (s'.trans t.symm)
  exact ⟨c, (sq_eq_sq₀ c.2 (selfDualVolume_pos h).le).1 u, e⟩
theorem pi_smul {ι : Type} [Fintype ι] (c : NNReal) :
    (Measure.pi fun _ : ι => (c • localFieldHaar x.v : Measure x.K)) =
      (c ^ Fintype.card ι) • Measure.pi fun _ : ι => (localFieldHaar x.v : Measure x.K) := by
  refine Measure.pi_eq (μ := fun _ : ι => (c • localFieldHaar x.v : Measure x.K)) fun s hs => ?_
  rw [Measure.smul_apply, Measure.pi_pi]
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, ENNReal.coe_pow]
theorem int_pi (D : Ms x) {ι : Type} [Fintype ι] (f : (ι → x.K) → ℂ) :
    (∫ u, f u ∂Measure.pi fun _ => D.dx) = (AutomorphicRepresentationsGL.selfDualVolume₂ (K := x.F) (v := x.v) D.ψ ^ Fintype.card ι : ℝ) *
      ∫ u, f u ∂Measure.pi fun _ : ι => (localFieldHaar x.v : Measure x.K) := by
  obtain ⟨c, e, h⟩ := exists_nnreal_eq_selfDualVolume D
  rw [h, pi_smul, integral_smul_nnreal_measure, ← e, NNReal.smul_def, Complex.real_smul]
  simp
theorem ex_haar {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G) [CompactSpace H]
    [MeasurableSpace H] [BorelSpace H] : ∃ μ : Measure H, μ.IsHaarMeasure := ⟨Measure.haar, inferInstance⟩
theorem exists_haarMeasure_maximalCompact : ∃ dk : ∀ m, Measure (RamanujanSelberg.KO x.v m), ∀ m, (dk m).IsHaarMeasure := by
  have key : ∀ m, ∃ μ : Measure (RamanujanSelberg.KO x.v m), μ.IsHaarMeasure := fun m => by
    have _ : CompactSpace (RamanujanSelberg.KO x.v m) := by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact compactSpace_localIntegralGL
    have _ : BorelSpace (RamanujanSelberg.KO x.v m) := ⟨rfl⟩
    exact ex_haar _
  choose dk h using key
  exact ⟨dk, h⟩
def curryE (j m : ℕ) : (Fin j × Fin m → x.K) ≃ₜ+ (Fin j → Fin m → x.K) where
  toFun u a b := u (a, b)
  invFun u p := u p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
theorem box_spec (j m : ℕ) : (normalizedAddHaar (Fin j → Fin m → AdelicSymplecticBasics.Fv x.F x.v) {u | ∀ a b, ‖u a b‖ ≤ 1}).IsAddHaarMeasure ∧
    normalizedAddHaar (Fin j → Fin m → AdelicSymplecticBasics.Fv x.F x.v) {u | ∀ a b, ‖u a b‖ ≤ 1} {u | ∀ a b, ‖u a b‖ ≤ 1} = 1 := by
  have _ : BorelSpace (Fin j → Fin m → AdelicSymplecticBasics.Fv x.F x.v) := ⟨rfl⟩
  have e : {u : Fin j → Fin m → AdelicSymplecticBasics.Fv x.F x.v | ∀ a b, ‖u a b‖ ≤ 1} = Metric.closedBall 0 1 := by
    ext u
    simp only [Set.mem_ofPred_eq, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  rw [e]
  exact normalizedAddHaar_spec (isCompact_closedBall _ _) le_rfl (by
    rw [(IsUltrametricDist.isOpen_closedBall _ one_ne_zero).interior_eq]; exact ⟨0, by simp⟩)
theorem int_box (j m : ℕ) (g : (Fin j → Fin m → AdelicSymplecticBasics.Fv x.F x.v) → ℂ) :
    (∫ u, g (curryE (x := x) j m u) ∂Measure.pi fun _ => (localFieldHaar x.v : Measure x.K)) =
      ∫ u, g u ∂normalizedAddHaar _ {u | ∀ a b, ‖u a b‖ ≤ 1} := by
  have _ : BorelSpace (Fin j → Fin m → AdelicSymplecticBasics.Fv x.F x.v) := ⟨rfl⟩
  have _ : BorelSpace x.K := ⟨rfl⟩
  obtain ⟨h1, h2⟩ := box_spec (x := x) j m
  have hc : MeasurableSet {u : Fin j → Fin m → AdelicSymplecticBasics.Fv x.F x.v | ∀ a b, ‖u a b‖ ≤ 1} := by
    have e : {u : Fin j → Fin m → AdelicSymplecticBasics.Fv x.F x.v | ∀ a b, ‖u a b‖ ≤ 1} = Metric.closedBall 0 1 := by
      ext u
      simp only [Set.mem_ofPred_eq, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    rw [e]; exact Metric.isClosed_closedBall.measurableSet
  refine (AutomorphicRepresentationsGL.Ld.map_eq_and_integral_comp_of_measure_preimage (curryE (x := x) j m) hc ?_ (by rw [h2]; simp) (by rw [h2]; simp) g).2
  rw [h2]
  have := pi_box (v := x.v) (ι := Fin j × Fin m) fun _ => 0
  simp only [zpow_zero, Finset.sum_const_zero, ENNReal.ofReal_one] at this
  refine Eq.trans (congrArg _ ?_) this
  ext u
  simp [curryE, Prod.forall]
end SelfDualMeasureBoxes
open SelfDualMeasureBoxes SymplecticTransfer
theorem jacquet_piatetskiShapiro_first_statement : JPm := by
  intro x D
  refine ⟨fun j m f => ?_, fun n φ => ?_⟩
  · have e := int_pi D f
    have g := int_box (x := x) j m fun u => f fun p => u p.1 p.2
    rw [e, ← g, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rfl
  · funext b
    have e := int_pi D fun a => φ a * (D.ψ (a ⬝ᵥ b) : ℂ)
    simp only [Fintype.card_fin] at e
    rw [hat, e, AutomorphicRepresentationsGL.hat, vectorVolume_eq_pi]
theorem local_langlands_aux_statement_holds : MsE := by
  intro x
  refine ⟨QuaternionJacquetLanglands.HolomorphicFormsSubspace.exists_psi x.v, fun ψ hc h1 => ?_⟩
  obtain ⟨k, a, b⟩ := exists_conductor (F := x.F) (v := x.v) ψ hc h1
  have h : LocalHarmonicAnalysis.WeilRepresentationPresentation.Cond (F := x.F) (v := x.v) ψ k := ⟨a, b⟩
  have p := selfDualVolume_pos h
  obtain ⟨π, hπ⟩ := WeilDeligneTheory.F.ex_pi x.v
  obtain ⟨dk, hk⟩ := exists_haarMeasure_maximalCompact (x := x)
  have _ : BorelSpace x.K := ⟨rfl⟩
  let c : NNReal := ⟨AutomorphicRepresentationsGL.selfDualVolume₂ (K := x.F) (v := x.v) ψ, p.le⟩
  have c0 : c ≠ 0 := fun z => p.ne' (congrArg NNReal.toReal z)
  have hh : (c • localFieldHaar x.v : Measure x.K).IsAddHaarMeasure := Measure.IsAddHaarMeasure.nnreal_smul _ c0
  refine ⟨@Ms.mk x ψ hc h1 (c • localFieldHaar x.v) hh ?_ π (WeilDeligneTheory.F.completion_ord_eq_iff.1 hπ) dk hk, rfl⟩
  rw [smul_self h]
  have t := LocalHarmonicAnalysis.RankinSelbergGammaFactors.selfDualVolume_sq_mul_zpow h
  have : (c : ℝ) ^ 2 * qv x.v ^ k = 1 := t
  rw [this, ENNReal.ofReal_one]
end LocalCorrespondence
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Polynomial Filter LocalCorrespondence LocalCorrespondence.LF
noncomputable section
namespace LocalCorrespondence.PairFunctionalEquation
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL LocalHarmonicAnalysis.MirabolicRankinSelberg LocalHarmonicAnalysis.Ja
variable {x : LF}
theorem qc : ((SymplecticTransfer.qv x.v : ℝ) : ℂ) = (x.q : ℂ) := by
  show (((x.q : ℕ) : ℝ) : ℂ) = _
  simp
theorem quot_eq {P : ℂ[X]} {Ψ e : ℂ → ℂ} : LocalCorrespondence.Quot x (AutomorphicRepresentationsGL.evq x.v P) Ψ e ↔ AutomorphicRepresentationsGL.Quot x.v P Ψ e := by
  simp only [LocalCorrespondence.Quot, AutomorphicRepresentationsGL.Quot, LocalFactorsTheory.IsLaurentPolynomialInPower, AutomorphicRepresentationsGL.evq, qc]
theorem exists_qPow_eq_of_ne_zero {y : ℂ} (h : y ≠ 0) : ∃ s, Xs x.v s = y := by
  have l : Complex.log ((SymplecticTransfer.qv x.v : ℝ) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_log (SymplecticTransfer.residueCard_pos₃ _).le]
    exact Complex.ofReal_ne_zero.2 (Real.log_pos (SymplecticTransfer.one_lt_residueCard₇ _)).ne'
  refine ⟨-(Complex.log y / Complex.log ((SymplecticTransfer.qv x.v : ℝ) : ℂ)), ?_⟩
  rw [Xs, Complex.cpow_def_of_ne_zero qc0, neg_neg, mul_div_cancel₀ _ l, Complex.exp_log h]
theorem poly_mono {P Q : ℂ[X]} {A B : ℂ} {u w : ℕ} (hP : P.eval 0 = 1) (hQ : Q.eval 0 = 1) (hA : A ≠ 0)
    (h : _root_.Polynomial.C A * (X ^ u * Q) = _root_.Polynomial.C B * (X ^ w * P)) : u = w ∧ A = B ∧ P = Q := by
  have c := fun d => congrArg (fun r => coeff r d) h
  simp only [coeff_C_mul, coeff_X_pow_mul'] at c
  have p0 : P.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero, hP]
  have q0 : Q.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero, hQ]
  have hu := c u
  have hw := c w
  have e : u = w := by
    rcases lt_trichotomy u w with l | l | l
    · simp [not_le.2 l, q0, hA] at hu
    · exact l
    · have : B = 0 := by simpa [l, not_le.2 l, p0] using hw.symm
      subst this
      simp [q0, hA] at hu
  subst e
  have ab : A = B := by simpa [p0, q0] using hu
  subst ab
  exact ⟨rfl, rfl, (mul_left_cancel₀ (pow_ne_zero u X_ne_zero) (mul_left_cancel₀ (C_ne_zero.2 hA) h)).symm⟩
theorem eq_of_monomial_mul_eval_eq {P Q : ℂ[X]} {A B : ℂ} {i j : ℤ} (hP : P.eval 0 = 1) (hQ : Q.eval 0 = 1) (hA : A ≠ 0)
    (h : ∀ y : ℂ, y ≠ 0 → A * y ^ i * Q.eval y = B * y ^ j * P.eval y) : i = j ∧ A = B ∧ P = Q := by
  obtain ⟨u, hu⟩ : ∃ u : ℕ, (u : ℤ) = i + (|i| + |j|) :=
    ⟨(i + (|i| + |j|)).toNat, Int.toNat_of_nonneg (by have := neg_abs_le i; have := abs_nonneg j; omega)⟩
  obtain ⟨w, hw⟩ : ∃ w : ℕ, (w : ℤ) = j + (|i| + |j|) :=
    ⟨(j + (|i| + |j|)).toNat, Int.toNat_of_nonneg (by have := neg_abs_le j; have := abs_nonneg i; omega)⟩
  have e : _root_.Polynomial.C A * (X ^ u * Q) = _root_.Polynomial.C B * (X ^ w * P) := by
    refine eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun y hy => ?_)
    have y0 : y ≠ 0 := hy
    show eval y _ = eval y _
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    have a : y ^ u = y ^ i * y ^ (|i| + |j|) := by rw [← zpow_natCast, hu, zpow_add₀ y0]
    have b : y ^ w = y ^ j * y ^ (|i| + |j|) := by rw [← zpow_natCast, hw, zpow_add₀ y0]
    rw [a, b]
    linear_combination y ^ (|i| + |j|) * h y y0
  obtain ⟨a, b, c⟩ := poly_mono hP hQ hA e
  exact ⟨by omega, b, c⟩
theorem exists_monomial_of_La_of_ne_zero {e : ℂ → ℂ} (h : La x.v e) (z : ∀ s, e s ≠ 0) :
    ∃ (a : ℂ) (i : ℤ), a ≠ 0 ∧ ∀ s, e s = a * Xs x.v s ^ i := by
  obtain ⟨p, N, h⟩ := h
  have nz : ∀ y : ℂ, y ≠ 0 → p.eval y ≠ 0 := fun y y0 => by
    obtain ⟨s, rfl⟩ := exists_qPow_eq_of_ne_zero (x := x) y0
    rw [← h]; exact mul_ne_zero (z s) (pow_ne_zero _ (residueCardNegPow_ne_zero s))
  have p0 : p ≠ 0 := by rintro rfl; exact nz 1 one_ne_zero eval_zero
  obtain ⟨r, hr, d⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p p0 0
  rw [C_0, sub_zero] at hr d
  have dg : r.degree = 0 := by
    by_contra c
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root r c
    by_cases y0 : y = 0
    · subst y0; exact d (X_dvd_iff.2 (by rw [coeff_zero_eq_eval_zero]; exact hy))
    · exact nz y y0 (by rw [hr, eval_mul, hy.eq_zero, mul_zero])
  obtain ⟨c, rfl⟩ : ∃ c, r = _root_.Polynomial.C c := ⟨_, eq_C_of_degree_eq_zero dg⟩
  have c0 : c ≠ 0 := by rintro rfl; simp at dg
  refine ⟨c, (rootMultiplicity 0 p : ℤ) - N, c0, fun s => ?_⟩
  have := h s
  have x0 := residueCardNegPow_ne_zero (v := x.v) s
  rw [hr] at this
  simp only [eval_mul, eval_pow, eval_X, eval_C] at this
  rw [zpow_sub₀ x0, zpow_natCast, zpow_natCast, eq_comm, mul_div_assoc', div_eq_iff (pow_ne_zero _ x0), this, mul_comm]
theorem exists_laurent_mul_eq_of_generators {𝓘 : Set (ℂ → ℂ)} {P Q : ℂ[X]} (G : AutomorphicRepresentationsGL.GeneratesLFactorIdeal x.v 𝓘 P) (G' : AutomorphicRepresentationsGL.GeneratesLFactorIdeal x.v 𝓘 Q) :
    ∃ f, La x.v f ∧ ∀ s, f s * P.eval (Xs x.v s) = Q.eval (Xs x.v s) := by
  have a := span_quot G
    { carrier := {e | ∃ f, La x.v f ∧ ∀ s, f s * P.eval (Xs x.v s) = e s * Q.eval (Xs x.v s)}
      zero_mem' := ⟨_, isLaurentPolynomialIn_const 0, by simp⟩
      add_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.add c, fun s => by simp [add_mul, b, d]⟩
      smul_mem' := fun c e ⟨_, a, b⟩ => ⟨_, (isLaurentPolynomialIn_const c).mul a, fun s => by simp [mul_assoc, b]⟩ } fun Ψ m e q => by
    obtain ⟨e₂, q₂⟩ := G'.2.1 Ψ m
    obtain ⟨l, a⟩ := quot_iff.1 q
    obtain ⟨l₂, b⟩ := quot_iff.1 q₂
    refine ⟨e₂, l₂, congrFun (La.ext (l₂.mul (isLaurentPolynomialIn_eval P)) (l.mul (isLaurentPolynomialIn_eval Q)) ((a.and b).mono fun s c => ?_))⟩
    simp only [c.1, c.2]; ring
  obtain ⟨f, b, c⟩ := a
  exact ⟨f, b, fun s => by simpa using c s⟩
theorem lFactor_generator_unique {𝓘 : Set (ℂ → ℂ)} {P Q : ℂ[X]} (G : AutomorphicRepresentationsGL.GeneratesLFactorIdeal x.v 𝓘 P) (G' : AutomorphicRepresentationsGL.GeneratesLFactorIdeal x.v 𝓘 Q) : P = Q := by
  obtain ⟨f, a, b⟩ := exists_laurent_mul_eq_of_generators G G'
  obtain ⟨g, c, d⟩ := exists_laurent_mul_eq_of_generators G' G
  have P0 : P ≠ 0 := by rintro rfl; have := G.1; simp at this
  have u : f * g = 1 := La.ext (a.mul c) (isLaurentPolynomialIn_const 1) ((poly_ev (v := x.v) P0).mono fun s p =>
    mul_right_cancel₀ p (by simp only [Pi.mul_apply, Pi.one_apply]; linear_combination g s * b s + d s))
  obtain ⟨k, i, k0, h⟩ := mono_of a c fun s => congrFun u s
  refine (eq_of_monomial_mul_eval_eq (A := 1) (B := k) (i := 0) (j := i) G.1 G'.1 one_ne_zero fun y y0 => ?_).2.2
  obtain ⟨s, rfl⟩ := exists_qPow_eq_of_ne_zero (x := x) y0
  rw [zpow_zero, mul_one, one_mul, ← b s, h s, show -((i : ℂ) * s) = (i : ℂ) * -s by ring, Complex.cpow_int_mul]
  rfl
theorem gen_of {𝓘 : Set ((ℂ → ℂ) × (ℂ → ℂ))} {P Pd : ℂ[X]} {ε : ℂ → ℂ} (p0 : P.eval 0 = 1)
    (h : _root_.LocalCorrespondence.HasLocalFactors x 𝓘 (AutomorphicRepresentationsGL.evq x.v P) (AutomorphicRepresentationsGL.evq x.v Pd) ε) : AutomorphicRepresentationsGL.GeneratesLFactorIdeal x.v (_root_.Prod.fst '' 𝓘) P :=
  ⟨p0, by
    rintro _ ⟨Ψ, m, rfl⟩
    obtain ⟨e, e', a, -⟩ := h.2.2 Ψ m
    exact ⟨e, quot_eq.1 a⟩, let ⟨Ψ, a, b⟩ := h.1; ⟨Ψ, a, quot_eq.1 b⟩⟩
theorem qPow_one_sub (t : ℂ) : Xs x.v (1 - t) = ((SymplecticTransfer.qv x.v : ℝ) : ℂ)⁻¹ * (Xs x.v t)⁻¹ := by
  have a := residueCard_cpow_mul_negPow (v := x.v) t
  have b := residueCardNegPow_ne_zero (v := x.v) t
  rw [Xs, neg_sub, sub_eq_add_neg, Complex.cpow_add _ _ qc0, Complex.cpow_neg _ 1, Complex.cpow_one, eq_inv_of_mul_eq_one_left a,
    mul_comm]
theorem functionalEquation_factors_unique {𝓘 : Set ((ℂ → ℂ) × (ℂ → ℂ))} {P Pd Q Qd : ℂ[X]} {ε η : ℂ → ℂ}
    (h : _root_.LocalCorrespondence.HasLocalFactors x 𝓘 (AutomorphicRepresentationsGL.evq x.v P) (AutomorphicRepresentationsGL.evq x.v Pd) ε) (h' : _root_.LocalCorrespondence.HasLocalFactors x 𝓘 (AutomorphicRepresentationsGL.evq x.v Q) (AutomorphicRepresentationsGL.evq x.v Qd) η)
    (p0 : P.eval 0 = 1) (d0 : Pd.eval 0 = 1) (q0 : Q.eval 0 = 1) (e0 : Qd.eval 0 = 1)
    (hε : ∀ s, ε s ≠ 0) (hη : ∀ s, η s ≠ 0) : P = Q ∧ Pd = Qd ∧ ε = η := by
  have G := gen_of p0 h
  have G' := gen_of q0 h'
  obtain rfl := lFactor_generator_unique G G'
  have a := span_quot G
    { carrier := {e | La x.v (ε * e) ∧ La x.v (η * e) ∧
        ∀ s, ε s * e s * Qd.eval (Xs x.v (1 - s)) = η s * e s * Pd.eval (Xs x.v (1 - s))}
      zero_mem' := ⟨by rw [mul_zero]; exact isLaurentPolynomialIn_const 0, by rw [mul_zero]; exact isLaurentPolynomialIn_const 0, by simp⟩
      add_mem' := fun ⟨a, b, c⟩ ⟨d, e, f⟩ => ⟨by rw [mul_add]; exact a.add d, by rw [mul_add]; exact b.add e, fun s => by
        simp only [Pi.add_apply]; linear_combination c s + f s⟩
      smul_mem' := fun c e ⟨a, b, d⟩ => ⟨by rw [mul_smul_comm]; exact (isLaurentPolynomialIn_const c).mul a,
        by rw [mul_smul_comm]; exact (isLaurentPolynomialIn_const c).mul b, fun s => by
        simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * d s⟩ } (by
      rintro _ ⟨Ψ, m, rfl⟩ e q
      obtain ⟨e₁, e', a, a', b⟩ := h.2.2 Ψ m
      obtain ⟨e₂, e'', c, c', d⟩ := h'.2.2 Ψ m
      rw [quot_uniq (quot_eq.1 a) q] at b
      rw [quot_uniq (quot_eq.1 c) q] at d
      obtain ⟨l', b1⟩ := quot_iff.1 (quot_eq.1 a')
      obtain ⟨l'', b2⟩ := quot_iff.1 (quot_eq.1 c')
      have k : e' * (fun s => Qd.eval (Xs x.v s)) = e'' * (fun s => Pd.eval (Xs x.v s)) :=
        La.ext (l'.mul (isLaurentPolynomialIn_eval Qd)) (l''.mul (isLaurentPolynomialIn_eval Pd)) ((b1.and b2).mono fun s c => by
          simp only [Pi.mul_apply, c.1, c.2]; ring)
      refine ⟨?_, ?_, fun s => ?_⟩
      · rw [show ε * e = fun s => e' (1 - s) from funext fun s => (b s).symm]; exact l'.refl
      · rw [show η * e = fun s => e'' (1 - s) from funext fun s => (d s).symm]; exact l''.refl
      · have := congrFun k (1 - s)
        simp only [Pi.mul_apply] at this
        rwa [b s, d s] at this)
  obtain ⟨A, B, K⟩ := a
  rw [mul_one] at A B
  obtain ⟨a, i, a0, ha⟩ := exists_monomial_of_La_of_ne_zero A hε
  obtain ⟨b, j, b0, hb⟩ := exists_monomial_of_La_of_ne_zero B hη
  have qz : ((SymplecticTransfer.qv x.v : ℝ) : ℂ) ≠ 0 := qc0
  obtain ⟨r1, r2, r3⟩ := eq_of_monomial_mul_eval_eq (P := Pd) (Q := Qd) (A := a * ((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-i)) (B := b * ((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-j))
    (i := -i) (j := -j) d0 e0 (mul_ne_zero a0 (zpow_ne_zero _ qz)) fun y y0 => by
    obtain ⟨t, rfl⟩ := exists_qPow_eq_of_ne_zero (x := x) y0
    have := K (1 - t)
    simp only [Pi.one_apply, mul_one, sub_sub_cancel] at this
    rw [ha, hb, qPow_one_sub, mul_zpow, mul_zpow, _root_.inv_zpow', _root_.inv_zpow', _root_.inv_zpow', _root_.inv_zpow'] at this
    linear_combination this
  obtain rfl : i = j := by omega
  have : a = b := mul_right_cancel₀ (zpow_ne_zero _ qz) r2
  subst this
  exact ⟨rfl, r3, funext fun s => by rw [ha, hb]⟩
theorem sgn_eq (I : GenericInducedData) {m : ℕ} {τ : LocalCorrespondence.Irr x m} {ω : x.Kˣ →* ℂˣ} (h : τ.IsCentralCharacter ω) : AutomorphicRepresentationsGL.centralCharacterNegOne τ.rp = (ω (-1) : ℂ) := by
  have c := (I.cc x m τ ω).1 h (-1)
  have e : τ.rp.π (Matrix.GeneralLinearGroup.scalar (Fin m) (-1)) = AutomorphicRepresentationsGL.centralCharacterNegOne τ.rp • 1 :=
    Classical.epsilon_spec (p := fun c : ℂ => τ.rp.π (Matrix.GeneralLinearGroup.scalar (Fin m) (-1)) = c • 1) ⟨_, c⟩
  have := (I.good x m τ).2.1
  obtain ⟨a, a0⟩ := exists_ne (0 : τ.rp.Y)
  have k := LinearMap.congr_fun (e.symm.trans c) a
  simp only [LinearMap.smul_apply, Module.End.one_apply] at k
  exact smul_left_injective ℂ a0 k
variable {n m : ℕ} {ψ : AddChar x.K Circle} {P Pd : ℂ[X]} {ε : ℂ → ℂ}
theorem rankinSelberg_functionalEquation_of_lt {ρ : _root_.AutomorphicComparison.Rp (GG n x.v)} {ρ' : _root_.AutomorphicComparison.Rp (GG m x.v)} {Λ} (S : WhittakerFunctionalData ρ.π ψ Λ) (hm : m < n)
    (L : LEpsilonFactorsOfLt ρ ρ' ψ P Pd ε) : _root_.LocalCorrespondence.HasLocalFactors x {Ψ | ∃ W ∈ AutomorphicRepresentationsGL.Wh ρ ψ, ∃ W' ∈ AutomorphicRepresentationsGL.Wh ρ' ψ⁻¹, Ψ = (AutomorphicRepresentationsGL.PsiJ ψ 0 W W',
      AutomorphicRepresentationsGL.PsiJ ψ (n - m - 1) (_root_.SymplecticTransfer.rt (AutomorphicRepresentationsGL.partialLongWeylElement₂ n m x.v) (AutomorphicRepresentationsGL.tilde W)) (AutomorphicRepresentationsGL.tilde W'))}
      (AutomorphicRepresentationsGL.evq x.v P) (AutomorphicRepresentationsGL.evq x.v Pd) fun s => centralCharacterNegOne ρ' ^ (n - 1) * ε s := by
  have hj : m + (n - m - 1) < n := by omega
  have key : ∀ y z W', (∀ g, LowerUnipotentIntegral (n - m - 1) (tρ ρ.π) (tΛ ρ.π Λ) hm.le (tρ ρ.π (AutomorphicRepresentationsGL.partialLongWeylElement₂ n m x.v) y) g =
      _root_.LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf (tρ ρ.π) (tΛ ρ.π Λ) z (_root_.LocalHarmonicAnalysis.MirabolicRankinSelberg.emb hm.le g)) → AutomorphicRepresentationsGL.PsiJ ψ (n - m - 1) (_root_.SymplecticTransfer.rt (AutomorphicRepresentationsGL.partialLongWeylElement₂ n m x.v) (AutomorphicRepresentationsGL.tilde (_root_.LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf ρ.π Λ y))) W' =
      AutomorphicRepresentationsGL.PsiJ ψ 0 (AutomorphicRepresentationsGL.tilde (_root_.LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf ρ.π Λ (((selfDualVolume₂ ψ ^ ((n - m - 1) * m) : ℝ) : ℂ) • z))) W' := fun y z W' h => by
    rw [tilde_Wf, tilde_Wf, rt_Wf_eq_Wf_apply, psi_eq_quotientZetaIntegral_lowerUnipotentIntegral ψ hm.le, psi_eq_quotientZetaIntegral_lowerUnipotentIntegral ψ hm.le]
    congr 1; funext g
    simp [h, IJ_zero_eq_Wf, _root_.LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf]
  have k := selfDualVolume_pow_ne_zero S.c S.c1 ((n - m - 1) * m)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨Ψ, a, b⟩ := L.1.2.2
    refine ⟨Ψ, Submodule.span_mono ?_ a, quot_eq.2 b⟩
    rintro _ ⟨W, hW, W', hW', rfl⟩
    exact ⟨_, ⟨W, hW, W', hW', rfl⟩, rfl⟩
  · obtain ⟨Ψ, a, b⟩ := L.2.1.2.2
    refine ⟨Ψ, Submodule.span_mono ?_ a, quot_eq.2 b⟩
    rintro _ ⟨W, hW, W', hW', rfl⟩
    obtain ⟨z, rfl⟩ := S.wh.1 hW
    obtain ⟨y, hy⟩ := exists_IJ_eq_Wf_emb S.tilde_whittakerData hm.le hj (((selfDualVolume₂ ψ ^ ((n - m - 1) * m) : ℝ) : ℂ)⁻¹ • z)
    have := key (tρ ρ.π (AutomorphicRepresentationsGL.partialLongWeylElement₂ n m x.v)⁻¹ y) _ (AutomorphicRepresentationsGL.tilde W') (by simpa only [LocalHarmonicAnalysis.Jac.pi_inv'] using hy)
    rw [smul_inv_smul₀ k] at this
    exact ⟨_, ⟨_, S.wh.2 ⟨tρ ρ.π (AutomorphicRepresentationsGL.partialLongWeylElement₂ n m x.v)⁻¹ y, rfl⟩, W', hW', rfl⟩, this⟩
  · rintro _ ⟨W, hW, W', hW', rfl⟩
    obtain ⟨e, q⟩ := L.1.2.1 _ ⟨W, hW, W', hW', rfl⟩
    obtain ⟨y, rfl⟩ := S.wh.1 hW
    obtain ⟨z, hz⟩ := (lowerUnipotentIntegral_eq_whittakerFunction S.tilde_whittakerData hm.le hj (tρ ρ.π (AutomorphicRepresentationsGL.partialLongWeylElement₂ n m x.v) y)).1
    obtain ⟨e', q'⟩ := L.2.1.2.1 _ ⟨_, S.wh.2 ⟨_, rfl⟩, W', hW', key y z _ hz⟩
    exact ⟨e, e', quot_eq.2 q, quot_eq.2 q', L.2.2 _ hW _ hW' e e' q q'⟩
theorem rankinSelberg_functionalEquation_equalRank {ρ ρ' : _root_.AutomorphicComparison.Rp (GG n x.v)} (hc : Continuous ψ) (h1 : ψ ≠ 1) (L : LEpsilonFactorsOfEq ρ ρ' ψ P Pd ε) :
    _root_.LocalCorrespondence.HasLocalFactors x {Ψ | ∃ W ∈ AutomorphicRepresentationsGL.Wh ρ ψ, ∃ W' ∈ AutomorphicRepresentationsGL.Wh ρ' ψ⁻¹, ∃ φ ∈ _root_.SymplecticTransfer.SchwartzBruhatSpace n x.v,
      Ψ = (AutomorphicRepresentationsGL.PsiE W W' φ, AutomorphicRepresentationsGL.PsiE (AutomorphicRepresentationsGL.tilde W) (AutomorphicRepresentationsGL.tilde W') (AutomorphicRepresentationsGL.hat ψ φ))}
      (AutomorphicRepresentationsGL.evq x.v P) (AutomorphicRepresentationsGL.evq x.v Pd) fun s => centralCharacterNegOne ρ' ^ (n - 1) * ε s := by
  obtain ⟨c, h⟩ := exists_conductor ψ hc h1
  have hH : ∀ φ : _root_.SymplecticTransfer.SchwartzBruhatSpace n x.v, AutomorphicRepresentationsGL.hat ψ φ.1 = (((selfDualVolume₂ ψ ^ n : ℝ) : ℂ) • _root_.LocalHarmonicAnalysis.WeilRepresentationPresentation.Cond.W h φ).1 := fun _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨Ψ, a, b⟩ := L.1.2.2
    refine ⟨Ψ, Submodule.span_mono ?_ a, quot_eq.2 b⟩
    rintro _ ⟨W, hW, W', hW', Φ, hΦ, rfl⟩
    exact ⟨_, ⟨W, hW, W', hW', Φ, hΦ, rfl⟩, rfl⟩
  · obtain ⟨Ψ, a, b⟩ := L.2.1.2.2
    refine ⟨Ψ, Submodule.span_mono ?_ a, quot_eq.2 b⟩
    rintro _ ⟨W, hW, W', hW', Φ, hΦ, rfl⟩
    let φ := ((selfDualVolume₂ ψ ^ n : ℝ) : ℂ)⁻¹ • InverseFourierOperator h ⟨Φ, hΦ⟩
    refine ⟨_, ⟨W, hW, W', hW', φ.1, φ.2, rfl⟩, ?_⟩
    show AutomorphicRepresentationsGL.PsiE _ _ (AutomorphicRepresentationsGL.hat ψ φ.1) = _
    rw [hH, map_smul, smul_inv_smul₀ (selfDualVolume_pow_ne_zero hc h1 n), fourier_inverseFourierOperator h]
  · rintro _ ⟨W, hW, W', hW', Φ, hΦ, rfl⟩
    obtain ⟨e, q⟩ := L.1.2.1 _ ⟨W, hW, W', hW', Φ, hΦ, rfl⟩
    obtain ⟨e', q'⟩ := L.2.1.2.1 _ ⟨W, hW, W', hW', AutomorphicRepresentationsGL.hat ψ Φ, hH ⟨Φ, hΦ⟩ ▸ Subtype.prop _, rfl⟩
    exact ⟨e, e', quot_eq.2 q, quot_eq.2 q', L.2.2 _ hW _ hW' _ hΦ e e' q q'⟩
end LocalCorrespondence.PairFunctionalEquation
namespace LocalCorrespondence
theorem jacquet_piatetskiShapiro_of_genericInducedData (I : GenericInducedData) : JPa := by
  intro x ψ n m σ τ P Pd ε hc h1 m0 gs gt L ω hω
  have sg := PairFunctionalEquation.sgn_eq I hω
  refine ⟨fun l => ?_, fun k h h' => ?_⟩
  · rcases L with ⟨_, L⟩ | ⟨l', _⟩ | ⟨e, _⟩
    · obtain ⟨Λ, S⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.exists_whittakerFunctionalData_of_generic hc h1 (I.good x n σ) ((I.gen x n σ ψ hc h1).1 gs)
      have := PairFunctionalEquation.rankinSelberg_functionalEquation_of_lt S l L
      rwa [sg] at this
    · omega
    · omega
  · subst h; subst h'
    rcases L with ⟨l, _⟩ | ⟨l, _⟩ | ⟨_, L⟩
    · omega
    · omega
    · have := PairFunctionalEquation.rankinSelberg_functionalEquation_equalRank hc h1 L
      rwa [sg] at this
theorem functional_equation_of_genericInducedData (I : GenericInducedData) : FEu := by
  intro x ψ n m σ τ P Pd Q Qd ε η m0 hmn A B p0 d0 q0 e0 hε hη
  obtain ⟨ω, -, hω⟩ := I.auxiliary_fact₂ x m τ
  have c0 : (ω (-1) : ℂ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (ω (-1)).ne_zero
  have fin : ∀ {𝓘 : Set ((ℂ → ℂ) × (ℂ → ℂ))}, _root_.LocalCorrespondence.HasLocalFactors x 𝓘 (AutomorphicRepresentationsGL.evq x.v P) (AutomorphicRepresentationsGL.evq x.v Pd) (fun s => (ω (-1) : ℂ) ^ (n - 1) * ε s) →
      _root_.LocalCorrespondence.HasLocalFactors x 𝓘 (AutomorphicRepresentationsGL.evq x.v Q) (AutomorphicRepresentationsGL.evq x.v Qd) (fun s => (ω (-1) : ℂ) ^ (n - 1) * η s) → P = Q ∧ Pd = Qd ∧ ε = η := fun a b => by
    obtain ⟨r1, r2, r3⟩ := PairFunctionalEquation.functionalEquation_factors_unique a b p0 d0 q0 e0 (fun s => mul_ne_zero c0 (hε s)) (fun s => mul_ne_zero c0 (hη s))
    exact ⟨r1, r2, funext fun s => mul_left_cancel₀ c0 (congrFun r3 s)⟩
  rcases hmn.lt_or_eq with l | rfl
  · exact fin ((A ω hω).1 l) ((B ω hω).1 l)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0.ne'
    exact fin ((A ω hω).2 k rfl rfl) ((B ω hω).2 k rfl rfl)
end LocalCorrespondence
end
end
section
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCorrespondence.GenericIrreducibleCharacters
variable {x : LF} {n : ℕ}
theorem good (σ : Irr x n) : σ.rp.Good := ⟨σ.smooth, by
  have h := σ.irr
  refine ⟨?_, fun W hW => ?_⟩
  · by_contra c
    rw [not_nontrivial_iff_subsingleton] at c
    have : Subsingleton σ.V := c
    exact (h.toNontrivial.exists_pair_ne).elim fun a ⟨b, e⟩ => e (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
  · rcases h.eq_bot_or_eq_top ⟨W, fun g v hv => hW g v hv⟩ with e | e
    · exact .inl (congrArg Subrepresentation.toSubmodule e)
    · exact .inr (congrArg Subrepresentation.toSubmodule e)⟩
theorem irr_of {H V : Type} [Group H] [AddCommGroup V] [Module ℂ V] {π : Representation ℂ H V} (h : SymplecticTransfer.Irred π) :
    π.IsIrreducible := by
  have := h.1
  refine { exists_pair_ne := ⟨⊥, ⊤, fun e => ?_⟩, eq_bot_or_eq_top := fun W => ?_ }
  · exact bot_ne_top (congrArg Subrepresentation.toSubmodule e : (⊥ : Submodule ℂ V) = ⊤)
  · rcases h.2 W.toSubmodule fun g v hv => W.apply_mem_toSubmodule g hv with e | e
    · exact .inl (Subrepresentation.toSubmodule_injective e)
    · exact .inr (Subrepresentation.toSubmodule_injective e)
def mk (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) x.v)) (h : ρ.Good) : Irr x n := ⟨ρ.Y, ρ.π, h.1, irr_of h.2⟩
theorem ex (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) x.v)) (h : ρ.Good) : ∃ σ : Irr x n, σ.rp = ρ := ⟨mk ρ h, rfl⟩
theorem pull_pull {pt : WeilDeligneTheory.Pt} (c : pt.K ≃+* x.K) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) pt.v)) :
    AutomorphicRepresentationsGL.Ld.pull c (AutomorphicRepresentationsGL.Ld.pull c.symm ρ) = ρ := by
  obtain ⟨Y, π⟩ := ρ
  refine congrArg (fun p => (⟨Y, p⟩ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) pt.v))) (MonoidHom.ext fun g => ?_)
  exact congrArg π (AutomorphicRepresentationsGL.Ld.gm_gm (c := c.symm) g)
theorem exM (M : LocalFieldModel x) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) M.pt.v)) (h : ρ.Good) : ∃ σ : Irr x n, AutomorphicRepresentationsGL.Ld.pull M.c σ.rp = ρ :=
  ⟨mk _ (M.tp.symm.good h), pull_pull M.c ρ⟩
theorem tw (σ τ : Irr x n) (χ) : σ.IsDetCharacterTwist χ τ ↔ AutomorphicRepresentationsGL.IsIsomorphicRep (AutomorphicRepresentationsGL.twC σ.rp (χ.comp GeneralLinearGroup.det)) τ.rp := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e, fun g y => ?_⟩
    exact (map_smul e _ _).trans (he g y).symm
  · rintro ⟨e, he⟩
    refine ⟨e, fun g y => ?_⟩
    exact (he g y).symm.trans (map_smul e _ _)
theorem iso (σ τ : Irr x n) : σ.Iso τ ↔ AutomorphicRepresentationsGL.IsIsomorphicRep σ.rp τ.rp := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e, fun g y => ?_⟩
    have := he g y
    simp only [MonoidHom.one_apply, Units.val_one, one_smul] at this
    exact this.symm
  · rintro ⟨e, he⟩
    refine ⟨e, fun g y => ?_⟩
    simp only [MonoidHom.one_apply, Units.val_one, one_smul]
    exact (he g y).symm
theorem iso_iff_pull_iso (M : LocalFieldModel x) (σ τ : Irr x n) : σ.Iso τ ↔ AutomorphicRepresentationsGL.IsIsomorphicRep (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp) (AutomorphicRepresentationsGL.Ld.pull M.c τ.rp) := by
  rw [iso]
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e, fun g y => he _ y⟩
  · rintro ⟨e, he⟩
    refine ⟨e, fun g y => ?_⟩
    obtain ⟨g, rfl⟩ := AutomorphicRepresentationsGL.Ld.gm_surj (c := M.c) g
    exact he g y
theorem dual (σ τ : Irr x n) : σ.IsDual τ ↔ AutomorphicRepresentationsGL.IsDual σ.rp τ.rp := Iff.rfl
theorem diagonal_eq_generalLinearGroup_scalar (z : x.Kˣ) : (RamanujanSelberg.blockScalarDiagonal n z : x.G n) = GeneralLinearGroup.scalar (Fin n) z :=
  Units.ext (Matrix.ext fun a b => by
    simp [RamanujanSelberg.blockScalarDiagonal, GeneralLinearGroup.scalar, diagonal_apply])
theorem cc (σ : Irr x n) (ω) : σ.IsCentralCharacter ω ↔ AutomorphicRepresentationsGL.IsLocalCentralCharacter σ.rp ω := by
  constructor
  · intro h z
    refine LinearMap.ext fun a => ?_
    have := h z a
    rw [diagonal_eq_generalLinearGroup_scalar] at this
    exact this
  · intro h z a
    rw [diagonal_eq_generalLinearGroup_scalar]
    exact LinearMap.congr_fun (h z) a
theorem scalar_cont : Continuous (GeneralLinearGroup.scalar (Fin n) : x.Kˣ → x.G n) :=
  Continuous.units_map _ (continuous_matrix fun i j => by
    by_cases e : i = j
    · simpa [e] using continuous_id'
    · simpa [e] using continuous_const)
theorem auxiliary_fact₂ (σ : Irr x n) : ∃ ω : x.Kˣ →* ℂˣ, Continuous ω ∧ σ.IsCentralCharacter ω := by
  have g := good σ
  choose a ha using AutomorphicRepresentationsGL.Ld.ex_cc g
  obtain ⟨y, y0⟩ := @exists_ne _ g.2.1 0
  have inj := smul_left_injective ℂ y0
  let χ : x.Kˣ →* ℂ := ⟨⟨a, inj (by simpa using (LinearMap.congr_fun (ha 1) y).symm)⟩, fun p q => inj (by
    have := LinearMap.congr_fun (ha (p * q)) y
    rw [map_mul, map_mul, ha p, ha q] at this
    simpa [smul_smul, mul_comm] using this.symm)⟩
  refine ⟨χ.toHomUnits, continuous_of_continuousAt_one _ ((continuousAt_const (y := 1)).congr ?_), ?_⟩
  · filter_upwards [(scalar_cont.tendsto' 1 1 (map_one _)).eventually (LocalHarmonicAnalysis.Jac.smooth_iff.1 g.1 y)] with z hz
    exact Units.ext (inj (by rw [ha] at hz; simpa [χ] using hz.symm))
  · refine (cc σ _).2 fun z => ?_
    rw [ha]; rfl
theorem isUnitriangular_iff_blockTriangular (u : x.G n) : SymplecticTransfer.UniT u ↔ u.val.BlockTriangular id ∧ ∀ i, u.val i i = 1 := by
  constructor
  · intro h
    refine ⟨fun i j l => ?_, fun i => by simpa using h i i le_rfl⟩
    exact (h i j (le_of_lt l)).trans (one_apply_ne fun e => by subst e; exact lt_irrefl _ l)
  · rintro ⟨a, b⟩ i j l
    rcases l.eq_or_lt with rfl | l
    · simpa using b j
    · exact (a l).trans (one_apply_ne fun e => by subst e; exact lt_irrefl _ l).symm
theorem superdiagonalSum_eq_sum_ite (u : x.G n) : SymplecticTransfer.supA u.val = ∑ i, ∑ j, if i.val + 1 = j.val then u.val i j else 0 :=
  (SymplecticTransfer.superdiagonalSum_fin _).trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => if_congr eq_comm rfl rfl)
theorem wh (σ : Irr x n) (ψ) : σ.Wh ψ = AutomorphicRepresentationsGL.Wh σ.rp ψ := by
  ext W
  constructor
  · rintro ⟨Λ, a, h, e⟩
    exact ⟨Λ, fun u hu y => by
      rw [superdiagonalSum_eq_sum_ite]; exact h u ((isUnitriangular_iff_blockTriangular u).1 hu).1 ((isUnitriangular_iff_blockTriangular u).1 hu).2 y, a, e⟩
  · rintro ⟨Λ, h, a, e⟩
    exact ⟨Λ, a, fun u p q y => by
      rw [← superdiagonalSum_eq_sum_ite]; exact h u ((isUnitriangular_iff_blockTriangular u).2 ⟨p, q⟩) y, e⟩
theorem one (χ : x.Kˣ →* ℂˣ) (k : Continuous χ) : ∃ σ : Irr x 1, σ.IsCentralCharacter χ := by
  let c : AutomorphicComparison.GLv (Fin 1) x.v →* ℂˣ := χ.comp GeneralLinearGroup.det
  have hc : Continuous c := k.comp GeneralLinearGroup.continuous_det
  have g : (AutomorphicRepresentationsGL.twC (AutomorphicRepresentationsGL.triv _) c).Good := by
    refine ⟨LocalHarmonicAnalysis.Jac.smooth_iff.2 fun y => ?_, ?_, fun W _ => ?_⟩
    · filter_upwards [AutomorphicRepresentationsGL.Loc.char_open c hc] with g b
      show ((c g : ℂ) • (1 : Module.End ℂ ℂ)) y = y
      rw [b]; simp
    · exact (inferInstance : Nontrivial ℂ)
    · exact eq_bot_or_eq_top (show Submodule ℂ ℂ from W)
  refine ⟨mk _ g, fun z a => ?_⟩
  rw [diagonal_eq_generalLinearGroup_scalar]
  show ((c _ : ℂ) • (1 : Module.End ℂ ℂ)) a = _
  have : GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin 1) z : x.G 1) = z :=
    Units.ext (by simp [GeneralLinearGroup.scalar])
  simp [c, this]
theorem generic_of_rank_one (σ : Irr x 1) : σ.Generic := by
  intro ψ _ _
  obtain ⟨y, y0⟩ := @exists_ne _ (good σ).2.1 0
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : σ.V →ₗ[ℂ] ℂ, Λ y ≠ 0 := by
    by_contra c
    exact y0 ((Module.forall_dual_apply_eq_zero_iff ℂ y).1 fun f => by_contra fun e => c ⟨f, e⟩)
  refine ⟨_, ⟨Λ, y, fun u _ q b => ?_, rfl⟩, fun e => hΛ ?_⟩
  · have u1 : u = 1 := Units.ext (Matrix.ext fun i j => by
      rw [Subsingleton.elim j i, q]; simp)
    have s : (∑ i : Fin 1, ∑ j : Fin 1, if i.val + 1 = j.val then u.val i j else 0) = 0 := by
      simp
    rw [s, u1]; simp
  · simpa using congrFun e 1
end LocalCorrespondence.GenericIrreducibleCharacters
end
end
section
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc
open scoped Pointwise TensorProduct
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCorrespondence
namespace BlockQuotientDictionary
variable {x : LF} {n : ℕ}

theorem blk_symm (β : SymplecticTransfer.Blocks n) {d : Fin β.r → ℕ} (f : ∀ i, β.B i ≃ Fin (d i))
    (e : (Σ i, Fin (d i)) ≃ Fin n) (he : ∀ i a, e ⟨i, a⟩ = ((f i).symm a).1) (a : Fin n) :
    (e.symm a).1 = β.blk a := by
  obtain ⟨⟨i, c⟩, rfl⟩ := e.surjective a
  rw [Equiv.symm_apply_apply, he]
  exact ((f i).symm c).2.symm

theorem card_blk (β : SymplecticTransfer.Blocks n) {d : Fin β.r → ℕ} (f : ∀ i, β.B i ≃ Fin (d i))
    (P : Fin β.r → Prop) [DecidablePred P] :
    ((Finset.univ.filter fun a => P (β.blk a)).card : ℂ) = ∑ j with P j, (d j : ℂ) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := β.blk) (t := Finset.univ.filter P)
    (fun a ha => by simpa using ha)]
  push_cast
  refine Finset.sum_congr rfl fun j hj => ?_
  have hP : P j := by simpa using hj
  have h1 : (Finset.univ.filter fun a => P (β.blk a)).filter (fun a => β.blk a = j) =
      Finset.univ.filter fun a => β.blk a = j := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hP, h⟩⟩
  have h2 : (Finset.univ.filter fun a => β.blk a = j).card = d j := by
    rw [← Fintype.card_subtype]
    simpa using Fintype.card_congr (f j)
  rw [h1, h2]

theorem rho_eq (β : SymplecticTransfer.Blocks n) {d : Fin β.r → ℕ} (f : ∀ i, β.B i ≃ Fin (d i)) (i : Fin β.r) :
    (∑ j with i < j, (d j : ℂ) - ∑ j with j < i, (d j : ℂ)) / 2 = β.rho i := by
  unfold SymplecticTransfer.Blocks.rho
  rw [card_blk β f (fun j => i < j), card_blk β f (fun j => j < i)]

def lmap (β : SymplecticTransfer.Blocks n) {d : Fin β.r → ℕ} (f : ∀ i, β.B i ≃ Fin (d i))
    (l : ∀ i, GL (β.B i) x.K) (i : Fin β.r) : x.G (d i) :=
  Units.map (Matrix.reindexAlgEquiv x.K x.K (f i)).toMulEquiv.toMonoidHom (l i)

theorem lmap_apply (β : SymplecticTransfer.Blocks n) {d : Fin β.r → ℕ} (f : ∀ i, β.B i ≃ Fin (d i))
    (l : ∀ i, GL (β.B i) x.K) (i : Fin β.r) (a b : Fin (d i)) :
    (lmap β f l i).val a b = (l i).val ((f i).symm a) ((f i).symm b) := rfl

theorem lmap_surj (β : SymplecticTransfer.Blocks n) {d : Fin β.r → ℕ} (f : ∀ i, β.B i ≃ Fin (d i))
    (l' : ∀ i, x.G (d i)) : ∃ l, lmap β f l = l' := by
  refine ⟨fun i => Units.map (Matrix.reindexAlgEquiv x.K x.K (f i).symm).toMulEquiv.toMonoidHom (l' i), ?_⟩
  funext i
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [lmap_apply]
  show (l' i).val ((f i).symm.symm ((f i).symm a)) ((f i).symm.symm ((f i).symm b)) = _
  simp

theorem det_lmap (β : SymplecticTransfer.Blocks n) {d : Fin β.r → ℕ} (f : ∀ i, β.B i ≃ Fin (d i))
    (l : ∀ i, GL (β.B i) x.K) (i : Fin β.r) : (lmap β f l i).val.det = (l i).val.det :=
  Matrix.det_reindex_self (f i) (l i).val

theorem hasLeviComponent_iff_blockTriangular (β : SymplecticTransfer.Blocks n) {d : Fin β.r → ℕ} (f : ∀ i, β.B i ≃ Fin (d i))
    (e : (Σ i, Fin (d i)) ≃ Fin n) (he : ∀ i a, e ⟨i, a⟩ = ((f i).symm a).1)
    (l : ∀ i, GL (β.B i) x.K) (p : x.G n) : β.HasLeviComponent l p ↔
      p.val.BlockTriangular (fun a => (e.symm a).1) ∧
        ∀ i a b, p.val (e ⟨i, a⟩) (e ⟨i, b⟩) = (lmap β f l i).val a b := by
  have hb := blk_symm β f e he
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun a b h => h1 a b (by simpa only [hb] using h), fun i a b => ?_⟩
    rw [he, he, lmap_apply]
    exact h2 i _ _
  · rintro ⟨h1, h2⟩
    refine ⟨fun a b h => h1 (by simpa only [hb] using h), fun i a b => ?_⟩
    have := h2 i (f i a) (f i b)
    rw [he, he, lmap_apply] at this
    simpa using this

theorem ind_eq (β : SymplecticTransfer.Blocks n) {d : Fin β.r → ℕ} (σ : ∀ i, Irr x (d i)) (f : ∀ i, β.B i ≃ Fin (d i))
    (e : (Σ i, Fin (d i)) ≃ Fin n) (he : ∀ i a, e ⟨i, a⟩ = ((f i).symm a).1) (z : Fin β.r → ℂ)
    (φ : x.G n → ⨂[ℂ] i, (σ i).V) : φ ∈ LocalCorrespondence.Ind e σ z ↔
      (φ : AutomorphicComparison.GLv (Fin n) x.v → ⨂[ℂ] i, (AutomorphicRepresentationsGL.reidx (f i) (σ i).rp).Y) ∈
        AutomorphicComparison.ParabolicInducedSpace β (fun i => AutomorphicRepresentationsGL.reidx (f i) (σ i).rp) z := by
  rw [AutomorphicComparison.mem_parabolicInducedSpace]
  have hc : ∀ l : ∀ i, GL (β.B i) x.K,
      (∏ i, (‖(lmap β f l i).val.det‖ : ℂ) ^ (z i + (∑ j with i < j, (d j : ℂ) - ∑ j with j < i, (d j : ℂ)) / 2)) =
      ∏ i, (‖(l i).val.det‖ : ℂ) ^ (z i + β.rho i) := fun l =>
    Finset.prod_congr rfl fun i _ => by rw [det_lmap, rho_eq β f]
  have hs : {k : x.G n | ∀ g, φ (g * k) = φ g} = {h | SymplecticTransfer.rt h φ = φ} := by
    ext k
    exact ⟨fun h => funext h, fun h g => congrFun h g⟩
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [SymplecticTransfer.FSmooth, ← hs]; exact h1, fun l p g h => ?_⟩
    obtain ⟨t1, t2⟩ := (hasLeviComponent_iff_blockTriangular β f e he l p).1 h
    have := h2 p (lmap β f l) g t1 t2
    rw [hc] at this
    exact this
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [hs]; exact h1, fun p l' g t1 t2 => ?_⟩
    obtain ⟨l, rfl⟩ := lmap_surj β f l'
    have := h2 l p g ((hasLeviComponent_iff_blockTriangular β f e he l p).2 ⟨t1, t2⟩)
    rw [hc]
    exact this


theorem quo_of (β : SymplecticTransfer.Blocks n) {d : Fin β.r → ℕ} (σ : ∀ i, Irr x (d i)) (f : ∀ i, β.B i ≃ Fin (d i))
    (e : (Σ i, Fin (d i)) ≃ Fin n) (he : ∀ i a, e ⟨i, a⟩ = ((f i).symm a).1) (z : Fin β.r → ℂ) (τ : Irr x n)
    (T : (x.G n → ⨂[ℂ] i, (σ i).V) →ₗ[ℂ] τ.V) (h1 : T '' LocalCorrespondence.Ind e σ z = Set.univ)
    (h2 : ∀ φ ∈ LocalCorrespondence.Ind e σ z, ∀ h, T (fun g => φ (g * h)) = τ.π h (T φ)) :
    AutomorphicComparison.Quo (AutomorphicComparison.ParabolicInducedSpace β (fun i => AutomorphicRepresentationsGL.reidx (f i) (σ i).rp) z) τ.rp := by
  refine ⟨T, ?_, fun g φ hφ => h2 φ ((ind_eq β σ f e he z φ).2 hφ) g⟩
  refine (Submodule.eq_top_iff'.2 fun y => ?_)
  have hy : y ∈ T '' LocalCorrespondence.Ind e σ z := by rw [h1]; trivial
  obtain ⟨φ, hφ, rfl⟩ := hy
  exact ⟨φ, (ind_eq β σ f e he z φ).1 hφ, rfl⟩

theorem quo_to (β : SymplecticTransfer.Blocks n) {d : Fin β.r → ℕ} (σ : ∀ i, Irr x (d i)) (f : ∀ i, β.B i ≃ Fin (d i))
    (e : (Σ i, Fin (d i)) ≃ Fin n) (he : ∀ i a, e ⟨i, a⟩ = ((f i).symm a).1) (z : Fin β.r → ℂ) (τ : Irr x n)
    (h : AutomorphicComparison.Quo (AutomorphicComparison.ParabolicInducedSpace β (fun i => AutomorphicRepresentationsGL.reidx (f i) (σ i).rp) z) τ.rp) : IsQuotientOfInduced σ z τ := by
  obtain ⟨T, h1, h2⟩ := h
  refine ⟨e, T, ?_, ?_, fun φ hφ g => h2 g φ ((ind_eq β σ f e he z φ).1 hφ)⟩
  · intro a b hab
    simp only [blk_symm β f e he]
    exact β.mono hab
  · refine Set.eq_univ_of_forall fun y => ?_
    have hy : y ∈ Submodule.map T (AutomorphicComparison.ParabolicInducedSpace β (fun i => AutomorphicRepresentationsGL.reidx (f i) (σ i).rp) z) := by
      rw [h1]; trivial
    obtain ⟨φ, hφ, rfl⟩ := hy
    exact ⟨φ, (ind_eq β σ f e he z φ).2 hφ, rfl⟩

end BlockQuotientDictionary

theorem quotientToBlocks_holds : QuotientToBlocks := by
  rintro x n r d σ z τ hd ⟨e, T, hm, h1, h2⟩
  have hs : Function.Surjective fun a => (e.symm a).1 := fun i =>
    ⟨e ⟨i, ⟨0, hd i⟩⟩, by simp⟩
  let β : SymplecticTransfer.Blocks n := ⟨r, fun a => (e.symm a).1, hm, hs⟩
  let f : ∀ i, β.B i ≃ Fin (d i) := fun i =>
    (e.symm.subtypeEquiv fun _ => Iff.rfl).trans (Equiv.sigmaSubtype i)
  have he : ∀ i a, e ⟨i, a⟩ = ((f i).symm a).1 := fun i a => rfl
  exact ⟨_, hm, hs, f, BlockQuotientDictionary.quo_of β σ f e he z τ T h1 h2⟩

theorem blocksToQuotient_holds : BlocksToQuotient := fun _ _ β _ σ f z τ h =>
  BlockQuotientDictionary.quo_to β σ f ((Equiv.sigmaCongrRight fun i => (f i).symm).trans (Equiv.sigmaFiberEquiv β.blk))
    (fun _ _ => rfl) z τ h

end LocalCorrespondence
end
end
