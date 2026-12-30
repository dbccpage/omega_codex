import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.Defs
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChangeLemmas
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.WeilPairingCalculus
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.GL4Generation
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.Statement
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.ReductionSystems
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ObjectDescent
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.FiniteAlgebras
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.RelationCalculus
import Gln.Functoriality.SmallRank.Schemes.SmoothOverDedekind.RegularStalks
import Gln.Reciprocity.RegularWeight.ModuliSpaces.HeckeMaps.DedekindStatement
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel.AdelicLattices
namespace LevelSubgroupIntegrality
open _root_.IwahoriModel
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom HasQuasiInverse)
open _root_.UnitaryShimuraModels.AbS
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] {R : Type} [CommRing R] {g : ℕ}

theorem app_id {X : AbS R g} {T : SmallScheme₄} (t : T ⟶ Sp R) (x : X.Pt t) : Hom.app (Hom.id X) t x = x :=
  Subtype.ext (Category.comp_id _)

theorem inv_ex {X Y : AbS R g} (θ : Hom X Y) (h : IsIso (Hom.m θ)) :
    ∃ θi : Hom Y X, Hom.comp θi θ = Hom.id X ∧ Hom.comp θ θi = Hom.id Y := by
  obtain ⟨θi, hi⟩ := _root_.UnitaryShimuraModels.Lvc.exists_inv θ
  exact ⟨θi, Hom.ext' (by rw [Hom.comp_m, hi, IsIso.hom_inv_id]; rfl),
    Hom.ext' (by rw [Hom.comp_m, hi, IsIso.inv_hom_id]; rfl)⟩

theorem orderLinear_inverse₂ {A B : AbelianSchemeWithAction O R g} {f : Hom A.X B.X} {f' : Hom B.X A.X} (h : IsOrderLinearHom A.i B.i f)
    (h1 : Hom.comp f' f = Hom.id _) (h2 : Hom.comp f f' = Hom.id _) : IsOrderLinearHom B.i A.i f' := fun b => by
  calc Hom.comp f' (End.h (B.i b)) = Hom.comp f' (Hom.comp (End.h (B.i b)) (Hom.comp f f')) := by
        rw [h2, Hom.comp_id]
    _ = Hom.comp (Hom.comp f' (Hom.comp (End.h (B.i b)) f)) f' := by simp only [Hom.comp_assoc]
    _ = Hom.comp (Hom.comp f' (Hom.comp f (End.h (A.i b)))) f' := by rw [← h b]
    _ = Hom.comp (End.h (A.i b)) f' := by rw [← Hom.comp_assoc f' f, h1, Hom.id_comp]

theorem orderLinear_comp {A B C : AbelianSchemeWithAction O R g} {f : Hom A.X B.X} {f' : Hom B.X C.X} (h : IsOrderLinearHom A.i B.i f)
    (h' : IsOrderLinearHom B.i C.i f') : IsOrderLinearHom A.i C.i (Hom.comp f' f) := fun b => by
  rw [Hom.comp_assoc, h b, ← Hom.comp_assoc, h' b, Hom.comp_assoc]

structure IsoSq {X₀ Y₀ X Y : AbelianSchemeWithAction O R g} (θ : Hom X₀.X X.X) (θi : Hom X.X X₀.X) (θ' : Hom Y₀.X Y.X)
    (θi' : Hom Y.X Y₀.X) (φ₀ : Hom X₀.X Y₀.X) (φ : Hom X.X Y.X) : Prop where
  i1 : Hom.comp θi θ = Hom.id _
  i2 : Hom.comp θ θi = Hom.id _
  j1 : Hom.comp θi' θ' = Hom.id _
  j2 : Hom.comp θ' θi' = Hom.id _
  lin : IsOrderLinearHom X₀.i X.i θ
  lin' : IsOrderLinearHom Y₀.i Y.i θ'
  sq : Hom.comp φ θ = Hom.comp θ' φ₀

namespace IsoSq
variable {X₀ Y₀ X Y : AbelianSchemeWithAction O R g} {θ : Hom X₀.X X.X} {θi : Hom X.X X₀.X} {θ' : Hom Y₀.X Y.X}
  {θi' : Hom Y.X Y₀.X} {φ₀ : Hom X₀.X Y₀.X} {φ : Hom X.X Y.X}

theorem eq (S : IsoSq θ θi θ' θi' φ₀ φ) : φ = Hom.comp θ' (Hom.comp φ₀ θi) := by
  rw [← Hom.comp_assoc, ← S.sq, Hom.comp_assoc, S.i2, Hom.comp_id]

theorem symm (S : IsoSq θ θi θ' θi' φ₀ φ) : IsoSq θi θ θi' θ' φ φ₀ where
  i1 := S.i2
  i2 := S.i1
  j1 := S.j2
  j2 := S.j1
  lin := orderLinear_inverse₂ S.lin S.i1 S.i2
  lin' := orderLinear_inverse₂ S.lin' S.j1 S.j2
  sq := by rw [S.eq, ← Hom.comp_assoc θi' θ', S.j1, Hom.id_comp]

theorem oLin_of_isoSq (S : IsoSq θ θi θ' θi' φ₀ φ) (h : IsOrderLinearHom X₀.i Y₀.i φ₀) : IsOrderLinearHom X.i Y.i φ := by
  rw [S.eq]; exact orderLinear_comp (orderLinear_comp (orderLinear_inverse₂ S.lin S.i1 S.i2) h) S.lin'

theorem mult (S : IsoSq θ θi θ' θi' φ₀ φ) {c₀ : _root_.UnitaryShimuraModels.Cl.Pic X₀.X.A} {c₀' : _root_.UnitaryShimuraModels.Cl.Pic Y₀.X.A}
    {c : _root_.UnitaryShimuraModels.Cl.Pic X.X.A} {c' : _root_.UnitaryShimuraModels.Cl.Pic Y.X.A} {m t : ℕ} (h : Mult c₀ c₀' φ₀ m)
    (hθ : Mult c₀ c θ t) (hθ' : Mult c₀' c' θ' t) : Mult c c' φ m := by
  intro T s x y
  have ex : ∀ z : X.X.Pt s, Hom.app θ s (Hom.app θi s z) = z := fun z => by
    rw [← Hom.comp_app, S.i2, app_id]
  rw [← ex x, ← ex y, ← Hom.comp_app φ θ, ← Hom.comp_app φ θ, S.sq, Hom.comp_app, Hom.comp_app, hθ', h, hθ]
  exact smul_comm _ _ _

theorem qi (S : IsoSq θ θi θ' θi' φ₀ φ) {n : ℕ} (h : ∃ f' : Hom Y₀.X X₀.X, Hom.comp f' φ₀ = n • Hom.id X₀.X) :
    ∃ f' : Hom Y.X X.X, Hom.comp f' φ = n • Hom.id X.X := by
  obtain ⟨f', hf'⟩ := h
  refine ⟨Hom.comp θ (Hom.comp f' θi'), ?_⟩
  rw [S.eq]; simp only [Hom.comp_assoc]
  rw [← Hom.comp_assoc θi' θ', S.j1, Hom.id_comp, ← Hom.comp_assoc f' φ₀, hf']
  simp only [Hom.nsmul_comp, Hom.comp_nsmul, Hom.id_comp, S.i2]

theorem dv1 (S : IsoSq θ θi θ' θi' φ₀ φ) (L : SplitPlaceIdempotents O W) {w : W} {r : ℕ} (h : L.DividesAtPlace w φ₀ (L.mul X₀ r)) :
    L.DividesAtPlace w φ (L.mul X r) := by
  obtain ⟨b, ρ, hb, e⟩ := h
  refine ⟨b, Hom.comp θ (Hom.comp ρ θi'), hb, ?_⟩
  have key : Hom.comp θ (Hom.comp (End.h (X₀.i b)) θi) = End.h (X.i b) := by
    rw [← Hom.comp_assoc, S.lin b, Hom.comp_assoc, S.i2, Hom.comp_id]
  rw [S.eq]; simp only [Hom.comp_assoc]
  rw [← Hom.comp_assoc θi' θ', S.j1, Hom.id_comp, ← Hom.comp_assoc ρ φ₀, ← e]
  simp only [SplitPlaceIdempotents.mul, Hom.nsmul_comp, Hom.comp_nsmul, Hom.id_comp, key]

theorem dv2 (S : IsoSq θ θi θ' θi' φ₀ φ) (L : SplitPlaceIdempotents O W) {w : W} {r : ℕ} (h : L.DividesAtPlace w (L.mul X₀ r) φ₀) :
    L.DividesAtPlace w (L.mul X r) φ := by
  obtain ⟨b, ρ, hb, e⟩ := h
  refine ⟨b, Hom.comp θ' (Hom.comp ρ θi), hb, ?_⟩
  rw [S.eq]; simp only [Hom.comp_assoc]
  rw [S.symm.lin b, ← Hom.comp_assoc φ₀, e]
  simp only [SplitPlaceIdempotents.mul, Hom.nsmul_comp, Hom.comp_nsmul, Hom.id_comp, Hom.comp_id, Hom.comp_assoc]

theorem isQ_of_atPlace (L : SplitPlaceIdempotents O W) {w : W} {r : ℕ} {A B : AbelianSchemeWithAction O R g} {c : _root_.UnitaryShimuraModels.Cl.Pic A.X.A}
    {c' : _root_.UnitaryShimuraModels.Cl.Pic B.X.A} {f : Hom A.X B.X} (h : L.AtW w r c c' f) : IsLinearQuasiInvertible f := by
  obtain ⟨f', hf'⟩ := h.qi
  exact ⟨h.lin, f', _, pow_pos L.prime.pos _, hf'⟩

theorem atPlace₃ (S : IsoSq θ θi θ' θi' φ₀ φ) (L : SplitPlaceIdempotents O W) {w : W} {r : ℕ} {c₀ : _root_.UnitaryShimuraModels.Cl.Pic X₀.X.A}
    {c₀' : _root_.UnitaryShimuraModels.Cl.Pic Y₀.X.A} {c : _root_.UnitaryShimuraModels.Cl.Pic X.X.A} {c' : _root_.UnitaryShimuraModels.Cl.Pic Y.X.A}
    (h : L.AtW w r c₀ c₀' φ₀) (hM : Mult c c' φ (L.l ^ (2 * r))) : L.AtW w r c c' φ where
  lin := S.oLin_of_isoSq h.lin
  qi := S.qi h.qi
  mult := hM
  off := fun u h1 h2 => ⟨S.dv1 L (h.off u h1 h2).1, S.dv2 L (h.off u h1 h2).2⟩
end IsoSq
end LevelSubgroupIntegrality
end AdelicLattices
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Matrix
noncomputable section
namespace IwahoriModel.AdelicLattices
namespace LevelSubgroupIntegrality
open _root_.IwahoriModel _root_.IwahoriModel.SG _root_.IwahoriModel.IsogenyCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom Inv tp)
open _root_.UnitaryShimuraModels.AbS

theorem multiplier_of_locallyIso_pullback {R : Type} [CommRing R] {g : ℕ} {X Y : AbS R g} {M : X.A.Modules} {N : Y.A.Modules} (hM : Inv M)
    (hN : Inv N) (θ : Hom X Y) (t : ℕ) (h : LocallyIsomorphicOnBase X (pb (Hom.m θ) N) (tp M t)) :
    Mult (_root_.UnitaryShimuraModels.Cl.cl M hM) (_root_.UnitaryShimuraModels.Cl.cl N hN) θ t := by
  have hs := _root_.UnitaryShimuraModels.Obj.sameCl_of_lIso_of_inv (_root_.UnitaryShimuraModels.Cl.invertible_pullback _ hN) (_root_.UnitaryShimuraModels.Cl.invertible_tensorPower hM t) h
  rw [_root_.UnitaryShimuraModels.Cl.sameCl_iff (_root_.UnitaryShimuraModels.Cl.invertible_pullback _ hN) (_root_.UnitaryShimuraModels.Cl.invertible_tensorPower hM t)] at hs
  intro T s x y
  have := hs T s x y
  rwa [_root_.UnitaryShimuraModels.Cl.cl_pullback₂ _ hN, _root_.UnitaryShimuraModels.Cl.bil_picPullback_eq_bil_app, _root_.UnitaryShimuraModels.Cl.cl_tensorPower hM, _root_.UnitaryShimuraModels.Cl.bil_nsmul] at this

theorem nsmul_val_congr {R : Type} [CommRing R] {g : ℕ} {X : AbS R g} {T : SmallScheme₄} {t t' : T ⟶ Sp R} (h : t = t')
    {x : X.Pt t} {x' : X.Pt t'} (hx : x.1 = x'.1) (n : ℕ) : (n • x).1 = (n • x').1 := by
  subst h; have : x = x' := Subtype.ext hx; subst this; rfl

variable {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E}
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {L : SplitPlaceIdempotents D.O D.I} {w : D.I}
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {s : 𝓞 k →+* Ω}

omit [IsAlgClosed Ω] [CharZero Ω] in
theorem eta_eq {X : AbS Ω D.g} {ι : D.O →+* End X} {M : X.A.Modules} {t : ℕ} (μ : Mark D X ι M t) {y z : D.V}
    (h : y - z ∈ D.Λ) : μ.η y = μ.η z := by
  rw [← sub_eq_zero, ← map_sub]; exact (μ.ker _).2 h

theorem exists_attached_isogeny (hL : LatticesOfHeckeType) (hO : IsogenyAttachedCharZero) (lw : PELLocalDataAtPlace D L w v) (i : Lev D) {j : ℕ} (hj : j ≤ 2 * Rank.r)
    (p p' : InfiniteLevelPoint D s) (u u' : NaiveModuliObject i Ω) (δ : LocalGL₃ v) (hδ : δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j) (hr : Rel (lw.inc δ) p p')
    (hu : IsImageAtLevel i p u) (hu' : IsImageAtLevel i p' u') : ∃ φ, IsAttachedIsogeny L.l (lw.inc δ) p p' u u' φ := by
  unfold LatticesOfHeckeType at hL; unfold IsogenyAttachedCharZero at hO
  obtain ⟨θ, hθ⟩ := hu
  obtain ⟨θ', hθ'⟩ := hu'
  have hb : HasBoundedDenominators L.l 1 δ := ((hL E v L.l lw.deg).2.1 j hj δ hδ).1
  obtain ⟨φ₀, -, hφ₀⟩ := (hO k D L w E v lw Ω s p p' δ 1 hr hb).1
  obtain ⟨θi, h1, -⟩ := inv_ex θ hθ.1
  refine ⟨Hom.comp θ' (Hom.comp φ₀ θi), θ, θ', hθ, hθ', fun y => ?_⟩
  rw [Hom.comp_app, Hom.comp_app, ← Hom.comp_app θi θ, h1, app_id, hφ₀, pow_one]
end LevelSubgroupIntegrality
end AdelicLattices
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Matrix
open scoped TensorProduct
noncomputable section
namespace IwahoriModel.AdelicLattices
namespace LevelSubgroupIntegrality
open _root_.IwahoriModel _root_.IwahoriModel.SG _root_.IwahoriModel.IsogenyCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom Inv tp)
open _root_.UnitaryShimuraModels.AbS

section dg
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type}
  [Fintype W] {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] {g : ℕ}

theorem degreeAt_zero_of_leftInverse (hD : DegreeAtPlaceCalculus) (hV : DivisibilityAtPlaceCalculus) (L : SplitPlaceIdempotents O W) (w : W) {A B : AbelianSchemeWithAction O R g} {f : Hom A.X B.X}
    {f' : Hom B.X A.X} (hl : IsOrderLinearHom A.i B.i f) (h1 : Hom.comp f' f = Hom.id _) : L.HasKernelDegreeAtPlace w f 0 := by
  unfold DegreeAtPlaceCalculus at hD; unfold DivisibilityAtPlaceCalculus at hV
  have hq : IsLinearQuasiInvertible f := ⟨hl, f', 1, one_pos, by rw [h1, one_smul]⟩
  refine ((hD O W L g R w A B B f hq).2.2.2.2.1).2 ⟨1, f', ((hV O W L g R).1 w).1, ?_⟩
  rw [map_one]; show Hom.comp (Hom.id A.X) (Hom.id A.X) = _; rw [Hom.comp_id, h1]

namespace IsoSq
variable {X₀ Y₀ X Y : AbelianSchemeWithAction O R g} {θ : Hom X₀.X X.X} {θi : Hom X.X X₀.X} {θ' : Hom Y₀.X Y.X}
  {θi' : Hom Y.X Y₀.X} {φ₀ : Hom X₀.X Y₀.X} {φ : Hom X.X Y.X}

theorem dg (S : IsoSq θ θi θ' θi' φ₀ φ) (hD : DegreeAtPlaceCalculus) (hV : DivisibilityAtPlaceCalculus) (L : SplitPlaceIdempotents O W) {w : W} {d : ℕ}
    (hq : IsLinearQuasiInvertible φ₀) (h : L.HasKernelDegreeAtPlace w φ₀ d) : L.HasKernelDegreeAtPlace w φ d := by
  have hD' := hD; have hV' := hV; unfold DegreeAtPlaceCalculus at hD'; unfold DivisibilityAtPlaceCalculus at hV'
  have qi : IsLinearQuasiInvertible θi := ⟨S.symm.lin, θ, 1, one_pos, by rw [S.i2, one_smul]⟩
  have q' : IsLinearQuasiInvertible θ' := ⟨S.lin', θi', 1, one_pos, by rw [S.j1, one_smul]⟩
  have d1 := (hD' O W L g R w X X₀ Y₀ θi qi).2.2.1 φ₀ 0 d hq (degreeAt_zero_of_leftInverse hD hV L w S.symm.lin S.i2) h
  have q2 : IsLinearQuasiInvertible (Hom.comp φ₀ θi) := (hV' O W L g R).2.2.1 X X₀ Y₀ θi φ₀ qi hq
  have d2 := (hD' O W L g R w X Y₀ Y _ q2).2.2.1 θ' (0 + d) 0 q' d1 (degreeAt_zero_of_leftInverse hD hV L w S.lin' S.j1)
  rw [S.eq]; simpa using d2

theorem typ (S : IsoSq θ θi θ' θi' φ₀ φ) (hD : DegreeAtPlaceCalculus) (hV : DivisibilityAtPlaceCalculus) (L : SplitPlaceIdempotents O W) {w : W} {j : ℕ}
    {c₀ : _root_.UnitaryShimuraModels.Cl.Pic X₀.X.A} {c₀' : _root_.UnitaryShimuraModels.Cl.Pic Y₀.X.A} {c : _root_.UnitaryShimuraModels.Cl.Pic X.X.A}
    {c' : _root_.UnitaryShimuraModels.Cl.Pic Y.X.A} (h : L.IsIsogenyOfHeckeType w j c₀ c₀' φ₀) (hM : Mult c c' φ (L.l ^ (2 * 1))) :
    L.IsIsogenyOfHeckeType w j c c' φ :=
  { toAtW := S.atPlace₃ L h.toAtW hM
    dv := S.dv1 L h.dv
    dg := S.dg hD hV L (isQ_of_atPlace L h.toAtW) h.dg
    dgc := S.dg hD hV L (isQ_of_atPlace L h.toAtW) h.dgc }
end IsoSq
end dg

section grp
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] (L : SplitPlaceIdempotents O W) {κ : Type} [Field κ] {g : ℕ}

theorem primaryAt_sub_over_field (X : AbelianSchemeWithAction O κ g) (w : W) {T : Type} [CommRing T] [Algebra κ T] {x y : X.X.P T}
    (hx : L.IsPrimaryPoint X w x) (hy : L.IsPrimaryPoint X w y) : L.IsPrimaryPoint X w (x - y) := by
  obtain ⟨n, h1, h2⟩ := hx
  obtain ⟨n', h1', h2'⟩ := hy
  refine ⟨n + n', ?_, ?_⟩
  · have ex' : L.l ^ (n + n') • x = 0 := by rw [add_comm, pow_add, mul_smul, h1, smul_zero]
    have ey' : L.l ^ (n + n') • y = 0 := by rw [pow_add, mul_smul, h1', smul_zero]
    rw [smul_sub, ex', ey', sub_self]
  · have ex : _root_.UnitaryShimuraModels.orderActionOnPoints X.i ((1 - L.e w) ^ (n + n')) x = 0 := by
      rw [add_comm, pow_add, IwahoriModel.OrderActionQuasiInverse.pt_mul, h2]; simp [_root_.UnitaryShimuraModels.orderActionOnPoints]
    have ey : _root_.UnitaryShimuraModels.orderActionOnPoints X.i ((1 - L.e w) ^ (n + n')) y = 0 := by
      rw [pow_add, IwahoriModel.OrderActionQuasiInverse.pt_mul, h2']; simp [_root_.UnitaryShimuraModels.orderActionOnPoints]
    simp only [_root_.UnitaryShimuraModels.orderActionOnPoints] at ex ey ⊢
    rw [map_sub, ex, ey, sub_self]

theorem isGrp_kernelAt_over_field (X : AbelianSchemeWithAction O κ g) (w : W) {Y : AbS κ g} (f : Hom X.X Y) : (L.KernelAtPlace w f).IsGrp := fun T _ _ =>
  ⟨⟨map_zero _, 0, by simp, by simp [_root_.UnitaryShimuraModels.orderActionOnPoints]⟩, fun x y hx hy =>
    ⟨by rw [map_sub, hx.1, hy.1, sub_self], primaryAt_sub_over_field L X w hx.2 hy.2⟩⟩
end grp

theorem card_kernelAt_eq_order (K : LocalIsogenyCalculus) {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] (L : SplitPlaceIdempotents O W) {κ : Type}
    [Field κ] [IsAlgClosed κ] [CharZero κ] {g : ℕ} (w : W) {X : AbelianSchemeWithAction O κ g} {Y : AbS κ g} (d : X.X.Lie)
    (f : Hom X.X Y) {n : ℕ} (h : _root_.UnitaryShimuraModels.Ord X.X (L.KernelAtPlace w f) n) : Nat.card {x : X.X.P κ // L.KernelAtPlace w f κ x} = n := by
  have hF := K.fs; unfold FinSub at hF
  refine ((hF κ g X.X d _ n h).2.2.2.1 (isGrp_kernelAt_over_field L X w f)).2 fun v hv => ?_
  have hI : Ideal.span {(DualNumber.eps : DualNumber κ)} * Ideal.span {DualNumber.eps} = ⊥ := by
    rw [Ideal.span_singleton_mul_span_singleton, DualNumber.eps_mul_eps]; simp
  obtain ⟨m, hm, -⟩ := (hv hI).2
  let F : DualNumber κ →+ κ := (TrivSqZeroExt.sndHom κ κ).toAddMonoidHom
  have hinj := _root_.UnitaryShimuraModels.FiniteAlgebraDimension.tangentPointHom_injective d _ hI ⟨DualNumber.eps, Ideal.mem_span_singleton_self _⟩ F
    (fun c t => by simp [F, Algebra.algebraMap_eq_smul_one]) (by simp [F])
  have h2 : (L.l ^ m) • v = 0 := hinj (by rw [map_nsmul, map_zero]; exact hm)
  rw [← Nat.cast_smul_eq_nsmul κ] at h2
  exact (smul_eq_zero.1 h2).resolve_left (by exact_mod_cast pow_ne_zero m L.prime.ne_zero)
end LevelSubgroupIntegrality
end AdelicLattices
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Matrix
noncomputable section
namespace IwahoriModel.AdelicLattices
namespace LevelSubgroupIntegrality
open _root_.IwahoriModel _root_.IwahoriModel.SG _root_.IwahoriModel.IsogenyCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom Inv tp)
open _root_.UnitaryShimuraModels.AbS
variable {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E}
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {L : SplitPlaceIdempotents D.O D.I} {w : D.I}
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {s : 𝓞 k →+* Ω}

theorem lvl_inv (hL : LatticesOfHeckeType) (lw : PELLocalDataAtPlace D L w v) {j : ℕ} (hj : j ≤ 2 * Rank.r) {δ : LocalGL₃ v} (hδ : δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j)
    {N : ℕ} (hN : ¬ L.l ∣ N) {y0 : D.V} (hy : N • y0 ∈ D.Λ) : L.l • ((lw.inc δ)⁻¹ • y0) - L.l • y0 ∈ D.Λ := by
  unfold LatticesOfHeckeType at hL
  have hL' := (hL E v L.l lw.deg).2.1 j hj δ hδ
  rw [← map_inv]
  refine lvl_gen lw (lw.inc δ⁻¹) _ _ L.l N (lw.inc₁ δ⁻¹) (lw.inc₂ δ⁻¹) (lw.inc₀ δ⁻¹) ?_ ?_ hN hy
  · intro a b; have := hL'.1.2 a b; rwa [pow_one] at this
  · intro a b; rw [inv_inv, transpose_apply, map_mul]
    exact mul_le_one' (v_nat L.l) (hL'.2.1 b a)

omit [IsAlgClosed Ω] [CharZero Ω] in
theorem lvl_pt (hL : LatticesOfHeckeType) (lw : PELLocalDataAtPlace D L w v) {i : Lev D} {j : ℕ} (hj : j ≤ 2 * Rank.r) {p p' : InfiniteLevelPoint D s}
    {u u' : NaiveModuliObject i Ω} {δ : LocalGL₃ v} (hδ : δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j) {θ : Hom p.X u.X} {θ' : Hom p'.X u'.X}
    {φ : Hom u.X u'.X}
    (hφ : ∀ y, Hom.app φ _ (Hom.app θ _ (p.μ.η (lw.inc δ • y))) = Hom.app θ' _ (p'.μ.η (L.l • y)))
    {N : ℕ} (hN : ¬ L.l ∣ N) {y0 : D.V} (hy : N • y0 ∈ D.Λ) (P : u.X.Pt (𝟙 _)) (P' : u'.X.Pt (𝟙 _))
    (hP : (p.μ.η y0).1 ≫ Hom.m θ = spm (algebraMap Ω Ω) ≫ P.1)
    (hP' : (p'.μ.η y0).1 ≫ Hom.m θ' = spm (algebraMap Ω Ω) ≫ P'.1) :
    Hom.app φ _ P = L.l • P' := by
  have hsp : spm (algebraMap Ω Ω) = 𝟙 (Sp Ω) := Spec.map_id _
  have e1 : Hom.app φ _ (Hom.app θ _ (p.μ.η y0)) = L.l • Hom.app θ' _ (p'.μ.η y0) := by
    have := hφ ((lw.inc δ)⁻¹ • y0)
    rw [smul_inv_smul, eta_eq p'.μ (lvl_inv hL lw hj hδ hN hy), map_nsmul, map_nsmul] at this
    exact this
  apply Subtype.ext
  have a1 : P.1 = (Hom.app θ _ (p.μ.η y0)).1 := by rw [Hom.app_val, hP, hsp, Category.id_comp]
  rw [Hom.app_val, a1, ← Hom.app_val, e1]
  exact nsmul_val_congr hsp (by rw [Hom.app_val, hP', hsp, Category.id_comp]) _

theorem typ_of_marking_eq (hL : LatticesOfHeckeType) (hO : IsogenyAttachedCharZero) (lw : PELLocalDataAtPlace D L w v) {j : ℕ} (hj : j ≤ 2 * Rank.r) {p p' : InfiniteLevelPoint D s} {δ : LocalGL₃ v}
    (hδ : δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j) (hr : Rel (lw.inc δ) p p') (φ₀ : Hom p.X p'.X)
    (e0 : ∀ y, Hom.app φ₀ _ (p.μ.η (lw.inc δ • y)) = p'.μ.η (L.l ^ 1 • y)) :
    L.IsIsogenyOfHeckeType w j (X := p.toPObj.ob) (Y := p'.toPObj.ob) p.toPObj.cl p'.toPObj.cl φ₀ := by
  unfold LatticesOfHeckeType at hL; unfold IsogenyAttachedCharZero at hO
  have hL' := (hL E v L.l lw.deg).2.1 j hj δ hδ
  have hR := (hO k D L w E v lw Ω s p p' δ 1 hr hL'.1).2 φ₀ e0
  have hdg := hR.dg (2 * Rank.r - j) hL'.2.2
  refine ⟨hR.atPlace₃, hR.dv hL'.2.1, hdg.1, ?_⟩
  have := hdg.2
  rwa [show 4 * Rank.r * 1 - (2 * Rank.r - j) = 2 * Rank.r + j by omega] at this
theorem tyL_of_attached (K : LocalIsogenyCalculus) (hL : LatticesOfHeckeType) (hO : IsogenyAttachedCharZero) (lw : PELLocalDataAtPlace D L w v) (i : Lev D) {j : ℕ}
    (hj : j ≤ 2 * Rank.r) (hn : ¬ L.l ∣ i.n) (hm : ¬ L.l ∣ i.m) (p p' : InfiniteLevelPoint D s) (u u' : NaiveModuliObject i Ω) (φ : Hom u.X u'.X)
    (δ : LocalGL₃ v) (hδ : δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j) (hr : Rel (lw.inc δ) p p') (hA : IsAttachedIsogeny L.l (lw.inc δ) p p' u u' φ) :
    TyL L w j u u' φ := by
  obtain ⟨θ, θ', hθ, hθ', hφ⟩ := hA
  obtain ⟨θi, i1, i2⟩ := inv_ex θ hθ.1
  obtain ⟨θi', j1, j2⟩ := inv_ex θ' hθ'.1
  have e0 : ∀ y, Hom.app (Hom.comp θi' (Hom.comp φ θ)) _ (p.μ.η (lw.inc δ • y)) = p'.μ.η (L.l ^ 1 • y) :=
    fun y => by rw [Hom.comp_app, Hom.comp_app, hφ, ← Hom.comp_app θi' θ', j1, app_id, pow_one]
  have hT := typ_of_marking_eq hL hO lw hj hδ hr _ e0
  have S : IsoSq (X₀ := p.toPObj.ob) (Y₀ := p'.toPObj.ob) (X := toAbelianSchemeWithAction u) (Y := toAbelianSchemeWithAction u') θ θi θ' θi'
      (Hom.comp θi' (Hom.comp φ θ)) φ :=
    ⟨i1, i2, j1, j2, hθ.2.1, hθ'.2.1, by rw [← Hom.comp_assoc, j2, Hom.id_comp]⟩
  have m1 : Mult p.toPObj.cl (pcl u) θ i.t := multiplier_of_locallyIso_pullback p.inv u.u.pol_isInvertible θ i.t hθ.2.2.1
  have m2 : Mult p'.toPObj.cl (pcl u') θ' i.t := multiplier_of_locallyIso_pullback p'.inv u'.u.pol_isInvertible θ' i.t hθ'.2.2.1
  have hTy : L.IsIsogenyOfHeckeType w j (X := toAbelianSchemeWithAction u) (Y := toAbelianSchemeWithAction u') (pcl u) (pcl u') φ :=
    S.typ K.dg K.dv L hT (S.mult hT.mult m1 m2)
  refine ⟨hTy, fun j' => ?_, fun r => ?_⟩
  · exact lvl_pt hL lw hj hδ hφ hn (by rw [nsmul_inv' _ (by have := i.hn; omega)]; exact D.e_mem j') _ _
      (hθ.2.2.2.1 j') (hθ'.2.2.2.1 j')
  · exact lvl_pt hL lw hj hδ hφ hm (i.hx r) _ _ (hθ.2.2.2.2 r) (hθ'.2.2.2.2 r)
end LevelSubgroupIntegrality
end AdelicLattices
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Matrix
noncomputable section
namespace IwahoriModel.AdelicLattices
namespace LevelSubgroupIntegrality
open _root_.IwahoriModel _root_.IwahoriModel.SG _root_.IwahoriModel.IsogenyCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom Inv tp)
open _root_.UnitaryShimuraModels.AbS
variable {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E}
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {L : SplitPlaceIdempotents D.O D.I} {w : D.I}
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {s : 𝓞 k →+* Ω}

theorem cop_mem {N : ℕ} (hN : ¬ L.l ∣ N) {d : D.V} (h1 : L.l • d ∈ D.Λ) (h2 : N • d ∈ D.Λ) : d ∈ D.Λ := by
  obtain ⟨α, β, h⟩ : IsCoprime (L.l : ℤ) (N : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 (by
    rw [Int.gcd_natCast_natCast]; exact (Nat.Prime.coprime_iff_not_dvd L.prime).2 hN)
  have e : d = α • (L.l • d) + β • (N • d) := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, h, one_smul]
  rw [e]; exact D.Λ.add_mem (D.Λ.toAddSubgroup.zsmul_mem h1 α) (D.Λ.toAddSubgroup.zsmul_mem h2 β)

theorem sc' (b : D.G) (m : ℕ) (z : D.V) : b • m • z = m • b • z :=
  map_nsmul (DistribSMul.toAddMonoidHom D.V b) m z

omit [IsAlgClosed Ω] [CharZero Ω] in
theorem inv_smul_sub_mem_lattice (hL : LatticesOfHeckeType) (lw : PELLocalDataAtPlace D L w v) {i : Lev D} {j : ℕ} (hj : j ≤ 2 * Rank.r) {p p'' : InfiniteLevelPoint D s}
    {u u' : NaiveModuliObject i Ω} {δ : LocalGL₃ v} (hδ : δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j) {a : D.G} (ha : ∀ y, a • y ∈ D.Λ ↔ y ∈ D.Λ)
    {θ : Hom p.X u.X} {θ'' : Hom p''.X u'.X} (hθ'' : IsIso (Hom.m θ'')) {φ : Hom u.X u'.X}
    {φ₀ : Hom p.X p''.X} (hsq : Hom.comp φ θ = Hom.comp θ'' φ₀)
    (hφa : ∀ y, Hom.app φ₀ _ (p.μ.η ((lw.inc δ * a) • y)) = p''.μ.η (L.l • y))
    {N : ℕ} (hN : ¬ L.l ∣ N) {y0 : D.V} (hy : N • y0 ∈ D.Λ) (P : u.X.Pt (𝟙 _)) (P' : u'.X.Pt (𝟙 _))
    (hP : (p.μ.η y0).1 ≫ Hom.m θ = spm (algebraMap Ω Ω) ≫ P.1)
    (hP' : (p''.μ.η y0).1 ≫ Hom.m θ'' = spm (algebraMap Ω Ω) ≫ P'.1) (hlv : Hom.app φ _ P = L.l • P') :
    a⁻¹ • y0 - y0 ∈ D.Λ := by
  have hsp : spm (algebraMap Ω Ω) = 𝟙 (Sp Ω) := Spec.map_id _
  have A : (Hom.app θ _ (p.μ.η y0)).1 = P.1 := by rw [Hom.app_val, hP, hsp, Category.id_comp]
  have B : (Hom.app θ'' _ (p''.μ.η y0)).1 = P'.1 := by rw [Hom.app_val, hP', hsp, Category.id_comp]
  have e1 : Hom.app θ'' _ (Hom.app φ₀ _ (p.μ.η y0)) = Hom.app θ'' _ (p''.μ.η (L.l • y0)) := by
    apply Subtype.ext
    rw [← Hom.comp_app, ← hsq, Hom.comp_app, Hom.app_val, A, ← Hom.app_val, hlv, map_nsmul, map_nsmul]
    exact nsmul_val_congr hsp.symm B.symm _
  have := hθ''
  have e2 := _root_.UnitaryShimuraModels.Lvc.app_inj θ'' _ e1
  have e3 := hφa ((lw.inc δ * a)⁻¹ • y0)
  rw [smul_inv_smul, e2] at e3
  have hX : L.l • ((lw.inc δ * a)⁻¹ • y0) - L.l • y0 ∈ D.Λ :=
    (p''.μ.ker _).1 (by rw [map_sub, ← e3, sub_self])
  have hY : a⁻¹ • (L.l • ((lw.inc δ)⁻¹ • y0) - L.l • y0) ∈ D.Λ :=
    (ha _).1 (by rw [smul_inv_smul]; exact lvl_inv hL lw hj hδ hN hy)
  have h1 : L.l • (a⁻¹ • y0 - y0) ∈ D.Λ := by
    have := D.Λ.sub_mem hX hY
    rwa [_root_.mul_inv_rev, mul_smul, smul_sub a⁻¹, sc', sc', sub_sub_sub_cancel_left, ← smul_sub] at this
  have h2 : N • (a⁻¹ • y0 - y0) ∈ D.Λ := by
    rw [smul_sub, ← sc']; exact D.Λ.sub_mem ((ha _).1 (by rw [smul_inv_smul]; exact hy)) hy
  exact cop_mem hN h1 h2
end LevelSubgroupIntegrality
end AdelicLattices
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Matrix
noncomputable section
namespace IwahoriModel.AdelicLattices
namespace LevelSubgroupIntegrality
open _root_.IwahoriModel _root_.IwahoriModel.SG _root_.IwahoriModel.IsogenyCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom Inv tp)
open _root_.UnitaryShimuraModels.AbS
variable {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E}
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {L : SplitPlaceIdempotents D.O D.I} {w : D.I}
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {s : 𝓞 k →+* Ω}

omit [IsAlgClosed Ω] [CharZero Ω] in
theorem multiplier_conj_levelMaps (K : LocalIsogenyCalculus) {i : Lev D} {p p'' : InfiniteLevelPoint D s} {u u' : NaiveModuliObject i Ω} {θ : Hom p.X u.X} {θi : Hom u.X p.X}
    {θ'' : Hom p''.X u'.X} {θi'' : Hom u'.X p''.X} {φ : Hom u.X u'.X} {m : ℕ}
    (i1 : Hom.comp θi θ = Hom.id _) (i2 : Hom.comp θ θi = Hom.id _) (j2 : Hom.comp θ'' θi'' = Hom.id _)
    (m1 : Mult p.toPObj.cl (pcl u) θ i.t) (m2 : Mult p''.toPObj.cl (pcl u') θ'' i.t)
    (hM : Mult (pcl u) (pcl u') φ m) :
    Mult p.toPObj.cl p''.toPObj.cl (Hom.comp θi'' (Hom.comp φ θ)) m := by
  have hA := K.adj
  unfold AdjCalc at hA
  have ht : 0 < i.t := by have := i.ht; omega
  have c1 := ((hA Ω D.g p.X u.X p.toPObj.cl (pcl u)).1 θ (i.t • θi) i.t ht m1 (by rw [Hom.nsmul_comp, i1])).2
  have sq : Hom.comp (Hom.comp θi'' (Hom.comp φ θ)) θi = Hom.comp θi'' φ := by
    rw [Hom.comp_assoc, Hom.comp_assoc, i2, Hom.comp_id]
  refine (hA Ω D.g u.X p.X (pcl u) p.toPObj.cl).2.2.1 p''.X _ (i.t • θi) θ _ i.t m i.t ht ht
    (by rw [Hom.comp_nsmul, i2]) c1 ?_
  intro T t' x y
  have ex : ∀ z : u'.X.Pt t', Hom.app θ'' t' (Hom.app θi'' t' z) = z := fun z => by
    rw [← Hom.comp_app, j2, app_id]
  have key := m2 T t' (Hom.app θi'' t' (Hom.app φ t' x)) (Hom.app θi'' t' (Hom.app φ t' y))
  rw [ex, ex, hM] at key
  rw [Hom.comp_nsmul, sq, Hom.app_nsmul, Hom.app_nsmul, Hom.comp_app, Hom.comp_app,
    _root_.UnitaryShimuraModels.Cl.bil_nsmul_left, _root_.UnitaryShimuraModels.Cl.bil_nsmul_right, ← key, mul_smul]

theorem exists_attached_of_tyL (K : LocalIsogenyCalculus) (hL : LatticesOfHeckeType) (hT : TypeIsogenyFromLattice) (hLC : LevelStructureCalculus) (lw : PELLocalDataAtPlace D L w v) (i : Lev D) {j : ℕ}
    (hj : j ≤ 2 * Rank.r) (hn : ¬ L.l ∣ i.n) (hm : ¬ L.l ∣ i.m) (hdis : IsUnit (s D.dis)) (p : InfiniteLevelPoint D s)
    (u u' : NaiveModuliObject i Ω) (φ : Hom u.X u'.X) (hu : IsImageAtLevel i p u) (hadm : u'.Adm s) (hty : TyL L w j u u' φ) :
    ∃ δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j, ∃ p', Rel (lw.inc δ) p p' ∧ IsAttachedIsogeny L.l (lw.inc δ) p p' u u' φ := by
  have hLC' := hLC; have hT' := hT
  unfold LevelStructureCalculus at hLC'; unfold TypeIsogenyFromLattice at hT'
  obtain ⟨p'', hu''⟩ := ((hLC' k D Ω s i hdis).1 u').1 hadm
  obtain ⟨θ, hθ⟩ := hu
  obtain ⟨θ'', hθ''⟩ := hu''
  obtain ⟨θi, i1, i2⟩ := inv_ex θ hθ.1
  obtain ⟨θi'', j1, j2⟩ := inv_ex θ'' hθ''.1
  have S : IsoSq (X₀ := p.toPObj.ob) (Y₀ := p''.toPObj.ob) (X := toAbelianSchemeWithAction u) (Y := toAbelianSchemeWithAction u') θ θi θ'' θi''
      (Hom.comp θi'' (Hom.comp φ θ)) φ :=
    ⟨i1, i2, j1, j2, hθ.2.1, hθ''.2.1, by rw [← Hom.comp_assoc, j2, Hom.id_comp]⟩
  have m1 : Mult p.toPObj.cl (pcl u) θ i.t := multiplier_of_locallyIso_pullback p.inv u.u.pol_isInvertible θ i.t hθ.2.2.1
  have m2 : Mult p''.toPObj.cl (pcl u') θ'' i.t := multiplier_of_locallyIso_pullback p''.inv u'.u.pol_isInvertible θ'' i.t hθ''.2.2.1
  have hAt := S.symm.atPlace₃ L hty.1.toAtW (multiplier_conj_levelMaps K i1 i2 j2 m1 m2 hty.1.toAtW.mult)
  have hDv := S.symm.dv1 L hty.1.dv
  have hDg := S.symm.dg K.dg K.dv L (IsoSq.isQ_of_atPlace L hty.1.toAtW) hty.1.dg
  obtain ⟨d, -⟩ := p.kott
  have hcard := card_kernelAt_eq_order K L w d _ hDg
  obtain ⟨δ, hδ, a, ha, hra, hφa, -, -⟩ := hT' k D L w E v lw Ω s p p'' _ j hdis hj hAt hDv hcard
  have hinv : ∀ y, a⁻¹ • y ∈ D.Λ ↔ y ∈ D.Λ := fun y => by rw [← ha, smul_inv_smul]
  obtain ⟨μ, hμ⟩ := IwahoriModel.SG.Lvc.exists_twist p'' hinv
  let p' : InfiniteLevelPoint D s := { p'' with μ := μ }
  refine ⟨δ, hδ, p', ?_, θ, θ'', hθ, ⟨hθ''.1, hθ''.2.1, hθ''.2.2.1, fun j' => ?_, fun r => ?_⟩, fun y => ?_⟩
  · obtain ⟨m', c, c', ψ, h1, h2, h3, h4, h5, h6⟩ := hra
    refine ⟨m', c, c', ψ, h1, h2, h3, h4, h5, fun y => ?_⟩
    have := h6 (a⁻¹ • y)
    rw [mul_smul, smul_inv_smul] at this
    show _ = μ.η _
    rw [this, hμ, sc']
  · show (μ.η _).1 ≫ _ = _
    rw [hμ, eta_eq p''.μ (inv_smul_sub_mem_lattice hL lw hj hδ ha hθ''.1 S.sq hφa hn
      (by rw [nsmul_inv' _ (by have := i.hn; omega)]; exact D.e_mem j') _ _
      (hθ.2.2.2.1 j') (hθ''.2.2.2.1 j') (hty.2.1 j'))]
    exact hθ''.2.2.2.1 j'
  · show (μ.η _).1 ≫ _ = _
    rw [hμ, eta_eq p''.μ (inv_smul_sub_mem_lattice hL lw hj hδ ha hθ''.1 S.sq hφa hm (i.hx r) _ _
      (hθ.2.2.2.2 r) (hθ''.2.2.2.2 r) (hty.2.2 r))]
    exact hθ''.2.2.2.2 r
  · show _ = Hom.app θ'' _ (μ.η _)
    rw [hμ, ← Hom.comp_app, S.sq, Hom.comp_app]
    have := hφa (a⁻¹ • y)
    rw [mul_smul, smul_inv_smul] at this
    rw [this, sc']
end LevelSubgroupIntegrality
end AdelicLattices
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry UnitaryShimuraModels UnitaryShimuraModels.AbS
noncomputable section
namespace IwahoriModel.ModuliPoints.SmoothSchemeStalks
open _root_.DerivedPatching.SmoothSchemeStalks (PP MorphismOverDenseBase ad ad_congr add_points_comp_structure comp_ad denseRange_spm_of_injective ext_B mk nzd p₁ p₂ snd_proj_comp_structure red_of_smooth sub_points_congr sb_zr_eq_self specMap_comp_specMap₁₂ spread tP zr zr_eq_of_eq zr_comp_f)

theorem zero_comp_baseChange {A A' : Type} [CommRing A] [CommRing A'] {φ : A →+* A'} {g : ℕ} {X : AbS A g} {X' : AbS A' g}
    {gA : X'.A ⟶ X.A} (h : IsBC φ X X' gA) {T : SmallScheme₄} (t' : T ⟶ Sp A') :
    (0 : X'.Pt t').1 ≫ gA = zr X (t' ≫ spm φ) := by
  have hz : ((0 : X'.Pt t').1 ≫ gA) ≫ X.f = t' ≫ spm φ := by
    rw [Category.assoc, h.pb.w, ← Category.assoc, (0 : X'.Pt t').2]
  have h1 : mk X _ _ hz + mk X _ _ hz = mk X _ _ hz := by
    refine Subtype.ext ?_
    have := h.add t' (0 : X'.Pt t') 0
    rw [add_zero] at this
    exact this.symm
  have h2 : mk X _ _ hz = 0 := add_eq_left.1 h1
  exact congrArg Subtype.val h2

end IwahoriModel.ModuliPoints.SmoothSchemeStalks

namespace IwahoriModel.SG
open _root_.DerivedPatching.SmoothSchemeStalks (PP MorphismOverDenseBase ad ad_congr add_points_comp_structure comp_ad denseRange_spm_of_injective ext_B mk nzd p₁ p₂ snd_proj_comp_structure red_of_smooth sub_points_congr sb_zr_eq_self specMap_comp_specMap₁₂ spread tP zr zr_eq_of_eq zr_comp_f)
open _root_.IwahoriModel.ModuliPoints.SmoothSchemeStalks

theorem homSpread_holds : HomSpread := by
  intro R _ _ C _ _ sC hsC g g' X Y X' Y' gX gY hX hY Φ'
  let M := (nonZeroDivisors R).map sC
  have hM : M ≤ nonZeroDivisors C := nzd sC hsC
  have hs : Smooth X.f := X.bundle.smooth
  have hsY : Smooth Y.f := Y.bundle.smooth
  have hpX : IsProper X.f := X.bundle.proper
  have hpY : IsProper Y.f := Y.bundle.proper
  let L := Localization M
  obtain ⟨s, hsM, ρ, u, hov, hcomp⟩ := spread M hM hX hY (Hom.m Φ') (Hom.over Φ')
  let ιB := spm (algebraMap C (Localization.Away s))
  have hinj : Function.Injective (algebraMap C (Localization.Away s)) :=
    IsLocalization.injective _ (Submonoid.powers_le.2 (hM hsM))
  let G : MorphismOverDenseBase X Y := ⟨Sp (Localization.Away s), ιB, inferInstance, denseRange_spm_of_injective _ hinj, u, hov⟩
  obtain ⟨n, hn, hchar⟩ := G.extend _root_.UnitaryShimuraModels.bcEx_holds R sC hsC hs
  let αL := spm (algebraMap C L)
  have dL : DenseRange αL := denseRange_spm_of_injective _ (IsLocalization.injective L hM)
  have hrX : IsReduced X.A := red_of_smooth R (X.f ≫ spm sC)
  have hrP : IsReduced (PP X) := red_of_smooth R (tP X ≫ spm sC)
  let r₀ : X'.A ⟶ Sp (Localization.Away s) := X'.f ≫ spm ρ.toRingHom
  have hρ : spm ρ.toRingHom ≫ ιB = αL := by
    have h3 : ρ.toRingHom.comp (algebraMap C _) = algebraMap C L := ρ.comp_algebraMap
    rw [DerivedPatching.SmoothSchemeStalks.specMap_comp_specMap₁₂, h3]
  have hr₀ : r₀ ≫ ιB = X'.f ≫ αL := by simp only [r₀, Category.assoc, hρ]
  have hc : gX ≫ X.f = r₀ ≫ ιB := by rw [hr₀]; exact hX.pb.w
  have hgen : ∀ {W : SmallScheme₄} (c : W ⟶ X'.A) (h₁), G.U0 (c ≫ gX) (c ≫ r₀) h₁ = c ≫ Hom.m Φ' ≫ gY := fun c h₁ => by
    rw [← hcomp hc, ← G.comp_U0 c gX r₀ hc]
    rfl
  have hKey : gX ≫ n = Hom.m Φ' ≫ gY := by
    have hz : zr X (r₀ ≫ ιB) = (0 : X'.Pt X'.f).1 ≫ gX := (zr_eq_of_eq X hr₀).trans (zero_comp_baseChange hX X'.f).symm
    have z₂ : (0 : X'.Pt X'.f).1 ≫ X'.f = X'.f := (0 : X'.Pt X'.f).2
    have hzr : (0 : X'.Pt X'.f).1 ≫ r₀ = r₀ := by simp only [r₀]; rw [← Category.assoc, z₂]
    have hz₁ : ((0 : X'.Pt X'.f).1 ≫ gX) ≫ X.f = ((0 : X'.Pt X'.f).1 ≫ r₀) ≫ ιB := by
      rw [← hz, hzr, zr_comp_f]
    have U0z : G.U0 (zr X (r₀ ≫ ιB)) r₀ (zr_comp_f X _) = zr Y (r₀ ≫ ιB) := by
      calc G.U0 (zr X (r₀ ≫ ιB)) r₀ (zr_comp_f X _) = G.U0 ((0 : X'.Pt X'.f).1 ≫ gX) ((0 : X'.Pt X'.f).1 ≫ r₀) hz₁ :=
            G.U0_congr _ _ hz hzr.symm
        _ = (0 : X'.Pt X'.f).1 ≫ Hom.m Φ' ≫ gY := hgen _ _
        _ = (0 : Y'.Pt X'.f).1 ≫ gY := by
            rw [← Category.assoc]
            exact congrArg (· ≫ gY) (congrArg Subtype.val (map_zero (Hom.app Φ' X'.f)))
        _ = zr Y (X'.f ≫ αL) := zero_comp_baseChange hY X'.f
        _ = zr Y (r₀ ≫ ιB) := (zr_eq_of_eq Y hr₀).symm
    have hU : G.U0 gX r₀ hc = Hom.m Φ' ≫ gY := hcomp hc
    have hx' : (Hom.m Φ' ≫ gY) ≫ Y.f = r₀ ≫ ιB := by rw [← hU]; exact G.U0_comp_structure _ _ _
    rw [hchar gX r₀ hc]
    exact (sub_points_congr Y _ _ hx' (zr_comp_f Y _) rfl hU U0z).trans (sb_zr_eq_self Y _ _ hx' _)
  have lft : ∀ {W : SmallScheme₄} (c : W ⟶ X.A) (r : W ⟶ Sp L), c ≫ X.f = r ≫ αL →
      ∃ c' : W ⟶ X'.A, c' ≫ gX = c ∧ c' ≫ X'.f = r := fun c r h =>
    ⟨hX.pb.lift c r h, hX.pb.lift_fst _ _ _, hX.pb.lift_snd _ _ _⟩
  let A := ad X (tP X) (p₁ X) (p₂ X) rfl (snd_proj_comp_structure X)
  have hAov : A ≫ X.f = tP X := add_points_comp_structure _ _ _ _ _ _
  have ovn₁ : (p₁ X ≫ n) ≫ Y.f = tP X := by rw [Category.assoc, hn]
  have ovn₂ : (p₂ X ≫ n) ≫ Y.f = tP X := by rw [Category.assoc, hn, snd_proj_comp_structure]
  have hAn : A ≫ n = ad Y (tP X) (p₁ X ≫ n) (p₂ X ≫ n) ovn₁ ovn₂ := by
    refine ext_B αL dL (tP X) Y.f _ _ (by rw [Category.assoc, hn, hAov]) (add_points_comp_structure _ _ _ _ _ _) fun {W} c r hcr => ?_
    have h₁ : (c ≫ p₁ X) ≫ X.f = r ≫ αL := by rw [Category.assoc]; exact hcr
    have h₂ : (c ≫ p₂ X) ≫ X.f = r ≫ αL := by rw [Category.assoc, snd_proj_comp_structure]; exact hcr
    obtain ⟨c₁, e₁, f₁⟩ := lft _ r h₁
    obtain ⟨c₂, e₂, f₂⟩ := lft _ r h₂
    let x' : X'.Pt r := mk X' r c₁ f₁
    let y' : X'.Pt r := mk X' r c₂ f₂
    have a₁ := hX.add r x' y'
    have a₂ := hY.add r (Hom.app Φ' r x') (Hom.app Φ' r y')
    have b₁ : c ≫ A = (x' + y').1 ≫ gX := by
      rw [a₁]
      show c ≫ A = ad X (r ≫ αL) (c₁ ≫ gX) (c₂ ≫ gX) _ _
      rw [comp_ad]
      exact ad_congr X _ _ _ _ hcr e₁.symm e₂.symm
    have b₂ : (x' + y').1 ≫ Hom.m Φ' = (Hom.app Φ' r x' + Hom.app Φ' r y').1 :=
      congrArg Subtype.val (map_add (Hom.app Φ' r) x' y')
    rw [← Category.assoc, b₁, Category.assoc, hKey, comp_ad, ← Category.assoc, b₂, a₂]
    show ad Y (r ≫ αL) ((c₁ ≫ Hom.m Φ') ≫ gY) ((c₂ ≫ Hom.m Φ') ≫ gY) _ _ = _
    refine ad_congr Y _ _ _ _ hcr.symm ?_ ?_
    · rw [Category.assoc, ← hKey, ← Category.assoc, e₁, Category.assoc]
    · rw [Category.assoc, ← hKey, ← Category.assoc, e₂, Category.assoc]
  have hadd : IsHom X Y ⟨n, hn⟩ := by
    intro T t x y
    let l : T ⟶ PP X := pullback.lift x.1 y.1 (x.2.trans y.2.symm)
    have l₁ : l ≫ p₁ X = x.1 := pullback.lift_fst _ _ _
    have l₂ : l ≫ p₂ X = y.1 := pullback.lift_snd _ _ _
    have ht : l ≫ tP X = t := by
      show l ≫ p₁ X ≫ X.f = t
      rw [reassoc_of% l₁]
      exact x.2
    have e₁ : (x + y).1 = l ≫ A := by
      show ad X t x.1 y.1 x.2 y.2 = l ≫ A
      rw [comp_ad]
      exact ad_congr X _ _ _ _ ht.symm l₁.symm l₂.symm
    refine Subtype.ext ?_
    show (x + y).1 ≫ n = ad Y t (x.1 ≫ n) (y.1 ≫ n) _ _
    rw [e₁, Category.assoc, hAn, comp_ad]
    exact ad_congr Y _ _ _ _ ht (by rw [← Category.assoc, l₁]) (by rw [← Category.assoc, l₂])
  refine ⟨⟨⟨n, hn⟩, hadd⟩, hKey.symm, fun Φ₂ h₂ => Hom.ext' ?_⟩
  refine ext_B αL dL X.f Y.f _ _ (Hom.over Φ₂) hn fun {W} c r hcr => ?_
  obtain ⟨c', e, -⟩ := lft c r hcr
  show c ≫ Hom.m Φ₂ = c ≫ n
  rw [← e, Category.assoc, Category.assoc, ← h₂, hKey]

end IwahoriModel.SG

end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
namespace SG.Lvc.PolarizationRootMarking
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Lvc
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} {i : Lev D}
structure PolarizationRootDatum (u : NaiveModuliObject i Ω) (μ : Mark D u.X u.ι u.u.pol i.t) : Type 1 where
  M : u.X.A.Modules
  inv : Inv M
  ker : KEq u.X M 1
  nrm : Nrm u.X u.ι (D.a : D.O) M
  ros : Ros u.X u.ι M
  pos : Pos u.X M
  ν : Mark D u.X u.ι M 1
  hν : ∀ y, ν.η y = μ.η y
  li : LocallyIsomorphicOnBase u.X u.u.pol (tp M i.t)
def PolarizationRootDatum.toInfiniteLevelPoint {u : NaiveModuliObject i Ω} {μ : Mark D u.X u.ι u.u.pol i.t} (r : PolarizationRootDatum u μ) (hk : KottwitzCondition D s u.X u.ι) : InfiniteLevelPoint D s :=
  { X := u.X, i := u.ι, L := r.M, inv := r.inv, ker := r.ker, nrm := r.nrm, ros := r.ros, pos := r.pos, kott := hk,
    μ := r.ν }
variable [IsAlgClosed Ω] [CharZero Ω]
theorem nonempty_polarizationRootDatum (bc : AbelianSchemeBaseChangeExists) (u : NaiveModuliObject i Ω) (hk : KottwitzCondition D s u.X u.ι) (μ : Mark D u.X u.ι u.u.pol i.t)
    (h1 : ∀ j, (μ.η ((i.n : ℚ)⁻¹ • D.e j)).1 = spm (algebraMap Ω Ω) ≫ (u.u.P j).1)
    (h2 : ∀ r, (μ.η (i.x r)).1 = spm (algebraMap Ω Ω) ≫ (u.Q r).1) : Nonempty (PolarizationRootDatum u μ) := by
  have K := polarisationKernel_eq_torsion_of_admissible (s := s) u ⟨hk, μ, h1, h2⟩
  have hL : Inv u.u.pol := u.u.pol_isInvertible
  have ht := t_pos i
  obtain ⟨c1, c2, c3, c4, -⟩ := clCalc_of_bcEx bc Ω D.g D.g u.X u.X
  obtain ⟨r1, r2, -, -, r5⟩ := rosatiCalculus_of_clCalc (clCalc_of_bcEx bc) Ω D.g u.X D.O u.ι
  obtain ⟨r5, r6, r7⟩ := r5 D.a D.t₀ D.a.2 D.odd D.a_tr
  obtain ⟨M₀, h₀, e₀⟩ := RosatiCalculusLemmas.root i.t u.u.pol hL ht fun x => (K Ω x).2
  have ro := (r2 _ _ h₀ ht).1 (r1 _ _ hL (invertible_tensorPower h₀ _) e₀ u.ros)
  obtain ⟨M, hM, e, hn⟩ := r7 M₀ h₀ ro
  have e' : SameCl u.X u.u.pol (tp M i.t) :=
    c1.trans (x := ⟨_, hL⟩) (y := ⟨_, invertible_tensorPower h₀ _⟩) (z := ⟨_, invertible_tensorPower hM _⟩) e₀ ((c4 _ _ _ h₀ hM ht).2 e)
  have li := (locallyIso_iff_class_eq hL (invertible_tensorPower hM _)).1 (r5 _ _ hL (invertible_tensorPower hM _) e' u.nrm (r6 _ _ hM hn))
  obtain ⟨ε⟩ := cl_eq.1 li
  have K1 : KEq u.X M 1 := RosatiCalculusLemmas.keq 1 hM one_pos fun x => by
    obtain ⟨y, rfl⟩ := RosatiCalculusLemmas.exists_nsmul_eq_point₃ i.t ht x
    rw [one_smul, ← K Ω y]
    exact (RosatiCalculusLemmas.memKernel_iff_nsmul_of_sameCl hL hM e' y).symm
  have hp : Pos u.X u.u.pol := fun k' _ _ sk => by
    have := u.u.pol_finrank k' sk
    exact (Nat.succ_pos _).trans_eq this.symm
  refine ⟨{ M := M, inv := hM, ker := K1, nrm := hn, ros := r1 _ _ h₀ hM e ro,
            pos := (RosatiCalculusLemmas.pos_root _ _ hL hM ht ht K e').1 hp, ν := ⟨μ.η, μ.lin, μ.ker, μ.surj, ?_⟩, hν := fun _ => rfl,
            li := r5 _ _ hL (invertible_tensorPower hM _) e' u.nrm (r6 _ _ hM hn) }⟩
  obtain ⟨ζ, hζ, hw⟩ := μ.weil
  refine ⟨ζ, hζ, fun m y y' hm hy hy' => ?_⟩
  have a : ∀ z : D.V, m • z ∈ D.Λ → (m * i.t) • (i.t : ℚ)⁻¹ • z ∈ D.Λ := fun z hz => by
    rwa [mul_smul, nsmul_inv _ ht]
  have := (W.root hM hm ht (eta_tors μ (a y hy)) (eta_tors μ (a y' hy'))).1
    (W.iso ε.symm (hw _ _ _ (Nat.mul_pos hm ht) (a y hy) (a y' hy')))
  rw [← map_nsmul, ← map_nsmul, nsmul_inv _ ht, nsmul_inv _ ht, mul_smul, mul_smul, nsmul_inv _ ht,
    map_nsmul D.ψ i.t, AddMonoidHom.nsmul_apply, ← map_nsmul, nsmul_inv _ ht] at this
  rw [one_mul]
  exact this
theorem exists_marking_of_isLevelImageBy {p : InfiniteLevelPoint D s} {u : NaiveModuliObject i Ω} {θ : Hom p.X u.X} (h : IsogenyCorrespondence.IsLevelImageBy i p u θ) :
    ∃ μ : Mark D u.X u.ι u.u.pol i.t, ∀ y, μ.η y = Hom.app θ _ (p.μ.η y) := by
  obtain ⟨hθ, hl, hp, h1, h2⟩ := h
  have hL : Inv u.u.pol := u.u.pol_isInvertible
  obtain ⟨ε⟩ := cl_eq.1 ((locallyIso_iff_class_eq (invertible_pullback _ hL) (invertible_tensorPower p.inv _)).1 hp)
  refine ⟨⟨(Hom.app θ _).comp p.μ.η, fun b y => ?_, fun y => ?_, fun x n hn hx => ?_, ?_⟩, fun _ => rfl⟩
  · exact (congrArg (Hom.app θ _) (p.μ.lin b y)).trans (app_orderActionOnPoints hl b _)
  · exact (map_eq_zero_iff _ (app_inj θ _)).trans (p.μ.ker y)
  · obtain ⟨x, rfl⟩ := app_surj θ _ x
    obtain ⟨y, rfl⟩ := p.μ.surj x n hn (app_inj θ _ (by rw [map_nsmul, hx, map_zero]))
    exact ⟨y, rfl⟩
  obtain ⟨ζ, hζ, hw⟩ := p.μ.weil
  refine ⟨ζ, hζ, fun m y y' hm hy hy' => ?_⟩
  have hx := eta_tors p.μ hy
  have hx' := eta_tors p.μ hy'
  obtain ⟨c, hc, -⟩ := W.existsUnique_weilPairing_value (x := Hom.app θ _ (p.μ.η y)) (y := Hom.app θ _ (p.μ.η y')) hL hm
    (by rw [← map_nsmul, hx, map_zero]) (by rw [← map_nsmul, hx', map_zero])
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (t_pos i).ne'
  have h3 := W.tp p.inv hm hx hx' (hw m y y' hm hy hy') r
  rw [← Nat.succ_eq_add_one, ← hr] at h3
  have := (W.existsUnique_weilPairing_value (invertible_pullback _ hL) hm hx hx').unique (W.pb θ hx hc) (h3.iso ε)
  rw [this, ← Units.val_pow_eq_pow_val, ← map_pow, ← ofAdd_nsmul, one_mul, ← AddMonoidHom.nsmul_apply,
    ← map_nsmul, ← mul_smul] at hc
  exact hc
theorem PolarizationRootDatum.isLevelImageBy_toInfiniteLevelPoint_id {u : NaiveModuliObject i Ω} {μ : Mark D u.X u.ι u.u.pol i.t} (r : PolarizationRootDatum u μ) (hk : KottwitzCondition D s u.X u.ι)
    (h1 : ∀ j, (μ.η ((i.n : ℚ)⁻¹ • D.e j)).1 = spm (algebraMap Ω Ω) ≫ (u.u.P j).1)
    (h2 : ∀ r, (μ.η (i.x r)).1 = spm (algebraMap Ω Ω) ≫ (u.Q r).1) : IsogenyCorrespondence.IsLevelImageBy i (r.toInfiniteLevelPoint hk) u (Hom.id u.X) := by
  have hL : Inv u.u.pol := u.u.pol_isInvertible
  refine ⟨(inferInstance : IsIso (𝟙 u.X.A)), isOrderLinearHom_iff.2 fun b => (Category.comp_id _).trans (Category.id_comp _).symm,
    (lIso_pb_iff_pbc_cl_eq hL (invertible_tensorPower r.inv _)).2 ((picPullback_id _).trans ((locallyIso_iff_class_eq hL (invertible_tensorPower r.inv _)).1 r.li)),
    fun j => (Category.comp_id _).trans ?_, fun j => (Category.comp_id _).trans ?_⟩
  · show (r.ν.η _).1 = _
    rw [r.hν]; exact h1 j
  · show (r.ν.η _).1 = _
    rw [r.hν]; exact h2 j
end SG.Lvc.PolarizationRootMarking
end
end IwahoriModel
end
end
