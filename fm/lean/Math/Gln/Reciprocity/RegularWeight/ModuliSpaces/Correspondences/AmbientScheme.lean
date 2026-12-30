import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.Statement
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.ProjectiveSpace
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ValuativeReduction
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.AdmissibleGeometricPoints
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.ReductionSystems
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ObjectDescent
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyRelation
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.UnramifiedAlgebraPoints
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.ValuationRingHomomorphisms
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.StrictlyHenselianRings
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.LinearAlgebra.Endomorphisms.ResidueRangeIndexDeterminant
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.RelationCalculus
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence
open _root_.MiddleDegreeVanishing (SmoothAmbientOverTrait)
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
open _root_.IwahoriModel.SG
def AmbientSchemeExists : Prop := ∀ (c : Cx) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (𝒪 : ValuationSubring Ω)
  [EtaleCohomologyTheory.Trait 𝒪 Ω] (r : c.O₀ →+* 𝒪) [IsLocalHom r], Function.Injective r →
  (∀ x : Ω, IsAlgebraic (𝒪.subtype.comp r).range x) → Algebra.IsAlgebraic ℚ Ω → ValuedInNumberField r →
  ∃ (A : SmoothAmbientOverTrait 𝒪 Ω c.dm) (a : A.X ⟶ c.S.X), IsPullback a A.f c.S.f (spm r)
namespace AmbientCorrespondenceLifts
theorem qcS (c : Cx) : QuasiCompact c.S.f := by
  have := _root_.UnitaryShimuraModels.ShimuraModelExistence.of_qproj _ c.S.qp
  have := c.S.cl
  unfold IwahoriModel.SG.Sh.f
  infer_instance
theorem sepOf {X : SmallScheme₄} {R : Type} [CommRing R] (f : X ⟶ Sp R) [IsSeparated f] : X.IsSeparated :=
  ⟨by rw [← terminal.comp_from f]; infer_instance⟩
end AmbientCorrespondenceLifts
theorem AmbientCorrespondenceLifts.ambientSchemeExists₂ : AmbientSchemeExists := by
  intro c Ω _ _ _ 𝒪 _ r _ _ _ _ _
  have P := IsPullback.of_hasPullback c.fb (spm r)
  have Q := IsPullback.of_hasPullback c.j (pullback.fst c.fb (spm r))
  have PQ : IsPullback (pullback.fst c.j (pullback.fst c.fb (spm r)))
      (pullback.snd c.j (pullback.fst c.fb (spm r)) ≫ pullback.snd c.fb (spm r)) c.S.f (spm r) := by
    have := Q.paste_vert P
    rwa [c.jf] at this
  have := AmbientCorrespondenceLifts.qcS c
  have hpr : IsProper (pullback.snd c.fb (spm r)) := (c.proj.bc r P).isProper
  have hqc : QuasiCompact (pullback.snd c.j (pullback.fst c.fb (spm r)) ≫ pullback.snd c.fb (spm r)) :=
    MorphismProperty.of_isPullback PQ ‹_›
  have hsm : SmoothOfRelativeDimension c.dm
      (pullback.snd c.j (pullback.fst c.fb (spm r)) ≫ pullback.snd c.fb (spm r)) := by
    have := smoothOfRelativeDimension_isStableUnderBaseChange (n := c.dm)
    exact MorphismProperty.of_isPullback (P := fun {_ _} f => SmoothOfRelativeDimension c.dm f) PQ c.sm
  have hcp : CompactSpace ↥(pullback c.j (pullback.fst c.fb (spm r))) :=
    QuasiCompact.compactSpace_of_compactSpace
      (pullback.snd c.j (pullback.fst c.fb (spm r)) ≫ pullback.snd c.fb (spm r))
  have hsp := AmbientCorrespondenceLifts.sepOf (pullback.snd c.j (pullback.fst c.fb (spm r)) ≫ pullback.snd c.fb (spm r))
  let f := pullback.snd c.j (pullback.fst c.fb (spm r)) ≫ pullback.snd c.fb (spm r)
  exact ⟨{ X := _, f := f, qs := ⟨hcp, hsp⟩, Xb := _, fb := pullback.snd c.fb (spm r), proj := c.proj.bc r P,
           j := pullback.snd c.j (pullback.fst c.fb (spm r)), jf := rfl,
           Xe := pullback f (spm (algebraMap 𝒪 Ω)), g := pullback.fst _ _, fe := pullback.snd _ _,
           sqe := IsPullback.of_hasPullback _ _,
           Xs := pullback f (spm (residue 𝒪)), i := pullback.fst _ _, fs := pullback.snd _ _,
           sqs := IsPullback.of_hasPullback _ _ }, pullback.fst _ _, PQ⟩
end IwahoriModel.IsogenyCorrespondence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel.DivisibilityDegreeOnPoints
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.PlacesAboveResidueChar _root_.IwahoriModel.OrderActionQuasiInverse
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] (L : SplitPlaceIdempotents O W)
variable {R : Type} [CommRing R] {g : ℕ} {X : AbelianSchemeWithAction O R g} {S : SmallScheme₄} {t : S ⟶ Sp R}

theorem kill {w : W} {n : ℕ} {x : X.X.Pt t} (h1 : L.l ^ n • x = 0) (h2 : orderActionOnPoints X.i ((1 - L.e w) ^ n) x = 0)
    {c b' b'' : O} (hc : c = (L.l : O) ^ n * b' + (1 - L.e w) ^ n * b'') : orderActionOnPoints X.i c x = 0 := by
  rw [hc, pt_add, mul_comm _ b', ← Nat.cast_pow, pt_kill _ _ _ _ h1, mul_comm _ b'', pt_mul _ b'', h2, zero_add]
  exact map_zero _

theorem primaryTorsion_exponent_mono {w : W} {n m : ℕ} (h : n ≤ m) {x : X.X.Pt t} (h1 : L.l ^ n • x = 0)
    (h2 : orderActionOnPoints X.i ((1 - L.e w) ^ n) x = 0) : L.l ^ m • x = 0 ∧ orderActionOnPoints X.i ((1 - L.e w) ^ m) x = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨by rw [pow_add, mul_comm, mul_smul, h1, smul_zero], ?_⟩
  rw [pow_add, mul_comm, pt_mul, h2]
  exact map_zero _

theorem primaryTorsion_zero (w : W) : L.IsPrimaryPoint X w (0 : X.X.Pt t) := ⟨0, by simp, map_zero _⟩

theorem primaryTorsion_sub {w : W} {x y : X.X.Pt t} (hx : L.IsPrimaryPoint X w x) (hy : L.IsPrimaryPoint X w y) : L.IsPrimaryPoint X w (x - y) := by
  obtain ⟨n, h1, h2⟩ := hx
  obtain ⟨m, h3, h4⟩ := hy
  obtain ⟨a1, a2⟩ := primaryTorsion_exponent_mono L (Nat.le_add_right n m) h1 h2
  obtain ⟨a3, a4⟩ := primaryTorsion_exponent_mono L (Nat.le_add_left m n) h3 h4
  refine ⟨n + m, by rw [smul_sub, a1, a3, sub_zero], ?_⟩
  show Hom.app _ _ _ = 0
  rw [map_sub]
  exact sub_eq_zero.2 (a2.trans a4.symm)

theorem primaryTorsion_act {w : W} {x : X.X.Pt t} (b : O) (hx : L.IsPrimaryPoint X w x) : L.IsPrimaryPoint X w (orderActionOnPoints X.i b x) := by
  obtain ⟨n, h1, h2⟩ := hx
  refine ⟨n, ?_, ?_⟩
  · rw [← pt_nat X.i, ← pt_mul, mul_comm, pt_mul, pt_nat, h1]
    exact map_zero _
  · rw [← pt_mul, mul_comm, pt_mul, h2]
    exact map_zero _

theorem eq_zero_of_primaryTorsion_add_add {w w' w'' : W} (h' : w' ≠ w) (h'' : w'' ≠ w) {x y z : X.X.Pt t} (hx : L.IsPrimaryPoint X w x) (hy : L.IsPrimaryPoint X w' y)
    (hz : L.IsPrimaryPoint X w'' z) (e : x + y + z = 0) : x = 0 := by
  obtain ⟨n₁, h1, h2⟩ := hx
  obtain ⟨n₂, h3, h4⟩ := hy
  obtain ⟨n₃, h5, h6⟩ := hz
  let n := n₁ + n₂ + n₃
  obtain ⟨a1, a2⟩ := primaryTorsion_exponent_mono L (show n₁ ≤ n by omega) h1 h2
  obtain ⟨a3, a4⟩ := primaryTorsion_exponent_mono L (show n₂ ≤ n by omega) h3 h4
  obtain ⟨a5, a6⟩ := primaryTorsion_exponent_mono L (show n₃ ≤ n by omega) h5 h6
  obtain ⟨b, -, ⟨c₁, c₂, hc⟩, ho⟩ := (ring_clause L w).2.2.2.2.2.2 n
  obtain ⟨d₁, d₂, hd⟩ := ho w' h'
  obtain ⟨e₁, e₂, he⟩ := ho w'' h''
  have k1 : orderActionOnPoints X.i b x = x := by
    have := kill L a1 a2 hc
    rw [show b - 1 = b + (-1) by ring, pt_add] at this
    have e1 : orderActionOnPoints X.i (-1 : O) x = -x := by
      have := pt_add X.i (-1 : O) 1 x
      rw [neg_add_cancel, pt_one] at this
      have h0 : orderActionOnPoints X.i (0 : O) x = 0 := by
        have := pt_nat X.i 0 x
        simpa using this
      rw [h0] at this
      exact eq_neg_of_add_eq_zero_left this.symm
    rw [e1] at this
    exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact this)
  have k2 := kill L a3 a4 hd
  have k3 := kill L a5 a6 he
  have := congrArg (orderActionOnPoints X.i b) e
  simp only [orderActionOnPoints, map_add, map_zero] at this k1 k2 k3
  rw [k1, k2, k3] at this
  simpa using this

theorem eq_zero_of_primaryTorsion_of_unit_act {w : W} {b : O} (hU : L.IsUnitAtPlace w b) {x : X.X.Pt t} (hx : L.IsPrimaryPoint X w x) (h : orderActionOnPoints X.i b x = 0) : x = 0 := by
  obtain ⟨n, h1, h2⟩ := hx
  obtain ⟨b', a, c, hb⟩ := exists_inverse_mod_pow_of_unitAt L hU n
  have h3 : orderActionOnPoints X.i (b * b') x = x := by
    rw [hb, pt_add, pt_add, pt_one, mul_comm _ a, ← Nat.cast_pow, pt_kill _ _ _ _ h1, mul_comm _ c, pt_mul _ c, h2]
    simp only [add_zero]
    exact (add_eq_left).2 (map_zero _)
  rw [← h3, mul_comm, pt_mul, h]
  exact map_zero _

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

theorem localDvd_of_points [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {w : W} {X Y₁ Y₂ : AbelianSchemeWithAction O Ω g} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X}
    (hq : IsLinearQuasiInvertible f₁) (h : ∀ x : X.X.P Ω, L.KernelAtPlace w f₁ Ω x → Hom.app f₂ _ x = 0) : L.DividesAtPlace w f₁ f₂ := by
  obtain ⟨lin, ψ, N, hN, hψ⟩ := hq
  have hfl := (q_flip hN lin hψ).2
  obtain ⟨n, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN.ne' L.l L.prime.ne_one
  obtain ⟨b₀, hU, -, ⟨z, hz⟩, -⟩ := core L w n
  let h₀ : Hom X.X X.X := End.h (X.i (b₀ * m))
  obtain ⟨ρ, hρ, -⟩ := HeckeRelationCalculus.hfac isogOf_holds factor_holds (Hom.comp f₂ (Hom.comp h₀ ψ)) _ hN fun y hy => by
    rw [Hom.comp_app, Hom.comp_app]
    have hk : (L.l ^ n * m) • Hom.app ψ _ y = 0 := by rw [← map_nsmul, hy]; exact map_zero _
    refine h _ ⟨?_, n + 1, ?_, ?_⟩
    · have := congrArg (fun φ => Hom.app φ _ (Hom.app ψ _ y)) (lin (b₀ * m))
      simp only [Hom.comp_app] at this
      have h2 : Hom.app f₁ _ (Hom.app ψ _ y) = 0 := by
        have := congrArg (fun φ => Hom.app φ _ y) hfl
        simp only [Hom.comp_app] at this
        rw [this, Hom.app_nsmul]
        refine Eq.trans ?_ hy
        exact congrArg _ (Subtype.ext (Category.comp_id _))
      rw [this, h2]
      exact map_zero _
    · show _ • orderActionOnPoints X.i _ _ = 0
      rw [← pt_nat X.i, ← pt_mul]
      have : (((L.l ^ (n + 1) : ℕ) : O)) * (b₀ * m) = (L.l * b₀) * ((L.l ^ n * m : ℕ) : O) := by push_cast; ring
      rw [this]
      exact pt_kill _ _ _ _ hk
    · show orderActionOnPoints X.i _ (orderActionOnPoints X.i _ _) = 0
      rw [← pt_mul]
      have : (1 - L.e w) ^ (n + 1) * (b₀ * m) = (L.l * z) * ((L.l ^ n * m : ℕ) : O) := by
        rw [← mul_assoc, hz]; push_cast; ring
      rw [this]
      exact pt_kill _ _ _ _ hk
  refine ⟨b₀ * m, ρ, unitAt_mul₂ L w hU (unitAt_natCast_of_not_dvd L w hm), ?_⟩
  refine (tors_free hN ?_)
  rw [← Hom.comp_nsmul_id, ← Hom.comp_nsmul_id (Hom.comp ρ f₁)]
  have e1 : Hom.comp (Hom.comp ρ f₁) ((L.l ^ n * m) • Hom.id X.X) = Hom.comp (Hom.comp ρ ((L.l ^ n * m) • Hom.id Y₁.X)) f₁ := by
    rw [Hom.comp_assoc, Hom.comp_assoc, Hom.comp_nsmul_id, Hom.nsmul_id_comp]
  rw [e1, hρ]
  show Hom.comp (Hom.comp f₂ h₀) _ = _
  rw [Hom.comp_assoc, Hom.comp_assoc, Hom.comp_assoc, hψ]

theorem localKernel_sub {w : W} {X : AbelianSchemeWithAction O R g} {Y : AbS R g} (f : Hom X.X Y) (T : Type) [CommRing T] [Algebra R T] (x y : X.X.P T)
    (hx : L.KernelAtPlace w f T x) (hy : L.KernelAtPlace w f T y) : L.KernelAtPlace w f T (x - y) :=
  ⟨by rw [map_sub, hx.1, hy.1, sub_zero], primaryTorsion_sub L hx.2 hy.2⟩

theorem localDegree_of_card_points [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (hD : DegreeAtPlaceCalculus) {w : W} {X Y : AbelianSchemeWithAction O Ω g} {f : Hom X.X Y.X} (hq : IsLinearQuasiInvertible f) {d : ℕ}
    (h : Nat.card {x : X.X.P Ω // L.KernelAtPlace w f Ω x} = L.l ^ d) : L.HasKernelDegreeAtPlace w f d := by
  obtain ⟨d', hd⟩ := (hD O W L g Ω w X Y Y f hq).1
  obtain ⟨-, ψ, N, hN, hψ⟩ := hq
  have hc := FiniteSubgroupOrder.card_of_ord X.X (L.KernelAtPlace w f) (L.l ^ d') N (Nat.cast_ne_zero.2 hN.ne') (localKernel_sub L f) (fun T _ _ x hx => by
    have := congrArg (fun φ => Hom.app φ _ x) hψ
    simp only [Hom.comp_app] at this
    rw [hx.1, map_zero] at this
    refine Eq.trans ?_ this.symm
    rw [Hom.app_nsmul]
    exact congrArg _ (Subtype.ext (Category.comp_id _)).symm) hd
  rw [h] at hc
  rwa [Nat.pow_right_injective L.prime.two_le hc]

end IwahoriModel.DivisibilityDegreeOnPoints

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open scoped Matrix
noncomputable section
namespace IwahoriModel.DivisibilityDegreeOnPoints
open _root_.UnitaryShimuraModels (AbS orderActionOnPoints) 
open _root_.IwahoriModel.DivisibilityDegreeOnPoints _root_.IwahoriModel.OrderActionQuasiInverse _root_.IwahoriModel.SG
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {L : SplitPlaceIdempotents D.O D.I} {j : D.I} {E : Type} [Field E] [NumberField E]
  {u : AutomorphyLiftingStatement.Pl E} (lw : PELLocalDataAtPlace D L j u) {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} (p : InfiniteLevelPoint D s)

theorem primaryTorsion_eta {w : D.I} {y : D.V} (h : ∃ n : ℕ, L.l ^ n • y ∈ D.Λ ∧ (1 - L.e w) ^ n • y ∈ D.Λ) :
    L.IsPrimaryPoint p.toPObj.ob w (p.μ.η y) := by
  obtain ⟨n, h1, h2⟩ := h
  exact ⟨n, by rw [← map_nsmul, p.μ.ker]; exact h1, by rw [← p.μ.lin, p.μ.ker]; exact h2⟩

theorem primaryTorsion_eta_iota_one (a : VLf u) : L.IsPrimaryPoint p.toPObj.ob j (p.μ.η (lw.ι₁ a)) := primaryTorsion_eta p (lw.pr₁ a)
theorem primaryTorsion_eta_iota_two (a : VLf u) : L.IsPrimaryPoint p.toPObj.ob (L.c j) (p.μ.η (lw.ι₂ a)) := primaryTorsion_eta p (lw.pr₂ a)

theorem int_zero : IsIntegralLocalVector (0 : VLf u) := fun i => by simp

theorem eta_one (a : VLf u) : p.μ.η (lw.ι₁ a) = 0 ↔ IsIntegralLocalVector a := by
  have h := lw.mem a 0 0 (zero_mem _)
  rw [map_zero, add_zero, add_zero] at h
  rw [p.μ.ker, h]
  exact ⟨fun h => h.1, fun h => ⟨h, int_zero, zero_mem _⟩⟩

theorem eta_two (a : VLf u) : p.μ.η (lw.ι₂ a) = 0 ↔ IsIntegralLocalVector a := by
  have h := lw.mem 0 a 0 (zero_mem _)
  rw [map_zero, zero_add, add_zero] at h
  rw [p.μ.ker, h]
  exact ⟨fun h => h.2.1, fun h => ⟨int_zero, h, zero_mem _⟩⟩

theorem act_add' (b : D.O) (x y : p.X.P Ω) : orderActionOnPoints p.i b (x + y) = orderActionOnPoints p.i b x + orderActionOnPoints p.i b y := map_add _ _ _
theorem act_zero' (b : D.O) : orderActionOnPoints p.i b (0 : p.X.P Ω) = 0 := map_zero _
theorem act_sub' (b : D.O) (x y : p.X.P Ω) : orderActionOnPoints p.i b (x - y) = orderActionOnPoints p.i b x - orderActionOnPoints p.i b y := map_sub _ _ _

theorem sep_pts {w w' : D.I} (hne : w' ≠ w) {b : D.O} (hU : L.IsUnitAtPlace w b) (hU' : L.IsUnitAtPlace w' b) {t y z : p.X.P Ω}
    (ht : L.IsPrimaryPoint p.toPObj.ob w t) (hy : L.IsPrimaryPoint p.toPObj.ob w' y) (hz : orderActionOnPoints p.i b z = 0) (e : t = y + z) : t = 0 ∧ y = 0 := by
  have h1 : orderActionOnPoints p.i b t = orderActionOnPoints p.i b y := by rw [e, act_add', hz, add_zero]
  have h2 : orderActionOnPoints p.i b y = 0 := by
    refine eq_zero_of_primaryTorsion_add_add L (Ne.symm hne) (Ne.symm hne) (primaryTorsion_act L b hy) (primaryTorsion_sub L (primaryTorsion_zero L w) (primaryTorsion_act L b ht)) (primaryTorsion_zero L w) ?_
    rw [h1, zero_sub, add_zero, add_neg_cancel]
  have h3 := eq_zero_of_primaryTorsion_of_unit_act L hU' hy h2
  exact ⟨eq_zero_of_primaryTorsion_of_unit_act L hU ht (h1.trans h2), h3⟩

theorem split {x : p.X.P Ω} {n : ℕ} (hn : 0 < n) (hx : n • x = 0) : ∃ a b z, z ∈ lw.Vo ∧
    x = p.μ.η (lw.ι₁ a) + p.μ.η (lw.ι₂ b) + p.μ.η z := by
  obtain ⟨y, rfl⟩ := p.μ.surj x n hn hx
  obtain ⟨a, b, z, hz, rfl⟩ := lw.dec y
  exact ⟨a, b, z, hz, by rw [map_add, map_add]⟩

theorem exists_nsmul_eq_zero_of_primaryTorsion {w : D.I} {x : p.X.P Ω} (h : L.IsPrimaryPoint p.toPObj.ob w x) : ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
  obtain ⟨n, h1, -⟩ := h
  exact ⟨L.l ^ n, pow_pos L.prime.pos n, h1⟩

theorem ker_act {b : D.O} {z : D.V} (h : b • z ∈ D.Λ) : orderActionOnPoints p.i b (p.μ.η z) = 0 := by
  rw [← p.μ.lin, p.μ.ker]; exact h

theorem char_one {x : p.X.P Ω} (h : L.IsPrimaryPoint p.toPObj.ob j x) : ∃ a, x = p.μ.η (lw.ι₁ a) := by
  obtain ⟨n, hn, hx⟩ := exists_nsmul_eq_zero_of_primaryTorsion p h
  obtain ⟨a, b, z, hz, e⟩ := split lw p hn hx
  obtain ⟨c, h1, h2, h3⟩ := lw.off z hz
  refine ⟨a, ?_⟩
  have := (sep_pts p (L.c_ne j) h1 h2 (primaryTorsion_sub L h (primaryTorsion_eta_iota_one lw p a)) (primaryTorsion_eta_iota_two lw p b) (ker_act p h3)
    (by rw [e]; abel)).1
  exact sub_eq_zero.1 this

theorem char_two {x : p.X.P Ω} (h : L.IsPrimaryPoint p.toPObj.ob (L.c j) x) : ∃ a, x = p.μ.η (lw.ι₂ a) := by
  obtain ⟨n, hn, hx⟩ := exists_nsmul_eq_zero_of_primaryTorsion p h
  obtain ⟨a, b, z, hz, e⟩ := split lw p hn hx
  obtain ⟨c, h1, h2, h3⟩ := lw.off z hz
  refine ⟨b, ?_⟩
  have := (sep_pts p (L.c_ne j).symm h2 h1 (primaryTorsion_sub L h (primaryTorsion_eta_iota_two lw p b)) (primaryTorsion_eta_iota_one lw p a) (ker_act p h3)
    (by rw [e]; abel)).1
  exact sub_eq_zero.1 this

theorem char_off {w : D.I} (h₁ : w ≠ j) (h₂ : w ≠ L.c j) {x : p.X.P Ω} (h : L.IsPrimaryPoint p.toPObj.ob w x) :
    ∃ z ∈ lw.Vo, x = p.μ.η z := by
  obtain ⟨n, hn, hx⟩ := exists_nsmul_eq_zero_of_primaryTorsion p h
  obtain ⟨a, b, z, hz, e⟩ := split lw p hn hx
  obtain ⟨c, h1, h2, h3⟩ := lw.off z hz
  have e1 : orderActionOnPoints p.i c x = orderActionOnPoints p.i c (p.μ.η (lw.ι₁ a)) + orderActionOnPoints p.i c (p.μ.η (lw.ι₂ b)) := by
    rw [e, act_add', act_add', ker_act p h3, add_zero]
  have hw := primaryTorsion_sub L (primaryTorsion_zero L w) (primaryTorsion_act L c h)
  have k1 : p.μ.η (lw.ι₁ a) = 0 := eq_zero_of_primaryTorsion_of_unit_act L h1 (primaryTorsion_eta_iota_one lw p a)
    (eq_zero_of_primaryTorsion_add_add L (L.c_ne j) h₁ (primaryTorsion_act L c (primaryTorsion_eta_iota_one lw p a)) (primaryTorsion_act L c (primaryTorsion_eta_iota_two lw p b)) hw (by rw [e1]; abel))
  have k2 : p.μ.η (lw.ι₂ b) = 0 := eq_zero_of_primaryTorsion_of_unit_act L h2 (primaryTorsion_eta_iota_two lw p b)
    (eq_zero_of_primaryTorsion_add_add L (L.c_ne j).symm h₂ (primaryTorsion_act L c (primaryTorsion_eta_iota_two lw p b)) (primaryTorsion_act L c (primaryTorsion_eta_iota_one lw p a)) hw (by rw [e1]; abel))
  exact ⟨z, hz, by rw [e, k1, k2, zero_add, zero_add]⟩

end IwahoriModel.DivisibilityDegreeOnPoints
end
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace IwahoriModel.AdelicLattices.AlgebraicValuationSubring
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints)
open _root_.UnitaryShimuraModels.AbS
open _root_.IwahoriModel.SG

variable {k : Type} [Field k] [NumberField k] {D : Dat k}

theorem lift_ex {T T₁ S : Type} [CommRing T] [CommRing T₁] [CommRing S] {t : ℕ} {u : PObj D t T} {x : PObj D t T₁}
    {σ : T →+* T₁} {g : x.X.A ⟶ u.X.A} (h : u.IsPolarisedBaseChange σ x g) {W : AbS S D.g} (iW : D.O →+* _root_.UnitaryShimuraModels.AbS.End W)
    {m : W.A ⟶ u.X.A} {κ₀ : T →+* S} (κ : T₁ →+* S) (e : κ.comp σ = κ₀) (hb : IsBC κ₀ u.X W m)
    (lin : ∀ b, Hom.m (End.h (iW b)) ≫ m = m ≫ Hom.m (End.h (u.i b))) :
    ∃ b : W.A ⟶ x.X.A, b ≫ g = m ∧ b ≫ x.X.f = W.f ≫ spm κ ∧ IsBC κ x.X W b ∧
      (∀ c, Hom.m (End.h (iW c)) ≫ b = b ≫ Hom.m (End.h (x.i c))) ∧
      ∀ N, LocallyIsomorphicOnBase W (pb m u.L) N → LocallyIsomorphicOnBase W (pb b x.L) N := by
  subst e
  have w : m ≫ u.X.f = (W.f ≫ spm κ) ≫ spm σ := by
    rw [hb.pb.w, _root_.UnitaryShimuraModels.AbelianSchemeRigidity.specMap_comp₂₉, Category.assoc]
  obtain ⟨b, b1, b2⟩ := h.1.pb.exists_lift m (W.f ≫ spm κ) w
  refine ⟨b, b1, b2, _root_.UnitaryShimuraModels.AbelianSchemeRigidity.IsBC.cancel b h.1 hb b1 b2, ?_, ?_⟩
  · intro c
    exact _root_.UnitaryShimuraModels.GaloisDescentOfHomomorphisms.lift_lin h.1 b1 b2 (h.2.1 c) (lin c)
  · intro N hN
    exact _root_.UnitaryShimuraModels.ReductionValuativeLifting.lIso_transitive
      (_root_.UnitaryShimuraModels.ReductionValuativeLifting.lIso_symmetric (_root_.UnitaryShimuraModels.ReductionValuativeLifting.lIso_pb_of_lIso b (spm κ) b2 h.2.2)) (_root_.UnitaryShimuraModels.GaloisDescentOfHomomorphisms.lIso_pb_pb_of_comp_eq b1 hN)

variable {Ω : Type} [Field Ω] {𝒪 : ValuationSubring Ω} {s : 𝓞 k →+* Ω} {T T₁ : Type} [CommRing T] [CommRing T₁]
  {t : ℕ} {p : InfiniteLevelPoint D s}

def push {ρ : T →+* 𝒪} (M : PointModel₂ ρ t p) (ρ₁ : T₁ →+* 𝒪) (σ : T →+* T₁) (e : ρ₁.comp σ = ρ) (x : PObj D t T₁)
    (g : x.X.A ⟶ M.u.X.A) (h : M.u.IsPolarisedBaseChange σ x g) : PointModel₂ ρ₁ t p := by
  have e₁ : (𝒪.subtype.comp ρ₁).comp σ = 𝒪.subtype.comp ρ := by rw [← e]; rfl
  have e₂ : ((residue 𝒪).comp ρ₁).comp σ = (residue 𝒪).comp ρ := by rw [← e]; rfl
  have L₁ := lift_ex h p.i (𝒪.subtype.comp ρ₁) e₁ M.bc M.lin
  have L₂ := lift_ex h M.v.i ((residue 𝒪).comp ρ₁) e₂ M.bcv.1 M.bcv.2.1
  exact
  { u := x
    gA := L₁.choose
    bc := L₁.choose_spec.2.2.1
    lin := L₁.choose_spec.2.2.2.1
    pol := L₁.choose_spec.2.2.2.2 _ M.pol
    v := M.v
    gv := L₂.choose
    bcv := ⟨L₂.choose_spec.2.2.1, L₂.choose_spec.2.2.2.1, L₂.choose_spec.2.2.2.2 _ M.bcv.2.2⟩
    sp := M.sp
    specialisation_spec := fun y => by
      obtain ⟨z₀, z1, z2, z3⟩ := M.specialisation_spec y
      have w : z₀ ≫ M.u.X.f = spm ρ₁ ≫ spm σ := by
        rw [z1, ← _root_.UnitaryShimuraModels.AbelianSchemeRigidity.specMap_comp₂₉, e]
      obtain ⟨z, y1, y2⟩ := h.1.pb.exists_lift z₀ (spm ρ₁) w
      refine ⟨z, y2, ?_, ?_⟩
      · apply h.1.pb.hom_ext
        · rw [Category.assoc, y1, Category.assoc, L₁.choose_spec.1, z2]
        · rw [Category.assoc, y2, Category.assoc, L₁.choose_spec.2.1, ← Category.assoc,
            (p.μ.η y).2, ← _root_.UnitaryShimuraModels.AbelianSchemeRigidity.specMap_comp₂₉, ← _root_.UnitaryShimuraModels.AbelianSchemeRigidity.specMap_comp₂₉]
      · apply h.1.pb.hom_ext
        · rw [Category.assoc, y1, Category.assoc, L₂.choose_spec.1, z3]
        · rw [Category.assoc, y2, Category.assoc, L₂.choose_spec.2.1, ← Category.assoc,
            (M.sp y).2, ← _root_.UnitaryShimuraModels.AbelianSchemeRigidity.specMap_comp₂₉, ← _root_.UnitaryShimuraModels.AbelianSchemeRigidity.specMap_comp₂₉] }

theorem push_genericMap_comp {ρ : T →+* 𝒪} (M : PointModel₂ ρ t p) (ρ₁ : T₁ →+* 𝒪) (σ : T →+* T₁) (e : ρ₁.comp σ = ρ) (x : PObj D t T₁)
    (g : x.X.A ⟶ M.u.X.A) (h : M.u.IsPolarisedBaseChange σ x g) : (push M ρ₁ σ e x g h).gA ≫ g = M.gA :=
  (lift_ex h p.i (𝒪.subtype.comp ρ₁) (by rw [← e]; rfl) M.bc M.lin).choose_spec.1

theorem push_specialMap_comp {ρ : T →+* 𝒪} (M : PointModel₂ ρ t p) (ρ₁ : T₁ →+* 𝒪) (σ : T →+* T₁) (e : ρ₁.comp σ = ρ) (x : PObj D t T₁)
    (g : x.X.A ⟶ M.u.X.A) (h : M.u.IsPolarisedBaseChange σ x g) : (push M ρ₁ σ e x g h).gv ≫ g = M.gv :=
  (lift_ex h M.v.i ((residue 𝒪).comp ρ₁) (by rw [← e]; rfl) M.bcv.1 M.bcv.2.1).choose_spec.1

end IwahoriModel.AdelicLattices.AlgebraicValuationSubring
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open IsDedekindDomain NumberField
open scoped Matrix
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace IwahoriModel.ValuationRingMatrices
open UnitarySimilitudeShimura.CC
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E}

theorem irr_of_v {ϖ : LocalIntegerRing u} (h : Valued.v (co u ϖ) = WithZero.exp (-1 : ℤ)) : Irreducible ϖ := by
  have ne1 : Valued.v (co u ϖ) ≠ 1 := by
    rw [h]; intro e
    have := WithZero.exp_injective (e.trans WithZero.exp_zero.symm)
    omega
  refine ⟨fun hu => ne1 ((isUnit_iff_v _).1 hu), fun a b e => ?_⟩
  by_contra hc
  rw [not_or] at hc
  have lt : ∀ y : LocalIntegerRing u, ¬ IsUnit y → Valued.v (co u y) ≤ WithZero.exp (-1 : ℤ) := fun y hy =>
    le_exp_neg_one (lt_of_le_of_ne (int_co y) fun e => hy ((isUnit_iff_v _).2 e))
  have h2 : Valued.v (co u ϖ) = Valued.v (co u a) * Valued.v (co u b) := by rw [e, map_mul, map_mul]
  have h3 : Valued.v (co u ϖ) ≤ WithZero.exp (-1 : ℤ) * WithZero.exp (-1 : ℤ) := by
    rw [h2]
    exact mul_le_mul' (lt a hc.1) (lt b hc.2)
  rw [h, ← WithZero.exp_add, WithZero.exp_le_exp] at h3
  omega

theorem assoc_of_v {a ϖ : LocalIntegerRing u} (hϖ : Valued.v (co u ϖ) = WithZero.exp (-1 : ℤ)) (n : ℕ)
    (h : Valued.v (co u a) = WithZero.exp (-(n : ℤ))) : Associated a (ϖ ^ n) := by
  have ha : a ≠ 0 := fun e => by
    rw [e, map_zero, map_zero] at h
    exact WithZero.exp_ne_zero h.symm
  obtain ⟨m, c, hc⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha (irr_of_v hϖ)
  have hc1 : Valued.v (co u ((c : (LocalIntegerRing u)ˣ) : LocalIntegerRing u)) = 1 := (isUnit_iff_v _).1 c.isUnit
  have h2 : Valued.v (co u a) * Valued.v (co u ((c : (LocalIntegerRing u)ˣ) : LocalIntegerRing u)) = Valued.v (co u ϖ) ^ m := by
    rw [← map_mul, ← map_mul, hc, map_pow, map_pow]
  rw [hc1, mul_one, h, hϖ, ← WithZero.exp_nsmul] at h2
  have h3 := WithZero.exp_injective h2
  have h4 : n = m := by simp at h3; omega
  rw [h4]
  exact ⟨c, hc⟩

theorem count {Q : Type} [AddCommGroup Q] {l : ℕ} (hd : DegOne u l) (sg : VLf u →+ Q) (hs : ∀ y, sg y = 0 ↔ IsIntegralLocalVector y)
    (A B : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E u)) (hA : UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ A) (hAB : A * B = 1) (hBA : B * A = 1) (n : ℕ)
    (hv : Valued.v A.det = WithZero.exp (-(n : ℤ))) (S₁ : Q → Prop) (h1 : ∀ y, IsIntegralLocalVector (A *ᵥ y) → S₁ (sg y))
    (h2 : ∀ x, S₁ x → ∃ y, IsIntegralLocalVector (A *ᵥ y) ∧ sg y = x) : Nat.card {x // S₁ x} = l ^ n := by
  let AO := integralLiftMatrix A
  have hAO : AO.map (co u) = A := co_integralLiftMatrix hA
  have hdet : co u AO.det = A.det := by
    have := RingHom.map_det (co u) AO
    rw [RingHom.mapMatrix_apply, hAO] at this
    exact this
  have hd0 : AO.det ≠ 0 := fun e => by
    rw [e, map_zero] at hdet
    rw [← hdet, map_zero] at hv
    exact WithZero.exp_ne_zero hv.symm
  have hlin : ∀ z : Fin (2 * Rank.r) → LocalIntegerRing u, co u ∘ (AO *ᵥ z) = A *ᵥ (co u ∘ z) := fun z => by
    rw [← mulVec_co, hAO]
  let F := Fin (2 * Rank.r) → LocalIntegerRing u
  let Rg : AddSubgroup F := (LinearMap.range (Matrix.toLin' AO)).toAddSubgroup
  let G' : F →+ Q := AddMonoidHom.mk' (fun Z => sg (B *ᵥ (co u ∘ Z))) fun a b => by
    rw [← map_add, ← Matrix.mulVec_add]
    congr 2
  have hcoI : ∀ Z : F, IsIntegralLocalVector (co u ∘ Z) := fun Z i => int_co (Z i)
  have hker : G'.ker = Rg := by
    ext Z
    rw [AddMonoidHom.mem_ker]
    show sg (B *ᵥ (co u ∘ Z)) = 0 ↔ _
    rw [hs]
    constructor
    · intro hi
      refine ⟨integralLiftVector (B *ᵥ (co u ∘ Z)), ?_⟩
      have k : co u ∘ (AO *ᵥ integralLiftVector (B *ᵥ (co u ∘ Z))) = co u ∘ Z := by
        rw [hlin, co_comp_toOv hi, Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
      funext i
      exact Subtype.ext (congrFun k i)
    · rintro ⟨z, rfl⟩
      have k : co u ∘ (Matrix.toLin' AO z) = A *ᵥ (co u ∘ z) := hlin z
      rw [k, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
      exact hcoI z
  have hrange : ∀ x, x ∈ G'.range ↔ S₁ x := fun x => by
    constructor
    · rintro ⟨Z, rfl⟩
      refine h1 _ ?_
      rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
      exact hcoI Z
    · intro hx
      obtain ⟨y, hy, rfl⟩ := h2 x hx
      refine ⟨integralLiftVector (A *ᵥ y), ?_⟩
      show sg (B *ᵥ (co u ∘ integralLiftVector (A *ᵥ y))) = _
      rw [co_comp_toOv hy, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
  have hinj : Function.Injective (Matrix.toLin' AO) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    exact Matrix.eq_zero_of_mulVec_eq_zero hd0 hz
  have hlv : Valued.v (co u ((l : LocalIntegerRing u))) = WithZero.exp (-1 : ℤ) := by
    rw [map_natCast]; exact hd.2
  have hidx := LinearMap.index_range_eq_card_residueField_pow_of_associated_det_pow (LocalIntegerRing u) F (Matrix.toLin' AO) hinj
    (l : LocalIntegerRing u) (irr_of_v hlv) n (by
      rw [LinearMap.det_toLin']
      exact assoc_of_v hlv n (by rw [hdet]; exact hv))
  have hk : Nat.card (kw u) = l := by rw [Nat.card_eq_fintype_card, card_residueField_eq]; exact hd.1
  have e1 : Nat.card {x // S₁ x} = Nat.card G'.range := Nat.card_congr (Equiv.subtypeEquivRight fun x => (hrange x).symm)
  have e2 : Nat.card G'.range = Nat.card (F ⧸ G'.ker) := (Nat.card_congr (QuotientAddGroup.quotientKerEquivRange G').toEquiv).symm
  rw [e1, e2, hker]
  rw [← hk]
  exact hidx

end IwahoriModel.ValuationRingMatrices

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open scoped Matrix
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace IwahoriModel.ValuationRingMatrices
open _root_.UnitaryShimuraModels (AbS orderActionOnPoints)
open _root_.UnitaryShimuraModels.AbS (Hom)
open _root_.IwahoriModel.DivisibilityDegreeOnPoints _root_.IwahoriModel.SG
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {L : SplitPlaceIdempotents D.O D.I} {j : D.I} {E : Type} [Field E] [NumberField E]
  {u : AutomorphyLiftingStatement.Pl E} (lw : PELLocalDataAtPlace D L j u) {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω}

def matOne (l r : ℕ) (δ : LocalGL₃ u) : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E u) := ((l : DefiniteUnitaryGroup.Ew E u) ^ r) • δ⁻¹.val
def matTwo (l r : ℕ) (δ : LocalGL₃ u) : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E u) := ((l : DefiniteUnitaryGroup.Ew E u) ^ r) • (δ.val)ᵀ

theorem nat_smul (l r : ℕ) (a : VLf u) : (l ^ r) • a = ((l : DefiniteUnitaryGroup.Ew E u) ^ r) • a := by
  rw [← Nat.cast_smul_eq_nsmul (DefiniteUnitaryGroup.Ew E u)]
  push_cast
  rfl

theorem inv_t (δ : LocalGL₃ u) : (δ⁻¹.val)ᵀ * (δ.val)ᵀ = 1 := by
  rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
theorem inv_t' (δ : LocalGL₃ u) : (δ.val)ᵀ * (δ⁻¹.val)ᵀ = 1 := by
  rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]

variable {r : ℕ} {δ : LocalGL₃ u} {p p' : InfiniteLevelPoint D s} {φ : Hom p.X p'.X}

theorem app_one (hφ : ∀ y, Hom.app φ _ (p.μ.η (lw.inc δ • y)) = p'.μ.η (L.l ^ r • y)) (v : VLf u) :
    Hom.app φ _ (p.μ.η (lw.ι₁ v)) = p'.μ.η (lw.ι₁ (matOne L.l r δ *ᵥ v)) := by
  have h := hφ (lw.ι₁ (δ⁻¹.val *ᵥ v))
  rw [lw.inc₁, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec, ← map_nsmul, nat_smul] at h
  rw [h, matOne, Matrix.smul_mulVec]

theorem app_two (hφ : ∀ y, Hom.app φ _ (p.μ.η (lw.inc δ • y)) = p'.μ.η (L.l ^ r • y)) (v : VLf u) :
    Hom.app φ _ (p.μ.η (lw.ι₂ v)) = p'.μ.η (lw.ι₂ (matTwo L.l r δ *ᵥ v)) := by
  have h := hφ (lw.ι₂ ((δ.val)ᵀ *ᵥ v))
  rw [lw.inc₂, Matrix.mulVec_mulVec, inv_t, Matrix.one_mulVec, ← map_nsmul, nat_smul] at h
  rw [h, matTwo, Matrix.smul_mulVec]

theorem app_off (hφ : ∀ y, Hom.app φ _ (p.μ.η (lw.inc δ • y)) = p'.μ.η (L.l ^ r • y)) {z : D.V} (hz : z ∈ lw.Vo) :
    Hom.app φ _ (p.μ.η z) = p'.μ.η (L.l ^ r • z) := by
  have h := hφ z
  rwa [lw.inc₀ δ z hz] at h

theorem int_one {l : ℕ} (h : HasBoundedDenominators l r δ) : UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ (matOne l r δ) := fun a b => h.2 a b
theorem int_two {l : ℕ} (h : HasBoundedDenominators l r δ) : UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ (matTwo l r δ) := fun a b => h.1 b a

theorem hasBoundedDenominators_inv₂ {l : ℕ} (h : HasBoundedDenominators l r δ) : HasBoundedDenominators l r δ⁻¹ := ⟨h.2, by rw [inv_inv]; exact h.1⟩

theorem pow_smul_inv_smul_mem_lattice (hb : HasBoundedDenominators L.l r δ) {y : D.V} (hy : y ∈ D.Λ) : L.l ^ r • (lw.inc δ)⁻¹ • y ∈ D.Λ := by
  obtain ⟨a, b, z, hz, rfl⟩ := lw.dec y
  obtain ⟨ha, hb', hz'⟩ := (lw.mem a b z hz).1 hy
  have e : lw.inc δ⁻¹ • (lw.ι₁ a + lw.ι₂ b + z) = lw.ι₁ (δ⁻¹.val *ᵥ a) + lw.ι₂ ((δ.val)ᵀ *ᵥ b) + z := by
    rw [smul_add, smul_add, lw.inc₁, lw.inc₂, lw.inc₀ _ z hz, inv_inv]
  rw [← map_inv, e, smul_add, smul_add, ← map_nsmul, ← map_nsmul, nat_smul, nat_smul, ← Matrix.smul_mulVec,
    ← Matrix.smul_mulVec]
  exact (lw.mem _ _ _ (nsmul_mem hz _)).2 ⟨UnitarySimilitudeShimura.CC.isIntegralLocalVector_mulVec_and_integralLift (int_one hb) ha |>.1, UnitarySimilitudeShimura.CC.isIntegralLocalVector_mulVec_and_integralLift (int_two hb) hb' |>.1,
    nsmul_mem hz' _⟩

theorem mat_inv {M M' : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E u)} {c : DefiniteUnitaryGroup.Ew E u} (hc : c ≠ 0) (h : M * M' = 1) :
    (c • M) * (c⁻¹ • M') = 1 := by
  rw [Matrix.smul_mul, Matrix.mul_smul, h, smul_smul, mul_inv_cancel₀ hc, one_smul]

theorem mat_inv' {M M' : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E u)} {c : DefiniteUnitaryGroup.Ew E u} (hc : c ≠ 0) (h : M * M' = 1) :
    (c⁻¹ • M) * (c • M') = 1 := by
  rw [Matrix.smul_mul, Matrix.mul_smul, h, smul_smul, inv_mul_cancel₀ hc, one_smul]

theorem l_ne {l : ℕ} (hd : DegOne u l) : (l : DefiniteUnitaryGroup.Ew E u) ^ r ≠ 0 := by
  refine pow_ne_zero _ fun e => ?_
  have := hd.2
  rw [e, map_zero] at this
  exact WithZero.exp_ne_zero this.symm

theorem det_le (M : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E u)) (hM : UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ M) : Valued.v M.det ≤ 1 := by
  have := RingHom.map_det (UnitarySimilitudeShimura.CC.co u) (UnitarySimilitudeShimura.CC.integralLiftMatrix M)
  rw [RingHom.mapMatrix_apply, UnitarySimilitudeShimura.CC.co_integralLiftMatrix hM] at this
  rw [← this]
  exact UnitarySimilitudeShimura.CC.int_co _

theorem pts_one (hφ : ∀ y, Hom.app φ _ (p.μ.η (lw.inc δ • y)) = p'.μ.η (L.l ^ r • y)) (a : VLf u) :
    Hom.app φ _ (p.μ.η (lw.ι₁ a)) = 0 ↔ IsIntegralLocalVector (matOne L.l r δ *ᵥ a) := by
  rw [app_one lw hφ, eta_one]
theorem pts_two (hφ : ∀ y, Hom.app φ _ (p.μ.η (lw.inc δ • y)) = p'.μ.η (L.l ^ r • y)) (a : VLf u) :
    Hom.app φ _ (p.μ.η (lw.ι₂ a)) = 0 ↔ IsIntegralLocalVector (matTwo L.l r δ *ᵥ a) := by
  rw [app_two lw hφ, eta_two]

theorem card_one (hφ : ∀ y, Hom.app φ _ (p.μ.η (lw.inc δ • y)) = p'.μ.η (L.l ^ r • y)) (hb : HasBoundedDenominators L.l r δ) {a : ℕ}
    (ha : Valued.v ((L.l : DefiniteUnitaryGroup.Ew E u) ^ (2 * Rank.r * r) * δ⁻¹.val.det) = WithZero.exp (-(a : ℤ))) :
    Nat.card {x : p.X.P Ω // L.KernelAtPlace j (X := p.toPObj.ob) φ Ω x} = L.l ^ a := by
  refine ValuationRingMatrices.count lw.deg (p.μ.η.comp lw.ι₁) (eta_one lw p) (matOne L.l r δ) _ (int_one hb)
    (mat_inv (l_ne lw.deg) (Units.inv_mul δ)) (mat_inv' (l_ne lw.deg) (Units.mul_inv δ)) a ?_ _
    (fun y hy => ⟨(pts_one lw hφ y).2 hy, primaryTorsion_eta_iota_one lw p y⟩) fun x hx => ?_
  · rw [matOne, Matrix.det_smul, Fintype.card_fin, ← pow_mul, mul_comm r (2 * Rank.r)]; exact ha
  · obtain ⟨b, rfl⟩ := char_one lw p hx.2
    exact ⟨b, (pts_one lw hφ b).1 hx.1, rfl⟩
theorem card_two (hφ : ∀ y, Hom.app φ _ (p.μ.η (lw.inc δ • y)) = p'.μ.η (L.l ^ r • y)) (hb : HasBoundedDenominators L.l r δ) {a : ℕ}
    (ha : Valued.v ((L.l : DefiniteUnitaryGroup.Ew E u) ^ (2 * Rank.r * r) * δ⁻¹.val.det) = WithZero.exp (-(a : ℤ))) :
    Nat.card {x : p.X.P Ω // L.KernelAtPlace (L.c j) (X := p.toPObj.ob) φ Ω x} = L.l ^ (4 * Rank.r * r - a) := by
  have hdet : Valued.v (matTwo L.l r δ).det * WithZero.exp (-(a : ℤ)) = WithZero.exp (-(4 * Rank.r * r : ℤ)) := by
    have h1 : δ.val.det * δ⁻¹.val.det = 1 := by rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
    rw [← ha, matTwo, Matrix.det_smul, Fintype.card_fin, Matrix.det_transpose, ← map_mul, ← pow_mul]
    have h2 : ((L.l : DefiniteUnitaryGroup.Ew E u) ^ (r * (2 * Rank.r)) * δ.val.det * ((L.l : DefiniteUnitaryGroup.Ew E u) ^ (2 * Rank.r * r) * δ⁻¹.val.det)) =
        (L.l : DefiniteUnitaryGroup.Ew E u) ^ (4 * Rank.r * r) := by
      rw [show 4 * Rank.r * r = r * (2 * Rank.r) + 2 * Rank.r * r by ring, pow_add]
      linear_combination ((L.l : DefiniteUnitaryGroup.Ew E u) ^ (r * (2 * Rank.r)) * (L.l : DefiniteUnitaryGroup.Ew E u) ^ (2 * Rank.r * r)) * h1
    rw [h2, map_pow, lw.deg.2, ← WithZero.exp_nsmul]
    congr 1
    simp
  have hle := det_le _ (int_two hb)
  have hz : Valued.v (matTwo L.l r δ).det ≠ 0 := fun e => by
    rw [e, zero_mul] at hdet
    exact WithZero.exp_ne_zero hdet.symm
  obtain ⟨m, hm⟩ : ∃ m : ℤ, Valued.v (matTwo L.l r δ).det = WithZero.exp m := ⟨_, (WithZero.exp_log hz).symm⟩
  rw [hm, ← WithZero.exp_add] at hdet
  have h3 := WithZero.exp_injective hdet
  rw [hm, ← WithZero.exp_zero, WithZero.exp_le_exp] at hle
  have h4 : ((4 * Rank.r * r - a : ℕ) : ℤ) = -m := by
    have h5 : ((4 * Rank.r * r : ℕ) : ℤ) = 4 * (Rank.r : ℤ) * (r : ℤ) := by push_cast; ring
    generalize 4 * Rank.r * r = N at h5 ⊢
    omega
  refine ValuationRingMatrices.count lw.deg (p.μ.η.comp lw.ι₂) (eta_two lw p) (matTwo L.l r δ) _ (int_two hb)
    (mat_inv (l_ne lw.deg) (inv_t' δ)) (mat_inv' (l_ne lw.deg) (inv_t δ)) _ ?_ _
    (fun y hy => ⟨(pts_two lw hφ y).2 hy, primaryTorsion_eta_iota_two lw p y⟩) fun x hx => ?_
  · rw [h4, hm, neg_neg]
  · obtain ⟨b, rfl⟩ := char_two lw p hx.2
    exact ⟨b, (pts_two lw hφ b).1 hx.1, rfl⟩
end IwahoriModel.ValuationRingMatrices
end
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open scoped Matrix
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace IwahoriModel.ReductionTwistIsomorphism
open _root_.UnitaryShimuraModels (AbS orderActionOnPoints IsOrderLinearHom HasQuasiInverse)
open _root_.UnitaryShimuraModels.AbS (Hom)
open _root_.IwahoriModel.DivisibilityDegreeOnPoints _root_.IwahoriModel.ValuationRingMatrices _root_.IwahoriModel.SG
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {L : SplitPlaceIdempotents D.O D.I} {j : D.I} {E : Type} [Field E] [NumberField E]
  {u : AutomorphyLiftingStatement.Pl E} (lw : PELLocalDataAtPlace D L j u) {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω}

theorem app_mul' {R : Type} [CommRing R] {g : ℕ} (X : AbelianSchemeWithAction D.O R g) (r : ℕ) {S : _root_.UnitaryShimuraModels.SmallScheme₄} {t : S ⟶ _root_.UnitaryShimuraModels.Sp R} (x : X.X.Pt t) :
    Hom.app (L.mul X r) _ x = L.l ^ r • x := by
  rw [Hom.app_nsmul]
  exact congrArg _ (Subtype.ext (Category.comp_id _))

theorem smul_nat (a : D.G) (n : ℕ) (y : D.V) : a • n • y = n • a • y :=
  map_nsmul (DistribSMul.toAddMonoidHom D.V a) n y

variable [IsAlgClosed Ω] [CharZero Ω] {r : ℕ} {δ : LocalGL₃ u} {p p' : InfiniteLevelPoint D s} {φ : Hom p.X p'.X}

theorem hom_eq {g' : ℕ} {Y : AbS Ω g'} (a : D.G) {f f' : Hom p.X Y} (h : ∀ y, Hom.app f _ (p.μ.η (a • y)) = Hom.app f' _ (p.μ.η (a • y))) :
    f = f' :=
  _root_.UnitaryShimuraModels.HeckeRelationCalculus.ptDet _root_.UnitaryShimuraModels.rigid_holds₂ f f' fun x n hn hx => by
    obtain ⟨y, rfl⟩ := p.μ.surj x n hn hx
    have := h (a⁻¹ • y)
    rwa [smul_inv_smul] at this

theorem red_of (K : LocalIsogenyCalculus) (rc : RelCalc) (hrel : Rel (lw.inc δ) p p') (hb : HasBoundedDenominators L.l r δ)
    (hφ : ∀ y, Hom.app φ _ (p.μ.η (lw.inc δ • y)) = p'.μ.η (L.l ^ r • y)) :
    IsRed L j r δ (X := p.toPObj.ob) (Y := p'.toPObj.ob) p.toPObj.cl p'.toPObj.cl (p.μ.η.comp lw.ι₁) (p.μ.η.comp lw.ι₂)
      (p'.μ.η.comp lw.ι₁) (p'.μ.η.comp lw.ι₂) φ := by
  obtain ⟨-, -, r3, -, r5, -⟩ := rc k D Ω s
  have hl : 0 < L.l ^ r := pow_pos L.prime.pos r
  obtain ⟨φ₀, l₀, q₀, e₀, c₀⟩ := r5 (lw.inc δ) p p' (L.l ^ r) hrel hl fun y hy => pow_smul_inv_smul_mem_lattice lw hb hy
  obtain rfl : φ₀ = φ := hom_eq (lw.inc δ) fun y => by rw [e₀, hφ]
  obtain ⟨φ₁, -, -, e₁, -⟩ := r5 (lw.inc δ)⁻¹ p' p (L.l ^ r) (r3 _ p p' hrel) hl fun y hy => by
    have := pow_smul_inv_smul_mem_lattice lw (hasBoundedDenominators_inv₂ hb) hy
    rwa [map_inv] at this
  have hq : IsLinearQuasiInvertible (X := p.toPObj.ob) (Y := p'.toPObj.ob) φ₀ := ⟨l₀, q₀⟩
  have hmq : ∀ t, IsLinearQuasiInvertible (X := p.toPObj.ob) (Y := p.toPObj.ob) (L.mul p.toPObj.ob t) := fun t =>
    ⟨IsogenyAtPlaceCancellation.mul_lin L _ t, OrderActionQuasiInverse.quasiInvertible_nsmul_id (pow_pos L.prime.pos t)⟩
  have qi : Hom.comp φ₁ φ₀ = L.mul p.toPObj.ob (2 * r) := hom_eq (lw.inc δ) fun y => by
    rw [Hom.comp_app, e₀]
    have h := e₁ (lw.inc δ • L.l ^ r • y)
    rw [inv_smul_smul] at h
    rw [h, app_mul', smul_nat, ← mul_smul, ← pow_add, ← two_mul, map_nsmul]
  have hm : Mult p.toPObj.cl p'.toPObj.cl φ₀ (L.l ^ (2 * r)) := by
    have h := c₀ 1 (L.l ^ (2 * r)) 1 ⟨AddEquiv.refl _, fun y y' => by rw [lw.sim, one_smul]; rfl⟩ one_pos one_pos
      (by push_cast; ring)
    rw [_root_.UnitaryShimuraModels.HeckeRelationCalculus.sameCl_tensorPower_pullback_iff φ₀ p'.inv p.inv] at h
    intro T t x y
    have := h T t x y
    rwa [one_smul] at this
  refine ⟨⟨l₀, ⟨φ₁, qi⟩, hm, fun w h₁ h₂ => ?_⟩, fun y => ?_, fun y => ?_, fun hi => ?_, fun hi => ?_, fun a ha => ?_⟩
  · have o1 : ∀ x : p.X.P Ω, L.IsPrimaryPoint p.toPObj.ob w x → (Hom.app φ₀ _ x = 0 ↔ L.l ^ r • x = 0) := fun x hx => by
      obtain ⟨z, hz, rfl⟩ := char_off lw p h₁ h₂ hx
      rw [app_off lw e₀ hz, p'.μ.ker, ← map_nsmul, p.μ.ker]
    exact ⟨localDvd_of_points L hq fun x hx => by rw [app_mul']; exact (o1 x hx.2).1 hx.1,
      localDvd_of_points L (hmq r) fun x hx => (o1 x hx.2).2 (by rw [← app_mul' (L := L)]; exact hx.1)⟩
  · show Hom.app φ₀ _ (p.μ.η (lw.ι₁ (δ.val *ᵥ y))) = L.l ^ r • p'.μ.η (lw.ι₁ y)
    rw [← lw.inc₁, e₀, map_nsmul]
  · show Hom.app φ₀ _ (p.μ.η (lw.ι₂ ((δ⁻¹.val)ᵀ *ᵥ y))) = L.l ^ r • p'.μ.η (lw.ι₂ y)
    rw [← lw.inc₂, e₀, map_nsmul]
  · refine localDvd_of_points L hq fun x hx => ?_
    obtain ⟨a, rfl⟩ := char_one lw p hx.2
    have hi' := (pts_one lw e₀ a).1 hx.1
    have e : ((L.l : DefiniteUnitaryGroup.Ew E u) ^ r) • a = δ.val *ᵥ (matOne L.l r δ *ᵥ a) := by
      rw [matOne, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
    rw [app_mul', ← map_nsmul, ← map_nsmul, nat_smul, eta_one, e]
    exact (UnitarySimilitudeShimura.CC.isIntegralLocalVector_mulVec_and_integralLift (fun a b => hi a b) hi').1
  · refine localDvd_of_points L hq fun x hx => ?_
    obtain ⟨a, rfl⟩ := char_two lw p hx.2
    have hi' := (pts_two lw e₀ a).1 hx.1
    have e : ((L.l : DefiniteUnitaryGroup.Ew E u) ^ r) • a = (δ⁻¹.val)ᵀ *ᵥ (matTwo L.l r δ *ᵥ a) := by
      rw [matTwo, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, inv_t, Matrix.one_mulVec]
    rw [app_mul', ← map_nsmul, ← map_nsmul, nat_smul, eta_two, e]
    exact (UnitarySimilitudeShimura.CC.isIntegralLocalVector_mulVec_and_integralLift (fun a b => hi b a) hi').1
  · exact ⟨localDegree_of_card_points L K.dg hq (card_one lw e₀ hb ha), localDegree_of_card_points L K.dg hq (card_two lw e₀ hb ha)⟩

end IwahoriModel.ReductionTwistIsomorphism
namespace IwahoriModel.SG

theorem integralIsogeny_of_localIsogenyCalculus (K : LocalIsogenyCalculus) (rc : RelCalc) : IsogenyAttachedCharZero := by
  intro k _ _ D L j E _ _ u lw Ω _ _ _ s p p' δ r hrel hb
  obtain ⟨φ₀, l₀, -, e₀, -⟩ := (rc k D Ω s).2.2.2.2.1 (lw.inc δ) p p' (L.l ^ r) hrel (pow_pos L.prime.pos r)
    fun y hy => ValuationRingMatrices.pow_smul_inv_smul_mem_lattice lw hb hy
  exact ⟨⟨φ₀, l₀, e₀⟩, fun φ hφ => ReductionTwistIsomorphism.red_of lw K rc hrel hb hφ⟩

end IwahoriModel.SG

noncomputable section
namespace IwahoriModel
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
namespace SG.ReductionTwistIsomorphism
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Lvc
open _root_.IwahoriModel.SG.Lvc
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω}
variable [IsAlgClosed Ω] [CharZero Ω]

theorem twist_of_iso (po : PolOf) {p p' : InfiniteLevelPoint D s} (α : Hom p.X p'.X) [hi : IsIso (Hom.m α)] (l : IsOrderLinearHom p.i p'.i α)
    (hc : Mult p.toPObj.cl p'.toPObj.cl α 1) :
    ∃ a : D.G, (∀ y, a • y ∈ D.Λ ↔ y ∈ D.Λ) ∧ ∀ y, Hom.app α _ (p.μ.η (a • y)) = p'.μ.η y := by
  have q : pbc (Hom.m α) (cl p'.L p'.inv) = cl p.L p.inv :=
    (lIso_pb_iff_pbc_cl_eq p'.inv p.inv).1 ((po k D 1 Ω).2.2.1 p.toPObj p'.toPObj α hi l hc).2.2
  have q' : cl _ (invertible_tensorPower p.inv 1) = cl _ (invertible_tensorPower (invertible_pullback (Hom.m α) p'.inv) 1) := by
    rw [cl_tensorPower p.inv, cl_tensorPower (invertible_pullback _ p'.inv), cl_pullback₂ _ p'.inv, q]
  obtain ⟨ε⟩ := cl_eq.1 q'
  obtain ⟨A, hA⟩ := exists_A D.Λ ((Hom.app α _).comp p.μ.η) p'.μ.η (fun b x => orderActionOnPoints p'.i b x)
    (fun y => (map_eq_zero_iff _ (app_inj α _)).trans (p.μ.ker y)) p'.μ.ker
    (fun b y => (congrArg (Hom.app α _) (p.μ.lin b y)).trans (app_orderActionOnPoints l b _)) p'.μ.lin
    (fun y => by
      obtain ⟨m, hm, hy⟩ := D.tors y
      obtain ⟨x, hx⟩ := app_surj α _ (p'.μ.η y)
      obtain ⟨z, rfl⟩ := p.μ.surj x m hm (app_inj α _ (by rw [map_nsmul, hx, IwahoriModel.SG.Lvc.eta_tors _ hy, map_zero]))
      exact ⟨z, hx⟩)
    (fun z => by
      obtain ⟨m, hm, hz⟩ := D.tors z
      exact p'.μ.surj _ m hm (by rw [← map_nsmul, AddMonoidHom.comp_apply, (p.μ.ker _).2 hz, map_zero]))
  simp only [AddMonoidHom.comp_apply] at hA
  obtain ⟨ζ, hζ, hw⟩ := p.μ.weil
  obtain ⟨ζ', hζ', hw'⟩ := p'.μ.weil
  obtain ⟨v, hv⟩ := exists_u ζ ζ' hζ hζ'
  obtain ⟨δ, d1, d2⟩ := D.G_full A v fun m y y' z z' hm hy hy' e e' => by
    rw [hA] at e e'
    have t1 : ∀ {y z}, m • y ∈ D.Λ → Hom.app α _ (p.μ.η z) = p'.μ.η y → m • p.μ.η z = 0 := fun hy e =>
      app_inj α _ (by rw [map_nsmul, e, IwahoriModel.SG.Lvc.eta_tors _ hy, map_zero])
    have t2 : ∀ {z}, m • p.μ.η z = 0 → m • z ∈ D.Λ := fun hz => by rwa [← map_nsmul, p.μ.ker] at hz
    have w := hw' m y y' hm hy hy'
    rw [← e, ← e', ← hv] at w
    have := (W.existsUnique_weilPairing_value p.inv hm (t1 hy e) (t1 hy' e')).unique (hw m z z' hm (t2 (t1 hy e)) (t2 (t1 hy' e')))
      (W.weilPairing_of_tensorPower_iso (invertible_pullback _ p'.inv) p.inv hm one_pos ε (t1 hy e) (t1 hy' e') (W.pb α (t1 hy e) w))
    have := hζ (Units.ext this)
    rw [one_mul] at this
    exact this
  exact ⟨δ, d1, fun y => (hA _ _).1 (d2 y).symm⟩

end SG.ReductionTwistIsomorphism
end
end IwahoriModel
end
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open scoped Matrix
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace IwahoriModel.IntegralLatticeExistence
open _root_.UnitaryShimuraModels (AbS orderActionOnPoints)
open _root_.UnitaryShimuraModels.AbS (Hom)
open _root_.IwahoriModel.DivisibilityDegreeOnPoints _root_.IwahoriModel.ValuationRingMatrices _root_.IwahoriModel.SG UnitarySimilitudeShimura.CC
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {L : SplitPlaceIdempotents D.O D.I} {j : D.I} {E : Type} [Field E] [NumberField E]
  {u : AutomorphyLiftingStatement.Pl E}

theorem toIntegralVector_add {x y : VLf u} (hx : IwahoriModel.IsIntegralLocalVector x) (hy : IwahoriModel.IsIntegralLocalVector y) : integralLiftVector (x + y) = integralLiftVector x + integralLiftVector y := by
  have e : x + y = co u ∘ (integralLiftVector x + integralLiftVector y) := by
    funext i
    have h1 := congrFun (co_comp_toOv hx) i
    have h2 := congrFun (co_comp_toOv hy) i
    simp only [Function.comp, Pi.add_apply, map_add] at h1 h2 ⊢
    rw [h1, h2]
  rw [e, toOv_co_comp]

theorem int_add {x y : VLf u} (hx : IwahoriModel.IsIntegralLocalVector x) (hy : IwahoriModel.IsIntegralLocalVector y) : IwahoriModel.IsIntegralLocalVector (x + y) := fun i =>
  (Valued.v.map_add _ _).trans (max_le (hx i) (hy i))

theorem reduceVector_add {x y : VLf u} (hx : IwahoriModel.IsIntegralLocalVector x) (hy : IwahoriModel.IsIntegralLocalVector y) : residueVector₂ (x + y) = residueVector₂ x + residueVector₂ y := by
  funext i
  simp only [residueVector₂, toIntegralVector_add hx hy, Pi.add_apply, map_add]

theorem int_neg {x : VLf u} (hx : IwahoriModel.IsIntegralLocalVector x) : IwahoriModel.IsIntegralLocalVector (-x) := fun i => by
  rw [Pi.neg_apply, Valuation.map_neg]; exact hx i

theorem int_nsmul {x : VLf u} (hx : IwahoriModel.IsIntegralLocalVector x) (n : ℕ) : IwahoriModel.IsIntegralLocalVector (n • x) := by
  induction n with
  | zero => rw [zero_nsmul]; exact int_zero
  | succ n ih => rw [succ_nsmul]; exact int_add ih hx

theorem reduceVector_zero₂ : residueVector₂ (0 : VLf u) = 0 := by
  have := reduceVector_add (int_zero (u := u)) int_zero
  rw [add_zero] at this
  exact left_eq_add.1 this

theorem reduceVector_nsmul {x : VLf u} (hx : IwahoriModel.IsIntegralLocalVector x) (n : ℕ) : residueVector₂ (n • x) = n • residueVector₂ x := by
  induction n with
  | zero => rw [zero_nsmul, zero_nsmul]; exact reduceVector_zero₂
  | succ n ih => rw [succ_nsmul, succ_nsmul, reduceVector_add (int_nsmul hx n) hx, ih]

theorem int_sub {x y : VLf u} (hx : IwahoriModel.IsIntegralLocalVector x) (hy : IwahoriModel.IsIntegralLocalVector y) : IwahoriModel.IsIntegralLocalVector (x - y) := by
  rw [sub_eq_add_neg]; exact int_add hx (int_neg hy)

theorem reduceVector_sub {x y : VLf u} (hx : IwahoriModel.IsIntegralLocalVector x) (hy : IwahoriModel.IsIntegralLocalVector y) : residueVector₂ (x - y) = residueVector₂ x - residueVector₂ y := by
  have e := reduceVector_add (int_sub hx hy) hy
  rw [sub_add_cancel] at e
  rw [e, add_sub_cancel_right]

theorem card_fib {T A B : Type*} (f : T → A) (g : T → B) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ a b, f a = f b ↔ g a = g b) : Nat.card A = Nat.card B := by
  have e : ∀ a, f (Function.surjInv hf a) = a := Function.surjInv_eq hf
  refine Nat.card_congr (Equiv.ofBijective (fun a => g (Function.surjInv hf a)) ⟨fun a b hab => ?_, fun b => ?_⟩)
  · rw [← e a, ← e b]; exact (h _ _).2 hab
  · obtain ⟨t, rfl⟩ := hg b
    exact ⟨f t, (h _ _).1 (e _)⟩

variable (lw : PELLocalDataAtPlace D L j u) {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} {p p' : InfiniteLevelPoint D s} (φ : Hom p.X p'.X)

def IsDividedKernelVector (y : VLf u) : Prop := Hom.app φ _ (p.μ.η (lw.ι₁ ((L.l : DefiniteUnitaryGroup.Ew E u)⁻¹ • y))) = 0

include lw in
theorem l_ne' : (L.l : DefiniteUnitaryGroup.Ew E u) ≠ 0 := by
  have := l_ne (r := 1) lw.deg
  rwa [pow_one] at this

include lw in
theorem nat_inv (y : VLf u) : L.l • ((L.l : DefiniteUnitaryGroup.Ew E u)⁻¹ • y) = y := by
  rw [← Nat.cast_smul_eq_nsmul (DefiniteUnitaryGroup.Ew E u), smul_smul, mul_inv_cancel₀ (l_ne' lw), one_smul]

include lw in
theorem inv_nat (y : VLf u) : (L.l : DefiniteUnitaryGroup.Ew E u)⁻¹ • L.l • y = y := by
  rw [← Nat.cast_smul_eq_nsmul (DefiniteUnitaryGroup.Ew E u), smul_smul, inv_mul_cancel₀ (l_ne' lw), one_smul]

theorem ker_add {a b : VLf u} (ha : IsDividedKernelVector lw φ a) (hb : IsDividedKernelVector lw φ b) : IsDividedKernelVector lw φ (a + b) := by
  unfold IsDividedKernelVector at *
  rw [smul_add, map_add, map_add, map_add, ha, hb, add_zero]

theorem ker_nsmul {a : VLf u} (ha : IsDividedKernelVector lw φ a) (n : ℕ) : IsDividedKernelVector lw φ (n • a) := by
  unfold IsDividedKernelVector at *
  rw [smul_comm, map_nsmul, map_nsmul, map_nsmul, ha, smul_zero]

theorem ker_of_int {y : VLf u} (h : IwahoriModel.IsIntegralLocalVector ((L.l : DefiniteUnitaryGroup.Ew E u)⁻¹ • y)) : IsDividedKernelVector lw φ y := by
  unfold IsDividedKernelVector
  rw [(eta_one lw p _).2 h]
  exact map_zero _

include lw in
theorem inv_int_iff {y : VLf u} (hy : IwahoriModel.IsIntegralLocalVector y) : IwahoriModel.IsIntegralLocalVector ((L.l : DefiniteUnitaryGroup.Ew E u)⁻¹ • y) ↔ residueVector₂ y = 0 := by
  have h2 : ∀ i, y i = (L.l : DefiniteUnitaryGroup.Ew E u) * ((L.l : DefiniteUnitaryGroup.Ew E u)⁻¹ • y) i := fun i => by
    rw [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (l_ne' lw)]
  have hv : ∀ i, Valued.v (y i) = WithZero.exp (-1 : ℤ) * Valued.v (((L.l : DefiniteUnitaryGroup.Ew E u)⁻¹ • y) i) := fun i => by
    conv_lhs => rw [h2 i]
    rw [map_mul, lw.deg.2]
  have h1 : WithZero.exp (-1 : ℤ) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  constructor
  · intro h
    funext i
    refine (residueVector_apply_eq_zero_iff hy i).2 ?_
    rw [hv]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (h i)) h1
  · intro h i
    have h3 := le_exp_neg_one ((residueVector_apply_eq_zero_iff hy i).1 (congrFun h i))
    rw [hv] at h3
    refine le_of_mul_le_mul_left (a := WithZero.exp (-1 : ℤ)) ?_ (zero_lt_iff.2 WithZero.exp_ne_zero)
    rwa [mul_one]

include lw in
theorem exists_nat (c : kw u) : ∃ n : ℕ, (n : kw u) = c := by
  have hk : Fintype.card (kw u) = L.l := by rw [card_residueField_eq]; exact lw.deg.1
  let e := ZMod.ringEquivOfPrime (kw u) L.prime hk
  have : NeZero L.l := ⟨L.prime.ne_zero⟩
  exact ⟨(e.symm c).val, by rw [← map_natCast e, ZMod.natCast_zmod_val, RingEquiv.apply_symm_apply]⟩

theorem exists_lat {i : ℕ} (hi : i ≤ 2 * Rank.r) (hd : ∀ x : p.X.P Ω, L.KernelAtPlace j (X := p.toPObj.ob) φ Ω x → L.l • x = 0)
    (hc : Nat.card {x : p.X.P Ω // L.KernelAtPlace j (X := p.toPObj.ob) φ Ω x} = L.l ^ (2 * Rank.r - i)) :
    ∃ δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ u (2 * Rank.r) i, ∀ y, y ∈ UnitarySimilitudeShimura.lat u (2 * Rank.r) δ ↔ IsDividedKernelVector lw φ y := by
  have hint : ∀ y, IsDividedKernelVector lw φ y → IwahoriModel.IsIntegralLocalVector y := fun y hy => by
    have := hd _ ⟨hy, primaryTorsion_eta_iota_one lw p _⟩
    rwa [← map_nsmul, ← map_nsmul, nat_inv lw, eta_one] at this
  let S : Submodule (kw u) (Fin (2 * Rank.r) → kw u) :=
    { carrier := {t | ∃ y, IsDividedKernelVector lw φ y ∧ residueVector₂ y = t}
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a + b, ker_add lw φ ha hb, reduceVector_add (hint a ha) (hint b hb)⟩
      zero_mem' := ⟨0, ker_of_int lw φ (by rw [smul_zero]; exact int_zero), reduceVector_zero₂⟩
      smul_mem' := by
        rintro c _ ⟨a, ha, rfl⟩
        obtain ⟨n, rfl⟩ := exists_nat lw c
        exact ⟨n • a, ker_nsmul lw φ ha n, by rw [reduceVector_nsmul (hint a ha), Nat.cast_smul_eq_nsmul]⟩ }
  have hcard : Nat.card {x : p.X.P Ω // L.KernelAtPlace j (X := p.toPObj.ob) φ Ω x} = Nat.card S := by
    refine card_fib (T := {y // IsDividedKernelVector lw φ y})
      (fun y => ⟨p.μ.η (lw.ι₁ ((L.l : DefiniteUnitaryGroup.Ew E u)⁻¹ • y.1)), y.2, primaryTorsion_eta_iota_one lw p _⟩) (fun y => ⟨residueVector₂ y.1, y.1, y.2, rfl⟩)
      (fun x => ?_) (fun t => ?_) fun a b => ?_
    · obtain ⟨a, ha⟩ := char_one lw p x.2.2
      refine ⟨⟨L.l • a, ?_⟩, Subtype.ext ?_⟩
      · unfold IsDividedKernelVector
        rw [inv_nat lw, ← ha]
        exact x.2.1
      · simp only
        rw [inv_nat lw, ← ha]
    · obtain ⟨t, y, hy, rfl⟩ := t
      exact ⟨⟨y, hy⟩, rfl⟩
    · rw [Subtype.mk.injEq, Subtype.mk.injEq, ← sub_eq_zero, ← map_sub, ← map_sub, ← smul_sub, eta_one,
        inv_int_iff lw (int_sub (hint _ a.2) (hint _ b.2)), reduceVector_sub (hint _ a.2) (hint _ b.2), sub_eq_zero]
  have hk : Nat.card (kw u) = L.l := by rw [Nat.card_eq_fintype_card, card_residueField_eq]; exact lw.deg.1
  have hS : Module.finrank (kw u) S = 2 * Rank.r - i := by
    have := Module.natCard_eq_pow_finrank (K := kw u) (V := S)
    rw [← hcard, hc, hk] at this
    exact (Nat.pow_right_injective L.prime.two_le this).symm
  obtain ⟨δ, hδ, hl⟩ := exists_mem_Tset_lat_eq_Lam hi S hS
  refine ⟨δ, hδ, fun y => ?_⟩
  rw [hl]
  constructor
  · rintro ⟨hy, y₀, h₀, e⟩
    have h1 := int_sub hy (hint y₀ h₀)
    have h2 := (inv_int_iff lw h1).2 (by rw [reduceVector_sub hy (hint y₀ h₀), e, sub_self])
    have h3 := ker_add lw φ (ker_of_int lw φ h2) h₀
    rwa [sub_add_cancel] at h3
  · exact fun h => ⟨hint y h, y, h, rfl⟩

end IwahoriModel.IntegralLatticeExistence

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open scoped Matrix
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels (AbS orderActionOnPoints IsOrderLinearHom HasQuasiInverse)
open _root_.UnitaryShimuraModels.AbS (Hom)
open _root_.IwahoriModel.DivisibilityDegreeOnPoints _root_.IwahoriModel.ValuationRingMatrices _root_.IwahoriModel.ReductionTwistIsomorphism _root_.IwahoriModel.IntegralLatticeExistence

theorem typeIsogenyFromLattice_of_localIsogenyCalculus (K : LocalIsogenyCalculus) (po : PolOf) (rc : RelCalc) (ac : Act) (lt : LatticesOfHeckeType) : TypeIsogenyFromLattice := by
  intro k _ _ D L j E _ _ u lw Ω _ _ _ s p p' φ i hdis hi hat hdv hcard
  have hq : IsLinearQuasiInvertible (X := p.toPObj.ob) (Y := p'.toPObj.ob) φ := IsogenyAtPlaceCancellation.isQuasiInvertible_of_isogenyAtPlace hat
  have hd : ∀ x : p.X.P Ω, L.KernelAtPlace j (X := p.toPObj.ob) φ Ω x → L.l • x = 0 := fun x hx => by
    have := (OrderActionQuasiInverse.kernelAt_le_of_dividesAt L (IsogenyAtPlaceCancellation.mul_lin L p.toPObj.ob 1) hdv Ω x hx).1
    rwa [app_mul', pow_one] at this
  obtain ⟨δ, hδ, hlat⟩ := exists_lat lw φ hi hd hcard
  obtain ⟨hb, -, hdet⟩ := (lt E u L.l lw.deg).2.1 i hi δ hδ
  obtain ⟨p'', hp''⟩ := ac k D Ω s p (lw.inc δ) hdis
  obtain ⟨⟨φ'', -, e''⟩, hred⟩ := integralIsogeny_of_localIsogenyCalculus K rc k D L j E u lw Ω s p p'' δ 1 hp'' hb
  have hR := hred φ'' e''
  have hq'' : IsLinearQuasiInvertible (X := p.toPObj.ob) (Y := p''.toPObj.ob) φ'' := IsogenyAtPlaceCancellation.isQuasiInvertible_of_isogenyAtPlace hR.atPlace₃
  have hmat : ∀ a : VLf u, ((L.l : DefiniteUnitaryGroup.Ew E u) ^ 1) • a = δ.val *ᵥ (matOne L.l 1 δ *ᵥ a) := fun a => by
    rw [matOne, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  have hnat : ∀ a : VLf u, L.l • a = ((L.l : DefiniteUnitaryGroup.Ew E u) ^ 1) • a := fun a => by
    have := nat_smul (u := u) L.l 1 a
    rwa [pow_one] at this
  have d1 : L.DividesAtPlace j (X := p.toPObj.ob) (Y₁ := p''.toPObj.ob) (Y₂ := p'.toPObj.ob) φ'' φ := localDvd_of_points L hq'' fun x hx => by
    obtain ⟨a, rfl⟩ := char_one lw p hx.2
    have h1 := (pts_one lw e'' a).1 hx.1
    have h2 := (hlat (L.l • a)).1 ⟨_, h1, by rw [hnat, hmat]⟩
    unfold IsDividedKernelVector at h2
    rwa [inv_nat lw] at h2
  have d2 : L.DividesAtPlace j (X := p.toPObj.ob) (Y₁ := p'.toPObj.ob) (Y₂ := p''.toPObj.ob) φ φ'' := localDvd_of_points L hq fun x hx => by
    obtain ⟨a, rfl⟩ := char_one lw p hx.2
    obtain ⟨v, hv, e⟩ := (hlat (L.l • a)).2 (by unfold IsDividedKernelVector; rw [inv_nat lw]; exact hx.1)
    refine (pts_one lw e'' a).2 ?_
    have e2 : matOne L.l 1 δ *ᵥ a = v := by
      rw [matOne, Matrix.smul_mulVec, ← Matrix.mulVec_smul, ← hnat, e, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    rw [e2]
    exact hv
  have pol : ∀ q : InfiniteLevelPoint D s, IsPol q.toPObj.ob q.toPObj.cl 1 := fun q => (po k D 1 Ω).1 q.toPObj
  have hl1 : ¬ L.l ∣ 1 := fun h => L.prime.one_lt.ne' (Nat.dvd_one.1 h)
  obtain ⟨θ, iθ, lθ, mθ, eθ⟩ := (K.fw D.O D.I L D.g Ω j 1 1 p.toPObj.ob p''.toPObj.ob p'.toPObj.ob p.toPObj.cl p''.toPObj.cl
    p'.toPObj.cl φ'' φ hl1 (pol p'') (pol p')).2 hR.atPlace₃ hat (Or.inl ⟨d1, d2⟩)
  obtain ⟨a, ha, hta⟩ := ReductionTwistIsomorphism.twist_of_iso po θ lθ mθ
  have eq : ∀ y, Hom.app φ _ (p.μ.η ((lw.inc δ * a) • y)) = p'.μ.η (L.l • y) := fun y => by
    rw [mul_smul, ← eθ, Hom.comp_app, e'', pow_one, ← smul_nat, hta]
  have hcl : Nat.card {x : p.X.P Ω // L.KernelAtPlace (L.c j) (X := p.toPObj.ob) φ Ω x} = L.l ^ (2 * Rank.r + i) := by
    have h1 := card_two lw e'' hb hdet
    rw [show 4 * Rank.r * 1 - (2 * Rank.r - i) = 2 * Rank.r + i by omega] at h1
    rw [← h1]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun x => and_congr_left fun _ => ?_)
    rw [← eθ, Hom.comp_app]
    exact map_eq_zero_iff _ (_root_.UnitaryShimuraModels.Lvc.app_inj θ _)
  refine ⟨δ, hδ, a, ha, ⟨L.l, L.l ^ (2 * 1), 1, φ, L.prime.pos, pow_pos L.prime.pos _, one_pos, hat.lin, ?_, eq⟩, eq,
    hlat, ⟨hat, hdv, localDegree_of_card_points L K.dg hq hcard, localDegree_of_card_points L K.dg hq hcl⟩⟩
  refine (_root_.UnitaryShimuraModels.HeckeRelationCalculus.sameCl_tensorPower_pullback_iff φ p'.inv p.inv _ _).2 fun T t x y => ?_
  rw [one_smul]
  exact hat.mult T t x y
end IwahoriModel.SG
end
end
end
