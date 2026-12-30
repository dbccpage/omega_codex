import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.IwahoriMatrices
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.NoetherianSpectrum
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HodgeBundleFrames
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HasseInvariant
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.HasseInvariant
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ModuliScheme
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.WeilPairingCalculus
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ModuliBaseChange
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂.FrameDeterminantsIsogenyFactors
open UnitaryShimuraModels UnitaryShimuraModels.AbS NumberField CategoryTheory

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
  {s : 𝓞 k →+* Ω} {g : ℕ} {X : AbS Ω g}

variable (D s) in
abbrev frOf (i : D.O →+* End X) (d : X.Lie) (b : Fin D.N → d.V)
    (hb : Om.Fr b ((Adm.LieDifferentialRingHom d lieD_holds).comp i (D.a : D.O)) (s (D.τ D.a))) : LieFr D s X i where
  d := d
  Dv := (Adm.LieDifferentialRingHom d lieD_holds).comp i
  hD c := Adm.isD_Dv d lieD_holds (i c)
  e := (Om.basis_of_fr hb).choose.map (LinearEquiv.ofEq _ _ (by rw [Algebra.algebraMap_eq_smul_one]))

theorem frOf_e (i : D.O →+* End X) (d : X.Lie) (b : Fin D.N → d.V)
    (hb : Om.Fr b ((Adm.LieDifferentialRingHom d lieD_holds).comp i (D.a : D.O)) (s (D.τ D.a))) (j : Fin D.N) :
    ((frOf D s i d b hb).e j).1 = b j := by
  simp only [frOf, Module.Basis.map_apply]
  exact (Om.basis_of_fr hb).choose_spec j

theorem frameRatio_eigenFrame_eq_det (i : D.O →+* End X) (d : X.Lie) (b b' : Fin D.N → d.V)
    (hb : Om.Fr b ((Adm.LieDifferentialRingHom d lieD_holds).comp i (D.a : D.O)) (s (D.τ D.a)))
    (hb' : Om.Fr b' ((Adm.LieDifferentialRingHom d lieD_holds).comp i (D.a : D.O)) (s (D.τ D.a)))
    (m : Matrix (Fin D.N) (Fin D.N) Ω) (hm : ∀ j, b j = ∑ l, m j l • b' l) :
    frR (frOf D s i d b hb) (frOf D s i d b' hb') = m.det := by
  unfold frR detF
  rw [detIn_congr (frOf D s i d b hb).e (frOf D s i d b' hb').e
    (isDifferential_unique₂ (dOf_spec (frOf D s i d b hb) (frOf D s i d b' hb') _) (isDifferential_id d)) _ (fun x hx => hx)]
  rw [detIn_eq, ← Matrix.det_transpose]
  congr 1
  ext j l
  rw [Matrix.transpose_apply, LinearMap.toMatrix_apply]
  have hF : (frOf D s i d b hb).e j = ∑ r, m j r • (frOf D s i d b' hb').e r := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul]
    rw [frOf_e, hm]
    exact Finset.sum_congr rfl (fun r _ => by rw [frOf_e])
  show (frOf D s i d b' hb').e.repr ((frOf D s i d b hb).e j) l = m j l
  rw [hF, map_sum]
  simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

def baseChangeFrame {T : Type} [CommRing T] {ψ : T →+* Ω} {X : AbS T D.g} {X₁ : AbS Ω D.g} {gA : X₁.A ⟶ X.A}
    {i : D.O →+* End X} {i₁ : D.O →+* End X₁} (hb : IsBC ψ X X₁ gA)
    (hi : ∀ b, Hom.m (End.h (i₁ b)) ≫ gA = gA ≫ Hom.m (End.h (i b))) {d : X.Lie} (d₁ : X₁.Lie)
    {Da : Module.End T d.V} (hD : Lie.IsDifferentialOf d d (End.h (i D.a)) Da) (s₀ : 𝓞 k →+* T) (hs : IsUnit (s₀ D.dis))
    {f : Fin D.N → d.V} (hf : Om.Fr f Da (s₀ (D.τ D.a))) (f₁ : Fin D.N → d₁.V) (ht : IsTangentBaseChange ψ d d₁ gA f f₁) :
    LieFr D (ψ.comp s₀) X₁ i₁ :=
  frOf D (ψ.comp s₀) i₁ d₁ f₁ (Om.isEigenspaceFrame_baseChange hb hi hD (Adm.isD_Dv d₁ lieD_holds (i₁ D.a)) s₀ hs hf ht)

theorem baseChangeFrame_basis_apply {T : Type} [CommRing T] {ψ : T →+* Ω} {X : AbS T D.g} {X₁ : AbS Ω D.g} {gA : X₁.A ⟶ X.A}
    {i : D.O →+* End X} {i₁ : D.O →+* End X₁} (hb : IsBC ψ X X₁ gA)
    (hi : ∀ b, Hom.m (End.h (i₁ b)) ≫ gA = gA ≫ Hom.m (End.h (i b))) {d : X.Lie} (d₁ : X₁.Lie)
    {Da : Module.End T d.V} (hD : Lie.IsDifferentialOf d d (End.h (i D.a)) Da) (s₀ : 𝓞 k →+* T) (hs : IsUnit (s₀ D.dis))
    {f : Fin D.N → d.V} (hf : Om.Fr f Da (s₀ (D.τ D.a))) (f₁ : Fin D.N → d₁.V) (ht : IsTangentBaseChange ψ d d₁ gA f f₁)
    (j : Fin D.N) : ((baseChangeFrame hb hi d₁ hD s₀ hs hf f₁ ht).e j).1 = f₁ j :=
  frOf_e (s := ψ.comp s₀) i₁ d₁ f₁ (Om.isEigenspaceFrame_baseChange hb hi hD (Adm.isD_Dv d₁ lieD_holds (i₁ D.a)) s₀ hs hf ht) j
end IwahoriModel.IwahoriLevelModel₂.FrameDeterminantsIsogenyFactors
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂.FrameDeterminantsIsogenyFactors
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.Om NumberField CategoryTheory AlgebraicGeometry

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R}
  {S : Sh i s₀} {ω : Coc S.X} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

theorem evalAt_congr {X : SmallScheme₄} {T : Type} [CommRing T] {x y : Sp T ⟶ X} (e : y = x) {U : X.Opens}
    (hy : ⊤ ≤ y ⁻¹ᵁ U) (hx : ⊤ ≤ x ⁻¹ᵁ U) (c : Γ(X, U)) : evalAt y U hy c = evalAt x U hx c := by
  subst e; rfl

theorem str_ev {U : S.X.Opens} {hU : IsAffineOpen U} (K : Ch S hU) {T : Type} [CommRing T] {φ : Γ(S.X, U) →+* T}
    {s : R →+* T} (hx : (spm φ ≫ hU.fromSpec) ≫ S.f = spm s) : φ.comp K.str = s := by
  apply SpecialisationMapLemmas.eq_of_specMap_eq₃
  rw [SpecialisationMapLemmas.specMap_comp₂₄, ← K.hs, ← hx, Category.assoc]

theorem isFr_at (ob : ModuliObjectBaseChange) (om : HodgeBundleData S ω) (a : ω.I) (x : Sp Ω ⟶ S.X) (h : ⊤ ≤ x ⁻¹ᵁ ω.U a) (s : R →+* Ω)
    (v : NaiveModuliObject₂ i Ω) (hv : x ≫ S.c = S.pt s v) (e : v.X.Lie) :
    ∃ g b, IsFr (chartOfHodgeBundleData om a).C (ev x _ h) v e g b := by
  have hx := ev_spec x (ω.aff a) h
  have hs : x ≫ S.f = spm s := by rw [← Category.assoc, hv, S.pt_over]
  obtain ⟨v', e', g'', b'', h', -⟩ := fr_ex ob (chartOfHodgeBundleData om a).C (ev x _ h)
  have p2 := moduliPoint_comp_of_localBaseChange ob S.toMod (chartOfHodgeBundleData om a).str h'.1
  rw [← (chartOfHodgeBundleData om a).hu, ← Category.assoc, hx, str_ev (chartOfHodgeBundleData om a) (by rw [hx]; exact hs), hv] at p2
  obtain ⟨θ, hθ⟩ := Md.NaiveObjectLocalBaseChange.iso_iff.1 ((S.pt_iff _ _ _).1 p2.symm)
  obtain ⟨b', hb⟩ := fr_iso h' hθ e
  exact ⟨_, b', hb⟩

theorem frAt_fr (ob : ModuliObjectBaseChange) (hs : IsUnit (s₀ D.dis)) (om : HodgeBundleData S ω) (a : ω.I) (x : Sp Ω ⟶ S.X)
    (h : ⊤ ≤ x ⁻¹ᵁ ω.U a) (s : R →+* Ω) (v : NaiveModuliObject₂ i Ω) (hv : x ≫ S.c = S.pt s v) (e : v.X.Lie) :
    Om.Fr (isFr_at ob om a x h s v hv e).choose_spec.choose ((Adm.LieDifferentialRingHom e lieD_holds).comp v.ι (D.a : D.O))
      ((s.comp s₀) (D.τ D.a)) := by
  have hI := (isFr_at ob om a x h s v hv e).choose_spec.choose_spec
  have := fr_of hs (chartOfHodgeBundleData om a) hI (Adm.isD_Dv e lieD_holds (v.ι D.a))
  rw [str_ev (chartOfHodgeBundleData om a) (by rw [ev_spec x (ω.aff a) h, ← Category.assoc, hv, S.pt_over])] at this
  exact this

def frAt (ob : ModuliObjectBaseChange) (hs : IsUnit (s₀ D.dis)) (om : HodgeBundleData S ω) (a : ω.I) (x : Sp Ω ⟶ S.X) (h : ⊤ ≤ x ⁻¹ᵁ ω.U a)
    (s : R →+* Ω) (v : NaiveModuliObject₂ i Ω) (hv : x ≫ S.c = S.pt s v) (e : v.X.Lie) : LieFr D (s.comp s₀) v.X v.ι :=
  frOf D (s.comp s₀) v.ι e (isFr_at ob om a x h s v hv e).choose_spec.choose (frAt_fr ob hs om a x h s v hv e)

theorem frameRatio_chartFrame_eq_cocycle (ob : ModuliObjectBaseChange) (hs : IsUnit (s₀ D.dis)) (om : HodgeBundleData S ω) (a a₁ : ω.I) (x : Sp Ω ⟶ S.X)
    (h : ⊤ ≤ x ⁻¹ᵁ ω.U a) (h₁ : ⊤ ≤ x ⁻¹ᵁ ω.U a₁) (h₂ : ⊤ ≤ x ⁻¹ᵁ (ω.U a ⊓ ω.U a₁)) (s : R →+* Ω)
    (v : NaiveModuliObject₂ i Ω) (hv : x ≫ S.c = S.pt s v) (e : v.X.Lie) :
    frR (frAt ob hs om a x h s v hv e) (frAt ob hs om a₁ x h₁ s v hv e) =
      evalAt x _ h₂ (ω.c a a₁ : Γ(S.X, ω.U a ⊓ ω.U a₁)) := by
  have P := isFr_at ob om a x h s v hv e
  have hI := (isFr_at ob om a x h s v hv e).choose_spec.choose_spec
  have hI₁ := (isFr_at ob om a₁ x h₁ s v hv e).choose_spec.choose_spec
  have hx := ev_spec x (ω.aff a) h
  have hx₁ := ev_spec x (ω.aff a₁) h₁
  obtain ⟨m, hm, hdet⟩ := om.chg a a₁ Ω (ev x _ h) (ev x _ h₁) v e _ _ _ _ (by rw [hx]; exact h₂)
    (baseChange_of_localBaseChange hI.1) (baseChange_of_localBaseChange hI₁.1) (hx.trans hx₁.symm) hI.2 hI₁.2
  unfold frAt
  rw [frameRatio_eigenFrame_eq_det _ _ _ _ _ _ m hm, hdet]
  exact evalAt_congr hx _ _ _
end FrameDeterminantsIsogenyFactors
end IwahoriLevelModel₂
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂.FrameDeterminantsIsogenyFactors
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.Om NumberField CategoryTheory AlgebraicGeometry

theorem detIn_one {R V V' ι : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V']
    [Fintype ι] [DecidableEq ι] {P : Submodule R V} {P' : Submodule R V'} (e : Module.Basis ι R P)
    (e' : Module.Basis ι R P') (f : V →ₗ[R] V') (h : ∀ x ∈ P, f x ∈ P') (hf : ∀ j, f (e j) = e' j) :
    detIn e e' f h = 1 := by
  rw [detIn_eq]
  have : LinearMap.toMatrix e e' (f.restrict h) = 1 := by
    ext j l
    rw [LinearMap.toMatrix_apply]
    have : f.restrict h (e l) = e' l := Subtype.ext (hf l)
    rw [this, Module.Basis.repr_self, Finsupp.single_apply, Matrix.one_apply]
    by_cases hjl : l = j
    · subst hjl; simp
    · simp [hjl, Ne.symm hjl]
  rw [this, Matrix.det_one]

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
  {s : 𝓞 k →+* Ω} {Y X : AbS Ω D.g} {iY : D.O →+* End Y} {iX : D.O →+* End X}

theorem tan_iso_d (θ : Hom Y X) [IsIso (Hom.m θ)] {e : X.Lie} {d₁ : Y.Lie} {b : Fin D.N → e.V}
    {f₁ : Fin D.N → d₁.V} (ht : IsTangentBaseChange (RingHom.id Ω) e d₁ (Hom.m θ) b f₁) {L : d₁.V →ₗ[Ω] e.V}
    (hL : Lie.IsDifferentialOf d₁ e θ L) (j : Fin D.N) : L (f₁ j) = b j := by
  have hv : IsTangentVectorBaseChange (RingHom.id Ω) e d₁ (Hom.m θ) (b j) (f₁ j) := tangentBaseChange_iff_forall.1 ht j
  have h1 := tan_D (b := Hom.m (Hom.id X)) (Φ := Hom.id X) rfl (isDifferential_id e) hL hv
  have : IsIso (Hom.m (Hom.id X)) := by rw [show Hom.m (Hom.id X) = 𝟙 _ from rfl]; infer_instance
  have hb : IsBC (RingHom.id Ω) X X (Hom.m (Hom.id X)) := Hf.isBaseChange_of_isIso (Hom.id X)
  have h2 : IsTangentVectorBaseChange (RingHom.id Ω) e e (Hom.m (Hom.id X)) (b j) (b j) := by
    have := tangentBaseChange_iff_forall.1 (tan_refl e b) j
    simpa using this
  exact tan_uniq hb h1 h2

theorem pull_ex (θ : Hom Y X) [IsIso (Hom.m θ)] (hl : IsOrderLinearHom iY iX θ) (e : X.Lie) (b : Fin D.N → e.V)
    (hs : IsUnit (s D.dis)) (hb : Om.Fr b ((Adm.LieDifferentialRingHom e lieD_holds).comp iX (D.a : D.O)) (s (D.τ D.a))) (d₁ : Y.Lie) :
    ∃ f₁ : Fin D.N → d₁.V, IsTangentBaseChange (RingHom.id Ω) e d₁ (Hom.m θ) b f₁ ∧
      Om.Fr f₁ ((Adm.LieDifferentialRingHom d₁ lieD_holds).comp iY (D.a : D.O)) (s (D.τ D.a)) := by
  have hB : IsBC (RingHom.id Ω) X Y (Hom.m θ) := Hf.isBaseChange_of_isIso θ
  obtain ⟨f₁, ht⟩ := tan_ex hB e d₁ b
  refine ⟨f₁, ht, ?_⟩
  have hi : ∀ c, Hom.m (End.h (iY c)) ≫ Hom.m θ = Hom.m θ ≫ Hom.m (End.h (iX c)) := fun c => by
    have := congrArg Hom.m (hl c); simpa using this
  exact Om.isEigenspaceFrame_baseChange hB hi (Adm.isD_Dv e lieD_holds (iX D.a)) (Adm.isD_Dv d₁ lieD_holds (iY D.a)) s hs hb ht

variable (D s) in
def frPull (θ : Hom Y X) [IsIso (Hom.m θ)] (hl : IsOrderLinearHom iY iX θ) (e : X.Lie) (b : Fin D.N → e.V)
    (hs : IsUnit (s D.dis)) (hb : Om.Fr b ((Adm.LieDifferentialRingHom e lieD_holds).comp iX (D.a : D.O)) (s (D.τ D.a))) (d₁ : Y.Lie) :
    LieFr D s Y iY :=
  frOf D s iY d₁ (pull_ex θ hl e b hs hb d₁).choose (pull_ex θ hl e b hs hb d₁).choose_spec.2

theorem frameDet_pullbackFrame_eq_one (θ : Hom Y X) [IsIso (Hom.m θ)] (hl : IsOrderLinearHom iY iX θ) (e : X.Lie) (b : Fin D.N → e.V)
    (hs : IsUnit (s D.dis)) (hb : Om.Fr b ((Adm.LieDifferentialRingHom e lieD_holds).comp iX (D.a : D.O)) (s (D.τ D.a))) (d₁ : Y.Lie) :
    detF (frPull D s θ hl e b hs hb d₁) (frOf D s iX e b hb) θ hl = 1 := by
  unfold detF
  apply detIn_one
  intro j
  have h1 : ((frPull D s θ hl e b hs hb d₁).e j).1 = (pull_ex θ hl e b hs hb d₁).choose j :=
    frOf_e (s := s) iY d₁ _ (pull_ex θ hl e b hs hb d₁).choose_spec.2 j
  have h2 : ((frOf D s iX e b hb).e j).1 = b j := frOf_e (s := s) iX e b hb j
  rw [h1, h2]
  exact tan_iso_d θ (pull_ex θ hl e b hs hb d₁).choose_spec.1
    (dOf_spec (frPull D s θ hl e b hs hb d₁) (frOf D s iX e b hb) θ) j

theorem frameRatio_eq_of_frameDet_eq_one (G G' : LieFr D s Y iY) (F F' : LieFr D s X iX) {θ : Hom Y X}
    (hl : IsOrderLinearHom iY iX θ) (h : detF G F θ hl = 1) (h' : detF G' F' θ hl = 1) : frR G G' = frR F F' := by
  have a1 := frameDet_comp G G' F' (orderLinear_id₂ iY) hl
  have a2 := frameDet_comp G F F' hl (orderLinear_id₂ iX)
  rw [frameDet_congr G F' (Hom.comp_id θ) _ hl, h'] at a1
  rw [frameDet_congr G F' (Hom.id_comp θ) _ hl, h] at a2
  unfold frR
  rw [← one_mul (detF G G' _ _), ← a1, a2, mul_one]

variable {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} {S : Sh i s₀} {ω : Coc S.X}

def frLift (ob : ModuliObjectBaseChange) (hs : IsUnit (s₀ D.dis)) (om : HodgeBundleData S ω) (a : ω.I) (x : Sp Ω ⟶ S.X) (h : ⊤ ≤ x ⁻¹ᵁ ω.U a)
    (s : R →+* Ω) (v : NaiveModuliObject₂ i Ω) (hv : x ≫ S.c = S.pt s v) (e : v.X.Lie) {iY : D.O →+* End Y} (θ : Hom Y v.X)
    [IsIso (Hom.m θ)] (hl : IsOrderLinearHom iY v.ι θ) (d₁ : Y.Lie) : LieFr D (s.comp s₀) Y iY :=
  frPull D (s.comp s₀) θ hl e _ (hs.map s) (frAt_fr ob hs om a x h s v hv e) d₁

theorem frameRatio_liftedFrame_eq_cocycle (ob : ModuliObjectBaseChange) (hs : IsUnit (s₀ D.dis)) (om : HodgeBundleData S ω) (a a₁ : ω.I) (x : Sp Ω ⟶ S.X)
    (h : ⊤ ≤ x ⁻¹ᵁ ω.U a) (h₁ : ⊤ ≤ x ⁻¹ᵁ ω.U a₁) (h₂ : ⊤ ≤ x ⁻¹ᵁ (ω.U a ⊓ ω.U a₁)) (s : R →+* Ω)
    (v : NaiveModuliObject₂ i Ω) (hv : x ≫ S.c = S.pt s v) (e : v.X.Lie) {iY : D.O →+* End Y} (θ : Hom Y v.X)
    [IsIso (Hom.m θ)] (hl : IsOrderLinearHom iY v.ι θ) (d₁ : Y.Lie) :
    frR (frLift ob hs om a x h s v hv e θ hl d₁) (frLift ob hs om a₁ x h₁ s v hv e θ hl d₁) =
      evalAt x _ h₂ (ω.c a a₁ : Γ(S.X, ω.U a ⊓ ω.U a₁)) := by
  exact (frameRatio_eq_of_frameDet_eq_one _ _ (frAt ob hs om a x h s v hv e) (frAt ob hs om a₁ x h₁ s v hv e) hl
    (frameDet_pullbackFrame_eq_one θ hl e _ (hs.map s) _ d₁) (frameDet_pullbackFrame_eq_one θ hl e _ (hs.map s) _ d₁)).trans
    (frameRatio_chartFrame_eq_cocycle ob hs om a a₁ x h h₁ h₂ s v hv e)
end FrameDeterminantsIsogenyFactors
end IwahoriLevelModel₂
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂.FrameDeterminantsIsogenyFactors
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.Cl UnitaryShimuraModels.Lvc

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} {i : Lev D}

theorem relBy_mid [IsAlgClosed Ω] [CharZero Ω] (rc : RelCalc) {p p' : InfiniteLevelPoint₂ D s} {a : D.G} (ha : a ∈ i.K)
    (h : Rel a p p') : ∃ α, Mid i p p' α ∧ RelBy a p p' α 1 := by
  obtain ⟨μ, hμ⟩ := exists_twist p ha.1
  obtain ⟨m, c, c', φ, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨θ, ⟨hθ, l, q⟩, e⟩ := (rc k D Ω s).2.2.2.1 { p with μ := μ } p'
    ⟨m, c, c', φ, h1, h2, h3, h4, h5, fun y => by rw [one_smul]; exact (congrArg (Hom.app φ _) (hμ y)).trans (h6 y)⟩
  have fix : ∀ y, a • y - y ∈ D.Λ → Hom.app θ _ (p.μ.η y) = p'.μ.η y := fun y hy =>
    (congrArg (Hom.app θ _) ((hμ y).trans (eta_eq p.μ hy)).symm).trans (e y)
  refine ⟨θ, ⟨hθ, l, ?_, fun j => fix _ (ha.2.1 j), fun j => fix _ (ha.2.2 j)⟩, one_pos, l, fun y => ?_⟩
  · rw [map_nsmul]
    exact congrArg (i.t • ·) ((lIso_pb_iff_pbc_cl_eq p'.inv p.inv).1 q)
  · rw [one_smul]
    exact (congrArg (Hom.app θ _) (hμ y).symm).trans (e y)

theorem transported_levelIso_orderLinear {p p' : InfiniteLevelPoint₂ D s} {u u' : NaiveModuliObject₂ i Ω} {θ : Hom p.X u.X} {θ' : Hom p'.X u'.X} {ψ : Hom u.X p.X}
    {α : Hom p.X p'.X} [IsIso (Hom.m θ)]
    (h : IsIso (Hom.m θ) ∧ IsOrderLinearHom p.i u.ι θ ∧ LocallyIsomorphicOnBase p.X (pb (Hom.m θ) u.u.pol) (tp p.L i.t) ∧
      (∀ j, (p.μ.η ((i.n : ℚ)⁻¹ • D.e j)).1 ≫ Hom.m θ = spm (algebraMap Ω Ω) ≫ (u.u.P j).1) ∧
      ∀ r, (p.μ.η (i.x r)).1 ≫ Hom.m θ = spm (algebraMap Ω Ω) ≫ (u.Q r).1)
    (h' : IsIso (Hom.m θ') ∧ IsOrderLinearHom p'.i u'.ι θ' ∧ LocallyIsomorphicOnBase p'.X (pb (Hom.m θ') u'.u.pol) (tp p'.L i.t) ∧
      (∀ j, (p'.μ.η ((i.n : ℚ)⁻¹ • D.e j)).1 ≫ Hom.m θ' = spm (algebraMap Ω Ω) ≫ (u'.u.P j).1) ∧
      ∀ r, (p'.μ.η (i.x r)).1 ≫ Hom.m θ' = spm (algebraMap Ω Ω) ≫ (u'.Q r).1)
    (hψ : Hom.m ψ = inv (Hom.m θ)) (hm : Mid i p p' α) :
    IsIso (Hom.m (Hom.comp θ' (Hom.comp α ψ))) ∧ IsOrderLinearHom u.ι u'.ι (Hom.comp θ' (Hom.comp α ψ)) ∧
      _root_.UnitaryShimuraModels.Md.NaiveObjectLocalBaseChange (RingHom.id Ω) u' u (Hom.m (Hom.comp θ' (Hom.comp α ψ))) := by
  obtain ⟨hθ, hl, hp, h1, h2⟩ := h
  obtain ⟨hθ', hl', hp', h1', h2'⟩ := h'
  have hL : Inv u.u.pol := u.u.pol_isInvertible
  have hL' : Inv u'.u.pol := u'.u.pol_isInvertible
  replace hp := ((lIso_pb_iff_pbc_cl_eq hL (invertible_tensorPower p.inv _)).1 hp).trans (cl_tensorPower p.inv _ _)
  replace hp' := ((lIso_pb_iff_pbc_cl_eq hL' (invertible_tensorPower p'.inv _)).1 hp').trans (cl_tensorPower p'.inv _ _)
  rw [isOrderLinearHom_iff] at hl hl'
  simp only [RosatiCalculusLemmas.specMap_algebraMap_eq_id₂, Category.id_comp] at h1 h2 h1' h2'
  obtain ⟨hα, l, q, a1, a2⟩ := hm
  rw [isOrderLinearHom_iff] at l
  have e : Hom.m θ ≫ Hom.m (Hom.comp θ' (Hom.comp α ψ)) = Hom.m α ≫ Hom.m θ' := by simp [hψ]
  have hI : IsIso (Hom.m (Hom.comp θ' (Hom.comp α ψ))) := by simp only [Hom.comp_m, hψ]; infer_instance
  have hO : IsOrderLinearHom u.ι u'.ι (Hom.comp θ' (Hom.comp α ψ)) := isOrderLinearHom_iff.2 fun b => by
    rw [← cancel_epi (Hom.m θ), ← reassoc_of% hl, e, reassoc_of% e, reassoc_of% l, hl']
  have hLi : LocallyIsomorphicOnBase u.X (pb (Hom.m (Hom.comp θ' (Hom.comp α ψ))) u'.u.pol) u.u.pol := (lIso_pb_iff_pbc_cl_eq hL' hL).2 (by
    rw [Hom.comp_m, Hom.comp_m, ← picPullback_comp, ← picPullback_comp, hp', q, ← hp, picPullback_comp, hψ, IsIso.inv_hom_id, picPullback_id])
  have hP : ∀ j, (u.u.P j).1 ≫ Hom.m (Hom.comp θ' (Hom.comp α ψ)) = (u'.u.P j).1 := fun j => by
    rw [← h1, ← h1']
    refine (Category.assoc _ (Hom.m θ) _).trans ?_
    rw [e, ← a1, Hom.app_val, Category.assoc]
  have hQ : ∀ r, (u.Q r).1 ≫ Hom.m (Hom.comp θ' (Hom.comp α ψ)) = (u'.Q r).1 := fun r => by
    rw [← h2, ← h2', Category.assoc, e, ← a2, Hom.app_val, Category.assoc]
  refine ⟨hI, hO, ⟨_root_.UnitaryShimuraModels.Md.isBaseChange_id_iff.2 ⟨hI, Hom.over _, (Hom.comp θ' (Hom.comp α ψ)).2⟩,
      (locIso_iff u.u.f (invertible_pullback _ u'.u.pol_isInvertible) u.u.pol_isInvertible).1 hLi,
      fun j => by rw [specMap_id₁₀, Category.id_comp]; exact hP j⟩, fun b => congrArg Hom.m (hO b),
      fun j => by rw [specMap_id₁₀, Category.id_comp]; exact hQ j⟩
end IwahoriModel.IwahoriLevelModel₂.FrameDeterminantsIsogenyFactors
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂.FrameDeterminantsIsogenyFactors
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.Om NumberField CategoryTheory AlgebraicGeometry

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R}
  {S : Sh i s₀} {ω : Coc S.X} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

theorem frameDet_chartFrame_eq_one (ob : ModuliObjectBaseChange) (hs : IsUnit (s₀ D.dis)) (om : HodgeBundleData S ω) (a : ω.I) (x : Sp Ω ⟶ S.X)
    (h : ⊤ ≤ x ⁻¹ᵁ ω.U a) (s : R →+* Ω) (v v' : NaiveModuliObject₂ i Ω) (hv : x ≫ S.c = S.pt s v)
    (hv' : x ≫ S.c = S.pt s v') (e : v.X.Lie) (e' : v'.X.Lie) (A : Hom v'.X v.X) [IsIso (Hom.m A)]
    (hA : Md.NaiveObjectLocalBaseChange (RingHom.id Ω) v v' (Hom.m A)) (hl : IsOrderLinearHom v'.ι v.ι A) :
    detF (frAt ob hs om a x h s v' hv' e') (frAt ob hs om a x h s v hv e) A hl = 1 := by
  have hI := (isFr_at ob om a x h s v hv e).choose_spec.choose_spec
  have hI' := (isFr_at ob om a x h s v' hv' e').choose_spec.choose_spec
  obtain ⟨b₂, hB⟩ := fr_iso hI hA e'
  have hx := ev_spec x (ω.aff a) h
  have h2 : ⊤ ≤ x ⁻¹ᵁ (ω.U a ⊓ ω.U a) := by rw [inf_idem]; exact h
  obtain ⟨m, hm, hdet⟩ := om.chg a a Ω (ev x _ h) (ev x _ h) v' e' _ _ _ b₂ (by rw [hx]; exact h2)
    (baseChange_of_localBaseChange hI'.1) (baseChange_of_localBaseChange hB.1) rfl hI'.2 hB.2
  have hcc : evalAt x _ h2 (ω.c a a : Γ(S.X, ω.U a ⊓ ω.U a)) = 1 := by
    rw [← frameRatio_chartFrame_eq_cocycle ob hs om a a x h h h2 s v' hv' e', frameRatio_self]
  have hf₂ : Om.Fr b₂ ((Adm.LieDifferentialRingHom e' lieD_holds).comp v'.ι (D.a : D.O)) ((s.comp s₀) (D.τ D.a)) := by
    have := fr_of hs (chartOfHodgeBundleData om a) hB (Adm.isD_Dv e' lieD_holds (v'.ι D.a))
    rw [str_ev (chartOfHodgeBundleData om a) (by rw [hx, ← Category.assoc, hv', S.pt_over])] at this
    exact this
  have t : IsTangentBaseChange (RingHom.id Ω) e e' (Hom.m A) _ b₂ :=
    tan_cancel hI.1.b.bc hA.b.bc hI.2 (by rw [RingHom.id_comp]; exact hB.2)
  set F₂ := frOf D (s.comp s₀) v'.ι e' b₂ hf₂
  have d1 : detF F₂ (frAt ob hs om a x h s v hv e) A hl = 1 := by
    unfold detF
    apply detIn_one
    intro j
    have h1 : (F₂.e j).1 = b₂ j := frOf_e (s := s.comp s₀) v'.ι e' b₂ hf₂ j
    rw [h1]
    unfold frAt
    rw [frOf_e]
    exact tan_iso_d A t (dOf_spec F₂ (frOf D (s.comp s₀) v.ι e (isFr_at ob om a x h s v hv e).choose_spec.choose
      (frAt_fr ob hs om a x h s v hv e)) A) j
  have d2 : frR (frAt ob hs om a x h s v' hv' e') F₂ = 1 := by
    unfold frAt
    rw [frameRatio_eigenFrame_eq_det _ _ _ _ _ _ m hm, hdet]
    exact (evalAt_congr hx _ _ _).trans hcc
  have c1 := frameDet_comp (frAt ob hs om a x h s v' hv' e') F₂ (frAt ob hs om a x h s v hv e) (orderLinear_id₂ v'.ι) hl
  rw [frameDet_congr _ _ (Hom.comp_id A) _ hl, d1, one_mul] at c1
  unfold frR at d2
  rw [c1, d2]
end IwahoriModel.IwahoriLevelModel₂.FrameDeterminantsIsogenyFactors
end
end
