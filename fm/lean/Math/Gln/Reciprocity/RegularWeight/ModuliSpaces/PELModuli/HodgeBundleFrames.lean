import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HodgeBundleFrames
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HodgeBundleCharts
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HasseInvariant
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.UnramifiedAlgebraPoints
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.Defs
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HomomorphismBaseChange
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ObjectDescent
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ModuliExistence
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.Statement
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.PrimeOrderDichotomy
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.PairingsIsogenyAdjoints
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open scoped TensorProduct
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS lieD_holds IsTangentBaseChange)
open AbS
namespace Om
open _root_.UnitaryShimuraModels.Om
export _root_.UnitaryShimuraModels.Om (Fr tangentBaseChange_iff_forall tan_cancel tan_e tan_lin tan_uniq)
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D}
  {B B' T T' T'' : Type} [CommRing B] [CommRing B'] [CommRing T] [CommRing T'] [CommRing T'']
theorem baseChange_upToIso_of_baseChange {φ : T →+* T'} {u : NaiveModuliObject i T} {u' : NaiveModuliObject i T'} {g : u'.X.A ⟶ u.X.A} (h : u.IsNaiveObjectBaseChange φ u' g) :
    Md.NaiveObjectBaseChange φ u u' g :=
  ⟨⟨h.1, Md.PolarisedLocalBaseChange.picClass_sub_mem_of_pullback_iso h.2.2.1, h.2.2.2.1⟩, h.2.1, h.2.2.2.2⟩
theorem baseChange_upToIso_cancel {φ : T →+* T'} {ψ : T' →+* T''} {χ : T →+* T''} {u : NaiveModuliObject i T} {u' : NaiveModuliObject i T'} {u'' : NaiveModuliObject i T''}
    {a : u'.X.A ⟶ u.X.A} {c : u''.X.A ⟶ u.X.A} (h : Md.NaiveObjectBaseChange φ u u' a) (h' : Md.NaiveObjectBaseChange χ u u'' c) (e : ψ.comp φ = χ) :
    ∃ b, b ≫ a = c ∧ Md.NaiveObjectBaseChange ψ u' u'' b := by
  subst e
  obtain ⟨b, hb, hB⟩ := h.b.cancel h'.b rfl
  refine ⟨b, hb, hB, fun r => ?_, fun j => ?_⟩
  · apply h.b.bc.pb.hom_ext
    · rw [Category.assoc, hb, h'.ι, Category.assoc, h.ι, ← Category.assoc, hb]
    · have w := hB.bc.pb.w
      have o1 : Md.em (u'.ι r) ≫ u'.X.f = u'.X.f := Hom.over _
      have o2 : Md.em (u''.ι r) ≫ u''.X.f = u''.X.f := Hom.over _
      rw [Category.assoc, w, ← Category.assoc, o2, Category.assoc, o1, w]
  · apply h.b.bc.pb.hom_ext
    · rw [Category.assoc, hb, h'.Q, Category.assoc, h.Q, Cl.specMap_comp_eq₁₃, Category.assoc]
    · have w := hB.bc.pb.w
      rw [Category.assoc, w, ← Category.assoc, (u''.Q j).2, Category.assoc, (u'.Q j).2]; simp
section
variable {g : ℕ} {X : AbS T g} {X₁ : AbS T' g} {X₂ : AbS T'' g}
end
theorem frame_of_tangent_baseChange {ψ : T →+* T'} {X : AbS T D.g} {X₁ : AbS T' D.g} {gA : X₁.A ⟶ X.A} (hb : IsBC ψ X X₁ gA)
    {d : X.Lie} {d₁ : X₁.Lie} {N : ℕ} {f : Fin N → d.V} {f₁ : Fin N → d₁.V} (hf : Fr f (0 : Module.End T d.V) 0)
    (ht : IsTangentBaseChange ψ d d₁ gA f f₁) : Fr f₁ (0 : Module.End T' d₁.V) 0 := by
  let _ := ψ.toAlgebra
  obtain ⟨e, h1, he⟩ := tan_e hb d d₁
  have h3 := Fr.bc e (0 : Module.End T d.V) 0 1 (by rw [zero_sub]; exact isUnit_one.neg) (by simp) hf
  rw [map_zero, map_zero] at h3
  have hf₁ : f₁ = fun j => e (1 ⊗ₜ f j) := funext fun j => tan_uniq hb (tangentBaseChange_iff_forall.1 ht j) (h1 _)
  rw [hf₁]; exact h3
structure LieVectorFamily (i : Lev D) (B : Type) [CommRing B] : Type 1 where
  u : NaiveModuliObject i B
  d : u.X.Lie
  f : Fin D.g → d.V
def IsFr (C : LieVectorFamily i B) (φ : B →+* T) (v : NaiveModuliObject i T) (e : v.X.Lie) (g : v.X.A ⟶ C.u.X.A) (b : Fin D.g → e.V) : Prop :=
  Md.NaiveObjectBaseChange φ C.u v g ∧ IsTangentBaseChange φ C.d e g C.f b
theorem pair {C : LieVectorFamily i B} {C' : LieVectorFamily i B'} {φ : B →+* T} {φ' : B' →+* T} {v : NaiveModuliObject i T} {e : v.X.Lie}
    {g : v.X.A ⟶ C.u.X.A} {g' : v.X.A ⟶ C'.u.X.A} {b b' : Fin D.g → e.V} (h : IsFr C φ v e g b)
    (h' : IsFr C' φ' v e g' b') (m : Fin D.g → Fin D.g → T) (hm : ∀ j, b j = ∑ l, m j l • b' l) {ψ : T →+* T'}
    {v₂ : NaiveModuliObject i T'} {e₂ : v₂.X.Lie} {g₂ : v₂.X.A ⟶ C.u.X.A} {g₂' : v₂.X.A ⟶ C'.u.X.A} {b₂ b₂' : Fin D.g → e₂.V}
    (h₂ : IsFr C (ψ.comp φ) v₂ e₂ g₂ b₂) (h₂' : IsFr C' (ψ.comp φ') v₂ e₂ g₂' b₂') (hn : IsUnit (i.n : T')) :
    ∀ j, b₂ j = ∑ l, ψ (m j l) • b₂' l := by
  obtain ⟨G, hG, nG⟩ := baseChange_upToIso_cancel h.1 h₂.1 rfl
  obtain ⟨G', hG', nG'⟩ := baseChange_upToIso_cancel h'.1 h₂'.1 rfl
  obtain rfl : G = G' := nG.b.uniq i.hn hn nG'.b
  have t1 : IsTangentBaseChange ψ e e₂ G b b₂ := tan_cancel h.1.b.bc nG.b.bc h.2 (by rw [hG]; exact h₂.2)
  have t2 : IsTangentBaseChange ψ e e₂ G b' b₂' := tan_cancel h'.1.b.bc nG.b.bc h'.2 (by rw [hG']; exact h₂'.2)
  exact tan_lin nG.b.bc t1 t2 m hm
end Om
end SG

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open NumberField
open scoped TensorProduct
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS lieD_holds lieEx_holds evalAt spm)
open AbS
namespace Om
open _root_.UnitaryShimuraModels.Om
export _root_.UnitaryShimuraModels.Om (Fr ev ev_spec fr_mat res res_spec ring_ext tan_comp tan_ex)
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D}
  {B B' T T' : Type} [CommRing B] [CommRing B'] [CommRing T] [CommRing T'] {R : Type} [CommRing R]
theorem fr_ex (ob : ObjectBaseChange₂) (C : LieVectorFamily i B) (φ : B →+* T) :
    ∃ (v : NaiveModuliObject i T) (e : v.X.Lie) (g : v.X.A ⟶ C.u.X.A) (b : Fin D.g → e.V), IsFr C φ v e g b ∧ C.u.IsNaiveObjectBaseChange φ v g := by
  obtain ⟨v, g, hv⟩ := (ob k D B T φ).1 i C.u
  obtain ⟨⟨e⟩, -⟩ := lieEx_holds T D.g v.X
  obtain ⟨b, hb⟩ := tan_ex hv.1 C.d e C.f
  exact ⟨v, e, g, b, ⟨baseChange_upToIso_of_baseChange hv, hb⟩, hv⟩
theorem fr_iso {C : LieVectorFamily i B} {φ : B →+* T} {v v₂ : NaiveModuliObject i T} {e : v.X.Lie} {g : v.X.A ⟶ C.u.X.A} {b : Fin D.g → e.V}
    (h : IsFr C φ v e g b) {θ : v₂.X.A ⟶ v.X.A} (hθ : Md.NaiveObjectBaseChange (RingHom.id T) v v₂ θ) (e₂ : v₂.X.Lie) :
    ∃ b₂, IsFr C φ v₂ e₂ (θ ≫ g) b₂ := by
  obtain ⟨b₂, hb⟩ := tan_ex hθ.b.bc e e₂ b
  have := tan_comp h.2 hb
  rw [RingHom.id_comp] at this
  exact ⟨b₂, h.1.comp hθ (RingHom.id_comp _), this⟩
theorem moduliPoint_baseChange_upToIso (ob : ObjectBaseChange₂) (M : Mod i R) (s : R →+* B) {φ : B →+* T} {u : NaiveModuliObject i B} {v : NaiveModuliObject i T}
    {g : v.X.A ⟶ u.X.A} (h : Md.NaiveObjectBaseChange φ u v g) : M.pt (φ.comp s) v = spm φ ≫ M.pt s u := by
  obtain ⟨v₀, g₀, h₀⟩ := (ob k D B T φ).1 i u
  obtain ⟨G, -, hG⟩ := baseChange_upToIso_cancel h (baseChange_upToIso_of_baseChange h₀) (RingHom.id_comp _)
  rw [← M.pt_bc s φ u v₀ g₀ h₀]
  exact ((M.pt_iff _ _ _).2 (Md.NaiveObjectBaseChange.iso_iff.2 ⟨G, hG⟩)).symm
variable {s₀ : 𝓞 k →+* R} {S : Sh i s₀}
structure LieFrameChart (S : Sh i s₀) {U : S.X.Opens} (hU : IsAffineOpen U) : Type 1 where
  str : R →+* Γ(S.X, U)
  hs : hU.fromSpec ≫ S.f = spm str
  C : LieVectorFamily i Γ(S.X, U)
  hu : hU.fromSpec ≫ S.c = S.pt str C.u
  fr : Fr C.f (0 : Module.End Γ(S.X, U) C.d.V) 0
variable {U U' : S.X.Opens} {hU : IsAffineOpen U} {hU' : IsAffineOpen U'}
theorem lieFrameChart_structureMap_eq (K : LieFrameChart S hU) (K' : LieFrameChart S hU') {φ : Γ(S.X, U) →+* T} {φ' : Γ(S.X, U') →+* T}
    (hx : spm φ ≫ hU.fromSpec = spm φ' ≫ hU'.fromSpec) : φ.comp K.str = φ'.comp K'.str := by
  apply SpecialisationMapLemmas.eq_of_specMap_eq₃
  have : spm φ ≫ hU.fromSpec ≫ S.f = spm φ' ≫ hU'.fromSpec ≫ S.f := by rw [← Category.assoc, hx, Category.assoc]
  rw [SpecialisationMapLemmas.specMap_comp₂₄, SpecialisationMapLemmas.specMap_comp₂₄, ← K.hs, ← K'.hs]; exact this
theorem two_charts (ob : ObjectBaseChange₂) (K : LieFrameChart S hU) (K' : LieFrameChart S hU') {φ : Γ(S.X, U) →+* T} {φ' : Γ(S.X, U') →+* T}
    (hx : spm φ ≫ hU.fromSpec = spm φ' ≫ hU'.fromSpec) {v : NaiveModuliObject i T} {e : v.X.Lie} {g : v.X.A ⟶ K.C.u.X.A}
    {b : Fin D.g → e.V} (h : IsFr K.C φ v e g b) : ∃ g' b', IsFr K'.C φ' v e g' b' := by
  obtain ⟨v', e', g'', b'', h', -⟩ := fr_ex ob K'.C φ'
  have p1 := moduliPoint_baseChange_upToIso ob S.toMod K.str h.1
  have p2 := moduliPoint_baseChange_upToIso ob S.toMod K'.str h'.1
  rw [← K.hu, ← Category.assoc, hx, Category.assoc, K'.hu, ← p2, ← lieFrameChart_structureMap_eq K K' hx] at p1
  obtain ⟨θ, hθ⟩ := Md.NaiveObjectBaseChange.iso_iff.1 ((S.pt_iff _ _ _).1 p1)
  obtain ⟨b', hb⟩ := fr_iso h' hθ e
  exact ⟨_, b', hb⟩
theorem fr_of (hs : IsUnit ((s₀ D.dis))) (K : LieFrameChart S hU) {φ : Γ(S.X, U) →+* T} {v : NaiveModuliObject i T} {e : v.X.Lie}
    {g : v.X.A ⟶ K.C.u.X.A} {b : Fin D.g → e.V} (h : IsFr K.C φ v e g b) : Fr b (0 : Module.End T e.V) 0 :=
  frame_of_tangent_baseChange h.1.b.bc K.fr h.2
def Chg (K : LieFrameChart S hU) (K' : LieFrameChart S hU') (c : Γ(S.X, U ⊓ U')) : Prop :=
  ∀ (T : Type) [CommRing T] (φ : Γ(S.X, U) →+* T) (φ' : Γ(S.X, U') →+* T) (v : NaiveModuliObject i T) (e : v.X.Lie)
    (g : v.X.A ⟶ K.C.u.X.A) (g' : v.X.A ⟶ K'.C.u.X.A) (b b' : Fin D.g → e.V)
    (h : ⊤ ≤ (spm φ ≫ hU.fromSpec) ⁻¹ᵁ (U ⊓ U')), IsFr K.C φ v e g b → IsFr K'.C φ' v e g' b' →
    spm φ ≫ hU.fromSpec = spm φ' ≫ hU'.fromSpec →
    ∃ m : Matrix (Fin D.g) (Fin D.g) T, (∀ j, b j = ∑ l, m j l • b' l) ∧ m.det = evalAt _ _ h c
theorem mat_of (hs : IsUnit (s₀ D.dis)) (K : LieFrameChart S hU) (K' : LieFrameChart S hU') {φ : Γ(S.X, U) →+* T} {φ' : Γ(S.X, U') →+* T}
    (hx : spm φ ≫ hU.fromSpec = spm φ' ≫ hU'.fromSpec) {v : NaiveModuliObject i T} {e : v.X.Lie} {g : v.X.A ⟶ K.C.u.X.A}
    {g' : v.X.A ⟶ K'.C.u.X.A} {b b' : Fin D.g → e.V} (h : IsFr K.C φ v e g b) (h' : IsFr K'.C φ' v e g' b') :
    ∃ (De : Module.End T e.V) (c : T), Fr b De c ∧ Fr b' De c :=
  ⟨0, 0, fr_of hs K h, fr_of hs K' h'⟩
theorem chg_ex (ob : ObjectBaseChange₂) (hs : IsUnit (s₀ D.dis)) (hn : IsUnit (i.n : R)) (hW : IsAffineOpen (U ⊓ U'))
    (K : LieFrameChart S hU) (K' : LieFrameChart S hU') : ∃ c : Γ(S.X, U ⊓ U')ˣ, Chg K K' c := by
  let r₁ : Γ(S.X, U) →+* Γ(S.X, U ⊓ U') := res inf_le_left
  let r₂ : Γ(S.X, U') →+* Γ(S.X, U ⊓ U') := res inf_le_right
  have s₁ : spm r₁ ≫ hU.fromSpec = hW.fromSpec := res_spec hU hW _
  have s₂ : spm r₂ ≫ hU'.fromSpec = hW.fromSpec := res_spec hU' hW _
  obtain ⟨v, e, g, b, h, -⟩ := fr_ex ob K.C r₁
  obtain ⟨g', b', h'⟩ := two_charts ob K K' (s₁.trans s₂.symm) h
  obtain ⟨De, c, f1, f2⟩ := mat_of hs K K' (s₁.trans s₂.symm) h h'
  obtain ⟨m, m', hm, hm', hmm⟩ := fr_mat f1 f2
  have hd : m.det * m'.det = 1 := by rw [← Matrix.det_mul, hmm, Matrix.det_one]
  refine ⟨⟨m.det, m'.det, hd, by rw [mul_comm]; exact hd⟩, ?_⟩
  intro T _ φ φ' v₂ e₂ g₂ g₂' b₂ b₂' hh h₂ h₂' hx
  let ψ := ev _ _ hh
  have hψ : spm ψ ≫ hW.fromSpec = spm φ ≫ hU.fromSpec := ev_spec _ hW hh
  have t1 : ψ.comp r₁ = φ := ring_ext hU (by
    rw [SpecialisationMapLemmas.specMap_comp₂₄, Category.assoc, s₁]; exact hψ)
  have t2 : ψ.comp r₂ = φ' := ring_ext hU' (by
    rw [SpecialisationMapLemmas.specMap_comp₂₄, Category.assoc, s₂, ← hx]; exact hψ)
  have hn' : IsUnit (i.n : T) := by
    have := hn.map (φ.comp K.str)
    simpa using this
  have h₃ : IsFr K.C (ψ.comp r₁) v₂ e₂ g₂ b₂ := by rw [t1]; exact h₂
  have h₃' : IsFr K'.C (ψ.comp r₂) v₂ e₂ g₂' b₂' := by rw [t2]; exact h₂'
  refine ⟨ψ.mapMatrix m, fun j => ?_, ?_⟩
  · exact pair h h' (fun a b => m a b) hm h₃ h₃' hn' j
  · rw [← RingHom.map_det]; rfl
end Om
end SG

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open NumberField
open scoped TensorProduct
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS lieEx_holds Sp evalAt spm)
open AbS
namespace Om
open _root_.UnitaryShimuraModels.Om
export _root_.UnitaryShimuraModels.Om (Fr ev_of exists_basis_away ker_proj mat_eq res res_spec tan_e top_le_fromSpec)
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R}
theorem exists_lieFrameChart (sx : ShEx) (ob : ObjectBaseChange₂) [IsDedekindDomain R] (hi : Function.Injective s₀) (hok : i.Ok s₀) (S : Sh i s₀)
    (x : S.X) : ∃ (U : S.X.Opens) (hU : IsAffineOpen U), x ∈ U ∧ Nonempty (LieFrameChart S hU) := by
  obtain ⟨U₀, hU₀, hx, -⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : S.X.Opens) from trivial)
  let e₀ : Sp Γ(S.X, U₀) ⟶ Sp R := hU₀.fromSpec ≫ S.f
  let str₀ : R →+* Γ(S.X, U₀) := (Spec.preimage e₀).hom
  have hs₀ : hU₀.fromSpec ≫ S.f = spm str₀ := (Spec.map_preimage e₀).symm
  obtain ⟨u, hu⟩ := S.pt_surj str₀ (hU₀.fromSpec ≫ S.c) (by rw [Category.assoc]; exact hs₀)
  obtain ⟨⟨d⟩, hR⟩ := lieEx_holds Γ(S.X, U₀) D.g u.X
  have hu' : IsUnit ((0 : Γ(S.X, U₀)) - 1) := by rw [zero_sub]; exact isUnit_one.neg
  have hq : ((0 : Module.End Γ(S.X, U₀) d.V) - algebraMap Γ(S.X, U₀) (Module.End Γ(S.X, U₀) d.V) 0) *
      (0 - algebraMap Γ(S.X, U₀) (Module.End Γ(S.X, U₀) d.V) 1) = 0 := by simp
  obtain ⟨f1, f2⟩ := ker_proj (0 : Module.End Γ(S.X, U₀) d.V) _ _ hu' hq
  let 𝔭 := hU₀.primeIdealOf ⟨x, hx⟩
  have hr : Module.rankAtStalk (LinearMap.ker ((0 : Module.End Γ(S.X, U₀) d.V) -
      algebraMap Γ(S.X, U₀) (Module.End Γ(S.X, U₀) d.V) 0)) 𝔭 = D.g :=
    (congrFun (Module.rankAtStalk_eq_of_equiv (LinearEquiv.ofTop _ (by simp))) 𝔭).trans (hR d 𝔭)
  obtain ⟨r, hr𝔭, hB⟩ := exists_basis_away D.g 𝔭 hr
  have hU := hU₀.basicOpen r
  have hxU : x ∈ S.X.basicOpen r := by
    have h1 : 𝔭 ∈ hU₀.fromSpec ⁻¹ᵁ S.X.basicOpen r := by
      rw [hU₀.fromSpec_preimage_basicOpen]; exact hr𝔭
    have h2 : hU₀.fromSpec 𝔭 = x := hU₀.fromSpec_primeIdealOf ⟨x, hx⟩
    rw [← h2]; exact h1
  haveI := hU₀.isLocalization_basicOpen r
  obtain ⟨bas⟩ := hB Γ(S.X, S.X.basicOpen r)
  let al := algebraMap Γ(S.X, U₀) Γ(S.X, S.X.basicOpen r)
  obtain ⟨u₁, g, h₁⟩ := (ob k D Γ(S.X, U₀) Γ(S.X, S.X.basicOpen r) al).1 i u
  obtain ⟨⟨d₁⟩, -⟩ := lieEx_holds Γ(S.X, S.X.basicOpen r) D.g u₁.X
  obtain ⟨e, -, he⟩ := tan_e h₁.1 d d₁
  obtain ⟨f₁, hf⟩ := Fr.of_basis e (0 : Module.End Γ(S.X, U₀) d.V) _ _ hu' hq bas
  rw [map_zero, map_zero] at hf
  have hal : spm al ≫ hU₀.fromSpec = hU.fromSpec := res_spec hU₀ hU (S.X.basicOpen_le r)
  refine ⟨_, hU, hxU, ⟨LieFrameChart.mk (al.comp str₀) ?_ ⟨u₁, d₁, f₁⟩ ?_ hf⟩⟩
  · rw [SpecialisationMapLemmas.specMap_comp₂₄, ← hs₀, ← hal, Category.assoc]
  · show _ = S.pt (al.comp str₀) u₁
    rw [S.pt_bc str₀ al u u₁ g h₁, hu, ← hal, Category.assoc]
variable {S : Sh i s₀} {U₁ U₂ U₃ : S.X.Opens} {h₁ : IsAffineOpen U₁} {h₂ : IsAffineOpen U₂} {h₃ : IsAffineOpen U₃}
theorem transition_cocycle_on_triple_inter (ob : ObjectBaseChange₂) (hs : IsUnit (s₀ D.dis)) (h12 : IsAffineOpen (U₁ ⊓ U₂)) (h23 : IsAffineOpen (U₂ ⊓ U₃))
    (h13 : IsAffineOpen (U₁ ⊓ U₃)) (hW : IsAffineOpen ((U₁ ⊓ U₂) ⊓ U₃)) (K₁ : LieFrameChart S h₁) (K₂ : LieFrameChart S h₂) (K₃ : LieFrameChart S h₃)
    {c12 : Γ(S.X, U₁ ⊓ U₂)} {c23 : Γ(S.X, U₂ ⊓ U₃)} {c13 : Γ(S.X, U₁ ⊓ U₃)} (g12 : Chg K₁ K₂ c12)
    (g23 : Chg K₂ K₃ c23) (g13 : Chg K₁ K₃ c13) :
    S.X.presheaf.map (homOfLE (inf_le_left : (U₁ ⊓ U₂) ⊓ U₃ ≤ _)).op c12 *
      S.X.presheaf.map (homOfLE (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
        (U₁ ⊓ U₂) ⊓ U₃ ≤ U₂ ⊓ U₃)).op c23 =
    S.X.presheaf.map (homOfLE (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
        (U₁ ⊓ U₂) ⊓ U₃ ≤ U₁ ⊓ U₃)).op c13 := by
  have l1 : (U₁ ⊓ U₂) ⊓ U₃ ≤ U₁ := inf_le_left.trans inf_le_left
  have l2 : (U₁ ⊓ U₂) ⊓ U₃ ≤ U₂ := inf_le_left.trans inf_le_right
  have l3 : (U₁ ⊓ U₂) ⊓ U₃ ≤ U₃ := inf_le_right
  have s1 : spm (res l1) ≫ h₁.fromSpec = hW.fromSpec := res_spec h₁ hW _
  have s2 : spm (res l2) ≫ h₂.fromSpec = hW.fromSpec := res_spec h₂ hW _
  have s3 : spm (res l3) ≫ h₃.fromSpec = hW.fromSpec := res_spec h₃ hW _
  obtain ⟨v, e, g, b, f1, -⟩ := fr_ex ob K₁.C (res l1)
  obtain ⟨g', b', f2⟩ := two_charts ob K₁ K₂ (s1.trans s2.symm) f1
  obtain ⟨g'', b'', f3⟩ := two_charts ob K₁ K₃ (s1.trans s3.symm) f1
  have t12 : ⊤ ≤ (spm (res l1) ≫ h₁.fromSpec) ⁻¹ᵁ (U₁ ⊓ U₂) := by
    rw [s1]; exact top_le_fromSpec hW inf_le_left
  have t13 : ⊤ ≤ (spm (res l1) ≫ h₁.fromSpec) ⁻¹ᵁ (U₁ ⊓ U₃) := by
    rw [s1]; exact top_le_fromSpec hW (le_inf l1 l3)
  have t23 : ⊤ ≤ (spm (res l2) ≫ h₂.fromSpec) ⁻¹ᵁ (U₂ ⊓ U₃) := by
    rw [s2]; exact top_le_fromSpec hW (le_inf l2 l3)
  obtain ⟨m12, a12, d12⟩ := g12 _ _ _ v e g g' b b' t12 f1 f2 (s1.trans s2.symm)
  obtain ⟨m13, a13, d13⟩ := g13 _ _ _ v e g g'' b b'' t13 f1 f3 (s1.trans s3.symm)
  obtain ⟨m23, a23, d23⟩ := g23 _ _ _ v e g' g'' b' b'' t23 f2 f3 (s2.trans s3.symm)
  obtain ⟨De, c, -, q3⟩ := mat_of hs K₁ K₃ (s1.trans s3.symm) f1 f3
  have hm : m12 * m23 = m13 := mat_eq q3.1 fun j => by
    rw [← a13 j, a12 j]
    simp only [Matrix.mul_apply, Finset.sum_smul, a23, Finset.smul_sum, mul_smul]
    rw [Finset.sum_comm]
  have e12 : evalAt _ _ t12 c12 = S.X.presheaf.map (homOfLE (inf_le_left : (U₁ ⊓ U₂) ⊓ U₃ ≤ _)).op c12 :=
    congrArg (fun ρ : _ →+* _ => ρ c12) (ev_of h12 (res inf_le_left) t12 ((res_spec h12 hW _).trans s1.symm))
  have e13 : evalAt _ _ t13 c13 = S.X.presheaf.map (homOfLE (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
        (U₁ ⊓ U₂) ⊓ U₃ ≤ U₁ ⊓ U₃)).op c13 :=
    congrArg (fun ρ : _ →+* _ => ρ c13) (ev_of h13 (res _) t13 ((res_spec h13 hW _).trans s1.symm))
  have e23 : evalAt _ _ t23 c23 = S.X.presheaf.map (homOfLE (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
        (U₁ ⊓ U₂) ⊓ U₃ ≤ U₂ ⊓ U₃)).op c23 :=
    congrArg (fun ρ : _ →+* _ => ρ c23) (ev_of h23 (res _) t23 ((res_spec h23 hW _).trans s2.symm))
  rw [← e12, ← e13, ← e23, ← d12, ← d23, ← d13, ← hm, Matrix.det_mul]
end Om
end SG

end
end
end IwahoriModel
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS Coc sep_of)
open _root_.IwahoriModel.SG.Om
open _root_.UnitaryShimuraModels.Om hiding Ch Chg LieVectorFamily₂ IsFr exists_hodgeBundleChart chart_structureMap_comp_eq chg_ex transition_cocycle isEigenspaceFrame_baseChange fr_ex fr_iso fr_of mat_of moduli_localBaseChange_cancel moduli_localBaseChange_of_baseChange moduliPoint_comp_of_localBaseChange pair two_charts
open AbS
theorem sh_sep {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {R : Type} [CommRing R]
    {s₀ : 𝓞 k →+* R} (S : Sh i s₀) : IsSeparated S.f := by
  have : IsSeparated S.π := by
    obtain ⟨m, N, h, j, hf, hj, hq, e⟩ := S.qp
    rw [← e]; infer_instance
  haveI := S.cl
  show IsSeparated (S.c ≫ S.π)
  infer_instance
theorem hodgeBundleExists_of_objectBaseChange (sx : ShEx) (ob : ObjectBaseChange₂) : HodgeBundleExists := by
  intro k _ _ D i R _ _ s₀ S hi hok
  have := ShimuraModelExistence.of_qproj S.π S.qp
  haveI := S.cl
  haveI : QuasiCompact S.f := by show QuasiCompact (S.c ≫ S.π); infer_instance
  haveI : CompactSpace S.X := QuasiCompact.compactSpace_of_compactSpace S.f
  haveI := sh_sep S
  haveI : S.X.IsSeparated := sep_of S.f
  choose U hU hxU hCh using exists_lieFrameChart sx ob hi hok S
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set S.X)) (fun x => (U x).2)
    (fun x _ => Set.mem_iUnion.2 ⟨x, hxU x⟩)
  let K : ∀ a : t, LieFrameChart S (hU a.1) := fun a => (hCh a.1).some
  choose c hc using fun a a' : t => chg_ex ob hok.2.2 hok.1 ((hU a.1).inf (hU a'.1)) (K a) (K a')
  let ω : Coc S.X :=
    { I := t
      U := fun a => U a.1
      aff := fun a => hU a.1
      cov := by
        rw [eq_top_iff]
        intro x _
        obtain ⟨y, hy⟩ := Set.mem_iUnion.1 (ht (Set.mem_univ x))
        obtain ⟨hyt, hx⟩ := Set.mem_iUnion.1 hy
        exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨y, hyt⟩, hx⟩
      c := c
      coc := fun a b e => transition_cocycle_on_triple_inter ob hok.2.2 ((hU a.1).inf (hU b.1)) ((hU b.1).inf (hU e.1)) ((hU a.1).inf (hU e.1))
        (((hU a.1).inf (hU b.1)).inf (hU e.1)) (K a) (K b) (K e) (hc a b) (hc b e) (hc a e) }
  refine ⟨ω, ⟨⟨fun a => (K a).str, fun a => (K a).C.u, fun a => (K a).hu, fun a => (K a).C.d,
    fun a => Module.Basis.mk (K a).fr.1 (by rw [(K a).fr.2]; simp), ?_⟩⟩⟩
  intro a a' T _ φ φ' v e g g' b b' h hb hb' hx t1 t2
  rw [Module.Basis.coe_mk] at t1 t2
  exact hc a a' T φ φ' v e g g' b b' h ⟨baseChange_upToIso_of_baseChange hb, t1⟩ ⟨baseChange_upToIso_of_baseChange hb', t2⟩ hx
end SG

end
end
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
noncomputable section
namespace IwahoriModel
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Cl
namespace FrobeniusTwistComposition
open DivisibilityAtPlaceDescent FiniteSubgroupOrder
section frob
variable {R : Type} [CommRing R] {g : ℕ}
theorem char_alg {T : Type} [CommRing T] [Algebra R T] {p : ℕ} (h : (p : R) = 0) : (p : T) = 0 := by
  rw [← map_natCast (algebraMap R T), h, map_zero]
theorem frob_uniq {p n : ℕ} (hp : p.Prime) (hl : (p : R) = 0) {σ : R →+* R} {X X' : AbS R g} {gA : X'.A ⟶ X.A}
    (hb : IsBC σ X X' gA) {F₁ F₂ : Hom X X'} (h₁ : IsFrob gA (p ^ n) F₁) (h₂ : IsFrob gA (p ^ n) F₂) : F₁ = F₂ := by
  refine Hf.hom_ext_pts fun Z t x => UnitaryAlgebraSetting.pt_eq_of_affine _ _ _ fun S _ _ u hu => ?_
  rw [← Hom.app_res, ← Hom.app_res]
  have hS : (p : S) = 0 := char_alg hl
  have e := fun y => powCharRingHom_apply p n hp hS y
  exact Subtype.ext (hb.pb.hom_ext ((h₁ S _ _ e).trans (h₂ S _ _ e).symm)
    ((Hom.app F₁ _ _).2.trans (Hom.app F₂ _ _).2.symm))
theorem frob_pack [IsNoetherianRing R] {p n : ℕ} (hp : p.Prime) (hl : (p : R) = 0) {σ : R →+* R}
    (hσ : ∀ y, σ y = y ^ p ^ n) {X X' : AbS R g} {gA : X'.A ⟶ X.A} (hb : IsBC σ X X' gA) {F : Hom X X'}
    (hF : IsFrob gA (p ^ n) F) : Hom.m F ≫ gA = X.A.frobenius p n hp (natCast_sections_eq_zero X.f hl) ∧
    (∀ (β : Hom X X) (β' : Hom X' X'), Hom.m β' ≫ gA = gA ≫ Hom.m β → Hom.comp F β = Hom.comp β' F) ∧
    ∀ M, UnitaryShimuraModels.Inv M → LocallyIsomorphicOnBase X (pb (Hom.m F) (pb gA M)) (tp M (p ^ n)) := by
  obtain ⟨F₀, h1, h2, h3⟩ := frob_ex R p n g σ X X' gA hp hl hσ hb
  obtain ⟨F₁, k1, -, -, k2, -⟩ := frob_holds R p n g σ X X' gA hp hl hσ hb
  obtain rfl := frob_uniq hp hl hb hF h2
  obtain rfl := frob_uniq hp hl hb h2 k1
  exact ⟨h1, h3, k2⟩
theorem mult_frob [IsNoetherianRing R] {p n : ℕ} (hp : p.Prime) (hl : (p : R) = 0) {σ : R →+* R}
    (hσ : ∀ y, σ y = y ^ p ^ n) {X X' : AbS R g} {gA : X'.A ⟶ X.A} (hb : IsBC σ X X' gA) {F : Hom X X'}
    (hF : IsFrob gA (p ^ n) F) (c : Pic X.A) : Mult c (pbc gA c) F (p ^ n) := by
  induction c using cl_ind with
  | h M hM =>
  intro T s x y
  have h0 := (locIso_iff X.f (invertible_pullback _ (invertible_pullback _ hM)) (invertible_tensorPower hM _)).1 ((frob_pack hp hl hσ hb hF).2.2 M hM)
  have h1 := bil_of_mem_loc h0 x y
  rw [bil_sub, cl_pullback₂ _ (invertible_pullback _ hM), cl_pullback₂ _ hM, cl_tensorPower hM, bil_picPullback_eq_bil_app, bil_nsmul, sub_eq_zero] at h1
  exact h1
end frob
section twist
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {R S : Type} [CommRing R] [CommRing S] [IsNoetherianRing R] [IsNoetherianRing S]
  {g : ℕ} (dv : DivisibilityAtPlaceCalculus) (L : SplitPlaceIdempotents O W)
include dv
theorem tw_q (hl : (L.l : R) = 0) {n : ℕ} {X X' : AbelianSchemeWithAction O R g} (τ : L.FrobeniusTwistData₃ n X X') :
    IsLinearQuasiInvertible (X := X) (Y := X') τ.F ∧ IsLinearQuasiInvertible (X := X') (Y := X) τ.V ∧ Hom.comp τ.F τ.V = L.mul X' n := by
  have lin : IsOrderLinearHom X.i X'.i τ.F := fun b =>
    (frob_pack L.prime hl τ.hσ τ.bc τ.frob).2.1 _ _ (τ.lin b)
  have h := (dv O W L g R).2.2.2.1 X X' τ.F τ.V (L.l ^ n) (pow_pos L.prime.pos n) lin τ.VF
  exact ⟨⟨lin, τ.V, L.l ^ n, pow_pos L.prime.pos n, τ.VF⟩, h.1, h.2⟩
theorem exists_actionBaseChange_twist (hl : (L.l : R) = 0) {φ : R →+* S} {n : ℕ} {X Y : AbelianSchemeWithAction O R g} {X' X'' : AbelianSchemeWithAction O S g}
    {a : X'.X.A ⟶ X.X.A} (oa : IsActionBaseChange φ X X' a) (τ : L.FrobeniusTwistData₃ n X Y) (τ' : L.FrobeniusTwistData₃ n X' X'') :
    ∃ e' : X''.X.A ⟶ Y.X.A, IsActionBaseChange φ Y X'' e' ∧ e' ≫ τ.gA = τ'.gA ≫ a ∧ Hom.m τ'.F ≫ e' = a ≫ Hom.m τ.F ∧
      Hom.m τ'.V ≫ a = e' ≫ Hom.m τ.V := by
  have hlS : (L.l : S) = 0 := by rw [← map_natCast φ, hl, map_zero]
  have hσ : τ'.σ.comp φ = φ.comp τ.σ := RingHom.ext fun r => by
    simp only [RingHom.comp_apply, τ'.hσ, τ.hσ, map_pow]
  have hk : IsBC (φ.comp τ.σ) X.X X''.X (τ'.gA ≫ a) := hσ ▸ AbelianSchemeRigidity.IsBC.comp' oa.bc τ'.bc
  have w : (τ'.gA ≫ a) ≫ X.X.f = (X''.X.f ≫ spm φ) ≫ spm τ.σ := by
    rw [hk.pb.w, AbelianSchemeRigidity.specMap_comp₂₉, Category.assoc]
  let e' : X''.X.A ⟶ Y.X.A := τ.bc.pb.lift _ _ w
  have h1 : e' ≫ τ.gA = τ'.gA ≫ a := τ.bc.pb.lift_fst _ _ _
  have h2 : e' ≫ Y.X.f = X''.X.f ≫ spm φ := τ.bc.pb.lift_snd _ _ _
  have oe : IsActionBaseChange φ Y X'' e' := by
    refine ⟨AbelianSchemeRigidity.IsBC.cancel e' τ.bc hk h1 h2, fun c => τ.bc.pb.hom_ext ?_ ?_⟩
    · simp only [Category.assoc, h1, τ.lin]
      rw [reassoc_of% (τ'.lin c), oa.lin, reassoc_of% h1]
    · simp only [Category.assoc, h2, Hom.over]
      rw [reassoc_of% (Hom.over (End.h (X''.i c)))]
  have h3 : Hom.m τ'.F ≫ e' = a ≫ Hom.m τ.F := by
    refine τ.bc.pb.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, h1, (frob_pack L.prime hl τ.hσ τ.bc τ.frob).1,
        reassoc_of% (frob_pack L.prime hlS τ'.hσ τ'.bc τ'.frob).1, Scheme.frobenius_comp]
    · rw [Category.assoc, Category.assoc, h2, reassoc_of% (Hom.over τ'.F), Hom.over, oa.bc.pb.w]
  obtain ⟨V₀, hV⟩ := exists_baseChange_hom oe.bc oa.bc τ.V
  have h4 : V₀ = τ'.V := by
    have q := (tw_q dv L hlS τ').1
    refine ((dv O W L g S).2.2.2.2.1 X' X'' X' τ'.F V₀ τ'.V q).1 (baseChange_hom_unique oa.bc (baseChange_hom_comp h3 hV) ?_)
    rw [τ'.VF, τ.VF]
    exact mul_primePow_commute_baseChange L oa n
  exact ⟨e', oe, h1, h3, h4 ▸ hV⟩
end twist
end FrobeniusTwistComposition
open DivisibilityAtPlaceDescent FrobeniusTwistComposition in
theorem baseChange_calculus_of_divisibility (dv : DivisibilityAtPlaceCalculus) : BCCalc := by
  intro O _ _ _ _ _ W _ L g R _ _ R' _ _ φ
  refine ⟨fun X => ?_, fun X Y Z X' Y' Z' a b e oa ob oe => ⟨fun c t H => isPolarisation_baseChange oa H,
    fun hl n τ X'' τ' => exists_actionBaseChange_twist dv L hl oa τ τ', fun f f' hf => ⟨orderLinear_baseChange oa ob hf, isLinearQuasiInvertible_baseChange oa ob hf,
    fun c c' m H => multiplier_baseChange oa.bc ob.bc hf H, fun w d _ H => degree_baseChange L w oa ob hf H,
    fun w r c c' H => isogenyAt_baseChange L w r oa ob hf H, fun w h h' hh => ⟨dvdAt_baseChange L w oa ob oe hf hh,
    fun hφ hq hl H => divisibility_descent dv L w hφ oa ob oe hf hh hq hl H⟩⟩⟩⟩
  obtain ⟨A, a, h⟩ := bcEx_holds R R' φ g X.X
  exact ⟨⟨A, (Md.bcE bcHom_holds h).comp X.i⟩, a, h, fun b => Md.endBaseChange_comp bcHom_holds h _⟩
namespace FrobeniusTwistComposition
open DivisibilityAtPlaceDescent FiniteSubgroupOrder
section inv
variable {R : Type} [CommRing R] {g : ℕ}
theorem isBaseChange_inv_of_inverse {σ ρ : R →+* R} (h1 : ρ.comp σ = RingHom.id R) (h2 : σ.comp ρ = RingHom.id R) {A B : AbS R g}
    {γ : B.A ⟶ A.A} (hb : IsBC ρ A B γ) : ∃ _ : IsIso γ, IsBC σ B A (inv γ) := by
  have e1 : spm ρ ≫ spm σ = 𝟙 _ := by rw [← AbelianSchemeRigidity.specMap_comp₂₉, h1, Hf.specMap_ringHom_id₅]
  have e2 : spm σ ≫ spm ρ = 𝟙 _ := by rw [← AbelianSchemeRigidity.specMap_comp₂₉, h2, Hf.specMap_ringHom_id₅]
  have i1 : IsIso (spm ρ) := ⟨spm σ, e1, e2⟩
  have i2 : IsIso γ := hb.pb.isIso_fst_of_isIso
  refine ⟨i2, AbelianSchemeRigidity.IsBC.cancel (inv γ) hb (h2 ▸ Hf.isBaseChange_refl A) (IsIso.inv_hom_id _) ?_⟩
  rw [IsIso.inv_comp_eq, reassoc_of% hb.pb.w, e1, Category.comp_id]
theorem pow_bij {l n : ℕ} (hb : Function.Bijective (fun y : R => y ^ l)) :
    Function.Bijective (fun y : R => y ^ l ^ n) := by
  rw [← pow_iterate]; exact hb.iterate n
theorem inv_ex {σ : R →+* R} (h : Function.Bijective σ) : ∃ ρ : R →+* R, ρ.comp σ = RingHom.id R ∧ σ.comp ρ = RingHom.id R :=
  ⟨((RingEquiv.ofBijective σ h).symm : R ≃+* R), RingHom.ext fun y => (RingEquiv.ofBijective σ h).symm_apply_apply y,
    RingHom.ext fun y => (RingEquiv.ofBijective σ h).apply_symm_apply y⟩
end inv
section twist
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {R : Type} [CommRing R] [IsNoetherianRing R] {g : ℕ} (L : SplitPlaceIdempotents O W)
theorem tw_mk (hl : (L.l : R) = 0) (n : ℕ) (X X' : AbelianSchemeWithAction O R g) (σ : R →+* R) (hσ : ∀ y, σ y = y ^ L.l ^ n)
    (gA : X'.X.A ⟶ X.X.A) (bc : IsBC σ X.X X'.X gA)
    (lin : ∀ b, Hom.m (End.h (X'.i b)) ≫ gA = gA ≫ Hom.m (End.h (X.i b))) : Nonempty (L.FrobeniusTwistData₃ n X X') := by
  obtain ⟨F, k1, -, ⟨V, k2⟩, -⟩ := frob_holds R L.l n g σ X.X X'.X gA L.prime hl hσ bc
  exact ⟨⟨σ, hσ, gA, bc, lin, F, V, k1, k2⟩⟩
theorem tw_ex (hl : (L.l : R) = 0) (n : ℕ) (X : AbelianSchemeWithAction O R g) : ∃ X', Nonempty (L.FrobeniusTwistData₃ n X X') := by
  obtain ⟨A, gA, h⟩ := bcEx_holds R R (powCharRingHom R L.l n L.prime hl) g X.X
  exact ⟨⟨A, (Md.bcE bcHom_holds h).comp X.i⟩, tw_mk L hl n X _ _ (powCharRingHom_apply _ _ _ _) gA h
    fun b => Md.endBaseChange_comp bcHom_holds h _⟩
theorem tw_ex' (hl : (L.l : R) = 0) (n : ℕ) (X' : AbelianSchemeWithAction O R g) (hb : Function.Bijective (fun y : R => y ^ L.l)) :
    ∃ X, Nonempty (L.FrobeniusTwistData₃ n X X') := by
  let σ := powCharRingHom R L.l n L.prime hl
  have hσ : ∀ y, σ y = y ^ L.l ^ n := powCharRingHom_apply _ _ _ _
  obtain ⟨ρ, h1, h2⟩ := inv_ex (σ := σ) (by
    have : (σ : R → R) = fun y => y ^ L.l ^ n := funext hσ
    rw [this]; exact pow_bij hb)
  obtain ⟨A, γ, h⟩ := bcEx_holds R R ρ g X'.X
  obtain ⟨i, h'⟩ := isBaseChange_inv_of_inverse h1 h2 h
  refine ⟨⟨A, (Md.bcE bcHom_holds h).comp X'.i⟩, tw_mk L hl n _ X' σ hσ (inv γ) h' fun b => ?_⟩
  rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
  exact (Md.endBaseChange_comp bcHom_holds h _).symm
theorem tw_inv₀ {n : ℕ} {X X' : AbelianSchemeWithAction O R g} (τ : L.FrobeniusTwistData₃ n X X') {ρ : R →+* R} (h1 : ρ.comp τ.σ = RingHom.id R)
    (h2 : τ.σ.comp ρ = RingHom.id R) : ∃ _ : IsIso τ.gA, IsActionBaseChange ρ X' X (inv τ.gA) := by
  obtain ⟨i, h'⟩ := isBaseChange_inv_of_inverse h2 h1 τ.bc
  refine ⟨i, h', fun b => ?_⟩
  rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
  exact (τ.lin b).symm
theorem sig_inv {n : ℕ} {X X' : AbelianSchemeWithAction O R g} (τ : L.FrobeniusTwistData₃ n X X') (hb : Function.Bijective (fun y : R => y ^ L.l)) :
    ∃ ρ : R →+* R, ρ.comp τ.σ = RingHom.id R ∧ τ.σ.comp ρ = RingHom.id R := inv_ex (by
  have : (τ.σ : R → R) = fun y => y ^ L.l ^ n := funext τ.hσ
  rw [this]; exact pow_bij hb)
theorem twistMap_comp_inv {n : ℕ} {X X' Y Y' : AbelianSchemeWithAction O R g} {τ : L.FrobeniusTwistData₃ n X X'} {τ' : L.FrobeniusTwistData₃ n Y Y'} [IsIso τ.gA] [IsIso τ'.gA]
    {f : Hom X.X Y.X} {f' : Hom X'.X Y'.X} (h : τ.Map τ' f f') : Hom.m f ≫ inv τ'.gA = inv τ.gA ≫ Hom.m f' := by
  rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
  exact h.symm
theorem sig_eq {n : ℕ} {X X' Y Y' : AbelianSchemeWithAction O R g} (τ : L.FrobeniusTwistData₃ n X X') (τ' : L.FrobeniusTwistData₃ n Y Y') : τ'.σ = τ.σ :=
  RingHom.ext fun y => by rw [τ.hσ, τ'.hσ]
variable (dv : DivisibilityAtPlaceCalculus)
include dv
theorem tw_uniq (hl : (L.l : R) = 0) {n : ℕ} {X X' X'' : AbelianSchemeWithAction O R g} (τ : L.FrobeniusTwistData₃ n X X') (τ' : L.FrobeniusTwistData₃ n X X'') :
    ∃ θ : Hom X'.X X''.X, IsIso (Hom.m θ) ∧ IsOrderLinearHom X'.i X''.i θ ∧ Hom.m θ ≫ τ'.gA = τ.gA ∧
      Hom.comp θ τ.F = τ'.F ∧ Hom.comp τ'.V θ = τ.V := by
  have hb' : IsBC τ.σ X.X X''.X τ'.gA := sig_eq L τ τ' ▸ τ'.bc
  obtain ⟨a, ha, e⟩ := Hf.exists_isBC_id_of_isBC τ.bc hb'
  obtain ⟨θ, hθ⟩ := exists_baseChange_hom ha (Hf.isBaseChange_refl X''.X) (Hom.id X''.X)
  have hθ' : Hom.m θ = a := by simpa using hθ
  obtain ⟨i, -⟩ := isBaseChange_inv_of_inverse (RingHom.id_comp _) (RingHom.id_comp _) ha
  have hF : Hom.comp θ τ.F = τ'.F := Hom.ext' (hb'.pb.hom_ext (by
    rw [Hom.comp_m, Category.assoc, hθ', e, (frob_pack L.prime hl τ.hσ τ.bc τ.frob).1,
      (frob_pack L.prime hl τ'.hσ τ'.bc τ'.frob).1]) ((Hom.over _).trans (Hom.over _).symm))
  refine ⟨θ, hθ' ▸ i, fun b => baseChange_hom_unique hb' (a := τ.gA) (f := End.h (X.i b)) ?_ ?_, hθ'.symm ▸ e, hF, ?_⟩
  · rw [Hom.comp_m, Category.assoc, hθ', e, τ.lin]
  · rw [Hom.comp_m, Category.assoc, τ'.lin, reassoc_of% (hθ' ▸ e : Hom.m θ ≫ τ'.gA = τ.gA)]
  · refine ((dv O W L g R).2.2.2.2.1 X X' X τ.F _ _ (tw_q dv L hl τ).1).1 ?_
    have : Hom.comp (Hom.comp τ'.V θ) τ.F = Hom.comp τ'.V (Hom.comp θ τ.F) := Hom.ext' (Category.assoc _ _ _).symm
    rw [this, hF, τ'.VF, τ.VF]
theorem map_comm (hl : (L.l : R) = 0) {n : ℕ} {X X' Y Y' : AbelianSchemeWithAction O R g} (τ : L.FrobeniusTwistData₃ n X X') (τ' : L.FrobeniusTwistData₃ n Y Y')
    {f : Hom X.X Y.X} {f' : Hom X'.X Y'.X} (h : τ.Map τ' f f') :
    Hom.comp τ'.F f = Hom.comp f' τ.F ∧ Hom.comp f τ.V = Hom.comp τ'.V f' := by
  have E : Hom.comp f' τ.F = Hom.comp τ'.F f := Hom.ext' (τ'.bc.pb.hom_ext (by
    rw [Hom.comp_m, Hom.comp_m, Category.assoc, Category.assoc, (show _ = _ from h),
      reassoc_of% (frob_pack L.prime hl τ.hσ τ.bc τ.frob).1, (frob_pack L.prime hl τ'.hσ τ'.bc τ'.frob).1,
      Scheme.frobenius_comp]) ((Hom.over _).trans (Hom.over _).symm))
  refine ⟨E.symm, ((dv O W L g R).2.2.2.2.1 X X' Y τ.F _ _ (tw_q dv L hl τ).1).1 ?_⟩
  refine Hf.hom_ext_pts fun Z t x => ?_
  simp only [Hom.comp_app]
  rw [← Hom.comp_app τ.V, τ.VF, app_nsmul_id, ← Hom.comp_app f' τ.F, E, Hom.comp_app,
    ← Hom.comp_app τ'.V, τ'.VF, app_nsmul_id, map_nsmul]
omit dv
def tw_comp {n m : ℕ} (hl : (L.l : R) = 0) {X X' X'' : AbelianSchemeWithAction O R g} (τ : L.FrobeniusTwistData₃ n X X') (τ' : L.FrobeniusTwistData₃ m X' X'') :
    L.FrobeniusTwistData₃ (n + m) X X'' where
  σ := τ'.σ.comp τ.σ
  hσ y := by rw [RingHom.comp_apply, τ'.hσ, τ.hσ, ← pow_mul, pow_add]
  gA := τ'.gA ≫ τ.gA
  bc := AbelianSchemeRigidity.IsBC.comp' τ.bc τ'.bc
  lin b := by rw [reassoc_of% (τ'.lin b), τ.lin, Category.assoc]
  F := Hom.comp τ'.F τ.F
  V := Hom.comp τ.V τ'.V
  frob T _ _ σ' x hσ' := by
    have hT : (L.l : T) = 0 := char_alg hl
    have k := τ.frob T (powCharRingHom T L.l n L.prime hT) x (powCharRingHom_apply _ _ _ _)
    have k' := τ'.frob T (powCharRingHom T L.l m L.prime hT) (Hom.app τ.F _ x) (powCharRingHom_apply _ _ _ _)
    rw [Hom.comp_app, reassoc_of% k', k, ← Category.assoc, ← AbelianSchemeRigidity.specMap_comp₂₉]
    congr 2
    refine RingHom.ext fun y => ?_
    rw [RingHom.comp_apply, powCharRingHom_apply, powCharRingHom_apply, hσ', ← pow_mul, pow_add, mul_comm]
  VF := Hf.hom_ext_pts fun Z t x => by
    simp only [Hom.comp_app]
    rw [← Hom.comp_app τ'.V, τ'.VF, app_nsmul_id, map_nsmul, ← Hom.comp_app τ.V, τ.VF, app_nsmul_id, app_nsmul_id,
      smul_smul, pow_add, mul_comm]
end twist
end FrobeniusTwistComposition
open DivisibilityAtPlaceDescent FrobeniusTwistComposition in
theorem twist_calculus_of_divisibility_adjoint (dv : DivisibilityAtPlaceCalculus) (ad : AdjCalc) : TwCalc := by
  intro O _ _ _ _ _ W _ L g R _ _ hl
  refine ⟨fun n X => tw_ex L hl n X, fun n X' hb => tw_ex' L hl n X' hb, fun n X X' τ => ?_⟩
  have q := tw_q dv L hl τ
  have mu := fun c => mult_frob L.prime hl τ.hσ τ.bc τ.frob c
  refine ⟨q.1, q.2.1, q.2.2, fun c => ⟨mu c, ((ad R g X.X X'.X c _).1 τ.F τ.V _ (pow_pos L.prime.pos n) (mu c) τ.VF).1⟩,
    fun X'' τ' => tw_uniq L dv hl τ τ', fun m X'' τ' => ⟨tw_comp L hl τ τ', rfl, rfl, rfl⟩, fun hb c' t H => ?_,
    fun Y Y' τ' => ⟨fun f => ?_, fun hb f' => ?_, fun f f' h => ⟨(map_comm L dv hl τ τ' h).1,
      (map_comm L dv hl τ τ' h).2, fun hb => ?_⟩⟩⟩
  · obtain ⟨ρ, h1, h2⟩ := sig_inv L τ hb
    obtain ⟨i, o⟩ := tw_inv₀ L τ h1 h2
    refine ⟨pbc (inv τ.gA) c', ?_, isPolarisation_baseChange o H⟩
    rw [picPullback_comp, IsIso.hom_inv_id, picPullback_id]
  · exact exists_baseChange_hom τ.bc (sig_eq L τ τ' ▸ τ'.bc) f
  · obtain ⟨ρ, h1, h2⟩ := sig_inv L τ hb
    obtain ⟨i, o⟩ := tw_inv₀ L τ h1 h2
    obtain ⟨i', o'⟩ := tw_inv₀ L τ' (ρ := ρ) (by rw [sig_eq L τ τ', h1]) (by rw [sig_eq L τ τ', h2])
    obtain ⟨f, hf⟩ := exists_baseChange_hom o.bc o'.bc f'
    refine ⟨f, ?_⟩
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp] at hf
    exact hf.symm
  · obtain ⟨ρ, h1, h2⟩ := sig_inv L τ hb
    obtain ⟨i, o⟩ := tw_inv₀ L τ h1 h2
    obtain ⟨i', o'⟩ := tw_inv₀ L τ' (ρ := ρ) (by rw [sig_eq L τ τ', h1]) (by rw [sig_eq L τ τ', h2])
    exact ⟨isLinearQuasiInvertible_baseChange o o' (twistMap_comp_inv L h), orderLinear_baseChange o o' (twistMap_comp_inv L h)⟩
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
namespace IwahoriModel.BaseChangeTwist
theorem exists_actionBaseChange_frobeniusTwist : type_of% (@IwahoriModel.FrobeniusTwistComposition.exists_actionBaseChange_twist _) := @IwahoriModel.FrobeniusTwistComposition.exists_actionBaseChange_twist _
end IwahoriModel.BaseChangeTwist
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel.ModuliPoints.TwistFrobeniusVerschiebung
open _root_.IwahoriModel _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.PlacesAboveResidueChar _root_.IwahoriModel.OrderActionQuasiInverse _root_.IwahoriModel.IsogenyDegreeFrobenius _root_.IwahoriModel.PointsAtPlaceDichotomy
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]
variable (K : LocalIsogenyCalculus) (hl : (L.l : κ) = 0)
include K hl
variable {n m : ℕ} {X X' X'' Y Y' Z : AbelianSchemeWithAction O κ g}
theorem twist_verschiebung_linear (τ : L.FrobeniusTwistData₃ n X X') : IsOrderLinearHom X'.i X.i τ.V := (isLinearQuasiInvertible_verschiebung L K hl τ).1
theorem twist_frobenius_linear (τ : L.FrobeniusTwistData₃ n X X') : IsOrderLinearHom X.i X'.i τ.F := (isLinearQuasiInvertible_frobenius L K hl τ).1
theorem tw_cmp (τ : L.FrobeniusTwistData₃ n X X') (τ' : L.FrobeniusTwistData₃ m X' X'') : ∃ τ'' : L.FrobeniusTwistData₃ (n + m) X X'', τ''.gA = τ'.gA ≫ τ.gA ∧
    τ''.F = Hom.comp τ'.F τ.F ∧ τ''.V = Hom.comp τ.V τ'.V :=
  ((K.tw O W L g κ hl).2.2 n X X' τ).2.2.2.2.2.1 m X'' τ'
theorem tw_ex (n : ℕ) (X : AbelianSchemeWithAction O κ g) : ∃ X', Nonempty (L.FrobeniusTwistData₃ n X X') := (K.tw O W L g κ hl).1 n X
end IwahoriModel.ModuliPoints.TwistFrobeniusVerschiebung
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel.ModuliPoints.OrdinaryEtalePointCount
open _root_.MiddleDegreeVanishing.DerivationCotangentSquare (red_of_card)
open _root_.IwahoriModel _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.FiniteSubgroupOrder _root_.IwahoriModel.PlacesAboveResidueChar _root_.IwahoriModel.OrderActionQuasiInverse _root_.IwahoriModel.IsogenyDegreeFrobenius _root_.IwahoriModel.PointsAtPlaceDichotomy _root_.IwahoriModel.ModuliPoints.TwistFrobeniusVerschiebung _root_.IwahoriModel.FrobeniusKernelRepresentation
theorem cnt {G H : Type} [AddCommGroup G] [AddCommGroup H] (φ : G →+ H) (P : G → Prop) (h0 : P 0)
    (hs : ∀ x y, P x → P y → P (x - y)) [Finite {x // P x}] : ∃ r, Nat.card {x // P x} = Nat.card {x // P x ∧ φ x = 0} * r ∧
    ∀ (Q : H → Prop) [Finite {y // Q y}], (∀ x, P x → Q (φ x)) → r ≤ Nat.card {y // Q y} ∧
      ((∀ y, Q y → ∃ x, P x ∧ φ x = y) → r = Nat.card {y // Q y}) := by
  let S : AddSubgroup G := AddSubgroup.ofSub {x | P x} ⟨0, h0⟩ (fun x hx y hy => by
    rw [← sub_eq_add_neg]; exact hs x y hx hy)
  have : Finite S := (inferInstance : Finite {x // P x})
  let ψ : S →+ H := φ.comp S.subtype
  refine ⟨Nat.card ψ.range, ?_, fun Q _ hQ => ?_⟩
  · have e1 : Nat.card {x // P x ∧ φ x = 0} = Nat.card ψ.ker :=
      Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter P (fun x => φ x = 0)).symm
    rw [e1, ← AddSubgroup.index_ker, AddSubgroup.card_mul_index]; rfl
  · let ι : ψ.range → {y // Q y} := fun y => ⟨y.1, by obtain ⟨x, hx⟩ := y.2; rw [← hx]; exact hQ _ x.2⟩
    have hi : Function.Injective ι := fun a b h => Subtype.ext (congrArg (fun z : {y // Q y} => z.1) h)
    refine ⟨Nat.card_le_card_of_injective ι hi, fun hS => Nat.card_congr (Equiv.ofBijective ι ⟨hi, fun y => ?_⟩)⟩
    obtain ⟨x, hx, e⟩ := hS y.1 y.2
    exact ⟨⟨φ x, ⟨⟨x, hx⟩, rfl⟩⟩, Subtype.ext e⟩
section et
variable {κ : Type} [Field κ] [IsAlgClosed κ] {g : ℕ} {X : AbS κ g}
theorem et_pt {S : IwahoriModel.PointSubfunctor X} {n : ℕ} (ho : Ord X S n) (hc : Nat.card {x : X.P κ // S κ x} = n) (T : Type) [CommRing T]
    [Algebra κ T] [IsLocalRing T] (x : X.P T) (hx : S T x) (ρ : T →ₐ[κ] κ) (h0 : P.map X ρ x = 0) : x = 0 := by
  obtain ⟨A, _, _, x₀, hf, _, hn, hr₀⟩ := ho
  have hr : RepBy S x₀ := hr₀
  have hred := red_of_card (κ := κ) (A := A) (by rw [Nat.card_congr (ptsEquiv hr), hc, hn])
  obtain ⟨u, rfl⟩ := ((hr T x).1).1 hx
  have : IsReduced A := ⟨fun y hy => hred y hy⟩
  have : IsArtinianRing A := isArtinian_of_tower κ inferInstance
  have : IsSemisimpleRing A := IsArtinianRing.isSemisimpleRing_of_isReduced A
  have ht : P.map X (ρ.comp u) x₀ = 0 := by rw [← pmap_comp]; exact h0
  set t : A →ₐ[κ] κ := ρ.comp u
  obtain ⟨J, hJ⟩ := exists_isCompl (RingHom.ker t : Ideal A)
  have h1 : (1 : A) ∈ RingHom.ker t ⊔ J := by rw [hJ.sup_eq_top]; trivial
  obtain ⟨a, ha, ε, hε, hae⟩ := Submodule.mem_sup.1 h1
  have ρε : ρ (u ε) = 1 := by
    have : t (a + ε) = 1 := by rw [show a + ε = 1 from hae, map_one]
    rw [map_add, show t a = 0 from ha, zero_add] at this
    exact this
  have hu : IsUnit (u ε) := by
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (u ε) with h | h
    · exact h
    · have := h.map ρ
      rw [map_sub, map_one, ρε, sub_self] at this
      exact absurd this not_isUnit_zero
  have hk : ∀ y, t y = 0 → u y = 0 := fun y hy => by
    have hz : y * ε = 0 := by
      have m1 : y * ε ∈ RingHom.ker t := Ideal.mul_mem_right _ _ hy
      have m2 : y * ε ∈ J := Ideal.mul_mem_left _ _ hε
      have := hJ.inf_eq_bot ▸ (Submodule.mem_inf.2 ⟨m1, m2⟩)
      exact this
    have := congrArg u hz
    rw [_root_.map_mul, map_zero] at this
    exact (hu.mul_left_eq_zero).1 this
  have hu0 : u = (Algebra.ofId κ T).comp t := AlgHom.ext fun y => by
    have := hk (y - algebraMap κ A (t y)) (by simp)
    rw [map_sub, sub_eq_zero, AlgHom.commutes] at this
    exact this
  rw [hu0, ← pmap_comp, ht, map_zero]
end et
section pts
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]
theorem isGrp_kernelAt (w : W) {X : AbelianSchemeWithAction O κ g} {Y : AbS κ g} (h : Hom X.X Y) : (L.KernelAtPlace w h).IsGrp := fun T _ _ =>
  ⟨⟨map_zero _, primaryAt_zero L X w⟩, fun x y hx hy => ⟨by rw [map_sub, hx.1, hy.1, sub_zero], primaryAt_sub_schemePoint L hx.2 hy.2⟩⟩
variable (K : LocalIsogenyCalculus) (hl : (L.l : κ) = 0)
include K hl
variable {n m : ℕ} {X X' X'' Y Y' Z : AbelianSchemeWithAction O κ g}
theorem card_F (τ : L.FrobeniusTwistData₃ 1 X X') (S : X.X.P κ → Prop) (S' : X'.X.P κ → Prop) (h : ∀ x, S x ↔ S' (Hom.app τ.F _ x)) :
    Nat.card {x // S x} = Nat.card {y // S' y} := by
  refine Nat.card_congr (Equiv.ofBijective (fun x => ⟨Hom.app τ.F _ x.1, (h _).1 x.2⟩) ⟨fun x y e => ?_, fun y => ?_⟩)
  · have e' := congrArg (fun z : {y // S' y} => z.1) e
    exact Subtype.ext (sub_eq_zero.1 (frob_inj L K hl τ _ (by rw [map_sub]; exact sub_eq_zero.2 e')))
  · obtain ⟨x, hx⟩ := pt_surj τ.F (isLinearQuasiInvertible_frobenius L K hl τ).2 y.1
    exact ⟨⟨x, (h x).2 (hx ▸ y.2)⟩, Subtype.ext hx⟩
theorem primary_frobenius_iff (τ : L.FrobeniusTwistData₃ 1 X X') {w : W} (x : X.X.P κ) : L.IsPrimaryPoint X' w (Hom.app τ.F _ x) ↔ L.IsPrimaryPoint X w x := by
  refine ⟨?_, primaryAt_map_of_orderLinear L (twist_frobenius_linear L K hl τ)⟩
  rintro ⟨n, a, b⟩
  refine ⟨n, frob_inj L K hl τ _ (by rw [map_nsmul, a]), frob_inj L K hl τ _ ?_⟩
  rw [IsogenyPointLifting.isOrderLinearHom_app (twist_frobenius_linear L K hl τ), b]
theorem card_V (τ : L.FrobeniusTwistData₃ 1 X X') {w : W} :
    Nat.card {x // L.KernelAtPlace w (L.mul X 1) κ x} = Nat.card {y // L.KernelAtPlace w τ.V κ y} :=
  card_F L K hl τ _ _ fun x => by
    unfold SplitPlaceIdempotents.KernelAtPlace
    rw [primary_frobenius_iff L K hl τ, ← Hom.comp_app, τ.VF]
theorem card_tw (τ : L.FrobeniusTwistData₃ 1 X X') {w : W} :
    Nat.card {x // L.KernelAtPlace w (L.mul X 1) κ x} = Nat.card {y // L.KernelAtPlace w (L.mul X' 1) κ y} :=
  card_F L K hl τ _ _ fun x => by
    unfold SplitPlaceIdempotents.KernelAtPlace
    rw [primary_frobenius_iff L K hl τ, ← Hom.comp_app, mul_left, Hom.comp_app]
    exact and_congr_left fun _ => ⟨fun h => by rw [h, map_zero], fun h => frob_inj L K hl τ _ h⟩
theorem ordinary_twist_iff (τ : L.FrobeniusTwistData₃ 1 X X') {w : W} : L.IsOrdinaryAtPlace₂ w X ↔ L.IsOrdinaryAtPlace₂ w X' := by
  unfold SplitPlaceIdempotents.IsOrdinaryAtPlace₂; rw [card_tw L K hl τ]
theorem degreeAt_verschiebung (hR : L.HasHeightAndDimension X) (w : W) (τ : L.FrobeniusTwistData₃ n X X') : L.HasKernelDegreeAtPlace w τ.V (Rank.r * n) :=
  (((rank_calculus_of_localIsogenyCalculus K O W L g κ hl X).2 hR).2.2 w n X' τ).2.1
theorem degreeAt_verschiebung_one (hR : L.HasHeightAndDimension X) (w : W) (τ : L.FrobeniusTwistData₃ 1 X X') : L.HasKernelDegreeAtPlace w τ.V Rank.r := by
  have := degreeAt_verschiebung L K hl hR w τ
  rwa [mul_one] at this
theorem tan_bot (hR : L.HasHeightAndDimension X) {w : W} (τ : L.FrobeniusTwistData₃ 1 X X') (d : X'.X.Lie) : L.IsOrdinaryAtPlace₂ w X ↔ L.TangentKernelAt w X' d τ.V = ⊥ := by
  have H := (K.fs κ g X'.X d (L.KernelAtPlace w τ.V) (L.l ^ Rank.r) (degreeAt_verschiebung_one L K hl hR w τ)).2.2.2.1 (isGrp_kernelAt L w τ.V)
  unfold SplitPlaceIdempotents.IsOrdinaryAtPlace₂
  rw [card_V L K hl τ, H, Submodule.eq_bot_iff]
  exact forall_congr' fun v => by rw [DifferentialTangentAction.mem_tangentKernelAt_iff L hl X' d τ.V w v]
theorem ord_F (hR : L.HasHeightAndDimension X) {w : W} (τ : L.FrobeniusTwistData₃ 1 X X') (ho : L.IsOrdinaryAtPlace₂ w X) (T : Type) [CommRing T] [Algebra κ T] [IsLocalRing T]
    (x : X.X.P T) (ρ : T →ₐ[κ] κ) (hx : L.KernelAtPlace w (L.mul X 1) T x) (h0 : P.map X.X ρ x = 0) : Hom.app τ.F _ x = 0 := by
  refine et_pt (S := L.KernelAtPlace w τ.V) (degreeAt_verschiebung_one L K hl hR w τ) ((card_V L K hl τ).symm.trans ho) T _ ⟨?_, ?_⟩ ρ ?_
  · rw [← Hom.comp_app, τ.VF]; exact hx.1
  · exact primaryAt_map_of_orderLinear L (twist_frobenius_linear L K hl τ) hx.2
  · rw [← FrobeniusKernelRepresentation.app_map, h0, map_zero]
theorem card_pow (hR : L.HasHeightAndDimension X) (w : W) : ∃ e ≤ Rank.r, Nat.card {x : X.X.P κ // L.KernelAtPlace w (L.mul X 1) κ x} = L.l ^ e := by
  obtain ⟨X', ⟨τ⟩⟩ := tw_ex L K hl 1 X
  have H := K.fs κ g X'.X (Classical.choice (lie_ex X'.X)) (L.KernelAtPlace w τ.V) (L.l ^ Rank.r) (degreeAt_verschiebung_one L K hl hR w τ)
  have hle := H.2.2.1
  rw [← card_V L K hl τ] at hle
  have : Fact L.l.Prime := ⟨L.prime⟩
  have H1 := K.fs κ g X.X (Classical.choice (lie_ex X.X)) (L.KernelAtPlace w (L.mul X 1)) (L.l ^ (2 * Rank.r)) (hR w).1
  have fin := H1.2.1
  let S : AddSubgroup (X.X.P κ) := AddSubgroup.ofSub {x | L.KernelAtPlace w (L.mul X 1) κ x} ⟨0, ((isGrp_kernelAt L w _) κ).1⟩ (fun x hx y hy => by
    rw [← sub_eq_add_neg]; exact ((isGrp_kernelAt L w _) κ).2 x y hx hy)
  have : Finite S := fin
  have tor : ∀ x : S, L.l • x = 0 := fun x => Subtype.ext (by
    have := x.2.1
    rw [show L.mul X 1 = L.l • Hom.id X.X by unfold SplitPlaceIdempotents.mul; rw [pow_one], ← pow_one L.l, nsmul_id_apply_point] at this
    simpa using this)
  letI m₀ : Module (ZMod L.l) S := AddCommGroup.zmodModule tor
  have mf : Module.Finite (ZMod L.l) S := Module.Finite.of_finite
  have hc : Nat.card S = L.l ^ Module.finrank (ZMod L.l) S := by
    have := @Module.natCard_eq_pow_finrank (ZMod L.l) S _ _ m₀ mf
    rwa [Nat.card_zmod] at this
  refine ⟨Module.finrank (ZMod L.l) S, ?_, hc⟩
  have h2 : Nat.card S ≤ L.l ^ Rank.r := hle
  rw [hc] at h2
  exact (Nat.pow_le_pow_iff_right L.prime.one_lt).1 h2
end pts
end IwahoriModel.ModuliPoints.OrdinaryEtalePointCount
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel.ModuliPoints.VerschiebungNilpotence
open _root_.IwahoriModel _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.FiniteAlgebraDimension _root_.IwahoriModel.PlacesAboveResidueChar _root_.IwahoriModel.OrderActionQuasiInverse _root_.IwahoriModel.IsogenyDegreeFrobenius _root_.IwahoriModel.PointsAtPlaceDichotomy _root_.IwahoriModel.ModuliPoints.TwistFrobeniusVerschiebung _root_.IwahoriModel.ModuliPoints.OrdinaryEtalePointCount _root_.IwahoriModel.DifferentialTangentAction
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]
theorem mem_tan {X : AbelianSchemeWithAction O κ g} {Y : AbS κ g} {d : X.X.Lie} {d' : Y.Lie} {h : Hom X.X Y} {D : d.V →ₗ[κ] d'.V}
    (hD : Lie.IsDifferentialOf d d' h D) (w : W) (v : d.V) : v ∈ L.TangentKernelAt w X d h ↔ v ∈ L.LieAlgebraPart w X d ∧ D v = 0 := by
  simp only [SplitPlaceIdempotents.TangentKernelAt, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
  refine ⟨fun ⟨a, b⟩ => ⟨a, b d' D hD⟩, fun ⟨a, b⟩ => ⟨a, fun d'' E hE => tangentVector_injective d'' ?_⟩⟩
  rw [← app_tv_eq_tv_of_isD hE, app_tv_eq_tv_of_isD hD, b, map_zero, map_zero]
theorem lie_map (hl : (L.l : κ) = 0) {X Y : AbelianSchemeWithAction O κ g} {d : X.X.Lie} {d' : Y.X.Lie} {h : Hom X.X Y.X} {D : d.V →ₗ[κ] d'.V}
    (hD : Lie.IsDifferentialOf d d' h D) (hq : IsOrderLinearHom X.i Y.i h) (w : W) {v : d.V} (hv : v ∈ L.LieAlgebraPart w X d) : D v ∈ L.LieAlgebraPart w Y d' := by
  rw [mem_lieAlgebraPart_iff L hl X d w _ (isDifferential_actionDifferential X.i d)] at hv
  rw [mem_lieAlgebraPart_iff L hl Y d' w _ (isDifferential_actionDifferential Y.i d')]
  have e := isDifferential_unique₃ (isDifferential_comp₃ (isDifferential_actionDifferential X.i d (L.e w)) hD) (hq (L.e w) ▸ isDifferential_comp₃ hD (isDifferential_actionDifferential Y.i d' (L.e w)))
  have := LinearMap.congr_fun e v
  simp only [LinearMap.comp_apply] at this
  rw [← this, hv]
variable (K : LocalIsogenyCalculus) (hl : (L.l : κ) = 0)
include K hl
variable {n m : ℕ} {X X' X'' Y Y' Z : AbelianSchemeWithAction O κ g}
theorem rk_tw (hR : L.HasHeightAndDimension X) (τ : L.FrobeniusTwistData₃ n X X') : L.HasHeightAndDimension X' := (rk_iff L K hl τ.F (isLinearQuasiInvertible_frobenius L K hl τ)).1 hR
theorem ord_tan {w : W} (k : ℕ) : ∀ (X : AbelianSchemeWithAction O κ g), L.HasHeightAndDimension X → L.IsOrdinaryAtPlace₂ w X → ∃ m, m = k + 1 ∧ ∃ (Z : AbelianSchemeWithAction O κ g) (τ : L.FrobeniusTwistData₃ m X Z),
    ∀ d : Z.X.Lie, L.TangentKernelAt w Z d τ.V = ⊥ := by
  induction k with
  | zero =>
    intro X hR hO
    obtain ⟨X₁, ⟨τ⟩⟩ := tw_ex L K hl 1 X
    exact ⟨1, rfl, X₁, τ, fun d => (tan_bot L K hl hR τ d).1 hO⟩
  | succ k ih =>
    intro X hR hO
    obtain ⟨X₁, ⟨τ₁⟩⟩ := tw_ex L K hl 1 X
    obtain ⟨m, rfl, Z, τ, ht⟩ := ih X₁ (rk_tw L K hl hR τ₁) ((ordinary_twist_iff L K hl τ₁).1 hO)
    obtain ⟨τ'', -, -, hV⟩ := tw_cmp L K hl τ₁ τ
    obtain ⟨d₁⟩ := lie_ex X₁.X
    obtain ⟨d₀⟩ := lie_ex X.X
    obtain ⟨D₁, hD₁⟩ := exists_isDifferential₂ d₁ d₀ τ₁.V
    refine ⟨_, by omega, Z, τ'', fun d => (Submodule.eq_bot_iff _).2 fun v hv => ?_⟩
    obtain ⟨D, hD⟩ := exists_isDifferential₂ d d₁ τ.V
    obtain ⟨h1, h2⟩ := (mem_tan L (hV ▸ isDifferential_comp₃ hD hD₁) w v).1 hv
    have h3 : D v ∈ L.TangentKernelAt w X₁ d₁ τ₁.V := (mem_tan L hD₁ w (D v)).2 ⟨lie_map L hl hD (twist_verschiebung_linear L K hl τ) w h1, h2⟩
    rw [(tan_bot L K hl hR τ₁ d₁).1 hO] at h3
    have h4 : v ∈ L.TangentKernelAt w Z d τ.V := (mem_tan L hD w v).2 ⟨h1, h3⟩
    rwa [ht d] at h4
theorem tan_ord (hR : L.HasHeightAndDimension X) {w : W} (hO : L.IsOrdinaryAtPlace₂ w X) {k : ℕ} (τ : L.FrobeniusTwistData₃ (k + 1) X X') (d : X'.X.Lie) :
    L.TangentKernelAt w X' d τ.V = ⊥ := by
  obtain ⟨m, rfl, Z, τ₀, ht⟩ := ord_tan L K hl (w := w) k X hR hO
  have T := (K.tw O W L g κ hl).2.2 _ X X' τ
  have T₀ := (K.tw O W L g κ hl).2.2 _ X Z τ₀
  obtain ⟨θ, -, lθ, -, eF, eV⟩ := T.2.2.2.2.1 Z τ₀
  obtain ⟨θ', -, -, -, eF', -⟩ := T₀.2.2.2.2.1 X' τ
  obtain ⟨dZ⟩ := lie_ex Z.X
  obtain ⟨d₀⟩ := lie_ex X.X
  obtain ⟨A, hA⟩ := exists_isDifferential₂ d dZ θ
  obtain ⟨B, hB⟩ := exists_isDifferential₂ dZ d θ'
  obtain ⟨E, hE⟩ := exists_isDifferential₂ dZ d₀ τ₀.V
  have hid : Hom.comp θ' θ = Hom.id X'.X := cancel (isLinearQuasiInvertible_frobenius L K hl τ).2 (by rw [Hom.comp_assoc, eF, eF', Hom.id_comp])
  have hD : Lie.IsDifferentialOf d d₀ τ.V (E ∘ₗ A) := eV ▸ isDifferential_comp₃ hA hE
  have hI : Lie.IsDifferentialOf d d (Hom.id X'.X) (B ∘ₗ A) := hid ▸ isDifferential_comp₃ hA hB
  refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
  obtain ⟨h1, h2⟩ := (mem_tan L hD w v).1 hv
  have h3 : A v ∈ L.TangentKernelAt w Z dZ τ₀.V := (mem_tan L hE w (A v)).2 ⟨lie_map L hl hA lθ w h1, h2⟩
  rw [ht dZ] at h3
  have e := LinearMap.congr_fun (isDifferential_unique₃ hI (isDifferential_id₂ d)) v
  simpa [(Submodule.mem_bot κ).1 h3] using e.symm
end IwahoriModel.ModuliPoints.VerschiebungNilpotence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel.ModuliPoints.OrdinarityUnderIsogeny
open _root_.IwahoriModel _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.PlacesAboveResidueChar _root_.IwahoriModel.OrderActionQuasiInverse _root_.IwahoriModel.IsogenyDegreeFrobenius _root_.IwahoriModel.PointsAtPlaceDichotomy _root_.IwahoriModel.ModuliPoints.TwistFrobeniusVerschiebung _root_.IwahoriModel.ModuliPoints.OrdinaryEtalePointCount _root_.IwahoriModel.ModuliPoints.VerschiebungNilpotence
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]
theorem app_mul (X : AbelianSchemeWithAction O κ g) (r : ℕ) (x : X.X.P κ) : Hom.app (L.mul X r) _ x = L.l ^ r • x := nsmul_id_apply_point _ x
variable (K : LocalIsogenyCalculus)
include K
variable {X Y : AbelianSchemeWithAction O κ g}
theorem finite_kernelAt_points {f : Hom X.X Y.X} (hq : IsLinearQuasiInvertible f) (w : W) : Finite {x // L.KernelAtPlace w f κ x} := by
  obtain ⟨d, hd⟩ := exists_degreeAt₂ L K w f hq
  exact (K.fs κ g X.X (Classical.choice (lie_ex X.X)) _ _ hd).2.1
theorem lift_pt {w : W} {m : ℕ} {y : X.X.P κ} (hy : L.KernelAtPlace w (L.mul X m) κ y) :
    ∃ z, L.KernelAtPlace w (L.mul X (m + 1)) κ z ∧ Hom.app (L.mul X 1) _ z = y := by
  obtain ⟨z₀, hz⟩ := pt_surj (L.mul X 1) (q_mul L X 1).2 y
  rw [app_mul, pow_one] at hz
  have hy1 : L.l ^ m • y = 0 := by rw [← app_mul]; exact hy.1
  obtain ⟨M, a, b⟩ := hy.2
  obtain ⟨a', b'⟩ := pow_annihilates_of_le L (show M ≤ M + m + 1 by omega) a b
  set n := M + m + 1 with hn
  have t0 : L.l ^ n • z₀ = 0 := by
    rw [hn, pow_succ, mul_smul, hz, pow_add, mul_smul, hy1, smul_zero]
  obtain ⟨c, hc⟩ := idem_dvd L w
  have p1 : L.IsPrimaryPoint X w (orderActionOnPoints X.i (L.e w ^ n) z₀) := by
    refine ⟨n, by rw [IsogenyPointLifting.orderActionOnPoints_eq_actHom, ← map_nsmul, t0, map_zero], ?_⟩
    rw [← pt_mul, show (1 - L.e w) ^ n * L.e w ^ n = c ^ n * ((L.l ^ n : ℕ) : O) by
      rw [← mul_pow, mul_comm (1 - L.e w), hc, mul_pow]; push_cast; ring]
    exact pt_kill X.i _ _ _ t0
  obtain ⟨b₁, a₁, c₁, he⟩ := exists_inverse_mod_pow_of_unitAt L (unitAt_pow L w (unitAt_idempotent L w) n) n
  have hact : orderActionOnPoints X.i (L.e w ^ n * b₁) y = y := by
    have h1 : orderActionOnPoints X.i ((L.l : O) ^ n * a₁) y = 0 := by
      have := pt_kill X.i a₁ (L.l ^ n) y a'
      rwa [show a₁ * ((L.l ^ n : ℕ) : O) = (L.l : O) ^ n * a₁ by push_cast; ring] at this
    have h2 : orderActionOnPoints X.i ((1 - L.e w) ^ n * c₁) y = 0 := by
      rw [mul_comm, pt_mul, b']; exact map_zero _
    rw [he, pt_add, pt_add, pt_one, h1, h2, add_zero, add_zero]
  have hcomm : ∀ (N : ℕ) (c : O) (x : X.X.P κ), N • orderActionOnPoints X.i c x = orderActionOnPoints X.i c (N • x) := fun N c x => by
    simp only [IsogenyPointLifting.orderActionOnPoints_eq_actHom, map_nsmul]
  have e1 : L.l • orderActionOnPoints X.i b₁ (orderActionOnPoints X.i (L.e w ^ n) z₀) = y := by
    rw [hcomm, hcomm, hz, ← pt_mul, mul_comm, hact]
  refine ⟨orderActionOnPoints X.i b₁ (orderActionOnPoints X.i (L.e w ^ n) z₀), ⟨?_, primaryAt_action_schemePoint L p1 b₁⟩, ?_⟩
  · rw [app_mul, pow_succ, mul_smul, e1, hy1]
  · rw [app_mul, pow_one, e1]
theorem card_succ (hR : L.HasHeightAndDimension X) (w : W) (m : ℕ) : Nat.card {x // L.KernelAtPlace w (L.mul X (m + 1)) κ x} =
    Nat.card {x // L.KernelAtPlace w (L.mul X 1) κ x} * Nat.card {x // L.KernelAtPlace w (L.mul X m) κ x} := by
  have f1 := finite_kernelAt_points L K (q_mul L X (m + 1)) w
  have f2 := finite_kernelAt_points L K (q_mul L X m) w
  obtain ⟨r, h1, h2⟩ := cnt (Hom.app (L.mul X 1) (spm (algebraMap κ κ))) (L.KernelAtPlace w (L.mul X (m + 1)) κ) ((isGrp_kernelAt L w _) κ).1
    ((isGrp_kernelAt L w _) κ).2
  have hp : ∀ x, L.KernelAtPlace w (L.mul X (m + 1)) κ x → L.KernelAtPlace w (L.mul X m) κ (Hom.app (L.mul X 1) _ x) := fun x hx =>
    ⟨by rw [app_mul, app_mul, pow_one, ← mul_smul, ← pow_succ, ← app_mul]; exact hx.1, primaryAt_map_of_orderLinear L (lin_mul L X 1) hx.2⟩
  rw [h1, (h2 _ hp).2 fun y hy => lift_pt L K hy]
  congr 1
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨?_, h.2⟩, h.1⟩⟩)
  have h' := h.1
  rw [app_mul, pow_one] at h'
  rw [app_mul, pow_succ, mul_smul, h', smul_zero]
theorem card_kernelAt_mul_pow (hR : L.HasHeightAndDimension X) (w : W) (m : ℕ) : Nat.card {x // L.KernelAtPlace w (L.mul X (m + 1)) κ x} =
    Nat.card {x // L.KernelAtPlace w (L.mul X 1) κ x} ^ (m + 1) := by
  induction m with
  | zero => rw [zero_add, pow_one]
  | succ m ih => rw [card_succ L K hR w, ih, pow_succ' _ (m + 1)]
theorem card_q {f : Hom X.X Y.X} (hq : IsLinearQuasiInvertible f) (w : W) (m : ℕ) : Nat.card {x // L.KernelAtPlace w (L.mul X m) κ x} ≤
    Nat.card {x // L.KernelAtPlace w f κ x} * Nat.card {x // L.KernelAtPlace w (L.mul Y m) κ x} := by
  have f1 := finite_kernelAt_points L K (q_mul L X m) w
  have f2 := finite_kernelAt_points L K (q_mul L Y m) w
  have f3 := finite_kernelAt_points L K hq w
  obtain ⟨r, h1, h2⟩ := cnt (Hom.app f (spm (algebraMap κ κ))) (L.KernelAtPlace w (L.mul X m) κ) ((isGrp_kernelAt L w _) κ).1 ((isGrp_kernelAt L w _) κ).2
  have hp : ∀ x, L.KernelAtPlace w (L.mul X m) κ x → L.KernelAtPlace w (L.mul Y m) κ (Hom.app f _ x) := fun x hx =>
    ⟨by rw [← Hom.comp_app, mul_left, Hom.comp_app, hx.1, map_zero], primaryAt_map_of_orderLinear L hq.1 hx.2⟩
  rw [h1]
  refine Nat.mul_le_mul (Nat.card_le_card_of_injective (fun x => ⟨x.1, x.2.2, x.2.1.2⟩) fun a b e => ?_) (h2 _ hp).1
  exact Subtype.ext (congrArg (fun z : {x // L.KernelAtPlace w f κ x} => z.1) e)
variable (hl : (L.l : κ) = 0)
include hl
theorem ordinary_of_quasiInvertible (hR : L.HasHeightAndDimension X) {w : W} {f : Hom X.X Y.X} (hq : IsLinearQuasiInvertible f) (hO : L.IsOrdinaryAtPlace₂ w X) : L.IsOrdinaryAtPlace₂ w Y := by
  have hRY := (rk_iff L K hl f hq).1 hR
  obtain ⟨e, he, hc⟩ := card_pow L K hl hRY w
  by_contra hn
  have he1 : e + 1 ≤ Rank.r := by
    by_contra h
    exact hn (by unfold SplitPlaceIdempotents.IsOrdinaryAtPlace₂; rw [hc, show e = Rank.r by omega])
  set c := Nat.card {x // L.KernelAtPlace w f κ x}
  have h := card_q L K hq w (c + 1)
  rw [card_kernelAt_mul_pow L K hR w c, card_kernelAt_mul_pow L K hRY w c, hc, show Nat.card {x // L.KernelAtPlace w (L.mul X 1) κ x} = L.l ^ Rank.r from hO] at h
  have lp := L.prime.pos
  have h2 : (L.l ^ (e + 1)) ^ (c + 1) ≤ c * (L.l ^ e) ^ (c + 1) :=
    (Nat.pow_le_pow_left (Nat.pow_le_pow_right lp he1) _).trans h
  have h3 : L.l ^ (c + 1) ≤ c := by
    have : (L.l ^ (e + 1)) ^ (c + 1) = L.l ^ (c + 1) * (L.l ^ e) ^ (c + 1) := by rw [pow_succ L.l e, mul_pow, mul_comm]
    rw [this] at h2
    exact Nat.le_of_mul_le_mul_right h2 (pow_pos (pow_pos lp _) _)
  have := Nat.lt_pow_self L.prime.one_lt (n := c + 1)
  omega
theorem ordinary_iff_of_quasiInvertible (hR : L.HasHeightAndDimension X) {w : W} {f : Hom X.X Y.X} (hq : IsLinearQuasiInvertible f) : L.IsOrdinaryAtPlace₂ w X ↔ L.IsOrdinaryAtPlace₂ w Y := by
  obtain ⟨ψ, N, hN, e⟩ := hq.2
  exact ⟨ordinary_of_quasiInvertible L K hl hR hq, ordinary_of_quasiInvertible L K hl ((rk_iff L K hl f hq).1 hR) (q_flip hN hq.1 e).1⟩
end IwahoriModel.ModuliPoints.OrdinarityUnderIsogeny
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel.ModuliPoints
open _root_.IwahoriModel _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.ModuliPoints.OrdinaryEtalePointCount _root_.IwahoriModel.ModuliPoints.VerschiebungNilpotence _root_.IwahoriModel.ModuliPoints.OrdinarityUnderIsogeny
theorem nilpotent_calculus_of_localIsogenyCalculus (K : IwahoriModel.LocalIsogenyCalculus) : IwahoriModel.NilCalc := by
  intro O _ _ _ _ _ W _ L g κ _ _ hl w X hR
  refine ⟨trivial, fun X' τ d => ⟨trivial, tan_bot L K hl hR τ d, trivial,
    fun hO T _ _ _ _ x ρ hx h0 => ord_F L K hl hR τ hO T x ρ hx h0⟩, card_pow L K hl hR w, trivial, trivial,
    fun Y f hq => ⟨trivial, ordinary_iff_of_quasiInvertible L K hl hR hq, trivial⟩, fun n X' τ hO d hn => ?_, trivial⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [tan_ord L K hl hR hO τ d, finrank_bot]
  exact Nat.zero_le _
end IwahoriModel.ModuliPoints
end
end
