import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.StandardFlag
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.RelationCalculus
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.PointTransport
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open scoped Matrix
noncomputable section
namespace UnitaryCusps
namespace IsogenyKernelRecognition
open _root_.UnitaryShimuraModels (AbS Inv Sp spm tp IsOrderLinearHom SmallScheme₄ orderActionOnPoints)
open _root_.IwahoriModel.SG
open _root_.IwahoriModel.SG.Lvc
open _root_.UnitaryShimuraModels.Lvc hiding Mid kernelEq_of_admissible exists_level_of_admissible den_one eta_eq eta_tors exists_twist mem_polarisationKernel_marking_iff₂ torsion_of_mem_polarisationKernel₂ iso_iff_mid kottwitzCondition_of_iso₃ admissible_of_level mid_rel nsmul_inv rel_mid sim_one t_pos
open _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} {i : Lev D}

theorem mid_of_two {p : InfiniteLevelPoint D s} {u : NaiveModuliObject i Ω} {θ θ₂ : Hom p.X u.X} (h : _root_.IwahoriModel.IsogenyCorrespondence.IsLevelImageBy i p u θ)
    (h₂ : _root_.IwahoriModel.IsogenyCorrespondence.IsLevelImageBy i p u θ₂) (ψ : Hom u.X p.X) (k₁ : Hom.m ψ ≫ Hom.m θ₂ = 𝟙 _) (k₂ : Hom.m θ₂ ≫ Hom.m ψ = 𝟙 _) :
    Mid i p p (Hom.comp ψ θ) := by
  obtain ⟨hθ, hl, hp, h1, h2⟩ := h
  obtain ⟨hθ', hl', hp', h1', h2'⟩ := h₂
  have hL : Inv u.u.pol := u.u.pol_isInvertible
  replace hp := ((lIso_pb_iff_pbc_cl_eq hL (invertible_tensorPower p.inv _)).1 hp).trans (cl_tensorPower p.inv _ _)
  replace hp' := ((lIso_pb_iff_pbc_cl_eq hL (invertible_tensorPower p.inv _)).1 hp').trans (cl_tensorPower p.inv _ _)
  rw [isOrderLinearHom_iff] at hl hl'
  simp only [_root_.UnitaryShimuraModels.RosatiCalculusLemmas.specMap_algebraMap_eq_id₂, Category.id_comp] at h1 h2 h1' h2'
  have e : Hom.m (Hom.comp ψ θ) ≫ Hom.m θ₂ = Hom.m θ := by
    rw [Hom.comp_m, Category.assoc, k₁, Category.comp_id]
  have : IsIso (Hom.m ψ) := ⟨⟨Hom.m θ₂, k₁, k₂⟩⟩
  refine ⟨by rw [Hom.comp_m]; infer_instance, isOrderLinearHom_iff.2 fun b => ?_, ?_,
    fun j => Subtype.ext ?_, fun j => Subtype.ext ?_⟩
  · rw [← cancel_mono (Hom.m θ₂), Category.assoc, Category.assoc, hl', e, reassoc_of% e, hl]
  · rw [← hp', picPullback_comp, e, hp]; exact hp'.symm
  · rw [← cancel_mono (Hom.m θ₂), Hom.app_val, Category.assoc, e, h1, h1']
  · rw [← cancel_mono (Hom.m θ₂), Hom.app_val, Category.assoc, e, h2, h2']

theorem mid_rel' [IsAlgClosed Ω] [CharZero Ω] {p p' : InfiniteLevelPoint D s} {α : Hom p.X p'.X} (h : Mid i p p' α) :
    ∃ a ∈ i.K, Rel a p p' ∧ ∀ y, Hom.app α _ (p.μ.η (a • y)) = p'.μ.η y := by
  obtain ⟨hα, l, q, a1, a2⟩ := h
  have q' : cl _ (invertible_tensorPower p.inv i.t) = cl _ (invertible_tensorPower (invertible_pullback (Hom.m α) p'.inv) i.t) := by
    rw [cl_tensorPower p.inv, cl_tensorPower (invertible_pullback _ p'.inv), cl_pullback₂ _ p'.inv, ← map_nsmul, q]
  obtain ⟨ε⟩ := cl_eq.1 q'
  obtain ⟨A, hA⟩ := exists_A D.Λ ((Hom.app α _).comp p.μ.η) p'.μ.η (fun b x => orderActionOnPoints p'.i b x)
    (fun y => (map_eq_zero_iff _ (app_inj α _)).trans (p.μ.ker y)) p'.μ.ker
    (fun b y => (congrArg (Hom.app α _) (p.μ.lin b y)).trans (app_orderActionOnPoints l b _)) p'.μ.lin
    (fun y => by
      obtain ⟨m, hm, hy⟩ := D.tors y
      obtain ⟨x, hx⟩ := app_surj α _ (p'.μ.η y)
      obtain ⟨z, rfl⟩ := p.μ.surj x m hm (app_inj α _ (by rw [map_nsmul, hx, eta_tors _ hy, map_zero]))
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
      app_inj α _ (by rw [map_nsmul, e, eta_tors _ hy, map_zero])
    have t2 : ∀ {z}, m • p.μ.η z = 0 → m • z ∈ D.Λ := fun hz => by rwa [← map_nsmul, p.μ.ker] at hz
    have w := hw' m y y' hm hy hy'
    rw [← e, ← e', ← hv] at w
    have := (W.existsUnique_weilPairing_value p.inv hm (t1 hy e) (t1 hy' e')).unique (hw m z z' hm (t2 (t1 hy e)) (t2 (t1 hy' e')))
      (W.weilPairing_of_tensorPower_iso (invertible_pullback _ p'.inv) p.inv hm (t_pos i) ε (t1 hy e) (t1 hy' e') (W.pb α (t1 hy e) w))
    have := hζ (Units.ext this)
    rw [one_mul] at this
    exact this
  have fix : ∀ y, Hom.app α _ (p.μ.η y) = p'.μ.η y → δ • y - y ∈ D.Λ := fun y e =>
    (Submodule.Quotient.eq _).1 ((d2 y).trans ((hA y y).2 e))
  refine ⟨δ, ⟨d1, fun j => fix _ (a1 j), fun j => fix _ (a2 j)⟩, ⟨1, i.t, i.t, α, one_pos, t_pos i, t_pos i, l, ?_,
    fun y => ?_⟩, fun y => (hA _ _).1 (d2 y).symm⟩
  · rw [sameCl_iff_mum_cl_eq (invertible_tensorPower (invertible_pullback _ p'.inv) _) (invertible_tensorPower p.inv _), q']
  · rw [one_smul]; exact (hA _ _).1 (d2 y).symm

theorem marking_unique_on_torsion (hR : RelCalc) [IsAlgClosed Ω] [CharZero Ω] {p : InfiniteLevelPoint D s} {u : NaiveModuliObject i Ω} {θ θ₂ : Hom p.X u.X}
    (h : _root_.IwahoriModel.IsogenyCorrespondence.IsLevelImageBy i p u θ) (h₂ : _root_.IwahoriModel.IsogenyCorrespondence.IsLevelImageBy i p u θ₂) (y : D.V) :
    Hom.app θ _ (p.μ.η y) = Hom.app θ₂ _ (p.μ.η y) := by
  have := h₂.1
  obtain ⟨ψ, hψ⟩ := exists_inv θ₂
  have k₁ : Hom.m ψ ≫ Hom.m θ₂ = 𝟙 _ := by simp [hψ]
  have k₂ : Hom.m θ₂ ≫ Hom.m ψ = 𝟙 _ := by simp [hψ]
  obtain ⟨a, ha, r, e⟩ := mid_rel' (mid_of_two h h₂ ψ k₁ k₂)
  have a1 : a = 1 := (hR k D Ω s).2.2.2.2.2 i a p ha r
  subst a1
  have e1 := e y
  rw [one_smul, Hom.comp_app] at e1
  have kk : ∀ {Z : SmallScheme₄} (t : Z ⟶ Sp Ω) (x : u.X.Pt t), Hom.app θ₂ t (Hom.app ψ t x) = x := fun t x =>
    Subtype.ext (by simp [hψ])
  conv_rhs => rw [← e1]
  rw [kk]

section
open _root_.IwahoriModel
variable {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E} {L : SplitPlaceIdempotents D.O D.I} {w : D.I}
theorem ker_lat (lw : PELLocalDataAtPlace D L w v) (δ : LocalGL₃ v) (y : VLf v) :
    L.l • (lw.inc δ)⁻¹ • lw.ι₁ y ∈ D.Λ ↔ (L.l : DefiniteUnitaryGroup.Ew E v) • y ∈ UnitarySimilitudeShimura.lat v (2 * Rank.r) δ := by
  have e : L.l • (lw.inc δ)⁻¹ • lw.ι₁ y = lw.ι₁ ((L.l : DefiniteUnitaryGroup.Ew E v) • ((δ⁻¹).val *ᵥ y)) + lw.ι₂ 0 + 0 := by
    rw [← map_inv, lw.inc₁, map_zero, add_zero, add_zero, ← map_nsmul, Nat.cast_smul_eq_nsmul]
  have i0 : IsIntegralLocalVector (0 : VLf v) := fun _ => by simp
  rw [e, lw.mem _ _ 0 (Submodule.zero_mem _)]
  simp only [i0, D.Λ.zero_mem, and_true, UnitarySimilitudeShimura.lat, Set.mem_ofPred_eq]
  constructor
  · intro h
    refine ⟨_, h, ?_⟩
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  · rintro ⟨z, hz, e⟩
    rw [← Matrix.mulVec_smul, e, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    exact hz
end

end IsogenyKernelRecognition
end UnitaryCusps

namespace UnitaryVanishing
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG _root_.IwahoriModel.IsogenyCorrespondence
open _root_.UnitaryCusps.IsogenyKernelRecognition (marking_unique_on_torsion ker_lat)

theorem kerPt_of (h : ModuliProblemHypotheses) : KerPt := by
  intro c a j J Ω _ _ _ s z u u' φ p θ h1 h4 hinj hR hθ δ hδ
  have hdis : IsUnit ((s.comp c.cx.s₀) c.cx.D.dis) := c.cx.ok.2.2.map s
  obtain ⟨d1, -, -, -, -, -⟩ := h.dict c.cx.k c.cx.D c.cx.i c.cx.L (c.w a) c.E (c.v a) (c.lw a) Ω (s.comp c.cx.s₀) j
    c.cx.hn c.cx.ht c.cx.hm hdis h1 h4
  have P := h.cjPts c.cx (c.w a) j J c.E (c.v a) (c.lw a) Ω s h1 h4 hinj
  have rc := h.relCalc c.cx.k c.cx.D Ω (s.comp c.cx.s₀)
  have ie : ∀ {x : Sp Ω ⟶ c.cx.S.X} {v₁ v₂ : NaiveModuliObject c.cx.i Ω}, c.cx.IsObjectAtPoint s x v₁ → c.cx.IsObjectAtPoint s x v₂ → v₁.Iso v₂ :=
    fun {x v₁ v₂} e e' => (c.cx.S.pt_iff s v₁ v₂).1 (Eq.trans (Eq.symm e) e')
  have mk : ∀ δ' p', IsPt J s ((c.lw a).inc δ') z p p' → ∃ θ', _root_.IwahoriModel.IsogenyCorrespondence.IsLevelImageBy c.cx.i p' u' θ' ∧
      ∀ y, Hom.app φ _ (Hom.app θ _ (p.μ.η ((c.lw a).inc δ' • y))) = Hom.app θ' _ (p'.μ.η (c.L.l • y)) := by
    rintro δ' p' ⟨-, u₁, u₁', φ₁, a₁, R₁⟩
    obtain ⟨ψ, a₂, R₂⟩ := CorrespondencePointTransport.move J (ie (J.at₂ hR) (J.at₂ R₁)) (ie (J.at₁ hR) (J.at₁ R₁)) a₁ R₁
    have e : φ = ψ := (J.eq_iff hR R₂).1 rfl
    subst e
    obtain ⟨θ₂, θ₂', b₂, b₂', f⟩ := a₂
    exact ⟨θ₂', b₂', fun y => by rw [marking_unique_on_torsion h.relCalc hθ b₂]; exact f y⟩
  have kr : ∀ δ' p', IsPt J s ((c.lw a).inc δ') z p p' → ∀ y : IwahoriModel.VLf (c.v a),
      (Hom.app φ _ (Hom.app θ _ (p.μ.η ((c.lw a).ι₁ y))) = 0 ↔
        (c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v a)) • y ∈ UnitarySimilitudeShimura.lat (c.v a) (2 * Rank.r) δ') := by
    intro δ' p' pt y
    obtain ⟨θ', b', f⟩ := mk δ' p' pt
    have := b'.1
    have e := f (((c.lw a).inc δ')⁻¹ • (c.lw a).ι₁ y)
    rw [smul_inv_smul] at e
    rw [e, ← ker_lat (c.lw a) δ' y, ← p'.μ.ker]
    exact map_eq_zero_iff _ (_root_.UnitaryShimuraModels.Lvc.app_inj θ' _)
  refine ⟨⟨fun ⟨p', pt⟩ => kr δ p' pt, fun hk => ?_⟩, mk δ⟩
  obtain ⟨δ', hδ', p', pt⟩ := (P δ hδ).2.2.2.1 z p ⟨u, ⟨θ, hθ⟩, J.at₂ hR⟩
  have k' := kr δ' p' pt
  have le : UnitarySimilitudeShimura.lat (c.v a) (2 * Rank.r) δ = UnitarySimilitudeShimura.lat (c.v a) (2 * Rank.r) δ' := by
    ext x
    have e := (hk ((c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v a))⁻¹ • x)).symm.trans (k' _)
    rwa [smul_inv_smul₀ (Nat.cast_ne_zero.2 c.lne)] at e
  have kk : δ⁻¹ * δ' ∈ IwahoriModel.KLf (c.v a) := UnitarySimilitudeShimura.CC.lat_inj le.symm
  obtain ⟨q', rq⟩ := h.act c.cx.k c.cx.D Ω (s.comp c.cx.s₀) p ((c.lw a).inc δ) hdis
  obtain ⟨z₂, pt₂, -⟩ := (P δ hδ).1 p q' rq
  have e := ((P δ hδ).2.2.2.2 δ' hδ' z₂ z p q' p p' pt₂ pt).2
    ⟨1, one_mem _, rc.1 p, by rw [mul_one, ← map_inv, ← map_mul]; exact (d1 _).2 kk⟩
  exact ⟨q', e ▸ pt₂⟩

end UnitaryVanishing
