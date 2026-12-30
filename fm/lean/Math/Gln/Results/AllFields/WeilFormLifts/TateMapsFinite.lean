import Gln.Results.AllFields.WeilFormLifts.Steps
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.InductionAndRestriction
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Topology

noncomputable section
namespace SectionsAndComplements.Close.Gr
open FunctorialLifts
open CharactersWithLocalConditions (Fld Qb)
open RamanujanSelberg (Pl)
open LocalCorrespondence (lf LF Pre Ext)
open WeilDeligneTheory (Pt weil)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate atPlace)

namespace FinMap
section
variable {x : LF} {pt : Pt} {c : pt.K ≃+* x.K} {ι : Qb →+* x.Kb} (h : Pre x pt c ι)
include h

theorem cont_iff (θ : x.W ≃* pt.W) (eq : ∀ w z, ι ((θ w : CharactersWithLocalConditions.G) z) = w.1.1 (ι z)) (deg : ∀ w, WeilDeligneTheory.deg pt.k pt.P (θ w) = LF.deg w)
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (f : pt.W →* H) : ContinuousOn f {g | (g : CharactersWithLocalConditions.G) ∈ WeilDeligneTheory.LocalInertiaGroup pt.k pt.P} ↔ Continuous fun w => f (θ w) := by
  obtain ⟨res, r, rc, rs⟩ := LocalCorrespondence.Fin0.dw1 x pt c ι h
  have e (w) : (θ w : CharactersWithLocalConditions.G) = res w.1.1 := AlgEquiv.ext fun z => ι.injective ((eq w z).trans (r _ z).symm)
  have i (w) : (θ w : CharactersWithLocalConditions.G) ∈ WeilDeligneTheory.LocalInertiaGroup pt.k pt.P ↔ w.1.2 = 1 := (weil.ker pt _ (θ w).2).1.symm.trans (by rw [deg]; rfl)
  refine ⟨fun k => continuous_of_continuousAt_one (f.comp θ.toMonoidHom) ?_, fun k => ?_⟩
  · have t : Continuous θ := continuous_induced_rng.2 ((continuous_subtype_val.comp (rc.comp (continuous_fst.comp continuous_subtype_val))).congr fun w => (e w).symm)
    exact (k.comp (s := {w : x.W | w.1.2 = 1}) t.continuousOn fun w m => (i w).2 m).continuousAt
      (((isOpen_discrete {1}).preimage (continuous_snd.comp continuous_subtype_val)).mem_nhds rfl)
  · have t : Continuous fun g : pt.W => (res.symm ⟨g, (weil.le pt).2 g.2⟩, (1 : Multiplicative ℤ)) := (rs.comp (continuous_subtype_val.subtype_mk _)).prodMk continuous_const
    have s : ContinuousOn θ.symm {g | (g : CharactersWithLocalConditions.G) ∈ WeilDeligneTheory.LocalInertiaGroup pt.k pt.P} := IsInducing.subtypeVal.continuousOn_iff.2 (t.continuousOn.congr (θ.surjective.forall.2 fun w m =>
      (congrArg Subtype.val (θ.symm_apply_apply w)).trans (Prod.ext (res.eq_symm_apply.2 (Subtype.ext (e w).symm)) ((i w).1 m))))
    exact (k.comp_continuousOn s).congr fun g _ => congrArg f (θ.apply_symm_apply g).symm

theorem exists_point {K : Type} [Field K] [NumberField K] (i : K →+* Qb) (u : Pl K) (e : Ext x (lf u)) (he : ∀ y, e.b (ι (i y)) = algebraMap (lf u).K _ (algebraMap K _ y)) :
    ∃ (y : Pt) (τ : y.k ≃+* K) (c' : y.K ≃+* (lf u).K), y.P = pt.P ∧ (∀ b : y.k, i (τ b) = b) ∧ (∀ b, c' (algebraMap y.k _ b) = algebraMap K _ (τ b)) ∧ Pre (lf u) y c' (e.up ι) := by
  obtain ⟨L, _, τ, fit⟩ := exists_model i
  have ind (z : CharactersWithLocalConditions.Zb) : z ∈ pt.P ↔ spectralNorm (lf u).K (lf u).Kb (e.up ι z) < 1 := (h.ind z).trans (LocalCorrespondence.model_extension_aux_holds _ _ e _).symm
  have alg (b : L) : e.up ι b = algebraMap (lf u).K _ (algebraMap K _ (τ b)) := (congrArg (fun z => e.b (ι z)) (fit b).symm).trans (he _)
  have ov : pt.P.under (𝓞 L) = (AutomorphicRepresentationsGL.plE τ u).asIdeal := Ideal.ext fun b => (ind _).trans (.trans (Iff.of_eq (congrArg (· < 1)
    ((congrArg _ (alg b)).trans ((spectralNorm_extends _).trans ((AutomorphicRepresentationsGL.over_placeTransport τ u).norm b))))) (SymplecticTransfer.norm_toCompletion_lt_one_iff₂ b))
  exact ⟨⟨L, inferInstance, AutomorphicRepresentationsGL.plE τ u, pt.P, pt.max, ov⟩, τ, AutomorphicRepresentationsGL.completionTransportEquiv τ u, rfl, fit, AutomorphicRepresentationsGL.completionTransportEquiv_toV u,
    ⟨AutomorphicRepresentationsGL.norm_completionTransportEquiv u, (AutomorphicRepresentationsGL.over_placeTransport τ u).residue_card_eq_of_over.symm⟩, fun b => (alg b).trans (congrArg _ (AutomorphicRepresentationsGL.completionTransportEquiv_toV u b).symm), ind⟩
end

variable {a : LocalCorrespondence.ArtinMapFamily} {𝒲 : Candidate} {F : Type} [Field F] [NumberField F] {J : Qb ≃+* AlgebraicClosure F} {v : Pl F}

theorem mem_sub {c : AlgebraicClosure F →+* (lf v).Kb} {g : Weil 𝒲 J} {w : (lf v).W} (ga : ∀ z, c (gal g z) = w.1.1 (c z)) {K : Type} [Field K] [NumberField K] [Algebra F K] {t : Emb F K}
    {u : Pl K} {e : Ext (lf v) (lf u)} (he : ∀ y : K, e.b (c (t y)) = algebraMap (lf u).K _ (algebraMap K _ y)) {w'} (im : e.Im w' w) :
    g.1.2 ∈ 𝒲.sub (J.symm.toRingHom.comp t.toRingHom) := Subgroup.mem_iInf.2 fun y => J.eq_symm_apply.2 ((g.2 _).symm.trans ((congrArg g.1.1 (J.apply_symm_apply _)).trans
  (c.injective (e.b.injective ((congrArg e.b (ga (t y))).trans ((im _).trans (by rw [he, AlgEquiv.commutes]; exact (he y).symm)))))))

theorem conj (W : 𝒲.IsWeil) (c c' : AlgebraicClosure F →+* (lf v).Kb) (μ) (y : Weil 𝒲 J) (s : ∀ z, c' (gal y z) = c z) (H : IsFinMap a v c μ) :
    IsFinMap a v c' ((MulAut.conj y).toMonoidHom.comp μ) := by
  have s' (z) : c ((gal y)⁻¹ z) = c' z := (s _).symm.trans (congrArg c' ((gal y).apply_symm_apply z))
  refine ⟨(continuous_const.mul H.cont).mul continuous_const, fun w z => (s _).trans ((H.galois w _).trans (congrArg w.1.1 (s' z))), fun K _ _ _ t u e he w' w im => ?_⟩
  have he' (b : K) : e.b (c (act (gal y)⁻¹ t b)) = _ := (congrArg e.b (s' _)).trans (he b)
  refine .trans (congrArg Inv.inv (.trans (congrArg (𝒲.artin · _) (RingHom.ext fun b => ?_)) ((W.abelian K _).move y.1.2 _ (mem_sub (H.galois w) he' im)))) (H.artin K _ u e he' w' w im)
  exact J.symm_apply_eq.2 ((((gal y).apply_symm_apply _).symm.trans (congrArg y.1.1 (J.apply_symm_apply _).symm)).trans (y.2 _))

theorem words (mv : St_move) (A : LocalCorrespondence.IsArt a) (W : 𝒲.IsWeil) {pt : Pt} {σ : pt.k ≃+* F} (l : Lies σ J) {c ι} (h : Pre (lf v) pt c ι) (θ : (lf v).W ≃* pt.W)
    (eq : ∀ w z, ι ((θ w : CharactersWithLocalConditions.G) z) = w.1.1 (ι z)) (deg : ∀ w, WeilDeligneTheory.deg pt.k pt.P (θ w) = LF.deg w) (μ₀ : pt.W →* WeilForm.Weil 𝒲 pt.k) (μ : (lf v).W →* Weil 𝒲 J)
    (m : ∀ w, μ w = eqv 𝒲 l (μ₀ (θ w))) : WeilForm.IsFinMap pt.P μ₀ ↔ IsFinMap a v (ι.comp J.symm.toRingHom) μ := by
  have m₂ (w) : (μ w).1.2 = μ₀ (θ w) := congrArg (·.1.2) (m w)
  have co := (cont_iff h θ eq deg μ₀).trans (((eqv 𝒲 l).toHomeomorph.comp_continuous_iff (f := fun w => μ₀ (θ w))).symm.trans (Iff.of_eq (congrArg Continuous (funext m).symm)))
  have ga (w z) : ι (J.symm (gal (μ w) (J z))) = ι (𝒲.gal (μ₀ (θ w)) z) := congrArg ι (J.symm_apply_eq.2 (((μ w).2 z).trans (by rw [m₂])))
  have gb (w z) : ι ((θ w : CharactersWithLocalConditions.G) z) = w.1.1 (ι (J.symm (J z))) := by rw [eq, J.symm_apply_apply]
  have im {y : LF} {z c'} {e : Ext (lf v) y} (h' : Pre y z c' (e.up ι)) (le : pt.IsLocalExtension z) (w' w) : e.Im w' w ↔ (θ w : CharactersWithLocalConditions.G) = (h'.toModel₂ LocalCorrespondence.Fin0.dw3).θ w' :=
    ((LocalCorrespondence.Fin0.exc WeilDeligneDictionary.Fin1.ovFact _ _ e (h.toModel₂ LocalCorrespondence.Fin0.dw3) (h'.toModel₂ LocalCorrespondence.Fin0.dw3) le fun _ => rfl).2.2.2 w' w).trans
      (Eq.congr_left (AlgEquiv.ext fun z => ι.injective (((h.toModel₂ LocalCorrespondence.Fin0.dw3).eq w z).trans (eq w z).symm)))
  have ar := LocalCorrespondence.Fin0.artin_reciprocity_aux_holds WeilDeligneDictionary.Fin1.ovFact a A
  refine ⟨fun H => ?_, fun H => ⟨co.2 H.cont, θ.surjective.forall.2 fun w => AlgEquiv.ext fun z => ι.injective ((ga w z).symm.trans ((H.galois w _).trans (gb w z).symm)), fun y => θ.surjective.forall.2 fun w g le p e₀ => ?_⟩⟩
  · have G (w) : ∀ z, ι (J.symm (gal (μ w) z)) = w.1.1 (ι (J.symm z)) := J.surjective.forall.2 fun z => (ga w z).trans (by rw [H.gal, gb])
    refine ⟨co.1 H.cont, G, fun K _ _ _ t u e he w' w i => ?_⟩
    obtain ⟨y, τ, c', p, fit, comm, h'⟩ := exists_point h (J.symm.toRingHom.comp t.toRingHom) u e he
    have up (b : pt.k) : ((τ.symm (algebraMap F K (σ b)) : y.k) : Qb) = b :=
      (fit _).symm.trans (J.symm_apply_eq.2 ((congrArg t (τ.apply_symm_apply _)).trans ((t.commutes _).trans (l b).symm)))
    have le : pt.k ≤ y.k := fun b n => (congrArg (· ∈ y.k) (up ⟨b, n⟩)).mp (Subtype.prop _)
    obtain ⟨κ, k₁, -, k₂, -⟩ := mv K y.k τ
    have e₁ : (J.symm.toRingHom.comp t.toRingHom).comp τ.toRingHom = LocalLanglandsTheory.inc y.k := RingHom.ext fit
    rw [artin, k₁ 𝒲 W _ _ (mem_sub (c := ι.comp J.symm.toRingHom) (G w) he i), e₁, ← map_inv, m₂, H.artin y _ _ le p ((im h' ⟨le, p.symm⟩ w' w).1 i)]
    exact k₂ _ _ c' h'.tp.cont comm _ _ (ar _ (h'.toModel₂ LocalCorrespondence.Fin0.dw3) w')
  · obtain ⟨e, h'⟩ := LocalCorrespondence.Fin0.up _ pt c ι y h ⟨le, p.symm⟩
    obtain ⟨w', rfl⟩ := (h'.toModel₂ LocalCorrespondence.Fin0.dw3).θ.surjective g
    let _ : Algebra F y.k := ((AutomorphicRepresentationsGL.incl le).comp σ.symm.toRingHom).toAlgebra
    let t : Emb F y.k := ⟨J.toRingHom.comp (LocalLanglandsTheory.inc y.k), fun b => (l (σ.symm b)).trans (congrArg _ (σ.apply_symm_apply b))⟩
    have e₁ : J.symm.toRingHom.comp t.toRingHom = LocalLanglandsTheory.inc y.k := RingHom.ext fun b => J.symm_apply_apply _
    have k := H.artin y.k t y.v e (fun b => (congrArg (fun z => e.b (ι z)) (J.symm_apply_apply _)).trans (h'.alg b)) w' w ((im h' ⟨le, p.symm⟩ w' w).2 e₀)
    rw [artin, e₁, m₂] at k
    exact k.trans (congrArg _ (Units.ext (ar _ (h'.toModel₂ LocalCorrespondence.Fin0.dw3) w')))
end FinMap

theorem s_finMap (mv : St_move) : St_finMap := fun _ _ _ L _ W _ _ _ _ v =>
  ⟨FinMap.conj W, fun _ _ σ l _ _ h θ _ => FinMap.words mv L.1 W (pt := WeilDeligneDictionary.ptOf σ v) l h θ⟩

end SectionsAndComplements.Close.Gr
