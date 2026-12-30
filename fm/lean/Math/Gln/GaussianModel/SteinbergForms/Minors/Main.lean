import Gln.GaussianModel.SteinbergForms.Minors.PairingRank.ClassCountBound
import Gln.GaussianModel.SteinbergForms.Minors.PairingRank.TwoLegFlows
import Gln.GaussianModel.SteinbergForms.Minors.Modules.Main
import Gln.GaussianModel.SteinbergForms.Minors.MatchingRelation
import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.ValuedFields.Adic
import Gln.GaussianModel.SteinbergForms.Descent.Classes.Defs
import Gln.GaussianModel.SteinbergForms.Model.FrameLimits
import Gln.GaussianModel.SteinbergForms.Cycles.PointAxioms.Lamination
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.SmoothRestriction
import Gln.GaussianModel.SteinbergForms.Minors.Modules.LaminationExtensions
import Gln.GaussianModel.SteinbergForms.Minors.FiniteRank.Main

noncomputable section
namespace SteinbergForms.Minors
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms Filter MeasureTheory SteinbergForms.Variety Modules
open SteinbergRankThree (AdicField KeepsRanks)

variable {r : ℕ} {c : Equiv.Perm (Fin r) → ℝ}

variable [Datum] {e : LeafGroup → ℝ}

theorem Modules.Over.alwaysObeys {σ : Scale} {K Ω : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type}
    [MulAction 𝔾c P] {S : SteinbergForms.Variety Ω 𝔾c P} [S.Smooth] (O : Modules.Over K S) (adic : SteinbergRankThree.Picard.Adic O.ext.emb) {α m} (f : O.f = 𝔾c.incl.twist α m)
    (int : Integrable e) (h : Relates e c) : S.ground.AlwaysObeys (e ∘ α) (crossing c) :=
  Ground.alwaysObeys_of_powers (m.integrable_comp_of_integrable int) fun _ W _ _ b => (sum_crossing _).trans <|
    Over.obeys { O with ext := W.ext.comp O.ext } (adic.flat (τ := W.ext.emb) (W.emb_eq ▸ .diagonal _)) f int h (b.mono (Ground.le_ground _) le_rfl)

variable {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] [Legs.Claims O.W] {C : TrueCover O} [C.Large] {E : Lin} [Tensor E] [Complete E] [IsRich E]
  {𝔰 : Scope C E} {S : O.Stretch} {𝒱 : Ultrafilter ℕ} {𝓜 : Model 𝔰} {𝔊 𝔊' : GroundField S 𝒱} {X : SteinbergForms.Variety 𝔊.K 𝔾 Lam.Point} (τ : Model.IsLimitOfLamination 𝓜 𝔊 X)

variable (C X) in
structure IsApt : Prop where
  frames : X.frames = Lam.frames 𝔊.K
  roomy : Roomy X.toFrames
  scalars : X.toFrames.Original
  joinable : 𝔊.AbsoluteConstantsInExtension
  keeps : KeepsRanks (fun A => 𝔊.point A) (S.stretchRankTests C.N)

theorem integrable_twist (h : Integrable e) : Integrable (e ∘ realFactor.extend τ.α) :=
  ((realFactor.keeps_extend _ τ.keeps).measurePreserving realFactor.isCompact_rotations _).integrable_comp_of_integrable h

theorem eventually_isApt (𝔊 : GroundField S 𝒱) : ∀ᶠ V in (nhds (1 : 𝔾)).smallSets, ∀ᶠ b : ℝ in atTop, ∀ X : SteinbergForms.Variety 𝔊.K 𝔾 Lam.Point,
    X.toFrames = ⟨Lam.frames 𝔊.K, b, V⟩ → 𝔊.AbsoluteConstantsInExtension → KeepsRanks (fun A => 𝔊.point A) (S.stretchRankTests C.N) → IsApt C X :=
  ((eventually_roomy 𝔊.K).and (Scalar.eventually_original 𝔊.K)).mono fun _ h => (h.1.and h.2).mono fun _ h _ e => .mk congr(($e).frames) (e ▸ h.1) (e ▸ h.2)

variable (apt : IsApt C X)
include apt

theorem IsApt.obeysOver {N : Lin} [Tensor N] [Complete N] [IsRich N] {j : SitedFieldEmbedding 𝔊.K N} (adic : SteinbergRankThree.Picard.Adic j) (int : Integrable e) (h : Relates e c) :
    𝓜.v.toGround.ObeysOver (e ∘ realFactor.extend τ.α) (crossing c) ((𝔰.const.transfer ((j.upow _).comp τ.const)).restrict 𝓜.const_eq.le) := by
  have := Smooth.of_scalars apt.scalars
  have small : τ.Λ.L.nhd ⊆ τ.hom.range := τ.Λ.limitOf.nhd_eq ▸ τ.subset
  obtain ⟨g, eq⟩ := τ.exists_hom small
  obtain ⟨V, a, a₁, -, a₂, a₃, -⟩ := (τ.hom.variety X.full τ.subset).exists_map j
  obtain ⟨W, b, b₁, -, b₂, b₃, -⟩ := (τ.hom.variety τ.Λ.L small).full.exists_map (j.upow _)
  have v := (a.target_like a₃.le).trans (τ.hom.variety_like _ τ.subset X.full_like)
  have w := ((b.target_like b₃.le).trans (full_like _)).trans (τ.hom.variety_like _ τ.subset τ.Λ.limitOf.like)
  have := Like.smooth v; have := Like.smooth w
  let i : (τ.hom.variety X τ.subset).Ext (τ.hom.variety X.full τ.subset) :=
    { Ext.refl (τ.hom.variety X τ.subset) with bound_eq := rfl, nhd_eq := rfl, mem m := Set.image_mono X.subset_full m }
  have adic := Over.alwaysObeys ⟨τ.hom, X, apt.frames, τ.subset, apt.roomy, a.comp i⟩
    (show SteinbergRankThree.Picard.Adic a.emb from a₁ ▸ adic)
    (m := (realFactor.keeps_extend _ τ.keeps).measurePreserving realFactor.isCompact_rotations _) rfl int h
  refine ⟨_, _, W, ((b.toHom _).comp g (by rw [← b.bound_eq, w.bound_eq, τ.like.bound_eq]) (one_mul _).symm).codRestrict _ le_top
    (Set.image_subset_iff.2 fun _ m => b.mem (g.mem m)), ‹_›,
    w.bound_eq.trans τ.like.bound_eq.symm, w.nhd_eq.trans τ.like.nhd_eq.symm,
    alwaysObeys_of_limits (𝒰 := hyperfilter ℕ) (W := W) adic (integrable_twist τ int) Model.ratio_pos (Like.smooth w)
      (w.bound_eq.trans v.bound_eq.symm) (w.nhd_eq.trans v.nhd_eq.symm) (b.ground ((Ext.ofFull _).ground (ground _))) ?_, fun m => ?_⟩
  · rintro _ ⟨_, ⟨_, ⟨U, m, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨T, m, l⟩ := τ.Λ.limits.le m
    refine ⟨_, fun i => a.mem ⟨_, m i, rfl⟩, ?_⟩
    rw [a₂, b₂]
    exact Frame.IsLim.isLim_map_ultrapower (T := fun i => τ.hom.frame (T i)) (U := τ.hom.frame U) ⟨l.width, l.sites, l.space, fun x ψ =>
      (l.K x (τ.hom.push ψ)).trans (by simp only [OpenHom.frame_K, OpenHom.push_scale]; rfl)⟩ j
  · obtain ⟨A, rfl⟩ := 𝔰.const.range_apply.1 (𝓜.const_eq.le m)
    exact congr(b.emb $(eq A)).trans (.trans (b₁ ▸ rfl) (𝔰.const.transfer_apply ((j.upow _).comp τ.const) (X := A)).symm)

theorem IsApt.exists_relation (h : IsFinite e) : ∃ r > 0, ∃ c : Equiv.Perm (Fin r) → ℝ, c ≠ 0 ∧ ∀ T : Legs.Tower C.N,
    ∃ (N : Lin) (_ : Tensor N) (_ : Complete N) (_ : IsRich N) (i : SitedFieldEmbedding T.K N),
      𝓜.v.toGround.ObeysOver (e ∘ realFactor.extend τ.α) (crossing c) (i.compPartialFieldEmb (Descent.atLegs 𝓜 T.legs)) := by
  obtain ⟨r, pos, c, n, rel⟩ := h.exists_relation
  refine ⟨r, pos, c, n, fun T => ?_⟩
  obtain ⟨𝔊', ⟨j⟩, ⟨k⟩⟩ := apt.joinable T.absolute
  have int := integrable_twist τ h.1
  have aut (s) : (𝔰.functions.scaling (𝔰.Fr s)).aut = .refl _ := DFunLike.ext _ _ (𝔰.functions.aut_Fr s)
  obtain ⟨i, eq⟩ := exists_tower_emb T (j := k.emb) (ξ := 𝔊'.leg C.N) ⟨𝔊'.keepsRanks_leg_farTests (j.keepsRanks apt.keeps),
    fun _ _ _ n => (𝔊'.leg_neutral _ n).trans (k.emb_base n).symm⟩ (Model.tendsto_leg τ.γ) ((tendsto_real_remote _).comp Model.tendsto_log)
  have adic := Absolute.Valued.adic_of_valued j.isScalingEmbedding₂
  refine ⟨_, _, _, _, i, (((apt.obeysOver τ adic h.1 rel).limit int (hyperfilter ℕ) (fun n => 𝓜.sym (𝔰.Fr ![.log (n + 1), 0])) fun _ => aut _).limit int (hyperfilter ℕ)
    (fun n => 𝓜.sym (𝔰.Fr ![0, .log (n + 1)])) fun _ => aut _).congr fun {ι _ _} m => ?_⟩
  obtain ⟨A, rfl⟩ := 𝔰.const.range_apply.1 (𝓜.const_eq.le m)
  have sym (φ) (A : E.Sub ι) : (𝓜.sym φ).emb (𝔰.const A) = 𝔰.const (𝔰.base φ.1.1 A) :=
    (𝓜.sym_emb φ (𝓜.const_eq.ge (𝔰.const.range_self A))).trans (𝔰.act_const ..)
  rw [SitedFieldEmbedding.compPartialFieldEmb_apply, Descent.atLegs_const, eq]
  refine congrArg (ulim (ι := ι) _) (funext fun b => congrArg (ulim (ι := ι) _) (funext fun a => ?_))
  simp only [PartialFieldEmb.comp_apply]
  have (B : (LegField C.N).Sub ι) : HasLim fun i : ℕ => 𝔊.leg C.N (Legs.germ B (τ.γ * C.Z.real (.log (i + 1)))) :=
    HasLim.of_imp (ι := ι) (K := fun _ => O.L) (fun i : ℕ => Legs.germ B (τ.γ * C.Z.real (.log (i + 1)))) fun _ _ => (𝔊.leg C.N).on (Legs.germ_mem ..)
  rw [sym, sym]
  refine (𝔰.const.transfer_apply ((j.emb.upow _).comp τ.const)).trans ?_
  rw [SitedFieldEmbedding.comp_apply, τ.reduces _ _ (fun _ => Legs.germ_mem ..) (Legs.tends_germ _ (Model.tendsto_leg _))]
  simp [𝔰.incl_base, show ∀ B : O.L.Sub ι, j.emb (𝔊.leg C.N B) = 𝔊'.leg C.N B from fun _ => j.map_hat _]

theorem IsApt.finiteRank (h : IsFinite e) : Descent.FiniteRank 𝓜 (e ∘ realFactor.extend τ.α) := by
  have := Smooth.of_scalars apt.scalars
  have := τ.like.smooth
  obtain ⟨_ | r, ⟨⟩, c, n, k⟩ := apt.exists_relation τ h
  all_goals exact ⟨_, fun T => let ⟨_, _, _, _, _, k⟩ := k T; k.flatRankLe (integrable_twist τ h.1) n⟩

end SteinbergForms.Minors
