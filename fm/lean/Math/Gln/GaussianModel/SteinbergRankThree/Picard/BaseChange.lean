import Gln.GaussianModel.SteinbergRankThree.Picard.ClassTypes
import Gln.GaussianModel.SteinbergRankThree.Picard.BaseChange.Classes
import Gln.GaussianModel.SteinbergRankThree.Picard.BaseChange.Limits
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Limit.FrameLimits
import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.FullFrames
import Gln.GaussianModel.SteinbergRankThree.Descent.Recurrence.DistantTranslates

namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass RankTwoForms Picard Hodge Filter

variable [Datum] {σ : Scale} {K k : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [Tensor k] [Complete k] [IsRich k] {Z : GaussianFoundations.Flow} {W : Weil Z}
  {ρ : Action Z k} {𝓜 : Model W ρ} {ξ : SitedFieldEmbedding k K} {𝒰 : Ultrafilter ℕ} {s : ℕ → ℝ}

theorem Base.LaminationFrames.exists_rescaling_limit_map (L : 𝓜.base.LaminationFrames ξ) {B : 𝓜.base.Over} (adic : B.Adic ξ) (top : Tendsto s 𝒰 atTop) {C : 𝓜.base.Over}
    (f : (𝓜.base.extend (SitedFieldEmbedding.ulim 𝒰 fun n => B.base.comp (ρ (Z.real (s n))))).Hom C) (flat : FlatExt f.emb) :
    ∃ (A : Base 𝔾) (T : Picard.RescaledFrameLimit K 𝒰 A.v) (j : SitedFieldEmbedding (FieldUltrapower 𝒰 K) A.k) (φ : C.SurfaceClass → A.SurfaceClass), AdicOver 𝒰 j ∧ T.j = A.const.comp j ∧
      (∀ y, C.IsTrue y → A.IsTrue (φ y)) ∧ ∀ g y z, C.IsTrue y → C.IsTrue z → φ y ⬝ A.act g (φ z) = y ⬝ C.act g z := by
  let t (n) := Real.exp (max (s n) 0)
  have one (n) : 1 ≤ t n := Real.one_le_exp le_sup_right
  obtain ⟨S, b, n, frames⟩ := Lam.exists_limit 𝒰 L.label L.frames_eq L.boxed one
  obtain ⟨g, emb⟩ := Surface.Ground.exists_limit_hom S.full (t := t) (fun n => L.hom.comp (𝓜.sym (W.Fr (max (s n) 0))) le_rfl (one_mul _).symm)
    (fun _ => Weil.scale_Fr _) (fun _ => Weil.aut_Fr _) (fun _ => Weil.app_Fr _) L.boxed.full L.bound_eq L.nhd_eq fun T U m h =>
      (h.exists_original (s := L.S.frames) (Real.tendsto_exp_atTop.comp (tendsto_atTop_mono (fun _ => le_sup_left) top)) m
        (L.frames_eq ▸ Lam.exists_full K)).imp fun _ => And.imp_left (frames.ge ·)
  obtain ⟨F, _, _, _, j, i, adic, base⟩ := adic
  obtain ⟨E, _, _, _, l, r, comm, flat⟩ := exists_amalgam flat (i.upow 𝒰)
  obtain ⟨A, e, h, φ, flat', eq, onto, t', dot⟩ := S.exists_base C g (b.trans L.bound_eq.symm) (r.comp (j.upow 𝒰)) l fun X => by
    have term (n) : L.hom.emb ((𝓜.sym (W.Fr n)).emb (𝓜.const X)) = ξ.comp (ρ (Z.real n)) X := by
      rw [𝓜.sym_emb _ (𝓜.const_eq.ge (𝓜.const.range_self X)), 𝓜.act_const, Weil.Fr_fst]; exact L.hom_emb _
    rw [← f.comm, emb]
    refine congr($comm _).trans (congrArg (r ·) ?_)
    simp only [PartialFieldEmb.ultralimit_apply, Surface.Ground.Hom.comp_emb, term]
    change i.upow 𝒰 (SitedFieldEmbedding.ulim 𝒰 _ X) = j.upow 𝒰 _
    rw [SitedFieldEmbedding.ultralimit_apply]
    exact (SitedFieldEmbedding.uprod_ultralimit ..).trans (.trans (ultralimit_congr₄ ((top.eventually_ge_atTop 0).mono fun n p => by rw [max_eq_left p]; exact congr($base _)))
      (SitedFieldEmbedding.uprod_ultralimit ..).symm)
  exact ⟨A, ⟨t, one, L.label, L.S, L.frames_eq, L.boxed, S, b, n, frames, A.const.comp (e.comp (r.comp (j.upow 𝒰))), h, eq, onto.le⟩, _, φ,
    ((adic.upow 𝒰).flat flat).flat flat', rfl, t', fun _ _ _ _ _ => dot ..⟩

end SteinbergRankThree.Descent
