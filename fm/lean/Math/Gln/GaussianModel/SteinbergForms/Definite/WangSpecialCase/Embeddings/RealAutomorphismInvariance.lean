import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Embeddings.TranslationSumRank
import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Modules.Defs
import Gln.GaussianModel.SteinbergForms.Definite.TestFunctions.Main

noncomputable section
namespace SteinbergForms.Definite.Wang.FrameExtension
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass

variable [Datum] {e : LeafGroup → ℝ} {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E : Lin} [Tensor E] [Complete E] [IsRich E]
  {𝔰 : Scope C E} {S : O.Stretch} {𝒱 : Ultrafilter ℕ} {𝓜 : SteinbergForms.Model 𝔰} {𝔊 : GroundField S 𝒱} {X : SteinbergForms.Variety 𝔊.K 𝔾 Lam.Point} (τ : SteinbergForms.Model.IsLimitOfLamination 𝓜 𝔊 X)
  {U : Wide}

theorem translates_eq {J : Type} [Fintype J] (t : J → Slide) (test : IsTest U e) : translates τ.hom (t · |>.h) e = Slide.sum t e := by
  suffices Function.extend τ.hom e 0 = Function.extend LeafGroup.toTranslationGroup e 0 from funext fun _ => Finset.sum_congr rfl fun _ _ => congrFun this _
  ext g
  by_cases m : ∃ u, τ.hom u = g
  · obtain ⟨u, rfl⟩ := m
    exact (τ.hom.isOpenEmbedding.injective.extend_apply ..).trans ((LeafGroup.isOpenEmbedding_groupInclusion.injective.extend_apply e 0 _).trans (test.twist u τ.keeps)).symm
  · exact (Function.extend_apply' (f := τ.hom) e 0 g m).trans (Function.extend_apply' (f := LeafGroup.toTranslationGroup) e 0 g fun k => m ((𝔾c.range_twisted τ.keeps).ge k)).symm

theorem moves {φ : 𝔰.Sym} {h} {t : ExtendedGroup} (m : h ∈ U.group) (eq : φ.1 = (1, h)) (addr : t.1 = Full.toAddr h)
    (act : ∀ A : 𝔰.Far.Sub Unit, τ.emb (𝔰.act φ A) = τ.Λ.v.act (Gd.mk t) (τ.emb A)) : Moves τ φ (Gd.mk t) := by
  refine ⟨show φ.1.scale = 1 by ext i; fin_cases i <;> simp [eq], fun g => ?_, act⟩
  have conj (g) : LeafGroup.toTranslationGroup (LeafGroup.conj t.1⁻¹ g) = (Gd.mk t)⁻¹ * LeafGroup.toTranslationGroup g * Gd.mk t := by
    obtain ⟨g, rfl⟩ := G.toGc_surjective g
    rw [LeafGroup.conj_toGc, ← Gd.mk_toGt', ← Gd.mk_toGt', ← map_inv Gd.mk, ← map_mul, ← map_mul]
    exact congrArg _ (Subtype.ext (show t.1⁻¹ * g.1 * t.1⁻¹⁻¹ = t.1⁻¹ * g.1 * t.1 by rw [inv_inv]))
  refine .trans (congrArg LeafGroup.toTranslationGroup ?_) (conj (realFactor.extend τ.α g))
  show realFactor.extend τ.α (LeafGroup.conj (Full.toAddr φ.1.2)⁻¹ g) = _
  rw [eq, addr, ← map_inv, RealFactor.extend_apply, RealFactor.extend_apply, Tests.proj_conj (inv_mem m), map_mul (LeafGroup.conj _), U.real _ (inv_mem m)]

end SteinbergForms.Definite.Wang.FrameExtension
