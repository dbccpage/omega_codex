import Gln.GaussianModel.SteinbergForms.Model.Main
import Gln.GaussianModel.SteinbergForms.Model.Restriction.Descent

namespace SteinbergForms.Model.IsLimitOfLamination
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Motives Maass

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] [Legs.Claims O.W] {C : TrueCover O} [C.Large] {E : Lin} [Tensor E] [Complete E] [IsRich E]
  {𝔰 : Scope C E} {T : O.Stretch} {𝒱 : Ultrafilter ℕ} {𝓜 : SteinbergForms.Model 𝔰} {𝔊 : GroundField T 𝒱} {X : Variety 𝔊.K 𝔾 Lam.Point} (τ : IsLimitOfLamination 𝓜 𝔊 X)

theorem exists_hom (n) : ∃ g : 𝓜.v.toGround.Hom (τ.hom.variety τ.Λ.L n).full.ground, ∀ {ι : Type} [Finite ι] (A : E.Sub ι), g.emb (𝔰.const A) = τ.const A := by
  obtain ⟨e, emb, frame⟩ := τ.hom.exists_ext τ.Λ.ext n τ.small
  have h : e.Faithful (τ.hom.var τ.small τ.Λ.v) := ⟨emb ▸ τ.Λ.faithful.const_eq,
    (congrArg (τ.hom.frame '' ·) τ.Λ.faithful.frames_eq).trans (Set.image_comm frame).symm, fun h => τ.Λ.isCopy (emb ▸ h)⟩
  have c {ι : Type} [Finite ι] (A : E.Sub ι) : 𝓜.v.const (𝔰.const A) := 𝓜.const_eq.ge (𝔰.const.range_self A)
  have eq {ι : Type} [Finite ι] (A : E.Sub ι) : τ.comes.hom.emb (𝔰.const A) = e.emb (τ.const A) := emb ▸ (τ.comes.hom_emb (c A)).trans congr($τ.emb_const A)
  obtain ⟨g, k, -⟩ := h.exists_hom_copies (S₁ := (τ.hom.variety τ.Λ.L n).full)
    (by rintro _ ⟨W, ⟨V, m, a⟩, rfl⟩ U b; exact ⟨_, ⟨V, m, rfl⟩, (τ.hom.frame_isCopy a).trans b⟩) τ.comes.hom τ.comes.bound_eq τ.comes.nhd_eq
    ((PartialFieldEmb.range_le _).2 fun ι _ _ m => by obtain ⟨A, -, rfl⟩ := 𝓜.const_eq.le m; exact h.const_eq.ge ⟨_, trivial, (eq A).symm⟩)
    fun _ m => τ.comes.values (𝓜.v.subset m)
  exact ⟨g, fun A => e.emb.eq_iff.1 ((k (c A)).trans (eq A))⟩

end SteinbergForms.Model.IsLimitOfLamination
