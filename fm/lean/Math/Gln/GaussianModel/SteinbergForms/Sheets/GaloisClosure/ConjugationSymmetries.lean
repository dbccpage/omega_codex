import Gln.GaussianModel.SteinbergForms.Sheets.GaloisClosure.CompositumDirectImages
import Gln.GaussianModel.SteinbergForms.Model.Defs

namespace SteinbergForms.Sheets
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E Ω : Lin} [Tensor E] [Complete E] [Tensor Ω] [Complete Ω]

theorem Fixes.exists_sym {𝔰 : Scope C E} {l : Legs C.N Ω} {k τ σ} (h : Fixes l.snd k τ σ) {j : SitedFieldEmbedding 𝔰.Far Ω}
    (const : ∀ {ι : Type} [Finite ι] (X : E.Sub ι), j (𝔰.const X) = l.emb (𝔰.incl X)) (first : l.fst.range ≤ k) (coord : ∀ q, k (j (𝔰.coord q))) :
    ∃ m : ((1, τ), 1) ∈ 𝔰.Sym, ∀ {ι : Type} [Finite ι] (X : 𝔰.Far.Sub ι), (k ⊔ l.snd.range) (j X) ∧ σ (j X) = j (𝔰.act ⟨_, m⟩ X) := by
  have legs' ⦃ι : Type⦄ [Finite ι] (X : (LegField C.N).Sub ι) : (k ⊔ l.snd.range) (l.emb X) := sup_le_sup_right first _ (l.range_emb.le (l.emb.range_self X))
  have mem ⦃ι : Type⦄ [Finite ι] (X : 𝔰.Far.Sub ι) : (k ⊔ l.snd.range) (j X) :=
    (𝔰.generates ▸ SubField.adjoin_le.2 ⟨𝔰.const.range_le.2 fun _ _ X => show (k ⊔ l.snd.range) (j _) from const X ▸ legs' _,
      fun q => SubField.sup_left (coord q)⟩ : ⊤ ≤ (k ⊔ l.snd.range).preimage j) trivial
  have c {ι : Type} [Finite ι] (X : E.Sub ι) : σ (j (𝔰.const X)) = j (𝔰.const (𝔰.base (1, τ) X)) := by
    rw [const, const, 𝔰.incl_base]
    exact (legs C.N).ext ((σ.after l.emb legs').toPartialFieldEmb ⊤) (l.emb.compPartialFieldEmb ((legs C.N).act (1, τ))) le_top le_rfl
      (fun _ _ X m => by simp [m, C.N.act.mem τ m, h.act m, h.fix (first ⟨X, m, rfl⟩)]) (by simp)
  obtain ⟨ρ, e⟩ := j.exists_lift (σ.after j mem) fun _ _ X => (𝔰.generates ▸ SubField.adjoin_le.2 ⟨𝔰.const.range_le.2 fun _ _ X => j.range_apply.2 ⟨_, (c X).symm⟩,
    fun q => j.range_apply.2 ⟨_, (h.fix (coord q)).symm⟩⟩ : ⊤ ≤ j.range.preimage (σ.after j mem)) trivial
  have m : ((1, τ), 1) ∈ 𝔰.Sym := ⟨ρ, one_mem _, by simp [h.pos], fun X => j.eq_iff.1 ((e _).trans (c X)),
    fun q => (j.eq_iff.1 ((e _).trans (h.fix (coord q)))).trans (𝔰.emb.eq_iff.1 (by simp))⟩
  exact ⟨m, fun X => ⟨mem X, 𝔰.ext (σ.after j mem) (j.comp (𝔰.act ⟨_, m⟩)) (by simpa using @c)
    (fun q => (h.fix (coord q)).trans (congrArg (j ·) (𝔰.emb.eq_iff.1 (by simp)))) X⟩⟩

end SteinbergForms.Sheets
