import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.HeightUniqueness
import Gln.GaussianModel.RankTwo.BaseChange.Slopes.Main

noncomputable section
namespace RankTwoForms.Surf
open GaussianFoundations GaussianFoundations.Galois Maass

variable {E k k' : Lin} [Tensor E] [Tensor k] [Tensor k'] [Complete E] [Complete k] [Complete k']
  {S : Surf E} {T : Surf k} {T' : Surf k'} {f : SitedFieldEmbedding E k} {f' : SitedFieldEmbedding E k'} {σ : SitedFieldEmbedding k k'}

theorem IsChange.refl (S : Surf E) : S.IsChange S (.id E) := ⟨.refl _, congrArg (SitedFieldEmbedding.toPartialFieldEmb · _) (SitedFieldEmbedding.ext fun _ _ Y => by obtain ⟨y, _, rfl⟩ := exists_ultralimit_eq Y; simp)⟩

theorem IsChange.trans (h : S.IsChange T f) (h' : T.IsChange T' σ) : S.IsChange T' (σ.comp f) := by
  have c : Fun.map (σ.comp f) = (Fun.map σ).comp (Fun.map f) := SitedFieldEmbedding.ext fun _ _ Y => (Fun.map_map rfl Y).symm
  obtain ⟨⟨_, c₁, f₁, g₁, r₁, b₁, h₁, s₁⟩, rfl⟩ := h
  obtain ⟨⟨_, c₂, f₂, g₂, r₂, _, _, s₂⟩, rfl⟩ := h'
  rw [IsChange, c]
  exact ⟨.ofSkew (((Fun.map σ).comp (Fun.map f)).toPartialFieldEmb _) (fun x => c₂ (c₁ x)) (fun x => f₂ (f₁ x))
    (fun c m => g₂ c fun _ _ _ => Change.mem_of_generate ⟨_, c₁, f₁, g₁, r₁, b₁, h₁, s₁⟩ _ (fun _ _ _ x => c (c₂ x)) m)
    (fun n a l => (r₂ (c₁ n) (f₁ a) l).trans (r₁ n a l)) fun i x p q => (s₂ i (f₁ x) p q).trans (s₁ i x p q), rfl⟩

theorem IsChange.cancel (h : S.IsChange T f) (h' : S.IsChange T' f') (e : σ.comp f = f') : T.IsChange T' σ := by
  refine ⟨h.toChange.cancel h'.toChange ((Fun.map σ).toPartialFieldEmb _) (by simp [toChange_apply, Fun.map_map e]) (fun c => by simpa using const_point (T' := T') σ.toPoint c)
    fun n _ l => ?_, rfl⟩
  simp only [const_eq, SitedFieldEmbedding.range_apply] at n ⊢
  obtain ⟨N, rfl⟩ := n
  rw [← Fun.rawHull_map σ N _ l]; congr 1; exact SitedFieldEmbedding.uprod_udiag _ N

variable [IsRich k] [IsRich k'] (S f)

theorem exists_change : ∃ T, S.IsChange T f := RankTwoForms.Slopes.exists_change S f

@[irreducible] def map : Surf k := (S.exists_change f).choose

theorem isChange : S.IsChange (S.map f) f := by unfold map; exact (S.exists_change f).choose_spec

variable {f} in
theorem along (σ : SitedFieldEmbedding k k') (e : σ.comp f = f') : (S.map f).IsChange (S.map f') σ := (S.isChange f).cancel (S.isChange f') e

end RankTwoForms.Surf
