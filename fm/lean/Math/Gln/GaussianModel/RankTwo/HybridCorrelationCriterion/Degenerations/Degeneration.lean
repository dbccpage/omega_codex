import Gln.GaussianModel.RankTwo.Algebraicity.NarrowDegeneration.PreservedOperations

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Algebraicity₂.Narrow

variable {E k k' P Ω Ω' : Lin} [Tensor E] [Tensor k] [Tensor k'] [Tensor P] [Tensor Ω] [Tensor Ω'] {f : SitedFieldEmbedding E k} {f' : SitedFieldEmbedding E k'} {R : Set Site} {ι I : Type} [Finite ι]

structure Deg (f : SitedFieldEmbedding E k) (f' : SitedFieldEmbedding E k') (R : Set Site) extends PSpec (On Rᶜ : Class k) k', Degenerates toPSpec f f' where
  countable : R.Countable

instance : CoeFun (Deg f f' R) fun _ => ∀ {ι : Type} [Finite ι], k.Sub ι → k'.Sub ι := ⟨fun δ => @PSpec.toFun _ _ _ _ _ δ.toPSpec⟩

namespace Deg
variable (δ : Deg f f' R) (𝒰 : Ultrafilter I) {Y : I → k.Sub ι} [HasLim Y]

def Rises (i : SitedFieldEmbedding k Ω) (i' : SitedFieldEmbedding k' Ω') (p : SitedFieldEmbedding P Ω) (p' : SitedFieldEmbedding P Ω') : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] ⦃Y : k.Sub ι⦄ ⦃Z : P.Sub ι⦄, On Rᶜ Y → On Rᶜ Z → rk (i Y ⊓ p Z) ≤ rk (i' (δ Y) ⊓ p' Z)

theorem hasLim (y : ∀ i, On Rᶜ (Y i)) : HasLim fun i => δ (Y i) :=
  have ⟨_, t, o⟩ := ‹HasLim Y›.out; .of_on (t.union δ.countable) fun i => δ.on (y i) (o i)

variable [Complete E] [Complete k]

theorem exists_degenerationUltrapower : ∃ d : Deg (f.upow 𝒰) (f'.upow 𝒰) R,
    ∀ {ι : Type} [Finite ι] {Y : I → k.Sub ι} [HasLim Y], (∀ i, On Rᶜ (Y i)) → d (ulim 𝒰 Y) = ulim 𝒰 fun i => δ (Y i) := by
  have (ι : Type) [Finite ι] (X : (FieldUltrapower 𝒰 k).Sub ι) : ∃ Z, ∀ Y, HasLim Y → (∀ i, On Rᶜ (Y i)) → ulim 𝒰 Y = X → Z = ulim 𝒰 fun i => δ (Y i) := by
    by_cases e : ∃ Y, HasLim Y ∧ (∀ i, On Rᶜ (Y i)) ∧ ulim 𝒰 Y = X
    · obtain ⟨X, _, x, rfl⟩ := e
      refine ⟨ulim 𝒰 fun i => δ (X i), fun Y _ y e => ?_⟩
      have := δ.hasLim x; have := δ.hasLim y
      exact ultralimit_eq_iff.2 (squeeze_zero (fun _ => dist_nonneg) (fun i => δ.dist_le (x i) (y i)) (ultralimit_eq_iff.1 e.symm))
    · exact ⟨⊥, fun Y h y p => (e ⟨Y, h, y, p⟩).elim⟩
  choose d e using this
  replace e {ι : Type} [Finite ι] {Y} [h : HasLim Y] y := e ι _ Y h y rfl
  refine ⟨⟨⟨fun X => d _ X, fun p => ?_, fun {_ _ _ _ m _ _} p q l => ?_⟩, ⟨fun p q => ?_, fun p => ?_⟩, δ.countable⟩, e⟩
  · obtain ⟨X, _, x, rfl⟩ := exists_ultralimit_on p
    have := δ.hasLim x
    rw [e x]; exact rk_ultralimit_eq (by simpa only [δ.rk_eq (x _)] using tendsto_rk_ultralimit _ X)
  · obtain ⟨X, _, x, rfl⟩ := exists_ultralimit_on p
    obtain ⟨Y, _, y, rfl⟩ := exists_ultralimit_on q
    have := δ.hasLim x; have := δ.hasLim y
    rw [e x, e y]
    rw [← ultralimit_comap, ultralimit_le_iff] at l ⊢
    exact squeeze_zero (fun _ => exc_nonneg ..) (fun i => (excess_mono₃ le_rfl (δ.comap_le m (y i))).trans (δ.exc_value_le₂ (x i) (Class.comap _ (y i)))) l
  · obtain ⟨X, _, x, rfl⟩ := exists_ultralimit_on (On.inter p q)
    have r i := On.mono (x i) Set.inter_subset_left
    have := δ.hasLim r
    dsimp only; rw [e r]
    exact on_ultralimit (.of_forall fun i => δ.on (r i) (On.mono (x i) Set.inter_subset_right))
  · obtain ⟨X, _, x, rfl⟩ := exists_ultralimit_on p
    simp only [SitedFieldEmbedding.upow, SitedFieldEmbedding.uprod_ultralimit, e fun i => f.on (x i), δ.base (x _)]

@[irreducible] def upow : Deg (f.upow 𝒰) (f'.upow 𝒰) R := (δ.exists_degenerationUltrapower 𝒰).choose

theorem degenerationUltrapower_ultralimit (y : ∀ i, On Rᶜ (Y i)) : δ.upow 𝒰 (ulim 𝒰 Y) = ulim 𝒰 fun i => δ (Y i) := by
  unfold upow; exact (δ.exists_degenerationUltrapower 𝒰).choose_spec y

theorem degenerationUltrapower_diag {X : k.Sub ι} (x : On Rᶜ X) : δ.upow 𝒰 (udiag 𝒰 k X) = udiag 𝒰 k' (δ X) := by
  simpa using δ.degenerationUltrapower_ultralimit 𝒰 fun _ => x

end Deg
end RankTwoForms.Hybrid
