import Gln.GaussianModel.RankTwo.Lift.NearModule.Defs
import Gln.GaussianModel.RankTwo.Heights.Sizes.Defs
import Gln.GaussianModel.RankTwo.Square.ModerateSize.Defs

noncomputable section
namespace RankTwoForms.Lift.Near
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Planes Square Filter Topology ValuedField Heights

variable {τ : Scale} {L Ω E : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings]
  [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {Y : Coordinate W} {R : S.Realises Y} {j : SitedFieldEmbedding S.const.lin E}
  (𝒢 : Heights.Ground Q R j) (𝓛 : Legs S j) {ι : Type} [Finite ι]

structure Concrete (c : ℝ) : Prop where
  sizes : 𝓛.toSizes = 𝒢.toSizes
  pos : 0 < c
  excMod_emb (u) {ι : Type} [Finite ι] {A B : Posn → L.Sub ι} {θ} : Q.IsFn₂ A → Q.IsFn₂ B → 0 < θ →
    excMod (θ * c) (𝓛.emb u (𝒢.germ A)) (𝓛.emb u (𝒢.germ B)) = Q.taylor θ (principalPosition u) (mirror Θ A) (mirror Θ B)
  emb_scale (u v) {ι : Type} [Finite ι] {A : Posn → L.Sub ι} : Q.IsFn₂ A → 𝓛.emb v (𝒢.germ (scale Θ (principalPosition u) 0 A)) = 𝓛.emb (u + v) (𝒢.germ A)

def Moderate (t : ℕ → ℝ) (X : ℕ → E.Sub ι) : Prop :=
  ∃ A, Q.Rational Θ.field atTop t A ∧ ∀ᶠ n in atTop, Q.IsFn₂ (A n) ∧ 𝒢.germ (mirror Θ (A n)) = X n

def HasStages (s : Finset (SubspacePairCondition Ω)) (t : Finset (Pad S)) : Prop := ∀ ε > 0, ∀ θ > 0, ∀ (𝒩 : Net) (a : Ω.Sub Unit → 𝒩.P → E.Sub Unit), 𝒩.IsGenericEquidistributed 𝓛 s →
  (∀ A, On (zone 1 ∪ zone 3) A → 𝒩.Values S j (fn S j A) (a A) ∧ ∀ x, On (reserved \ zone 5) (a A x)) →
  ∀ᶠ c in 𝒩.l, ∃ 𝒞 : Chart 𝓛 s _, ∀ σ d : ℕ → ℝ, Tendsto σ atTop atTop → Tendsto d atTop atTop → (∀ ε > 0, ∀ᶠ n in atTop, d n ≤ Real.exp (ε * σ n)) →
    ∃ (ker : ℕ → _ → E.Sub Unit) (rel : ℕ → Pad S → E.Sub Unit), (∀ k, Moderate 𝒢 σ (ker · k)) ∧ (∀ Z ∈ t, Moderate 𝒢 σ (rel · Z)) ∧
      ∀ᶠ n in atTop, 𝒞.IsStage t (𝒩.point c) (fun A k => a A ⟨c, k⟩) ε θ (d n) (ker n) (rel n)

end RankTwoForms.Lift.Near
