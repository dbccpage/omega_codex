import Gln.GaussianModel.SteinbergRankThree.Labels.RescaledLimit.Labelling
import Gln.GaussianModel.SteinbergRankThree.Labels.RescaledLimit.DeepFields
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Main

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Half Filter Topology MeasureTheory

variable [Datum] {τ : Scale} {𝒲 𝒯 𝒱 : Ultrafilter ℕ} {e : ℕ → ℕ+} {L L' : Lin} [World L] [World L'] {W : AllFields τ L} {I : Type}
  {𝒰 : Ultrafilter I} {t : I → ℕ} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] [∀ i, AdicField (τ.outer 𝒲) (K i)]

theorem exists_labelled (Λ : ModelUltralimit 𝒯 (fun _ => L) (fun n => e n) L') (free : (𝒱 : Filter ℕ) ≤ atTop) (ht : Tendsto t 𝒰 𝒯)
    (D : ∀ i, Deep W 𝒲 (K i)) (T : Tests L')
    (lim : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {Y X θ}, Λ.To Y X → 0 < θ →
      Tendsto (fun i => test (θ * e (t i)) f ((D i).hat (udiag 𝒲 L (Y (t i))))) 𝒰 (𝓝 (T θ f X)))
    (neutral : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X θ}, Neutral X → 0 < θ → T θ f X = rk (X.map f)) :
    ∃ (K' : Lin) (_ : Tensor K') (_ : ValuedField K') (_ : AdicField ((τ.stretch 𝒯 e).outer 𝒱) K') (D' : Deep (.stretch Λ fun _ => W) 𝒱 K'),
      (∀ x, ∀ᶠ i in 𝒰, (D i).num x = D'.num x) ∧
      (∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : ℕ → L'.Sub ι) {θ}, 0 < θ →
        Tendsto (fun m => T θ f (X m)) 𝒱 (𝓝 (test θ f (D'.hat (ulim 𝒱 X))))) ∧
      ∀ {P Γ H : Type} [Leaf P] [Group Γ] [MulAction Γ P] [LeafAction P Γ] [MulAction Γ H] [TopologicalSpace H] [MeasureSpace H]
        [Transversal Γ H] {Z₀ : Set H}, IsWindow Z₀ → (∀ (s : Finset Γ) (𝒵 n) (S : Set Site), 0 < n → S.Countable → S.Infinite → ∀ᶠ i in 𝒰,
          ∀ R : Chart fun x : τ.outer 𝒲 => Jet P (e (t i) * (τ.outer 𝒲).N x), ordMap (K i) R (fun _ => 1) = 1 → Disjoint S R.sites →
            Nonempty (NearLabel (K i) Z₀ s 𝒵 n R S)) → Nonempty (Labelling P K' Γ Z₀) := by
  let π : Limit.IteratedLimitData := ⟨τ, 𝒲, 𝒯, 𝒱, free, e, I, 𝒰, t, ht⟩
  obtain ⟨V⟩ : Nonempty (π.Field (K ·.2)) := inferInstance
  let _ (i) : AdicField π.old (K i) := inferInstanceAs (AdicField (τ.outer 𝒲) (K i))
  have deep := V.exists_deep (π := π) (K := K) (W := W) Λ D @T @lim @neutral
  obtain ⟨D', num, tests⟩ := deep
  refine ⟨V.prod.K, V.prod.tensor, V.prod.valued, V.adicField, D', num, @tests, ?_⟩
  intro P Γ H _ _ _ _ _ _ _ _ Z₀ _ h
  exact V.nonempty_labelling (π := π) fun s 𝒵 n S a b c => eventually_uiter.2 (.of_forall fun _ => h s 𝒵 n S a b c)

end SteinbergRankThree
