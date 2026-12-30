import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.ExchangeableFamilies
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Defs

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {P ι : Type} [Finite ι] {w : Weight P} {S : Set Site}

variable (K) in
theorem exists_const_exchanges {g : Equiv.Perm Site} (s : S.Countable) (f : ∀ x ∉ S, g x = x) : ∃ l : Filter (K.Sub (Unit ⊕ Unit)), l.NeBot ∧
    (∀ R : Set Site, R.Countable → Disjoint S R → ∀ᶠ Θ in l, Data.const Θ ∧ IsPacking Θ ∧ On Rᶜ Θ) ∧
    ∀ {P ι : Type} [Finite ι] (w : Weight P) (A : P → K.Sub ι) [w.IsMeanExchangeable A], Tendsto (fun Θ => w fun z => dist (turn Θ (A z)) (perm g (A z))) l (𝓝 0) :=
  exists_exchanges_in const_isRich (fun _ _ X _ => const_compatibility X) s f

protected instance Weight.IsMeanExchangeable.red {A : P → K.Sub ι} [HasLim A] [w.IsMeanExchangeable A] : w.IsMeanExchangeable fun z => red (A z) :=
  .point const_isRich (fun _ _ X _ => const_compatibility X) (σ := (red.toPPoint Data.const).toPartialFieldEmb fun _ _ _ _ x y => by simp [← red_sup_const x y]) ⟨le_top, fun _ => rfl⟩

instance (X : Samp K P) [X.HasMeanExchangeableKernel w] : (X.map red).HasMeanExchangeableKernel w := inferInstanceAs ((sampledSystem₂ _ fun z => red (X.kernel z)).HasMeanExchangeableKernel w)

end RankTwoForms
