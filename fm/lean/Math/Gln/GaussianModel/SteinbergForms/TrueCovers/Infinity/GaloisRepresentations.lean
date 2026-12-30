import Gln.GaussianModel.SteinbergForms.TrueCovers.Infinity.CoverWeight
import Gln.GaussianModel.FiniteCovers.MainTheoremPart01
import Gln.GaussianModel.FiniteCovers.MainTheoremPart02
import Gln.GaussianModel.FiniteCovers.MainTheoremPart04

namespace SteinbergForms.Actual.Infinity
open GaussianFoundations LanglandsGroupTheory FiniteCoverTheory.Statement

theorem HasGamma.galois {F : Type} [Field F] [NumberField F] {n a : ℕ} {α : Ideles.Place F → Fin n → ℂ} {ν} (h : HasGamma α ν)
    (alg : ∀ p ∈ ν, ∃ h ≤ a, p = a / 2 - h) {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} (e : Equipped L)
    (cover : Represents Θ fun v => Finset.univ.val.map (α v)) :
    IsWeil (fun v => Finset.univ.val.map (α v)) a ∧ IsCompatible (fun v => Finset.univ.val.map (α v)) n a := by
  obtain ⟨Z, N, abs⟩ := FiniteCoverTheory.Main.setting.closure Θ
  obtain ⟨ι, inf⟩ := FiniteCoverTheory.Main.setting.infinite N e
  obtain ⟨⟨Λ⟩, cover⟩ := cover.absolute abs
  obtain ⟨d, ρ, k⟩ := cover Λ
  obtain rfl : n = d := by
    obtain ⟨p, k, prime⟩ := ((Maass.Legs.eventually_primesAbove.2 k).and Λ.eventually_prime).exists
    obtain ⟨v, above, -, u, -, fr⟩ := prime _ (isFrobenius_frob N p)
    simpa [IsAlgClosed.card_roots_eq_natDegree] using congr(($(k v above u fr)).card).symm
  have w := h.hasWeight ⟨e, abs, inf⟩ k alg
  exact ⟨FiniteCoverTheory.Main.weil e abs inf F Λ n a ρ _ w k, FiniteCoverTheory.Main.compatible e abs inf F Λ n a ρ _ w k⟩

end SteinbergForms.Actual.Infinity
