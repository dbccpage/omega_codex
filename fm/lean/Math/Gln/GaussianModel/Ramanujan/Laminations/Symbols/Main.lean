import Gln.GaussianModel.Ramanujan.Laminations.Symbols.Adelic
import Gln.GaussianModel.Ramanujan.Labels.Main
import Gln.GaussianModel.Ramanujan.Labels.Digits.Cells
import Gln.GaussianModel.Ramanujan.Gaussian.Main

namespace RamanujanBound.Variety.Covering

theorem isLamination_of_adelic {k : Type} [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] [Formal.IsLocallyFinite k p]
    {X : Variety k} {Γ Ω : Type} [Group Γ] [Countable Γ] [MeasurableSpace Ω] [MulAction Γ Ω] [IsAdelic Γ Ω] (C : X.Covering Γ) [C.IsCarrier]
    (𝒞 : Colours Ω) [𝒞.Invariant Γ] (all : ∀ B, MeasurableSet B → B ∈ 𝒞.sets) : C.IsLamination 𝒞 := by
  have H : C.IsCarrier := ‹_›
  refine ⟨H.projective, H.integral, H.weakLef, H.small, Labels.finiteEntropy 𝒞 Γ all, fun {q} _ _ F _ => ?_⟩
  obtain rfl : p = q := CharP.eq k ‹_› ‹_›
  let := ZMod.algebra k p
  have := Symbols.isAlgebraic k p
  have : Countable k := Set.countable_univ_iff.1 ((Algebraic.countable (ZMod p) k).mono fun a _ => Algebra.IsAlgebraic.isAlgebraic a)
  have := Symbols.smulInvariant (Γ := Γ) all
  obtain ⟨F₁, l, -, _⟩ := F.exists_gaussian
  obtain ⟨F₂, m, ⟨L⟩⟩ := Labels.exists_stateLabel F₁ k Γ 𝒞.μ
  exact ⟨F₂, le_trans l m, fun _ => Symbols.nonempty_lamination L C all⟩

end RamanujanBound.Variety.Covering
