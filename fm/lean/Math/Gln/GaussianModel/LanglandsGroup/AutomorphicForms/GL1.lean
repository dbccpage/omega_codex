import Gln.GaussianModel.LanglandsGroup.PrimeLabels.Main
import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.Statement
import Gln.GaussianModel.SteinbergRankThree.Automorphic.Twists
import Gln.GaussianModel.SteinbergRankThree.Shimura.DecompositionGroups.CharacterEulerFactors
import Gln.GaussianModel.RankTwo.BaseField.Existence.NumberFieldCodesDefs

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Integers Filter
open GaussianFoundations.Ideles (Place primeClass)

variable {L : Lin} [World L] [Integers.Large L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {E : Type} [Field E] [NumberField E]
  {α : Place E → Multiset ℂ} {div : Place E → L.Div}

theorem hasClassFields_ground {τ : Maass.Scale} {W : Maass.AllFields τ L} (Γ : RayClassTheory.Ground W) (i : E →+* Motives.Qbar) :
    HasClassFields Γ.Θ (RayClassTheory.primeDiv W i) := ⟨Γ.factors i, Γ.hasNumberFields, fun _ => Γ.ideleCode i⟩

theorem eventually_charAt (χ : Ideles.Class E →ₜ* Circle) : ∀ᶠ v in cofinite, SteinbergRankThree.Statement.charAt v χ = χ (primeClass v) := by
  obtain ⟨ψ, -, same, e⟩ := SteinbergRankThree.Decomposition.exists_primitive χ
  filter_upwards [SteinbergRankThree.Decomposition.eventually_euler χ, (Ideal.finite_factors ψ.ne_bot).eventually_cofinite_notMem] with v h n
  rw [← h, ← e]
  exact SteinbergRankThree.Analysis.charAt_eq fun ϖ => same v ϖ (HeckeCharacters₂.coprime_iff.2 n)

theorem represents_character (h : HasClassFields Θ div) : Statement.IsCharacter α → Represents Θ α := by
  rintro ⟨χ, rfl⟩
  exact (h.represents_ideles χ).congr ((eventually_charAt χ).mono fun _ e => by rw [e])

end LanglandsGroupTheory
