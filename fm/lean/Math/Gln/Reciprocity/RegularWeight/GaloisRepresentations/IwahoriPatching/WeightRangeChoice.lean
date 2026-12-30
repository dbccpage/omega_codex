import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.EndFamilyBlock
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.CrystallineLifting

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
set_option linter.unusedVariables false

noncomputable section
namespace FramedDeformation.BoxChoice

theorem weightRangeChoice_of_boxLaw_of_crystallineAnyWeight (h3 : FramedDeformation.T.BoxLaw) (h4 : FramedDeformation.CrystallineBox.CrystallineAnyWeight) : FramedDeformation.ZAsSt.WeightBoxExists := by
  intro l _ m K _ ι wt π r B U rd
  have sd := rd.seed
  have m1 := sd.one
  obtain ⟨lo, hlo⟩ := (Set.finite_range fun p : (K →+* ℂ) × Fin m => wt p.1 p.2).bddBelow
  obtain ⟨hi, hhi⟩ := (Set.finite_range fun p : (K →+* ℂ) × Fin m => wt p.1 p.2).bddAbove
  have hb : ∀ τ i, lo ≤ wt τ i ∧ wt τ i + m ≤ hi + m := fun τ i =>
    ⟨hlo ⟨(τ, i), rfl⟩, by have := hhi ⟨(τ, i), rfl⟩; simp only at this; omega⟩
  have hle : lo ≤ hi + m := by
    obtain ⟨τ⟩ : Nonempty (K →+* ℂ) := inferInstance
    have := hb τ ⟨0, by omega⟩
    omega
  obtain ⟨inv, -, -, lim, -⟩ := h3 l m lo (hi + m) hle
  refine ⟨lo, hi + m, hle, ?_, inv, lim⟩
  intro L' _ h π r tw cs w att irr lv P hP hl
  exact FramedDeformation.IrreducibleOfSpan.box h4 ι (wt := fun φ => wt (φ.comp (IntermediateField.inclusion h).toRingHom))
    (fun τ i => hb _ i) m1 cs w att (Crystallinity.ResidualFieldFrobenius.semis irr) hP hl (by simpa [Lvl] using lv P hP hl)

end FramedDeformation.BoxChoice
