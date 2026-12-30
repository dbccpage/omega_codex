import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Comap
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.LimitFiltrationRules
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.TwistBounds
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.SubquotientsAndProducts
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Grading.Main
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Main
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Product.Power

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Filter
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {k : Type} [Field k] [Module k L.M] [Scalars k L]
  [c.Equipped k]

variable (c k) in
def theory : FlatSheaf.Theory c.spectrum k where
  Mem {U _ _ _ K _ _ _} F := FiniteDimensional ℝ U ∧ ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℝ V) (_ : ShiftRightModule c.spectrum V) (_ : FiniteDimensional ℝ V) (I : Type) (𝒰 : Ultrafilter I)
    (_ : Unbounded (𝒰 : Filter I)) (f : ShiftEquivariantMap U V) (W : Stages c V I) (Λ : W.Limit 𝒰 k K) (G B : _), W.IsFlat 𝒰 B ∧ Λ.Gives G ∧ Function.Surjective f ∧ F = G.comap f
  sections := by
    rintro _ _ _ _ _ _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, f, _, _, _, _, h, g, onto, rfl⟩ x N _
    exact (h.nonempty_sections (Curve.Equipped.swaps k) g (f x) N).map (·.comap onto)
  subquot := by
    rintro _ _ _ _ _ _ _ _ _ ⟨_, V, _, _, _, _, I, 𝒰, _, f, _, _, _, _, h, g, onto, rfl⟩ Q bot top
    obtain ⟨W, Λ, G, g, s, -, -, flat⟩ := g.exists_subquot (Curve.Equipped.swaps k) h.isWeaklyFlat_of_isFlat Q (onto.forall.2 bot) (onto.forall.2 top)
    exact ⟨G.comap f, ⟨fun _ => s.fin _, s.h0⟩, ‹_›, V, ‹_›, ‹_›, ‹_›, ‹_›, I, 𝒰, ‹_›, f, W, Λ, G, _, flat _ h, g, onto, rfl⟩
  comap := by
    rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨_, V, _, _, _, _, I, 𝒰, _, f, W, Λ, G, B, h, g, onto, rfl⟩ f' onto'
    exact ⟨‹_›, V, ‹_›, ‹_›, ‹_›, ‹_›, I, 𝒰, ‹_›, f.comp f', W, Λ, G, B, h, g, onto.comp onto', rfl⟩

variable {U I : Type} [AddCommGroup U] [Module ℝ U] [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] {W : Stages c U I} {𝒰 : Ultrafilter I}
  [Unbounded (𝒰 : Filter I)] {K : Lin} [Ranked K] [Module k K.M] [Linear k K] {Λ : W.Limit 𝒰 k K} {F : FlatSheaf k U K}

theorem Stages.Limit.Gives.isFlat (g : Λ.Gives F) {B} (h : W.IsFlat 𝒰 B) : F.IsFlat :=
  ⟨theory c k, ‹_›, U, ‹_›, ‹_›, ‹_›, ‹_›, I, 𝒰, ‹_›, .id, W, Λ, F, B, h, g, Function.surjective_id, rfl⟩

theorem Stages.Limit.Gives.isFlat_of_flattens (g : Λ.Gives F) (h : W.Flattens 𝒰) : F.IsFlat := let ⟨_, _, _, f, g⟩ := h.exists_isFlat g; g.isFlat f

end GaussianFoundations.Points.Construction.Flat
