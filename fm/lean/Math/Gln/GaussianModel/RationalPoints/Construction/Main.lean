import Gln.GaussianModel.RationalPoints.Construction.BellInequality.GradedSheaves.MeanValue
import Gln.GaussianModel.RationalPoints.Construction.BellInequality.GradedSheaves.Grading.Main
import Gln.GaussianModel.RationalPoints.Construction.BellInequality.GradedSheaves.Labels.Main
import Gln.GaussianModel.RationalPoints.Construction.Transport.Testability
import Gln.GaussianModel.RationalPoints.Construction.FlatPieces.Main
import Gln.GaussianModel.RationalPoints.Isotropic.Powers.Main
import Gln.GaussianModel.RationalPoints.Isotropic.Main

noncomputable section
namespace GaussianFoundations.Points.Construction
open Filter Construction.Flat Isotropic
variable {k : Type} [Field k] [Ground k] [Uncountable k] [CharZero k] {L₀ L : Lin} [World L₀] [World L] [Sheaves L] [Places L] [Module k L.M]
  [Scalars k L] {Z : Flow} {c : Curve L Z} [c.Equipped k] [c.Spectral] [c.spectrum.Growth] {π : c.spectrum.Zero} {e : c.spectrum.N} {D : ℝ}

variable (k e D) in
def HasSource : Prop := ∃ (I : Type) (𝒰 : Ultrafilter I) (_ : Unbounded (𝒰 : Filter I)) (W : Stages c (Fin 2 → e.ideal) I)
  (S : Source k 𝒰 W ⟨e, e.self_mem_ideal⟩), ∫ m, (m () ()).re ∂S.g.law = 2 * D ∧ S.limit.Spreads S.y e ⟨e, e.self_mem_ideal⟩ (D / ‖e‖ ^ 2)

theorem hasSource_of_link (minimal : e.Minimal π) {W₀ W : Stages c (Fin 2 → e.ideal) ℕ} {R₀ : W₀.Marked k (hyperfilter ℕ)} {R : W.Marked k (hyperfilter ℕ)}
    (link : Stages.Link R₀ R (Pi.single 0 ⟨e, e.self_mem_ideal⟩) (Pi.single 1 ⟨e, e.self_mem_ideal⟩) e) (framed : link.Framed (hyperfilter ℕ))
    (moments : Poincare.Moments R.label.law R₀.label.law D) {y₀ : FlatSheafReading Unit R₀.sheaf} {y : FlatSheafReading Unit R.sheaf}
    (tests : y₀.Testable y R₀.label R.label link.spec (‖e‖ ^ 2)) (neutral : ∀ H j x, R₀.sheaf.Neutral x (y₀.div H fun p => line (p j))) : HasSource k e D := by
  obtain ⟨𝒰, _, W₀, W₁, W', R₀, R₁, R, link, re, y₀, y₁, y, η₀, η, framed, framed', law₀, law, tests, induces, labelled₀, zero, labelled, -⟩ :=
    link.exists_graded framed tests neutral ⟨e, e.self_mem_ideal⟩
  have T : Stages.Triple R₀ R₁ y η e ⟨e, e.self_mem_ideal⟩ D := ⟨link, re, y₀, y₁, η₀, framed, framed', by rwa [re.law, law, law₀],
    tests, induces, labelled₀, zero, labelled, fun z => minimal.ne_zero (by simp [z]), Subtype.ext (by simpa using minimal.mul_self)⟩
  obtain ⟨B, flat⟩ := re.flat
  exact ⟨_, 𝒰, ‹_›, W', { B, flat, lin := R.lin, limit := R.limit, sheaf := R.sheaf, gives := R.gives, y, g := η, labelled }, T.mean, T.spreads⟩

theorem Divisible.line_pair {K : Lin} [Ranked K] [Module k K.M] [Linear k K] (y : Divisible k (Fin 2) K) {P : Class K} {H} (j : Fin 2 × Unit)
    (h : P (y.div H fun p => line (p j.1))) : P ((y.map fun p (j : Fin 2 × Unit) => p j.1).div H fun p => line (p j)) := by
  rwa [Divisible.map_div, LPoint.map_apply _ _ (Subbundle.line.comp _)]

theorem hasSource_of_scene (minimal : e.Minimal π) {S : Transport.Scene k e D} {h : S.Splits} (general : h.General) : HasSource k e D := by
  have swaps : c.C.HasSwaps := Curve.Equipped.swaps k
  obtain ⟨K, _, _, _, _, Λ, F, G⟩ := S.isFlat.isWeaklyFlat_of_isFlat.exists_sheaf k swaps
  obtain ⟨K₀, _, _, _, _, Λ₀, F₀, G₀⟩ := h.scene.isFlat.isWeaklyFlat_of_isFlat.exists_sheaf k swaps
  have tests := general.testable G₀ G (h.link minimal G₀ G).to_gr (fun _ _ => Plane.mat_eq_toChern _) (fun _ _ => Plane.mat_eq_toChern _)
    (h.scene.labels_chern Λ₀) (S.labels_chern Λ) (‖e‖ ^ 2)
  refine hasSource_of_link minimal (h.link minimal G₀ G) h.framed (h.moments Λ₀ Λ) tests fun H j x => ?_
  exact Divisible.line_pair _ j (general.summands.neutral_line G₀ rfl H j.1 x)

theorem theorem12_4 (φ : Ext L₀ L) (const : ∀ {X : L₀.Sub Unit}, Neutral X → c.C (φ X)) (hard : Hard L₀) : Theorem12_4 k c :=
  theorem12_4_of_sources fun minimal => by
    obtain ⟨W⟩ := GaussianMixingBounds.exists_flats (k := k) φ const hard minimal
    obtain ⟨S, h, general⟩ := Transport.Scene.exists_general W
    obtain ⟨I, 𝒰, _, V, S, h⟩ := hasSource_of_scene minimal general
    exact ⟨I, 𝒰, ‹_›, V, S, W.D, W.pos, h⟩

theorem zerosAreIsotropic : ZerosAreIsotropic :=
  have := Complex.ofReal_injective.uncountable
  fun _ _ _ _ φ const _ hard => theorem12_4 φ const hard

end GaussianFoundations.Points.Construction
