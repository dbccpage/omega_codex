import Gln.GaussianModel.SteinbergRankThree.Shimura.DecompositionGroups.ArtinPullback
import Gln.GaussianModel.SteinbergRankThree.Shimura.DecompositionGroups.LocalArtinMap
import Gln.GaussianModel.SteinbergRankThree.Shimura.DecompositionGroups.InducedEulerFactors

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Motives Filter MeasureTheory Decomposition

variable {L : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z}

theorem Weil.IsEuler.isLocal {W : Weil Z} (h : W.IsEuler N) : W.IsLocal N := fun Ω _ x p hp l => by
  have := Zeros.riemann (Join.weilBound ℚ).zeta
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  obtain ⟨_, s⟩ := (Crossings.arith (GaloisCurveConstruction.arithmetic R)).solved
  refine nonempty_local (fun i => decomposes l (Conductors.slice R.curve.κTotal p) (fun j pos => ⟨fun c => ?_, fun a => integral_ind (h _ i) R a hp.out pos⟩)
    (fun _ pos _ => mem_support R l pos) (ae_periods R l one_pos hp.out)) x.isClosed_periods
  have : IsFiniteMeasure (Conductors.slice R.curve.κTotal p j) := ⟨by simp [Conductors.slice_univ s.full hp.out pos]⟩
  obtain ⟨C, le⟩ := (Crossings.isCompact_level (Z := Z) (j * Real.log p)).exists_bound_of_continuousOn c.continuousOn
  exact .of_bound c.aestronglyMeasurable C (ae_restrict_of_forall_mem (Crossings.measurableSet_level _) le)

theorem Weil.isEuler (W : Weil Z) {M : Cover Θ (.prod GalQ)} (t : TrueFrobenius M) (le : M.field ≤ N.field)
    (h : ∀ (F : Type) [Field F] [NumberField F] (i : F →+* Qbar), ∃ div, (W.artin i).IsTrue N div) : W.IsEuler N := fun F _ _ i =>
  (h F i).elim fun _ k => Decomposition.isEuler k t le

theorem Weil.eventually_isEuler (fields : RayClassTheory.HasNumberFields Θ) : ∀ᶠ N in Maass.Legs.covers Θ, ∀ W : Weil N.1,
    (∀ (F : Type) [Field F] [NumberField F] (i : F →+* Qbar), ∃ div, (W.artin i).IsTrue N.2 div) → W.IsEuler N.2 :=
  let ⟨M, t⟩ := fields
  (Maass.Legs.eventually_le_covers M).mono fun _ le W => W.isEuler t le

theorem Weil.eventually_isLocal (fields : RayClassTheory.HasNumberFields Θ) : ∀ᶠ N in Maass.Legs.covers Θ, ∀ W : Weil N.1,
    (∀ (F : Type) [Field F] [NumberField F] (i : F →+* Qbar), ∃ div, (W.artin i).IsTrue N.2 div) → W.IsLocal N.2 :=
  (eventually_isEuler fields).mono fun _ h W t => (h W t).isLocal

end SteinbergRankThree
