import Gln.GaussianModel.RationalPoints.Curves.LFunctionOrders
import Gln.GaussianModel.RationalPoints.Curves.ClosedConstants.CoverBaseChange
import Gln.GaussianModel.RationalPoints.Curves.ClosedConstants.LimitSections
import Gln.GaussianModel.RationalPoints.Curves.ClosedConstants.Ultrapower
import Gln.GaussianModel.RationalPoints.Scalars.ExtensionsAndLimits

noncomputable section
namespace GaussianFoundations.Points
open Integers Galois MeasureTheory
variable (k : Type) [Field k] {L : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] [Module k L.M] [Scalars k L] {Z : Flow}
  {Θ : Integers.Theta L} (N : Cover Θ Z)

theorem exists_closed_curve (lie : Z.Lie) {K : Lin} [World K] (φ : Ext L K) (keeps : φ.Keeps) (swaps : (Neutral : Class K).HasSwaps) :
    ∃ (C : CurveOf k N) (_ : C.c.Spectral) (ψ : Ext K C.L'), C.c.spectrum.Orders N ∧ C.c.C.SolvesCocycles ∧ C.c.C.ExactSwaps ∧
      ψ.Keeps ∧ C.φ = ψ.comp φ ∧ ∀ {ι : Type} [Finite ι] {X : K.Sub ι}, Neutral X → C.c.C (ψ X) := by
  obtain ⟨A, a, fin, inj, gen⟩ := N.exists_generator
  obtain ⟨K', _, large, ψ, b, b', k', lip, rich, isRich_field₂⟩ := N.exists_large_extension_with_probes a φ keeps swaps gen fin inj
  have sym := N.symmetric_map a _ (k'.comp keeps) large.swaps
  obtain ⟨L', _, ⟨Λ⟩⟩ := Limit.exists_power K'
  let j := Λ.emb.comp (ψ.comp φ)
  obtain ⟨σ⟩ := Closed.exists_sections rich ((ψ.comp φ).isometry.injective.comp inj) sym Λ
  have strict {ι : Type} [Finite ι] {X : K'.Sub ι} (n : Neutral X) : Λ.Strict (Λ.emb X) := ⟨_, Λ.to_emb X, fun _ => n⟩
  have const {ι : Type} [Finite ι] {X : L.Sub ι} (n : Neutral X) : Λ.Strict (j X) := strict ((ψ.comp φ).neutral_iff.2 n)
  obtain ⟨S, count, o⟩ := exists_on_of_continuous (N.act.continuous a)
  obtain ⟨T, count', o'⟩ := exists_on_of_continuous Θ.uniformContinuous.continuous
  obtain ⟨π, d⟩ := Site.exists_disjoint σ.countable (count.union count')
  let c : Curve L' Z := Probe.Rich.curve (σ := σ.copy π) (rich.map Λ.emb fun _ => strict) (j.isometry.injective.comp inj)
    (fun u n g z K k => sym.map rich Λ.emb u n g z K (Λ.strict_le k)) fun z => j.on_iff.2 (On.compl (On.inl (o z)) d.symm)
  have exact : Λ.Strict.ExactSwaps := Λ.exactSwaps fun _ => large.swaps
  have all : j.Keeps := Λ.keeps.comp (k'.comp keeps)
  obtain ⟨_, _, s⟩ := Ext.exists_scalars (k := k) j
  let C : CurveOf k N := ⟨L', j, all.slopes, j.toHom.keepsScalars_iff.1 s, c, exact.hasSwaps, const, _, gen, fun u z => N.act.apply_apply z u a, fun _ => rfl⟩
  replace isRich_field₂ := isRich_field₂.map Λ.emb (Q := c.C.toClass) fun _ => strict
  let R : Realisation N L' := ⟨j, all, C.neutral_swaps, c, const, C.alg, ⟨A, a, fun _ => rfl⟩, fun t => j.on_iff.2 (On.compl (On.inr (o' t)) d.symm),
    ⟨b', lip, isRich_field₂⟩, fun D G l cD cG => by
      obtain ⟨p, u, g⟩ := isRich_field₂.exists_generic (fun _ _ _ m => c.C.neutral (l m)) cD cG
      exact ⟨_, g, frequently_ae_iff.1 (Probe.frequently_pure p (j.continuous.comp Θ.code.uniformContinuous.continuous) u)⟩⟩
  obtain ⟨spectral⟩ := (R.arithmetic lie).spectral
  exact ⟨C, spectral, Λ.emb.comp ψ, R.orders lie, solvesCocycles_strict Λ (C := ⟨Neutral, ample (F := constants K') le_rfl, id⟩) large.swaps
    (largeExtensions.solves K'), exact, Λ.keeps.comp k', rfl, fun n => strict (ψ.neutral_iff.2 n)⟩

theorem exists_curve (lie : Z.Lie) : ∃ (C : CurveOf k N) (_ : C.c.Spectral), C.c.spectrum.Orders N :=
  let ⟨C, s, _, h, _⟩ := exists_closed_curve k N lie (.id L) (fun _ _ _ _ _ _ _ _ _ h => h) Integers.Large.swaps; ⟨C, s, h⟩

end GaussianFoundations.Points
