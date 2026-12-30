import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.Main
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Measure.ToricNumberLimits

namespace FormsAsCovers.Tests.Stage
open Grand Grand.Limit FormsAsCovers.Graph
variable {K P E : Type} [GaussianFoundations.Laurent.OpField K] [AddCommGroup E] {d m : ℕ} [Meets d P] {Y : Numbers E m} {val : P → Val E} (c : Computes Y val) (dim : m = d + 1)
include c dim

theorem volume_eq {Q} (q : IsPolytope Q) : volume (Q ∘ val) = Y.num (Chow.of Q ^ m) / m.factorial := by
  subst dim
  simpa [volume, Function.comp_def] using congrArg (· / ((d + 1).factorial : ℝ)) (c (j := d + 1) fun _ => q.toric)

theorem exist (unit : ∀ u, u ∈ units P ↔ ∃ φ, (val · φ) = u) (h : ∀ s : Finset E, ∃ (E' : Type) (_ : AddCommGroup E') (_ : Module ℚ E') (f : E' →+ E)
    (X : Variety K E' m), ↑s ⊆ Set.range f ∧ X.numbers = Y.comap f) : Exist K P := fun s fin l => by
  choose! φ e using fun u (m : u ∈ s) => (unit u).1 (l m)
  obtain ⟨E', _, _, f, X, k, n⟩ := h (fin.image φ).toFinset
  subst dim
  refine ⟨⟨E', X, fun p => (val p).comp f, fun ψ => (unit _).2 ⟨f ψ, rfl⟩, fun {Q} q => ?_⟩, fun u m => ?_⟩
  · refine .trans ?_ (volume_eq c rfl (q.comp f)).symm
    simp [X.vol_eq q, n, Chow.map_of, q.toric]
  · exact (k (a := φ u) (by simpa using ⟨u, m, rfl⟩)).imp fun ψ w => .trans (funext fun p => congrArg (val p) w) (e u m)

end FormsAsCovers.Tests.Stage
