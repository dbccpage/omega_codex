import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.Grid.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.ProductBalls.Grid.Main

namespace RankTwoForms.Hybrid.Origins₃
open GaussianFoundations GaussianFoundations.Galois Maass Multi Filter Topology
variable {A A' L : Multi} {n l : ℕ} [NeZero n] {O : Origins₃ A} {u : ℕ → ℕ} {s : Finset (Fin n)} {B : Ball} {ξ : NS (A.scaled u n)} {t : ℝ}

namespace Small
variable (h : O.Small B) (ne : s.Nonempty) (pos : ∀ i, 0 < u i) (top : Tendsto u (hyperfilter ℕ) atTop)
include h ne pos top

theorem coprime_of_mul (p : 0 < l) {X} (x : IsIdeal (A.scaled u n) X) (e : (NS.cls (A.scaled u n) fun i => (X i).whole) = ξ)
    (o : ∀ j ∉ s, ∀ i, NS.degree (j, i) ξ = 0) (z : (O.ball u s B : Cyc ((A.gen n).scaled u n)) * ((A.diag (Fun.tuples n)).ns ξ : Cyc ((A.gen n).scaled u n)) = 0) :
    divisor ((A.gen n).scaled u n) ((fun i => O.ham s B (l * u i)) + fun i => (MultiSurfaceFunctions.map n (A.diag _).emb).subsystemMap (X i)) = 0 := by
  have J : IsIdeal ((A.gen n).scaled u n) fun i => O.ham s B (u i) := by simpa using h.isIdeal_hamming₃ ne pos top one_pos
  have y := (Grid.carries (A.diag (Fun.tuples n))).isPart x.1
  have part := (h.isIdeal_hamming₃ ne pos top p).1.add y
  refine le_antisymm ((divisor_anti ((J.pow l).1.add y) part (.of_forall fun _ => SubsystemClass.add_le_add (Grid.hamming_pow_le₂ ..) le_rfl)).trans ?_) (divisor_nonneg part)
  clear p part
  induction l with
  | zero => simpa using divisor_add_le isIdeal_one y
  | succ l ih => exact (divisor_mul_add_le (J.pow l) J y).trans (add_nonpos ih (Grid.coprime₃ h ne pos top x e o z).le)

end Small
end RankTwoForms.Hybrid.Origins₃
