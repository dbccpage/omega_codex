import Gln.GaussianModel.Foundations.Motives.ClassicalTheorems.PrimeWeights
import Gln.GaussianModel.Foundations.Motives.ClassicalTheorems.IntervalWeights
import Gln.GaussianModel.Foundations.Motives.ClassicalTheorems.Kronecker
import Gln.GaussianModel.Foundations.Motives.ClassicalTheorems.Exactness
import Gln.GaussianModel.Foundations.Motives.ClassicalTheorems.TrivialAction
import Gln.GaussianModel.Foundations.Motives.Arithmetic.Angles
import Gln.GaussianModel.Foundations.RiemannHypothesisAndCodes

namespace GaussianFoundations.Motives
open Filter Integers

instance primeWeights : PrimeWeights := Classic.primeWeights (Main.hecke ℚ 1)

instance angleFacts : AngleFacts where
  three_primes _ _ _ inj good := Classic.three_primes inj (fun a => (good a).prime) (fun a _ => (good a).norm_angle) fun a _ => (good a).isAlgebraic_angle
  dirichlet S := by simpa only [Subtype.forall] using Classic.exists_seq (fun p : {p // S.Good p} => p.2.prime.log_pos) fun p _ => p.2.norm_angle
  carries {L _ _ _ D Z _ _ r _ _} S π meas pos near := by
    have large : Tendsto (fun p : Nat.Primes => p.1) cofinite atTop := Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite
    have good : ∀ᶠ p : Nat.Primes in cofinite, S.Good p := (large.eventually S.pure).mono fun p h => h p.2
    have same := Classic.most_eq meas π (B := fun p => {z | z ∈ S.angles p}) (r := r) (good.mono fun p h =>
      ⟨fun z m => by simpa using h.norm_angle m, (Classic.encard_multiset _).trans (by rw [h.card_angles])⟩) near
    refine ⟨Classic.range_eq π (Set.infinite_of_forall_exists_gt fun a => ?_), same⟩
    have := PrimeWeights.neBot_most D
    obtain ⟨x, e, h, l⟩ := ((most_iff.1 same).and (most_le_likely (likely_of_ae (Q := fun x => S.Good x.1 ∧ a < x.1.1)
      ((good.and (large.eventually_gt_atTop a)).mono fun _ h => .of_forall fun _ => h)))).exists
    exact ⟨x.1, ⟨x.1.2, _, pos x, fun z m => h.isAlgebraic_angle (e.le m)⟩, l⟩

end GaussianFoundations.Motives
