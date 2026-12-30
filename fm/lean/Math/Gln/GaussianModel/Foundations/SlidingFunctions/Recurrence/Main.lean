import Gln.GaussianModel.Foundations.SlidingFunctions.Recurrence.Limit
import Gln.GaussianModel.Foundations.SlidingFunctions.Recurrence.Crossing
import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Main
import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.Scrambling.Main
import Gln.GaussianModel.Foundations.SlidingFunctions.Box.Crossing
import Gln.GaussianModel.Foundations.SlidingFunctions.MaximumPrinciple.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.Curves.Defs
import Gln.GaussianModel.Foundations.Motives.Recurrence.Main

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Real Polynomial Set RecurrentFamily
open GaussianFoundations.Integers (Cover)
variable {L : Lin} [World L] {ℓ r : ℕ} [hℓ : Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {Z : Flow} {M : Coefs ℓ} {β : ℝ} {Q : ℕ → ℤ[X]}

theorem RecurrentFamily.exists_family {D : PrimeDivisors L Nat.Primes} (T : Tower D Z) (c : Lead R) (B : Frame M) [Values T] [Ladder T c M] [Maximum T c B]
    {a₀ : ℝ} (p : 0 < a₀) (a₁ : ℝ) : ∃ F : Family T c M, F.Sees a₀ a₁ := by
  obtain ⟨N, pos, max, hides⟩ := ((eventually_gt_atTop 0).and ((Maximum.out (T := T) (c := c) (B := B)).and
    (Scrambling.hides_mul (c := c) (8 * B.top) a₁ a₀ p (1 / 4) (by simp)))).exists
  obtain ⟨K, e⟩ := Control.exists_digits (ℓ := ℓ) (Finset.range (2 * N))
  let F : Family T c M := ⟨B, N, pos, (K.u · / K.U), K.reads_u.finitary.map fun a : ℕ => a / K.U, fun x => by
    rw [abs_div, Nat.abs_cast, abs_of_pos K.U_pos, div_le_one K.U_pos, Control.U]; exact mod_cast (K.u_lt x).le, fun _ => T.fixed_box c B pos⟩
  exact ⟨F, eventually_atTop.2 ⟨_, max⟩, fun n l t z v d σ a => hides K a (BesselInequality.isPairing_response v d (T.norm_box_le c B pos l .zero t z))
    (BesselInequality.ignores_of_on v d (F.on_box (S := ∅) l .zero t z fun _ _ _ _ => rfl) (by simp [disjoint_right])) ((M.ample pos l 0 σ).variesOn le_rfl fun _ _ _ => rfl) (by simp [e])⟩

theorem Ground.recurrence_theorem {Θ : GaussianFoundations.Integers.Theta L} {F : Frobenii Θ.primes} (G : Ground Θ F) (E₁ : Extension Θ F Z) (c : Lead R) (B : Frame M)
    [Values (G.tower E₁)] [Ladder (G.tower E₁) c M] [Maximum (G.tower E₁) c B] (S : M.RecurrenceHypothesis r β Q) :
    ∃ (Z₀ : Flow) (M₀ : Cover Θ Z₀), ∀ (Z : Flow) (E : Extension Θ F Z), M₀.field ≤ E.field → E.RecurrenceConclusion M r β := by
  have := G.large
  choose C X j recur holds h using fun n : ℕ =>
    have p : (0 : ℝ) < 1 / (n + 1) := by positivity
    have k := (exists_family (G.tower E₁) c B (mul_pos (exp_pos β) p) (exp β * (r + r))).choose_spec
    (Family.exists_settles _ S F).choose_spec.exists_recurrent S p k
  choose Y N _ along using fun n => G.appendix.recurrence (recur n)
  obtain ⟨Z₀, M₀, -, le⟩ := G.appendix.composita Y N
  refine ⟨Z₀, M₀, fun Z E sub ε e => ?_⟩
  obtain ⟨n, small⟩ := exists_nat_one_div_lt (div_pos e three_pos)
  obtain ⟨mem, z, -, -, eq⟩ := along n
  obtain ⟨l, holds⟩ := holds n ((recur n).liesAlong E.toCover fun ξ => sub (le n ((eq ξ).2 ▸ (N n).act.mem _ mem)))
  obtain ⟨δ, d, ret⟩ := placesOver_not_rampDist_le (G.old E) holds (ε := 1 / 32) (c := 4⁻¹) (by simp) (by simp)
  obtain ⟨δ', d', ball⟩ := Metric.isOpen_iff.1 ((M.isOpen_level (j n)).preimage (map_continuous E.galois)) 1 (by simp)
  refine ⟨l.toFun, l.continuous, l.add, l.pos, min δ δ', lt_min d d', ?_⟩
  filter_upwards [ret, h n, eventually_good M] with p ret h g near σ f
  have one : E.galois (l.toFun (log p)) = 1 := (TotallyDisconnectedSpace.eq_of_continuous _ ((map_continuous E.galois).comp l.continuous) _ 0).trans
    (by simp [show l.toFun 0 = 1 by simpa using l.add 0 0])
  have tr := (trace_pow S g f 1).2
  rw [pow_one, Nat.cast_one, one_mul, mul_comm β, ← rpow_def_of_pos (GaussianFoundations.Integers.prime_pos p), mul_comm] at tr
  refine tr ▸ mul_le_mul_of_nonneg_right (le_trans (by linarith) (h ?_ (ret (near.mono fun v k => k.trans_le (min_le_left ..))))) (by positivity)
  filter_upwards [near, E.galois_θ p, E₁.galois_θ p] with v k a b
  simpa [one, a, b] using @ball (E.θ (p, v) * (l.toFun (log p))⁻¹) (by
    rw [Metric.mem_ball, ← dist_mul_right _ _ (l.toFun (log p))]; simpa using k.trans_le (min_le_right ..))

end GaussianFoundations.SlidingFunctions
