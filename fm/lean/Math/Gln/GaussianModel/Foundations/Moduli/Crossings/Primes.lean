import Gln.GaussianModel.Foundations.Moduli.Crossings.LongOrbits
import Gln.GaussianModel.Foundations.Moduli.Crossings.Landau

noncomputable section
namespace GaussianFoundations.Moduli.Crossings
open Filter Topology Set MeasureTheory Real
open _root_.GaussianFoundations.Flow (line)
variable {L : Lin} [World L] [Sheaves L] [Places L] (c : SmoothCurve L)

def primes : Set ℕ := {p | p.Prime ∧ ∃ v, line.HasLength (c.stab v) (log p)}

variable {c} [LocalCrossings c.toCurve] [PrimePowers] [CountsOnce] (r : c.Rigid)
include r

theorem weight_le : ∃ Λ > 0, ∀ n, weight c Λ n ≤ log n + 2 * (log n / n) := by
  obtain ⟨Λ, Λ₀, once⟩ := CountsOnce.out c r
  refine ⟨Λ, Λ₀, fun n => ?_⟩
  by_cases ne : weight c Λ n = 0
  · rw [ne]; positivity
  obtain ⟨one, v, p, i, j, hp, e, lt, l, m⟩ := exists_place c Λ₀ ne
  have two : (2 : ℝ) ≤ n := mod_cast one
  have pos : 0 < log n := log_pos (by linarith)
  have le : log (p ^ i : ℕ) ≤ log n := log_le_log (mod_cast pow_pos hp.1.pos i) (mod_cast e ▸ Nat.le_self_pow (by rintro rfl; simp [e] at one) _)
  refine (once v _ _ _ l lt pos m (isAtom c Λ pos)).trans ?_
  rw [exp_log (by linarith), div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  grw [le]
  field_simp; linarith

theorem plenty_primes : Plenty ((primes c).indicator fun n => log n) := by
  obtain ⟨Λ, Λ₀, le⟩ := weight_le r
  have few := few_log_higher_primePow.add few_log_div_prime
  refine (plenty_weight c Λ₀).mono (few.add few) (fun _ => by positivity) fun n => ?_
  by_cases ne : weight c Λ n = 0
  · exact ne.trans_le (add_nonneg (indicator_nonneg (fun n _ => log_natCast_nonneg n) _) (by positivity))
  obtain ⟨one, v, p, i, j, hp, e, -, l, -⟩ := exists_place c Λ₀ ne
  refine (le n).trans ?_
  by_cases h : n.Prime
  · rw [(h.pow_eq_iff.1 e.symm).1] at l
    simp [show n ∈ primes c from ⟨h, v, l⟩, h, two_mul]
  · have : IsPrimePow n := (isPrimePow_nat_iff n).2 ⟨p, i * j, hp.1, Nat.pos_of_ne_zero fun z => by simp [e, ← pow_mul, z] at one, by rw [e, pow_mul]⟩
    have le : log n / n ≤ log n / 2 := by gcongr; exact mod_cast one
    simp [primes, h, this]; linarith

theorem riemann_of_rigid : _root_.RiemannHypothesis := (plenty_primes r).riemann fun _ => And.left

theorem eventually_oneOrbit : ∀ᶠ p in atTop, p ∈ primes c → c.OneOrbit (log p) := by
  obtain ⟨Λ, Λ₀, le⟩ := weight_le r
  obtain ⟨K, top⟩ := atom_le c Λ₀
  filter_upwards [top, (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (K + 2)] with p top (big : _ < log p) ⟨_, v, l⟩
  obtain ⟨u, m, e⟩ := l.mem
  obtain ⟨v, e⟩ : ∃ v : c.Periodic, line.pos v.period = log p := ⟨⟨v, u, e ▸ l.pos, le_antisymm
    (fun z m => (l.dvd z m).imp fun n k => by ext; simp [k, e]) (Subgroup.zpowers_le.2 m)⟩, e⟩
  refine ⟨v, e, fun v' e' => by_contra fun ne => ?_⟩
  have k : ∀ i, line.pos (![v, v'] i).period = log p := by simp [e, e']
  have low := (Cross.orbits_places ![v, v'] k (by simp [ne, mt Setoid.symm ne])).le_atom c.crosses_total
    (fun i => (![v, v'] i).stab_eq ▸ k i ▸ line.hasLength_zpowers (![v, v'] i).pos) l.pos one_pos (Cross.weight_one (C := c.square) c.smooth (by positivity))
  simp only [Fintype.card_fin, Nat.cast_succ, Nat.cast_zero, Nat.cast_one, one_mul] at low
  obtain o | o := ENNReal.ofReal_le_ofReal_iff'.1 (low.trans top) <;>
    linarith [l.pos, le p, div_le_one_of_le₀ (log_le_self p.cast_nonneg) p.cast_nonneg]

theorem almostAll [Zeros.Riemann] : c.AlmostAllPrimes := by
  classical
  obtain ⟨N, one⟩ := eventually_atTop.1 (eventually_oneOrbit r)
  have h : Plenty ({p : ℕ | p.Prime ∧ c.OneOrbit (log p)}.indicator fun n => log n) :=
    (plenty_primes r).mono (few_log_finset (.range N)) (fun _ => by positivity) fun n => by
      have := log_natCast_nonneg n; have := one n; have : n ∈ primes c → n.Prime := And.left
      simp only [indicator_apply]; grind
  refine (h.hasSqrtPartialSums_primes_diff fun _ => And.left).count.congr_left fun x => ?_
  congr 2; ext p; have := @Nat.Prime.pos p; grind

end GaussianFoundations.Moduli.Crossings
