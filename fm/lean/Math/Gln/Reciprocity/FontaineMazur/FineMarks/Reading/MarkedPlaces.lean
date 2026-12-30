import Gln.Reciprocity.FontaineMazur.FineMarks.Reading.TightPointsGraphs
import Gln.Reciprocity.FontaineMazur.FineMarks.Noise.NoiseBoxCases
import Gln.Reciprocity.FontaineMazur.Boxes.Tight.DisplacedReadings

noncomputable section

open Real Filter FontaineMazurTheory.Traces FontaineMazurTheory.Boxes

namespace FontaineMazurTheory.Fine.HalfLevelBoxReading

variable {Γ : Type} [Group Γ] {B : Base} {W : FrobeniusSetting Γ} {T : Member B W}

theorem Case.isLarge (c : Case T) : FibrePointBoxesNoise.IsLarge W c.X := ⟨c.one_le, c.large⟩

abbrev Case.toFibrePointCaseNoise (c : Case T) (γ : Γ) : FibrePointBoxesNoise.Case T :=
  ⟨c.S, c.k, 1, c.X, γ, c.k_pos, c.k_le, one_pos, c.isLarge, c.sees⟩

theorem noise_scale_pulls_case_scale (γ : Case T → Γ) : (FibrePointBoxesNoise.scale T).Pulls (Case.scale T) fun c => c.toFibrePointCaseNoise (γ c) := by
  have lim : Tendsto (fun c : Case T => c.toFibrePointCaseNoise (γ c)) (Case.filter T) (comap FibrePointBoxesNoise.Case.X atTop) :=
    tendsto_comap_iff.2 fun s h => Case.eventually_of_atTop (Q := (· ∈ s)) h
  exact fun {_} => Scale.pulls_power lim fun c => by dsimp only; linarith [c.one_le_k]

theorem small_rpow (C : ℝ) {a : ℝ} (lt : a < 1) : (Case.scale T).Small fun c => C * (c.k : ℝ) ^ a :=
  noise_scale_pulls_case_scale (fun _ => 1) (FibrePointBoxesNoise.small_rpow C lt)

theorem bounded_mul (C : ℝ) : (Case.scale T).Bounded fun c => C * c.k := Scale.bounded_of_le C fun _ => le_rfl

variable (T) in
theorem exists_readWeight_near : ∃ C, ∀ c : Case T,
    |(c.S.integral (window 1 c.X) fun _ v => T.reader.weight (c.S.frob v)) - T.rank| * (c.k + 1) ≤ C := by
  obtain ⟨C, near⟩ := T.reader.abs_integral_weight_sub_le W
  obtain ⟨K, bound⟩ := T.reader.exists_weight_le
  obtain ⟨X₀, h⟩ := eventually_atTop.1 (FibrePointBoxesNoise.eventually_log_pow_le 2 C)
  refine ⟨max 1 ((4 * K + T.rank) * (log X₀ ^ 3 + 1)), fun c => le_max_iff.2 ?_⟩
  refine (le_total X₀ c.X).imp (fun le => ?_) fun le => ?_
  · have := c.one_le_k.trans c.k_le
    have near := near c.S c.sees.coarse (by linarith) (h _ le) zero_le_one 1
    simp only [inv_one, one_mul, T.isBalanced.total_eq] at near
    exact le_trans (mul_le_mul near (by linarith [c.k_le]) (by positivity) (by positivity)) inv_mul_le_one
  · have := c.pos
    have := log_nonneg c.one_le
    gcongr
    · grw [abs_sub, Nat.abs_cast, abs_of_nonneg (c.S.integral_nonneg fun _ _ _ => NNReal.coe_nonneg _),
        c.S.integral_le (c := K) fun _ _ _ => mod_cast bound _, Window.weight_le_four le_rfl c.pos]
    · exact c.k_le.trans (by gcongr)

variable {J : Type*} (S : Scale J) (c : J → Case T) (le : ∀ j, S.size j ≤ (c j).k)

def fibrePointNoiseMarked : S.Marked fun j => (c j).S.toModel where
  primes j := window 1 (c j).X
  depth j := (c j).X
  weight j _ v := T.elementNoiseWeight ((c j).S.frob v)
  total := T.rank
  nonempty j := (FibrePointBoxesNoise.marked T).nonempty ((c j).toFibrePointCaseNoise 1)
  prime _ _ h := (mem_window.1 h).1
  pos j := (c j).pos
  near := (FibrePointBoxesNoise.exists_weight_near T).imp fun _ h j => le_trans (by grw [le j]) (h ((c j).toFibrePointCaseNoise 1))

def readMarked : S.Marked fun j => (c j).S.toModel :=
  { fibrePointNoiseMarked S c le with
    primes j := window 1 (c j).X
    depth j := (c j).X
    weight j _ v := T.reader.weight ((c j).S.frob v)
    total := T.rank
    near := (exists_readWeight_near T).imp fun _ h j => le_trans (by grw [le j]) (h (c j)) }

end FontaineMazurTheory.Fine.HalfLevelBoxReading
