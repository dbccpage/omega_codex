import Gln.GaussianModel.Foundations.Nullstellensatz.Spins.Power
import Gln.GaussianModel.Foundations.Nullstellensatz.DeFinetti.PositiveFlagPairings
import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.DeFinetti

namespace GaussianFoundations.Nullstellensatz
open Galois GaussianFoundations.Flag Set

variable {K : Lin} [Tensor K] [Complete K]

theorem Spins.exchangeable_statePower (P : Spins) {ρ : RankOneConstantFlag K} {a b : ℝ} (h : IsState (P.sites {0}) ρ) (s : ρ.LawSupportedIn (Icc a b)) (a0 : 0 < a) (ab : a ≤ b) (m) :
    P.Exchangeable a b (m + 1) (P.statePower ρ (m + 1)) := by
  have w := P.isWeight_statePower h.bounded m
  have b0 := a0.trans_le ab
  refine ⟨P.isState_statePower h _, ⟨_, pow_pos a0 _, (P.lawSupportedIn_statePower s a0.le _).mono Icc_subset_Ici_self⟩, P.shuffle_statePower h,
    m, m.lt_succ_self, P.statePower ρ m, (by grind : Iio m = Iio (m + 1) \ {m}) ▸ P.isState_statePower h m, ?_, ?_⟩ <;> rw [← times_const w ‹_›]
  · refine times_mono w (.const a0.le) w (IsWeight.map h.bounded _) le_rfl fun t => ?_
    dsimp only; rw [const_apply]; split_ifs with l
    exacts [(lawSupportedIn_Icc_iff.1 (s.map _)).1.ge.trans (Flag.antitone _ l), bot_le]
  · refine times_mono w (IsWeight.map h.bounded _) w (.const b0.le) le_rfl fun t => ?_
    dsimp only; rw [const_apply]; split_ifs with l
    exacts [le_top, ((lawSupportedIn_Icc_iff.1 (s.map _)).2 t (not_le.1 l)).le]

theorem theorem61_example (rich : Rich K) : ∃ (P : Spins) (σ : ℕ → RankOneConstantFlag K), ∃ h < 0,
    ∀ m ≥ 1, P.Exchangeable (1 / 2) (3 / 2) m (σ m) ∧ entropy (σ m) = m * h := by
  obtain ⟨u, -, -, r⟩ := rich.packings.exists_coin countable_empty
  obtain ⟨S, c, o⟩ := exists_on (u {true})
  obtain ⟨P, rfl, -⟩ := exists_spins c c
  let ρ := (ind (u {true})).shift (1 / 2)
  have s : ρ.LawSupportedIn (Icc (1 / 2) (3 / 2)) := lawSupportedIn_Icc_iff.2 (by simp only [ρ, shift_apply, ind_apply]; clear * -; grind)
  have h : IsState (P.sites {0}) ρ := ⟨((isLat_class _).ind o).shift _, ⟨_, s.mono (Icc_subset_Icc_left (by simp))⟩, by norm_num [ρ, r]⟩
  refine ⟨P, P.statePower ρ, entropy ρ, not_le.1 fun l => ?_, fun | m + 1, _ => ⟨P.exchangeable_statePower h s (by simp) (by norm_num) m, P.entropy_statePower h _⟩⟩
  have p : DeFinettiTheory.Pos (const 1 : RankOneConstantFlag K) := ⟨_, one_pos, 1, by simpa using P.lawSupportedIn_statePower s (by simp) 0⟩
  have e := (p.gibbs ⟨_, one_half_pos, _, s⟩).2 (by rw [DeFinettiTheory.cross, integral_joint_const _ _ _]; simpa [h.mean])
  have := congrArg (fun y : RankOneConstantFlag K => rk (y 1)) e
  norm_num [ρ, ind_apply, const_apply, r] at this

end GaussianFoundations.Nullstellensatz
