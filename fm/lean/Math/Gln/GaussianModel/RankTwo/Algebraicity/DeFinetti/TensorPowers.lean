import Gln.GaussianModel.RankTwo.Algebraicity.DeFinetti.SymmetricStates
import Gln.GaussianModel.RankTwo.Algebraicity.DeFinetti.Flags
import Gln.GaussianModel.MaassForms.RemoteFields.LargeNumbers.Event

noncomputable section
namespace RankTwoForms.Algebraicity₂.DeFinettiTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass GaussianFoundations.Flag Finset

variable {L : Lin} [Tensor L] [Complete L] {P : Spins} {a δ η : ℝ} {X : L.Sub Unit} {x : RankOneConstantFlag L}

def state (a δ : ℝ) (x : RankOneConstantFlag L) : RankOneConstantFlag L := a • (δ • x).shift 1

omit [Complete L] in
theorem isState_state (o : On (P.sites {0}) X) (a0 : 0 < a) (δ0 : 0 < δ) (h : a * (1 + δ * rk X) = 1) : IsState (P.sites {0}) (state a δ (ind X)) :=
  ⟨((((isLat_class _).ind o).smul (isLat_class _) _).shift _).smul (isLat_class _) _,
    ⟨_, (lawSupportedIn_smul (lawSupportedIn_shift (lawSupportedIn_smul (Shadow.lawSupportedIn_ind X) δ0.le) 1) a0.le).mono (Set.Icc_subset_Icc_left (by positivity))⟩,
    by simpa [state, mean_smul, a0.le, δ0.le, add_comm]⟩

theorem meanOn_statePower (h : IsState (P.sites {0}) (state a δ (ind X))) (a0 : 0 < a) (δ0 : 0 < δ) (n Z) :
    (P.statePower (state a δ (ind X)) n).meanOn Z = ∑ j ∈ range (n + 1), a ^ n * weight δ j * rk (atLeast P X (range n) j ⊓ Z) := by
  have e t : state a δ (ind X) t = if t ≤ a then ⊤ else if t ≤ a * (1 + δ) then X else ⊥ := by
    simp only [state, Flag.smul_apply, a0, δ0, shift_apply, ind_apply, div_le_iff₀, sub_le_iff_le_add']; simp [mul_comm]
  generalize state a δ (ind X) = ρ at *
  have q : a < a * (1 + δ) := by nlinarith
  let c j := ∑ i ∈ range j, a ^ n * weight δ i
  have mono : Monotone c := fun _ _ l => sum_le_sum_of_subset_of_nonneg (range_mono l) fun i _ _ => by have := weight_pos δ0 i; positivity
  have succ j : c (j + 1) = a ^ n * (1 + δ) ^ j := by simp only [c, ← mul_sum, sum_weight]
  have prod {B} (l : B ⊆ range n) : ∏ i ∈ range n, a * (if i ∈ B then 1 + δ else 1) = c (#B + 1) := by
    rw [prod_mul_distrib, prod_ite_mem, inter_eq_right.2 l]; simp [succ]
  have step j t (m : t ∈ Set.Ioc (c j) (c (j + 1))) : P.statePower ρ n t = atLeast P X (range n) j := by
    refine le_antisymm ?_ (Finset.sup_le fun B b => ?_)
    · obtain ⟨s, l, k⟩ := exists_between m.1
      refine (inf_top_eq _).ge.trans (P.statePower_inf_le h (Class.top _) ((mono j.zero_le).trans_lt m.1) k fun v v0 k => inf_le_of_left_le ?_)
      by_cases! big : ∃ i ∈ range n, a * (1 + δ) < v i
      · obtain ⟨i, m, l⟩ := big; exact (inf_le m).trans (by simp [e, l.not_ge, (q.trans l).not_ge])
      obtain ⟨B, sub, card⟩ := exists_subset_card_eq <| Nat.le_of_lt_succ <| mono.reflect_lt <| l.trans_le <| k.trans <|
        (prod_le_prod₀ (fun i _ => (v0 i).le) fun i m => by by_cases! l : a < v i <;> simp [l, m, big, not_lt_of_ge, -mem_range]).trans (prod (filter_subset (a < v ·) _)).le
      refine le_sup_of_le (mem_powersetCard.2 ⟨sub.trans (filter_subset ..), card⟩) (Finset.le_inf fun i m => ?_)
      obtain ⟨m, l⟩ := mem_filter.1 (sub m)
      exact (inf_le m).trans (by simp [e, l.not_ge, big i m])
    obtain ⟨l, rfl⟩ := mem_powersetCard.1 b
    refine le_trans (Finset.le_inf fun i _ => ?_)
      ((P.inf_le_statePower h.bounded (fun i => by split_ifs <;> positivity) n).trans (Flag.antitone _ (m.2.trans (prod l).ge)))
    by_cases m : i ∈ B
    · exact (inf_le m).trans (by simp [e, m, q.not_ge])
    · simp [e, m]
  have sc : ρ.LawSupportedIn (.Icc 0 (a * (1 + δ))) := lawSupportedIn_Icc_iff.2 ⟨by simp [e, a0.le], fun t l => by simp [e, l.not_ge, (q.trans l).not_ge]⟩
  rw [meanOn_eq_integral ((P.lawSupportedIn_statePower sc le_rfl n).mono (Set.Icc_subset_Icc_left (by positivity))) (by positivity), mul_pow, ← succ]
  refine (intervalIntegral.sum_integral_adjacent_intervals (a := c) fun _ _ => Antitone.intervalIntegrable fun _ _ _ => by gcongr).symm.trans
    (sum_congr rfl fun j _ => ?_)
  rw [intervalIntegral.integral_congr_ae (g := fun _ => rk (atLeast P X (range n) j ⊓ Z))
    (.of_forall fun t m => by rw [step j t (Set.uIoc_of_le (mono j.le_succ) ▸ m)])]
  simp [c, sum_range_succ]

def remainder (η : ℝ) (d : ℕ) : ℝ := (1 + η) ^ d - 1 - d * η

theorem statePower_near (h : x.LawSupportedIn (.Icc (-η) η)) (h0 : 0 ≤ η) (h1 : η ≤ 1) (d) :
    P.statePower (x.shift 1) d ≤ (copySum P x d).shift (1 + remainder η d) ∧ copySum P x d ≤ (P.statePower (x.shift 1) d).shift (remainder η d - 1) := by
  induction d with
  | zero => simp [remainder, copySum, ← const_zero]
  | succ d ih =>
    have s := lawSupportedIn_shift h 1
    have w : IsWeight (x.shift 1) := ⟨_, s.mono (Set.Icc_subset_Icc_left (by linarith))⟩
    have lo := one_add_mul_le_pow (a := -η) (by linarith) d
    have hi := one_add_mul_le_pow (a := η) (by linarith) d
    have pos : 0 ≤ (1 + -η) ^ d := pow_nonneg (by linarith) d
    have key α β : P.statePower (x.shift 1) d α ⊓ img (P.copy d) x β = ⊥ ∨ ∃ u v, α ≤ u ∧ β ≤ v ∧ 0 ≤ u ∧ -1 ≤ v ∧
        |(u - 1) * v| ≤ remainder η (d + 1) - remainder η d ∧
        P.statePower (x.shift 1) d α ⊓ img (P.copy d) x β ≤ P.statePower (x.shift 1) d u ⊓ img (P.copy d) x v := by
      obtain z | ⟨u, m, a, l⟩ := eq_bot_or_exists_mem_Icc_le (P.lawSupportedIn_statePower s (by linarith) d) (by gcongr <;> linarith) α; · simp [z]
      obtain z | ⟨v, n, b, k⟩ := eq_bot_or_exists_mem_Icc_le (h.map (.ofEmb (P.copy d))) (by linarith) β; · rw [z]; simp
      simp only [add_comm _ (1 : ℝ), Set.mem_Icc] at m
      refine .inr ⟨u, v, a, b, by linarith, by linarith [n.1], ?_, inf_le_inf l k⟩
      calc _ ≤ ((1 + η) ^ d - 1) * η := by rw [abs_mul]; gcongr; exacts [by nlinarith, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 n]
        _ = _ := by simp only [remainder]; push_cast; ring
    refine ⟨times_le (P.isWeight_statePower w d) (w.map _) fun α α0 β β0 => ?_, add_le_iff.2 fun α β => (inf_le_inf_right _ (ih.2 α)).trans ?_⟩
    · simp only [img, map_shift, shift_apply]
      obtain z | ⟨u, v, a, b, u0, _, r, l⟩ := key α (β - 1); · exact z.le.trans bot_le
      refine l.trans ((inf_le_inf_right _ ((ih.1 u).trans (shift_apply ..).le)).trans (inf_le_add _ _ ?_))
      nlinarith [(abs_le.1 r).2]
    simp only [shift_apply]
    obtain z | ⟨u, v, a, b, u0, _, r, l⟩ := key (α - (remainder η d - 1)) β; · exact z.le.trans bot_le
    exact l.trans (le_trans (by simp) (inf_le_times (P.isWeight_statePower w d) (w.map _) u0 (b := v + 1) (by linarith) (by linarith [(abs_le.1 r).1])))

theorem meanOn_state (h : x.LawSupportedIn (.Icc (-3) 3)) (a0 : 0 < a) (δ0 : 0 ≤ δ) (δ1 : δ * 3 ≤ 1) (d Z) :
    |(P.statePower (state a δ x) d).meanOn Z / a ^ d - rk Z - δ * (copySum P x d).meanOn Z| ≤ remainder (δ * 3) d := by
  have s := lawSupportedIn_smul h δ0; rw [mul_neg] at s
  obtain ⟨l, k⟩ := statePower_near (P := P) s (by positivity) δ1 d
  replace l := meanOn_mono l Z; replace k := meanOn_mono k Z
  rw [meanOn_shift, copySum_smul δ0, meanOn_smul δ0] at l k
  rw [state, Remote.Good.statePower_smul ⟨_, (lawSupportedIn_shift s 1).mono (Set.Icc_subset_Icc_left (by linarith))⟩ a0, meanOn_smul (by positivity),
    mul_div_cancel_left₀ _ (by positivity), abs_le]
  have : 0 ≤ remainder (δ * 3) d := by rw [remainder]; linarith [one_add_mul_le_pow (a := δ * 3) (by linarith) d]
  constructor <;> nlinarith [rk_le_one Z]

end RankTwoForms.Algebraicity₂.DeFinettiTheory
