import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Windows.DigitsBlockCount
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Windows.LetterDistance

namespace SteinbergRankThree.Separation
open GaussianFoundations Filter Topology Finset

variable [Datum] {δ d : ℝ}

theorem eventually_steps (B : ℝ) (J : ℤ) (l : ℕ) (d0 : 0 < d) : ∀ᶠ ρ in atTop, ∀ g : Addr → ℝ, Continuous g → (∀ u, |g u| ≤ B) →
    ∀ S, IsPreconnected S → ∀ u ∈ S, ∀ u' ∈ S, mean ρ (fun t => g (re u + t)) + 3 * l * d ≤ mean ρ (fun t => g (re u' + t)) →
    ∃ p : Fin l → RealAddress, (∀ a, p a ∈ S) ∧ ∀ a b, b < a → ∀ v v', ‖dilRe J v‖ ≤ 1 → ‖dilRe J v'‖ ≤ 1 →
      mean ρ (fun t => g (re (p b) + re v' + t)) + d ≤ mean ρ fun t => g (re (p a) + re v + t) := by
  obtain ⟨C, c0, hC⟩ := exists_norm_le_dilRe J
  filter_upwards [eventually_mean_shift B C d0] with ρ h g c b S con u m u' m' le
  have (a : Fin l) : ∃ p ∈ S, mean ρ (fun t => g (re p + t)) = mean ρ (fun t => g (re u + t)) + 3 * a * d :=
    con.intermediate_value m m' (f := fun p => mean ρ fun t => g (re p + t)) (Continuous.continuousOn (by fun_prop))
      ⟨le_add_of_nonneg_right (by positivity), le_trans (by gcongr; exact a.2.le) le⟩
  choose p mp e using this
  have k a v (m : ‖dilRe J v‖ ≤ 1) : |mean ρ (fun t => g (re (p a) + re v + t)) - mean ρ fun t => g (re (p a) + t)| ≤ d := by
    simpa only [add_assoc, add_comm (re v)] using h (fun t => g (re (p a) + t)) (by fun_prop) (fun _ => b _) v ((hC v).trans (by nlinarith))
  refine ⟨p, mp, fun a b lt v v' m m' => ?_⟩
  have : (b : ℝ) + 1 ≤ a := mod_cast lt
  nlinarith [abs_le.1 (k a v m), abs_le.1 (k b v' m'), e a, e b]

namespace Coords
variable {K : Lin} [Tensor K] {𝒞 : Coords K} (al : 𝒞.IsAlgebraic) (ch : 𝒞.Charts Unit)
include al

theorem realWindows_of_clear (e : 0 < δ) : ∀ᶠ R in atTop, ∀ good : Val K → CMPoint → Prop,
    (∀ P y, good P y → ∀ u, 𝒞.Clear P δ R y (re u)) → RealWindows ch good := by
  filter_upwards [ch.digits_separate_clear_blocks al e] with R few good cl
  refine ⟨⟨δ / 2, half_pos e, ?_⟩, fun {N ε} n0 e => ?_⟩
  · filter_upwards [eventually_le_mean 1 R (half_pos e)] with R' h P y g u v m
    refine (sub_half δ).ge.trans (h _ (by fun_prop) (fun _ => 𝒞.abs_gap_le ..) δ fun w => ?_)
    simpa only [meanGap, map_add, add_assoc, add_left_comm (re w)] using cl P y g (u + w) v m
  obtain ⟨l, few⟩ := few N n0 1
  obtain ⟨d, d0, hd⟩ := exists_pos_mul_lt (half_pos e) (3 * l)
  refine ⟨d, d0, fun κ B => ?_⟩
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt κ one_lt_dilRatio
  filter_upwards [eventually_steps B J l d0] with ρ st
  obtain ⟨R₀, big⟩ := eventually_atTop.1 (eventually_mean_units 1 1 B ρ (half_pos e))
  refine ⟨R₀, fun P y gd r r0 g c b A => ?_⟩
  have k u u' : mean ρ (fun t => g (re u' + t)) - mean ρ (fun t => g (re u + t)) ≤ ε / 2 := by
    by_contra! lt
    obtain ⟨p, -, h⟩ := st g c b _ isPreconnected_univ u trivial u' trivial (by linarith)
    exact few (J := J) (fun a _ => re (p a)) r0 (by simp) (fun a _ v i => by rw [← map_add, ← re_dilRe]; exact cl P y gd _)
      (A.mono le_rfl (by simpa using hJ.le) fun _ _ => id) fun a b lt v v' m m' => h a b lt _ _ (m _) (m' _)
  refine ⟨mean ρ fun t => g (re 0 + t), fun R' le u => ?_⟩
  simpa using big R' le (fun t => g (re u + t)) (by fun_prop) (fun _ => b _) (mean ρ fun t => g (re 0 + t)) (ε / 2) fun v => by
    simp only [← add_assoc, ← map_add]
    exact abs_sub_le_iff.2 ⟨k .., k ..⟩

include ch in
theorem clear_of_good (e : 0 < δ) : ∀ᶠ R in atTop, ∀ᶠ R₁ in atTop, ∀ P y, 𝒞.Good δ R R₁ P y → ∀ u, 𝒞.Clear P (δ / 2) R y (re u) := by
  obtain ⟨B, -, s, s0, s1, dig⟩ := ch.digits al (half_pos e)
  obtain ⟨l, few⟩ := ch.count one_ne_zero s0 s1 (1 + B)
  obtain ⟨d, d0, hd⟩ := exists_pos_mul_lt (half_pos e) (3 * l)
  obtain ⟨C, V, hV, test⟩ := ch.apart_spread al d0
  obtain ⟨r, r0, -, hr⟩ := exists_levelCell_subset_add hV
  obtain ⟨j, hj, j0⟩ := ((eventually_dilSet_subset s r0).and (eventually_le_atBot 0)).exists
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (C + l * (B * dilRatio)) one_lt_dilRatio
  obtain ⟨M, m0, hM⟩ := exists_norm_le_dilRe (J - j)
  filter_upwards [dig, test, eventually_steps 1 J l d0] with R dig test st
  filter_upwards [eventually_ge_atTop M] with R₁ big P y gd u
  obtain ⟨m, hm, le⟩ := ((eventually_dilRe_le ‖u‖ one_pos).and (eventually_ge_atTop (J - j))).exists
  replace hm := hm u le_rfl
  induction m, le using Int.leInduction generalizing u with
  | base => exact fun v sh => (half_le_self e.le).trans (gd u ((hM u).trans (by nlinarith)) v sh)
  | succ m le ih =>
    intro w sh
    by_contra! lt
    obtain ⟨p, mp, h⟩ := st (fun x => 𝒞.gap P 𝒞.ruler y y x (x + re w)) (by fun_prop) (fun _ => 𝒞.abs_gap_le ..)
      _ ((convex_closedBall 0 1).linear_preimage (dilRe (m + 1)).1).isPreconnected u (by simpa using hm) 0 (by simp) (by
        have := gd 0 (by simp; linarith) w sh
        simp only [meanGap, add_right_comm _ _ (re w)] at this lt ⊢
        linarith)
    have A := test P (fun _ => y) (dilSet j (levelCell 1 s)) 1 0 (fun k => ⟨(), 𝒞.ruler, 1, 0, ![0, re w] k⟩) zero_le_one
      (fun _ => ⟨rfl, fun v m => Set.add_subset_add_left 𝒞.ruler_add (hr 1 (by simpa using hj 1 m))⟩) (by simp [Letter.degree])
    refine few (J := J) (fun a _ => re (p a)) j0 (by simp) (((A.or (Charts.Apart.sum univ fun a _ => dig P _ 1 (fun _ => re (p a)) j 1)).or
      (dig P _ 1 0 j J)).mono le_rfl (by simp; linarith) fun _ _ => id) fun a b le v v' mv mv' t => ?_
    obtain lt | rfl := le.lt_or_eq
    · exact .inl (.inl (by simpa [Gauge.spread, Letter.val, gap, add_right_comm _ _ (re w)] using h a b lt _ _ (mv ()) (mv' ())))
    obtain ⟨o, i, mi, sh⟩ := t.resolve_left (by simp)
    have ji := (mem_Icc.1 mi).1
    obtain i1 | i1 := le_or_gt i 1
    · refine .inl (.inr ⟨b, mem_univ _, o, i, mem_Icc.2 ⟨ji, i1⟩, Clear.tells ?_ sh (by rw [re_dilRe, map_sub]; noncomm_ring)⟩)
      rw [add_sub_cancel_left, ← re_dilRe]
      exact ih _ (by rw [dilRe_dilRe]; exact (norm_dilRe_anti (by omega) _).trans (mv o))
    refine .inr ⟨o, i, mi, Clear.tells ?_ sh (by rw [re_dilRe, map_sub]; noncomm_ring)⟩
    simp only [Pi.zero_apply, sub_zero, ← map_add, ← re_dilRe]
    refine ih _ ?_
    have k x (h : ‖dilRe (m + 1) x‖ ≤ 1) : ‖dilRe (m + i) x‖ ≤ 1 / 2 := by
      have := norm_dilRe_le 1 (dilRe (m + 1) x)
      rw [dilRe_dilRe] at this
      exact (norm_dilRe_anti (by omega) x).trans (this.trans (by linarith))
    grw [dilRe_dilRe, map_add, norm_add_le, k _ (by simpa using mp b), k _ ((norm_dilRe_anti (by omega) _).trans (mv o))]
    norm_num

theorem realWindows (e : 0 < δ) : ∀ᶠ R₀ in atTop, ∀ᶠ R₁ in atTop, RealWindows ch (𝒞.Good δ R₀ R₁) := by
  filter_upwards [clear_of_good al ch e, realWindows_of_clear al ch (half_pos e)] with R h k using h.mono fun _ => k _

end Coords
end SteinbergRankThree.Separation
