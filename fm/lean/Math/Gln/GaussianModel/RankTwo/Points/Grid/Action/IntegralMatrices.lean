import Gln.GaussianModel.RankTwo.Points.Grid.Action.ValuedLimit
import Gln.GaussianModel.RankTwo.Points.Rows.IntegralMatrixAction
import Gln.GaussianModel.RankTwo.Points.FarLegs

namespace RankTwoForms.Points.Grid.Action
open GaussianFoundations Maass Planes Lin.Sub ValuedField Component Filter Topology
open GaussianFoundations.Laurent (Op)
open GaussianFoundations.Motives (Qbar)
open Maass.Reduction.ValuationRanks.Valuations (ord)
open Rows (IntegralAtPrime power_one_nonneg)
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (F : Far W)

theorem ord_pos : ∀ᶠ i in F.𝒰, 0 < ord (power W (F.p i) 1) (F.v i) := by
  by_contra n
  obtain ⟨X, _, e⟩ := F.limit.exists_lim (scalarGraph 1)
  have := tendsto_nhds_unique_of_eventuallyEq (F.limit.tendsto_test_lim (θ := 1) .snd X) (F.limit.tendsto_test_lim (θ := 2) .snd X) <|
    (F.𝒰.eventually_not.2 n).mono fun _ h => by simp [testAt, (not_lt.1 h).antisymm (by simp)]
  norm_num [e, test_scalarGraph] at this

variable {Q : F.I → Width τ} (Φ : ∀ i, Frame W (Q i)) {S : Set Site} (s : ∀ i, (Φ i).sites = S)
include s

theorem exists_converges {a : ∀ i, _} (h : ∀ i, Entries (IntegralAtPrime W (F.p i)) (a i)) :
    ∃ f, Converges F.limit (fun i => (Φ i).act (a i)) f ∧ opImage f (ball 0) = (lat f.graph).map .snd := by
  obtain ⟨i⟩ := nonempty_of_neBot (F.𝒰 : Filter F.I)
  have : HasLim fun i => ((Φ i).act (a i)).graph := .of_on (s i ▸ (Φ i).finite.countable) fun i => s i ▸ (Φ i).on_act (h i).adm
  obtain ⟨f, e, k⟩ := exists_op (Γ := F.limit.lim fun i => ((Φ i).act (a i)).graph) (F.limit.rk_lim_eq (by simp)) <|
    F.limit.test_lim_eq (θ := 1) (tendsto_nhds_of_eventually_eq ((ord_pos F).mono fun i o => by
      rw [testAt_eq_redAt power_one_nonneg o one_pos, mul_one, ← (Φ i).graph_modAt power_one_nonneg o o (h i)]; simp))
  exact ⟨f, ⟨e⟩, e ▸ k⟩

theorem image_scalar {w : ℝ} (z : 0 ≤ w) {f} (h : Converges F.limit (fun i => (Φ i).act fun n => ((F.p i : ℕ) : Qbar) ^ ⌊w * τ.N n⌋₊ • 1) f) :
    opImage f (ball 0) = ball w := by
  have int (i) : IntegralAtPrime W (F.p i) fun n => ((F.p i : ℕ) : Qbar) ^ ⌊w * τ.N n⌋₊ := Powers.nat _ (.of_ratio ((Width.N τ).ratio_floor z))
  obtain ⟨g, k, e⟩ := exists_converges F Φ s fun i => .scalar (int i)
  obtain rfl := h.unique k (by simp)
  obtain ⟨G, -⟩ := Frame.exists_fresh (.N τ) W Set.countable_empty
  rw [e]; refine eq_ball_of_len (map_le_ball _ (lat_le_ball _)) z fun θ p l => ?_
  have := h.1
  rw [← mul_test _ _ p, h.eq, F.limit.test_lim_eq (c := 1 - w / θ) (tendsto_nhds_of_eventually_eq ((ord_pos F).mono fun i o => ?_)) p]
  · field_simp
  let D : Rows.Depth W := ⟨_, _, θ, o, p⟩
  have := D.range_scalar G z
  rw [Width.scale_N, mul_one] at this
  rw [testAt_eq_redAt power_one_nonneg o p, (Φ i).scalar_eq G (int i).adm, ← G.graph_modAt power_one_nonneg o (mul_pos o p) (.scalar (int i)),
    ← D.rk_ball z l, ← this]
  exact congrArg rk (relImage_top ..).symm

end RankTwoForms.Points.Grid.Action
