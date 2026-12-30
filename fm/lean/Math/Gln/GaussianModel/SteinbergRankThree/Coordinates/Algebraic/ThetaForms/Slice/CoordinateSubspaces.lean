import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.ThetaForms.Slice.JetReadings

noncomputable section

namespace SteinbergRankThree.Lam
open GaussianFoundations Maass RankTwoForms Half Filter Topology Matrix MeasureTheory
open Fintype (card)

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P H : Type} [Leaf P] {c : ℝ}

theorem ordinary_indicator {ι : σ → Type} [∀ i, DecidableEq (ι i)] (C : ∀ i, Finset (ι i)) :
    Ordinary fun i => diagonal fun u => if u ∈ C i then 1 else 0 :=
  .of_int ⊥ fun _ _ _ => by rw [diagonal_apply]; split_ifs; exacts [one_mem _, zero_mem _, zero_mem _]

namespace Jets

variable (J : Jets K P) (C : ∀ i, Finset (J.Idx i))

def keep : Bop K := ordOp K J.chart fun i => diagonal fun u => if u ∈ C i then 1 else 0

theorem on_keep : (J.keep C).On J.chart.sites := on_ordOp ..

theorem keep_mul_keep : J.keep C * J.keep C = J.keep C := by
  rw [keep, ← ordOp_mul _ (ordinary_indicator C) (ordinary_indicator C)]; simp +contextual

theorem norm_keep : ‖J.keep C‖ ≤ 1 := norm_ordOp_le_one (C := 1) _ (.of_forall fun _ _ _ => by rw [diagonal_apply]; split_ifs <;> simp)

theorem exists_finsets {m : σ → ℕ} (t : Tendsto (fun i => (m i / σ.N i ^ card (Var P) : ℝ)) σ.𝒰 (𝓝 c)) (l : c < 1 / (card (Var P)).factorial) :
    ∃ C : ∀ i, Finset (J.Idx i), ∀ᶠ i in σ.𝒰, (C i).card = m i := by
  refine (skolem (P := fun i (C : Finset (J.Idx i)) => C.card = m i)).1 ((t.eventually_le_const l).mono fun i h => ?_)
  have := σ.N_pos i
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm] at h
  have := Nat.le_of_mul_le_mul_left (le_trans (mod_cast h) (le_card_jet (P := P) this)) (Nat.factorial_pos _)
  simpa using Finset.exists_subset_card_eq (s := .univ) (this.trans (J.card_jet_le_card i))

end Jets

theorem Cuts.rank_cut_keep [TopologicalSpace H] [MeasureSpace H] (L : Cuts K P H) {Z : Set H} (z : MeasurableSet Z) {C : ∀ i, Finset (L.Idx i)}
    {m : σ → ℕ} (t : Tendsto (fun i => (m i / σ.N i ^ card (Var P) : ℝ)) σ.𝒰 (𝓝 c)) (e : ∀ᶠ i in σ.𝒰, (C i).card = m i) :
    (L.cut Z * L.keep C).rank = L.unit * volume.real (Z ∩ L.window) * c := by
  classical
  have n (i) : Nonempty (L.Idx i) := (L.exists_deg i (d := 0) (by simpa using σ.N_pos i)).nonempty
  have o := ordinary_indicator C
  rw [(L.on_cut Z).rank_mul (L.on_keep C) L.disjoint, Jets.keep, rank_ordOp_of_one (ordOp_eq_one.1 L.chart_one) o]
  refine tendsto_nhds_unique_of_eventuallyEq ((L.rank_cut z).mul (tendsto_ordRank_of_regular (.of_forall n) (by simp +contextual) o o))
    (t.const_mul _) (e.mono fun i e => ?_)
  simp [rank_diagonal, ← e]; field_simp

end SteinbergRankThree.Lam
