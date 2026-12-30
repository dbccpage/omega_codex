import Gln.GaussianModel.RankTwo.Points.Cuts.GaussPoints
import Gln.GaussianModel.RankTwo.Points.RandomPoints.TypicalPrimes

namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter ValuedField Knives
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω}

def Sample.Sharp {f : SitedFieldEmbedding S.const.lin K} (Q : Sample S f) (w : Weight Q.P) (m : ℝ → ℝ → Member) (deg : Samp K Q.P → ℝ → Prop) : Prop :=
  ∀ γ > 0, ∀ᶠ k : ℕ in atTop, ∀ R > 0, ∀ᶠ r in atTop, ∀ δ ∈ Set.Icc R⁻¹ R, ∀ ⦃X x b⦄, 0 ≤ b → X.HasRank w x → deg X b →
    (X.map red).SampledCutSharesBounded w ((Q.member (m δ r) ^ k).map red) ((1 + γ) * (b / (k * δ)) + γ) γ

def Sample.SharpTurn {f : SitedFieldEmbedding S.const.lin K} (Q : Sample S f) (w : Weight Q.P) (m : ℝ → ℝ → Member) (deg : Samp K Q.P → ℝ → Prop) : Prop :=
  ∀ γ > 0, ∀ᶠ k : ℕ in atTop, ∀ R > 0, ∀ᶠ r in atTop, ∀ δ ∈ Set.Icc R⁻¹ R, ∀ t ⦃X x b⦄, 0 ≤ b → X.HasRank w x → deg X b →
    (X.map red).SampledCutSharesBounded w ((Q.member ((m δ r).turn t) ^ k).map red) ((1 + γ) * (b / (k * δ)) + γ) γ

theorem Sample.SharpTurn.sharp {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f} {w m deg} (h : Q.SharpTurn w m deg) : Q.Sharp w m deg := fun γ g =>
  (h γ g).mono fun _ h R p => (h R p).mono fun r h δ k => (m δ r).turn_zero ▸ h δ k 0

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Y : Coordinate W}

theorem typical_sharpTurn_gauss [h : BlocksFill Y.toRules] (R : S.Realises Y) : ∀ᶠ F in typicalFar W, ∀ f,
    (F.sample R f).SharpTurn F.gauss (.of · ·) fun X b => F.Algebraic F.gauss.ae X.kernel (F.gauss X.rank * b) := by
  choose N fill using fun j : ℕ => eventually_atTop.1 (h.out (Nat.one_div_pos_of_nat (n := j)))
  filter_upwards [eventually_countable_forall.2 fun j => eventually_countable_forall.2 fun k => eventually_imp_distrib_left.2 (fill j k)] with F fill f γ g
  obtain ⟨j, small⟩ := exists_nat_one_div_lt (show 0 < min (γ / 3) (1 / 2) by positivity)
  replace fill := fill j
  have pos := Nat.one_div_pos_of_nat (α := ℝ) (n := j)
  generalize 1 / (j + 1 : ℝ) = η at small fill pos
  obtain ⟨small, half⟩ := lt_min_iff.1 small
  obtain ⟨C, tight⟩ := Far.exists_tight W pos
  filter_upwards [eventually_ge_atTop (N j), eventually_gt_atTop 0] with k late k0 R R0
  filter_upwards [fill k late _ (Lattices.isCompact_size_le C) R R0] with r fill δ m t X x b b0 rank degree
  have d0 := (inv_pos.2 R0).trans_le m.1
  have one : 0 < 1 - η := by linarith
  refine (Far.wears_gauss (b := b) (tight F) (fill δ m t) rank (by simpa [rank.mean_eq, mul_comm] using degree) (by positivity) pos (by linarith)).mono ?_ ?_
  · rw [div_le_iff₀ one]
    nlinarith [mul_nonneg (show 0 ≤ b / (k * δ) by positivity) (show 0 ≤ γ * (1 - η) - η by nlinarith)]
  · rw [← le_sub_iff_add_le, div_le_iff₀ one]; nlinarith

theorem typical_sharp_gauss [h : BlocksFill Y.toRules] (R : S.Realises Y) : ∀ᶠ F in typicalFar W, ∀ f,
    (F.sample R f).Sharp F.gauss (.of · ·) fun X b => F.Algebraic F.gauss.ae X.kernel (F.gauss X.rank * b) :=
  (typical_sharpTurn_gauss R).mono fun _ h f => (h f).sharp

end RankTwoForms.Points
