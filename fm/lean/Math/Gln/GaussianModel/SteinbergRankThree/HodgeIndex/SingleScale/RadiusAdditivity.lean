import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.SingleScale.Main
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.SingleScale.StableRadius

namespace SteinbergRankThree.Hodge.Variety.IsSharp
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Family

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} (sharp : V.IsSharp) {X Y : Sys Ω} {ε η η' θ a b c : ℝ}

theorem of_pairs {A B : (ℕ → Sys Ω × ℝ) → Prop} {P : (Sys Ω × ℝ) × Sys Ω × ℝ → Prop} (a : ∀ᶠ p in (single sharp).pads (η * (single sharp).unit ·), A p)
    (b : ∀ᶠ p in (single sharp).pads (η' * (single sharp).unit ·), B p) (h : ∀ p q, A p → B q → ∃ n, P (p n, q n)) : ∀ᶠ p in V.pads η ×ˢ V.pads η', P p := by
  obtain ⟨⟨S, s, a⟩, T, t, b⟩ := And.intro (Family.eventually_pads.1 a) (Family.eventually_pads.1 b)
  simp only [single_unit, mul_one] at s t
  by_contra! no
  choose p m bad using fun n => frequently_iff.1 no (prod_mem_prod (s n) (t n))
  exact (h _ _ (a _ (.of_forall fun n => (m n).1)) (b _ (.of_forall fun n => (m n).2))).elim bad

variable [Complete Ω]

theorem eventually_le_rad {X} (x : (single sharp).Over X) (w : 0 < θ) (p : 0 < a) (lt : c < (single sharp).radius X a) :
    ∀ᶠ n in (single sharp).𝒰, ∀ᶠ q in V.pads θ, c ≤ (q.1 * X n).rad V.const q.2 a := by
  simpa only [single_unit, mul_one] using eventually_of_pads (P := fun n q => c ≤ (q.1 * X n).rad V.const q.2 a) <|
    ((single sharp).eventually_isPad w).mono fun q pad => (sharp.tendsto_rad (pad.over.mul x) pad.pos p).eventually_const_le <| lt.trans_le <|
      x.isHull.mean.mono (isHull_hullIn (pad.over.mul x).sourced pad.pos).mean p.le fun t _ => pad.hull_le x (sq_nonneg t)

theorem eventually_rad_mul (add : (single sharp).RadiiAdd) (tame : V.IsTame) (x : X.Over V.const V.field) (y : Y.Over V.const V.field) (w : 0 < η)
    (w' : 0 < η') (t : 0 < θ) (a0 : 0 < a) (b0 : 0 < b) (e : 0 < ε) : ∀ᶠ p in V.pads η ×ˢ V.pads η', ∀ Z : Sys Ω, Z.IsSub V.const (p.2.1 * Y) →
      ε * (p.2.1 * Y).rank ≤ Z.rank → ∀ r, (Z = p.2.1 * Y ∧ r = b ∨ r = b + b ^ 2 / ε) → ∀ᶠ q in V.pads θ,
        (p.1.1 * X).rad V.const p.1.2 a + Z.rad V.const p.2.2 b - ε ≤ (q.1 * (p.1.1 * X * Z)).rad V.const q.2 (a + r) := by
  refine sharp.of_pairs (((single sharp).eventually_isPad w).and (hullIn_eq_const tame x w))
    (((single sharp).eventually_isPad w').and (((isTame_const _ tame y).comparable w').and (hullIn_eq_const tame y w'))) fun p q ⟨pad, hx⟩ ⟨pad', h, hy⟩ => ?_
  by_contra! no
  choose Z sub large r cap bad using no
  obtain ⟨σ, s⟩ := exists_hasShare (𝓕 := single sharp) (.of_forall sub)
  have o : (single sharp).Over fun n => (p n).1 * X := pad.over.mul (isTame_const _ tame x).over
  replace h := h Z σ (e.trans_le (ge_of_tendsto s.share (Eventually.mono pad'.over fun n o => (le_div_iff₀ (o.mul y).pos).2 (large n)))) s
  obtain ⟨c, c0, cap, le⟩ : ∃ c > 0, (∀ᶠ n in (single sharp).𝒰, r n = c) ∧
      meanRadius ((single sharp).hullIn Z fun n => (q n).2) b ≤ (single sharp).radius Z c + ε / 2 := by
    obtain cap | cap := (single sharp).𝒰.eventually_or.1 (.of_forall cap)
    · obtain ⟨z, cap⟩ := eventually_and.1 cap
      refine ⟨b, b0, cap, le_add_of_le_of_nonneg ?_ (half_pos e).le⟩
      simp only [meanRadius, hullIn_congr z (.of_forall fun _ => rfl), hull_congr z, hy _ (sq_nonneg _), le_rfl]
    refine ⟨_, by positivity, cap, (h.radius_le b0 (le_add_of_nonneg_right (by positivity))).trans (add_le_add le_rfl ?_)⟩
    exact (div_le_iff₀ (by positivity)).2 (by linear_combination (norm := (apply le_of_eq; field)) ε * b0.le)
  have e4 : 0 < ε / 4 := by positivity
  obtain ⟨n, rfl, hi, lo⟩ := (cap.and ((((sharp.tendsto_rad o pad.pos a0).add (sharp.tendsto_rad h.over h.pos b0)).eventually_le_const
    (lt_add_of_pos_right _ e4)).and (sharp.eventually_le_rad (o.mul h.over) t (add_pos a0 c0) (sub_lt_self _ e4)))).exists
  obtain ⟨q, bad, lo⟩ := ((bad n).and_eventually lo).exists
  dsimp only [Pi.mul_apply] at bad lo
  have : meanRadius ((single sharp).hullIn (fun n => (p n).1 * X) fun n => (p n).2) a = (single sharp).radius (fun n => (p n).1 * X) a := by
    simp only [meanRadius, hx _ (sq_nonneg _)]
  linarith [add.radius_mul o h.over a0.le c0.le]

end SteinbergRankThree.Hodge.Variety.IsSharp
