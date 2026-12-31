import Gln.GaussianModel.RankTwo.Points.Grid.Filling.RectangleFilling
import Gln.GaussianModel.RankTwo.Points.Blocks.NearlyConstant

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations Maass Planes Filter Topology Component Finset Grid Blocks

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L}

def Grid.smallSkew : Filter (ℝ × ℝ) := (𝓝[>] 0).bind fun δ => 𝓝 δ ×ˢ atTop

theorem Grid.smallSkew_mem {ε : ℝ} (p : 0 < ε) : ∀ᶠ m in smallSkew, m.1 ∈ Set.Ioo 0 ε :=
  eventually_bind.2 <| mem_of_superset (Ioo_mem_nhdsGT p) fun _ h => tendsto_fst (Ioo_mem_nhds h.1 h.2)

theorem Grid.eventually_smallSkew {p : ℕ → ℝ → ℝ → Prop} (h : ∀ j, ∀ᶠ r in atTop, ∀ δ > 0, |Real.log δ| ≤ 2 * Real.log r → p j δ r) (R : ℝ) :
    ∀ᶠ m in smallSkew, ∀ j : ℕ, j * m.1 ≤ R → p j m.1 m.2 := eventually_bind.2 <| eventually_nhdsWithin_of_forall fun δ (d : 0 < δ) => by
  filter_upwards [(eventually_gt_nhds (half_lt_self d)).prod_inl _, ((Real.continuousAt_log d.ne').abs.eventually_le_const (lt_add_one _)).prod_inl _,
    ((eventually_all_finset (Iic ⌊R / (δ / 2)⌋₊)).2 fun j _ => h j).prod_inr _, (Real.tendsto_log_atTop.eventually_ge_atTop (|δ.log| + 1)).prod_inr _]
    with m a b h c j l
  exact h j (mem_Iic.2 (Nat.le_floor (by grw [le_div_iff₀ (half_pos d), a, l]))) _ (by linarith) (by linarith [abs_nonneg δ.log])

structure Grid.BlocksFill {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w : Weight P} (G : Grids K w) (V : Member → Samp K P) : Prop where
  one_turn : ∀ γ > 0, ∀ᶠ j : ℕ in atTop, ∀ᶠ r in atTop, ∀ δ > (0 : ℝ), |δ.log| ≤ 2 * Real.log r → ∀ t,
    G.FillsRow (V ((skew δ r).turn t) ^ j) (j * δ) (γ * (j * δ)) (γ / 2 * (j * δ)) ∧
      G.swap.FillsRow (V ((skew δ r).mirror.turn t) ^ j) (j * δ) (γ * (j * δ)) (γ / 2 * (j * δ))
  small_turn (R : ℝ) : ∀ η > 0, ∀ᶠ m in smallSkew, ∀ t, ∀ j : ℕ, j * m.1 ≤ R →
    G.FillsRow (V ((skew m.1 m.2).turn t) ^ j) (j * m.1) (2 * η) η ∧ G.swap.FillsRow (V ((skew m.1 m.2).mirror.turn t) ^ j) (j * m.1) (2 * η) η
  both_turn (R : ℝ) : ∀ η > 0, ∃ s ∈ smallSkew, ∀ m ∈ s, ∀ m' ∈ s, ∀ t t', ∀ j k : ℕ, j * m.1 ≤ R → k * m'.1 ≤ R →
    G.Fills (V ((skew m.1 m.2).mirror.turn t) ^ j * V ((skew m'.1 m'.2).turn t') ^ k) (j * m.1) (k * m'.1) η

namespace Grid.BlocksFill
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w : Weight P} {G : Grids K w} {V : Member → Samp K P}

theorem one (h : BlocksFill G V) : ∀ γ > 0, ∀ᶠ j : ℕ in atTop, ∀ᶠ r in atTop, ∀ δ > (0 : ℝ), |δ.log| ≤ 2 * Real.log r →
    G.FillsRow (V (skew δ r) ^ j) (j * δ) (γ * (j * δ)) (γ / 2 * (j * δ)) ∧ G.swap.FillsRow (V (skew δ r).mirror ^ j) (j * δ) (γ * (j * δ)) (γ / 2 * (j * δ)) :=
  fun γ p => (h.one_turn γ p).mono fun _ h => h.mono fun _ h δ d l => by simpa only [Member.turn_zero] using h δ d l 0

theorem small (h : BlocksFill G V) (R : ℝ) : ∀ η > 0, ∀ᶠ m in smallSkew, ∀ j : ℕ, j * m.1 ≤ R →
    G.FillsRow (V (skew m.1 m.2) ^ j) (j * m.1) (2 * η) η ∧ G.swap.FillsRow (V (skew m.1 m.2).mirror ^ j) (j * m.1) (2 * η) η :=
  fun η p => (h.small_turn R η p).mono fun _ h => by simpa only [Member.turn_zero] using h 0

theorem both (h : BlocksFill G V) (R : ℝ) : ∀ η > 0, ∃ s ∈ smallSkew, ∀ m ∈ s, ∀ m' ∈ s, ∀ j k : ℕ, j * m.1 ≤ R → k * m'.1 ≤ R →
    G.Fills (V (skew m.1 m.2).mirror ^ j * V (skew m'.1 m'.2) ^ k) (j * m.1) (k * m'.1) η :=
  fun η p => (h.both_turn R η p).imp fun _ => .imp_right fun h m a m' b => by simpa only [Member.turn_zero] using h m a m' b 0 0

end Grid.BlocksFill

theorem Grid.typical_blocksFill {Y : Coordinate W} (u : Line.UnitDegree Y.toRules) (rate : HasRate Y.toRules) :
    ∀ᶠ F in typicalFar W, ∀ [HasModels F], BlocksFill F.grids (plainMember F Y.toRules) := by
  filter_upwards [typical_fills u rate (levels W) false, typical_fills u rate (levels W) true, typical_steady rate] with F col row steady _
  have small (R η : ℝ) (p : 0 < η) : ∀ᶠ m in smallSkew, ∀ t, ∀ j : ℕ, j * m.1 ≤ R →
      FillsColumns F (levels W) (plainMember F Y.toRules ((skew m.1 m.2).turn t) ^ j) (j * m.1) η ∧
      FillsRows F (levels W) (plainMember F Y.toRules ((skew m.1 m.2).mirror.turn t) ^ j) (j * m.1) η := by
    obtain ⟨γ, q, l⟩ := exists_pos_mul_lt p R
    obtain ⟨J, h⟩ := eventually_atTop.1 ((col γ q).and (row γ q))
    obtain ⟨ε, e, k⟩ := exists_pos_mul_lt p J
    filter_upwards [eventually_smallSkew (fun j => (h _ (le_max_left J j)).1) R, eventually_smallSkew (fun j => (h _ (le_max_left J j)).2) R,
      smallSkew_mem e] with m a b d t j le
    rcases le_total j J with i | i
    · have : j * m.1 ≤ η := by grw [d.2, i, k]
      exact ⟨fills_of_le (σ := false) this, fills_of_le (σ := true) this⟩
    have a := a j le t; have b := b j le t; rw [max_eq_right i] at a b
    exact ⟨a η (by nlinarith), b η (by nlinarith)⟩
  refine ⟨fun γ p => ?_, fun R η p => (small R η p).mono fun _ h t j l =>
    (h t j l).imp (·.fillsRow p (by linarith)) (·.fillsRow p (by linarith)), fun R η p => ?_⟩
  · filter_upwards [col _ (half_pos p), row _ (half_pos p), eventually_gt_atTop 0] with j a b q
    filter_upwards [a, b] with r a b δ d l t
    exact ⟨FillsColumns.fillsRow (a δ d l t _ le_rfl) (by positivity) (by gcongr; linarith), FillsRows.fillsRow (b δ d l t _ le_rfl) (by positivity) (by gcongr; linarith)⟩
  obtain ⟨κ, q, l⟩ := exists_pos_mul_lt (lt_min p one_pos) 6; rw [lt_min_iff] at l
  have whole (m j) : IsWhole (plainMember F Y.toRules m ^ (j : ℕ)) :=
    ⟨by simp [plainMember], fun z => by rw [mean_rank, Samp.rank_pow, plainMember, Samp.rank_sampledSystem, ← one_div_pow]; norm_num [exc, Far.value]⟩
  refine ⟨_, (small R (κ ^ 2) (by positivity)).and (eventually_smallSkew (steady · κ q) R), fun m h m' h' t t' j k a b => .mono ?_ le_rfl le_rfl l.1.le⟩
  exact fills_mul (whole ..) (whole ..) q (by linarith) (h.1 t j a).2 (h'.1 t' k b).1 (by rw [mean_rank]; exact (h.2 j a t).2) (by rw [mean_rank]; exact (h'.2 k b t').1)

end RankTwoForms.Points
