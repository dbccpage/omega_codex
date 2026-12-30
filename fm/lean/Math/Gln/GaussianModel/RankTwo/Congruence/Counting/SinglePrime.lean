import Gln.GaussianModel.RankTwo.Congruence.Counting.QuadricSections
import Gln.GaussianModel.RankTwo.Congruence.Counting.SumOverCells
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.FlatLattices
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Cells
import Gln.GaussianModel.RankTwo.Foundations.Weights.Cells

noncomputable section
namespace RankTwoForms.Congruence
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Filter Topology RankTwoForms.Congruence.Count
section
variable {K : Lin} [Tensor K] [ValuedField K] {P ι : Type} [Fintype ι] {w : Weight P} {cell : P → ι} {B : ι → Set (Block K P × Block K P)}
  {Λ r κ δ η θ : ℝ} {M : K.Mod Unit} {A : P → K.Sub Unit}

theorem Count.hullAt_le_sum (w : Weight P) (cell : P → ι) (M : K.Mod Unit) (A) (p : 0 ≤ θ) (l : 0 ≤ Λ) :
    w.hullAt θ Λ M A ≤ ∑ i, (w.restrict (cell ⁻¹' {i})).hullAt θ Λ M A := by
  choose J j _ using fun i => (w.restrict (cell ⁻¹' {i})).exists_isLenMinimiser Λ M (vanish M A fun _ => θ)
  simp only [Weight.hullAt, ← sum_div, ← (j _).eq]
  gcongr
  grw [w.lenHull_le_inf Λ M _ (univ.inf J) (within_finsetInf_iff.2 fun i _ => (j i).within), len_finsetInf_le _ _ _ fun i _ => (j i).within,
    sum_add_distrib, ← mul_sum, Weight.lenShare, ← w.sum_cells_apply cell]
  gcongr _ + _ * ?_
  exact sum_le_sum fun i m => Weight.lenShare_le_lenShare _ _ (inf_le_of_right_le (inf_le m)) (by within_all [(j i).le])

theorem Count.exists_flat {x : ℝ} (b : M ≲ ball 0) (l : 0 ≤ κ) (h : ∀ᶠ θ in atTop, x ≤ w.hullAt θ κ M A + η) : ∃ J ≤ M, M ≲ J ∧
    (∀ θ > 0, x ≤ w.hullAt θ κ J A + η) ∧ ∀ S : Set Site, S.Countable → Lies S M → (∀ z, On S (A z)) → Lies S J := by
  obtain ⟨θ, p, h⟩ := ((eventually_gt_atTop 0).and h).exists
  obtain ⟨J, a, b, f, o⟩ := w.exists_flat θ κ M A
  exact ⟨J, a, ⟨θ, b⟩, fun s q => by linarith [f s q], o⟩

namespace Counts
variable (c : Counts w cell Λ B r κ M A δ η) (r0 : 0 < r) (κ0 : 0 < κ)
include c r0 κ0

theorem exists_deficit : ∃ f : ι → ℝ, (∀ i, 0 ≤ f i) ∧ ∑ i, f i ≤ δ + (w.mass - 1) ∧
    ∀ i, ∀ X ∈ B i, w.prob (cell ⁻¹' {i}) - f i ≤ unitHull (w.restrict (cell ⁻¹' {i})) r κ M A X.1.e 1 ∧
      w.prob (cell ⁻¹' {i}) - f i ≤ unitHull (w.restrict (cell ⁻¹' {i})) r κ M A X.2.e 1 := by
  obtain ⟨θ, θ0, l, flat⟩ := c.flat
  have b := c.bounded
  refine ⟨fun i => w.prob (cell ⁻¹' {i}) - unitHull (w.restrict (cell ⁻¹' {i})) r κ M A θ 1, fun i => sub_nonneg.2 ?_, ?_,
    fun i X m => by rw [sub_sub_cancel]; exact ⟨unitHull_mono b (l i X m).1 le_rfl, unitHull_mono b (l i X m).2 le_rfl⟩⟩
  · obtain ⟨X, m, -⟩ := c.hull_le i
    have := (c.off i X m).1.hasLim
    grw [unitHull, Weight.hullAt_le_hull _ θ _ M A, Weight.hull_le_mul, ← Samp.mean_rank_sampled, (c.rankLE.restrict _).mean_le, w.mass_restrict]
    apply le_of_eq; field_simp
  · simp only [sum_sub_distrib, unitHull, ← sum_div, one_mul]
    grw [← hullAt_le_sum w cell M A θ0.le κ0.le, ← flat, mul_div_cancel_right₀ _ (by positivity)]
    linarith [show ∑ i, w.prob (cell ⁻¹' {i}) = _ from w.sum_prob_cells cell]

omit [Fintype ι]
variable (fine : ∀ i, ∀ X ∈ B i, X.1.Fine w Λ ∧ X.2.Fine w Λ ∧ X.1.θ ≤ X.2.e)
include fine

theorem row {i X} (m : X ∈ B i) : Cuttable (w.restrict (cell ⁻¹' {i})) X.1 Λ r κ M A :=
  ⟨(fine i X m).1.restrict _, (c.off i X m).1, c.bounded, r0, κ0, c.rankLE.restrict _⟩

theorem column {i X} (m : X ∈ B i) : Cuttable (w.restrict (cell ⁻¹' {i})) X.2 Λ r κ M A :=
  ⟨(fine i X m).2.1.restrict _, (c.off i X m).2.1, c.bounded, r0, κ0, c.rankLE.restrict _⟩

end Counts
end

variable {ε ξ : ℝ}

theorem Count.degrees (p : 0 < ε) (q : 0 < ξ) : ∀ᶠ Λ in atTop, ∀ {K : Lin} [Tensor K] [ValuedField K] {P ι : Type} [Fintype ι] {w : Weight P}
    [w.IsMean] {cell : P → ι} {B : ι → Set (Block K P × Block K P)} {r κ M A δ}, Counts w cell Λ B r κ M A δ ε → 0 < r → 0 < κ →
    (∀ i, ∀ X ∈ B i, X.1.Fine w Λ ∧ X.2.Fine w Λ ∧ X.1.θ ≤ X.2.e) → (∀ i, 0 < w.prob (cell ⁻¹' {i})) →
    ∃ f : ι → ℝ, (∀ i, 0 ≤ f i) ∧ ∑ i, f i ≤ 3 * δ + 2 * ε ∧ ∀ i, ∃ a b, RowDegree w cell Λ B r M A i a ∧ ColumnDegree w cell Λ B r M A i b ∧
      2 * w.prob (cell ⁻¹' {i}) ≤ ξ * a + b / ξ + f i := by
  filter_upwards [twice p q, eventually_gt_atTop 0] with Λ two Λ0 K _ _ P ι _ w _ cell B r κ M A δ c r0 κ0 fine pos
  choose X m hull using c.hull_le
  obtain ⟨f, f0, small, flat⟩ := c.exists_deficit r0 κ0
  refine ⟨fun i => 3 * f i + 2 * ε * w.prob (cell ⁻¹' {i}), fun i => by have := f0 i; have := pos i; positivity, ?_, fun i => ?_⟩
  · grw [sum_add_distrib, ← mul_sum, ← mul_sum, small, show ∑ i, w.prob (cell ⁻¹' {i}) = _ from w.sum_prob_cells cell]; simp
  obtain ⟨⟨_, _, -⟩, F, deep⟩ := fine i _ (m i)
  obtain ⟨o, -, o'⟩ := c.off i _ (m i)
  obtain ⟨a, b, g, g', h⟩ := two (c.row r0 κ0 fine (m i)) (F.restrict _) o' deep (by simpa using pos i)
  refine ⟨a, b, ⟨_, m i, g⟩, ⟨_, m i, g'⟩, ?_⟩
  obtain ⟨_, _, -, _, e⟩ := F
  have := c.bounded; have := o.hasLim; have : 0 < (X i).2.θ := lt_of_lt_of_le (by positivity) e
  specialize hull i
  rw [← o.sample_eq, ← o'.sample_eq, Samp.hull_sampled _ _ _] at hull
  grw [← (flat i _ (m i)).1, unitHull, Weight.hullAt_le_hull _ _ _ M _, w.hull_restrict_le _ _ _, hull, mul_div_cancel_right₀ _ (by positivity), w.mass_restrict] at h
  linarith

theorem counting (p : 0 < ε) : ∃ η > 0, ∀ᶠ Λ in atTop, ∀ {K : Lin} [Tensor K] [ValuedField K] {P ι : Type} [Fintype ι] {w : Weight P} {cell : P → ι}
    {V C : Block K P} {B r κ M A ψ δ}, Counted w cell Λ B r κ A ψ M δ η → (∀ i, (V, C) ∈ B i) → HasSides w cell V C Λ r κ (M true) A ψ (6 * δ + ε) := by
  obtain ⟨τ, τ0, τ1, τε⟩ : ∃ τ > 0, τ ≤ 1 ∧ τ ≤ ε / 20 := ⟨min 1 (ε / 20), by positivity, min_le_left .., min_le_right ..⟩
  have η0 : 0 < τ ^ 2 / 10 := by positivity
  have sq : τ ^ 2 ≤ τ := by nlinarith
  refine ⟨_, η0, ?_⟩
  filter_upwards [once τ0, twice τ0 one_pos, degrees η0 one_pos, degrees (ξ := 1 + τ) η0 (by positivity), degrees (ξ := (1 + τ)⁻¹) η0 (by positivity)]
    with Λ one two deg deg₁ deg₂ K _ _ P ι _ w cell V C B r κ M A ψ δ ⟨_, pos, r0, κ0, fine, counts, x, y, sign, small, rows, columns⟩ m
  have c := counts true
  have total : ∑ i, w.prob (cell ⁻¹' {i}) = 1 := (w.sum_prob_cells cell).trans (by simp)
  obtain ⟨f₀, p₀, s₀, h₀⟩ := deg c r0 κ0 fine pos
  obtain ⟨f₁, p₁, s₁, h₁⟩ := deg₁ (counts false) r0 κ0 fine pos
  obtain ⟨f₂, p₂, s₂, h₂⟩ := deg₂ (counts false) r0 κ0 fine pos
  obtain ⟨f, f0, s, flat⟩ := c.exists_deficit r0 κ0
  simp only [Bool.cond_true, Bool.cond_false, Weight.IsMean.mass_eq] at s s₀ s₁ s₂
  obtain ⟨a', b', f', ra, cb, s', ref⟩ := exists_balanced τ0 τ1 total (fun i => (pos i).le) p₁ p₂ (by linarith) h₁ h₂ fun a b r c => by
    have := add_le_add (rows (fun _ => false) a r) (columns (fun _ => false) b c)
    simp only [sum_add_distrib, Bool.false_eq_true, filter_false, sum_empty] at this ⊢; linarith
  have row {a} := sum_excess_le (a := a) rows ra fun i => (ref i).imp_right (le_trans · (min_le_left ..))
  have column {b} := sum_excess_le (a := b) columns cb fun i => (ref i).imp_right (le_trans · (min_le_right ..))
  have mass (i) : 0 < (w.restrict (cell ⁻¹' {i})).mass := by simpa using pos i
  choose a₀ b₀ r₀ c₀ k₀ using h₀
  have final {a b t : ι → ℝ} (ra : ∀ i, RowDegree w cell Λ B r (M true) A i (a i)) (cb : ∀ i, ColumnDegree w cell Λ B r (M true) A i (b i))
      (h : ∀ i z, a i + ψ i ≤ w.prob (cell ⁻¹' {i}) + z → b i - ψ i ≤ w.prob (cell ⁻¹' {i}) + z → a i + b i ≤ 2 * w.prob (cell ⁻¹' {i}) + z →
        t i ≤ 3 * f i + z + τ * (w.restrict (cell ⁻¹' {i})).mass) : ∑ i, max 0 (t i) ≤ 6 * δ + ε := by
    let E (a u : ι → ℝ) (i) := max 0 (a i - w.prob (cell ⁻¹' {i}) - u i)
    let z (i) := x i + y i + f₀ i + E a₀ (x - ψ) i + E b₀ (y + ψ) i + E a (x - ψ) i + E b (y + ψ) i
    refine (sum_le_sum (g := fun i => 3 * f i + z i + τ * (w.restrict (cell ⁻¹' {i})).mass) fun i _ => ?_).trans ?_
    · have e (a u) : 0 ≤ E a u i ∧ a i - w.prob (cell ⁻¹' {i}) - u i ≤ E a u i := ⟨le_max_left .., le_max_right ..⟩
      have := And.intro (And.intro (e a₀ (x - ψ)) (e b₀ (y + ψ))) (And.intro (e a (x - ψ)) (e b (y + ψ)))
      simp only [Pi.sub_apply, Pi.add_apply] at this
      refine max_le ?_ (h i _ ?_ ?_ ?_) <;> rcases mul_nonneg_iff.1 (sign i) with s | s <;> simp only [z] <;>
        linarith [k₀ i, p₀ i, f0 i, mul_pos τ0 (mass i)]
    · simp only [z, E, sum_add_distrib, ← mul_sum, w.mass_restrict] at small ⊢
      rw [total]; linarith [row r₀, column c₀, row ra, column cb]
  choose a₁ g₁ k₁ using fun i => one (c.row r0 κ0 fine (m i)) (mass i)
  choose b₁ g₂ k₂ using fun i => one (c.column r0 κ0 fine (m i)) (mass i)
  choose a b ga gb k using fun i => two (c.row r0 κ0 fine (m i)) ((fine i _ (m i)).2.1.restrict _) (c.off i _ (m i)).2.2 (fine i _ (m i)).2.2 (mass i)
  refine ⟨final (fun i => ⟨_, m i, g₁ i⟩) c₀ fun i _ _ _ _ => by linarith [k₁ i, (flat i _ (m i)).1, f0 i],
    final (b := b₁) r₀ (fun i => ⟨_, m i, ?_⟩) fun i _ _ _ _ => by linarith [k₂ i, (flat i _ (m i)).2, f0 i],
    final (fun i => ⟨_, m i, ga i⟩) (fun i => ⟨_, m i, gb i⟩) fun i _ _ _ _ => by linarith [k i, (flat i _ (m i)).1]⟩
  have F := (fine i _ (m i)).1
  unfold Block.Gains
  convert (c.off i _ (m i)).1.witnessed (F.hasRank.restrict _) F.rank_pos.le (g₂ i) using 1; ring

end RankTwoForms.Congruence
