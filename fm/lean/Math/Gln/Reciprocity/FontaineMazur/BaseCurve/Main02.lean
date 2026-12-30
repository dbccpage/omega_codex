import Gln.Reciprocity.FontaineMazur.BaseCurve.Jets.CellCongruence
import Gln.Reciprocity.FontaineMazur.BaseCurve.Height.Main
import Gln.Reciprocity.FontaineMazur.BaseCurve.Span.Existence
import Gln.Reciprocity.FontaineMazur.BaseCurve.GaussianStairs.Dual

noncomputable section

open Filter Topology Real MeasureTheory MetricLattice CatZeroCone EuclideanCone FontaineMazurTheory.Weil
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.FirstCurve

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ}

theorem Span.exists_balanced {S : Stairs G.toBundle P} (T : Span S) {ν : ℝ → ℝ} {ε : ℝ} (hν : IsBalancedDivisor ν)
    (pos : 0 < deg ν) (lt : deg ν < 1) (hε : 0 < ε) :
    ∃ X ≤ T.span, T.Has X ν ∧ ∀ᶠ n in hyperfilter ℕ, val (X n) ≤ (deg ν + ε) * val (T.span n) ∧
      (X n).DegGE (-(((1 - deg ν) * wt ν + ε) * (T.κ n * val (T.span n)))) := by
  have nonneg := hν.nonneg
  have w0 : 0 ≤ (1 - deg ν) * wt ν := mul_nonneg (by linarith) (wt_nonneg nonneg)
  obtain ⟨l, hl, big⟩ := exists_pos_lt_mul hε ((1 - deg ν) * wt ν + ε)
  obtain ⟨X, le, boxes, height⟩ := T.exists_cut hν pos lt (half_pos hε) hl
  have has : T.Has X ν := .of_forall fun u s hs lt => by
    obtain ⟨s₁, h1, h2⟩ := exists_between lt
    obtain ⟨r, hr, near⟩ := Metric.eventually_nhds_iff.1 ((hν.isBalanced.continuous.tendsto u).eventually_const_lt h2)
    obtain ⟨e, he, small⟩ := exists_between (lt_min hr (by norm_num : (0 : ℝ) < 1 / 4))
    rw [lt_min_iff] at small
    obtain ⟨M, hM, lim⟩ := boxes (a := u - e) (b := u + e) (b' := u + e / 2) (by linarith) (by linarith) (by linarith)
      hs h1 fun v => by
        rw [smul_block_apply]; split_ifs with hv
        exacts [(near (abs_lt.2 ⟨by linarith, by linarith⟩)).le, nonneg v]
    exact (Span.ord_of_holds hM hs.le (by linarith) (by linarith)).of_le (lim.mono_left Nat.hyperfilter_le_atTop)
  have low := has.le_dim hν.regular.integrable nonneg
  rw [min_eq_right lt.le] at low
  refine ⟨X, le, has, ?_⟩
  filter_upwards [Nat.hyperfilter_le_atTop height, ((T.tendsto_dim_of_le le).const_mul l).eventually_const_lt
    (show l * deg ν - ε / 2 < _ by nlinarith)] with n height large
  have := T.val_span_pos n
  rw [← mul_div_assoc, lt_div_iff₀ this] at large
  refine ⟨le_of_mul_le_mul_left ?_ hl, height.1, le_trans ?_ height.2⟩
  · nlinarith [nonpos_of_mul_nonpos_right (height.2.trans (Bundle.IsNeutral.deg_nonpos height.1)) (T.κ_pos n)]
  · linarith [mul_lt_mul_of_pos_left large (T.κ_pos n)]

theorem Stairs.dual {H : Ground Λ} (S : Stairs G.toBundle P) (d : Dual G.toBundle H.toBundle) :
    Nonempty (Stairs H.toBundle P) := ⟨S.opposite d⟩

theorem Stairs.exists_roughJets (S : Stairs G.toBundle P) :
    ∃ c, Nonempty (RoughJets G.toBundle P c) := by
  obtain ⟨T⟩ := S.nonempty_span
  exact ⟨⟨hyperfilter ℕ, T.κ, T.κ_pos, id, Nat.hyperfilter_le_atTop⟩, ⟨{
    one_le_factor := T.one_le_κ
    span := T.span
    val_span_pos := T.val_span_pos
    finDeg_span := T.finDeg_span
    tendsto_deg_span := T.tendsto_deg_span.mono_left Nat.hyperfilter_le_atTop
    J := T.J
    le_span := T.J_le_span
    tendsto_val := fun h => T.dim_J h ▸ T.tendsto_dim_of_le (T.J_le_span _)
    tendsto_sup := T.tendsto_J_sup
    tendsto_cell := T.tendsto_J_cell
    tendsto_contact := T.tendsto_J_contact
    exists_balanced := fun hν pos lt hε => (T.exists_balanced hν pos lt hε).imp fun X h =>
      ⟨h.1, fun D low le => (T.J_le low (h.2.1.anti le)).tendsto (T.J_le_span D), h.2.2⟩ }⟩⟩

end FontaineMazurTheory.FirstCurve
