import Gln.Reciprocity.FontaineMazur.BaseCurve.TailFamily.Bezout
import Gln.Reciprocity.FontaineMazur.BaseCurve.Span.Defs

noncomputable section

open Filter Topology Real MeasureTheory MetricLattice CatZeroCone EuclideanCone FontaineMazurTheory.Weil
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.FirstCurve

namespace Stairs

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} (S : Stairs G.toBundle P)

def Holds (L : ℕ → ℕ) (F : ℕ → Finset ℕ) (M : ℕ → G.Sub) (D : ℝ → ℝ) : Prop :=
  ∃ C, ∀ᶠ n in atTop, ∀ u, Vanishes P (S.tails (L n) (F n)) (M n) u (kappa (L n) (F n) * D u)
    (C * (exp (-cutoff (L n)) / (L n : ℝ) ^ 11))

variable {S} {L : ℕ → ℕ} {F F' : ℕ → Finset ℕ} {M M' : ℕ → G.Sub} {D D' : ℝ → ℝ}

theorem holds_zero (M : ℕ → G.Sub) : S.Holds L F M 0 :=
  ⟨0, .of_forall fun _ _ => by simpa using Vanishes.zero⟩

theorem holds_of_relVal_le
    (h : ∀ᶠ n in atTop, ∀ u, relVal (S.tails (L n) (F n) u) (M n) ≤ exp (-cutoff (L n)) / (L n : ℝ) ^ 11)
    (nonneg : 0 ≤ D) : S.Holds L F M D :=
  ⟨1, h.mono fun _ h u => .of_relVal_le (mul_nonneg (kappa_nonneg ..) (nonneg u)) (by simpa using h)⟩

theorem holds_mono (h : S.Holds L F M D) (le : M ≤ M') (nonneg : 0 ≤ D') (hD : D' ≤ D) : S.Holds L F M' D' :=
  h.imp fun _ h => h.mono fun n h u => ((h u).mono (le n) le_rfl).of_order_le
    (mul_nonneg (kappa_nonneg ..) (nonneg u)) (mul_le_mul_of_nonneg_left (hD u) (kappa_nonneg ..))

theorem holds_inf (nonneg : 0 ≤ D) (h : S.Holds L F M D) (h' : S.Holds L F M' D) : S.Holds L F (M ⊓ M') D := by
  obtain ⟨C, h⟩ := h
  obtain ⟨C', h'⟩ := h'
  refine ⟨C + C', ?_⟩
  filter_upwards [h, h'] with n h h' u
  rw [add_mul]
  exact (h u).inf (h' u) (mul_nonneg (kappa_nonneg ..) (nonneg u))

theorem holds_sup (h : S.Holds L F M D) (h' : S.Holds L F M D') : S.Holds L F M (D ⊔ D') := by
  obtain ⟨C, h⟩ := h
  obtain ⟨C', h'⟩ := h'
  refine ⟨max C C', ?_⟩
  filter_upwards [h, h'] with n h h' u
  obtain eq | eq := max_choice (D u) (D' u) <;> rw [Pi.sup_apply, eq]
  · exact (h u).mono le_rfl (by grw [← le_max_left])
  · exact (h' u).mono le_rfl (by grw [← le_max_right])

theorem holds_step (hL : Tendsto L atTop atTop) (hF : ∀ᶠ n in atTop, IsLong (L n) (F n))
    {m : ℕ → ℝ} {σ m₀ a b b' s t : ℝ} (share : IsShare F F' σ) (hm : Tendsto m atTop (𝓝 m₀)) (pos : 0 < m₀)
    (fits : ∀ᶠ n in atTop, Fits (m n + width (L n)) (b - a)) (hb : b' < b) (hs : 0 < s) (lt : t + s < σ * m₀) :
    S.Holds L F (fun n => G.tensor.left ((G.copySum (F' n) fun _ => S.stairs (m n) a b).step
      (t * kappa (L n) (F n)))) (s • block a b') := by
  have ι : Tendsto (fun n => width (L n)) atTop (𝓝 0) := tendsto_width.comp hL
  have ε : Tendsto (fun n => 3 / (L n : ℝ) ^ 12) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    ((tendsto_pow_atTop (by norm_num)).comp (tendsto_natCast_atTop_atTop.comp hL))
  refine ⟨3, ?_⟩
  filter_upwards [hL.eventually S.eventually_vanishes_step, hL.eventually_ge_atTop 2, hF, fits, ι.eventually_lt hm pos,
    ι.eventually_lt_const (sub_pos.2 hb),
    (ε.const_add (t + s)).eventually_lt (share.tendsto.mul (hm.sub (ι.div_const 3))) (by simpa using lt)]
    with n vanishes two hF fits digits narrow level u
  have κ_pos := hF.kappa_pos two
  have := hF.card_pos
  have one : (1 : ℝ) ≤ L n := mod_cast one_le_two.trans two
  rw [← smul_eq_mul (kappa _ _), ← Pi.smul_apply, smul_smul]
  refine .block fun ge le => (vanishes _ hF _ (share.subset n) _ _ _ _ _ _ fits digits.le ge (by linarith)
    (by positivity) ?_).mono le_rfl (by gcongr; norm_num)
  refine le_of_eq_of_le (by ring) ((mul_le_mul_of_nonneg_left level.le κ_pos.le).trans_eq ?_)
  unfold kappa; field_simp

theorem Holds.eventually_relVal_le (h : S.Holds L F M D) (hL : Tendsto L atTop atTop)
    (hF : ∀ᶠ n in atTop, IsLong (L n) (F n)) (step : IsStep D) (nonneg : 0 ≤ D) (lt : 1 < deg D) :
    ∀ᶠ n in atTop, ∀ u, relVal (S.tails (L n) (F n) u) (M n) ≤ exp (-cutoff (L n)) / (L n : ℝ) ^ 10 := by
  obtain ⟨K, h⟩ := h
  obtain ⟨C, bezout⟩ := S.exists_bezout
  obtain ⟨η, pos, room⟩ : ∃ η > 0, 1 + η < deg D := ⟨(deg D - 1) / 2, by linarith, by linarith⟩
  have large : Tendsto (fun n => (L n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hL
  filter_upwards [h, hF, hL.eventually bezout, hL.eventually_ge_atTop 2, large.eventually_ge_atTop C,
    (large.const_mul_atTop pos).eventually_ge_atTop (1 + (1 + η) * K)] with n h hF bezout two hC hK u
  have κ_pos := hF.kappa_pos two
  refine le_of_mul_le_mul_left ((bezout _ hF _ (kappa (L n) (F n) • D) η _ (step.smul _).regular
    (smul_nonneg κ_pos.le nonneg) pos.le (by rw [deg_smul]; gcongr) h u).trans ?_) pos
  grw [hC]
  field_simp; linarith

end Stairs

end FontaineMazurTheory.FirstCurve
