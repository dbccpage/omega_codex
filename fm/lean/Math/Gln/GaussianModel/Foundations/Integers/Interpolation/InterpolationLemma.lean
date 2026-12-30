import Gln.GaussianModel.Foundations.Integers.Interpolation.CongruenceSheaf
import Gln.GaussianModel.Foundations.Graphs.DivisorKernels

noncomputable section
namespace GaussianFoundations.Integers.Interpolation
open Filter Topology MeasureTheory Places Set
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [MovingDivisors c] [Graphs c] {X : L.Sub Unit} {s ε ε' π : ℝ}

theorem exists_frequently {α : Type*} {l : Filter α} [CountableInterFilter l] {p : α → ℝ → Prop} (h : ∃ᶠ y in l, ∀ᶠ t in 𝓝[>] 0, p y t) :
    ∃ t > 0, ∃ᶠ y in l, p y t := by
  by_contra! k
  obtain ⟨y, h, k⟩ := (h.and_eventually (eventually_countable_forall.2 fun n : ℕ => k (n + 1 : ℝ)⁻¹ (by positivity))).exists
  obtain ⟨n, h⟩ := ((tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := 1)))).eventually h).exists
  exact k n h

theorem eventually_cuts_graph {y : c.Point} (f : y.Fine) (b : Bdl X) {S : Z → L.Sub Unit} (cont : Continuous S) (k : ∀ σ, c.C (S σ) ∧ rk (S σ) ≤ s)
    {Ω : Set L.Place} (m : MeasurableSet Ω) (e : 0 ≤ ε) (e' : ε < ε') (near : ∀ v ∈ Ω, ∀ σ, y.Pure v σ → exc (val v X) (val v (S σ)) ≤ ε)
    {φ} (p : IsProfile φ) : ∀ᶠ h : ℝ in 𝓝[>] 0, Cuts c X s ε' (h • y.graph φ) (h • Ωᶜ.indicator (y.graph φ)) := by
  let P (φ : Z → ℝ) := ∀ᶠ h : ℝ in 𝓝[>] 0, Cuts c X s ε' (h • y.graph φ) (h • Ωᶜ.indicator (y.graph φ))
  refine (p.compact.induction_on (p := fun K => ∃ E ⊇ K, MeasurableSet E ∧ ∀ φ, IsProfile φ → φ.support ⊆ E → P φ) ?_ ?_ ?_ fun σ _ => ?_).elim
    fun E h => h.2.2 φ p ((subset_tsupport φ).trans h.1)
  · refine ⟨∅, le_rfl, .empty, fun φ _ l => ?_⟩
    simp [P, Function.support_eq_empty_iff.1 (subset_empty_iff.1 l), Cuts.zero]
  · exact fun _ _ l ⟨E, k, h⟩ => ⟨E, l.trans k, h⟩
  · rintro _ _ ⟨E, l, m, h⟩ ⟨E', l', m', h'⟩
    refine ⟨E ∪ E', union_subset_union l l', m.union m', fun φ p l => ?_⟩
    filter_upwards [h _ (p.indicator m) support_indicator_subset, h' _ (p.indicator m.compl) (by rw [support_indicator]; grind)] with t h h'
    simpa only [← smul_add, ← indicator_add', ← y.graph_add, indicator_self_add_compl] using
      h.add h' (.of_forall fun v => by by_cases a : y.offset v ∈ E <;> simp [Curve.Point.graph, a])
  obtain ⟨δ, d, d'⟩ := exists_between e'
  have o := (Metric.isOpen_ball (x := S σ) (ε := δ - ε)).preimage cont
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (o.mem_nhds (by simpa)), _, le_rfl, o.measurableSet, fun φ p l => ?_⟩
  refine eventually_cuts b (f.integrable_graph p.2) (y.graph_nonneg p) (fun h o => y.graph_smul h ▸ f.regular (p.smul o.le)) (k σ).1 (k σ).2 m
    (e.trans d.le) d' fun v a n => ?_
  obtain ⟨u, n⟩ := mul_ne_zero_iff.1 n
  linarith [near v a _ (y.pure_of_unit ((y.unit_nonneg v).lt_of_ne' u)), excess_triangle₄ (val v X) (val v (S (y.offset v))) (val v (S σ)),
    ((val v).excess_spec_le ..).trans (excess_le_dist₂ (S (y.offset v)) (S σ)), Metric.mem_ball.1 (mem_preimage.1 (l n))]

def Takes (y : c.Point) (X : L.Sub Unit) (s ε π : ℝ) : Prop := ∃ (φ : Z → ℝ) (Ω : Set L.Place), IsProfile φ ∧ 0 < ∫ σ, φ σ ∧
  MeasurableSet Ω ∧ π * ∫ σ, φ σ ≤ ∫ v in Ω, y.graph φ v ∧ ∃ S : Z → L.Sub Unit, Continuous S ∧ (∀ σ, c.C (S σ) ∧ rk (S σ) ≤ s) ∧
    ∀ v ∈ Ω, ∀ σ, y.Pure v σ → exc (val v X) (val v (S σ)) ≤ ε

variable [PurePlaces c]

theorem exists_cuts (h : ∃ᶠ y in c.generic, Takes y X s ε π) (b : Bdl X) (e : 0 ≤ ε) (e' : ε < ε') (a : ℝ) :
    ∃ J B, Cuts c X s ε' J B ∧ a < ∫ v, J v ∧ ∫ v, B v ≤ (1 - π) * ∫ v, J v := by
  obtain ⟨t, pos, h⟩ : ∃ t > (0 : ℝ), ∃ᶠ y in c.generic, ∃ J B, Cuts c X s ε' J B ∧ t ≤ ∫ v, J v ∧ ∫ v, B v ≤ (1 - π) * ∫ v, J v ∧
      c.Regular J ∧ ∀ v, J v ≠ 0 → y.Near v := by
    refine exists_frequently ((h.and_eventually c.fine).mono fun y ⟨⟨φ, Ω, p, pos, m, share, S, cont, k, near⟩, f⟩ => ?_)
    obtain ⟨h, cuts, o : 0 < h⟩ := ((eventually_cuts_graph f b cont k m e e' near p).and self_mem_nhdsWithin).exists
    filter_upwards [Ioo_mem_nhdsGT (mul_pos o pos)] with t l
    refine ⟨_, _, cuts, by simpa [integral_const_mul, f.integral_graph p.2.1] using l.2.le, ?_, y.graph_smul h ▸ f.regular (p.smul o.le), fun v n =>
      (y.pure_of_unit ((y.unit_nonneg v).lt_of_ne' (left_ne_zero_of_mul (right_ne_zero_of_mul n)))).near⟩
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, integral_indicator m.compl, setIntegral_compl m (f.integrable_graph p.2),
      f.integral_graph p.2.1]
    nlinarith
  have many (n : ℕ) : ∃ J B, Cuts c X s ε' J B ∧ n • t ≤ ∫ v, J v ∧ ∫ v, B v ≤ (1 - π) * ∫ v, J v ∧ ∀ᶠ y in c.generic, ∀ᵐ v, y.Near v → J v = 0 := by
    induction n with
    | zero => exact ⟨0, 0, .zero, by simp⟩
    | succ n ih =>
      obtain ⟨J, B, k, l, bad, far⟩ := ih
      obtain ⟨y, ⟨J', B', k', l', bad', reg, near⟩, d⟩ := (h.and_eventually far).exists
      refine ⟨_, _, k.add k' (d.mono fun v d => or_iff_not_imp_right.2 (d ∘ near v)), ?_⟩
      rw [integral_add' k.1 k'.1, integral_add' k.2 k'.2, succ_nsmul]
      refine ⟨by linarith, by linarith, ?_⟩
      filter_upwards [far, c.regular_near reg] with y a a'
      filter_upwards [a, a'] with v a a' n using by simp [a n, a' n]
  obtain ⟨n, l⟩ := exists_lt_nsmul pos a
  obtain ⟨J, B, k, l', bad, -⟩ := many n
  exact ⟨J, B, k, l.trans_le l', bad⟩

theorem interpolate (h : ∃ᶠ y in c.generic, Takes y X s ε π) (e : 0 ≤ ε) {τ r ρ : ℝ} (t : 0 < τ) (t' : τ < π) (hr : s < τ * r)
    (hρ : ε < (π - τ) * ρ) : ∃ U, c.Reg U ∧ rk U ≤ r ∧ exc X U ≤ ρ := by
  obtain ⟨η, p, l⟩ : ∃ η > 0, ε + 3 * η < (π - τ) * (ρ - η) := (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)).exists_gt
  obtain ⟨X', b, d⟩ := Degrees.dense.exists_dist_lt X p
  obtain ⟨J, B, k, large, bad⟩ := exists_cuts (c := c) (X := X') (s := s) (π := π) (ε := ε + η) (ε' := ε + 2 * η)
    (h.mono fun y ⟨φ, Ω, p, pos, m, share, S, cont, k, near⟩ => ⟨φ, Ω, p, pos, m, share, S, cont, k, fun v a σ u => by
      linarith [near v a σ u, excess_triangle₄ (val v X') (val v X) (val v (S σ)), ((val v).excess_spec_le ..).trans (excess_le_dist₂ X' X), dist_comm X X']⟩)
    b (by positivity) (by linarith) (ht X' / η)
  have pos := (div_nonneg (Degrees.ht_nonneg b) p.le).trans_lt large
  obtain ⟨U, reg, h, h'⟩ := k.exists_regular (ρ := ρ - η) b rfl pos bad t t' hr (by nlinarith [(div_lt_iff₀ p).1 large])
  exact ⟨U, reg, h, by linarith [excess_triangle₄ X X' U, excess_le_dist₂ X X']⟩

end GaussianFoundations.Integers.Interpolation
