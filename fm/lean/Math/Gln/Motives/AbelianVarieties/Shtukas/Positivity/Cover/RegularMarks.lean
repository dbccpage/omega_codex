import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.PrimeAverages
import Gln.Motives.AbelianVarieties.Shtukas.Average.Fibres
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Positive.Cover.Limit
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology Set

variable {W : HeightedPlaceSystem} {X : Colours W} {I : Index} {Ω : I → Type} {μ ε : ℝ} {C : ∀ i, ℝ → X.Γ → W.Flag (Ω i)}

theorem uniform_close (h : X.Regular μ C) (hε : 0 < ε) : ∀ᶠ i in I.𝒰, ∀ u u' γ γ' σ,
    |u - u'| + dist γ γ' ≤ Real.exp (-μ * I.U i) → dist (C i u (γ, σ)) (C i u' (γ', σ)) ≤ ε * √(I.U i) :=
  (I.uniform_on (α := fun _ => (ℝ × ℝ) × (X.G × X.G) × GalQ)
    (A := fun i a => |a.1.1 - a.1.2| + dist a.2.1.1 a.2.1.2 ≤ Real.exp (-μ * I.U i))
    (P := fun i a => dist (C i a.1.1 (a.2.1.1, a.2.2)) (C i a.1.2 (a.2.1.2, a.2.2)) ≤ ε * √(I.U i))
    fun _ k => Average.same_generic.1 (h.close _ _ _ _ _ k) ε hε).mono fun _ k u u' γ γ' σ => k ((u, u'), (γ, γ'), σ)

theorem exists_uniform_dist_clip_le (h : X.Regular μ C) (hε : 0 < ε) : ∃ b ≥ 1, ∀ᶠ i in I.𝒰, ∀ u z,
    dist (C i u z) (clip (C i u z) (-(b * √(I.U i))) (b * √(I.U i))) ≤ ε * √(I.U i) := by
  let Q (b : ℝ) (i) (v : ℝ × X.Γ) := ∃ z, (z ∈ Set.Icc (GaussianFoundations.Flag.const (-(b * √(I.U i)))) (GaussianFoundations.Flag.const (b * √(I.U i)))) ∧ dist (C i v.1 v.2) z ≤ ε / 2 * √(I.U i)
  have mono {b b' i v} (le : b ≤ b') (q : Q b i v) : Q b' i v := q.imp fun _ a => ⟨Average.inCap_mono a.1 le, a.2⟩
  obtain ⟨k, e⟩ : ∃ k : ℕ, ∀ᶠ i in I.𝒰, ∀ v, Q k i v := by
    by_contra n
    simp only [not_exists, ← Ultrafilter.eventually_not, not_forall] at n
    obtain ⟨v, e⟩ := I.saturated (P := fun k i v => ¬ Q k i v) fun k => (I.skolem (n k)).imp fun v e j le =>
      e.mono fun i e q => e (mono (Nat.cast_le.2 le) q)
    obtain ⟨b, hb, t⟩ := h.tame (fun i => (v i).1) (fun i => (v i).2) _ (half_pos hε)
    obtain ⟨i, t, e⟩ := (t.and (e ⌈b⌉₊)).exists
    exact e (mono (Nat.le_ceil b) ⟨_, Average.inCap_clip' _ hb _, t⟩)
  refine ⟨max k 1, le_max_right _ _, e.mono fun i e u z => ?_⟩
  obtain ⟨z, c, d⟩ := mono (le_max_left _ 1) (e (u, z))
  exact (Average.dist_clip_le_two_mul_dist _ c).trans (by linarith)

variable [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]

theorem uniform_size (h : X.Regular μ C) : ∃ K > 0, ∀ᶠ i in I.𝒰, ∀ u z, ‖C i u z‖ ≤ K * √(I.U i) := by
  obtain ⟨b, hb, e⟩ := exists_uniform_dist_clip_le h one_pos
  have hb : 0 < b := by linarith
  refine ⟨1 + 2 * b, by positivity, e.mono fun i e u z => ?_⟩
  have p : 0 ≤ b * √(I.U i) := by positivity
  have c := Average.inCap_clip' (C i u z) hb (I.U i)
  have c' : (0 : W.Flag (Ω i)) ∈ Set.Icc (GaussianFoundations.Flag.const (-(b * √(I.U i)))) (GaussianFoundations.Flag.const (b * √(I.U i))) := by
    simpa using FiniteCoverTheory.Flags.InCap.mono (FiniteCoverTheory.Flags.InCap.dil c le_rfl) (s := -(b * √(I.U i))) (t := b * √(I.U i)) (by simpa using p) (by simpa using p)
  have := Average.dist_le_of_shift (by linarith) (FiniteCoverTheory.Flags.InCap.le_shift c c') (FiniteCoverTheory.Flags.InCap.le_shift c' c)
  rw [W.rate_eq, Real.sqrt_one] at this
  exact (FiniteCoverTheory.Flags.norm_eq_dist _).trans_le ((dist_triangle _ _ _).trans ((add_le_add (e u z) this).trans (by linarith)))

theorem _root_.ShtukaTheory.Positive.Colours.Regular.same_window {x s ν : I → ℝ} (h : X.Regular μ C) (m : X.Means)
    (hx : Tendsto x I.𝒰 atTop) (hs : ∀ i, 0 < s i) (h1 : ∀ i, 1 ≤ ν i) (hν : Tendsto ν I.𝒰 (𝓝 1)) (a b : I → X.Γ) :
    (W.generic I).Same (fun i => X.mean (ν i * x i) (ν i * s i) fun u θ => C i u (a i * θ * b i))
      fun i => X.mean (x i) (s i) fun u θ => C i (u / ν i) (a i * θ * b i) := by
  obtain ⟨K, -, sz⟩ := uniform_size h
  obtain ⟨N, sim, -⟩ := h.simple
  have hx' := hν.pos_mul_atTop one_pos hx
  have mi := tendsto_mass_inter hx h1 hν
  have t := ((((hν.log one_ne_zero).abs.const_mul 2).add ((tendsto_mass.comp hx').sub mi).sqrt).add
    ((tendsto_mass.comp hx).sub mi).sqrt).const_mul K
  refine Average.same_generic.2 fun ε hε => ?_
  filter_upwards [sz, hx.eventually (usable_window m), hx'.eventually (usable_window m),
    t.eventually_le_const (u := ε) (by simpa)] with i sz u u' small
  have v := visible_placed (sim i) (ν i * x i) (a i, b i)
  have d₁ := u'.dist_scale (hs i) (mul_pos (one_pos.trans_le (h1 i)) (hs i)) v fun _ => sz _ _
  have d₂ := u'.dist_subset (hs i) v (fun _ => sz _ _) (Finset.inter_subset_right (s₁ := Galois.window ∅ (x i)))
  have d₃ := u.dist_subset (hs i) v (fun _ => sz _ _) (Finset.inter_subset_left (s₂ := Galois.window ∅ (ν i * x i)))
  rw [mul_div_cancel_right₀ _ (hs i).ne'] at d₁
  rw [dist_comm] at d₃
  have e : (X.mean (x i) (s i) fun u θ => C i (u / ν i) (a i * θ * b i)) =
      avgOn X (Galois.window ∅ (x i)) (s i) (placed (C i) (ν i * x i) (a i, b i)) := by
    simp only [Colours.mean, avgOn, placed, div_div, mul_comm (x i)]
  rw [e]
  refine ((dist_triangle4 _ _ _ _).trans (add_le_add_three d₁ d₂ d₃)).trans
    (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right small (Real.sqrt_nonneg _)))
  simp only [Function.comp_apply]; ring

end ShtukaTheory.Positive.Cover.Limit
