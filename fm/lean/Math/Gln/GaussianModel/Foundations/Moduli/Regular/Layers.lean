import Gln.GaussianModel.Foundations.CurveSquare.Factor
import Gln.GaussianModel.Foundations.Fibres.Main

noncomputable section
namespace GaussianFoundations.Moduli.Regular
open Lin.Sub Filter Topology Set MeasureTheory Rules Metric

variable {Z : Flow} {α β β' : Z → ℝ} {δ ε : ℝ}

theorem sum_of_thin (p : IsProfile α) {M : ℝ} (b : ∀ z, α z ≤ M) (hδ : 0 < δ) : α ∈ AddSubmonoid.closure {α | ∃ z, Thin δ z α} := by
  obtain ⟨n, l⟩ := exists_nat_gt (max (M / δ) 0)
  rw [max_lt_iff, div_lt_iff₀ hδ] at l
  suffices ∃ U ⊇ tsupport α, MeasurableSet U ∧ ∀ α, IsProfile α → (∀ z, α z ≤ M) → α.support ⊆ U → α ∈ AddSubmonoid.closure {α | ∃ z, Thin δ z α} from
    this.elim fun U h => h.2.2 α p b ((subset_tsupport _).trans h.1)
  refine p.compact.induction_on ⟨∅, le_rfl, .empty, fun _ _ _ s => by simp_all⟩ (fun _ _ l ⟨U, s, h⟩ => ⟨U, l.trans s, h⟩) ?_ fun z _ =>
    ⟨ball z δ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hδ), _, le_rfl, measurableSet_ball, fun α p b s => ?_⟩
  · rintro _ _ ⟨U, u, m, h⟩ ⟨V, v, m', h'⟩
    refine ⟨U ∪ V, union_subset_union u v, m.union m', fun α p b s => ?_⟩
    have k (U : Set Z) z := (indicator_le_self' (s := U) (fun z _ => p.1 z) z).trans (b z)
    rw [← U.indicator_self_add_compl α]
    exact add_mem (h _ (p.indicator m) (k _) support_indicator_subset)
      (h' _ (p.indicator m.compl) (k _) (support_indicator.trans_subset fun z m => (s m.2).resolve_left m.1))
  · have e : n • (n : ℝ)⁻¹ • α = α := by rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ l.2.ne']
    rw [← e]
    exact nsmul_mem (AddSubmonoid.subset_closure (s := {α | ∃ z, Thin δ z α}) ⟨z, p.smul (by simp), fun σ => (inv_mul_le_iff₀ l.2).2 ((b σ).trans l.1.le),
      fun h => (s (right_ne_zero_of_mul h)).le⟩) n

theorem integrable_mul (p : IsProfile α) {f : Z → ℝ} (c : Continuous f) : Integrable fun z => α z * f z := by
  simpa only [mul_comm] using p.integrable_mul c

theorem le_integral_mul (p : IsProfile α) {f : Z → ℝ} (c : Continuous f) {D : ℝ} {z} (h₀ : D ≤ mass α * f z) (h : ∀ z, α z ≠ 0 → D ≤ mass α * f z) :
    D ≤ ∫ z, α z * f z := by
  obtain e | e := (mass_nonneg p).eq_or_lt
  · rw [integral_eq_zero_of_ae (((integral_eq_zero_iff_of_nonneg p.1 p.2).1 e.symm).mono fun z h => mul_eq_zero_of_left h (f z))]
    simpa [← e] using h₀
  refine le_of_mul_le_mul_left ?_ e
  rw [← integral_const_mul]
  refine (integral_mul_const ..).ge.trans (integral_mono (p.2.mul_const _) ((integrable_mul p c).const_mul _) fun z => ?_)
  obtain n | n := eq_or_ne (α z) 0
  · simp [n]
  · exact (mul_le_mul_of_nonneg_left (h z n) (p.1 z)).trans_eq (mul_left_comm ..)

theorem exists_layers (p : IsProfile β) (p' : IsProfile β') (l : β ≤ β') (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ n : ℕ, ∀ (m : (Z → ℝ) → ℝ) {f : Z → ℝ} {e M : ℝ}, Continuous f → 0 ≤ M →
      (∀ z α φ, Thin δ z α → IsProfile φ → φ + α ≤ β' → m φ - m (φ + α) - e ≤ mass α * f z) →
      (∀ z α φ, IsProfile α → IsProfile φ → φ + α ≤ β' → m φ - m (φ + α) - M * mass α ≤ mass α * f z) →
      m β - m β' ≤ (∫ z, (β' z - β z) * f z) + n * e + M * ε := by
  have q := p'.sub p l
  have t : Tendsto (fun k : ℕ => mass ((β' - β) ⊓ k)) atTop (𝓝 (mass (β' - β))) := tendsto_integral_of_dominated_convergence _
    (fun _ => q.2.1.inf aestronglyMeasurable_const) q.2
    (fun k => .of_forall fun z => (Real.norm_of_nonneg (le_min (q.1 z) k.cast_nonneg)).trans_le (min_le_left ..))
    (.of_forall fun z => tendsto_nhds_of_eventually_eq ((tendsto_natCast_atTop_atTop.eventually_ge_atTop _).mono fun _ => min_eq_left))
  obtain ⟨k, small⟩ := (t.eventually_const_le (sub_lt_self _ hε)).exists
  have a : IsProfile ((β' - β) ⊓ k) := have n z := le_min (q.1 z) k.cast_nonneg
    ⟨n, q.2.mono' (q.2.1.inf aestronglyMeasurable_const) (.of_forall fun z => (Real.norm_of_nonneg (n z)).trans_le (min_le_left ..)),
      q.3.comp_left (g := (min · (k : ℝ))) (by simp)⟩
  have sum := sum_of_thin a (fun _ => min_le_right ..) (half_pos hδ)
  have le : (β' - β) ⊓ k ≤ β' - β := inf_le_left
  generalize (β' - β) ⊓ k = α at *
  obtain ⟨-, n, H⟩ : IsProfile α ∧ ∃ n : ℕ, ∀ (m : (Z → ℝ) → ℝ) {f : Z → ℝ} {e : ℝ}, Continuous f →
      (∀ z α φ, Thin δ z α → IsProfile φ → φ + α ≤ β' → m φ - m (φ + α) - e ≤ mass α * f z) →
      ∀ φ, IsProfile φ → φ + α ≤ β' → m φ - m (φ + α) - n * e ≤ ∫ z, α z * f z := by
    clear a le small
    induction sum using AddSubmonoid.closure_induction with
    | zero => exact ⟨.zero, 0, by simp⟩
    | mem α h =>
      obtain ⟨z, t⟩ := h
      refine ⟨t.1, 1, fun m f e c h φ p l => ?_⟩
      rw [Nat.cast_one, one_mul]
      exact le_integral_mul t.1 c (h z α φ (t.mono (by linarith)) p l) fun ξ n =>
        h ξ α φ ⟨t.1, fun σ => (t.2 σ).trans (by linarith), fun {σ} n' => by linarith [dist_triangle_right σ ξ z, t.3 n, t.3 n']⟩ p l
    | add α α' _ _ h h' =>
      obtain ⟨a, n, h⟩ := h; obtain ⟨a', n', h'⟩ := h'
      refine ⟨a.add a', n + n', fun m f e c k φ p l => ?_⟩
      rw [← add_assoc] at l ⊢
      simp only [Pi.add_apply, add_mul, Nat.cast_add, integral_add (integrable_mul a c) (integrable_mul a' c)]
      linarith [h m c k φ p ((le_add_of_nonneg_right a'.1).trans l), h' m c k _ (p.add a) l]
  refine ⟨n, fun m f e M c pos h h' => ?_⟩
  have r := q.sub a le
  have eq : β + α + (β' - β - α) = β' := by ring
  replace h' z := h' z _ _ r (p.add a) eq.le
  have last := le_integral_mul r c (h' 1) fun z _ => h' z
  simp only [eq, mass_sub q a, Pi.sub_apply _ α, sub_mul, integral_sub (integrable_mul q c) (integrable_mul a c)] at last
  simp only [Pi.sub_apply] at last
  linarith [H m c h β p (le_sub_iff_add_le'.1 le), mul_le_mul_of_nonneg_left small pos]

variable {L Ω : Lin} [World L] [Tensor Ω]

theorem rk_layer_le {A K K' Y C : Ω.Sub Unit} {S} (k : On S K) (k' : On S K') (y : On Sᶜ Y) (c : On Sᶜ C) (l : K' ≤ K) (a : A ≤ C ⊔ K') :
    rk (A ⊓ K) - rk (A ⊓ K') ≤ exc (A ⊓ K) (K' ⊔ Y) + (rk K - rk K') * rk (Y ⊓ C) := by
  have e := rk_layer_pow (X := Y ⊓ C) (by indep) (by indep) l
  have d := inf_sup_pow (On.indep_compl k' y).symm (On.indep_compl k' c).symm
  simp only [pow_unit, Nat.card_unique, Nat.cast_one] at e d
  have : A ⊓ K ⊓ (K' ⊔ Y) ≤ K' ⊔ Y ⊓ C ⊓ K := by rw [← sup_inf_assoc_of_le _ l, sup_comm _ (Y ⊓ C), d]; order
  have h := excess_mono₃ this (le_refl K')
  rw [excess_of_ge₂ le_sup_left, excess_eq_rank_sub_rank_inf₂, show A ⊓ K ⊓ (K' ⊔ Y) ⊓ K' = A ⊓ K' by order] at h
  rw [excess_eq_rank_sub_rank_inf₂]; linarith

theorem exists_leading (Sq : Square L Z) (p : IsProfile β) (p' : IsProfile β') (l : β ≤ β') (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ n : ℕ, ∀ {Ω : Lin} [Tensor Ω] (x : PPoint Sq.Const Sq.Alg Ω) (G : Rules.Factor Sq) {A T C : Ω.Sub Unit} {Y : Z → Ω.Sub Unit} {ρ η e M : ℝ},
      On G.sitesᶜ C → On G.sitesᶜ T → A ≤ T → Continuous Y → (∀ z, rk (Y z) = ρ) → (∀ z, exc T (Y z) ≤ M) →
      (∀ z α φ, Thin δ z α → IsProfile φ → φ + α ≤ β' → ∃ Y', On G.sitesᶜ Y' ∧ exc Y' (Y z) ≤ η ∧
        G.width * exc (A ⊓ x (G.K φ)) (x (G.K (φ + α)) ⊔ Y') ≤ η * mass α + e) →
      (∫ z, (β' z - β z) * exc (Y z) C) + G.width * (rk (A ⊓ x (G.K β)) - rk (A ⊓ x (G.K β'))) ≤
        G.width * exc (A ⊓ x (G.K β)) (C ⊔ x (G.K β')) + (ρ + 2 * η) * (mass β' - mass β) + n * e + M * ε := by
  refine (exists_layers p p' l hδ hε).imp fun n H Ω _ x G A T C Y ρ η e M c t le cont r near h => ?_
  have anti {φ ψ} (p : IsProfile φ) (q : IsProfile ψ) (l : φ ≤ ψ) := x.mono (G.alg_K _) (G.alg_K _) (G.K_anti p q l)
  have pos := G.width_pos
  have layer {z α φ Y' a} (q : IsProfile α) (p : IsProfile φ) (l : φ + α ≤ β') (y : On G.sitesᶜ Y') (n : exc Y' (Y z) ≤ a) :
      G.width * rk (A ⊓ (C ⊔ x (G.K β')) ⊓ x (G.K φ)) - G.width * rk (A ⊓ (C ⊔ x (G.K β')) ⊓ x (G.K (φ + α))) ≤
        G.width * exc (A ⊓ x (G.K φ)) (x (G.K (φ + α)) ⊔ Y') + mass α * (rk (Y z ⊓ C) + a) := by
    have i : φ ≤ φ + α := le_add_of_nonneg_right q.1
    have m := G.width_mul_excess_kernel_le p (p.add q)
    rw [sup_eq_right.2 i, mass_add p q, add_sub_cancel_left, excess_of_ge₂ (G.K_anti p (p.add q) i)] at m
    grw [← mul_sub, rk_layer_le (x.on (G.alg_K _) (G.on_K _)) (x.on (G.alg_K _) (G.on_K _)) y c (anti p (p.add q) i)
      (inf_le_of_right_le (sup_le_sup_left (anti (p.add q) p' l) _)), mul_add, ← mul_assoc, x.rk_eq (G.alg_K _), x.rk_eq (G.alg_K _)]
    have := mass_nonneg q
    gcongr
    exacts [inf_le_left, rk_nonneg _, by linarith [rk_le_rk_add_excess (Y' ⊓ C) (Y z ⊓ C), excess_inf_right_le Y' (Y z) C]]
  have := H (fun φ => G.width * rk (A ⊓ (C ⊔ x (G.K β')) ⊓ x (G.K φ))) (f := fun z => ρ + 2 * η - exc (Y z) C) (e := e) (by fun_prop)
    ((exc_nonneg ..).trans (near 1)) (fun z α φ t p l => ?_) fun z α φ q p l => ?_
  · have q := p'.sub p l
    simp only [mul_sub _ (ρ + 2 * η)] at this
    erw [integral_sub (q.2.mul_const _) (integrable_mul q (by fun_prop)), integral_mul_const, ← mass, mass_sub p' p] at this
    rw [inf_right_comm A, inf_assoc A _ (x (G.K β')), inf_eq_right.2 (le_sup_right (a := C))] at this
    simp only [Pi.sub_apply] at this
    rw [excess_eq_rank_sub_rank_inf₂ (A ⊓ _)]; linarith
  · obtain ⟨Y', y, n, h⟩ := h z α φ t p l
    rw [excess_eq_rank_sub_rank_inf₂, r]; linarith [layer t.1 p l y n]
  · obtain ⟨_, -, n, -⟩ := h 1 0 0 ⟨.zero, fun _ => hδ.le, by simp⟩ .zero (by rw [add_zero]; exact p'.1)
    have k := layer q p l t (near z)
    rw [excess_eq_zero₂.2 (by order)] at k
    rw [excess_eq_rank_sub_rank_inf₂, r]; linarith [mul_nonneg (mass_nonneg q) ((exc_nonneg ..).trans n)]

end GaussianFoundations.Moduli.Regular
