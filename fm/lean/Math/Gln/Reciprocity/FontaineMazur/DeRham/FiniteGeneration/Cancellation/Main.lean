import Gln.Reciprocity.FontaineMazur.DeRham.FiniteGeneration.Cancellation.Sections
import Gln.Reciprocity.FontaineMazur.DeRham.FiniteGeneration.RiemannRochWindows
import Gln.Reciprocity.FontaineMazur.Fibres.IntersectionOfConditions
import Gln.Reciprocity.FontaineMazur.Marks.FiltrationSubspaces

noncomputable section

open Real Set Filter Topology MetricLattice RealFiltration EuclideanCone
open scoped NNReal RealInnerProductSpace CatZeroCone

namespace FontaineMazurTheory.DeRham.Generation

open Cover Traces Registers

variable {Λ : DepthSpace} {P : PrimeDepths Λ} {W : Bundle Λ} {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
  (V : PlaceDepths P (Primes.ramified F) (Primes.law F)) {q j : ℕ} {R θ ζ : ℝ}

def HasDisjointSheetsOver (W : Bundle Λ) (q : ℕ) : Prop :=
  ∀ d > 0, ∃ (E B : Bundle Λ) (t : Tensor E W B) (S : (Pt Gal(F/ℚ) → ℝ) → E.Sub),
    IsWeakCurve V.toPlaces d S ∧ IsLoss t S d (P q) 0 0

namespace Cancel

variable [IsSpace W]

theorem mass_eq : CompleteMetricLattice.mass W.Sub = 1 := IsSpace.dim_eq

theorem relVal_le_dist (x y : RealFiltration W.Sub) : relVal x y ≤ dist x y := by
  have := FontaineMazurTheory.Pairing.relVal_add_relVal_le_dist x y
  rw [mass_eq, sqrt_one] at this
  linarith [relVal_nonneg y x]

theorem const_zero_eq : (const 0 : RealFiltration W.Sub) = 0 := translate_zero 0

theorem mul_val_step_le (x : RealFiltration W.Sub) (hθ : 0 ≤ θ) : θ * val (x.step θ) ≤ ‖x‖ := by
  have markov := Fibres.le_mean_inf_const_sub x hθ
  have norm := relVal_le_dist x 0
  have le := val_mono (inf_le_left (a := x) (b := const θ))
  simp only [relVal, val_eq_mean, const_zero_eq, ← EuclideanCone.norm_def] at markov norm le
  linarith

theorem tendsto_weight_union {u u' : ℝ} (le : u + 1 / 4 ≤ u') :
    Tendsto (fun A => weight (reaching u (1 / 4) A ∪ reaching u' (1 / 4) A)) atTop (𝓝 (1 / 4 + 1 / 4)) := by
  have one (u : ℝ) := (tendsto_weight_window (w := 1 / 4) (by norm_num)).comp
    (tendsto_id.atTop_div_const (exp_pos (u + 1 / 4)))
  exact ((one u).add (one u')).congr' ((eventually_gt_atTop 0).mono fun A hA =>
    (Finset.sum_union (disjoint_reaching hA le)).symm)

theorem eventually_norm_centre₂_sq_le (apart : HasDisjointSheetsOver V W q) (hq : q.Prime) (good : q ∉ Primes.ramified F)
    (hj : 1 ≤ j) {g : Gal(F/ℚ)} (place : 0 < V q g) (pos : 0 < θ) (small : 3 * θ ≤ 2 * R) (hζ : R * ζ ≤ θ ^ 2)
    {x x' : Gal(F/ℚ) → RealFiltration W.Sub} (hx : ∀ k, (x k).IsBounded R ∧ HtLE (x k) 0 ∧ -θ ≤ (x k).mean)
    (hx' : ∀ k, (x' k).IsBounded R ∧ HtLE (x' k) 0 ∧ -θ ≤ (x' k).mean) (cancel : ∀ k, ‖x (k * g ^ j) ∔ x' k‖ ≤ ζ) (u : ℝ) :
    ∀ᶠ A in atTop, ‖centre₂ V (reaching u (1 / 4) A) (reaching (u + j * log q) (1 / 4) A) A x x'‖ ^ 2 ≤ 10 * R * θ := by
  have hR : 0 < R := by linarith
  obtain ⟨E, B, t, S, h, loss⟩ := apart R hR
  have far : u + 1 / 4 ≤ u + j * log q := by linarith [half_lt_mul_log hq (m := j) (mod_cast hj)]
  have mem {z : RealFiltration W.Sub} (hz : z.IsBounded R) : z.translate (-R) ∈ Icc (const (-(2 * R))) (const 0) := by
    refine ⟨le_trans ?_ (translate_le_translate hz.1 le_rfl), (translate_le_translate hz.2 le_rfl).trans ?_⟩ <;>
      rw [RealFiltration.translate_translate] <;> exact translate_le_translate le_rfl (by linarith)
  obtain ⟨L, hL, below, deg, few⟩ := exists_val_sections_le h.toIsPrecurve t (q := q) (τ := 2 * R - 3 * θ) (e := θ / R)
    ⟨hq, good⟩ hj pos (by linarith) (by linarith) u loss (g := g) (by simpa) (by
      rw [V.toPlaces_above_singleton, ← V.sum_eq good]
      exact Finset.single_le_sum (fun g _ => V.nonneg q g) (Finset.mem_univ g))
    (y := fun κ => (x κ⁻¹).translate (-R)) (y' := fun κ => (x' κ⁻¹).translate (-R))
    (fun _ => (hx _).2.1.translate _) (fun _ => (hx' _).2.1.translate _) (fun _ => (mem (hx _).1).2)
    (fun _ => (mem (hx' _).1).2) fun κ => by
      have := (mul_val_step_le _ pos.le).trans (cancel (g ^ j * κ)⁻¹)
      rw [show (g ^ j * κ)⁻¹ * g ^ j = κ⁻¹ by group] at this
      rw [translate_coneAdd_translate, step_translate, show -(2 * R - 3 * θ + θ) - θ - (-R + -R) = θ by ring, le_div_iff₀ hR]
      exact le_of_mul_le_mul_left (by linear_combination R * this + hζ) pos
  have roch := tendsto_meanAbove_centre₂ h t hL below (by norm_num) (by positivity) (fun κ => mem (hx κ⁻¹).1)
    (r' := 1 / 4) (by norm_num) (by positivity) (fun κ => mem (hx' κ⁻¹).1) far (by linarith)
  have primes (u : ℝ) := (tendsto_id.atTop_div_const (exp_pos (u + 1 / 4))).eventually
    (eventually_good (Primes.ramified F) (1 / 4))
  filter_upwards [roch.eventually_le_const (u := θ) (few.trans_lt (by field_simp; linarith)), eventually_gt_atTop 0,
    ((tendsto_weight_union far).mul_const R).eventually_le_const (u := R / 2 + θ / 4) (by linarith),
    primes u, primes (u + j * log q)] with A above hA total good₁ good₂
  replace good : ∀ p ∈ reaching u (1 / 4) A ∪ reaching (u + j * log q) (1 / 4) A, _ := Finset.forall_mem_union.2 ⟨good₁, good₂⟩
  generalize reaching u (1 / 4) A = s, reaching (u + j * log q) (1 / 4) A = s' at above total good ⊢
  have one : weight (s ∪ s') ≤ 1 := by nlinarith
  have bounded : (centre₂ V s s' A x x').IsBounded R :=
    (isBounded_centre V hA hR.le fun p _ k => by split_ifs; exacts [(hx k).1, (hx' k).1]).mono (by linarith)
  have mean : weight (s ∪ s') * -θ ≤ (centre₂ V s s' A x x').mean := by
    rw [mean_centre V hA, weight, Finset.sum_mul, ← Fibres.placeSum_eq V (fun p h => (good p h).1) fun p h => (good p h).2]
    exact Fibres.placeSum_mono V fun p _ k => by split_ifs; exacts [(hx k).2.2, (hx' k).2.2]
  have shift : centre₂ V s s' A (fun k => (x k).translate (-R)) (fun k => (x' k).translate (-R)) =
      (centre₂ V s s' A x x').translate (weight (s ∪ s') * -R) := by
    rw [← centre_translate V hA good]
    exact centre_congr V fun p _ => by split_ifs <;> rfl
  simp only [inv_inv, shift, deg, meanAbove, relVal_eq_val_sup_sub] at above
  generalize centre₂ V s s' A x x' = η at above mean bounded ⊢
  have le : η ⊔ 0 ≤ (η.translate (weight (s ∪ s') * -R) ⊔ const (-((2 * R - 3 * θ) / 4))).translate (R / 2 + θ / 4) := by
    refine sup_le (le_trans ?_ (translate_le_translate le_sup_left le_rfl))
      (le_trans ?_ (translate_le_translate le_sup_right le_rfl)) <;> simp only [const, RealFiltration.translate_translate] <;>
      exact (RealFiltration.translate_zero _).ge.trans (translate_le_translate le_rfl (by linarith))
  replace le := val_mono le
  have norm := Windows.dist_sq_le_mul_mean_sub bounded (y := 0)
    ⟨(translate_le_translate le_rfl (by linarith)).trans_eq (RealFiltration.translate_zero _),
      (RealFiltration.translate_zero _).ge.trans (translate_le_translate le_rfl hR.le)⟩
  have modular := mean_sup_add_mean_inf η 0
  simp only [val_eq_mean, const, mean_translate, mass_eq, mean_zero, ← EuclideanCone.norm_def] at above le modular norm
  linear_combination norm + 2 * R * (2 * le + 2 * above - modular + mean + θ * one)

end Cancel

open Cancel in
theorem exists_cancels {ε : ℝ} (pos : 0 < ε) : ∃ ε' > 0, ∀ {Λ : DepthSpace} {P : PrimeDepths Λ} {F : Type} [Field F]
    [NumberField F] [IsGalois ℚ F] {V : PlaceDepths P (Primes.ramified F) (Primes.law F)} {G : Ground Λ} [Registers G]
    {Ω : Type} [Finite Ω] [Nonempty Ω] (act : Gal(F/ℚ) →* Equiv.Perm Ω) {x x' : (V.model G).Point Ω} {T : ℝ} {q j : ℕ}
    (v : (V.model G).Place q), HasDisjointSheetsOver V G.toBundle q → q.Prime → q ∉ Primes.ramified F → 1 ≤ j →
      (V.model G).IsMark x → (V.model G).IsMark x' → 0 < T → ‖x‖ ≤ T → ‖x'‖ ≤ T →
      ‖(V.model G).relabel (act v.1 ^ j) x ∔ x'‖ ≤ ε' * T →
      (V.model G).Cancels (fun _ v => act v.1) (ε * T ^ 2) (q ^ j) x x' := by
  have decay (c : ℝ) := (tendsto_const_nhds (x := c)).div_atTop (tendsto_id (α := ℝ))
  obtain ⟨R, three, tails, h₁, h₂⟩ := ((eventually_ge_atTop 3).and ((eventually_dist_truncate_le 6).and
    (((decay 10).eventually_le_const (pow_pos (half_pos pos) 2)).and ((decay 1).eventually_le_const (half_pos pos))))).exists
  simp only [id] at h₁ h₂
  have one : 1 ≤ R := by linarith
  refine ⟨1 / R ^ 6, by positivity, ?_⟩
  intro Λ P F _ _ _ V G _ Ω _ _ act x x' T q j v apart hq good hj mark mark' hT norm norm' opposite b hb
  let data (x : Point G Ω) (k : Gal(F/ℚ)) := onRegister act k • x.filt
  let cut (x : Point G Ω) (k : Gal(F/ℚ)) := (data x k).truncate (R * T).toNNReal
  have data_eq (x : Point G Ω) (k) : data x k = Point.filt (G.points.relabel (act k) x) := (x.filt_relabel_perm _).symm
  have isometry (k) := G.points.isConeEmbedding_relabel (act k)
  have near {x : G.points.Point Ω} (mark : G.points.IsMark x) (norm : ‖x‖ ≤ T) (k) : dist (cut x k) (data x k) ≤ T / R ^ 6 := by
    simp only [cut, data_eq]
    refine tails ?_ hT (((isometry k).norm_map x).trans_le norm)
    obtain ⟨A, B, _, _, _, _, e, h⟩ := mark
    exact ⟨A, B, ‹_›, ‹_›, ‹_›, ‹_›, e.trans (act k), by refine h.imp ?_ ?_ <;> rintro rfl <;> exact G.points.relabel_relabel ..⟩
  have fit {x : G.points.Point Ω} (mark : G.points.IsMark x) (norm : ‖x‖ ≤ T) (k) :
      (cut x k).IsBounded (R * T) ∧ HtLE (cut x k) 0 ∧ -(T / R ^ 2) ≤ (cut x k).mean := by
    obtain ⟨z, hz⟩ := exists_eq_point_of_isMark mark
    refine ⟨(isBounded_truncate ..).mono (Real.coe_toNNReal _ (by positivity)).le,
      ((hz ▸ htLE_point z : HtLE (Point.filt x) 0).filt (G.perm _)).truncate _, ?_⟩
    have zero : (data x k).mean = 0 := data_eq x k ▸ (Point.isPoint _).mean_eq
    have := val_sub_val (data x k) (cut x k)
    rw [val_eq_mean, val_eq_mean] at this
    linarith [relVal_nonneg (cut x k) (data x k), (relVal_le_dist _ _).trans_eq (dist_comm (data x k) (cut x k)),
      near mark norm k, show T / R ^ 6 ≤ T / R ^ 2 by gcongr <;> norm_num]
  have main := eventually_norm_centre₂_sq_le V (ζ := 3 * (T / R ^ 6)) apart hq good hj (g := v.1)
    (by simpa [good] using V.equalPlaces.pos hq v) (by positivity) 
    (by field_simp; linarith [le_self_pow₀ one three_ne_zero]) (by field_simp; linarith)
    (fit mark norm) (fit mark' norm') (fun k => by
      have : ‖data x (k * v.1 ^ j) ∔ data x' k‖ ≤ 1 / R ^ 6 * T := by
        rw [← (isometry k).norm_map, (isometry k).map_coneAdd, G.points.relabel_relabel] at opposite
        rwa [data_eq, data_eq, map_mul, map_pow]
      have moved := dist_coneAdd_coneAdd_le (cut x (k * v.1 ^ j)) (cut x' k) (data x (k * v.1 ^ j)) (data x' k)
      have triangle := dist_triangle (cut x (k * v.1 ^ j) ∔ cut x' k) (data x (k * v.1 ^ j) ∔ data x' k) 0
      simp only [← EuclideanCone.norm_def] at triangle
      linear_combination triangle + moved + this + near mark norm (k * v.1 ^ j) + near mark' norm' k) (log b - 1 / 4)
  have far : log b - 1 / 4 + 1 / 4 ≤ log b - 1 / 4 + j * log q := by linarith [half_lt_mul_log hq (m := j) (mod_cast hj)]
  have q0 : (0 : ℝ) < q := mod_cast hq.pos
  filter_upwards [(tendsto_id.const_mul_atTop hb).eventually (main.and ((eventually_gt_atTop 0).and
      ((tendsto_weight_union far).eventually_le_const (u := 1) (by norm_num)))), eventually_filt_eta V act x (1 / 4) hb,
    (tendsto_id.atTop_div_const (pow_pos q0 j)).eventually (eventually_good (Primes.ramified F) (1 / 4))]
    with X ⟨small, hA, total⟩ eq primes
  have disjoint := disjoint_reaching (r' := 1 / 4) hA far
  simp only [id, reaching, add_right_comm _ (j * log q), sub_add_cancel, exp_add, exp_nat_mul, exp_log hb, exp_log q0,
    mul_div_cancel_left₀ _ hb.ne', mul_div_mul_left _ _ hb.ne'] at small hA total disjoint primes
  rw [markTerms_eq V act x' primes hA, show ∀ y : (V.model G).Point Ω, ‖y‖ = ‖Point.filt y‖ from fun _ => rfl, eq]
  generalize window (1 / 4) X = s, window (1 / 4) (X / q ^ j) = s' at small total disjoint ⊢
  have first : ‖centre V s (b * X) fun _ => data x‖ ≤ T :=
    (norm_centre_le V hA hT.le fun _ _ k => data_eq x k ▸ ((isometry k).norm_map x).trans_le norm).trans
      (mul_le_of_le_one_left hT.le ((Window.weight_mono Finset.subset_union_left).trans total))
  have moved : dist (centre₂ V s s' (b * X) (cut x) (cut x')) (centre₂ V s s' (b * X) (data x) (data x')) ≤ ε / 2 * T := by
    refine (dist_centre_le V hA (e := T / R ^ 6) (by positivity) fun p _ k => ?_).trans ?_
    · split_ifs
      exacts [near mark norm k, near mark' norm' k]
    · grw [total, ← h₂, ← le_self_pow₀ one (n := 6) (by norm_num)]
      exact le_of_eq (by ring)
  replace small : ‖centre₂ V s s' (b * X) (cut x) (cut x')‖ ≤ ε / 2 * T :=
    le_of_sq_le_sq (small.trans (by grw [mul_pow, ← h₁]; exact le_of_eq (by field_simp))) (by positivity)
  have triangle := dist_triangle_left (centre₂ V s s' (b * X) (data x) (data x')) 0 (centre₂ V s s' (b * X) (cut x) (cut x'))
  simp only [← EuclideanCone.norm_def] at triangle
  exact ((le_inner_centre₂ V hA disjoint (data x) (data x')).trans (inner_le_norm_mul_norm _ _)).trans
    ((mul_le_mul first (show _ ≤ ε * T by linarith) (EuclideanCone.norm_nonneg _) hT.le).trans_eq (by ring))

end FontaineMazurTheory.DeRham.Generation
