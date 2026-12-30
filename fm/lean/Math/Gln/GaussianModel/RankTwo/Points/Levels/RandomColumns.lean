import Gln.GaussianModel.RankTwo.Points.Levels.Coupling
import Gln.GaussianModel.RankTwo.Points.Levels.AdmissibleReciprocity
import Gln.GaussianModel.RankTwo.Points.Levels.TypicalPlace

noncomputable section
namespace RankTwoForms.Points.Levels
open GaussianFoundations Maass Lattices Planes Filter Topology MeasureTheory Real Finset
open GaussianFoundations.Motives (Qbar)
open Weight (IsFinite IsLimit IsIntegral)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Y : Rules W} {Λ : Planes.Levels W} {α β κ ι : Type} [Finite α] [Finite β] [Finite κ] [Finite ι]
  {n : ℕ} {ε : ℝ}

theorem log_columnInt_le (B : G) : log ‖(columnInt B : Adele)‖ ≤ ‖Leg.mu⁻¹.val‖ + 4 * log (size B) := by
  have := size_pos B
  have h (i j) : ‖ofInt (coord B) i j‖ ≤ size B * size B := by
    grw [abs_le_size, eq_inv_mul_of_mul_eq (basis_mul_coord B), size_mul_le, size_inv, show size (basis B) ≤ _ from altitude_le B]
  have eq : (columnInt B : Adele) = -(Leg.mu⁻¹.val * (ofInt (coord B) 1 0 * ofInt (coord B) 1 1)) := by
    have := congrArg toAdele (columnInt_spec B)
    simp only [map_neg, map_mul, IntMat.coe_apply, ← IntMat.val_leg, ← Leg.val_mu, ← (coord B).leg.root_mul_self] at this
    have := Leg.mu.val_mul_inv; have := (coord B).leg.root_mul_inv; grind only
  rcases eq_or_ne (columnInt B) 0 with e | e
  · simp only [e, map_zero, norm_zero, log_zero]; linarith [Problem.half_le_log_size B, norm_nonneg Leg.mu⁻¹.val]
  · refine (log_le_log (y := exp ‖Leg.mu⁻¹.val‖ * size B ^ 4) (by simpa) ?_).trans_eq (by rw [log_mul (by simp) (by positivity)]; simp)
    grw [eq, norm_neg, norm_mul_le, norm_mul_le, h, h, ← add_one_le_exp]; linarith [pow_pos this 4]

theorem eventually_log_size : ∀ᶠ t in atTop, ∀ᵐ B ∂standard (exp (t ^ 2)), ∀ k : ℕ, k ≤ exp (t ^ 2) →
    ‖Leg.mu⁻¹.val‖ + 4 * log (size (B * slide (k : Adele))) ≤ t ^ 3 := by
  filter_upwards [eventually_ge_atTop 40, eventually_linear_le 0 (‖Leg.mu⁻¹.val‖ + 4 * log (26 * angleSize * (2 + ‖toAdele auxMu‖)))] with t large big
  have one := one_le_exp (sq_nonneg t); have := angleSize_pos
  filter_upwards [size_standard one] with B h k l
  have : size (B * slide (k : Adele)) ≤ 26 * angleSize * (2 + ‖toAdele auxMu‖) * exp (t ^ 2) ^ 5 := by
    have := size_pos (slide k)
    grw [size_mul_le, h, size_slide_le, Adele.norm_natCast, l]; linear_combination 52 * angleSize * exp (t ^ 2) ^ 4 * one
  have := log_le_log (size_pos _) this
  rw [log_mul (by positivity) (by simp), log_pow, log_exp] at this
  push_cast at this; nlinarith [mul_le_mul_of_nonneg_left large (sq_nonneg t)]

namespace Block
variable (D : Block Y Λ α β κ) (m : α → Member) (o : α → Anchor ⊕ Fin n) (r : β → Fin n) (l : ℝ) (p : RayPrime)

def onColumn (z : G × ℕ × (Fin n → ℕ)) : L.Sub (α × Unit ⊕ κ ⊕ β) := D.eval m (p * l)
  (fun j => (o j).elim (fun a => .ofPoint a.g p.leg 1 a.sheet) fun r => far p (z.1 * ofInt (.upper (z.2.2 r) * .fricke), intEmb p.gen / (intEmb auxMu * (z.2.2 r - z.2.1)))) fun b => (intEmb auxMu * (z.2.1 - z.2.2 (r b)))⁻¹

def onRow (z : G × ℕ × (Fin n → ℕ)) : L.Sub (α × Unit ⊕ κ ⊕ β) := D.eval (fun j => (m j).mirror) l
  (fun j => (o j).elim (fun a => .ofPoint (a.g * fricke) p.leg 1 (-a.sheet)) fun r => far p (z.1 * ofInt (.upper (z.2.1) * .fricke), intEmb p.gen / (intEmb auxMu * (z.2.1 - z.2.2 r))))
    fun b => (intEmb auxMu * (z.2.1 - z.2.2 (r b)))⁻¹

variable [Sheaves L] [Places L]

instance {I : Type} (p : I → _) (z : I → _) : HasLim fun i => D.onColumn m o r l (p i) (z i) := by unfold onColumn; infer_instance
instance {I : Type} (p : I → _) (z : I → _) : HasLim fun i => D.onRow m o r l (p i) (z i) := by unfold onRow; infer_instance

variable (T : Gauge (α × Unit ⊕ κ ⊕ β))

def apartStandard (B : G) (k : Fin n → ℕ) : ℝ :=
  D.apart m T l p (fun j => (o j).elim (·.g) fun r => B * slide (k r : Adele)) (fun b => columnInt (B * slide (k (r b) : Adele))) fun j => (o j).elim (·.sheet) 0

theorem measurable_apartStandard (k) : Measurable (D.apartStandard m o r l p T · k) := by
  have c (j) : Continuous fun B : G => (o j).elim (·.g) fun r => B * slide (k r : Adele) := by
    cases o j <;> simp only [Sum.elim]; exacts [continuous_const, continuous_mul_const _]
  let _ : MeasurableSpace FldInt := ⊤
  have : Measurable fun z : G × (β → FldInt) => D.apart m T l p (fun j => (o j).elim (·.g) fun r => z.1 * slide (k r : Adele)) z.2 fun j => (o j).elim (·.sheet) 0 :=
    measurable_from_prod_countable_left fun y => Continuous.measurable <| T.continuous_apart W p
      (D.continuous_eval _ (fun j _ => continuous_member Y _ _ ((c j).mul_const _)) (intEmb <| y ·))
      (D.continuous_eval _ (fun j _ => continuous_member Y _ _ (((c j).mul_const _).mul_const _)) (intEmb <| y ·))
  exact this.comp (f := fun B => (B, fun b => columnInt (B * slide (k (r b) : Adele))))
    (measurable_id.prodMk (measurable_pi_iff.2 fun _ => (measurable_coord fun γ => (exists_columnInt γ).choose).comp (measurable_mul_const _)))

theorem bdd_apartStandard (k) : Bdd (D.apartStandard m o r l p T · k) := .of_mem fun _ => ⟨T.apart_nonneg .., T.apart_le ..⟩

variable [ValuedLimits] [HasCopies L] {Θ : Integers.Theta L} [Reciprocal Θ Y] (same : ∀ p, Θ.primes.div p = W.primes.div p) {l} (pos : 0 < l)
include same pos

theorem eventually_standard (e : 0 < ε) : ∀ᶠ t in atTop, ∀ k : Fin n → ℕ, (∀ r, k r ≤ exp (t ^ 2)) →
    (primeSum t fun p => ∫ B, D.apartStandard m o r l p T B k ∂standard (exp (t ^ 2))) ≤ ε := by
  have := Fintype.ofFinite α
  obtain ⟨δ, hδ, one, tiny⟩ := ((eventually_lt_nhds one_pos).and
    (((continuous_const_mul (1 + 9 * fldDeg * Nat.card T.κ * n : ℝ)).tendsto' 0 0 (by simp)).eventually_le_const e)).exists_gt
  let g (j) : G := (o j).elim (·.g) 1
  filter_upwards [D.exists_good m T same ((admissible_wideLaw fun t => one_le_exp (sq_nonneg t)).add (.sum univ fun j => .fixed (g j))) pos 3 hδ
    fun j => (o j).elim (·.sheet) 0, eventually_log_size, eventually_all.2 fun j => (tendsto_pow_atTop three_ne_zero).eventually_ge_atTop (log (size (g j)))] with t ⟨A, small, good⟩ sizes fixed k le
  have large := one_le_exp (sq_nonneg t)
  have : IsProbabilityMeasure (standard (exp (t ^ 2))) := isProbability_box (by positivity) (by positivity)
  simp only [Pi.add_apply, Measure.add_apply, Finset.sum_apply, Measure.coe_finsetSum] at small
  have i (p) : Integrable _ (standard (exp (t ^ 2))) := (D.bdd_apartStandard m o r l p T k).integrable (D.measurable_apartStandard ..).aestronglyMeasurable
  let E := toMeasurable (standard (exp (t ^ 2))) (⋃ r, (· * slide (k r : Adele)) ⁻¹' A)
  have rare : (standard (exp (t ^ 2))).real E ≤ n * δ := by
    rw [Measure.real, measure_toMeasurable]
    refine (measureReal_iUnion_fintype_le _).trans ((sum_le_sum fun r _ => ENNReal.toReal_le_of_le_ofReal hδ.le ?_).trans_eq (by simp))
    exact (standard_le_wideLaw large (by rw [Adele.norm_natCast]; linarith [le r, le_self_pow₀ large three_ne_zero]) A).trans (le_self_add.trans small)
  have iE := (integrable_const (μ := standard (exp (t ^ 2))) (9 * fldDeg * Nat.card T.κ : ℝ)).indicator (s := E) (measurableSet_toMeasurable ..)
  rw [← IsFinite.integral _ i]
  refine (integral_mono_ae (IsFinite.integrable _ i) ((integrable_const δ).fun_add iE) (sizes.mono fun B sizes => ?_)).trans ?_
  · by_cases h : B ∈ E <;> simp only [h, Set.indicator_of_mem, not_false_eq_true, Set.indicator_of_notMem, add_zero]
    · refine le_add_of_nonneg_of_le hδ.le ((IsFinite.mono _ fun _ => T.apart_le ..).trans ?_)
      grw [Weight.const, mass_primeSum]
    refine (primeSum_apply _).trans_le (good _ _ (fun j => ?_) fun b => (log_columnInt_le _).trans (sizes _ (le _)))
    rcases eq : o j with a | a
    · have eq : g j = a.g := by simp [g, eq]
      refine ⟨fun (mem : a.g ∈ A) => one.not_ge ?_, (eq ▸ fixed j :)⟩
      simpa [eq, mem] using (single_le_sum (fun _ _ => zero_le) (mem_univ j)).trans (le_add_self.trans small)
    · exact ⟨fun mem => h (subset_toMeasurable _ _ (Set.mem_iUnion.2 ⟨a, mem⟩)),
        show log (size (B * _)) ≤ _ by linarith [sizes _ (le a), Problem.half_le_log_size (B * slide (k a : Adele)), norm_nonneg Leg.mu⁻¹.val]⟩
  · rw [integral_add (integrable_const _) iE, integral_indicator_const _ (measurableSet_toMeasurable ..), smul_eq_mul]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right rare (by positivity))).trans (tiny.trans_eq' ?_)
    simp; ring

variable [SmallExcess Y]

omit same [Reciprocal Θ Y] in
theorem coupled : Coupled fun p z γ k =>
    T.apart W p (D.onColumn m o r l p (basis z.1, z.2)) (D.onRow m o r l p (basis z.1, z.2)) - D.apartStandard m o r l p T (basis z.1 * ofInt γ) k := by
  have := Fintype.ofFinite α; have := Fintype.ofFinite β
  have v (p) := (modulus_power (W := W) (p := p) T.pos).1
  refine Coupled.mono (d := fun p z γ k => _) ?_ fun p z γ k => sub_le_iff_le_add'.2 (T.apart_le_add ..)
  simp only [onColumn, onRow, D.distAt_eval _ T.pos]
  refine .add (.add (.sum fun j => ?_) (.sum fun b => .explicit Λ pos (fun p => le_mul_of_one_le_left pos.le (one_lt_prime p).le) _ T.pos _))
    (.add (.sum fun j => ?_) (.sum fun b => .explicit Λ pos (fun _ => le_rfl) _ T.pos _))
  all_goals rcases o j with g | a
  exacts [by simpa [distAt_self (v _)] using .zero, .member Y _ T.pos a, by simpa [distAt_self (v _)] using .zero, .mirror Y _ T.pos a]

theorem rare : Blocks.Rare fun p => columnLaw p n fun z => T.apart W p (D.onColumn m o r l p (basis z.1, z.2)) (D.onRow m o r l p (basis z.1, z.2)) := by
  refine (tendsto_zero_iff_le fun _ => sum_nonneg fun p _ => mul_nonneg (weight_pos p).le (le_max_right ..)).2 fun ε e => ?_
  obtain ⟨err, b, small, h⟩ := D.coupled m o r T pos _ (half_pos e)
  obtain ⟨J, h, j⟩ := (h.and (eventually_gt_atTop 0)).exists
  filter_upwards [small, eventually_columns (D := (D.apartStandard m o r l · T))
    (u := fun p z => T.apart W p (D.onColumn m o r l p (basis z.1, z.2)) (D.onRow m o r l p (basis z.1, z.2)) - err p z)
    (h.mono fun p h l x y γ k meet => sub_le_comm.1 (h (l, x, y) γ k meet)) j (.sub (T.bdd_apart ..) b) (D.measurable_apartStandard m o r l · T)
    (D.bdd_apartStandard m o r l · T) (fun _ _ _ => T.apart_nonneg ..) (fun _ => D.eventually_standard m o r T same pos) (half_pos e)] with t a b
  simp only [Weight.map_sub] at b
  simp only [max_eq_left (Weight.nonneg _ (fun _ => T.apart_nonneg ..) (T.bdd_apart ..)), ← primeSum_apply]; linarith

theorem typical_alike : ∀ᶠ F in typicalFar W, ∀ w, IsLimit F.𝒰 (fun i => columnLaw (F.p i) n) w →
    ∀ᶠ z in w.ae, Alike (F.limit.lim fun i => D.onColumn m o r l (F.p i) (basis (z i).1, (z i).2))
      (F.limit.lim fun i => D.onRow m o r l (F.p i) (basis (z i).1, (z i).2)) := by
  refine typical_alike_of_rare (columnLaw · n) (fun p z => D.onColumn m o r l p (basis z.1, z.2)) (fun p z => D.onRow m o r l p (basis z.1, z.2))
    (fun T p => ?_) fun T => D.rare m o r T same pos
  have := T.measurable_gap_prod W p (X := D.onColumn m o r l p) (Y := D.onRow m o r l p) ?_ ?_
  · have k := this.comp (f := fun z : L.Place × Lattices.Lat × _ => (z.1, basis z.2.1, z.2.2)) (by fun_prop)
    exact k
  all_goals
    refine fun a => D.continuous_eval _ (fun j _ => ?_) fun b => (intEmb auxMu * (a.1 - a.2 (r b)))⁻¹
    cases o j <;> simp only [Sum.elim, far]
    exacts [continuous_const, continuous_member Y _ _ ((continuous_mul_const _).mul_const _)]

end Block
end RankTwoForms.Points.Levels
