import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.PeriodicPoints.Basic
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

noncomputable section
namespace SteinbergRankThree.Gauss.Count.Points
open Filter Topology
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

def lower (x : ℚ_[p] × ℚ_[p]) : SL(3, ℚ_[p]) := ⟨!![1, 0, 0; x.1, 1, 0; x.2, 0, 1], by simp [Matrix.det_fin_three]⟩
def upper (y : ℚ_[p] × ℚ_[p]) : SL(3, ℚ_[p]) := ⟨!![1, y.1, y.2; 0, 1, 0; 0, 0, 1], by simp [Matrix.det_fin_three]⟩

theorem val_lower (x) : (lower (p := p) x).1 = !![1, 0, 0; x.1, 1, 0; x.2, 0, 1] := rfl
theorem val_upper (y) : (upper (p := p) y).1 = !![1, y.1, y.2; 0, 1, 0; 0, 0, 1] := rfl

theorem lower_add (x y) : lower (p := p) (x + y) = lower x * lower y := Subtype.ext (by simp [val_lower])
theorem upper_add (x y) : upper (p := p) (x + y) = upper x * upper y := Subtype.ext (by simp [val_upper, add_comm])
@[simp] theorem lower_zero : lower (p := p) 0 = 1 := by simpa using lower_add (p := p) 0 0
@[simp] theorem upper_zero : upper (p := p) 0 = 1 := by simpa using upper_add (p := p) 0 0
theorem inv_lower (x) : (lower (p := p) x)⁻¹ = lower (-x) := inv_eq_of_mul_eq_one_left (by simp [← lower_add])
theorem inv_upper (x) : (upper (p := p) x)⁻¹ = upper (-x) := inv_eq_of_mul_eq_one_left (by simp [← upper_add])
@[fun_prop] theorem continuous_lower : Continuous (lower (p := p)) := Continuous.subtype_mk (by fun_prop) _
@[fun_prop] theorem continuous_upper : Continuous (upper (p := p)) := Continuous.subtype_mk (by fun_prop) _

theorem lower_mem {x} (a : ‖x.1‖ ≤ 1) (b : ‖x.2‖ ≤ 1) : lower x ∈ integers p := by simp [mem_integers, val_lower, Fin.forall_fin_succ, a, b]
theorem upper_mem {x} (a : ‖x.1‖ ≤ 1) (b : ‖x.2‖ ≤ 1) : upper x ∈ integers p := by simp [mem_integers, val_upper, Fin.forall_fin_succ, a, b]

theorem val_slope_pow (n : ℕ) :
    (Separation.slope p ^ n).1 = !![((p : ℚ_[p]) ^ n) ^ 2, 0, 0; 0, ((p : ℚ_[p]) ^ n)⁻¹, 0; 0, 0, ((p : ℚ_[p]) ^ n)⁻¹] := by
  rw [Matrix.SpecialLinearGroup.coe_pow, Separation.slope, Matrix.diagonal_pow, Matrix.diagonal_fin_three]
  simp [pow_right_comm]

theorem lower_mul_slope (x) (n : ℕ) : lower x * Separation.slope p ^ n = Separation.slope p ^ n * lower (((p : ℚ_[p]) ^ n) ^ 3 • x) := by
  have : (p : ℚ_[p]) ≠ 0 := NeZero.ne _
  ext i j
  simp only [Matrix.SpecialLinearGroup.coe_mul, val_slope_pow, val_lower]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp

theorem upper_mul_slope (y) (n : ℕ) : upper (((p : ℚ_[p]) ^ n) ^ 3 • y) * Separation.slope p ^ n = Separation.slope p ^ n * upper y := by
  have : (p : ℚ_[p]) ≠ 0 := NeZero.ne _
  ext i j
  simp only [Matrix.SpecialLinearGroup.coe_mul, val_slope_pow, val_upper]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp

theorem implicit {K Q Z : Type} [NontriviallyNormedField K] [NormedAddCommGroup Q] [NormedSpace K Q] [CompleteSpace Q] [NormedAddCommGroup Z]
    [NormedSpace K Z] [CompleteSpace Z] {H : Q × Z → Z} {q z} (a : AnalyticAt K H (q, z)) (e : ∀ y, H (q, y) = y - z) :
    ∃ f, Tendsto f (𝓝 q) (𝓝 z) ∧ ∀ᶠ r in 𝓝 q, H (r, f r) = 0 := by
  have d := a.hasStrictFDerivAt
  have i : (fderiv K H (q, z) ∘L .inr K Q Z).IsInvertible := ⟨.refl K Z,
    (((hasFDerivAt_id z).sub_const z).congr_of_eventuallyEq (.of_forall e)).unique (d.hasFDerivAt.comp z (hasFDerivAt_prodMk_right q z))⟩
  exact ⟨_, d.tendsto_implicitFunctionOfProdDomain i, by simpa [e] using d.eventually_apply_implicitFunctionOfProdDomain i⟩

def cell (J : Set SL(3, ℚ_[p])) : Set SL(3, ℚ_[p]) :=
  {w | w.1 0 0 ≠ 0 ∧ lower (w.1 1 0 / w.1 0 0, w.1 2 0 / w.1 0 0) ∈ J ∧ upper (-w.1 0 1 / w.1 0 0, -w.1 0 2 / w.1 0 0) ∈ J}

variable {J : Set SL(3, ℚ_[p])}

@[fun_prop] theorem continuous_entry (i j) : Continuous fun w : SL(3, ℚ_[p]) => w.1 i j := continuous_subtype_val.matrix_elem i j

theorem isOpen_cell (o : IsOpen J) : IsOpen (cell J) := isOpen_iff_eventually.2 fun w ⟨n, a, b⟩ =>
  have c i j := (continuous_entry i j).tendsto w
  ((c 0 0).eventually_ne n).and <| .and
    ((((c 1 0).div (c 0 0) n).prodMk_nhds ((c 2 0).div (c 0 0) n)) ((o.preimage continuous_lower).mem_nhds a))
    ((((c 0 1).neg.div (c 0 0) n).prodMk_nhds ((c 0 2).neg.div (c 0 0) n)) ((o.preimage continuous_upper).mem_nhds b))

theorem closing_near (o : IsOpen J) {w} (h : w ∈ cell J) : ∀ᶠ q : ℕ × SL(3, ℚ_[p]) in atTop ×ˢ 𝓝 w, ∃ c ∈ J, ∃ d ∈ J,
    c * Separation.slope p ^ q.1 = Separation.slope p ^ q.1 * d ∧ Commute (c⁻¹ * q.2 * d).1 (Matrix.single 0 0 1) := by
  obtain ⟨n, a, b⟩ := h
  let X := (ℚ_[p] × (Fin 3 → Fin 3 → ℚ_[p])) × (ℚ_[p] × ℚ_[p]) × ℚ_[p] × ℚ_[p]
  let M (x : X) := (upper (-(x.1.1 • x.2.2))).1 * (lower (-x.2.1)).1 * .of x.1.2 * ((lower (x.1.1 • x.2.1)).1 * (upper x.2.2).1)
  have an (x) : ∀ i j, AnalyticAt ℚ_[p] (M · i j) x := by
    have mul {A B : X → M3 ℚ_[p]} (a : ∀ i j, AnalyticAt ℚ_[p] (A · i j) x) (b : ∀ i j, AnalyticAt ℚ_[p] (B · i j) x) (i j) :
      AnalyticAt ℚ_[p] (fun x => (A x * B x) i j) x := Finset.univ.analyticAt_fun_sum fun k _ => (a i k).fun_mul (b k j)
    have lin (f : X → ℚ_[p]) (a : ∀ x y, f (x + y) = f x + f y) (b : ∀ (c : ℚ_[p]) x, f (c • x) = c • f x) :
      AnalyticAt ℚ_[p] f x := (LinearMap.toContinuousLinearMap ⟨⟨f, a⟩, b⟩).analyticAt x
    refine mul (mul (mul ?_ ?_) fun i j => lin _ (fun _ _ => rfl) fun _ _ => rfl) (mul ?_ ?_) <;>
      simp [val_lower, val_upper, Fin.forall_fin_succ, analyticAt_const] <;> constructor <;>
      (try refine .fun_neg ?_) <;> (try refine .fun_mul ?_ ?_) <;> exact lin _ (fun _ _ => rfl) fun _ _ => rfl
  obtain ⟨f, t, e⟩ := implicit (K := ℚ_[p]) (H := fun x : X => ((-M x 1 0 / w.1 0 0, -M x 2 0 / w.1 0 0), M x 0 1 / w.1 0 0, M x 0 2 / w.1 0 0))
    (q := (0, fun i j => w.1 i j)) (z := ((w.1 1 0 / w.1 0 0, w.1 2 0 / w.1 0 0), -w.1 0 1 / w.1 0 0, -w.1 0 2 / w.1 0 0))
    (((an _ 1 0).neg.div_const.prod (an _ 2 0).neg.div_const).prod ((an _ 0 1).div_const.prod (an _ 0 2).div_const)) fun y => by
      simp only [M, Matrix.mul_apply, Fin.sum_univ_three]
      ext <;> simp [val_lower, val_upper] <;> field_simp <;> ring
  have z : Tendsto (fun q : ℕ × SL(3, ℚ_[p]) => ((p : ℚ_[p]) ^ q.1) ^ 3) (atTop ×ˢ 𝓝 w) (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).comp (tendsto_fst (g := 𝓝 w))).pow 3
  have r := z.prodMk_nhds (((continuous_pi fun i => continuous_pi (continuous_entry i)).tendsto w).comp tendsto_snd)
  replace t := t.comp r
  have c : Continuous fun x : _ × _ => lower (p := p) x.1 * upper x.2 := by fun_prop
  filter_upwards [r.eventually e, (t.fst_nhds.prodMk_nhds (z.smul t.snd_nhds)) ((o.preimage c).mem_nhds (by simpa [-Prod.smul_mk] using a)),
    ((z.smul t.fst_nhds).prodMk_nhds t.snd_nhds) ((o.preimage c).mem_nhds (by simpa [-Prod.smul_mk] using b))] with q e a b
  refine ⟨_, a, _, b, ?_, ?_⟩
  · dsimp only; rw [mul_assoc, upper_mul_slope, ← mul_assoc, lower_mul_slope, mul_assoc]
  · simp only [Prod.mk_eq_zero, div_eq_zero_iff, n, or_false, neg_eq_zero] at e
    dsimp only; rw [mul_inv_rev, inv_lower, inv_upper]
    exact Special.commute_single_iff.2 ⟨e.2.1, e.2.2, e.1⟩

theorem closing (o : IsOpen J) {C} (c : IsCompact C) (h : C ⊆ cell J) : ∀ᶠ n : ℕ in atTop, ∀ w ∈ C, ∃ c ∈ J, ∃ d ∈ J,
    c * Separation.slope p ^ n = Separation.slope p ^ n * d ∧ Commute (c⁻¹ * w * d).1 (Matrix.single 0 0 1) :=
  (Eventually.curry (c.mem_prod_nhdsSet_of_forall fun _ m => closing_near o (h m))).mono fun _ => Eventually.self_of_nhdsSet

theorem tendsto_slope : Tendsto (Separation.slope p ^ ·) (atTop : Filter ℕ) (cocompact _) := by
  refine hasBasis_cocompact.tendsto_right_iff.2 fun C c => ?_
  obtain ⟨B, b⟩ := c.exists_bound_of_continuousOn (continuous_entry 1 1).continuousOn
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)).eventually_gt_atTop B] with n l m
  exact l.not_ge (by simpa [val_slope_pow, -Matrix.SpecialLinearGroup.coe_pow] using b _ m)

end SteinbergRankThree.Gauss.Count.Points
