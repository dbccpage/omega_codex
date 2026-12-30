import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.LatticesCocompact
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.LinearAlgebra.Trace

noncomputable section
namespace SteinbergForms.Definite.Traces
open MeasureTheory Filter Topology Function
open IsLattice (Periodic domain isFundamentalDomain)
open scoped ENNReal Pointwise
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

variable {Λ X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [MeasureSpace X] [BorelSpace X] [T2Space X] [SecondCountableTopology X]
  [LocallyCompactSpace X] [(volume : Measure X).IsHaarMeasure] {f g : X → ℝ}

structure Tame (f : X → ℝ) : Prop where
  continuous : Continuous f
  le : ∃ b : X → ℝ≥0∞, Measurable b ∧ ∫⁻ u, b u ≠ ∞ ∧ ∀ᶠ v in 𝓝 1, ∀ u, ‖f u‖ₑ ≤ b (u * v)

def conv (f g : X → ℝ) (u : X) : ℝ := ∫ w, f w * g (w⁻¹ * u)

namespace Tame

theorem integrable (h : Tame f) : Integrable f :=
  let ⟨_, _, i, le⟩ := h.le
  ⟨h.continuous.aestronglyMeasurable, (lintegral_mono fun u => by simpa using le.self_of_nhds u).trans_lt i.lt_top⟩

theorem bounded (h : Tame f) : ∃ C, ∀ u, ‖f u‖ ≤ C := by
  obtain ⟨b, -, i, le⟩ := h.le
  obtain ⟨W, le, o, p⟩ := eventually_nhds_iff.1 le
  have z := o.measure_ne_zero volume ⟨_, p⟩
  refine ⟨((∫⁻ u, b u) / volume W).toReal, fun u => (toReal_enorm _).ge.trans <| ENNReal.toReal_mono (ENNReal.div_ne_top i z) ?_⟩
  rw [ENNReal.le_div_iff_mul_le (.inl z) (.inr i), ← setLIntegral_const, ← lintegral_mul_left_eq_self b u]
  exact (setLIntegral_mono' o.measurableSet fun v p => le v p u).trans (setLIntegral_le_lintegral ..)

protected theorem conv (h : Tame f) (k : Tame g) : Tame (conv f g) := by
  obtain ⟨⟨C, c⟩, b, s, i, le⟩ := And.intro k.bounded k.le
  have := h.continuous; have := k.continuous
  have M : Measurable (uncurry fun u w => ‖f w‖ₑ * b (w⁻¹ * u)) := (h.continuous.measurable.enorm.comp measurable_snd).mul (s.comp (by fun_prop))
  refine ⟨continuous_of_dominated (fun _ => by fun_prop) (fun _ => .of_forall fun _ => norm_mul_le_of_le le_rfl (c _)) (h.integrable.norm.mul_const C)
    (.of_forall fun _ => by fun_prop), _, M.lintegral_prod_right (ν := volume), ?_, le.mono fun v le u => (enorm_integral_le_lintegral_enorm _).trans <|
      lintegral_mono fun w => by grw [enorm_mul, le, mul_assoc]⟩
  rw [lintegral_lintegral_swap M.aemeasurable]
  simp only [lintegral_const_mul' _ _ enorm_ne_top, lintegral_mul_left_eq_self b, lintegral_mul_const' _ _ i]
  exact ENNReal.mul_ne_top h.integrable.2.ne i

theorem sum {ι : Type} [Fintype ι] (h : Tame f) (x : ι → X) : Tame fun u => ∑ i, f (x i * u) := by
  obtain ⟨c, b, s, i, le⟩ := h
  refine ⟨by fun_prop, fun u => ∑ i, b (x i * u), by fun_prop, ?_, le.mono fun v le u => (enorm_sum_le ..).trans <|
    Finset.sum_le_sum fun i _ => by grw [le, mul_assoc]⟩
  rw [lintegral_finsetSum _ (by fun_prop)]
  exact ENNReal.sum_ne_top.2 fun _ _ => (lintegral_mul_left_eq_self ..).trans_ne i

end Tame

variable [Group Λ] [Countable Λ] (d : Λ →* X) [l : IsLattice d]

def forms : Submodule ℝ (X → ℝ) where
  carrier := {φ | Continuous φ ∧ Periodic d φ}
  zero_mem' := ⟨continuous_zero, fun _ _ => rfl⟩
  add_mem' p q := ⟨p.1.add q.1, fun γ x => congr($(p.2 γ x) + $(q.2 γ x))⟩
  smul_mem' r _ p := ⟨p.1.const_smul r, fun γ x => congr(r * $(p.2 γ x))⟩

theorem isCompact_domain : IsCompact (closure (domain d)) := (IsLattice.exists_domain d).choose_spec.2.1

theorem integrableOn (h : Continuous f) : IntegrableOn f (domain d) := (h.continuousOn.integrableOn_compact (isCompact_domain d)).mono_set subset_closure

theorem integral_series (h : Integrable f) : ∫ x in domain d, ∑' γ, f (d γ * x) = ∫ x, f x := by
  have e (x) : ∑' γ, f (d γ * x) = ∑' γ : d.range, f (γ • x) := (MonoidHom.ofInjective l.injective).toEquiv.tsum_eq fun γ => f (γ • x)
  simp only [e]
  exact (integral_tsum (fun γ : d.range => (h.comp_mul_left γ.1).1.restrict) (((isFundamentalDomain d).lintegral_eq_tsum'' _).symm.trans_ne h.2.ne)).trans
    ((isFundamentalDomain d).integral_eq_tsum'' _ h).symm

def dot : forms d →ₗ[ℝ] forms d →ₗ[ℝ] ℝ :=
  have i (φ ψ : forms d) := integrableOn d (φ.2.1.mul ψ.2.1)
  .mk₂ ℝ (fun φ ψ => ∫ x in domain d, φ.1 x * ψ.1 x)
    (fun φ χ ψ => (congrArg _ (funext fun _ => add_mul ..)).trans (integral_add (i φ ψ) (i χ ψ)))
    (fun r _ _ => (congrArg _ (funext fun _ => mul_assoc ..)).trans (integral_const_mul r _))
    (fun φ χ ψ => (congrArg _ (funext fun _ => mul_add ..)).trans (integral_add (i φ χ) (i φ ψ)))
    fun r _ _ => (congrArg _ (funext fun _ => mul_left_comm ..)).trans (integral_const_mul r _)

def mass (F : X → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ x in domain d, ∑' γ, F (x⁻¹ * d γ * x)

def diagonal (f : X → ℝ) : ℝ := (mass d fun x => .ofReal (f x)).toReal - (mass d fun x => .ofReal (-f x)).toReal

section
variable {d}

theorem dot_apply (φ ψ : forms d) : dot d φ ψ = ∫ x in domain d, φ.1 x * ψ.1 x := rfl

theorem dot_comm (φ ψ : forms d) : dot d φ ψ = dot d ψ φ := by simp only [dot_apply, mul_comm]

theorem eq_zero_of_dot {φ : forms d} (h : dot d φ φ = 0) : φ = 0 := by
  have k := ((integral_eq_zero_iff_of_nonneg (fun _ => mul_self_nonneg _) (integrableOn d (φ.2.1.mul φ.2.1))).1 h).mono fun _ => mul_self_eq_zero.1
  have o := φ.2.1.isOpen_support
  refine Subtype.ext <| support_eq_empty_iff.1 <| o.eq_empty_of_measure_zero (μ := volume) <| (isFundamentalDomain d).measure_zero_of_invariant _ ?_
    ((Measure.restrict_apply o.measurableSet).symm.trans k)
  rintro ⟨_, γ, rfl⟩
  ext x
  exact Set.mem_smul_set_iff_inv_smul_mem.trans (show φ.1 ((d γ)⁻¹ * x) ≠ 0 ↔ _ by rw [← map_inv, φ.2.2]; rfl)

theorem bounded (φ : forms d) : ∃ C, ∀ x, ‖φ.1 x‖ ≤ C :=
  let ⟨_, c, k⟩ := l.cocompact
  (c.exists_bound_of_continuousOn φ.2.1.continuousOn).imp fun _ h x => (k x).elim fun γ p => φ.2.2 γ x ▸ h _ p

def move (a : X) : Module.End ℝ (forms d) := (LinearMap.funLeft ℝ ℝ (· * a)).restrict fun φ (h : φ ∈ forms d) =>
  ⟨h.1.comp (continuous_mul_const a), fun γ x => by simp [mul_assoc, h.2 _ _]⟩

@[simp] theorem move_apply (a) (φ : forms d) (x) : (move a φ).1 x = φ.1 (x * a) := rfl

theorem dot_move [(volume : Measure X).IsMulRightInvariant] (a) (φ ψ : forms d) : dot d (move a φ) ψ = dot d φ (move a⁻¹ ψ) := by
  have p : Periodic d fun x => φ.1 x * (move a⁻¹ ψ).1 x := fun γ x => congr($(φ.2.2 γ x) * $((move a⁻¹ ψ).2.2 γ x))
  simpa [dot_apply, IsLattice.prob, ENNReal.toReal_eq_zero_iff, (isFundamentalDomain d).measure_ne_zero (NeZero.ne _),
    measure_ne_top_of_subset (μ := volume) subset_closure (isCompact_domain d).measure_ne_top] using p.integral_mul_right a

theorem integrable_mul (h : Integrable f) (φ : forms d) (x) : Integrable fun g => f g * φ.1 (x * g) :=
  (bounded φ).elim fun _ c => h.mul_bdd (φ.2.1.comp (continuous_const_mul x)).aestronglyMeasurable (.of_forall fun _ => c _)

end

namespace Tame
variable (h : Tame f)

def op : Module.End ℝ (forms d) where
  toFun φ := ⟨fun x => ∫ g, f g * φ.1 (x * g), (Traces.bounded φ).elim fun C c => continuous_of_dominated (fun x => (integrable_mul h.integrable φ x).1)
    (fun _ => .of_forall fun _ => norm_mul_le_of_le le_rfl (c _)) (h.integrable.norm.mul_const C) (.of_forall fun g => (φ.2.1.comp (continuous_mul_const g)).const_mul _),
    fun γ x => by simp only [mul_assoc, φ.2.2 _ _]⟩
  map_add' φ ψ := Subtype.ext <| funext fun x => (congrArg _ (funext fun _ => mul_add ..)).trans (integral_add (integrable_mul h.integrable φ x) (integrable_mul h.integrable ψ x))
  map_smul' r _ := Subtype.ext <| funext fun _ => (congrArg _ (funext fun _ => mul_left_comm ..)).trans (integral_const_mul r _)

theorem op_apply (φ x) : (h.op d φ).1 x = ∫ g, f g * φ.1 (x * g) := rfl

theorem op_conv (k : Tame g) (φ) : (h.conv k).op d φ = h.op d (k.op d φ) := by
  ext x
  obtain ⟨C, c⟩ := Traces.bounded φ
  simp only [op_apply, Traces.conv, ← integral_mul_const, ← integral_const_mul]
  rw [← integral_integral_swap]
  · exact congrArg _ (funext fun w => (integral_mul_left_eq_self _ w).symm.trans (by simp [mul_assoc]))
  exact ((measurePreserving_prod_inv_mul volume volume).integrable_comp_of_integrable (h.integrable.mul_prod k.integrable)).mul_bdd
    (φ.2.1.comp (continuous_snd.const_mul x)).aestronglyMeasurable (.of_forall fun _ => c _)

theorem dot_op (φ ψ) : dot d (h.op d φ) ψ = ∫ g, f g * dot d (move g φ) ψ := by
  obtain ⟨C, c⟩ := Traces.bounded φ
  simp only [dot_apply, op_apply, move_apply, ← integral_mul_const, ← integral_const_mul, ← mul_assoc, mul_right_comm _ (φ.1 _)]
  exact .symm <| integral_integral_swap <| (h.integrable.mul_prod (integrableOn d ψ.2.1)).mul_bdd
    (φ.2.1.comp (continuous_snd.mul continuous_fst)).aestronglyMeasurable (.of_forall fun _ => c _)

theorem eq_zero [(volume : Measure X).IsMulRightInvariant] (symm : ∀ u, f u⁻¹ = f u) {φ} (p : φ ∈ (h.op d).range) (e : h.op d φ = 0) : φ = 0 := by
  have := SteinbergRankThree.Haar.isInvInvariant (volume : Measure X)
  have k (φ ψ) : dot d (h.op d φ) ψ = dot d (h.op d ψ) φ := by
    rw [dot_op, dot_op, ← integral_inv_eq_self]; simp only [symm, dot_move _ φ, inv_inv, dot_comm φ]
  obtain ⟨φ, rfl⟩ := p
  exact eq_zero_of_dot (by rw [k, e]; simp)

include h

theorem exists_bound (y : X) : ∃ W ∈ 𝓝 y, ∃ C ≠ ∞, ∀ x, ∃ u : Λ → ℝ≥0∞, ∑' γ, u γ ≤ C ∧ ∀ γ, ∀ y ∈ W, ‖f (x * d γ * y)‖ₑ ≤ u γ := by
  obtain ⟨⟨K, c, k⟩, b, -, i, le⟩ := And.intro (exists_compact_mem_nhds (1 : X)) h.le
  have free : ∀ᶠ v in 𝓝 (1 : X), ∀ γ, d γ = v → γ = 1 := by
    filter_upwards [k, ((l.finite c).subset (t := {γ | d γ ∈ K ∧ γ ≠ 1}) fun _ => And.left).eventually_all.2 fun γ p =>
      eventually_ne_nhds ((map_ne_one_iff d l.injective).2 p.2).symm] with v p q γ e
    exact not_not.1 fun z => q γ ⟨e ▸ p, z⟩ e.symm
  have near : ∀ᶠ p : X × X in 𝓝 (y, y), _ := (((continuous_fst.inv.mul continuous_snd).tendsto' _ _ (by simp)).eventually le).and
    (((continuous_fst.mul continuous_snd.inv).tendsto' _ _ (by simp)).eventually free)
  rw [nhds_prod_eq] at near
  obtain ⟨W, ⟨p, o⟩, s⟩ := (nhds_basis_opens y).prod_self.eventually_iff.1 near
  have z := o.measure_ne_zero volume ⟨_, p⟩
  refine ⟨W, o.mem_nhds p, _, ENNReal.div_ne_top i z, fun x => ⟨fun γ => (∫⁻ u in (x * d γ) • W, b u) / volume W, ?_, fun γ y p => ?_⟩⟩
  · simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
    grw [← lintegral_iUnion (fun _ => (o.smul _).measurableSet), setLIntegral_le_lintegral]
    refine fun γ δ z => Set.disjoint_left.2 ?_
    rintro _ ⟨u, p, rfl⟩ ⟨v, q, e⟩
    simp only [smul_eq_mul, mul_assoc, mul_right_inj] at e
    exact z (inv_mul_eq_one.1 ((@s (u, v) ⟨p, q⟩).2 _ (by simp [eq_mul_inv_iff_mul_eq, mul_assoc, e])))
  rw [ENNReal.le_div_iff_mul_le (.inl z) (.inr (ne_top_of_le_ne_top i (setLIntegral_le_lintegral ..))), ← measure_smul _ (x * d γ), ← setLIntegral_const]
  refine setLIntegral_mono' (o.smul _).measurableSet ?_
  rintro _ ⟨v, q, rfl⟩
  simpa [mul_assoc] using (@s (y, v) ⟨p, q⟩).1 (x * d γ * y)

theorem mass_ne_top {F} (le : ∀ x, F x ≤ ‖f x‖ₑ) : mass d F ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_set subset_closure)
  refine (isCompact_domain d).induction_on (p := fun s => ∫⁻ x in s, ∑' γ, F (x⁻¹ * d γ * x) ≠ ∞) (by simp) (fun _ _ s z => ne_top_of_le_ne_top z (lintegral_mono_set s))
    (fun _ _ a b => ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨a, b⟩) (lintegral_union_le ..)) fun y _ => ?_
  obtain ⟨W, p, C, z, k⟩ := h.exists_bound d y
  obtain ⟨K, q, s, c⟩ := local_compact_nhds p
  refine ⟨K, nhdsWithin_le_nhds q, ne_top_of_le_ne_top ((setLIntegral_const ..).trans_ne (ENNReal.mul_ne_top z c.measure_ne_top)) <|
    setLIntegral_mono' c.measurableSet fun x p => ?_⟩
  obtain ⟨u, a, b⟩ := k x⁻¹
  exact (ENNReal.tsum_le_tsum fun γ => (le _).trans (b γ x (s p))).trans a

theorem series_mem (x : X) : (fun y => ∑' γ, f (x⁻¹ * d γ * y)) ∈ forms d := by
  refine ⟨continuous_iff_continuousAt.2 fun y => ?_, fun δ y => .trans (by simp [mul_assoc]) ((Equiv.mulRight δ).tsum_eq _)⟩
  obtain ⟨W, p, C, z, k⟩ := h.exists_bound d y
  obtain ⟨u, a, b⟩ := k x⁻¹
  replace z := ne_top_of_le_ne_top z a
  exact (continuousOn_tsum (fun γ => (h.continuous.comp (continuous_const_mul (x⁻¹ * d γ))).continuousOn) (ENNReal.summable_toReal z)
    fun γ y p => (toReal_enorm _).ge.trans (ENNReal.toReal_mono (ENNReal.ne_top_of_tsum_ne_top z γ) (b γ y p))).continuousAt p

theorem diagonal_eq : diagonal d f = ∫ x in domain d, ∑' γ, f (x⁻¹ * d γ * x) := by
  have c := h.continuous
  have k {F} (m : Measurable F) : mass d F = ∑' γ, ∫⁻ x in domain d, F (x⁻¹ * d γ * x) := lintegral_tsum fun _ => by fun_prop
  have s {F} (m : Measurable F) (le : ∀ x, F x ≤ ‖f x‖ₑ) : HasSum (fun γ => (∫⁻ x in domain d, F (x⁻¹ * d γ * x)).toReal) (mass d F).toReal := by
    have z := k m ▸ h.mass_ne_top d le
    rw [k m, ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top z)]; exact (ENNReal.summable_toReal z).hasSum
  rw [integral_tsum (fun _ => by fun_prop) (k (F := (‖f ·‖ₑ)) (by fun_prop) ▸ h.mass_ne_top d fun _ => le_rfl)]
  exact (((s (by fun_prop) fun _ => Real.ofReal_le_enorm _).sub (s (by fun_prop) fun _ => (Real.ofReal_le_enorm _).trans_eq (enorm_neg _))).congr_fun fun γ =>
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrableOn d (by fun_prop))).tsum_eq.symm

theorem trace_eq {N : Submodule ℝ (forms d)} [FiniteDimensional ℝ N] (into : ∀ φ, h.op d φ ∈ N) {A : Module.End ℝ N} (e : ∀ φ, (A φ).1 = h.op d φ) :
    LinearMap.trace ℝ N A = diagonal d f := by
  let K (x) : forms d := ⟨_, h.series_mem d x⟩
  have row (x φ) : dot d (K x) φ = (h.op d φ).1 x := by
    rw [op_apply, ← integral_mul_left_eq_self _ x⁻¹, ← integral_series d ((integrable_mul h.integrable φ x).comp_mul_left x⁻¹)]
    simp [dot_apply, K, φ.2.2 _ _, tsum_mul_right, mul_assoc]
  have dual (L : Module.Dual ℝ N) : ∃ a, dot d a = L ∘ₗ (h.op d).codRestrict N into := by
    have top := Submodule.span_eq_top_of_ne_zero (R := ℝ) (M := N) (s := .range fun x : X => LinearMap.proj (φ := fun _ => ℝ) x ∘ₗ (forms d).subtype ∘ₗ N.subtype) fun φ z => by
      exact Set.exists_range_iff.2 (not_forall.1 fun e => z (Subtype.ext (Subtype.ext (funext e))))
    exact (Submodule.span_le (p := (dot d).range.comap ((h.op d).codRestrict N into).dualMap)).2
      (Set.range_subset_iff.2 fun x => ⟨K x, LinearMap.ext (row x)⟩) (top.ge (x := L) trivial)
  have b := Module.finBasis ℝ N
  choose a q using fun i => dual (b.coord i)
  have k (x) : K x = ∑ i, (b i).1.1 x • a i := by
    suffices dot d (K x - ∑ i, (b i).1.1 x • a i) = 0 from sub_eq_zero.1 (eq_zero_of_dot (by rw [this]; rfl))
    ext φ
    have := congr($(b.sum_repr ((h.op d).codRestrict N into φ)).1.1 x)
    simpa [q, row, sub_eq_zero, mul_comm, -Module.Basis.sum_repr] using this.symm
  have r (x) : ∑' γ, f (x⁻¹ * d γ * x) = ∑ i, (a i).1 x * (b i).1.1 x := by simpa [mul_comm (G := ℝ)] using congr($(k x).1 x)
  rw [h.diagonal_eq d, funext r, integral_finsetSum _ fun i _ => integrableOn d ((a i).2.1.fun_mul (b i).1.2.1), LinearMap.trace_eq_matrix_trace ℝ b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← dot_apply, q, Matrix.diag, LinearMap.toMatrix_apply]
  exact congrArg (b.repr · i) (Subtype.ext (e _))

end Tame

def later : Module.End ℝ (ℕ → ℝ) := .funLeft ℝ ℝ Nat.succ

open Polynomial in
def recurrent : Submodule ℝ (ℕ → ℝ) where
  carrier := {t | ∃ P : ℝ[X], P.coeff 0 ≠ 0 ∧ aeval later P t = 0}
  zero_mem' := ⟨1, by simp⟩
  add_mem' := fun ⟨P, p, a⟩ ⟨Q, q, b⟩ => ⟨P * Q, by simp [p, q], by rw [map_add]; nth_rw 1 [mul_comm]; simp [a, b]⟩
  smul_mem' _ _ := fun ⟨P, p, a⟩ => ⟨P, p, by simp [a]⟩

theorem aeval_shift_apply (P : Polynomial ℝ) (t k) : Polynomial.aeval later P t k = ∑ i ∈ .range (P.natDegree + 1), P.coeff i * t (k + i) := by
  have e (i) : (later ^ i) t k = t (k + i) := by induction i generalizing t with | zero => rfl | succ i h => exact h _
  simp [Polynomial.aeval_eq_sum_range, e]

theorem eq_zero_of_recurrent {t} (h : t ∈ recurrent) (e : ∀ k, t (k + 1) = 0) : t 0 = 0 := by
  obtain ⟨P, p, a⟩ := h
  simpa [aeval_shift_apply, Finset.sum_range_succ', e, p] using congrFun a 0

theorem trace_mem_recurrent {N : Type} [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N] {A : Module.End ℝ N} (h : Injective A) :
    (fun k => LinearMap.trace ℝ N (A ^ k)) ∈ recurrent := ⟨_, LinearMap.minpoly_coeff_zero_of_injective h, funext fun k => by
  have := congr(LinearMap.trace ℝ N (A ^ k * $(minpoly.aeval ℝ A)))
  rw [Polynomial.aeval_eq_sum_range] at this
  simpa [aeval_shift_apply, Finset.mul_sum, pow_add] using this⟩

end SteinbergForms.Definite.Traces
