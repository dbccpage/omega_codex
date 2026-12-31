import Gln.GaussianModel.SteinbergForms.Definite.Traces.RegularFunctions
import Gln.GaussianModel.SteinbergForms.Definite.OrbitalIntegralsBits.PartitionOfUnity

noncomputable section
namespace SteinbergForms.Definite.Wang.Twisted
open Definite.Traces MeasureTheory Filter Topology Function Module
open IsLattice (domain)
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
variable {Λ X H ι : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [MeasureSpace X] [BorelSpace X] [T2Space X] [SecondCountableTopology X]
  [LocallyCompactSpace X] [(volume : Measure X).IsHaarMeasure] {f : X → ℝ} [Group Λ] [Countable Λ] {d : Λ →* X} [IsLattice d] [Monoid H] [Fintype ι]

variable (d) in
structure Twist where
  τ : X → X
  continuous : Continuous τ
  keeps : MeasurePreserving τ
  lattice : ∃ σ : Λ ≃ Λ, ∀ γ x, τ (d γ * x) = d (σ γ) * τ x

theorem mul_mem_recurrent {N : Type} [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N] {A : End ℝ N} (h : Injective A) (B) :
    (fun k => LinearMap.trace ℝ N (A ^ k * B)) ∈ recurrent := ⟨_, LinearMap.minpoly_coeff_zero_of_injective h, funext fun k => by
  have := congr(LinearMap.trace ℝ N (A ^ k * $(minpoly.aeval ℝ A) * B))
  rw [Polynomial.aeval_eq_sum_range] at this
  simpa [aeval_shift_apply, Finset.mul_sum, Finset.sum_mul, pow_add] using this⟩

namespace Twist
variable (T : Twist d)

def op : End ℝ (forms d) := (LinearMap.funLeft ℝ ℝ T.τ).restrict fun φ (h : φ ∈ forms d) =>
  ⟨h.1.comp T.continuous, fun γ x => T.lattice.elim fun _ e => (congrArg φ (e γ x)).trans (h.2 ..)⟩

@[simp] theorem op_apply (φ x) : (T.op φ).1 x = φ.1 (T.τ x) := rfl

theorem dot_op (φ ψ) : dot d (T.op φ) (T.op ψ) = dot d φ ψ := by
  obtain ⟨σ, e⟩ := T.lattice
  have w := Orbits.isWeight_domain d
  have k {F : X → ℝ≥0∞} (m : Measurable F) (p : ∀ γ x, F (d γ * x) = F x) : ∫⁻ x in domain d, F (T.τ x) = ∫⁻ x in domain d, F x := by
    rw [Orbits.lintegral_domain, Orbits.lintegral_domain, ← T.keeps.lintegral_comp (w.meas.fun_mul m)]
    exact w.lintegral_eq ⟨w.meas.comp T.keeps.1, fun x => by simpa only [comp_apply, e] using (σ.tsum_eq _).trans (w.sum (T.τ x))⟩ (m.comp T.keeps.1) fun _ _ => by rw [e, p]
  have c := φ.2.1.fun_mul ψ.2.1
  refine (integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrableOn d (c.comp T.continuous))).trans <|
    .trans ?_ (integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrableOn d c)).symm
  exact congr(($(k c.measurable.ennreal_ofReal fun _ _ => by simp only [φ.2.2 _ _, ψ.2.2 _ _])).toReal -
    ($(k c.measurable.fun_neg.ennreal_ofReal fun _ _ => by simp only [φ.2.2 _ _, ψ.2.2 _ _])).toReal)

def Keeps (f : X → ℝ) : Prop := ∀ x y, f ((T.τ x)⁻¹ * T.τ y) = f (x⁻¹ * y)

variable {T} in
theorem Keeps.integral_eq (k : T.Keeps f) (c : Continuous f) (φ : forms d) (x) : ∫ g, f g * φ.1 (T.τ (x * g)) = ∫ g, f g * φ.1 (T.τ x * g) := by
  have := φ.2.1
  rw [← integral_mul_left_eq_self _ x⁻¹]
  conv_rhs => rw [← integral_mul_left_eq_self _ (T.τ x)⁻¹, ← T.keeps.map_eq, integral_map T.keeps.aemeasurable (by fun_prop)]
  simp only [mul_inv_cancel_left, k x]

protected def mass (F : X → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ x in domain d, ∑' γ, F ((T.τ x)⁻¹ * d γ * x)

protected def diagonal (f : X → ℝ) : ℝ := (T.mass fun x => .ofReal (f x)).toReal - (T.mass fun x => .ofReal (-f x)).toReal

theorem mass_ne_top (h : Tame f) {F} (le : ∀ x, F x ≤ ‖f x‖ₑ) : T.mass F ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_set subset_closure)
  refine (isCompact_domain d).induction_on (p := fun s => ∫⁻ x in s, ∑' γ, F ((T.τ x)⁻¹ * d γ * x) ≠ ∞) (by simp) (fun _ _ s z => ne_top_of_le_ne_top z (lintegral_mono_set s))
    (fun _ _ a b => ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨a, b⟩) (lintegral_union_le ..)) fun y _ => ?_
  obtain ⟨W, p, C, z, k⟩ := h.exists_bound d y
  obtain ⟨K, q, s, c⟩ := local_compact_nhds p
  refine ⟨K, nhdsWithin_le_nhds q, ne_top_of_le_ne_top ((setLIntegral_const ..).trans_ne (ENNReal.mul_ne_top z c.measure_ne_top)) <|
    setLIntegral_mono' c.measurableSet fun x p => ?_⟩
  obtain ⟨u, a, b⟩ := k (T.τ x)⁻¹
  exact (ENNReal.tsum_le_tsum fun γ => (le _).trans (b γ x (s p))).trans a

theorem diagonal_eq (h : Tame f) : T.diagonal f = ∫ x in domain d, ∑' γ, f ((T.τ x)⁻¹ * d γ * x) := by
  have c := h.continuous; have := T.continuous
  have k {F} (m : Measurable F) : T.mass F = ∑' γ, ∫⁻ x in domain d, F ((T.τ x)⁻¹ * d γ * x) := lintegral_tsum fun _ => by fun_prop
  have s {F} (m : Measurable F) (le : ∀ x, F x ≤ ‖f x‖ₑ) : HasSum (fun γ => (∫⁻ x in domain d, F ((T.τ x)⁻¹ * d γ * x)).toReal) (T.mass F).toReal := by
    have z := k m ▸ T.mass_ne_top h le
    rw [k m, ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top z)]; exact (ENNReal.summable_toReal z).hasSum
  rw [integral_tsum (fun _ => by fun_prop) (k (F := (‖f ·‖ₑ)) (by fun_prop) ▸ T.mass_ne_top h fun _ => le_rfl)]
  exact (((s (by fun_prop) fun _ => Real.ofReal_le_enorm _).sub (s (by fun_prop) fun _ => (Real.ofReal_le_enorm _).trans_eq (enorm_neg _))).congr_fun fun γ =>
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrableOn d (by fun_prop))).tsum_eq.symm

theorem trace_eq (h : Tame f) {N : Submodule ℝ (forms d)} [FiniteDimensional ℝ N] (into : ∀ φ, h.op d φ ∈ N) {A : End ℝ N} (e : ∀ φ, (A φ).1 = h.op d (T.op φ)) :
    LinearMap.trace ℝ N A = T.diagonal f := by
  let K (x) : forms d := ⟨_, h.series_mem d x⟩
  have row (x φ) : dot d (K x) φ = (h.op d φ).1 x := by
    rw [h.op_apply d, ← integral_mul_left_eq_self _ x⁻¹, ← integral_series d ((integrable_mul h.integrable φ x).comp_mul_left x⁻¹)]
    simp [dot_apply, K, φ.2.2 _ _, tsum_mul_right, mul_assoc]
  have dual (L : Dual ℝ N) : ∃ a, dot d a = L ∘ₗ (h.op d).codRestrict N into := by
    have top := Submodule.span_eq_top_of_ne_zero (R := ℝ) (M := N) (s := .range fun x : X => LinearMap.proj (φ := fun _ => ℝ) x ∘ₗ (forms d).subtype ∘ₗ N.subtype) fun φ z => by
      exact Set.exists_range_iff.2 (not_forall.1 fun e => z (Subtype.ext (Subtype.ext (funext e))))
    exact (Submodule.span_le (p := (dot d).range.comap ((h.op d).codRestrict N into).dualMap)).2
      (Set.range_subset_iff.2 fun x => ⟨K x, LinearMap.ext (row x)⟩) (top.ge (x := L) trivial)
  have b := finBasis ℝ N
  choose a q using fun i => dual (b.coord i)
  have k (x) : K x = ∑ i, (b i).1.1 x • a i := by
    suffices dot d (K x - ∑ i, (b i).1.1 x • a i) = 0 from sub_eq_zero.1 (eq_zero_of_dot (by rw [this]; rfl))
    ext φ
    have := congr($(b.sum_repr ((h.op d).codRestrict N into φ)).1.1 x)
    simpa [q, row, sub_eq_zero, mul_comm, -Module.Basis.sum_repr] using this.symm
  have r (x) : ∑' γ, f ((T.τ x)⁻¹ * d γ * x) = ∑ i, (a i).1 x * (T.op (b i)).1 x := by simpa [mul_comm (G := ℝ)] using congr($(k (T.τ x)).1 x)
  rw [T.diagonal_eq h, funext r, integral_finsetSum _ fun i _ => integrableOn d ((a i).2.1.fun_mul (T.op _).2.1), LinearMap.trace_eq_matrix_trace ℝ b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← dot_apply, q, Matrix.diag, LinearMap.toMatrix_apply]
  exact congrArg (b.repr · i) (Subtype.ext (e _))

end Twist

structure Acts (T : H → Twist d) (N : Submodule ℝ (forms d)) : Prop where
  mem (h) : ∀ φ ∈ N, (T h).op φ ∈ N
  one : ∀ φ ∈ N, (T 1).op φ = φ
  mul (h k) : ∀ φ ∈ N, (T (h * k)).op φ = (T h).op ((T k).op φ)

def walk (q : ι → H) : End ℝ (H → ℝ) := ∑ i, .funLeft ℝ ℝ (· * q i)

namespace Acts
variable {T : H → Twist d} {N : Submodule ℝ (forms d)} (a : Acts T N) {q : ι → H} {inv : ι ≃ ι}

def rep : H →* End ℝ N where
  toFun h := (T h).op.restrict (a.mem h)
  map_one' := LinearMap.ext fun φ => Subtype.ext (a.one φ φ.2)
  map_mul' h k := LinearMap.ext fun φ => Subtype.ext (a.mul h k φ φ.2)

def char (h : H) : ℝ := LinearMap.trace ℝ N (a.rep h)

include a in
theorem eq_zero (e : ∀ i, q (inv i) * q i = 1) {φ} (p : φ ∈ N.map (∑ i, (T (q i)).op)) (z : (∑ i, (T (q i)).op) φ = 0) : φ = 0 := by
  obtain ⟨ψ, p, k⟩ := p
  refine eq_zero_of_dot (.trans ?_ (congr(dot d ψ $z).trans (map_zero _)))
  nth_rw 1 [← k]
  simp only [LinearMap.sum_apply, map_sum]
  exact Fintype.sum_equiv inv _ _ fun i => by rw [← (T (q (inv i))).dot_op, ← a.mul _ _ _ p, e, a.one _ p]

theorem exists_rank [FiniteDimensional ℝ N] (e : ∀ i, q (inv i) * q i = 1) :
    ∃ r ∈ recurrent, r 0 = finrank ℝ (N.map (∑ i, (T (q i)).op)) ∧ ∀ k, r (k + 1) = (walk q ^ (k + 1)) a.char 1 := by
  obtain ⟨B, eq⟩ : ∃ B, ∑ i, a.rep (q i) = B := ⟨_, rfl⟩
  have val (φ) : (B φ).1 = (∑ i, (T (q i)).op) φ := by simp only [← eq, LinearMap.sum_apply, Submodule.coe_sum]; rfl
  have pow (k h) : (walk q ^ k) a.char h = LinearMap.trace ℝ N (a.rep h * B ^ k) := by
    induction k generalizing h with
    | zero => rfl
    | succ k last =>
      rw [pow_succ', End.mul_apply, funext last, pow_succ']
      generalize B ^ k = C
      simp [walk, ← eq, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  refine ⟨_, trace_mem_recurrent (A := B.restrict (p := B.range) (q := B.range) fun φ _ => B.mem_range_self φ) <| (injective_iff_map_eq_zero _).2 ?_, ?_, fun k => ?_⟩
  · rintro ⟨_, φ, rfl⟩ z
    exact Subtype.ext (Subtype.ext (a.eq_zero e ⟨φ, φ.2, (val φ).symm⟩ ((val _).symm.trans congr($z.1.1))))
  · rw [show N.map (∑ i, (T (q i)).op) = B.range.map N.subtype by
      rw [← LinearMap.range_comp, ← LinearMap.range_domRestrict]; exact congrArg _ (LinearMap.ext fun φ => (val φ).symm), Submodule.finrank_map_subtype_eq]
    simp
  · beta_reduce
    rw [pow, map_one, one_mul, End.pow_restrict]
    exact LinearMap.trace_restrict_eq_of_forall_mem _ _ fun φ => by rw [pow_succ']; exact ⟨_, rfl⟩

theorem exists_traces [Datum] [(volume : Measure X).IsMulRightInvariant] {U : Wide} {e : LeafGroup → ℝ} {𝓕 : Traces.Frame U X} (t : IsTest U e)
    [FiniteDimensional ℝ (𝓕.op d (tame t)).range] (a : Acts T (𝓕.op d (tame t)).range) (h) :
    ∃ s ∈ recurrent, s 0 = a.char h ∧ ∀ k, s (k + 1) = (T h).diagonal (𝓕.lift (power U e k)) := by
  let E := 𝓕.op d (tame t)
  let A : End ℝ E.range := (𝓕.op d (tame_power t 0)).restrict fun _ => 𝓕.op_first_mem d t
  have onto : Surjective (E.rangeRestrict.domRestrict E.range) := LinearMap.injective_iff_surjective.1 <| (injective_iff_map_eq_zero _).2 fun φ z =>
    Subtype.ext (𝓕.eq_zero d t φ.2 (congrArg Subtype.val z))
  have first (φ) : 𝓕.op d (tame_power t 0) φ ∈ E.range := by
    obtain ⟨ψ, q⟩ := onto ⟨_, φ, rfl⟩
    convert 𝓕.op_first_mem d t ψ.2 using 1
    ext x; rw [𝓕.op_first d t, 𝓕.op_first d t, show 𝓕.op d _ ψ = E φ from congrArg Subtype.val q]
  have next (k φ) : 𝓕.op d (tame_power t (k + 1)) φ = _ := 𝓕.op_conv d (tame_power t k) (tame_power t 0) φ
  have pow (k φ) : ((A ^ (k + 1)) φ).1 = 𝓕.op d (tame_power t k) φ := by
    induction k generalizing φ with
    | zero => rfl
    | succ k h => rw [next, pow_succ]; exact h (A φ)
  refine ⟨_, mul_mem_recurrent (A := A) ((injective_iff_map_eq_zero _).2 fun φ z => Subtype.ext (𝓕.eq_zero d t φ.2 ?_)) (a.rep h), rfl, fun k =>
    (T h).trace_eq (𝓕.tame (tame_power t k)) (fun φ => ?_) fun φ => pow k (a.rep h φ)⟩
  · ext x
    simpa using (word U).inj (𝓕.op_level d t ⟨φ, rfl⟩ x) (fun g => by simp only [map_mul, ← mul_assoc, ← 𝓕.op_first d t]; exact congr($(z).1.1 (x * 𝓕.σ g))) 1
  · cases k with
    | zero => exact first φ
    | succ k => exact Set.mem_of_eq_of_mem ((next k φ).trans (pow k ⟨_, first φ⟩).symm) (Submodule.coe_mem _)

end Acts
end SteinbergForms.Definite.Wang.Twisted
