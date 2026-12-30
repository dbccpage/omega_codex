import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.AnalyticSteps
import Gln.Results.Clauses.AutomorphicForms.NewformSatoTate.EquidistributedClasses
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.BurnsideBlocks
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.HaarMean

set_option autoImplicit false

noncomputable section

open NumberField MeasureTheory Filter Topology Matrix
open FontaineMazurTheory.SatoTate (IsEquidistributed)
open GeneralLinearForms.MainStatements₂ (PrimeSum Equidistributed fixedDim Simple ComplexUnitaryGroup₂)
open scoped ComplexOrder MatrixOrder

namespace MainClauses.ArithmeticGeometry.Joint
open SatoTateMaximalCompact Law

variable {K Γ m : Type} [Field K] [NumberField K] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [Fintype m] [DecidableEq m] {d : ℕ}

theorem mainTerm_add (T T' : Multiset ℝ) (x) : primeNumberMainTerm (T + T') x = primeNumberMainTerm T x + primeNumberMainTerm T' x := by simp [primeNumberMainTerm]

theorem mainTerm_zero {T : Multiset ℝ} (h : ∀ u ∈ T, u = 0) : primeNumberMainTerm T = fun x : ℝ => (T.count 0 : ℂ) * x := by
  funext x
  rw [Multiset.eq_replicate_of_mem h]
  simp [primeNumberMainTerm, GeneralLinearForms.MainStatements₂.expImaginaryMul₂]

theorem primeSum_sum {ι : Type} (s : Finset ι) {a : ι → RamanujanSelberg.Pl K → ℂ} {T : ι → Multiset ℝ} (h : ∀ i, PrimeSum (a i) (primeNumberMainTerm (T i))) :
    PrimeSum (fun v => ∑ i ∈ s, a i v) (primeNumberMainTerm (∑ i ∈ s, T i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [PrimeSum, primeNumberMainTerm] using Asymptotics.isBigO_zero _ _
  | insert i s n ih => simpa only [Finset.sum_insert n, one_mul, ← mainTerm_add] using Three.primeSum_linear (h i) ih 1

def hom (r : Γ →ₜ* ComplexUnitaryGroup₂ d) : Γ →* Matrix (Fin d) (Fin d) ℂ := (Submonoid.subtype _).comp r.toMonoidHom
omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
theorem hom_cont (r : Γ →ₜ* ComplexUnitaryGroup₂ d) : Continuous (hom r) := continuous_subtype_val.comp r.continuous
omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] in
theorem character_conj (T : Γ →* Matrix m m ℂ) (x y : Γ) : (T (x * y * x⁻¹)).trace = (T y).trace := by
  rw [map_mul, trace_mul_comm, ← map_mul, inv_mul_cancel_left]

theorem exists_unitary (T : Γ →* Matrix (Fin d) (Fin d) ℂ) (hT : Continuous T) : ∃ r : Γ →ₜ* ComplexUnitaryGroup₂ d, (∀ x, (r x).val.trace = (T x).trace) ∧
    (0 < d → Submodule.span ℂ (Set.range T) = ⊤ → Simple fun x => (r x).val) := by
  obtain ⟨q, pos, fix⟩ := Compact.exists_form T hT
  obtain ⟨_, ⟨g, rfl⟩, rfl⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 (isStrictlyPositive_iff_posDef.2 pos)
  have mem (x) : g.val * T x * g⁻¹.val ∈ unitaryGroup (Fin d) ℂ := by
    have e : star (T x) * (star g.val * g.val) * T x = star g.val * g.val := fix x
    rw [mem_unitaryGroup_iff', star_mul, star_mul]
    calc _ = star g⁻¹.val * (star (T x) * (star g.val * g.val) * T x) * g⁻¹.val := by simp only [mul_assoc]
      _ = star (g.val * g⁻¹.val) * (g.val * g⁻¹.val) := by rw [e, star_mul]; simp only [mul_assoc]
      _ = 1 := by rw [Units.mul_inv, star_one, one_mul]
  refine ⟨⟨⟨⟨fun x => ⟨_, mem x⟩, Subtype.ext ?_⟩, fun x y => Subtype.ext ?_⟩, ((continuous_const.mul hT).mul continuous_const).subtype_mk _⟩, fun x => ?_,
    fun pos full => ⟨pos, fun V st => ?_⟩⟩
  · show g.val * T 1 * g⁻¹.val = 1
    rw [map_one, mul_one, Units.mul_inv]
  · show g.val * T (x * y) * g⁻¹.val = g.val * T x * g⁻¹.val * (g.val * T y * g⁻¹.val)
    simp only [map_mul, mul_assoc, Units.inv_mul_cancel_left]
  · show (g.val * T x * g⁻¹.val).trace = _
    rw [trace_mul_comm, Units.inv_mul_cancel_left]
  · have all (X : Matrix (Fin d) (Fin d) ℂ) : ∀ y ∈ V, (g.val * X * g⁻¹.val) *ᵥ y ∈ V := fun y hy => by
      have hX : X ∈ Submodule.span ℂ (Set.range T) := full ▸ Submodule.mem_top
      induction hX using Submodule.span_induction with
      | mem _ h => obtain ⟨x, rfl⟩ := h; exact st x y hy
      | zero => simp
      | add a b _ _ p q => rw [mul_add, add_mul, add_mulVec]; exact V.add_mem p q
      | smul c a _ p => rw [mul_smul_comm, smul_mul_assoc, smul_mulVec]; exact V.smul_mem c p
    refine or_iff_not_imp_left.2 fun ne => eq_top_iff.2 fun w _ => ?_
    obtain ⟨y, hy, y0⟩ := V.ne_bot_iff.1 ne
    obtain ⟨i, hi⟩ := Function.ne_iff.1 y0
    have hi' : y i ≠ 0 := hi
    have := all (g⁻¹.val * vecMulVec w (Pi.single i (y i)⁻¹) * g.val) y hy
    simp only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one] at this
    rwa [vecMulVec_mulVec, single_dotProduct, inv_mul_cancel₀ hi', MulOpposite.op_one, one_smul] at this

theorem weyl [MeasurableSpace Γ] [BorelSpace Γ] (μ : Measure Γ) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] {M : (Γ → ℂ) → ℂ → Prop} (hM : WeylCriterionMean.IsMean M)
    (j : Γ →* Matrix m m ℂ) (hj : Continuous j) (inj : Function.Injective j)
    (h : ∀ (a b : ℕ) (ι : Type) [Fintype ι] (d : ι → ℕ) (r : ∀ i, Γ →ₜ* ComplexUnitaryGroup₂ (d i)), (∀ i, Simple fun x => (r i x).val) →
      (∀ x, ∑ i, (r i x).val.trace = (j x).trace ^ a * (j x⁻¹).trace ^ b) → ∀ i, (∃ x, (r i x).val.trace ≠ 1) → M (fun x => (r i x).val.trace) 0)
    (f : Γ → ℂ) (hf : Continuous f) (cl : ∀ g k, f (g * k * g⁻¹) = f k) : M f (∫ k, f k ∂μ) := by
  have hu : Continuous j.toHomUnits := Units.continuous_iff.2 ⟨hj, hj.comp continuous_inv⟩
  refine WeylCriterionMean.criterion μ zariskiClosureProperties_holds st_tens (st_compact zariskiClosureProperties_holds) hM j.toHomUnits hu (fun x y e => inj (congrArg Units.val e)) (fun a b => ?_) f hf cl
  let S : Γ →* Matrix _ _ ℂ := ⟨⟨fun k => tens a b (j.toHomUnits k), by rw [map_one, st_tens.one]⟩, fun k k' => (congrArg _ (map_mul j.toHomUnits k k')).trans (st_tens.mul a b _ _)⟩
  have hS : Continuous S := continuous_matrix fun u v => (zariskiClosureProperties_holds.continuous _ (st_tens.mem a b u v)).comp hu
  obtain ⟨ι, _, d, Q, J, hB⟩ := st_blocks Γ _ S (Compact.isSemisimple S hS)
  have c1 : ∀ i k, J i * (Q i * S k * J i) = S k * J i := fun i k => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hB.comm i _ ⟨k, rfl⟩, Matrix.mul_assoc, Matrix.mul_assoc, hB.same, Matrix.mul_one]
  let T : ∀ i, Γ →* Matrix (Fin (d i + 1)) (Fin (d i + 1)) ℂ := fun i =>
    { toFun := fun k => Q i * S k * J i
      map_one' := by rw [map_one, Matrix.mul_one, hB.same]
      map_mul' := fun k k' => by
        rw [Matrix.mul_assoc (Q i * S k) (J i), c1, map_mul]
        simp only [Matrix.mul_assoc] }
  choose r tr simple using fun i => exists_unitary (T i) ((continuous_const.matrix_mul hS).matrix_mul continuous_const)
  have := h a b ι _ r (fun i => simple i (Nat.succ_pos _) (by rw [← hB.full i, ← Set.range_comp]; rfl)) fun x => by
    refine .trans ?_ (st_tens.trace a b (j.toHomUnits x))
    have (i : ι) : (r i x).val.trace = (J i * Q i * S x).trace := (tr i x).trans ((trace_mul_comm _ _).trans (by rw [Matrix.mul_assoc]))
    simp only [this]
    rw [← trace_sum, ← Finset.sum_mul, hB.total, one_mul]
    rfl
  simp only [tr] at this
  exact ⟨ι, inferInstance, d, Q, J, hB, this⟩

structure Input (g : RamanujanSelberg.Pl K → Γ) (N : (Γ →ₜ* ComplexUnitaryGroup₂ 1) → ℝ → Prop) : Prop where
  sum (d : ℕ) (r : Γ →ₜ* ComplexUnitaryGroup₂ d) : ∃ T, PrimeSum (fun v => (r (g v)).val.trace) (primeNumberMainTerm T) ∧
    ((Simple fun x => (r x).val) → ∀ u ∈ T, ∃ χ, N χ (-u) ∧ ∀ x, (r x).val.trace = (χ x).val.trace)
  one (χ : Γ →ₜ* ComplexUnitaryGroup₂ 1) : N χ 0 → ∀ x, (χ x).val.trace = 1
  power (χ : Γ →ₜ* ComplexUnitaryGroup₂ 1) (t : ℝ) : N χ t → PrimeSum (fun v => (χ (g v)).val.trace) (primeNumberMainTerm {-t})

variable {g : RamanujanSelberg.Pl K → Γ} {N : (Γ →ₜ* ComplexUnitaryGroup₂ 1) → ℝ → Prop} (M : Means K) (I : Input g N) (j : Γ →* Matrix m m ℂ) (hj : Continuous j) (inj : Function.Injective j)
include M I

omit [IsTopologicalGroup Γ] [CompactSpace Γ] M in
theorem Input.notMem {r : Γ →ₜ* ComplexUnitaryGroup₂ d} {T : Multiset ℝ} (h : ∀ u ∈ T, ∃ χ, N χ (-u) ∧ ∀ x, (r x).val.trace = (χ x).val.trace) (ne : ∃ x, (r x).val.trace ≠ 1) :
    T.count 0 = 0 := Multiset.count_eq_zero.2 fun z => by
  obtain ⟨χ, n, e⟩ := h 0 z
  obtain ⟨x, hx⟩ := ne
  exact hx ((e x).trans (I.one χ (neg_zero (G := ℝ) ▸ n) x))

omit [Group Γ] [IsTopologicalGroup Γ] I in
theorem natural_iff {f : Γ → ℂ} (hf : Continuous f) (c : ℂ) : HasWeightedMean (fun v => f (g v)) c ↔ FontaineMazurTheory.SatoTate.HasNaturalMean (fun v => f (g v)) c := by
  obtain ⟨C, hC⟩ := (isCompact_range hf.norm).bddAbove
  exact M.natural _ _ ⟨C, fun v => hC ⟨_, rfl⟩⟩

omit [IsTopologicalGroup Γ] in
theorem untwisted_of_law (h : IsEquidistributed g) (χ t) (n : N χ t) : t = 0 := by
  obtain ⟨μ, -, -, h⟩ := h
  have c := (hom_cont χ).matrix_trace
  exact neg_eq_zero.1 (M.zero _ _ _ (I.power χ t n) ((natural_iff M c _).2 (h _ c (character_conj (hom χ)))) _ (Multiset.mem_singleton_self _))

include hj inj

theorem logarithmic [MeasurableSpace Γ] [BorelSpace Γ] (μ : Measure Γ) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] (f : Γ → ℂ) (hf : Continuous f)
    (cl : ∀ x y, f (x * y * x⁻¹) = f y) : HasLogarithmicMean (fun v => f (g v)) (∫ x, f x ∂μ) :=
  weyl μ (M.isMean Γ g).2 j hj inj (fun _ _ _ _ _ r s _ i ne => by
    obtain ⟨T, p, h⟩ := I.sum _ (r i)
    simpa only [I.notMem (h (s i)) ne, Nat.cast_zero] using M.logarithmic _ _ p) f hf cl

theorem count_eq (r : Γ →* Matrix (Fin d) (Fin d) ℂ) (hr : Continuous r) {T} (p : PrimeSum (fun v => (r (g v)).trace) (primeNumberMainTerm T)) : T.count 0 = fixedDim r := by
  let _ := borel Γ
  have : BorelSpace Γ := ⟨rfl⟩
  obtain ⟨μ, _, _⟩ := Indep.exists_haar Γ
  have := logarithmic M I j hj inj μ _ hr.matrix_trace (character_conj r)
  rw [Forms.integral_trace μ r hr] at this
  exact Nat.cast_injective (R := ℂ) (tendsto_nhds_unique (M.logarithmic _ _ p) this)

variable (h : (∀ χ t, N χ t → t = 0) ∨ ∀ a b : ℕ, ∃ c : ℂ, PrimeSum (fun v => (j (g v)).trace ^ a * (j (g v)⁻¹).trace ^ b) fun x => c * x)
include h

theorem weighted [MeasurableSpace Γ] [BorelSpace Γ] (μ : Measure Γ) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] (f : Γ → ℂ) (hf : Continuous f)
    (cl : ∀ x y, f (x * y * x⁻¹) = f y) : HasWeightedMean (fun v => f (g v)) (∫ x, f x ∂μ) := by
  refine weyl μ (M.isMean Γ g).1 j hj inj (fun a b ι _ d r s e i ne => ?_) f hf cl
  choose T p q using fun i => I.sum _ (r i)
  have z : ∀ u ∈ T i, u = 0 := fun u hu => by
    rcases h with h | h
    · obtain ⟨χ, n, -⟩ := q i (s i) u hu
      exact neg_eq_zero.1 (h χ _ n)
    · obtain ⟨c, hc⟩ := h a b
      have := primeSum_sum Finset.univ p
      simp only [e] at this
      exact M.zero _ _ c this (M.weighted _ c hc) u (Multiset.mem_sum.2 ⟨i, Finset.mem_univ i, hu⟩)
  have := p i
  rw [mainTerm_zero z, I.notMem (q i (s i)) ne, Nat.cast_zero] at this
  exact M.weighted _ 0 this

theorem error (R : Γ →* Matrix (Fin d) (Fin d) ℂ) (hR : Continuous R) : PrimeSum (fun v => (R (g v)).trace) fun x => (fixedDim R : ℕ) * x := by
  let _ := borel Γ
  have : BorelSpace Γ := ⟨rfl⟩
  obtain ⟨μ, _, _⟩ := Indep.exists_haar Γ
  obtain ⟨s, tr, -⟩ := exists_unitary R hR
  obtain ⟨T, p, -⟩ := I.sum d s
  simp only [tr] at p
  have c := count_eq M I j hj inj R hR p
  have w := weighted M I j hj inj h μ (fun x => (R x).trace) hR.matrix_trace (character_conj R)
  rwa [mainTerm_zero (M.zero _ _ _ p w), c] at p

theorem equidistributed : Equidistributed g := by
  refine ⟨fun μ _ _ f hf cl => ?_, fun d r => error M I j hj inj h ((Units.coeHom _).comp r.toMonoidHom) (Units.continuous_val.comp r.continuous)⟩
  exact (Forms.hasMean_iff (a := fun v => f (g v))).2 ((natural_iff M hf _).1 (weighted M I j hj inj h μ f hf cl))

end MainClauses.ArithmeticGeometry.Joint
