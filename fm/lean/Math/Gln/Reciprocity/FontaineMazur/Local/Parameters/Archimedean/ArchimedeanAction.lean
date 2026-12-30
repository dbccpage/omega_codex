import Gln.Reciprocity.FontaineMazur.Local.Parameters.Archimedean.KernelMoments
import Gln.Reciprocity.FontaineMazur.Local.Parameters.Archimedean.FrobeniusDense
import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.RealWeilGroup
import Gln.Reciprocity.FontaineMazur.Local.TowerMembers

noncomputable section

open MeasureTheory Set Filter Topology FontaineMazurTheory.Character
open scoped ComplexConjugate Classical

namespace FontaineMazurTheory.Local.Parameters

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {Λ : DepthSpace}
  {G : Ground Λ} {T : Tower K Ω G} {ℓ : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ →+* ℂ} {w : ℕ} {τ Ψ : Gal(Ω/ℚ) → PadicAlgCl ℓ}
  {χ : K → ℂ} {bad : Finset ℕ} {𝔔 : ∀ p, PrimeAbove Ω p} {𝒮 : Set (Parameter 𝔔)} {P : Parameter 𝔔}
  {U : K → Matrix (Fin 1) (Fin 1) ℂ} {ψ : K → Circle}

namespace Arch

def complexOf (R : Rep) : Multiset (ℤ × ℝ) := R.bind fun a => a.1.angles.map (·, -a.2.im)

variable (T ψ) in
def typeValue (A : RealType) (k : K) : ℂ := if T.gal k ∈ gaussian Ω then (A.angles.map ((ψ k : ℂ) ^ ·)).sum else A.sign

variable (T ψ) in
def value (R : Rep) (x : Pt K) : ℂ := (R.map fun a => Complex.exp (-a.2 * x.u) * typeValue T ψ a.1 x.sheet).sum

theorem typeValue_induced (n : ℕ) (k : K) :
    typeValue T ψ (.induced n) k = if T.gal k ∈ gaussian Ω then (ψ k : ℂ) ^ n + (ψ k : ℂ)⁻¹ ^ n else 0 := by
  simp [typeValue, RealType.angles, RealType.sign]

theorem inv_eq_conj (z : Circle) : (z : ℂ)⁻¹ = conj (z : ℂ) := Circle.coe_inv_eq_conj z

theorem conj_typeValue (A : RealType) (k : K) : conj (typeValue T ψ A k) = typeValue T ψ A k := by
  rcases A with _ | n
  · simp [typeValue, RealType.angles, RealType.sign, apply_ite conj]
  · simp only [typeValue_induced, inv_eq_conj, apply_ite conj, map_add, map_pow, Complex.conj_conj, map_zero, add_comm]

theorem Tempered.value_eq {R : Rep} (h : Tempered R) {x : Pt K} (one : T.gal x.sheet = 1) :
    value T ψ R x = parameterTrace (complexOf R) (complexCoord ψ x) := by
  simp only [value, typeValue, one, one_mem, if_true, parameterTrace, complexOf, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map,
    ← Multiset.sum_map_mul_left, Function.comp_def, unitaryChar_complexCoord]
  congr! 4 with a ha n
  rw [mul_comm]; congr 2; apply Complex.ext <;> simp [h a ha]

variable (T σ 𝒮 ψ) in
structure IsCurveAngle : Prop where
  continuous : Continuous ψ
  map_mul : ∀ {a b}, T.gal a ∈ gaussian Ω → T.gal b ∈ gaussian Ω → ψ (a * b) = ψ a * ψ b
  map_conj : ∀ {c a}, T.gal c ∉ gaussian Ω → T.gal a ∈ gaussian Ω → ψ (c⁻¹ * a * c) = (ψ a)⁻¹
  hasClass : HasClass T σ 𝒮 (typeValue T ψ (.induced 1)) fun _ => typeClass (.induced 1)

theorem IsGaussian.exists_angle (hΨ : IsGaussian bad Ψ) (sys : IsSystem 𝒮) (hU : T.Realises σ (gaussian Ω) 1 Ψ U) :
    ∃ ψ, IsCurveAngle T σ 𝒮 ψ ∧ ∀ k, T.gal k ∈ gaussian Ω → U k 0 0 = ψ k := by
  have cont : Continuous (U · 0 0) := continuous_iff_continuousAt.2 fun k => tendsto_iff_norm_sub_tendsto_zero.2 <|
    have ⟨C, le⟩ := hU.lipschitz
    squeeze_zero (fun _ => norm_nonneg _) (le · k 0 0) (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  have mul {a b} (ha : T.gal a ∈ gaussian Ω) (hb : T.gal b ∈ gaussian Ω) : U (a * b) 0 0 = U a 0 0 * U b 0 0 := by
    simp [hU.map_mul ha hb, Matrix.mul_apply]
  have clopen := isClopen_gaussian T
  obtain ⟨ψ, cψ, eq⟩ : ∃ ψ : K → Circle, Continuous ψ ∧ ∀ k, T.gal k ∈ gaussian Ω → U k 0 0 = ψ k := by
    refine ⟨fun k => ⟨if T.gal k ∈ gaussian Ω then U k 0 0 else 1, mem_sphere_zero_iff_norm.2 ?_⟩,
      (cont.if (fun k m => (clopen.frontier_eq.le m).elim) continuous_const).subtype_mk _, fun k m => (if_pos m).symm⟩
    split_ifs with m
    · simpa using CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary (hU.unitary m))
    · exact norm_one
  have mem c a : T.gal (c⁻¹ * a * c) ∈ gaussian Ω ↔ T.gal a ∈ gaussian Ω := by
    rw [map_mul, Subgroup.Normal.mem_comm_iff inferInstance]; simp
  have map_mul {a b} (ha : T.gal a ∈ gaussian Ω) (hb : T.gal b ∈ gaussian Ω) : ψ (a * b) = ψ a * ψ b := Circle.ext <| by
    rw [Circle.coe_mul, ← eq a ha, ← eq b hb, ← mul ha hb, eq _ (by simpa using mul_mem ha hb)]
  have map_conj {c a} (out : T.gal c ∉ gaussian Ω) : T.gal a ∈ gaussian Ω → ψ (c⁻¹ * a * c) = (ψ a)⁻¹ := by
    refine mem_of_sheets T (C := {a | T.gal a ∈ gaussian Ω → ψ (c⁻¹ * a * c) = (ψ a)⁻¹}) (bad := bad ∪ T.bad)
      (isClosed_imp clopen.2 (isClosed_eq (by fun_prop) (by fun_prop))) (fun v hp good m => eq_inv_of_mul_eq_one_right (Circle.ext ?_)) a
    rw [Finset.notMem_union] at good
    have e κ := hU.trace_eq v hp good.2 κ 1
    simp only [pow_one, mul_one, Matrix.trace_fin_one, _root_.map_mul, map_inv] at e
    have e1 := e 1
    simp only [inv_one, map_one, one_mul, mul_one] at e1
    rw [Circle.coe_mul, ← eq _ m, ← eq _ ((mem ..).2 m), e, e1, div_mul_div_comm, ← _root_.map_mul,
      hΨ.norm ⟨hp, good.1, T.isFrobenius v hp⟩ m out, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp [hp.ne_zero]
  obtain ⟨P, b, real⟩ := hΨ.exists_belongs σ sys
  refine ⟨ψ, ⟨cψ, map_mul, map_conj, _, _, P, ?_, b, by rw [real, classOf_singleton]⟩, eq⟩
  convert hU.hasCharacter_ind hΨ.toIsArithmetic using 1
  ext k
  obtain ⟨c, out⟩ := T.surjective_gal.exists.1 (exists_notMem_gaussian Ω)
  have one : ψ 1 = 1 := by simpa using @map_mul 1 1 (by simp) (by simp)
  simp only [Matrix.trace_fin_one]
  rw [ind_eq_add (((gaussian Ω).index_comap_of_surjective T.surjective_gal).trans (index_gaussian Ω))
    (isTrace_of_mul (fun g m => by simp [hU.zero m]) (by simp [eq, one]) fun _ a _ b => mul a b) out, typeValue_induced]
  split_ifs with m
  · simp [eq _ m, eq _ ((mem c k).2 m), map_conj out m]
  · simp [hU.zero m, hU.zero (mt (mem c k).1 m)]

omit [IsAlgClosed Ω] in
theorem apply_one (sys : IsSystem 𝒮) (h : T.HasCharacter σ w τ χ) (b : Belongs σ 𝒮 w τ P) : χ 1 = (complexOf P.real).card := by
  obtain ⟨p, traces, eq⟩ := (b.traces.and (Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually h.eq)).exists
  obtain ⟨v, e⟩ := nonempty_of_measure_ne_zero ((T.volume_prime p.2).trans_ne
    (ENNReal.ofReal_pos.2 (Real.log_pos (mod_cast p.2.one_lt))).ne')
  have := (eq p.2 v e 0).trans ((traces 0 1 hasDegree_one).symm.trans ((sys.isBounded b.mem).trace_one p))
  simpa [Parameter.rank, Parameter.angles, complexOf] using this

namespace IsCurveAngle

variable (h : IsCurveAngle T σ 𝒮 ψ) (sys : IsComplete σ 𝒮) (hΨ : IsGaussian bad Ψ) (hT : T.CarriesInfinity)
include h sys hΨ hT

theorem type_mem (A : RealType) : (fun x => typeValue T ψ A x.sheet, fun _ => typeClass A) ∈ pairs T σ 𝒮 := by
  have congr {y F c} (m : y ∈ pairs T σ 𝒮) (a : ∀ x, y.1 x = (F : Pt K → ℂ) x) (b : ∀ u, y.2 u = (c : ℝ → Class) u) :
      (F, c) ∈ pairs T σ 𝒮 := by rwa [← funext a, ← funext b]
  have induced (n : ℕ) : (fun x => typeValue T ψ (.induced n) x.sheet, fun _ => typeClass (.induced n)) ∈ pairs T σ 𝒮 := by
    induction n using Nat.twoStepInduction with
    | zero => exact congr (hasClass_gaussian sys hΨ hT).mem (fun x => by simp [typeValue_induced, indicator_apply, one_add_one_eq_two]) fun _ => rfl
    | one => exact h.hasClass.mem
    | more n a b =>
      refine congr (sub_mem (mul_mem b h.hasClass.mem) a) (fun x => ?_) fun _ => ?_
      · have := mul_inv_cancel₀ (ψ x.sheet).coe_ne_zero
        simp only [Prod.fst_sub, Prod.fst_mul, Pi.sub_apply, Pi.mul_apply, typeValue_induced]
        split_ifs
        · linear_combination ((ψ x.sheet : ℂ) ^ n + (ψ x.sheet : ℂ)⁻¹ ^ n) * this
        · simp
      · simp [-typeClass_induced, ← typeClass_tensor, RealType.tensor, Nat.dist]
  rcases A with (_ | _) | n
  · exact congr (one_mem _) (by simp [typeValue, RealType.angles, RealType.sign]) (by simp [Prod.ext_iff])
  · exact congr (sub_mem (induced 0) (one_mem _)) (fun x => by
      by_cases m : T.gal x.sheet ∈ gaussian Ω <;> simp [typeValue, RealType.angles, RealType.sign, m]) (by simp [Prod.ext_iff])
  · exact induced n

theorem sum_mem (R : Rep) {s : ℂ → ℝ → ℂ} (cont : ∀ t, Continuous (s t)) :
    (fun x => (R.map fun a => s a.2 x.u * typeValue T ψ a.1 x.sheet).sum, fun u => (R.map fun a => s a.2 u • typeClass a.1).sum) ∈
      pairs T σ 𝒮 := by
  induction R using Multiset.induction_on with
  | empty => exact zero_mem _
  | cons a R ih =>
    have scalar : _ ∈ pairs T σ 𝒮 := Algebra.subset_adjoin ⟨s a.2, _, _, cont _, hasClass_one sys hΨ hT, rfl⟩
    convert add_mem (mul_mem scalar (h.type_mem sys hΨ hT a.1)) ih using 1
    exact Prod.ext (funext fun _ => by simp) (funext fun _ => by simp)

theorem eq_value (hχ : T.HasCharacter σ w τ χ) (b : Belongs σ 𝒮 w τ P) {x : Pt K} (mem : x ∈ T.archTotal.support) (pos : 0 < x.u) :
    χ x.sheet = value T ψ P.real x := by
  obtain ⟨c, dual⟩ := exists_hasClass sys (hχ.dual (exists_isTate Ω ℓ).choose_spec)
  refine sub_eq_zero.1 (HasTerm.eq_zero (F := fun x => χ x.sheet - value T ψ P.real x) ?_ mem pos)
  convert hasTerm_of_mem sys hΨ hT (mul_mem
    (sub_mem (HasClass.mem ⟨w, τ, P, hχ, b, rfl⟩) (h.sum_mem sys hΨ hT P.real (s := fun t u => Complex.exp (-t * u)) (by fun_prop)))
    (sub_mem dual.mem (h.sum_mem sys hΨ hT P.real (s := fun t u => conj (Complex.exp (-t * u))) (by fun_prop)))) using 1
  · ext x; simp [value, map_multiset_sum, conj_typeValue]
  · ext u; simp [classOf]

theorem isAngle : T.IsAngle ψ where
  continuous := h.continuous
  map_mul a b := h.map_mul (by simp [a]) (by simp [b])
  map_conj {j a e} c one := by simpa using h.map_conj (c := j⁻¹) (a := a) (by simpa using conjugation_notMem ⟨e, c⟩) (by simp [one])
  decay D test sub := by
    have w := isWeight_ofReal test.continuous test.hasCompactSupport sub
    have eq (n : ℕ) : ∫ u, D u * expSum (RealType.induced n).gamma u ∂Automorphy.Completion.archMeasure =
        (2 * (∫ φ, D φ.u * (ψ φ.sheet : ℂ) ^ n ∂T.complexTotal).re : ℝ) := by
      have e := (hasTerm_of_mem sys hΨ hT (h.type_mem sys hΨ hT (.induced n))).eq _ w
      simp only [term_typeClass] at e
      have cont : Continuous fun x : Pt K => (ψ x.sheet : ℂ) ^ n := (continuous_subtype_val.comp (h.continuous.comp TowerGroup.continuous_sheet)).pow n
      rw [← e, ← Complex.add_conj, ← integral_conj]
      simp only [_root_.map_mul, Complex.conj_ofReal]
      rw [Tower.complexTotal, ← integral_add (w.integrable_total cont).restrict
        (w.integrable_total (F := fun x => conj ((ψ x.sheet : ℂ) ^ n)) cont.star).restrict, ← integral_indicator T.measurableSet_complex]
      refine integral_congr_ae (eventually_of_mem Measure.support_mem_ae fun x mem => ?_)
      by_cases pos : 0 < x.u
      swap; · simp [rectangle, pos, w.eq_zero pos]
      have iff : T.gal x.sheet ∈ gaussian Ω ↔ T.gal x.sheet = 1 := ⟨hT.gal_eq_one mem pos (root_sq Ω), by simp +contextual⟩
      simp only [typeValue_induced, inv_eq_conj, iff]
      simp [indicator_apply, rectangle, pos, mul_add]
    have norm (n : ℕ) {u : ℝ} (pos : 0 < u) : ‖expSum (RealType.induced n).gamma u‖ ≤ 2 * Real.exp (-u / 2) ^ n := by
      rw [two_mul, ← Real.exp_nat_mul]
      simp only [expSum, RealType.gamma, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton, Multiset.sum_singleton]
      apply norm_add_le_of_le <;> simp [Complex.norm_exp] <;> linarith
    have lt {u : ℝ} (pos : 0 < u) : Real.exp (-u / 2) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have lim := tendsto_integral_of_dominated_convergence (f := fun u => (D u : ℂ) * 0) _
      (fun n => (w.mul (continuous_expSum (RealType.induced n).gamma)).integrable.1) (w.integrable.norm.mul_const 2)
      (fun n => Automorphy.Completion.ae_arch_pos.mono fun u pos => norm_mul_le_of_le le_rfl <|
        (norm n pos).trans (mul_le_of_le_one_right zero_le_two (pow_le_one₀ (by positivity) (lt pos).le)))
      (Automorphy.Completion.ae_arch_pos.mono fun u pos => .const_mul _ <| squeeze_zero_norm (norm · pos) <| by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (lt pos)).const_mul 2)
    simpa [eq] using ((Complex.continuous_re.tendsto _).comp lim).div_const 2

theorem hasMoments (M : T.Members σ) : T.HasMoments ψ (J := Unit)
    (ι := {y : (K → ℂ) × Rep // ∃ w τ P, T.HasCharacter σ w τ y.1 ∧ Belongs σ 𝒮 w τ P ∧ P.real = y.2})
    (·.1.1) fun _ y => complexOf y.1.2 where
  isAngle := h.isAngle sys hΨ hT
  continuous := fun ⟨_, _, _, _, hχ, _⟩ => hχ.continuous
  isTrace := fun ⟨_, _, _, _, hχ, _⟩ =>
    have ⟨n, ρ, e⟩ := hχ.isTrace.exists_rep
    ⟨n, fun k => ρ ⟨k, trivial⟩, fun {a b} _ _ => by rw [← _root_.map_mul]; exact e ⟨a * b, trivial⟩⟩
  rank_eq := fun _ ⟨_, _, _, _, hχ, b, e⟩ => (apply_one sys.toIsSystem hχ b).trans (by simp only [e])
  faithful {k} one _ same := by
    have each m := (sys.exists_belongs (M.arithmetic m).induce).elim fun P b =>
      show ind ((M.H m).comap T.gal) (fun k => (M.U m k).trace) k = ind ((M.H m).comap T.gal) (fun k => (M.U m k).trace) 1 from
        same ⟨(_, P.real), _, _, P, (M.realises m).hasCharacter_ind (M.arithmetic m), b, rfl⟩
    have : (T.rep k).trace = (T.rep 1).trace := by simp only [M.trace_rep, each]
    exact T.faithful one (((T.lieDist_eq_zero 1 k).1 (by simp [T.lieDist_eq, this, two_mul])).symm.trans (map_one _))
  moment D _ _ n a b := by
    rw [Fintype.expect_const]
    refine integral_congr_ae ((ae_restrict_iff' T.measurableSet_complex).2 (eventually_of_mem Measure.support_mem_ae fun x mem m => ?_))
    beta_reduce
    congr 3
    ext ⟨⟨χ, R⟩, w, τ, P, hχ, b, e⟩
    exact (h.eq_value sys hΨ hT hχ b mem m.1).trans (((sys.tempered hΨ hχ.isArithmetic.choose_spec b).value_eq m.2).trans (by simp only [e]))

end IsCurveAngle

end Arch

open Arch

theorem IsComplete.ae_exists_chart (sys : IsComplete σ 𝒮) (hT : T.CarriesInfinity) (M : T.Members σ) (hΨ : IsGaussian bad Ψ)
    (hU : T.Realises σ (gaussian Ω) 1 Ψ U) : ∀ᵐ v, 0 < T.archMass v → T.IsRealPlace v ∧ ∃ h, T.IsComplexChart v (U · 0 0) h ∧
      ∀ {w τ χ P}, T.HasCharacter σ w τ χ → Belongs σ 𝒮 w τ P → (∀ z, χ (h z).sheet = parameterTrace (complexOf P.real) z) ∧
        ((∀ a ∈ P.real, a.2 = 0) → ∀ φ ∈ localSet (T.kernel v), T.gal φ.sheet ≠ 1 → χ φ.sheet = (P.real.map (·.1.sign)).sum) := by
  obtain ⟨ψ, angle, eq⟩ := hΨ.exists_angle sys.toIsSystem hU
  filter_upwards [(angle.hasMoments sys hΨ hT M).ae_exists_chart hT, hT.ae_isRealPlace, T.ae_mem_support] with v chart real support pos
  obtain ⟨h, -, chart, traces⟩ := chart pos
  have mem z := (chart.mem_range (h z)).1 ⟨z, rfl⟩
  refine ⟨real pos, h, { chart with character z := (eq _ (by simp [mem z])).trans (chart.character z) }, fun {w τ χ P} hχ b =>
    ⟨traces ⟨(χ, P.real), w, τ, P, hχ, b, rfl⟩, fun zero φ hφ ne => ?_⟩⟩
  obtain ⟨j, -, -, c, two⟩ := (real pos).exists_conj
  have out : T.gal φ.sheet ∉ gaussian Ω := (two φ hφ).resolve_left ne ▸ conjugation_notMem c
  obtain ⟨n, ρ, e⟩ := hχ.isTrace.exists_rep
  have cont : Continuous fun z => φ * h z := continuous_const.mul chart.continuous
  have left : Groups.IsCoefficient fun z => χ (φ * h z).sheet := .of_sum (hχ.continuous.comp (TowerGroup.continuous_sheet.comp cont))
    (fun (i : Fin n × Fin n) z => ρ ⟨(φ * h z).sheet, trivial⟩ i.1 i.2) (fun i z => ρ ⟨(h z).sheet, trivial⟩ i.2 i.1) fun z z' => by
      rw [map_mul, ← mul_assoc, Fintype.sum_prod_type]
      exact (e (⟨(φ * h z).sheet, trivial⟩ * ⟨(h z').sheet, trivial⟩)).trans (congrArg Matrix.trace (map_mul ρ _ _))
  have right (t : ℂ) : Groups.IsCoefficient fun _ => t := .of_sum continuous_const (fun (_ : Unit) _ => t) 1 (by simp)
  obtain ⟨x, hx, u, one⟩ := (real pos).exists_u_eq (1 - φ.u)
  obtain ⟨z, rfl⟩ := (chart.mem_range x).2 ⟨hx, one⟩
  refine Eq.trans (by simp) (congrFun (left.eq (right _) (z := z) ?_) 1)
  filter_upwards [((TowerGroup.continuous_u.comp cont).tendsto z).eventually_const_lt (u := 0) (by simp [u])] with y high
  rw [angle.eq_value sys hΨ hT hχ b (support (T.prime_eq_zero pos) _ ((T.isLocalKernel v).group.mul_mem hφ (mem y).1) high) high]
  exact congrArg _ (Multiset.map_congr rfl fun a m => by simp [zero a m, typeValue, mem y, out])

end FontaineMazurTheory.Local.Parameters
