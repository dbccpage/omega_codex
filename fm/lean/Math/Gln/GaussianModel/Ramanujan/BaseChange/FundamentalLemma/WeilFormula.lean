import Gln.GaussianModel.Ramanujan.BaseChange.FundamentalLemma.FirstRow
import Gln.GaussianModel.Ramanujan.BaseChange.FundamentalLemma.StepFunctions

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Lemma
open NumberField MeasureTheory GaussianFoundations.Ideles Matrix Filter Topology Metric Quadratic
variable {n : ℕ} {E ι : Type} [Fintype ι] [Field E] [NumberField E] {v : Place E} {ψ : AddChar (Loc v) ℂ} {c p : Loc v} {z w : Quad c} {r : ℝ}

scoped instance : NormedAddCommGroup (Quad c) := .induced _ _ _ (QuadraticAlgebra.linearEquivTuple c 1).injective

scoped instance : NormedSpace (Loc v) (Quad c) := .induced _ _ _ (QuadraticAlgebra.linearEquivTuple c 1)

variable (c) in
def coords : Quad c ≃ₗᵢ[Loc v] Fin 2 → Loc v := ⟨QuadraticAlgebra.linearEquivTuple c 1, fun _ => rfl⟩

theorem norm_quad_le : ‖z‖ ≤ r ↔ ‖z.re‖ ≤ r ∧ ‖z.im‖ ≤ r := (mem_closedBall_zero_iff (a := coords c z)).symm.trans mem_square

theorem norm_first_le : ‖z‖ ≤ r ↔ ‖first z‖ ≤ r ∧ ‖z.re‖ ≤ r :=
  norm_quad_le.trans ⟨fun h => ⟨norm_add_le_of h.1 h.2, h.1⟩, fun h => ⟨h.2, by simpa [first] using norm_sub_le_of h.1 h.2⟩⟩

@[fun_prop] theorem continuous_re : Continuous fun z : Quad c => z.re := (continuous_apply 0).comp (coords c).continuous

@[fun_prop] theorem continuous_im : Continuous fun z : Quad c => z.im := (continuous_apply 1).comp (coords c).continuous

theorem continuous_quad {X : Type} [TopologicalSpace X] {f : X → Quad c} (a : Continuous fun x => (f x).re) (b : Continuous fun x => (f x).im) :
    Continuous f := (coords c).comp_continuous_iff.1 (continuous_pi (Fin.forall_fin_two.2 ⟨a, b⟩))

@[fun_prop] theorem continuous_first : Continuous (first (c := c)) := continuous_re.add continuous_im

@[fun_prop] theorem continuous_pair {X : Type} [TopologicalSpace X] {f g : X → Loc v} (a : Continuous f) (b : Continuous g) :
    Continuous fun x => pair c (f x) (g x) := continuous_quad b (a.sub b)

scoped instance : IsTopologicalRing (Quad c) where continuous_mul := continuous_quad (by simp; fun_prop) (by simp; fun_prop)

scoped instance : ContinuousStar (Quad c) := ⟨continuous_quad (by simp; fun_prop) (by simp; fun_prop)⟩

scoped instance : IsUltrametricDist (Quad c) := ⟨fun x y z => by simpa using dist_triangle_max (coords c x) (coords c y) (coords c z)⟩

scoped instance : ProperSpace (Quad c) := (coords c).symm.antilipschitz.properSpace (coords c).symm.continuous (coords c).symm.surjective

scoped instance : MeasurableSpace (Quad c) := borel _

scoped instance : BorelSpace (Quad c) := ⟨rfl⟩

scoped instance : MeasureSpace (Quad c) := ⟨volume.map (coords c).symm⟩

scoped instance : (volume : Measure (Quad c)).IsAddHaarMeasure := (coords c).symm.toContinuousLinearEquiv.isAddHaarMeasure_map volume

theorem volume_quad : volume (closedBall (0 : Quad c) r) = volume (closedBall (0 : Fin 2 → Loc v) r) :=
  (Measure.map_apply (coords c).symm.continuous.measurable measurableSet_closedBall).trans (by simp)

theorem volume_quads (ne : p ≠ 0) : volume.real (closedBall (0 : ι → Quad c) ‖p‖) = (‖p‖ ^ 2) ^ Fintype.card ι := by
  rw [← volume_square ne, Measure.real, volume_pi_closedBall _ (norm_nonneg _)]; simp [volume_quad, Measure.real]

theorem volume_one : volume (closedBall (0 : ι → Quad c) 1) = 1 :=
  (ENNReal.toReal_eq_one_iff _).1 (by simpa [Measure.real] using volume_quads (ι := ι) (c := c) one_ne_zero)

theorem integral_quads (p : (Loc v)ˣ) (f : (Fin n → Quad c) → ℂ) : ∫ z, f z = ((‖p.1‖ : ℂ) ^ 2) ^ n * ∫ z, f (p.1 • z) := by
  let e := (ContinuousLinearEquiv.smulLeft (R₁ := Loc v) (M₁ := Fin n → Quad c) p).toContinuousAddEquiv
  have k (z : Fin n → Quad c) : e z = p.1 • z := rfl
  have : e ⁻¹' closedBall 0 1 = closedBall 0 ‖p.1⁻¹‖ := Set.ext fun z => by simp [k, norm_smul, ← le_inv_mul_iff₀ p.norm_pos]
  simp only [← k]
  rw [integral_equiv e volume_one f, this, volume_quads (by simp)]; simp

variable (c) in
def chi : (Loc v)ˣ →* ℂ where
  toFun x := sign c x * ‖x.1‖
  map_one' := by simp [sign_unit]
  map_mul' x y := by simp [Quadratic.sign_mul x.ne_zero y.ne_zero]; ring

theorem chi_apply (x) : chi c x = sign c x * ‖x.1‖ := rfl

@[simp] theorem chi_ne_zero (x) : chi c x ≠ 0 := ((Group.isUnit x).map _).ne_zero

theorem chi_sq (x) : chi c x ^ 2 = ‖x.1‖ ^ 2 := by rw [chi_apply, mul_pow, sign_sq, one_mul]

structure Unramified (ψ : AddChar (Loc v) ℂ) (c : Loc v) : Prop where
  dual : SelfDual ψ
  le : ‖c‖ ≤ 1
  unit : ‖1 + 4 * c‖ = 1

theorem Unramified.zero (u : Unramified ψ c) : Unramified ψ 0 := ⟨u.1, by simp, by simp⟩

variable (u : Unramified ψ c)
include u

theorem gauss_quad {a : (Loc v)ˣ} (l : 1 ≤ ‖a.1‖) : ∫ z : Quad c in closedBall 0 1, ψ (a * z.norm) = (chi c a)⁻¹ := by
  refine ((coords c).symm.toHomeomorph.measurableEmbedding.setIntegral_map ..).trans (.trans ?_ ((gauss_large u.1 u.2 u.3 l).trans ?_))
  · rw [LinearIsometryEquiv.coe_toHomeomorph, LinearIsometryEquiv.preimage_closedBall, map_zero]
    refine congrArg _ (funext fun z => congrArg (fun x => ψ (a * x)) ?_)
    change QuadraticAlgebra.norm ⟨z 0, z 1⟩ = _
    simp [QuadraticAlgebra.norm_def, form]; ring
  exact eq_inv_of_mul_eq_one_left (by simp [chi_apply, div_mul_eq_mul_div, ← mul_assoc, ← sq, sign_sq])

theorem gauss_quads {a : Fin n → (Loc v)ˣ} {r : (Loc v)ˣ} (l : ∀ j, 1 ≤ ‖(a j * r ^ 2).1‖) {w : Fin n → Quad c} (m : ‖w‖ ≤ ‖r.1‖) :
    ∫ y : Fin n → Quad c in closedBall 0 ‖r.1‖, ψ (∑ j, a j * (y j + w j).norm) = (∏ j, chi c (a j))⁻¹ := by
  have (y : Fin n → Quad c) : (closedBall (-w) ‖r.1‖).indicator (fun y => ψ (∑ j, a j * (y j + w j).norm)) (r.1 • y + -w) =
      ∏ j, (closedBall 0 1).indicator (fun z : Quad c => ψ ((a j * r ^ 2).1 * z.norm)) (y j) := by
    classical
    simp only [Set.indicator_apply, Fintype.prod_ite_zero, mem_closedBall_iff_norm, add_sub_cancel_right, norm_smul, sub_zero,
      mul_le_iff_le_one_right r.norm_pos, pi_norm_le_iff_of_nonneg zero_le_one]
    have (x : Fin n → Loc v) : ψ (∑ j, x j) = ∏ j, ψ (x j) := map_prod ψ.toMonoidHom (fun j => Multiplicative.ofAdd (x j)) .univ
    rw [this]; congr! 3; simp [QuadraticAlgebra.norm_def]; ring
  rw [IsUltrametricDist.closedBall_eq_of_mem (y := -w) (by simpa), ← integral_indicator measurableSet_closedBall, ← integral_add_right_eq_self _ (-w), integral_quads r]
  simp only [this]
  rw [integral_fintype_prod_volume_eq_prod]
  simp only [integral_indicator measurableSet_closedBall, gauss_quad u (l _)]
  simp [Finset.prod_mul_distrib, chi_sq]

theorem weil (a : Fin n → (Loc v)ˣ) {H : (Fin n → Quad c) → ℂ} (h : Step H) {ℓ : (Fin n → Quad c) → Fin n → Quad c} (cont : Continuous ℓ)
    (k : HasCompactSupport fun y : Fin n → Quad c => ∫ z, H z * ψ (∑ j, a j * (y j + ℓ z j).norm)) :
    ∫ y : Fin n → Quad c, ∫ z, H z * ψ (∑ j, a j * (y j + ℓ z j).norm) = (∫ z, H z) * (∏ j, chi c (a j))⁻¹ := by
  obtain ⟨R, b⟩ := (k.union (h.2.image cont)).isBounded.exists_norm_le
  obtain ⟨S, e⟩ := eventually_atTop.1 ((eventually_ge_atTop R).and (eventually_all.2 fun j =>
    ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (a j).norm_pos).eventually_ge_atTop 1))
  obtain ⟨r, ne, l⟩ := exists_large v S
  replace e := e _ l.le
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall 0 ‖r‖) fun y m =>
    by_contra fun z => m (mem_closedBall_zero_iff.2 ((b y (.inl (subset_closure z))).trans e.1)),
    h.integral_swap (isCompact_closedBall ..) (by have := u.1.constant.continuous; simp only [QuadraticAlgebra.norm_def]; fun_prop), ← integral_mul_const]
  refine congrArg _ (funext fun z => ?_)
  rw [integral_const_mul, mul_eq_mul_left_iff, or_iff_not_imp_right]
  exact fun m => gauss_quads u (r := .mk0 r ne) (by simpa using e.2) ((b _ (.inr ⟨z, subset_closure m, rfl⟩)).trans e.1)

end RamanujanBound.Change.Lemma
