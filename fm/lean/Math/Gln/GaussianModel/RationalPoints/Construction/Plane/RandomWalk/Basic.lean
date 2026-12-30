import Gln.GaussianModel.RationalPoints.Construction.Plane.RefinementSystem
import Gln.GaussianModel.RationalPoints.Construction.Plane.RandomWalk.WickFormula

noncomputable section
namespace GaussianFoundations.Points.Construction.Plane
open MeasureTheory Matrix Mixture Filter Topology
open scoped Matrix.Norms.Elementwise
variable {E I J K C : Type*} [NormedAddCommGroup E] [Fintype I] [Fintype J] [Fintype K] [Preorder C] {m : Side → ℝ} {X X' : Mats I} {t : ℝ}

namespace Walk
variable (μ : Mixture (Mats I)) (L : Matrix I K ℝ) (σ τ : Side)

theorem sum_sides {M : Type*} [AddCommMonoid M] {σ τ : Side} (h : σ ≠ τ) (f : Side → M) : ∑ ρ, f ρ = f σ + f τ :=
  Fintype.sum_eq_add σ τ h fun ρ => by cases σ <;> cases τ <;> cases ρ <;> simp_all

theorem eval_le {D : Type*} {P : Mixture D} {f g : D → ℝ} (h : ∀ x ∈ P.support, f x ≤ g x) : P.eval f ≤ P.eval g := by
  simp only [eval_eq]; gcongr with x m; exact h x m

theorem eval_congr' {D : Type*} {P : Mixture D} {f g : D → ℝ} (h : ∀ x ∈ P.support, f x = g x) : P.eval f = P.eval g :=
  (eval_le fun x m => (h x m).le).antisymm (eval_le fun x m => (h x m).ge)

def push (X : Mats K) : Mats I := fun σ => L * X σ * Lᵀ

def spread (θ : Side → ℝ) (A : Matrix I I ℝ) : Mats I := (θ · • A)

def unit [DecidableEq I] : Mats I := Pi.single σ 1

def cross : ℝ := μ.eval fun g => (g σ * g τ).trace

def Symm : Prop := ∀ g ∈ μ.support, ∀ σ, (g σ).IsSymm

section
omit [Fintype I]
theorem pos_zero : (0 : Mats I).Pos := fun _ => .zero
theorem pos_one [DecidableEq I] : (1 : Mats I).Pos := fun _ => .one
theorem pos_add (p : X.Pos) (q : X'.Pos) : (X + X').Pos := fun σ => (p σ).add (q σ)
theorem pos_smul (p : X.Pos) (q : 0 ≤ t) : (t • X).Pos := fun σ => (p σ).smul q
theorem pos_spread {θ} {A : Matrix I I ℝ} (p : A.PosSemidef) (q : 0 ≤ θ) : (spread θ A).Pos := fun σ => p.smul (q σ)

theorem pos_single {A : Matrix I I ℝ} (p : A.PosSemidef) : Mats.Pos (Pi.single σ A) := fun τ => by
  rw [Pi.single_apply]; split_ifs; exacts [p, .zero]

theorem pos_unit [DecidableEq I] : (unit σ : Mats I).Pos := pos_single σ .one
theorem linear_push : IsLinearMap ℝ (push L) := ⟨fun _ _ => funext (by simp [push, Matrix.mul_add, Matrix.add_mul]), fun _ _ => funext (by simp [push])⟩
theorem linear_spread (θ) : IsLinearMap ℝ (spread (I := I) θ) := ⟨fun _ _ => funext (by simp [spread]), fun _ _ => funext fun _ => smul_comm ..⟩

theorem bilinear_outerProduct : Bilin (outerProductOnSide (I := I) σ) :=
  ⟨fun _ => ⟨by simp [outerProductOnSide, add_vecMulVec, Pi.single_add], by simp [outerProductOnSide, Pi.single_smul]⟩,
    fun _ => ⟨by simp [outerProductOnSide, vecMulVec_add, Pi.single_add], by simp [outerProductOnSide, Pi.single_smul]⟩⟩

theorem push_outerProduct (s t) : push L (outerProductOnSide σ s t) = outerProductOnSide σ (L *ᵥ s) (L *ᵥ t) := funext fun τ => by
  by_cases h : τ = σ <;> simp [push, outerProductOnSide, h, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

end

theorem pos_outerProduct_self (s : I → ℝ) : (outerProductOnSide σ s s).Pos := pos_single σ (posSemidef_vecMulVec_self_star s)
theorem pos_push {X : Mats K} (p : X.Pos) : (push L X).Pos := fun σ => (p σ).mul_mul_conjTranspose_same L

theorem isClosed_pos : IsClosed {X : Mats I | X.Pos} := by
  simpa [Set.pi, Mats.Pos] using isClosed_set_pi (i := .univ) fun (_ : Side) _ => posSemidef_is_closed (n := I) (𝕜 := ℝ)

theorem bilin_value : Bilin (value (I := I)) := by
  refine ⟨fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> simp [value, mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum]

theorem bilin_second : Bilin (second μ) := by
  refine ⟨fun _ => ⟨fun _ _ => ?_, fun _ _ => ?_⟩, fun _ => ⟨fun _ _ => ?_, fun _ _ => ?_⟩⟩ <;>
    simp only [second, bilin_value.expand, smul_eq_mul, ← eval_fun_add, ← eval_const_mul] <;> exact eval_congr' fun _ _ => by ring

theorem bilin_bracket : Bilin (bracket m μ) := by
  refine ⟨fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;>
    simp [bracket, mul_add, add_mul, add_div, mul_div_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, eval_fun_add, eval_const_mul]

theorem second_comm (X X') : second μ X X' = second μ X' X := by simp only [second, mul_comm]
theorem second_nonneg (X) : 0 ≤ second μ X X := μ.eval_nonneg fun _ => mul_self_nonneg _

theorem value_single (A) (g : Mats I) : value (Pi.single σ A) g = (g σ * A).trace :=
  (Fintype.sum_eq_single σ fun _ n => by simp [n]).trans (by simp)

theorem value_outerProduct (s t) (g : Mats I) : value (outerProductOnSide σ s t) g = t ⬝ᵥ g σ *ᵥ s := by
  rw [outerProductOnSide, value_single, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

theorem value_unit [DecidableEq I] (g : Mats I) : value (unit σ) g = (g σ).trace := by simp [unit, value_single]

theorem bracket_unit [DecidableEq I] (X) : bracket m μ (unit σ) X = (m σ)⁻¹ * μ.eval fun g => (g σ * g σ * X σ).trace := by
  rw [← eval_const_mul]; exact eval_congr' fun _ _ => (Fintype.sum_eq_single σ fun _ n => by simp [unit, n]).trans (by simp [unit, div_eq_inv_mul])

theorem bracket_unit_unit [DecidableEq I] : bracket m μ (unit σ) (unit τ) = if σ = τ then (m σ)⁻¹ * cross μ σ σ else 0 := by
  rw [bracket_unit]; split_ifs with h <;> simp [unit, h, cross]

theorem second_map (X X') : second (.map (push Lᵀ) μ) X X' = second μ (push L X) (push L X') := by
  simp [second, value, push, Matrix.mul_assoc, trace_mul_comm Lᵀ]

theorem bracket_map (X X') : bracket m (.map (push Lᵀ) μ) X X' = bracket m μ (push L X) (push L X') := by
  simp [bracket, push, Matrix.mul_assoc, trace_mul_comm Lᵀ]

theorem forall_map {D D' : Type*} {P : Mixture D} {f : D → D'} {p : D' → Prop} (h : ∀ x ∈ P.support, p (f x)) : ∀ y ∈ (Mixture.map f P).support, p y := by
  classical exact fun _ m => Finset.forall_mem_image.2 h _ (Finsupp.mapDomain_support m)

namespace Tame
variable {X X' : E → Mats I} {s t : E → I → ℝ}

@[fun_prop] protected theorem tame_dyad (p : Tame s) (q : Tame t) : Tame fun x => outerProductOnSide σ (s x) (t x) := bilin (bilinear_outerProduct σ) p q
@[fun_prop] protected theorem value (p : Tame X) (q : Tame X') : Tame fun x => value (X x) (X' x) := bilin bilin_value p q
@[fun_prop] protected theorem second (p : Tame X) (q : Tame X') : Tame fun x => second μ (X x) (X' x) := bilin (bilin_second μ) p q
@[fun_prop] protected theorem bracket (p : Tame X) (q : Tame X') : Tame fun x => bracket m μ (X x) (X' x) := bilin (bilin_bracket μ) p q

@[fun_prop] protected theorem push {L : E → Matrix J I ℝ} (p : Tame L) (q : Tame X) : Tame fun x => push (L x) (X x) :=
  pi fun σ => (p.matMul ((apply σ).comp q)).matMul p.transpose

end Tame

theorem integral_eval {D : Type*} (P : Mixture D) {f : D → (J → ℝ) → ℝ} (h : ∀ g, Tame (f g)) :
    ∫ x, P.eval (f · x) ∂std J = P.eval fun g => ∫ x, f g x ∂std J := by
  simp only [eval_eq, integral_finsetSum _ fun g _ => (h g).integrable.const_mul _, integral_const_mul]

variable {μ}

theorem Symm.bracket_eq (h : Symm μ) {J J' : Side → Type*} [∀ σ, Fintype (J σ)] [∀ σ, Fintype (J' σ)] (s : ∀ σ, J σ → I → ℝ) (t : ∀ σ, J' σ → I → ℝ)
    (p : ∀ σ, X σ = ∑ i, vecMulVec (s σ i) (s σ i)) (q : ∀ σ, X' σ = ∑ j, vecMulVec (t σ j) (t σ j)) :
    bracket m μ X X' = ∑ σ, ∑ j, ∑ i, (m σ)⁻¹ * second μ (outerProductOnSide σ (t σ j) (s σ i)) (outerProductOnSide σ (t σ j) (s σ i)) := by
  simp only [second, ← eval_const_mul, ← eval_fun_sum]
  refine eval_congr' fun g m => Finset.sum_congr rfl fun σ _ => ?_
  rw [p, q, Finset.mul_sum]
  simp only [Finset.mul_sum, Finset.sum_mul, trace_sum, div_eq_inv_mul, value_outerProduct]
  congr! 3 with j _ i
  rw [mul_assoc, mul_vecMulVec, mul_vecMulVec (g σ), vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul, smul_eq_mul, dotProduct_mulVec,
    ← mulVec_transpose, (h g m σ).eq]

variable [DecidableEq I]

theorem Symm.integral_frame (h : Symm μ) (s t s' t' : K → ℝ) :
    ∫ x, second μ (outerProductOnSide σ (frame x *ᵥ s) (frame x *ᵥ t)) (outerProductOnSide τ (frame x *ᵥ s') (frame x *ᵥ t')) ∂std (I × K) =
      (s ⬝ᵥ t) * (s' ⬝ᵥ t') * second μ (unit σ) (unit τ) + ((s ⬝ᵥ s') * (t ⬝ᵥ t') + (s ⬝ᵥ t') * (t ⬝ᵥ s')) * cross μ σ τ := by
  simp only [second, cross, ← eval_const_mul, ← eval_fun_add]
  rw [integral_eval _ (by fun_prop)]
  exact eval_congr' fun g m => by simp only [value_outerProduct, value_unit, wick, (h g m τ).eq, dotProduct_comm t s, dotProduct_comm t' s']; ring

theorem Symm.integral (h : Symm μ) : ∫ s, second μ (outerProductOnSide σ s s) (outerProductOnSide σ s s) ∂std I = second μ (unit σ) (unit σ) + 2 * cross μ σ σ := by
  rw [integral_frame_unit (Tame.continuous (by fun_prop)), h.integral_frame]; norm_num

omit [DecidableEq I] in
theorem Symm.cross_eq (h : Symm μ) : cross μ σ σ = μ.eval fun g => ∑ i, ∑ j, g σ i j ^ 2 :=
  eval_congr' fun g m => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp only [sq, (h g m σ).apply i j]

omit [DecidableEq I] in
theorem Symm.cross_nonneg (h : Symm μ) : 0 ≤ cross μ σ σ := h.cross_eq σ ▸ μ.eval_nonneg fun _ => by positivity

theorem integral_linear {ℓ : Mats I → ℝ} (h : IsLinearMap ℝ ℓ) : ∫ s, ℓ (outerProductOnSide σ s s) ∂std I = ℓ (unit σ) := by
  have e A : ℓ (Pi.single σ A) = value (Pi.single σ A) fun _ => of fun j i => ℓ (Pi.single σ (single i j 1)) := by
    induction A using Matrix.induction_on' with
    | h_zero => simp [h.map_zero, bilin_value.expand]
    | h_add _ _ p q => simp only [Pi.single_add, h.1, bilin_value.expand, p, q]
    | h_std_basis i j x => simpa [value_single, trace_mul_single, ← Pi.single_smul, mul_comm] using h.2 x (Pi.single σ (single i j 1))
  simp only [fun s => (e (vecMulVec s s)).trans (value_outerProduct σ s s _), outerProductOnSide, integral_form]
  exact ((e 1).trans (value_unit ..)).symm

end Walk

open Walk

macro "pos_mats" : tactic =>
  `(tactic| (intros; repeat' (with_reducible first
    | assumption | apply pos_add | apply pos_smul | apply pos_push | apply pos_outerProduct_self | apply pos_unit | apply pos_one | apply pos_spread)) <;> positivity)

macro "tame" : tactic => `(tactic| fun_prop (disch := pos_mats))

namespace System
variable (Y : System I C m) (c : C) {ε : ℝ}

theorem symm_law : Symm (Y.law c) := Y.law_symm c
theorem symm_base : Symm Y.base := Y.base_symm
theorem symm_err : Symm Y.err := fun g m σ => (Y.err_pos g m σ).1

theorem gaussianSecondMoment_nonneg (p : X.Pos) : 0 ≤ Y.heat c X := (second_nonneg ..).trans (Y.law_le c p)
@[simp] theorem gaussianSecondMoment_zero : Y.heat c 0 = 0 := by simpa using Y.instabilitySmul c 0 le_rfl

@[fun_prop] theorem tame_gaussianSecondMoment {X : E → Mats I} (h : Tame X) (p : ∀ x, (X x).Pos) : Tame fun x => Y.heat c (X x) :=
  h.homogeneous isClosed_pos (Y.continuous c) (fun _ q X p => ⟨pos_smul p q, Y.instabilitySmul c X q⟩) p

theorem gaussianSecondMoment_add_le (p : X.Pos) (q : X'.Pos) (pos : 0 < ε) : Y.heat c (X + X') ≤ (1 + ε) * Y.heat c X + (1 + ε⁻¹) * Y.heat c X' := by
  refine (Real.sqrt_le_iff.1 (Y.sqrt_subadditive c p q)).2.trans ?_
  conv_rhs => rw [← Real.sq_sqrt (Y.gaussianSecondMoment_nonneg c p), ← Real.sq_sqrt (Y.gaussianSecondMoment_nonneg c q)]
  linarith [two_mul_le_add_mul_sq (a := √(Y.heat c X)) (b := √(Y.heat c X')) pos]

theorem chainInstability_convex (p : X.Pos) (q : X'.Pos) (a : 0 ≤ t) (b : t ≤ 1) : Y.heat c (X + t • X') ≤ Y.heat c X + t * (Y.heat c (X + X') - Y.heat c X) := by
  have r := sub_nonneg.2 b
  have := (Real.sqrt_le_iff.1 (Y.sqrt_subadditive c (pos_smul p r) (pos_smul (pos_add p q) a))).2
  rw [Y.instabilitySmul _ _ r, Y.instabilitySmul _ _ a, Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq r, Real.sqrt_sq a,
    show (1 - t) • X + t • (X + X') = X + t • X' by module] at this
  rw [← Real.sq_sqrt (Y.gaussianSecondMoment_nonneg c p), ← Real.sq_sqrt (Y.gaussianSecondMoment_nonneg c (pos_add p q))]
  linarith [mul_nonneg (mul_nonneg a r) (sq_nonneg (√(Y.heat c X) - √(Y.heat c (X + X'))))]

def ν (X X' : Mats I) : ℝ := bracket m Y.base X X' + second Y.err X X' - second Y.base X X'

theorem bilin_ν : Bilin Y.ν := by
  refine ⟨fun _ => ⟨fun _ _ => ?_, fun _ _ => ?_⟩, fun _ => ⟨fun _ _ => ?_, fun _ _ => ?_⟩⟩ <;>
    simp only [ν, (bilin_second _).expand, (bilin_bracket _).expand, smul_eq_mul] <;> ring

@[fun_prop] theorem tame_ν {X X' : E → Mats I} (p : Tame X) (q : Tame X') : Tame fun x => Y.ν (X x) (X' x) := .bilin Y.bilin_ν p q

theorem chainInstability_add_bracket_le (p : X.Pos) (q : X'.Pos) :
    Y.heat c X + 2 * bracket m (Y.law c) X' X + bracket m (Y.law c) X' X' ≤ Y.heat c (X + X') + 2 * Y.ν X' X + Y.ν X' X' := by
  have := Y.bogomolov c p q
  simp only [ν] at this ⊢; linarith

theorem bracket_nonneg (p : X.Pos) (q : X'.Pos) : 0 ≤ bracket m (Y.law c) X X' := by
  choose _ s p using fun σ => posSemidef_iff_eq_sum_vecMulVec.1 (p σ)
  choose _ t q using fun σ => posSemidef_iff_eq_sum_vecMulVec.1 (q σ)
  rw [(Y.symm_law c).bracket_eq s t p q]
  exact Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (inv_pos.2 (Y.m_pos σ)).le (second_nonneg ..)

theorem bracket_mono {c c'} (l : c ≤ c') (p : X.Pos) (q : X'.Pos) : bracket m (Y.law c) X X' ≤ bracket m (Y.law c') X X' := by
  choose _ s p using fun σ => posSemidef_iff_eq_sum_vecMulVec.1 (p σ)
  choose _ t q using fun σ => posSemidef_iff_eq_sum_vecMulVec.1 (q σ)
  simp only [(Y.symm_law _).bracket_eq s t p q]
  gcongr with σ; exacts [(inv_pos.2 (Y.m_pos σ)).le, Y.second_mono _ l]

theorem gaussianSecondMoment_le_add (p : X.Pos) (q : X'.Pos) : Y.heat c X ≤ Y.heat c (X + X') + 2 * Y.ν X' X := by
  refine sub_nonpos.1 (ge_of_tendsto (x := 𝓝[>] 0) (f := (· * Y.ν X' X')) (((continuous_mul_const _).tendsto' 0 0 (zero_mul _)).mono_left nhdsWithin_le_nhds) ?_)
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t h
  have r := pos_smul q h.1.le
  have := Y.chainInstability_add_bracket_le c p r
  simp only [Y.bilin_ν.expand, smul_eq_mul] at this
  exact le_of_mul_le_mul_left (by linarith [Y.chainInstability_convex c p q h.1.le h.2.le, Y.bracket_nonneg c r p, Y.bracket_nonneg c r r]) h.1

def pull (L : Matrix I K ℝ) : System K C m where
  m_pos := Y.m_pos
  heat c X := Y.heat c (push L X)
  law c := .map (push Lᵀ) (Y.law c)
  base := .map (push Lᵀ) Y.base
  err := .map (push Lᵀ) Y.err
  law_symm c := forall_map fun g h σ => by simp [IsSymm, push, (Y.law_symm c g h σ).eq, Matrix.mul_assoc]
  base_symm := forall_map fun g h σ => by simp [IsSymm, push, (Y.base_symm g h σ).eq, Matrix.mul_assoc]
  err_pos := forall_map fun g h => pos_push _ (Y.err_pos g h)
  continuous c := (Y.continuous c).comp (Tame.continuous (f := push L) (by fun_prop)).continuousOn fun _ => pos_push L
  instabilitySmul c X _ p := by rw [(linear_push L).2, Y.instabilitySmul c _ p]
  sqrt_subadditive c _ _ p q := by rw [(linear_push L).1]; exact Y.sqrt_subadditive c (pos_push L p) (pos_push L q)
  instabilityMono l p := Y.instabilityMono l (pos_push L p)
  second_mono _ l := by simpa only [second_map] using Y.second_mono _ l
  law_le c _ p := by simpa only [second_map] using Y.law_le c (pos_push L p)
  base_le c _ p := by simpa only [second_map] using Y.base_le c (pos_push L p)
  bogomolov c _ _ p q := by simpa only [second_map, bracket_map, (linear_push L).1] using Y.bogomolov c (pos_push L p) (pos_push L q)
  settle c _ _ p q := (Y.settle c (pos_push L p) q).imp fun _ h => ⟨h.1, h.2.1, fun _ r => by
    simpa only [second_map, (linear_push L).map_sub] using h.2.2 _ (pos_push L r)⟩

variable (L : Matrix I K ℝ) (X X' : Mats K)

@[simp] theorem pull_chainInstability : (Y.pull L).heat c X = Y.heat c (push L X) := rfl
@[simp] theorem pull_law : second ((Y.pull L).law c) X X' = second (Y.law c) (push L X) (push L X') := second_map ..
@[simp] theorem pull_base : second (Y.pull L).base X X' = second Y.base (push L X) (push L X') := second_map ..
@[simp] theorem pull_err : second (Y.pull L).err X X' = second Y.err (push L X) (push L X') := second_map ..

end System
end GaussianFoundations.Points.Construction.Plane
