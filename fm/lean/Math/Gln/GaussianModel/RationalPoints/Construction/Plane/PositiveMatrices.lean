import Gln.GaussianModel.RationalPoints.Construction.Plane.RefinementSystem
import Gln.GaussianModel.RationalPoints.Construction.Instability.Basic

noncomputable section
namespace GaussianFoundations.Points.Construction.Plane
open Matrix Zeros Zeros.Spectrum SlopeInstability Mixture Filter Topology
open scoped NNReal
variable {Z : Flow} {S : Spectrum Z} {π : S.Zero} {e : S.N} {I : Type*} [Fintype I] [DecidableEq I] {X X' : Mats I} {t : ℝ}

variable (e) in
def Side.m : Side → ℝ
  | .A => ‖e‖ ^ 2
  | .M => 1

def dual (X : Mats I) : Module.Dual ℝ (Forms e I) where
  toFun g := value X (mat · g)
  map_add' _ _ := by simp [value, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [value, Finset.mul_sum]

theorem dual_apply (X) (g : Forms e I) : dual X g = value X (mat · g) := rfl

@[simp] theorem dual_add (X X' : Mats I) : dual (e := e) (X + X') = dual X + dual X' :=
  LinearMap.ext fun _ => by simp [dual_apply, value, mul_add, Finset.sum_add_distrib]

@[simp] theorem dual_sub (X X' : Mats I) : dual (e := e) (X - X') = dual X - dual X' := LinearMap.ext fun _ => by simp [dual_apply, value, mul_sub]

@[simp] theorem dual_smul (t : ℝ) (X : Mats I) : dual (e := e) (t • X) = t • dual X := LinearMap.ext fun _ => by simp [dual_apply, value, Finset.mul_sum]

@[fun_prop] theorem continuous_dual (g : Forms e I) : Continuous fun X => dual X g := by simp only [dual_apply, value]; fun_prop

theorem isSymm_mat (g : Forms e I) : ∀ σ, (mat σ g).IsSymm
  | .A => g.1.isSymm_matrix
  | .M => IntForm.isSymm_matrix _

theorem entry_apply (σ s t) (g : Forms e I) : entry σ s t g = s ⬝ᵥ mat σ g *ᵥ t := rfl

theorem entry_comm (σ) (s t : I → ℝ) : entry (e := e) σ s t = entry σ t s := LinearMap.ext fun g => by
  rw [entry_apply, entry_apply, dotProduct_mulVec, ← mulVec_transpose, isSymm_mat, dotProduct_comm]

@[simp] theorem dual_outerProduct (σ) (s t : I → ℝ) : dual (e := e) (outerProductOnSide σ s t) = entry σ s t := LinearMap.ext fun g => by
  rw [entry_comm, entry_apply, dual_apply, value, Fintype.sum_eq_single σ (by simp +contextual [outerProductOnSide]), dotProduct_comm]
  simp [outerProductOnSide, mul_vecMulVec]

theorem Mats.eventually_pos (h : X.Pos) (p : 0 < t) : ∀ᶠ Y : Mats I in 𝓝 X, Y.Pos → (X + t • 1 - Y).Pos := by
  filter_upwards [eventually_all.2 fun σ => (Continuous.tendsto' (f := fun Y : Mats I => ∑ i, ∑ j, |X σ i j - Y σ i j|) (by fun_prop) X 0
    (by simp)).eventually_le_const p] with Y l k σ
  refine .of_dotProduct_mulVec_nonneg (((h σ).add (PosSemidef.one.smul p.le)).1.sub (k σ).1) fun x => ?_
  have b i : x i * x i ≤ x ⬝ᵥ x := Finset.single_le_sum (fun i _ => mul_self_nonneg (x i)) (Finset.mem_univ i)
  have A : 0 ≤ (∑ i, ∑ j, |X σ i j - Y σ i j|) * (x ⬝ᵥ x) + x ⬝ᵥ (X σ - Y σ) *ᵥ x := by
    generalize x ⬝ᵥ x = r at b
    simp only [dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Matrix.sub_apply]
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    have u : 0 ≤ r + x i * x j := by linarith [b i, b j, sq_nonneg (x i + x j)]
    have v : 0 ≤ r - x i * x j := by linarith [b i, b j, sq_nonneg (x i - x j)]
    obtain ⟨e, q⟩ | ⟨e, q⟩ := abs_cases (X σ i j - Y σ i j) <;> rw [e] <;> nlinarith
  have B := mul_le_mul_of_nonneg_right (l σ) (dotProduct_star_self_nonneg x)
  simp [sub_mulVec, add_mulVec, smul_mulVec] at A B ⊢; linarith

variable (e) in
def intDir : Side × (I → ℤ) → Dir e I
  | (.A, t) => .inl (realVectorEmbedding e (t ·))
  | (.M, t) => .inr t

def intDyad (x : Side × (I → ℤ)) : Mats I := outerProductOnSide x.1 (x.2 ·) (x.2 ·)

theorem ev_intDir : ∀ x, (dirs e I).ev (intDir e x) = dual (intDyad x)
  | (.A, _) => (LinearMap.ext fun g => g.1.apply_realVectorEmbedding _).trans (dual_outerProduct .A ..).symm
  | (.M, t) => (LinearMap.ext fun g => (IntForm.quad_matrix g.2.2 t).symm).trans (dual_outerProduct .M ..).symm

theorem mixed_intDir (h : N.Minimal π e) (x v) (g : Forms e I) :
    let b := ∑ σ, (mat σ g * intDyad x σ * mat σ g * intDyad v σ).trace / σ.m e
    b ≤ (dirs e I).mixed (intDir e x) (intDir e v) g g ∧ (IsReal g → (dirs e I).mixed (intDir e x) (intDir e v) g g = b) := by
  have T σ (s t : I → ℝ) : (mat σ g * vecMulVec s s * mat σ g * vecMulVec t t).trace = entry σ s t g ^ 2 := by
    rw [mul_assoc, mul_vecMulVec, mul_vecMulVec (mat σ g), vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul, dotProduct_comm _ t, ← entry_apply,
      ← entry_apply, entry_comm σ t, sq, smul_eq_mul]
  intro b
  have E : b = if x.1 = v.1 then entry x.1 (x.2 ·) (v.2 ·) g ^ 2 / x.1.m e else 0 := by
    refine (Fintype.sum_eq_single x.1 (by simp +contextual [intDyad, outerProductOnSide])).trans ?_
    split_ifs with k <;> simp [intDyad, outerProductOnSide, k, T]
  rw [E]
  obtain ⟨⟨_ | _, s⟩, _ | _, t⟩ := x, v
  · simp only [intDir, Directions.sum_mixed_inl, probeDirections_mixed, real_inner_self_eq_norm_sq]
    refine ⟨g.1.bil_sq_le_kappa _ _ h, fun r => ?_⟩
    rw [← r, Form.realPart_eq]; exact Form.norm_kappa_real _ _ h g.1.isSymm_matrix
  · simp [intDir]
  · simp [intDir]
  have : polar s t g.2 = entry .M (s ·) (t ·) g := by
    have a : (fun j => ((s + t) j : ℝ)) = (fun j => (s j : ℝ)) + fun j => (t j : ℝ) := by ext; simp
    have q (t : I → ℤ) : g.2.1 t = entry .M (t ·) (t ·) g := (IntForm.quad_matrix g.2.2 t).symm
    have := LinearMap.congr_fun (entry_comm .M (s ·) (t ·)) g
    simp only [polar_apply, q, a, mulVec_add, dotProduct_add, add_dotProduct, entry_apply] at this ⊢; linarith
  simp [intDir, this, Side.m, sq]

def HasMoments (P : Mixture (Side × (I → ℤ))) (X : Mats I) : Prop := ∀ σ i j, P.eval (intDyad · σ i j) = X σ i j

namespace HasMoments
variable {P P' : Mixture (Side × (I → ℤ))} (h : HasMoments P X)
include h

omit [Fintype I] [DecidableEq I] in
theorem eval (f : Mats I →ₗ[ℝ] ℝ) : (P.eval fun x => f (intDyad x)) = f X := by
  rw [show X = ∑ x ∈ P.support, (P x : ℝ) • intDyad x by ext; simp [← h _ _ _, eval_eq, Matrix.sum_apply]]; simp [eval_eq]

omit [Fintype I] [DecidableEq I] in
theorem eval₂ (h' : HasMoments P' X') (B : LinearMap.BilinForm ℝ (Mats I)) : (P.eval fun x => P'.eval fun v => B (intDyad x) (intDyad v)) = B X X' := by
  simp only [h'.eval]; exact h.eval (B.flip X')

theorem mix : (dirs e I).mix (.map (intDir e) P) = dual X := LinearMap.ext fun g => by
  simp only [Directions.mix_apply, eval_map, ev_intDir]; exact h.eval ⟨⟨(dual · g), by simp⟩, by simp⟩

end HasMoments

theorem Mats.Pos.exists_mixture (h : X.Pos) (p : 0 < t) : ∃ P, HasMoments P (X + t • 1) ∧ Positive (dirs e I).forms (.map (intDir e) P) := by
  have H (P : Side → Mixture (I → ℤ)) : HasMoments (.map (Side.A, ·) (P .A) + .map (Side.M, ·) (P .M)) fun σ => (P σ).moment := by
    rintro ⟨⟩ i j <;> simp [intDyad, outerProductOnSide, Mixture.moment, vecMulVec_apply]
  choose P _ k using fun σ => exists_moment ((PosDef.one.smul (half_pos p)).posSemidef_add (h σ))
  lift t to ℝ≥0 using p.le
  let B : Mixture (I → ℤ) := ∑ j, dirac (Pi.single j 1)
  refine ⟨.map (Side.A, ·) (P .A) + .map (Side.M, ·) (P .M) + (t / 2) • (.map (Side.A, ·) B + .map (Side.M, ·) B), fun σ i j => ?_, ?_⟩
  · rw [Mixture.eval_add, Mixture.eval_smul, H P, H fun _ => B]; simp [k, B, moment_basis]; ring
  rw [map_add, map_smul]
  refine .add_left (.smul ?_ (half_pos p)) _
  convert (positive_real (e := e) (I := I)).sum (positive_basis (J := I)) using 1
  · simp
  have E (j : I) : (fun i => ((Pi.single j 1 : I → ℤ) i : ℝ)) = Pi.single j 1 := by ext; simp [Pi.single_apply]
  simp [B, intDir, E]

end GaussianFoundations.Points.Construction.Plane
