import Gln.GaussianModel.RankTwo.Descent.ClassProducts
import Gln.GaussianModel.RankTwo.Descent.Classes.Length
import Gln.GaussianModel.RankTwo.Descent.Sides.NearClasses

noncomputable section
namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology MeasureTheory Surf Points
open scoped RealInnerProductSpace
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {k : Lin} [Tensor k] [Complete k] {T : Surf k} {s : ℝ × ℝ} {z e p v θ C : ℝ}
  {U : Set Lattices.Lat} {g : Lattices.Lat → ℝ} {F R : Coeff S} {B : Shallow S} {far : F.Hom R} {x : R.Spec B.coeff}

def twisted (s : ℝ × ℝ) (z : ℝ) (η : T.SystemClass₂) : T.SystemClass₂ := η + (![z - 3 * s.1 / 2, z - 3 * s.2 / 2], 0)

theorem abs_dot_sub_le {η α : T.SystemClass₂} (z0 : 0 ≤ z) (d : α.1 0 + α.1 1 ≤ 2) (h : -p - e ≤ dot (twisted s z η) (α - (1, 0)))
    (h' : p - e ≤ dot (twisted s z (nearSum s - η)) (α - (1, 0))) :
    |(η.1 0 - 3 * s.1 / 2) * (α.1 1 - 1) + (η.1 1 - 3 * s.2 / 2) * (α.1 0 - 1) - 2 * ⟪η.2, α.2⟫ + p| ≤ e := by
  simp [twisted, dot, -Matrix.cons_sub] at h h'
  rw [abs_le]
  constructor <;> nlinarith

variable (S) in
structure Pairs (s : ℝ × ℝ) (z C : ℝ) : Prop where
  large : 3 * s.1 / 2 ≤ z ∧ 3 * s.2 / 2 ≤ z
  out (B : Shallow S) {Y : Presented B.K S} (M : Y.Fibre B.f) {X g θ U ν} : M.IsModel 1 X → IsType g → 0 < θ → M.HasSpread θ →
    M.HasDegrees B.Q (fun Λ => 1 - g Λ) (fun Λ => 1 + g Λ) (θ ^ 2) → MeasurableSet U → B.Q.IsNear s U ν →
    -((s.1 + s.2) * ∫ Λ in U, g Λ) - C * (θ ^ 2 + ∫ Λ, g Λ ^ 2) ≤ dot (twisted s z ν) (B.coeff.proj X - (1, 0))

def DegreeOneModuleWithFarModel.Bounds (W : DegreeOneModuleWithFarModel F v) (α : F.surf.SystemClass₂) : Prop := α.1 0 + α.1 1 ≤ 2 ∧ Nef α ∧ ∃ X, W.M.IsModel 1 X ∧ W.K.proj X ≼ W.far.cl α

namespace DegreeOneModuleWithFarModel.At
variable {W : DegreeOneModuleWithFarModel F v} {α : F.surf.SystemClass₂} (t : W.At far x g θ) (b : W.Bounds α) (P : Pairs S B.sides z C) (y : IsType g) (θ0 : 0 < θ)
include t b P y θ0

omit b in
theorem le_dot_of_below {η ν} (h : IsNearSet x U η ν) (b : t.Z.Below W.Y.pos ((t.deep.comp far).cl α)) : letI s := B.sides;
    -((s.1 + s.2) * ∫ Λ in U, g Λ) - C * (θ ^ 2 + ∫ Λ, g Λ ^ 2) ≤ dot (twisted s z η) (far.cl α - (1, 0)) := by
  let _ := t.tensor; let _ := t.valued
  obtain ⟨X₁, m₁, l₁⟩ := b
  have m₂ : t.M.IsModel 1 _ := Presented.IsModel.map m₁ _ t.x₂.comm t.maps.sites t.maps.source t.unit t.maps.takes
  refine (P.out (B.map t.scales) t.M m₂ y θ0 t.spread t.degrees h.measurable (h.near.map t.scales)).trans ?_
  have k : t.x₂.Takes (t.deep.cl η) ((B.toMap t.scales).cl ν) := Coeff.Spec.Takes.map (t.comm₂ ▸ h.takes.extend _)
  have f := h.takes.fst_eq h.takes_compl
  have a := (k.dot_proj_le (by
    rw [IsChange.dot_cl, IsChange.dot_cl, dot_self, dot_self, f]
    nlinarith [h.takes.length_le h.takes_compl, norm_nonneg ν.2]) m₁.rational m₁.le).trans (l₁.dot k.nef)
  rw [Coeff.Hom.cl_comp, IsChange.dot_cl] at a
  have d (i) : ((B.map t.scales).coeff.proj fun n => Fun.sys t.x₂.point (X₁ n)).1 i ≤ α.1 i := by
    refine le_trans ?_ (l₁.fst i)
    rw [proj_fst, proj_fst, Varieties.degree_cls m₁.rational, Varieties.degree_cls m₂.rational]
    exact t.x₂.isPoint.deg_le m₁.rational m₁.le i
  have d₀ := mul_le_mul_of_nonneg_left (d 1) (sub_nonneg.2 P.large.1)
  have d₁ := mul_le_mul_of_nonneg_left (d 0) (sub_nonneg.2 P.large.2)
  simp only [twisted, dot_sub_right, dot_add_left, dot_rulings_left, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine sub_le_sub (add_le_add a (add_le_add d₀ d₁)) ?_
  simp [f]

theorem le_dot {η ν} (h : IsNearSet x U η ν) : letI s := B.sides;
    -((s.1 + s.2) * ∫ Λ in U, g Λ) - C * (θ ^ 2 + ∫ Λ, g Λ ^ 2) ≤ dot (twisted s z η) (far.cl α - (1, 0)) := by
  obtain ⟨-, n, X, m, l⟩ := b
  refine Degree.le_of_small (fun ε => dot (twisted B.sides z η) (far.cl α - (1, 0)) + (2 * z + 3 * (B.sides.1 + B.sides.2) / 2) * ε) fun ε e => ?_
  obtain ⟨β, l, d, b⟩ := t.below n (W.M.below m l) ε e
  refine (t.le_dot_of_below P y θ0 h b).trans ?_
  have k := (far.ground.change.cl_le_iff.2 l).dot h.takes_compl.nef
  have ⟨⟨_, _⟩, _⟩ := And.intro B.sides_pos P.large.1
  have d₀ := mul_le_mul_of_nonneg_left (d 1) (by linarith : 0 ≤ z + 3 * B.sides.1 / 2)
  have d₁ := mul_le_mul_of_nonneg_left (d 0) (by linarith : 0 ≤ z + 3 * B.sides.2 / 2)
  generalize B.sides = s at k d₀ d₁
  simp [twisted, dot, -Matrix.cons_sub] at k ⊢
  linarith

theorem abs_le {η ν} (h : IsNearSet x U η ν) : letI s := B.sides
    |(1 / 2 - volume.real U) * (s.1 * (α.1 1 - 1) - s.2 * (α.1 0 - 1)) - 2 * ⟪η.2, far.prim α.2⟫ + (s.1 + s.2) * ∫ Λ in U, g Λ| ≤
      C * (θ ^ 2 + ∫ Λ, g Λ ^ 2) := by
  have i : ∫ Λ in Uᶜ, g Λ = -∫ Λ in U, g Λ := by
    obtain ⟨r, l⟩ := y.bdd
    rw [setIntegral_compl h.measurable (.of_bound y.measurable.aestronglyMeasurable r (.of_forall l)), y.mean, zero_sub]
  have l := t.le_dot b P y θ0 h.compl
  rw [i, mul_neg, neg_neg] at l
  convert abs_dot_sub_le (α := far.cl α) (le_trans (by positivity) P.large.1) b.1 (t.le_dot b P y θ0 h) l using 4
  · simp [h.fst, nearDegrees]; ring
  · rfl

theorem abs_inner_sub_le {η ν η₀ ν₀} (h : IsNearSet x U η ν) (h₀ : IsNearSet x ∅ η₀ ν₀) :
    |⟪η.2, far.prim α.2⟫ - (B.sides.1 + B.sides.2) / 2 * ∫ Λ in U, g Λ| ≤ C * (θ ^ 2 + ∫ Λ, g Λ ^ 2) := by
  have n : ν₀.2 = 0 := by simpa using h₀.near.inner B.sides_pos .empty h₀.near .empty
  have n : η₀.2 = 0 := by
    have := h₀.takes.sq_le h₀.takes
    simp only [dot_add_left, dot_add_right] at this
    simp only [dot_self, h₀.takes.fst_eq h₀.takes_compl, n, norm_zero] at this
    exact norm_eq_zero.1 (by nlinarith [norm_nonneg η₀.2])
  have a := t.abs_le b P y θ0 h
  have u : |1 - 2 * volume.real U| ≤ 1 := _root_.abs_le.2 ⟨by linarith [measureReal_le_one (μ := volume) (s := U)], by simp⟩
  have c := (abs_mul ..).trans_le (mul_le_mul u (t.abs_le b P y θ0 h₀) (abs_nonneg _) zero_le_one)
  simp only [n, measureReal_empty, inner_zero_left, Measure.restrict_empty, integral_zero_measure, _root_.abs_le] at a c ⊢
  constructor <;> linarith [a.1, a.2, c.1, c.2]

end DegreeOneModuleWithFarModel.At
end RankTwoForms.Descent
