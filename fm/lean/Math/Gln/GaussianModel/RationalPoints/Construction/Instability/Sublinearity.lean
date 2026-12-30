import Gln.GaussianModel.RationalPoints.Construction.Instability.Basic

noncomputable section
namespace GaussianFoundations.Points.Construction.SlopeInstability
open Set Filter Topology Mixture
open scoped NNReal ENNReal
variable {α D E : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [AddCommGroup E] [Module ℝ E]

theorem sqrt_le_add {A B K : ℝ} (a : 0 ≤ A) (b : 0 ≤ B) (h : ∀ s > 0, ∀ t > 0, s + t = 1 → K ≤ s⁻¹ * A + t⁻¹ * B) : √K ≤ √A + √B := by
  refine le_add_of_forall_lt fun x p y q => ?_
  have u := (Real.sqrt_nonneg A).trans_lt p
  have v := (Real.sqrt_nonneg B).trans_lt q
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  grw [h (x / (x + y)) (by positivity) (y / (x + y)) (by positivity) (by field_simp), ← Real.sq_sqrt a, ← Real.sq_sqrt b, p.le, q.le]
  exact le_of_eq (by field_simp)

theorem pieceMeanSquareSlope_add_le {C : α → Prop} {d d' : α → ℝ} {a b : α} {s t : ℝ} (p : 0 < s) (q : 0 < t) (e : s + t = 1) :
    pieceMeanSquareSlope C (fun x => d x + d' x) a b ≤ .ofReal s⁻¹ * pieceMeanSquareSlope C d a b + .ofReal t⁻¹ * pieceMeanSquareSlope C d' a b := by
  have := pieceMeanSquareSlope_convex (C := C) (d := (s⁻¹ * d ·)) (d' := (t⁻¹ * d' ·)) (a := a) (b := b) p.le q.le e
  rw [pieceMeanSquareSlope_mul (inv_pos.2 p).le, pieceMeanSquareSlope_mul (inv_pos.2 q).le, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul p.le,
    ← ENNReal.ofReal_mul q.le] at this
  simpa only [sq, mul_inv_cancel_left₀ p.ne', mul_inv_cancel_left₀ q.ne'] using this

theorem Chain.lowerSemicontinuous_chainInstability {C : α → Prop} (c : Chain C) {T : Type*} [TopologicalSpace T] [FirstCountableTopology T] {d : T → α → ℝ}
    (h : ∀ a, Continuous (d · a)) : LowerSemicontinuous fun t => c.heat (d t) :=
  lowerSemicontinuous_sum fun _ _ => lowerSemicontinuous_iff_le_liminf.2 fun t => pieceMeanSquareSlope_le_liminf fun a => (h a).tendsto t

namespace DegreeData
variable {X : Directions D E} (V : DegreeData α X) (c : Chain V.Fin) (p : Module.Dual ℝ E) (h : ℕ → E)

def centred : ℝ≥0∞ := ∑ j ∈ .range c.n, pieceMeanSquareSlope V.Fin (tilt (V.along p) (p (h j))) (c j) (c (j + 1))

def meanFrom (f : E → ℝ) : ℝ := ∑ j ∈ .range c.n, c.rank j * f (V.chern c j - h j)

@[simp] theorem centred_zero : V.centred c p 0 = c.heat (V.along p) := by simp [centred, Chain.heat]
@[simp] theorem meanFrom_zero (f) : V.meanFrom c 0 f = V.mean c f := by simp [meanFrom, mean]

theorem meanFrom_nonneg {f : E → ℝ} (k : ∀ g, 0 ≤ f g) : 0 ≤ V.meanFrom c h f := Finset.sum_nonneg fun j _ => mul_nonneg (c.rank_nonneg j) (k _)

theorem centred_chern : V.centred c p (V.chern c) = ∑ j ∈ .range c.n, pieceInstability V.Fin (V.along p) (c j) (c (j + 1)) :=
  Finset.sum_congr rfl fun j _ => (pieceInstability_eq (c.mem _) (c.mem _) (c.le_succ j) (V.mul_chern c p j)).symm

theorem centred_eq_add : V.centred c p h = V.centred c p (V.chern c) + .ofReal (V.meanFrom c h (p · ^ 2)) := by
  rw [centred_chern, meanFrom, ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (c.rank_nonneg j) (sq_nonneg _), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pieceMeanSquareSlope_eq_add (g := p (V.chern c j - h j)) (c.mem _) (c.mem _) (c.le_succ j), pieceInstability_tilt, Chain.rank]
  have := V.mul_chern c p j
  simp only [tilt, map_sub, Chain.rank] at this ⊢; linarith

@[simp] theorem finiteSecondMoment_nonneg : 0 ≤ V.heat c p := ENNReal.toReal_nonneg

theorem finiteSecondMoment_along_smul {t : ℝ} (k : 0 ≤ t) : c.heat (V.along (t • p)) = .ofReal (t ^ 2) * c.heat (V.along p) := by
  rw [Chain.heat, Chain.heat, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => pieceMeanSquareSlope_mul k

theorem finiteSecondMoment_smul {t : ℝ} (k : 0 ≤ t) : V.heat c (t • p) = t ^ 2 * V.heat c p := by simp [heat, V.finiteSecondMoment_along_smul c p k, sq_nonneg]

theorem instability_smul {t : ℝ} (k : 0 ≤ t) : V.instability c (t • p) = t ^ 2 * V.instability c p := by
  simp [instability, V.finiteSecondMoment_smul c p k, mul_pow, mean_const_mul, mul_sub]

@[simp] theorem finiteSecondMoment_along_zero : c.heat (V.along 0) = 0 := by simpa using V.finiteSecondMoment_along_smul c 0 le_rfl
@[simp] theorem finiteSecondMoment_zero : V.heat c 0 = 0 := by simp [heat]
@[simp] theorem instability_zero : V.instability c 0 = 0 := by simp [instability]

variable {V c p} {p' : Module.Dual ℝ E} (f : c.heat (V.along p) ≠ ∞) (f' : c.heat (V.along p') ≠ ∞)

section
include f

theorem ofReal_chainInstability : .ofReal (V.heat c p) = c.heat (V.along p) := ENNReal.ofReal_toReal f

theorem instability_eq : V.centred c p (V.chern c) ≠ ∞ ∧ V.instability c p = (V.centred c p (V.chern c)).toReal := by
  have e := V.centred_eq_add c p 0
  rw [centred_zero, meanFrom_zero] at e
  have := (ENNReal.add_ne_top.1 (e ▸ f)).1
  exact ⟨this, by simp [instability, heat, e, ENNReal.toReal_add this, V.mean_nonneg c fun g => sq_nonneg (p g)]⟩

theorem instability_nonneg : 0 ≤ V.instability c p := (instability_eq f).2 ▸ ENNReal.toReal_nonneg

theorem centred_eq : V.centred c p h = .ofReal (V.instability c p + V.meanFrom c h (p · ^ 2)) := by
  rw [ENNReal.ofReal_add (instability_nonneg f) (V.meanFrom_nonneg c h fun _ => sq_nonneg _), (instability_eq f).2, ENNReal.ofReal_toReal (instability_eq f).1,
    ← centred_eq_add]

theorem finite_smul {t : ℝ} (k : 0 ≤ t) : c.heat (V.along (t • p)) ≠ ∞ := by rw [V.finiteSecondMoment_along_smul c p k]; finiteness

end

theorem centred_add_le {s t : ℝ} (a : 0 < s) (b : 0 < t) (e : s + t = 1) :
    V.centred c (p + p') h ≤ .ofReal s⁻¹ * V.centred c p h + .ofReal t⁻¹ * V.centred c p' h := by
  simp only [centred, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => le_of_eq_of_le ?_ (pieceMeanSquareSlope_add_le a b e)
  congr 1; ext; simp [tilt]; ring

section
include f f'

theorem finite_add : c.heat (V.along (p + p')) ≠ ∞ := by
  have := centred_add_le (c := c) (p := p) (p' := p') 0 one_half_pos one_half_pos (add_halves 1)
  simp only [centred_zero] at this
  exact ne_top_of_le_ne_top (by finiteness) this

theorem sqrt_centred_add : √(V.instability c (p + p') + V.meanFrom c h ((p + p') · ^ 2)) ≤
    √(V.instability c p + V.meanFrom c h (p · ^ 2)) + √(V.instability c p' + V.meanFrom c h (p' · ^ 2)) := by
  have A := add_nonneg (instability_nonneg f) (V.meanFrom_nonneg c h fun g => sq_nonneg (p g))
  have B := add_nonneg (instability_nonneg f') (V.meanFrom_nonneg c h fun g => sq_nonneg (p' g))
  refine sqrt_le_add A B fun s a t b e => ?_
  have := centred_add_le (c := c) (p := p) (p' := p') h a b e
  rwa [centred_eq h f, centred_eq h f', centred_eq h (finite_add f f'), ← ENNReal.ofReal_mul' A, ← ENNReal.ofReal_mul' B,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at this

theorem sqrt_chainInstability_add_le : √(V.heat c (p + p')) ≤ √(V.heat c p) + √(V.heat c p') := by simpa [instability] using sqrt_centred_add 0 f f'

theorem sqrt_instability_add : √(V.instability c (p + p')) ≤ √(V.instability c p) + √(V.instability c p') := by
  simpa [meanFrom] using sqrt_centred_add (V.chern c) f f'

end

theorem FiniteMeanSquareSlope.mix (f : V.FiniteMeanSquareSlope c) (P) : c.heat (V.along (X.mix P)) ≠ ∞ := by
  induction P using Mixture.induction with
  | zero => simp
  | add _ _ a b => simpa using finite_add a b
  | single x t => simpa using finite_smul (f x) t.2

theorem FiniteMeanSquareSlope.of_le {c' : Chain V.Fin} (f : V.FiniteMeanSquareSlope c') (l : c ≤ c') : V.FiniteMeanSquareSlope c :=
  fun x => ne_top_of_le_ne_top (f x) (Chain.chainSecondMoment_mono (V.isDegree x) l)

theorem finiteSecondMoment_along_le_of_forall_pos {K : ℝ → ℝ} (k : Continuous K) (q : Module.Dual ℝ E)
    (l : ∀ t ∈ Ioo (0 : ℝ) 1, c.heat (V.along (p + t • q)) ≤ .ofReal (K t)) : c.heat (V.along p) ≤ .ofReal (K 0) := by
  refine le_of_forall_lt_imp_le_of_dense fun r lt => ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (ENNReal.tendsto_ofReal k.continuousWithinAt) ?_
  have := c.lowerSemicontinuous_chainInstability (d := fun t : ℝ => V.along (p + t • q)) (fun a => by simp only [along_add, along_smul]; fun_prop) 0 r (by simpa)
  filter_upwards [nhdsWithin_le_nhds this, Ioo_mem_nhdsGT one_pos] with t a b using (le_of_lt a).trans (l t b)

end DegreeData
end GaussianFoundations.Points.Construction.SlopeInstability
