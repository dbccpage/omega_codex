import Gln.GaussianModel.Ramanujan.BaseChange.Whittaker.NormsToLattices
import Gln.GaussianModel.Ramanujan.BaseChange.Whittaker.LatticeBlocks
import Gln.GaussianModel.Ramanujan.BaseChange.LocalHaarMeasure
import Mathlib.MeasureTheory.Measure.Haar.DistribChar

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Whittaker
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Cusp RamanujanBound.Lat Constant
open scoped Pointwise
variable {a b : ℕ} {E : Type} [Field E] [NumberField E] {v : Place E}
local notation "𝒪" => v.adicCompletionIntegers E

def radicalStabilizer (L : LatAt (a + b) v) : Set (Fin a × Fin b → Loc v) := {x | radical x • L = L}

theorem radicalStabilizer_std : radicalStabilizer (std 𝒪 (Loc v) (a + b)) = Set.univ.pi fun _ => Metric.closedBall 0 1 := by ext; simp [radicalStabilizer, radical_fix, mem_ball_iff]

theorem radicalStabilizer_levi (m : GL (Fin a) (Loc v) × GL (Fin b) (Loc v)) (L : LatAt (a + b) v) : radicalStabilizer (levi m • L) = m • radicalStabilizer L := by
  refine Set.ext ((MulAction.surjective m).forall.2 fun x => .trans ?_ Set.smul_mem_smul_set_iff.symm)
  simp only [radicalStabilizer, Set.mem_ofPred]
  rw [← mul_smul, ← levi_radical, mul_smul, smul_left_cancel_iff]

theorem exists_cartan {n} (g : GL (Fin n) (Loc v)) :
    ∃ k t k', k • std 𝒪 (Loc v) n = std 𝒪 _ n ∧ k' • std 𝒪 (Loc v) n = std 𝒪 _ n ∧ g = k * torus t * k' := by
  obtain ⟨k, μ, p, q⟩ := exists_adapted (std 𝒪 (Loc v) n) (g • std 𝒪 (Loc v) n)
  rw [Lat.diag, ← mul_smul] at q
  exact ⟨k, _, _, p, (mul_smul ..).trans (inv_smul_eq_iff.2 q.symm), (mul_inv_cancel_left ..).symm⟩

theorem volume_radicalStabilizer (g : GL (Fin a) (Loc v)) (g' : GL (Fin b) (Loc v)) :
    volume (radicalStabilizer (levi (g, g') • std 𝒪 (Loc v) (a + b))) = ‖g.1.det ^ b / g'.1.det ^ a‖ₑ := by
  have one : volume (radicalStabilizer (std 𝒪 (Loc v) (a + b))) = 1 := by rw [radicalStabilizer_std, volume_pi_pi]; simp [volume_ball]
  have haar := Measure.pi.isAddHaarMeasure fun _ : Fin a × Fin b => (volume : Measure (Loc v))
  let P (g : GL (Fin a) (Loc v)) (g' : GL (Fin b) (Loc v)) := volume (radicalStabilizer (levi (g, g') • std 𝒪 (Loc v) (a + b))) = ‖g.1.det ^ b / g'.1.det ^ a‖ₑ
  have mul {g g' h h'} (p : P g g') (q : P h h') : P (g * h) (g' * h') := by
    simp only [P, radicalStabilizer_levi, ← distribHaarChar_mul, one, mul_one] at p q ⊢
    rw [← Prod.mk_mul_mk, map_mul, ENNReal.coe_mul, p, q, ← enorm_mul]; simp only [Units.val_mul, Matrix.det_mul, mul_pow, mul_div_mul_comm]
  have unit {k k'} (p : k • std 𝒪 (Loc v) a = std 𝒪 _ a) (q : k' • std 𝒪 (Loc v) b = std 𝒪 _ b) : P k k' := by
    have : levi (k, k') • std 𝒪 (Loc v) (a + b) = levi (1 : GL (Fin a) (Loc v) × _) • std 𝒪 (Loc v) (a + b) :=
      smul_left_cancel (radical (0 : Fin a × Fin b → Loc v)) (ext_append fun _ _ => by rw [mem_glued, mem_glued, p, q]; simp)
    simp [P, this, one, ← ofReal_norm, norm_det, p, q]
  obtain ⟨_, t, _, p, q, rfl⟩ := exists_cartan g
  obtain ⟨_, t', _, p', q', rfl⟩ := exists_cartan g'
  refine mul (mul (unit p p') ?_) (unit q q')
  have (s : Set (Fin a × Fin b → Loc v)) : (torus t, torus t') • s = Pi.map (fun p x => ((t p.1).1 / t' p.2) • x) '' s := Set.image_congr fun x _ => by
    ext : 1; simp only [smul_eq_flat, ← map_inv, torus_val]; simp [flat, field]
  simp only [P, radicalStabilizer_levi, this, radicalStabilizer_std, Set.piMap_image_univ_pi, volume_pi_pi, Set.image_smul, volume_mul, volume_ball, mul_one]
  simp only [enorm_eq_nnnorm, ← ENNReal.ofNNReal_finsetProd, ← nnnorm_prod]
  congr 2
  simp [torus_val, Fintype.prod_prod_type, Finset.prod_pow]

theorem integral_radical (f : LatAt (a + b) v → ℂ) (g : GL (Fin a) (Loc v)) (g' : GL (Fin b) (Loc v)) (s : Finset _)
    (h : ∀ L, L ∈ s ↔ (part L = g • std 𝒪 (Loc v) a ∧ quot L = g' • std 𝒪 (Loc v) b) ∧ f L ≠ 0) :
    ∫ x : Fin a × Fin b → Loc v, f (radical x • levi (g, g') • std 𝒪 (Loc v) (a + b)) = (‖g.1.det‖ ^ b / ‖g'.1.det‖ ^ a) • ∑ L ∈ s, f L := by
  classical
  let U (L) := {x : Fin a × Fin b → Loc v | radical x • levi (g, g') • std 𝒪 (Loc v) (a + b) = L}
  have u (L) (m : L ∈ s) : MeasurableSet (U L) ∧ volume (U L) = ‖g.1.det ^ b / g'.1.det ^ a‖ₑ := by
    obtain ⟨y, e⟩ := exists_radical (m := (g, g')) ((h L).1 m).1.1 ((h L).1 m).1.2
    rw [show U L = (-y + ·) ⁻¹' radicalStabilizer (levi (g, g') • std 𝒪 (Loc v) (a + b)) by simp [U, radicalStabilizer, radical_add, radical_neg, mul_smul, inv_smul_eq_iff, e],
      measure_preimage_add, volume_radicalStabilizer, radicalStabilizer_levi, radicalStabilizer_std]
    exact ⟨measurable_const_add _ ((isClosed_set_pi fun _ _ => Metric.isClosed_closedBall).smul (g, g')).measurableSet, rfl⟩
  trans ∫ x, ∑ L ∈ s, (U L).indicator (fun _ => f L) x
  · congr! with x; simp [Set.indicator_apply, U, h]
  rw [integral_finsetSum _ fun L m => (integrableOn_const ((u L m).2.trans_ne enorm_ne_top)).integrable_indicator (u L m).1, Finset.smul_sum]
  exact Finset.sum_congr rfl fun L m => by rw [integral_indicator_const _ (u L m).1, Measure.real, (u L m).2, toReal_enorm, norm_div, norm_pow, norm_pow]

end RamanujanBound.Change.Whittaker
