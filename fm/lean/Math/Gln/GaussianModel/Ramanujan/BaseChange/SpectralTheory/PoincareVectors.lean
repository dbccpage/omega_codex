import Gln.GaussianModel.Ramanujan.BaseChange.SpectralTheory.CompactConvolution
import Gln.GaussianModel.Ramanujan.BaseChange.PoincareSeries.WhittakerRepresentation

noncomputable section
namespace RamanujanBound.Change.Spectral
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Cusp.Bounded Automorphic.Tate Filter Topology
open _root_.MeasureTheory.Measure (haar)
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace BoundedContinuousFunction Pointwise
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {f f' φ : GA n E → ℂ} {κ : GA n E → ℝ} {g : GA n E} {w : L2 n E} {a : E}

def vec (a : E) (f : GA n E → ℂ) : L2 n E := ∫ y, adeleClassCharacter a (simple y) • theta (fun g => f ((upper y)⁻¹ * g)) ∂cell E (Above n)

theorem poincare_mul (χ : ℝ → ℂ) (g) : poincare a (fun g => χ (detPos g) * f g) g = χ (detPos g) * poincare a f g := by
  simp only [poincare, series, seed, detPos_mul, detPos_upper, detPos_global, zero_add, mul_assoc, integral_const_mul, tsum_mul_left]

theorem whittaker_mul (χ : ℝ → ℂ) : whittaker a (fun g => χ (detPos g) * φ g) g = χ (detPos g) * whittaker a φ g := by
  simp only [whittaker, detPos_mul, detPos_upper, zero_add, mul_assoc, integral_const_mul]

theorem whittaker_right (x) : whittaker a (fun g => φ (g * x)) g = whittaker a φ (g * x) := by simp only [whittaker, mul_assoc]

theorem integrable_whittaker (c : Continuous φ) : Integrable (fun y => φ (upper y * g) * adeleClassCharacter a (-simple y)) (cell E (Above n)) :=
  integrable_cell ((c.comp (continuous_upper.mul_const g)).mul (continuous_additiveCharacter₆.comp continuous_simple.neg))

namespace Nice
variable (k : Nice f)
include k

theorem continuous_left : Continuous fun x => theta fun g => f (x * g) := by
  simpa only [mul_one] using k.continuous_theta.comp' (continuous_id'.prodMk (continuous_const (y := 1)))

theorem continuous_integrand :
    Continuous fun p : GA n E × (Above n → Adele E) => adeleClassCharacter a (simple p.2) • theta fun g => f (p.1 * ((upper p.2)⁻¹ * g)) := by
  simp only [← mul_assoc]
  exact (continuous_additiveCharacter₆.comp' continuous_simple.snd').smul (k.continuous_left.comp' (f := fun p : _ × _ => p.1 * (upper p.2)⁻¹) (by fun_prop))

theorem integrable_vec : Integrable (fun y => adeleClassCharacter a (simple y) • theta fun g => f ((upper y)⁻¹ * g)) (cell E (Above n)) :=
  integrable_cell (by simpa only [one_mul] using (k.continuous_integrand (a := a)).comp' (.prodMk_right 1))

theorem continuous_vec : Continuous fun x => vec a fun g => f (x * g) := by
  obtain ⟨C, c, l⟩ := Series.exists_tile_subset n E
  unfold vec
  rw [← Measure.restrict_eq_self_of_ae_mem (μ := cell E (Above n)) (s := C) (by rw [cell_eq]; exact (ae_restrict_mem Series.measurable_tile).mono l)]
  exact continuous_parametric_integral_of_continuous k.continuous_integrand c

theorem vec_add (k' : Nice f') : vec a (fun g => f g + f' g) = vec a f + vec a f' := by
  simp only [vec, (k.left _).theta_add (k'.left _), smul_add, integral_add k.integrable_vec k'.integrable_vec]

theorem inner_vec (r : Rep w φ) : ⟪vec a f, w⟫_ℂ = ∫ y, (∫ h, conj (f h) * φ (upper y * h) ∂haar) * adeleClassCharacter a (-simple y) ∂cell E (Above n) := by
  rw [← inner_conj_symm, vec, ← integral_inner k.integrable_vec, ← integral_conj]
  refine integral_congr_ae (.of_forall fun y => ?_)
  beta_reduce
  rw [inner_conj_symm, inner_smul_left, (k.left _).inner r, ← integral_mul_left_eq_self _ (upper y), AddChar.map_neg_eq_inv, Complex.inv_eq_conj (norm_additiveCharacter₄ _), mul_comm]
  simp only [inv_mul_cancel_left]

theorem inner_whittaker (r : Rep w φ) (c : Continuous φ) : ⟪vec a f, w⟫_ℂ = ∫ h, conj (f h) * whittaker a φ h ∂haar := by
  simp only [k.inner_vec r, ← integral_mul_const, mul_assoc]
  exact mean_conv (fun _ => integrable_cell) k.conjugate (F := fun y h => φ (upper y * h) * adeleClassCharacter a (-simple y)) (by fun_prop)

theorem rep_vec : Rep (vec a f) (poincare a f) := by
  have s := isSeed_seed k.1 k.2 a
  obtain ⟨w, r⟩ := exists_rep (s.series_memLp 2) s.series_global
  rwa [show vec a f = w from ext_continuous fun x φ p c left => ?_]
  rw [k.inner_whittaker p c, p.inner r, ← poincare, integral_poincare k.1 k.2 c left]; simp only [mul_comm]

theorem right_vec (x) : right x (vec a f) = vec a fun g => f (g * x) :=
  ((k.rep_vec.right x).congr fun g => by simp only [poincare, series, seed, mul_assoc]).ext (k.right x).rep_vec

theorem weight_vec (χ) : weight χ (vec a f) = vec a fun g => χ (detPos g) * f g :=
  (k.rep_vec.weight χ).ext ((k.mul (by fun_prop)).rep_vec.congr (poincare_mul (χ ·)))

theorem smul_vec (c : ℂ) : c • vec a f = vec a fun g => c * f g := (k.rep_vec.smul c).ext ((k.mul continuous_const).rep_vec.congr (poincare_mul fun _ => c))

theorem vec_upper (y) : vec a (fun g => f (upper y * g)) = adeleClassCharacter a (simple y) • vec a f := by
  have this (g) : seed a (fun g => f (upper y * g)) g = adeleClassCharacter a (simple y) * seed a f g := by
    rw [seed, seed, ← integral_const_mul, eq_comm, ← integral_unipotentMul_left y]
    simp only [upper_unipotentMul, simple_unipotentMul, mul_left_comm (adeleClassCharacter a _), ← AddChar.map_add_eq_mul, neg_add, add_neg_cancel_left, mul_assoc]
  exact ((k.left _).rep_vec.congr fun g => by simp only [poincare, series, this, tsum_mul_left]).ext (k.rep_vec.smul (adeleClassCharacter a (simple y)))

theorem compact_product (l : IsKernel κ) : HasCompactSupport fun p : GA n E × GA n E => κ p.1 • f (p.2 * p.1) :=
  .intro (l.2.prod (IsCompact.mul k.2 (IsCompact.inv l.2))) fun _ o => by_contra fun z => have a := subset_tsupport κ (left_ne_zero_of_smul z)
    o ⟨a, _, subset_tsupport f (right_ne_zero_of_smul z), _, Set.inv_mem_inv.2 a, mul_inv_cancel_right ..⟩

theorem convolve (l : IsKernel κ) : Nice (conv κ f) :=
  ⟨l.continuous_conv k.1.locallyIntegrable, .intro ((k.compact_product l).image continuous_snd) fun g o => integral_eq_zero_of_ae <| .of_forall fun h =>
    by_contra fun z => o ⟨(h, g), subset_closure z, rfl⟩⟩

theorem smooth_vec (l : IsKernel κ) : smooth κ (vec a f) = vec a (conv κ f) := ext_continuous fun x φ r c _ => by
  rw [← inner_conj_symm, inner_smooth l, ← integral_conj, (k.convolve l).inner_whittaker r c]
  simp only [RCLike.conj_smul, inner_conj_symm, k.right_vec, (k.right _).inner_whittaker r c, Bounded.conv, ← integral_conj, ← integral_mul_const, ← integral_smul]
  simp only [← smul_mul_assoc, ← RCLike.conj_smul]
  have := k.1; have := l.1; have := continuous_whittaker (a := a) c
  refine integral_integral_swap_of_hasCompactSupport (by fun_prop) ((k.compact_product l).mono fun p => mt fun z => ?_)
  simp only [Function.uncurry, show κ p.1 • f (p.2 * p.1) = 0 from z, map_zero, zero_mul]

end Nice

theorem inner_vec (k : IsKernel κ) (r : Rep w φ) (g) : ⟪vec a fun h => κ (g⁻¹ * h), w⟫_ℂ = whittaker a (conv κ φ) g := by
  rw [((nice k).left _).inner_vec r]
  refine integral_congr_ae (.of_forall fun y => congr($((integral_mul_left_eq_self _ g).symm.trans ?_) * _))
  simp [Bounded.conv, mul_assoc]

end RamanujanBound.Change.Spectral
