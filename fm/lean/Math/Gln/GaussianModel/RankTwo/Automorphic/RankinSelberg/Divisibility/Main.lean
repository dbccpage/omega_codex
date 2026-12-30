import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.Divisibility.HeightMoments
import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.Divisibility.Shifts
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Iwasawa

noncomputable section
namespace Automorphic.Rankin
open NumberField Filter Topology ComplexConjugate GaussianFoundations.Ideles RankTwoForms.Statement
open MeasureTheory hiding integral
open Complex (I)
open mixedEmbedding (mixedSpace)
open scoped SchwartzMap Classical
variable {F : Type} [Field F] [NumberField F]
open Vectors (Fn W Space shifts)
open Matrix.GeneralLinearGroup (upperRightHom)

namespace Divides
variable {S : Finset (Place F)} {J : Fn F} {Φ : (Fin 2 → Adele F) → ℂ} (χ : Class F →ₜ* Circle)

theorem differentiableOn_laplace {X : Type} [MeasurableSpace X] {μ : Measure X} {K : ℂ → X → ℂ} {l : X → ℝ} (m : Measurable l)
    (e : ∀ s x, K s x = K 0 x * Complex.exp (s * l x)) (i : ∀ s : ℂ, 0 < s.re → Integrable (K s) μ) :
    DifferentiableOn ℂ (fun s => ∫ x, K s x ∂μ) {s | 0 < s.re} := by
  intro s (p : 0 < s.re)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun s x => K s x * l x) (Metric.ball_mem_nhds s (ε := s.re / 4) (by positivity))
    (((Complex.continuous_re.tendsto s).eventually_const_lt p).mono fun z h => (i z h).1) (i s p)
    ((i s p).1.mul (Complex.measurable_ofReal.comp m).aestronglyMeasurable) (.of_forall fun x z h => ?_)
    (((i (s / 2) (by simpa)).norm.add (i (2 * s) (by simpa)).norm).div_const (s.re / 4)) (.of_forall fun x z _ => ?_)).2.differentiableAt.differentiableWithinAt
  · have a := abs_le.1 ((Complex.abs_re_le_norm _).trans (mem_ball_iff_norm.1 h).le)
    rw [Complex.sub_re] at a
    rw [Pi.add_apply, le_div_iff₀ (by positivity), e z, e (s / 2), e (2 * s)]
    simp only [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.norm_real, ← mul_add, mul_assoc ‖K 0 x‖]
    gcongr
    grw [mul_assoc, (lt_add_one (‖l x‖ * _)).le.trans (Real.add_one_le_exp _), ← Real.exp_add]
    obtain ⟨b, c⟩ | ⟨b, c⟩ := abs_cases (l x)
    · exact le_add_of_nonneg_of_le (Real.exp_nonneg _) (by simp [b]; nlinarith)
    · exact le_add_of_le_of_nonneg (by simp [b]; nlinarith) (Real.exp_nonneg _)
  simpa only [← mul_assoc, ← e] using (hasDerivAt_mul_const (x := z) (l x : ℂ)).cexp.const_mul (K 0 x)

theorem iwasawa_primitive (S : Finset (Place F)) : ∀ᵐ y ∂volume.restrict (primitive S), ∃ d ∈ unitsOff S, ∃ k ∈ maxCompact F,
    y = d.1 • k.1 1 ∧ ∃ x, ofRow y = upperRightHom x * diagonalGL d⁻¹ d * k := by
  filter_upwards [ae_restrict_mem isClosed_primitive.measurableSet, ae_restrict_of_ae ae_row_ofRow] with y p r
  obtain ⟨x, d, k, m, o, e⟩ := exists_iwasawa_special (det_ofRow y)
  have q : y = d.1 • k.1 1 := by rw [← r, e]; ext1 j; simp [Matrix.vecMul, dotProduct]
  refine ⟨d, fun v n => ?_, k, m, q, x, e⟩
  have a := (mem_localLevel_top.1 ((mem_maxCompact.1 m).2 v)).1
  have b := rowNorm_le.1 (le_refl (rowNorm v (k.1 1)))
  have c : ‖ev v k.det.1‖ = 1 := by rw [o]; simp
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, map_sub, sub_eq_add_neg] at c
  have : rowNorm v (k.1 1) = 1 := (rowNorm_le.2 (a 1)).antisymm (c.ge.trans ((IsUltrametricDist.norm_add_le_max ..).trans (by
    simp only [norm_neg, map_mul, norm_mul]; apply max_le <;> exact (mul_le_of_le_one_left (norm_nonneg _) (a 0 _)).trans (b _))))
  simpa [q, rowNorm_smul, this] using p v n

theorem integrable_body (f : Flat J) (a : Small S (maxCompact F) J) (r : Tate.Rapid Φ) (s : ℂ) (p : 0 < s.re) :
    Integrable (fun q => Φ q.1 * body S J χ s (ofRow q.1) q.2) ((volume.restrict (primitive S)).prod volume) := by
  have c : Continuous fun q : GA F × Idele F => J (diagonalGL q.2 1 * q.1) * power χ (s - 1) q.2 :=
    .mul (by fun_prop) ((continuous_power ..).comp (continuous_quot_mk.comp continuous_snd))
  have m : Measurable fun q : _ × Idele F => Φ q.1 * body S J χ s (ofRow q.1) q.2 := (r.continuous.measurable.comp measurable_fst).mul
    ((c.measurable.comp (measurable_ofRow.prodMap measurable_id)).indicator (measurable_snd (measurableSet_shell S)))
  obtain ⟨C, n, a⟩ := a.lintegral_le (χ := χ) p
  refine ⟨m.aestronglyMeasurable, (lintegral_prod_le _).trans_lt ?_⟩
  simp only [enorm_mul, lintegral_const_mul' _ _ enorm_ne_top]
  refine finite_height S (mul_pos two_pos p) r isCompact_maxCompact n ((iwasawa_primitive S).mono fun y ⟨d, u, k, m, q, x, e⟩ => ⟨d, u, k, m, q, ?_⟩)
  simp only [e, f.body u, enorm_mul, lintegral_const_mul' _ _ enorm_ne_top]
  grw [lintegral_mul_left_eq_self fun y => ‖body S J χ s k y‖ₑ, a k m]
  rw [mul_comm, ← ofReal_norm, norm_power_mk, map_mul, ← sq, ← Real.rpow_two, ← Real.rpow_mul (inorm_pos d).le]
  simp [mul_sub]

theorem pairing_smul {H : GA F → ℂ} (p : IsProjective H) (δ : Idele F) (s) :
    pairing H Φ χ s = (inorm δ : ℂ) ^ 2 * (power χ (s - 1) (δ / δ⁻¹ : Idele F) * pairing H (fun y => Φ (δ.1 • y)) χ s) := by
  rw [pairing, integral_idele_smul δ, pairing, ← integral_const_mul (power χ _ _)]
  refine congrArg _ (integral_congr_ae (ae_row_ofRow.mono fun y r => ?_))
  have : δ.1 • y = (diagonalGL δ⁻¹ δ * ofRow y).1 1 := by ext1 j; simp [Matrix.vecMul, dotProduct, r]
  beta_reduce
  rw [this, zeta_ofRow χ p _ (by simp), zeta_diagonal χ p]; ring

end Divides
open Divides

def Clears (f : Eigenform F) (S S' : Finset (Place F)) (P : List (Idele F × ℂ)) (H : GA F → ℂ) : Prop :=
  ∀ χ : Class F →ₜ* Circle, (∀ v ∉ S, (∀ u, ‖u.1‖ = 1 → χ (atFin v u) = 1) ↔ v ∉ S') → ∀ Φ (δ : Idele F), Tate.Rapid Φ →
    Plain S' (fun y => Φ (δ.1 • y)) → ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | 0 < s.re} ∧
      ∀ s : ℂ, s.re = 4 → (P.map fun p => 1 - p.2 * power χ (s - 1) p.1).prod * pairing H Φ χ s = G s * product f S' χ s

theorem exists_clears {f : Eigenform F} (R : Space f) {S : Finset (Place F)} (l : ∀ v ∉ S, ¬v.asIdeal ∣ f.level) :
    ∃ P : List (Idele F × ℂ), (∀ p ∈ P, inorm p.1 < 1) ∧ ∀ {S' φ φ' C}, S ⊆ S' → R.Has S' φ → R.Has S' φ' →
      Decays (fun g => φ g * conj (φ' g)) C → Clears f S S' P fun g => φ g * conj (φ' g) := by
  obtain ⟨P, p, h⟩ := R.exists_shifts S 2
  refine ⟨P, fun x m => (p x m).1, fun {S' φ φ' C} sub m m' d χ ram Φ δ r plain => ?_⟩
  have o := isCompact_maxCompact (F := F)
  obtain ⟨Q, a, q, c, n, e⟩ := Small.extend (T := S') (S := S) (χ := χ) (h m m' o) (fun v n => Steady.shifts (m.W_units (l v n) o) (m'.W_units (l v n) o))
    fun v i n => by simpa [i] using (ram v n).not
  rw [Finset.union_eq_left.2 sub] at a
  replace r : Tate.Rapid fun y => Φ (δ.1 • y) := by simpa only [smul_eq_vecMul] using r.vecMul (diagonalGL δ δ)
  have fl := flat m.1 m'.1 (Q ++ P)
  have i := integrable_body χ fl a r
  have G := differentiableOn_laplace (l := fun q : _ × Idele F => -pos (q.2 : Class F))
    ((continuous_pos.comp continuous_quot_mk).measurable.comp measurable_snd).neg (fun s q => by
      simp only [body, Set.indicator, power_apply]; split_ifs
      · simp only [mul_assoc, ← Complex.exp_add]; push_cast; ring_nf
      simp) i
  refine ⟨_, .mul (a := fun s => (inorm δ : ℂ) ^ 2 * power χ (s - 1) (δ / δ⁻¹ : Idele F)) (by fun_prop)
    (.mul (a := fun s => power χ (s - 1) (((Q ++ P).map Prod.fst).prod : Idele F) / c) (by fun_prop) G), fun s four => ?_⟩
  rw [pairing_smul χ d.1 δ, pairing_eq_primitive d r plain four, Pi.mul_apply, Pi.mul_apply, integral_prod _ (i s (by linarith))]
  simp only [integral_const_mul]
  simp only [← integral_const_mul (μ := volume.restrict (primitive S')), ← integral_mul_const (μ := volume.restrict (primitive S'))]
  refine integral_congr_ae ((iwasawa_primitive S').mono fun y ⟨t, u, k, w, _, x, z⟩ => ?_)
  have A := double_mul_zeta m.1 m'.1 χ (s := s) (fun v n => l v fun h => n (sub h)) (fun v _ => (mem_maxCompact.1 w).2 v) (by linarith)
  have b : body S' (W φ * star (W φ')) χ s k = (shell S').indicator (torus φ φ' χ s k) := rfl
  have B := (integral_shifts (b ▸ (integrable_torus m.1 χ φ' (by linarith) k).indicator (measurableSet_shell S')) (P := Q ++ P)
    (List.forall_mem_append.2 ⟨fun x h v _ => q x h v, fun x h v n => by simp [(p x h).2 v fun h => n (sub h)]⟩)).2
  rw [List.map_append, List.prod_append, e, b, integral_indicator (measurableSet_shell S')] at B
  simp only [z, fl.body u, integral_const_mul, integral_mul_left_eq_self]
  rw [mul_assoc (upperRightHom x), zeta_upper χ d.1, zeta_diagonal χ d.1, div_inv_eq_mul t]
  linear_combination (norm := (field_simp; ring)) (inorm δ : ℂ) ^ 2 * power χ (s - 1) (δ / δ⁻¹ : Idele F) * Φ (δ.1 • y) * power χ (s - 1) (t * t : Idele F) *
    ((P.map fun p => 1 - p.2 * power χ (s - 1) p.1).prod * A + product f S' χ s / c * B)

end Automorphic.Rankin
