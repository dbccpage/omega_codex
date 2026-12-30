import Gln.Results.AllFields.ClassicalForms.Steps
import Gln.Results.AllFields.MaassForms.IdentityComponent

set_option autoImplicit false

open NumberField Filter Matrix Complex
open NumberField.mixedEmbedding (normAtPlace mixedSpaceOfRealSpace)
open scoped Classical ComplexConjugate

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence
open RamanujanSelberg (G lie uni blockScalarDiagonal Blk emb)
open AutomorphicRepresentation (InfiniteAdeleSpace jArch finiteAdelicInclusion SmFin UnitaryMatrices height rt)
open FlathDecomposition (RealPlace ComplexPlace realPlaceEmbedding₂ complexPlaceAdelicEmbedding)
open GeneralLinearForms.MainStatements₂.Spectrum (infPart IsSmooth)

namespace Geo
variable {F : Type} [Field F] [NumberField F]

theorem ev_le (w : InfinitePlace F) (x : InfiniteAdeleSpace F) : ‖ev w x‖ ≤ ‖x‖ := by
  rw [← ev_norm, mixedEmbedding.norm_eq_sup'_normAtPlace]
  exact Finset.le_sup' (fun w => normAtPlace w x) (Finset.mem_univ w)
theorem norm_le {x : InfiniteAdeleSpace F} {B : ℝ} (h : ∀ w, ‖ev w x‖ ≤ B) : ‖x‖ ≤ B := by
  rw [mixedEmbedding.norm_eq_sup'_normAtPlace]
  exact Finset.sup'_le _ _ fun w _ => (ev_norm w x).trans_le (h w)
theorem norm_real_le (y : InfinitePlace F → ℝ) : ‖mixedSpaceOfRealSpace y‖ ≤ ‖y‖ := norm_le fun w => by
  rw [ev_real, norm_real]
  exact norm_le_pi_norm y w
theorem one_le_height (g : GL (Fin 2) (InfiniteAdeleSpace F)) : 1 ≤ height g := le_add_of_nonneg_right (by positivity)
theorem entry_le (g : GL (Fin 2) (InfiniteAdeleSpace F)) (w : InfinitePlace F) (a b : Fin 2) : ‖ev w (g a b)‖ ≤ height g ∧ ‖ev w (g⁻¹ a b)‖ ≤ height g := by
  have s : ‖g.val a b‖ + ‖g⁻¹.val a b‖ ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖g⁻¹.val a b‖) :=
    (Finset.single_le_sum (f := fun b => ‖g.val a b‖ + ‖g⁻¹.val a b‖) (fun _ _ => by positivity) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, (‖g.val a b‖ + ‖g⁻¹.val a b‖)) (fun _ _ => by positivity) (Finset.mem_univ a))
  rw [height]
  constructor <;> refine (ev_le w _).trans ?_ <;> linarith [norm_nonneg (g.val a b), norm_nonneg (g⁻¹.val a b)]
theorem two_terms {a b c d : ℂ} {H : ℝ} (ha : ‖a‖ ≤ H) (hb : ‖b‖ ≤ H) (hc : ‖c‖ ≤ H) (hd : ‖d‖ ≤ H) : ‖a * b‖ + ‖c * d‖ ≤ 2 * H ^ 2 := by
  have p := (norm_nonneg a).trans ha
  rw [norm_mul, norm_mul]
  linarith [mul_le_mul ha hb (norm_nonneg _) p, mul_le_mul hc hd (norm_nonneg _) p]
theorem point_le (g : GL (Fin 2) (InfiniteAdeleSpace F)) : 1 + ‖act g (0, 1)‖ + ‖(act g (0, 1)).2⁻¹‖ ≤ 9 * height g ^ 4 := by
  have H := one_le_height g
  have e := entry_le g
  have D (w) := den_pos g (base_upper w)
  have d (w) : den g (0, 1) w = ‖ev w (g 1 1)‖ ^ 2 + ‖ev w (g 1 0)‖ ^ 2 := by simp [den, ev_norm]
  have up (w) : den g (0, 1) w ≤ 2 * height g ^ 2 := by
    rw [d]
    linarith [pow_le_pow_left₀ (norm_nonneg _) (e w 1 1).1 2, pow_le_pow_left₀ (norm_nonneg _) (e w 1 0).1 2]
  have low (w) : (den g (0, 1) w)⁻¹ ≤ 2 * height g ^ 2 := by
    have o : (1 : ℝ) = ‖ev w (g 1 0) * ev w (g⁻¹ 0 1) + ev w (g 1 1) * ev w (g⁻¹ 1 1)‖ := by
      rw [← map_mul, ← map_mul, ← map_add, ← mul_entry, mul_inv_cancel]
      simp
    have t : 1 ≤ (‖ev w (g 1 0)‖ + ‖ev w (g 1 1)‖) * height g := by
      refine o.le.trans ((norm_add_le _ _).trans ?_)
      rw [norm_mul, norm_mul, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (e w 0 1).2 (norm_nonneg _)) (mul_le_mul_of_nonneg_left (e w 1 1).2 (norm_nonneg _))
    rw [inv_le_iff_one_le_mul₀ (D w), d]
    linarith [one_le_pow₀ (n := 2) t, sq_nonneg ((‖ev w (g 1 0)‖ - ‖ev w (g 1 1)‖) * height g)]
  have dt (w) : ‖ev w g.val.det‖ ≤ 2 * height g ^ 2 := by
    rw [det_fin_two, map_sub, map_mul, map_mul]
    exact (norm_sub_le _ _).trans (two_terms (e w 0 0).1 (e w 1 1).1 (e w 0 1).1 (e w 1 0).1)
  have di (w) : ‖ev w g.val.det‖⁻¹ ≤ 2 * height g ^ 2 := by
    have : (ev w g.val.det)⁻¹ = ev w g⁻¹.val.det := inv_eq_of_mul_eq_one_right (by rw [← map_mul, ← det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one, map_one])
    rw [← norm_inv, this, det_fin_two, map_sub, map_mul, map_mul]
    exact (norm_sub_le _ _).trans (two_terms (e w 0 0).2 (e w 1 1).2 (e w 0 1).2 (e w 1 0).2)
  have mul {x y : ℝ} (hx : x ≤ 2 * height g ^ 2) (hy : y ≤ 2 * height g ^ 2) (p : 0 ≤ y) : x * y ≤ 4 * height g ^ 4 :=
    (mul_le_mul hx hy p (by positivity)).trans_eq (by ring)
  have hp := (act_upper g _).2 base_upper
  have y (w) : (act g (0, 1)).2 w = ‖ev w g.val.det‖ / den g (0, 1) w := by simp [act_snd]
  have X : ‖(act g (0, 1)).1‖ ≤ 4 * height g ^ 4 := norm_le fun w => by
    rw [act_base, norm_div, Complex.norm_of_nonneg (D w).le, div_eq_mul_inv]
    exact mul ((norm_add_le _ _).trans (two_terms (e w 0 0).1 ((norm_conj _).trans_le (e w 1 0).1) (e w 0 1).1 ((norm_conj _).trans_le (e w 1 1).1))) (low w) (inv_pos.2 (D w)).le
  have Y : ‖(act g (0, 1)).2‖ ≤ 4 * height g ^ 4 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun w => by
    rw [Real.norm_of_nonneg (hp w).le, y, div_eq_mul_inv]
    exact mul (dt w) (low w) (inv_pos.2 (D w)).le
  have Z : ‖(act g (0, 1)).2⁻¹‖ ≤ 4 * height g ^ 4 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun w => by
    rw [Pi.inv_apply, Real.norm_of_nonneg (inv_pos.2 (hp w)).le, y, inv_div, div_eq_mul_inv]
    exact mul (up w) (di w) (by positivity)
  linarith [norm_prod_le_iff.2 ⟨X, Y⟩, one_le_pow₀ (n := 4) H]
theorem height_le (p : Pt F) (hp : p ∈ upper) : height (sec p hp) ≤ 7 * (1 + ‖p‖ + ‖p.2⁻¹‖) ^ 2 := by
  have o : ‖(1 : InfiniteAdeleSpace F)‖ ≤ 1 := norm_le fun w => by simp
  have e : height (sec p hp) = 1 + ((‖mixedSpaceOfRealSpace p.2‖ + ‖mixedSpaceOfRealSpace p.2⁻¹‖ + (‖p.1‖ + ‖-(mixedSpaceOfRealSpace p.2⁻¹ * p.1)‖)) +
      (‖(0 : InfiniteAdeleSpace F)‖ + ‖(0 : InfiniteAdeleSpace F)‖ + (‖(1 : InfiniteAdeleSpace F)‖ + ‖(1 : InfiniteAdeleSpace F)‖))) := by
    rw [height, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; rfl
  have x := norm_fst_le p
  have y := (norm_real_le p.2).trans (norm_snd_le p)
  have z := norm_real_le p.2⁻¹
  have t := (norm_mul_le _ _).trans (mul_le_mul z x (norm_nonneg _) (norm_nonneg _))
  rw [e, norm_zero, norm_neg]
  nlinarith [norm_nonneg p, norm_nonneg p.2⁻¹, mul_nonneg (norm_nonneg p) (norm_nonneg p.2⁻¹)]
theorem bound {x C A B c : ℝ} {m r : ℕ} (h : x ≤ C * A ^ m) (a : 0 ≤ A) (le : A ≤ c * B ^ r) : x ≤ |C| * c ^ m * B ^ (r * m) := by
  rw [mul_assoc, pow_mul, ← mul_pow]
  exact h.trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ a le m) (pow_nonneg a m) (abs_nonneg C))

variable (k : RealPlace F → ℤ) (f : Pt F → ℂ)
theorem lift_sec {p : Pt F} (hp : p ∈ upper) : lift k f (sec p hp) = f p := by
  have s := lift_section k f hp (sec_section p hp) (pos_of_det (g := 1) (by simp))
  rwa [one_mul, slash_one] at s
theorem growth_iff (z : ∀ p ∉ upper, f p = 0) : (∃ (C : ℝ) (m : ℕ), ∀ p, ‖f p‖ ≤ C * (1 + ‖p‖ + ‖p.2⁻¹‖) ^ m) ↔ ∃ (C : ℝ) (m : ℕ), ∀ g, ‖lift k f g‖ ≤ C * height g ^ m := by
  refine ⟨fun ⟨C, m, h⟩ => ⟨|C| * 9 ^ m, 4 * m, fun g => ?_⟩, fun ⟨C, m, h⟩ => ⟨|C| * 7 ^ m, 2 * m, fun p => ?_⟩⟩
  · refine le_trans ?_ (bound (h _) (by positivity) (point_le g))
    rw [lift]
    split_ifs
    · exact (norm_slash k f g base_upper).le
    · simp
  · by_cases hp : p ∈ upper
    · rw [← lift_sec k f hp]
      exact bound (h _) (zero_le_one.trans (one_le_height _)) (height_le p hp)
    · rw [z p hp, norm_zero]
      positivity
theorem slash_off (z : ∀ p ∉ upper, f p = 0) (g : GL (Fin 2) (InfiniteAdeleSpace F)) {p : Pt F} (hp : p ∉ upper) : slash k f g p = 0 := by
  rw [slash_eq, z _ (mt (act_upper g p).1 hp), mul_zero]
theorem level_iff (z : ∀ p ∉ upper, f p = 0) {γ : GL (Fin 2) (InfiniteAdeleSpace F)} (pos : Positive γ) : slash k f γ = f ↔ ∀ g, lift k f (γ * g) = lift k f g := by
  refine ⟨fun h g => by rw [← lift_left k f pos, h], fun h => funext fun p => ?_⟩
  by_cases hp : p ∈ upper
  · rw [← lift_section k f hp (sec_section p hp) pos, h, lift_sec]
  · rw [slash_off k f z γ hp, z p hp]

def corner : Unit ≃ Blk 2 1 where
  toFun _ := ⟨(0, 1), by simp⟩
  invFun _ := ()
  left_inv _ := rfl
  right_inv := fun ⟨(a, b), h⟩ => Subtype.ext (Prod.ext (Fin.ext (by simp at h ⊢; omega)) (Fin.ext (by simp at h ⊢; omega)))
omit [NumberField F] in
theorem uni_val (x : Blk 2 1 → InfiniteAdeleSpace F) : (uni x : GL (Fin 2) (InfiniteAdeleSpace F)).val = !![1, x (corner ()); 0, 1] := by
  show 1 + RamanujanSelberg.blk x = _
  ext a b : 1
  fin_cases a <;> fin_cases b <;> simp [RamanujanSelberg.blk, corner]
theorem continuous_uni (σ g : GL (Fin 2) (InfiniteAdeleSpace F)) : Continuous fun x : Blk 2 1 → InfiniteAdeleSpace F => σ * uni x * g := by
  have R : IsTopologicalRing (InfiniteAdeleSpace F) := NonUnitalSeminormedRing.toIsTopologicalRing
  have := R.toContinuousMul
  have := R.toContinuousAdd
  have : IsTopologicalRing (Matrix (Fin 2) (Fin 2) (InfiniteAdeleSpace F)) := inferInstance
  have c : Continuous (RamanujanSelberg.blk : (Blk 2 1 → InfiniteAdeleSpace F) → Matrix (Fin 2) (Fin 2) (InfiniteAdeleSpace F)) := continuous_matrix fun a b => by
    simp only [RamanujanSelberg.blk, of_apply]
    split_ifs <;> fun_prop
  have u : Continuous fun x : Blk 2 1 → InfiniteAdeleSpace F => (uni x).val := continuous_const.add c
  have v : Continuous fun x : Blk 2 1 → InfiniteAdeleSpace F => (uni x)⁻¹.val := continuous_const.sub c
  refine Units.continuous_iff.2 ⟨(continuous_const.matrix_mul u).matrix_mul continuous_const, ?_⟩
  simp only [_root_.mul_inv_rev, Units.val_mul]
  exact continuous_const.matrix_mul (v.matrix_mul continuous_const)
theorem lift_uni {σ g : GL (Fin 2) (InfiniteAdeleSpace F)} (hσ : Positive σ) (hg : Positive g) (x : Blk 2 1 → InfiniteAdeleSpace F) :
    lift k f (σ * uni x * g) = (∏ w, ph g (0, 1) w ^ (-k w)) * slash k f σ (act g (0, 1) + (x (corner ()), 0)) := by
  have u := pos_of_det (uni_det x)
  have c : uni x 1 0 = 0 := by rw [uni_val]; rfl
  have d : uni x 1 1 = 1 := by rw [uni_val]; rfl
  rw [← lift_left k f ((pos_left hσ _).2 u), lift, ite_eq_left hg, slash_eq k _ g, ← slash_mul k f σ u ((act_upper g _).2 base_upper), slash_tri k _ c d, act_tri c d, uni_val]
  congr 2
  exact Prod.ext (by simp) (funext fun w => by simp)
theorem lift_uni_sec {σ : GL (Fin 2) (InfiniteAdeleSpace F)} (hσ : Positive σ) {p : Pt F} (hp : p ∈ upper) (x : Blk 2 1 → InfiniteAdeleSpace F) :
    lift k f (σ * uni x * sec p hp) = slash k f σ (p + (x (corner ()), 0)) := by
  rw [lift_uni k f hσ (section_pos hp (sec_section p hp)), section_act hp (sec_section p hp)]
  simp [unitaryCocycle_upperTriangular (g := sec p hp) rfl rfl]
omit [NumberField F] in
theorem diagonal_mul_unipotent₃ (t : Fˣ) (x : Blk 2 1 → InfiniteAdeleSpace F) : arch (blockScalarDiagonal 1 t) * uni x = uni (mixedEmbedding F t • x) * arch (blockScalarDiagonal 1 t) := by
  have e : (arch (blockScalarDiagonal 1 t : GL (Fin 2) F)).val = !![mixedEmbedding F t, 0; 0, 1] := by
    show (diagonal _).map (mixedEmbedding F) = _
    ext a b : 1
    fin_cases a <;> fin_cases b <;> simp
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, e, uni_val, uni_val, mul_fin_two, mul_fin_two]
  simp
theorem cusp_iff (m : St_mean) (z : ∀ p ∉ upper, f p = 0) (c : Continuous (lift k f)) :
    (∀ σ : GL (Fin 2) F, σ.val.det = 1 → ∀ p, MeanZero fun x : Unit → InfiniteAdeleSpace F => slash k f (arch σ) (p + (x (), 0))) ↔
    ∀ (σ : GL (Fin 2) F) g, MeanZero fun x : Blk 2 1 → InfiniteAdeleSpace F => lift k f (arch σ * uni x * g) := by
  have cv (σ g : GL (Fin 2) (InfiniteAdeleSpace F)) : Continuous fun x : Blk 2 1 → InfiniteAdeleSpace F => lift k f (σ * uni x * g) :=
    c.comp (continuous_uni σ g)
  have : ContinuousMul ℂ := NonUnitalSeminormedRing.toContinuousMul
  refine ⟨fun h => ?_, fun h σ d p => ?_⟩
  · have one (σ : GL (Fin 2) F) (d : σ.val.det = 1) (g) : MeanZero fun x : Blk 2 1 → InfiniteAdeleSpace F => lift k f (arch σ * uni x * g) := by
      by_cases hg : Positive g
      · have hp := (act_upper g _).2 base_upper
        have cu : Continuous fun x : Unit → InfiniteAdeleSpace F => slash k f (arch σ) (act g (0, 1) + (x (), 0)) :=
          ((cv (arch σ) (sec _ hp)).comp (f := fun (x : Unit → InfiniteAdeleSpace F) _ => x ()) (by fun_prop)).congr fun x => lift_uni_sec k f (arch_pos d) hp _
        simp only [lift_uni k f (arch_pos d) hg]
        exact ((m F _).2 _ (continuous_const.mul cu) (((m F _).2 _ cu (h σ d _)).2.1 (∏ w, ph g (0, 1) w ^ (-k w)))).2.2.2.2.1 _ corner
      · simp only [lift, pos_uni, pos_left (arch_pos d), hg, ite_false]
        exact (m F _).1
    intro σ g
    let t := GeneralLinearGroup.det σ
    have e : σ = σ * (blockScalarDiagonal 1 t)⁻¹ * blockScalarDiagonal 1 t := (inv_mul_cancel_right _ _).symm
    have d : (σ * (blockScalarDiagonal 1 t)⁻¹).val.det = 1 := by
      have q : (blockScalarDiagonal 1 t : GL (Fin 2) F).val.det = σ.val.det := by
        show det (diagonal _) = _
        simp [t]
      have r := congrArg (fun x : GL (Fin 2) F => x.val.det) e
      simp only [Units.val_mul _ (blockScalarDiagonal 1 t), det_mul, q] at r
      exact (mul_left_eq_self₀.1 r.symm).resolve_right t.ne_zero
    generalize σ * (blockScalarDiagonal 1 t)⁻¹ = τ at e d
    have s (x : Blk 2 1 → InfiniteAdeleSpace F) : arch σ * uni x * g = arch τ * uni (mixedEmbedding F t • x) * (arch (blockScalarDiagonal 1 t) * g) := by
      rw [congrArg arch e, map_mul, mul_assoc (arch τ), diagonal_mul_unipotent₃]
      simp only [mul_assoc]
    simp only [s]
    exact ((m F _).2 _ (cv _ _) (one τ d _)).2.2.2.1 t
  · by_cases hp : p ∈ upper
    · have := ((m F _).2 _ (cv _ _) (h σ (sec p hp))).2.2.2.2.1 _ corner.symm
      simp only [lift_uni_sec k f (arch_pos d) hp] at this
      exact this
    · have o (x : InfiniteAdeleSpace F) : slash k f (arch σ) (p + (x, 0)) = 0 := slash_off k f z _ fun q => hp fun w => by simpa using q w
      simp only [o]
      exact (m F _).1
theorem continuous_of_up (b : Basic F 2) {χ : GL (Fin 2) (InfiniteAdeleSpace F) → ℂ} (h : IsSmooth (up χ)) : Continuous χ :=
  (((b.smooth _).2.2.1 h (openLevel b χ)).comp b.parts.2.2.2.2.1).congr fun g => congrArg χ (infPart_jArch b g)
end Geo
open Geo

theorem s_group (m : St_mean) (b : St_basic) (g : St_geometry) (c : St_casimir) : St_group := by
  intro F _ _ k μ f
  have B := b F 2 two_pos
  obtain ⟨s, L⟩ := c F k f
  refine ⟨fun h => ?_, fun ⟨z, h, E⟩ => ?_⟩
  · have E : Eigen μ (up (lift k f)) := ⟨fun w => ((L h.smooth).1 w _).1 (h.real w), fun w => ((L h.smooth).2.1 w _).1 (h.complex w)⟩
    obtain ⟨N, n, l⟩ := h.level
    refine ⟨h.zero, ⟨(B.smooth _).1.2 ⟨s.1 h.smooth, openLevel B _, (g F k).finite _ ((g F k).weighted f).1⟩, laplaceFinite E,
      ⟨N, n, fun γ hγ => (level_iff k f h.zero (arch_pos hγ.1)).1 (l γ hγ)⟩, ((g F k).weighted f).2.1, (growth_iff k f h.zero).1 h.growth, fun σ i i0 i2 => ?_⟩, E⟩
    obtain rfl : i = 1 := by omega
    exact (cusp_iff k f m h.zero (continuous_of_up B (s.1 h.smooth))).1 h.cusp σ
  · have S := ((B.smooth _).1.1 h.finite).1
    obtain ⟨N, n, l⟩ := h.level
    exact ⟨z, s.2 S, fun w => ((L (s.2 S)).1 w _).2 (E.1 w), fun w => ((L (s.2 S)).2.1 w _).2 (E.2 w),
      ⟨N, n, fun γ hγ => (level_iff k f z (arch_pos hγ.1)).2 (l γ hγ)⟩, (growth_iff k f z).2 h.growth,
      (cusp_iff k f m z (continuous_of_up B S)).2 fun σ => h.cusp σ 1 one_pos one_lt_two⟩

end MainClauses.ArithmeticGeometry.Congruence
