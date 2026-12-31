import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.ContinuationByApproximation
import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.EulerProducts
import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.Tate.Main
import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.PointMass.Main
import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.TestVectors.Main

noncomputable section
namespace Automorphic.Rankin
open NumberField Filter Topology ComplexConjugate GaussianFoundations.Ideles RankTwoForms.Statement
open MeasureTheory hiding integral
open Complex (I)
open mixedEmbedding (mixedSpace)
open scoped SchwartzMap Classical
variable {F : Type} [Field F] [NumberField F]
variable {S S' : Finset (Place F)} {b m : Idele F}

theorem Large.one_le_norm (h : Large S b) : 1 ≤ inorm b := by simpa [inv_le_one₀ (inorm_pos b)] using inorm_le h.inv ∅

theorem Large.mul_sq (h : Large S b) (k : Large S' m) (s : S ⊆ S') : Large S' (b * m ^ 2) := by
  have mul {x y : Adele F} (p : x ∈ cube F 1) (q : y ∈ cube F 1) : x * y ∈ cube F 1 := by simpa using mul_mem_small (small_one.ge p) q
  refine ⟨by simpa [sq, -mul_inv_rev, mul_inv] using mul h.inv (mul k.inv k.inv), fun v => ?_⟩
  have le {S b} (h : Large S b) : 1 ≤ ‖ev v b.1‖ := by simpa [inv_le_one₀ (norm_ev_pos v b)] using h.inv.2 v
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, norm_mul, norm_pow]
  exact ⟨fun e => (k.unit v).1 (by nlinarith [le h, le k, mul_le_mul_of_nonneg_right (le h) (sq_nonneg ‖ev v m.1‖)]),
    fun n => by simp [(k.unit v).2 n, (h.unit v).2 (mt (s ·) n)]⟩

theorem exists_near (f : Eigenform F) (l : ∀ v ∉ S, ¬v.asIdeal ∣ f.level) : ∃ (P : List (Idele F × ℂ)) (K : ℕ), (∀ p ∈ P, inorm p.1 < 1) ∧
    ∀ A : ℕ, ∃ D, ∀ {S' m χ τ s₀}, S ⊆ S' → Large S' m → Slow m χ s₀ → (∀ t, χ (real F t) = Circle.exp (τ * t)) → s₀ ∈ strip (A + 5) →
      ∃ T L : ℂ → ℂ, Differentiable ℂ T ∧ DifferentiableOn ℂ L (strip (A + 5)) ∧ T s₀ ≠ 0 ∧
        (∀ s : ℂ, s.re = 4 → L s = T s * (poles τ s * product f S' χ s)) ∧ ‖L s₀ / T s₀‖ ≤ D * inorm m ^ (4 * A + K) * (1 + |s₀.im - τ|) ^ 2 ∧
        (L (1 + τ * I) ≠ 0 → ∀ c, χ c ^ 2 = Circle.exp (2 * τ * pos c)) ∧
        ((∀ v ∉ S, (∀ u, ‖u.1‖ = 1 → χ⁻¹ (atFin v u) = 1) ↔ v ∉ S') → s₀.re < 1 → ∀ R : ℂ → ℂ, Differentiable ℂ R → R ≠ 0 →
          (∀ s : ℂ, s.re = 4 → R s = poles (-τ) s * product f S' χ⁻¹ s) →
          DvdAt R (fun s => (P.map fun p => 1 - p.2 * power χ⁻¹ (s - 1) p.1).prod * L (1 - s)) (1 - s₀)) := by
  obtain ⟨C, K, D₁, b, P, lt, big, cut⟩ := exists_cut f l
  refine ⟨P, 64 + K, lt, fun A => ?_⟩
  let e := 2 * (A + 10) + 12
  obtain ⟨N, D₂, limit⟩ := exists_limit (A := A + 5) (by positivity) e.cast_nonneg
  obtain ⟨h, k, D₃, mass⟩ := exists_mass F C N
  obtain ⟨D₄, tate⟩ := exists_continuation h k C (A + 10)
  refine ⟨D₂ * max (16 * D₃) D₄ * inorm b ^ e * D₃ * D₁, fun {S' m χ τ s₀} sub large slow drift mem => ?_⟩
  obtain ⟨H, dec, smooth, clears, torus⟩ := cut sub large
  obtain ⟨T, dT, lT, eT⟩ := torus slow
  have both := big.mul_sq large sub
  have shrink {z r} (p : (b * m ^ 2).1 * z ∈ cube F r) : m.1 * z ∈ cube F r := by
    have := mul_mem_small (mul_mem_small (small_one.ge p) big.inv) large.inv
    rwa [mul_one, mul_one, small_one, mul_right_comm _ z, mul_right_comm _ z, ← Units.val_mul, ← Units.val_mul, mul_inv_cancel_comm, sq,
      mul_inv_cancel_right] at this
  obtain ⟨κ, dκ, lκ, eκ⟩ := mass dec smooth both ⟨fun y u p => slow.finite y u (shrink p), fun y u p => slow.near y u (shrink p)⟩
  have pos : 0 < D₃ := pos_of_mul_pos_left (one_pos.trans_le lκ) (norm_nonneg _)
  have X := both.one_le_norm
  choose E dE quad eq bound using fun j : ℕ => tate (a := realIdele F (-j) * (b * m ^ 2)) dec drift both.inv (by
    rw [mul_inv, inv_mul_cancel_right, realIdele_neg, inv_inv]
    exact ⟨by rw [arch_realIdele, norm_algebraMap']; simp [neg_div]; positivity, fun v => by simp⟩)
  obtain ⟨L, lim, line, le⟩ := limit E (fun s => κ s * T s * (poles τ s * product f S' χ s)) τ (max (16 * D₃) D₄ * inorm (b * m ^ 2) ^ e) (by positivity) dE
    (fun j s r => by
      grw [bound j s (by push_cast; grind), map_mul, inorm_realIdele, neg_neg, mul_comm (Real.exp j), mul_pow, Real.exp_nat_mul, ← mul_assoc,
        ← le_max_right]) fun j s r => by
      have (x : ℂ) (p : |x.re| ≤ 4) : ‖x‖ ≤ 4 * (1 + |x.im|) := by linarith [x.norm_le_abs_re_add_abs_im, abs_nonneg x.im]
      rw [(eq j s r).1, mul_left_comm _ (poles τ s), ← mul_sub, mul_assoc (κ s), ← eT s r]
      grw [norm_mul, eκ j j.cast_nonneg s r, poles, norm_mul, this _ (by simp [r]), this _ (by norm_num [r]), ← one_le_pow₀ X, ← le_max_left]
      simp; linarith
  have low := one_le_mul_of_one_le_of_one_le lκ lT
  rw [mul_mul_mul_comm, ← norm_mul] at low
  have ne : κ s₀ * T s₀ ≠ 0 := fun z => by norm_num [z] at low
  refine ⟨_, L, dκ.fun_mul dT, lim.differentiableOn (.of_forall fun j => (dE j).differentiableOn) (isOpen_strip _), ne, line, ?_, fun n => ?_,
    fun ram re R dR nR eR => ?_⟩
  · rw [norm_div, div_eq_mul_inv]
    refine (mul_le_mul (le s₀ mem) ((inv_le_iff_one_le_mul₀ (norm_pos_iff.2 ne)).2 low) (by positivity) ((norm_nonneg _).trans (le s₀ mem))).trans_eq ?_
    simp only [map_mul, map_pow, e]; ring
  · exact ((lim.tendsto_at (by norm_num [strip]; linarith [A.cast_nonneg (α := ℝ)])).eventually_ne n).exists.elim quad
  have dP : Differentiable ℂ fun s => (P.map fun p => 1 - p.2 * power χ⁻¹ (s - 1) p.1).prod := by
    simp only [← Fin.prod_univ_fun_getElem, power_apply]; fun_prop
  have c : Continuous fun s : ℂ => 1 - s := by fun_prop
  have lim := lim.comp _ (Set.mapsTo_preimage _ _) c.continuousOn
  refine .limit (E := fun j s => _ * E j (1 - s)) dR nR (fun j => dP.fun_mul (by fun_prop)) ((isOpen_strip (A + 5)).preimage c) (by simpa)
    (TendstoLocallyUniformlyOn.mul₀ (fun _ p _ _ => ⟨_, univ_mem, .of_forall fun _ _ _ => refl_mem_uniformity p⟩) lim dP.continuous.continuousOn
      (lim.continuousOn (.of_forall fun j => ((dE j).continuous.comp c).continuousOn))) fun j => ?_
  obtain ⟨G, dG, eG⟩ := clears χ⁻¹ ram _ _ (rapid_dual h k (realIdele F (-j) * (b * m ^ 2)) _)
    (plain_dual h k (fun v n => by rw [Units.val_mul, map_mul, ev_realIdele, one_mul, (both.unit v).2 n]) fun v => (both.unit v).2)
  have o : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have n := o.mem_nhds (x := 1 - s₀) (by simpa)
  refine ⟨G, dG.analyticAt n, eventually_of_mem n (eqOn_of_line o (convex_halfSpace_re_gt 0) (by simp)
    (dP.fun_mul (by fun_prop)).differentiableOn (dG.fun_mul dR.differentiableOn) fun s r => ?_)⟩
  rw [(eq j s r).2, mul_left_comm _ (poles τ _), eG s r, eR s r]; simp only [poles]; push_cast; ring

end Automorphic.Rankin
