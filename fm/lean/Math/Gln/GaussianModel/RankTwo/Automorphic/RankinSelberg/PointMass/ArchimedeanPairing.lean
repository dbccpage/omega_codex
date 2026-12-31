import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.PointMass.PrimitiveVectors

noncomputable section
namespace Automorphic.Rankin
open NumberField Filter Topology ComplexConjugate GaussianFoundations.Ideles RankTwoForms.Statement
open MeasureTheory hiding integral
open Complex (I)
open mixedEmbedding (mixedSpace)
open scoped SchwartzMap Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : Finset (Place F)} {y : Fin 2 → Adele F} {a b : Idele F} {H : GA F → ℂ} {C : ℕ → ℝ}

attribute [-simp] Valued.toNormedField.norm_le_one_iff

section Ultrametric
variable {K : Type} [NormedField K] [IsUltrametricDist K] {b c d : K}

theorem sub_one_le_iff : ‖d - 1‖ ≤ 1 ↔ ‖d‖ ≤ 1 :=
  ⟨fun h => by simpa [h] using IsUltrametricDist.norm_add_le_max (d - 1) 1,
    fun h => by simpa [h, sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max d (-1)⟩

theorem exists_top_row (h : 1 < ‖b‖ ∨ ‖b‖ = 1 ∧ max ‖c‖ ‖d‖ = 1) (n : ‖b * (d - 1)‖ ≤ 1) :
    ∃ p q, p * d - q * c = 1 ∧ ‖b * (p - 1)‖ ≤ 1 ∧ ‖b * q‖ ≤ 1 := by
  by_cases u : ‖d‖ = 1
  · have z : d ≠ 0 := fun z => by simp [z] at u
    refine ⟨1 / d, 0, by simp [z], ?_, by simp⟩
    rw [div_sub_one z]; simpa [u, norm_sub_rev 1 d] using n
  obtain h | ⟨h, m⟩ := h
  · have : ‖d - 1‖ < 1 := by rw [norm_mul] at n; nlinarith
    exact (u (by simpa [this.le] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := d - 1) (y := 1) (by simp [this.ne]))).elim
  have e : ‖c‖ = 1 := ((max_eq_iff.1 m).resolve_right (u ·.1)).1
  have z : c ≠ 0 := fun z => by simp [z] at e
  exact ⟨0, -c⁻¹, by simp [z, e, h]⟩

end Ultrametric

theorem exists_congruent_row (l : Large S b) (p : y ∈ primitive S) (m : b.1 * y 0 ∈ integral F) (n : b.1 * (y 1 - 1) ∈ integral F) :
    ∃ k ∈ congruence (F := F) ⊤, k.det = 1 ∧ k.1 1 = ![withArch 0 (y 0), withArch 1 (y 1)] ∧ ∀ i j, b.1 * (k.1 - 1) i j ∈ integral F := by
  have big (v) : 1 ≤ ‖ev v b.1‖ := by
    have := mul_le_of_le_one_left (norm_nonneg (ev v b.1)) (l.inv.2 v)
    rwa [← norm_mul, ← map_mul, b.inv_mul, map_one, norm_one] at this
  have le {v x} (h : ‖ev v b.1 * x‖ ≤ 1) : ‖x‖ ≤ 1 := (le_mul_of_one_le_left (norm_nonneg _) (big v)).trans ((norm_mul ..).ge.trans h)
  replace m (v) : ‖ev v b.1 * ev v (y 0)‖ ≤ 1 := m v
  replace n (v) : ‖ev v b.1 * (ev v (y 1) - 1)‖ ≤ 1 := by simpa only [map_mul, map_sub, map_one] using n v
  have this (v) := exists_top_row ((big v).lt_or_eq'.imp_right fun e => ⟨e, p v ((l.unit v).1 e)⟩) (n v)
  choose p q e i j using this
  obtain ⟨P, P1, P2⟩ : ∃ P, arch P = 1 ∧ ∀ v, ev v P = p v := ⟨mkAdele 1 p (.of_forall fun v => sub_one_le_iff.1 (le (i v))), arch_mkAdele .., fun _ => rfl⟩
  obtain ⟨Q, Q1, Q2⟩ : ∃ Q, arch Q = 0 ∧ ∀ v, ev v Q = q v := ⟨mkAdele 0 q (.of_forall fun v => le (j v)), arch_mkAdele .., fun _ => rfl⟩
  obtain ⟨k, d, r, t⟩ : ∃ k : GA F, k.det = 1 ∧ k.1 = !![P, Q; withArch 0 (y 0), withArch 1 (y 1)] ∧ k⁻¹.1 = k.1.adjugate :=
    ⟨Matrix.SpecialLinearGroup.toGL ⟨!![P, Q; withArch 0 (y 0), withArch 1 (y 1)], by apply Adele.ext <;> simp [P1, P2, Q2, e]⟩,
      Matrix.SpecialLinearGroup.coeToGL_det _, rfl, rfl⟩
  refine ⟨k, mem_congruence.2 ⟨Units.ext (Matrix.ext ?_), fun v => mem_localLevel_top.2 ?_⟩, d, by rw [r]; rfl, ?_⟩
  · simp [r, P1, Q1]
  · simp only [← map_inv, Matrix.GeneralLinearGroup.map_apply, t, r]
    simp [P2, Q2, le (j v), le (m v), sub_one_le_iff.1 (le (i v)), sub_one_le_iff.1 (le (n v))]
  · simp [r, mem_integral, P2, Q2, i, j, m, n, -norm_mul]

theorem zeta_primitive (χ s) (d : Decays H C) (o : Smooth H b C) (l : Large S b) (p : y ∈ primitive S) (m : b.1 * y 0 ∈ integral F)
    (n : b.1 * (y 1 - 1) ∈ integral F) {u : (mixedSpace F)ˣ} (e : u.1 = arch (y 1)) :
    zeta H χ s (ofRow y) = power χ (s - 1) (archIdele u) ^ 2 * zeta H χ s (lowerGL (withArch (u⁻¹.1 * arch (y 0)) 0)) := by
  obtain ⟨k, c, t, r, i⟩ := exists_congruent_row l p m n
  have := zeta_ofRow (g := diagonalGL (archIdele u)⁻¹ (archIdele u) * (lowerGL (withArch (u⁻¹.1 * arch (y 0)) 0) * k)) χ d.1 s (by simp [t])
  rw [zeta_diagonal χ d.1, zeta_right χ fun g => o.right g c i, div_inv_eq_mul, QuotientGroup.mk_mul, map_mul, ← sq] at this
  rw [← this, row_diagonal_mul]
  have a (i j) : arch (k.1 i j) = (1 : Matrix _ _ (mixedSpace F)) i j := congr($((mem_congruence.1 c).1).1 i j)
  congr 2
  ext1 j; fin_cases j <;> apply Adele.ext <;> simp [Matrix.vecMul, dotProduct, r, a, ← e]

theorem integral_basic_mul (h z : mixedSpace F → ℂ) (a : Idele F) :
    ∫ x, inorm a * Tate.basic h (a.1 * x) * z (arch x) = (covol F : ℂ)⁻¹ * ∫ u, h u * z (arch a⁻¹.1 * u) := by
  have e (x) : Tate.basic h (a.1 * x) * z (arch x) = Tate.basic (fun u => h u * z (arch a⁻¹.1 * u)) (a.1 * x) := by
    simp only [Tate.basic, ← map_mul, a.inv_mul_cancel_left, ite_mul, zero_mul]
  simp only [mul_assoc, e]
  rw [integral_const_mul, Tate.integral_idele_mul, Complex.real_smul, Complex.ofReal_inv, mul_inv_cancel_left₀ (mod_cast (inorm_pos a).ne')]
  simpa [Tate.transform₁, Tate.basic] using Tate.transform₁_basic (fun u => h u * z (arch a⁻¹.1 * u)) 0

theorem of_test_ne_zero {h k : mixedSpace F → ℂ} (n : test h k a b y ≠ 0) :
    (a.1 * y 0 ∈ integral F ∧ h (arch (a.1 * y 0)) ≠ 0) ∧ b.1 * (y 1 - 1) ∈ integral F ∧ k (arch (b.1 * (y 1 - 1))) ≠ 0 :=
  ⟨ite_ne_right_iff.1 (right_ne_zero_of_mul (left_ne_zero_of_mul n)), ite_ne_right_iff.1 (right_ne_zero_of_mul (right_ne_zero_of_mul n))⟩

theorem plain_test (h k : mixedSpace F → ℂ) (p : ∀ v ∉ S, ‖ev v a.1‖ = 1) (q : ∀ v ∉ S, ‖ev v b.1‖ = 1) : Plain S (test h k a b) := by
  refine ⟨fun n v o => ?_, fun y v o l => ?_⟩
  · simpa [p v o, q v o, sub_one_le_iff] using And.intro ((of_test_ne_zero n).1.1 v) ((of_test_ne_zero n).2.1 v)
  have m (i) : (pnorm v : ℝ)⁻¹ * ‖ev v (y i)‖ ≤ 1 := (mul_le_of_le_one_left (norm_nonneg _) (Nat.cast_inv_le_one _)).trans (l i)
  have A : a.1 * ((primeIdele v).1 * y 0) ∈ integral F ↔ a.1 * y 0 ∈ integral F := forall_congr' fun w => by
    obtain rfl | e := eq_or_ne w v
    exacts [by simp [p w o, l, m], by simp [ev_primeIdele_ne e]]
  have B : b.1 * ((primeIdele v).1 * y 1 - 1) ∈ integral F ↔ b.1 * (y 1 - 1) ∈ integral F := forall_congr' fun w => by
    obtain rfl | e := eq_or_ne w v
    exacts [by simp [q w o, l, m, sub_one_le_iff], by simp [ev_primeIdele_ne e]]
  simp only [test, Tate.basic, Pi.smul_apply, smul_eq_mul, A, B, map_mul, map_sub, arch_primeIdele, one_mul]

theorem integral_test {h k : 𝓢(mixedSpace F, ℂ)} (c : HasCompactSupport h) (d : HasCompactSupport k) (p : ∀ v ∉ S, ‖ev v a.1‖ = 1)
    (q : ∀ v ∉ S, ‖ev v b.1‖ = 1) (z : mixedSpace F → mixedSpace F → ℂ) (o : Continuous z.uncurry) :
    double S 1 1 * ∫ y in primitive S, test h k a b y * z (arch (y 0)) (arch (y 1 - 1)) =
      (covol F : ℂ)⁻¹ ^ 2 * ∫ x, k x * ∫ u, h u * z (arch a⁻¹.1 * u) (arch b⁻¹.1 * x) := by
  have i : Integrable fun y => test h k a b y * z (arch (y 0)) (arch (y 1 - 1)) := by
    obtain ⟨D, l⟩ := (IsCompact.prod c d).exists_bound_of_continuousOn (f := fun p => z (arch a⁻¹.1 * p.1) (arch b⁻¹.1 * p.2)) (by fun_prop)
    have r := (bruhat_test h k a b).1
    refine (r.integrable.norm.mul_const D).mono' (r.continuous.mul (by fun_prop)).aestronglyMeasurable (.of_forall fun y => ?_)
    by_cases n : test h k a b y = 0
    · simp [n]
    have := l (_, _) ⟨subset_tsupport _ (of_test_ne_zero n).1.2, subset_tsupport _ (of_test_ne_zero n).2.2⟩
    simp only [← map_mul, Units.inv_mul_cancel_left] at this
    grw [norm_mul, this]
  have m := (volume_preserving_finTwoArrow (Adele F)).symm
  rw [← integral_eq_primitive le_rfl (plain_test h k p q) i fun v => .of_forall fun y => by simp [power_apply], ← m.integral_comp']
  refine (integral_prod_symm _ (m.integrable_comp_of_integrable i)).trans ?_
  change ∫ x, ∫ u, inorm a * Tate.basic h (a.1 * u) * (inorm b * Tate.basic k (b.1 * (x - 1))) * z (arch u) (arch (x - 1)) = _
  rw [← integral_add_right_eq_self _ 1]
  have this (x) : ∫ u, inorm a * Tate.basic h (a.1 * u) * (inorm b * Tate.basic k (b.1 * x)) * z (arch u) (arch x) =
      (covol F : ℂ)⁻¹ * (inorm b * Tate.basic k (b.1 * x) * ∫ u, h u * z (arch a⁻¹.1 * u) (arch x)) := by
    simp only [mul_right_comm _ (inorm b * _ : ℂ) (z _ _)]
    rw [integral_mul_const, integral_basic_mul h (z · (arch x))]; ring
  simp only [add_sub_cancel_right, this]
  rw [integral_const_mul, integral_basic_mul k fun x => ∫ u, h u * z (arch a⁻¹.1 * u) x, sq, mul_assoc]

end Automorphic.Rankin
