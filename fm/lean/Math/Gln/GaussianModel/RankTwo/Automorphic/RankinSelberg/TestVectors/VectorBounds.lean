import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.TestVectors.EulerUnramifiedComputation
import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.TestVectors.FiniteCutoff
import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.TestVectors.ArchimedeanCutoff
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Iwasawa

noncomputable section
namespace Automorphic.Rankin
open NumberField Topology ComplexConjugate GaussianFoundations.Ideles RankTwoForms.Statement
open Filter hiding map map_mul map_inv map_one map_add map_smul map_zero map_sub map_neg
open MeasureTheory hiding integral
open Matrix.GeneralLinearGroup (map upperRightHom)
open mixedEmbedding (mixedSpace)
open Vectors (Fn W IsVector rightBy)
open Tate (psi different tr)
open scoped Classical
open scoped FourierTransform
variable {F : Type} [Field F] [NumberField F] {f : Eigenform F} {R : Vectors.Space f} {S : Finset (Place F)} {φ : Fn F}

theorem exists_mem_shell (m : IsVector f S φ) (l : ∀ v ∉ S, ¬v.asIdeal ∣ f.level) {y} (n : W φ (diagonalGL y 1) ≠ 0) :
    ∃ y ∈ shell S, W φ (diagonalGL y 1) ≠ 0 := by
  obtain ⟨T, h⟩ : ∃ T : Finset (Place F), ∀ v ∉ S, v ∉ T → ‖ev v (different F * y).1‖ = 1 :=
    ⟨(eventually_cofinite.1 (eventually_unit (different F * y))).toFinset, fun v _ h => by rw [Set.Finite.mem_toFinset] at h; exact not_not.1 h⟩
  induction T using Finset.induction generalizing y with
  | empty => exact ⟨y, fun v a => h v a (by simp), n⟩
  | insert v T _ ih =>
    by_cases a : v ∈ S
    · exact ih n fun w p q => h w p (by grind)
    have i : map (ev v) (1 : GA F) ∈ localLevel v ⊤ := by simp
    have q : (1 : ℝ) < pnorm v := mod_cast one_lt_pnorm v
    obtain ⟨k, e⟩ := exists_norm_eq_zpow ((different F * y).isUnit.map (ev v)).ne_zero
    obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat (a := k) (not_lt.1 fun p => n (by simpa using m.W_eq_zero a (l v a) i ((one_lt_zpow₀ q p).trans_eq e.symm)))
    obtain ⟨y, rfl⟩ := mul_right_surjective (primeIdele v ^ k) y
    have u : ‖ev v (different F * y).1‖ = 1 := by
      rw [← mul_assoc, Units.val_mul, map_mul, norm_mul] at e
      exact (mul_eq_right₀ (b := ((pnorm v : ℝ) ^ k)⁻¹) (by positivity)).1 (by simpa using e)
    refine ih (y := y) (fun z => ?_) fun w p q => ?_
    · simpa [z, n, v.ne_bot, Ideal.absNorm_eq_zero_iff] using m.step a (l v a) i u k
    obtain rfl | ne := eq_or_ne w v
    · exact u
    simpa [ev_primeIdele_ne ne] using h w p (by simp [ne, q])

theorem exists_vector_at (m : R.Has S φ) (l : ∀ v ∉ S, ¬v.asIdeal ∣ f.level) {y e} (n : W φ (diagonalGL y 1) ≠ 0) (s : e ∈ shell S) :
    ∃ φ, R.Has S φ ∧ W φ (diagonalGL e 1) ≠ 0 := by
  obtain ⟨y, t, n⟩ := exists_mem_shell m.1 l n
  obtain ⟨y, rfl⟩ := mul_left_surjective e y
  refine ⟨rightBy (diagonalGL y 1) φ, m.right fun v a _ => ?_, by simpa [Vectors.W_rightBy, diagonalGL_mul] using n⟩
  have := t v a
  rw [← mul_assoc, Units.val_mul, map_mul, norm_mul, s v a, one_mul] at this
  rw [map_diagonalGL, mem_localLevel_top, diagonalGL_inv]; simp [this, -Valued.toNormedField.norm_le_one_iff]

variable (F) in
theorem exists_corner_le : ∃ r, ∀ g : GA F, (∀ i, g.1 1 i ∈ cube F 1) → ∀ k ∈ maxCompact F, (g * k).1 1 1 ∈ cube F r := by
  have c (i : Fin 2) := ((isCompact_maxCompact (F := F)).image (Units.continuous_val.matrix_elem i 1)).exists_bound_of_continuousOn continuous_arch.continuousOn
  choose r b using c
  refine ⟨1 * r 0 + 1 * r 1, fun g h k i => ?_⟩
  have t (j) : g.1 1 j * k.1 j 1 ∈ small F 1 (1 * r j) :=
    mul_mem_small (small_one.ge (h j)) ⟨b j _ ⟨k, i, rfl⟩, fun v => (mem_localLevel_top.1 ((mem_maxCompact.1 i).2 v)).1 j 1⟩
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, ← small_one]
  exact add_mem_small (t 0) (t 1)

theorem exists_cusp_le (m : IsVector f S φ) (A : ℕ) : ∃ C, ∀ g : GA F, (∀ i, g.1 1 i ∈ cube F 1) → ‖φ g‖ * inorm g.det ^ A ≤ C := by
  obtain ⟨C, p, l⟩ := m.decay isCompact_maxCompact A.cast_nonneg
  obtain ⟨r, b⟩ := exists_corner_le F
  refine ⟨C * (r ^ Module.finrank ℚ F) ^ (2 * A), fun g h => ?_⟩
  obtain ⟨x, a, d, k, i, e, q⟩ := exists_iwasawa g
  have : d.1 ∈ cube F r := by
    have := b g h _ (inv_mem i)
    rw [q, mul_inv_cancel_right] at this; simpa using this
  obtain ⟨y, rfl⟩ := mul_left_surjective d a
  have le := inorm_le this ∅
  have u := inorm_pos y
  have := inorm_pos d
  rw [show g = diagonalGL d d * (upperRightHom x * diagonalGL y 1 * k) by
    rw [q, ← mul_assoc, ← mul_assoc, diagonalGL_comm, mul_assoc _ (diagonalGL d d), diagonalGL_mul, mul_one], m.central]
  simp only [norm_mul, Circle.norm_coe, map_mul, det_diagonalGL, det_upper, e, one_mul, mul_one, Finset.prod_empty] at le ⊢
  grw [l k i, ← le, Real.rpow_neg u.le, Real.rpow_natCast]
  apply le_of_eq; field_simp; ring

theorem exists_large_level {𝔫 : Ideal (𝓞 F)} (h : ∀ v ∉ S, ¬v.asIdeal ∣ 𝔫) : ∃ b, Large S b ∧ arch b.1 = 1 ∧ ∀ v, ‖ev v b.1‖⁻¹ ≤ absAt v 𝔫 := by
  obtain ⟨b, a, e⟩ := exists_idele (fun v => ev v (primeIdele v).1 ^ if v ∈ S then multiplicity v.asIdeal 𝔫 + 1 else 0)
    (fun v => pow_ne_zero _ ((primeIdele v).isUnit.map (ev v)).ne_zero) (S.eventually_cofinite_notMem.mono fun v n => by simp [n])
  refine ⟨b⁻¹, ⟨⟨by simp [a], fun v => ?_⟩, fun v => ?_⟩, by simpa [a, -Units.inv_mul] using congr(arch $b.inv_mul), fun v => ?_⟩ <;>
    simp only [inv_inv, ev_inv, norm_inv, inv_eq_one, e, norm_pow, norm_ev_primeIdele]
  · exact (strictAnti_inv_pnorm v).antitone (Nat.zero_le _)
  · exact ((strictAnti_inv_pnorm v).injective.eq_iff (b := 0)).trans (by simp)
  split_ifs with i
  exacts [(strictAnti_inv_pnorm v).antitone (Nat.le_succ _), (absAt_eq_one (h v i)).ge]

theorem one_le_ev {m : Idele F} (h : m⁻¹.1 ∈ cube F 1) (v) : 1 ≤ ‖ev v m.1‖ :=
  (inv_le_one₀ (norm_pos_iff.2 (m.isUnit.map (ev v)).ne_zero)).1 (by simpa only [ev_inv, norm_inv] using h.2 v)

theorem exists_cut_vector (h : R.Has S φ) (l : ∀ v ∉ S, ¬v.asIdeal ∣ f.level) {μ : mixedSpace F → ℂ} (cont : Continuous μ)
    (int : ∀ n : ℕ, Integrable fun x => ‖x‖ ^ n * ‖μ x‖) (e : Adele F) : ∃ C b, Large S b ∧ ∀ {S' m}, S ⊆ S' → Large S' m → ∃ φ', R.Has S' φ' ∧
      Decays (fun g => φ' g * conj (φ g)) C ∧ Smooth (fun g => φ' g * conj (φ g)) (b * m ^ 2) C ∧ ∀ y, W φ' (diagonalGL y 1) =
        if (different F).1 * (m.1 * (y.1 - e)) ∈ integral F then (∫ x, μ x * 𝐞 (tr (arch (m.1 * (y.1 - e)) * x))) * W φ (diagonalGL y 1) else 0 := by
  obtain ⟨K, conv⟩ := exists_convolution h cont int
  choose D dec using exists_cusp_le h.1
  obtain ⟨𝔫, -, n, E⟩ := h.level
  obtain ⟨b, B, ab, lev⟩ := exists_large_level fun v a => mt (n v a) (l v a)
  let M (N) := ∑ n ∈ .range (N + 1), |K n|
  refine ⟨fun N => max (K 0 * D N) (M N * M N * 2 ^ N), b, B, fun {S' m} sub L => ?_⟩
  let c : (mixedSpace F)ˣ := m.map (arch (K := F)).toMonoidHom
  obtain ⟨G, φ₂, h₂, G₂, fix, W₂⟩ := conv c (arch e) L.inv.1
  obtain ⟨φ₁, mean, W₁⟩ := exists_orbit_mean h₂.1 m.1 e
  have fin {x} (i : x ∈ cube F 0) : map arch (upperRightHom (m.1 * x)) = 1 := by
    rw [map_upper, map_mul, norm_le_zero_iff.1 i.1, mul_zero, AddChar.map_zero_eq_one]
  have le {x} (i : x ∈ cube F 0) (v) : ‖ev v (m.1 * x)‖ ≤ ‖ev v m.1‖ := by grw [map_mul, norm_mul, i.2 v, mul_one]
  have h₁ : R.Has S' φ₁ := mean _ ((R.vectors S').restrictScalars ℝ).convex fun x i z => ((h₂.mono sub).right fun v a _ => by
    rw [map_upper]; exact upper_mem_localLevel ((le i v).trans (by simp [(L.unit v).2 a]))).smul _
  have G₁ : Gentle K c φ₁ := mean _ convex_gentle fun x i => G₂.right (fin i)
  refine ⟨φ₁, h₁, ⟨⟨fun γ g => by rw [h₁.1.left, h.1.left], fun z g => ?_⟩, φ₁.continuous.mul φ.continuous.star, fun A g i => ?_⟩,
    ⟨fun g k i a => ?_, fun N g u => ?_⟩, fun y => by rw [W₁, W₂, map_mul arch, map_sub]; rfl⟩
  · rw [h₁.1.central, h.1.central, map_mul, mul_mul_mul_comm, Complex.mul_conj']; simp
  · rw [norm_mul, RCLike.norm_conj, mul_assoc]
    exact le_max_of_le_left (mul_le_mul (G₁.le g) (dec A g i) (by have := inorm_pos g.det; positivity) ((norm_nonneg _).trans (G.le g)))
  · rw [mem_congruence] at i
    have key {x} (j : x ∈ cube F 0) : (upperRightHom (m.1 * x))⁻¹ * k * upperRightHom (m.1 * x) ∈ congruence 𝔫 := by
      refine mem_congruence.2 ⟨by simp only [map_mul, map_inv, fin j, i.1, inv_one, mul_one], fun v => ?_⟩
      rw [map_mul, map_mul, map_inv, map_upper]
      have p := one_le_ev L.inv v
      have := one_le_ev B.inv v
      refine conj_mem_localLevel (q := 1 / (‖ev v b.1‖ * ‖ev v m.1‖ ^ 2)) (i.2 v) (fun i j => ?_) p (le j v) (Eq.trans_le (by field_simp) (lev v))
      rw [map_sub_one, le_div_iff₀' (by positivity)]
      simpa only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, norm_mul, norm_pow] using a i j v
    rw [E.right g (by simpa [-Matrix.GeneralLinearGroup.upperRightHom_apply] using key (x := 0) ⟨by simp, zero_mem _⟩)]
    congr 1
    refine mean (fun φ => φ (g * k) = φ g) (fun _ p _ q _ _ _ _ _ => by simp [p.out, q.out]) fun x j z => congrArg ((z : ℂ) * ·) ?_
    change φ₂ (g * k * _) = φ₂ (g * _)
    simpa only [mul_assoc, mul_inv_cancel_left] using fix _ (mem_congruence.1 (key j)).1 (E.right · (key j)) (g * upperRightHom (m.1 * x))
  have t {φ} (G : Gentle K c φ) (n) (l : n ≤ N) (t) := (G n g (u * (c ^ 2)⁻¹.1) t).trans (c := M N * ‖u‖ ^ n) <| by
    rw [← Units.val_pow_eq_pow_val, Units.inv_mul_cancel_right]; gcongr
    exact (le_abs_self _).trans (Finset.single_le_sum (fun n _ => abs_nonneg (K n)) (Finset.mem_range_succ_iff.2 l))
  grw [← le_max_right, mul_assoc, ← mul_pow, ← norm_diff_mul_le N (t G₁) (t G) 0]
  have q (j : ℕ) : lowerGL ((b * m ^ 2)⁻¹.1 * withArch (0 + j • u) 0) = archGL (lowerGL ((0 + j • 1 : ℝ) • (u * (c ^ 2)⁻¹.1))) := by
    refine GA.ext ?_ (by simp)
    have : arch (b * m ^ 2)⁻¹.1 = (c ^ 2)⁻¹.1 := congr(($(show (b * m ^ 2).map (arch (K := F)).toMonoidHom = c ^ 2 from Units.ext (by simp [c, ab])))⁻¹.1)
    rw [map_lowerGL, arch_archGL, map_mul, this]; simp [Nat.cast_smul_eq_nsmul]; ring_nf
  simp only [fwdDiff_iter_eq_sum_shift, q, le_refl]

end Automorphic.Rankin
