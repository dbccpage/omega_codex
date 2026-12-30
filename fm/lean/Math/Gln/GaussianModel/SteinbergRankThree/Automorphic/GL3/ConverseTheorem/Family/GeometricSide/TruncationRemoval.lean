import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.InitialEstimates
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.CoreDecomposition
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.FlickerUnfolding

noncomputable section
namespace AutomorphicGLn.Family.GeometricSide₂
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic NumberField MeasureTheory Filter Matrix Module

variable {k : Type} [Field k] [NumberField k] {n r s m : ℕ}
  {p₀ K : ℕ} {ψ : AddChar (Adele k) Circle} {f : G k n → ℂ} {ℓ : ℕ → ℝ} {M X ε : ℝ}

def shearMean (e : r + (m + 1) = n) (f : G k n → ℂ) (g : G k n) : ℂ :=
  ∫ y, orbitSum (MirabolicSubgroup₄ k n) f (shear e y * g) ∂cellMeasure k m r

theorem exists_shear_mul (e : r + (m + 1) = n) (y) (h : G k r) (x) : ∃ x', ∀ g, shear e y * block e h x g = block e h x' g :=
  ⟨_, fun g => by rw [shear, block_mul, one_mul, one_mul]⟩

variable [IsImaginaryQuadratic k]

theorem norm_cell_le {φ : (Fin m → Fin r → Adele k) → ℂ} {A : ℝ} (h : ∀ y, ‖φ y‖ ≤ A) : ‖∫ y, φ y ∂cellMeasure k m r‖ ≤ A := by
  simpa using norm_integral_le_of_norm_le_const (μ := cellMeasure k m r) (.of_forall h)

namespace Setting
variable (S : Setting p₀ ψ K f ℓ M X ε) (e : r + (m + 1) = n) {h : G k r}
include S

theorem mean_quotient {i} (top : shortSpan (M * ℓ i) h = ⊤) {x g} (ne : shearMean e f (block e h x g) ≠ 0) :
    g ∈ box k (m + 1) (X ^ 2) := by
  obtain ⟨y, hy⟩ := exists_ne_zero_of_integral_ne_zero ne
  obtain ⟨x', eq⟩ := exists_shear_mul e y h x
  exact S.quotient e top (eq g ▸ hy)

theorem piece {t u i : ℕ} (e' : t + (u + 1) = m + 1) (e'' : r + t + (u + 1) = n) {A : ℝ} (hA : 0 ≤ A)
    (T : Truncated f ℓ M e'' A) (top : shortSpan (M * ℓ i) h = ⊤) {h' : G k t}
    (top' : ∀ y, shortSpan (M * ℓ (r + t - 1)) (block rfl h y h') = ⊤) (x x') :
    ‖∫ g in long k (u + 1) (ℓ (r + t)), shearMean e f (block e h x (block e' h' x' g)) * weight r (block e' h' x' g) * weight t g
      ∂mirabolicQuotMeasure k (u + 1)‖ ≤ (X ^ (2 * n + 2)) ^ r * A := by
  have := S.X_pos
  by_cases! zero : ∀ g, shearMean e f (block e h x (block e' h' x' g)) = 0
  · simp only [zero, zero_mul, integral_zero, norm_zero]
    positivity
  obtain ⟨g₀, ne⟩ := zero
  have ex (y) : ∃ a b, ∀ g, Family.shear e y * block e h x (block e' h' x' g) = block e'' (block rfl h a h') b g := by
    obtain ⟨x₁, eq⟩ := exists_shear_mul e y h x
    simpa only [eq] using block_block e e' e'' h x₁ h' x'
  choose a b eq using ex
  have this (g) : shearMean e f (block e h x (block e' h' x' g)) * weight r (block e' h' x' g) * weight t g = weight r h' *
      ∫ y, orbitSum (MirabolicSubgroup₄ k n) f (Family.shear e y * block e h x (block e' h' x' g)) * weight (r + t) g ∂cellMeasure k m r := by
    rw [integral_mul_const, weight_block, weight_add, shearMean]
    ring
  simp only [this]
  rw [integral_const_mul, integral_integral_swap]
  · refine norm_mul_le_of_le (norm_weight_le (by positivity) (S.le_absDet e' (by omega) (S.mean_quotient e top ne)))
      (norm_cell_le fun y => ?_)
    simpa only [eq] using T _ (top' (a y)) (b y)
  · obtain ⟨B, hB⟩ := S.bounded
    refine ((S.integrable_box (B * X ^ (r + t))).restrict.comp_fst _).mono'
      ((S.continuous.comp (by fun_prop)).mul (continuous_weight _).fst').aestronglyMeasurable (.of_forall fun p => ?_)
    exact S.le_indicator (fun ne => S.quotient e'' (top' _) (eq p.2 p.1 ▸ ne)) (hB _)

theorem mean_sub_le (hr : 1 ≤ r) (hK : r ≤ K) (top : shortSpan (M * ℓ (r - 1)) h = ⊤) (x) :
    ‖∫ g in long k (m + 1) (ℓ r), (shearMean e f (block e h x g) - orbitSum (MirabolicSubgroup₄ k n) f (block e h x g)) * weight r g
      ∂mirabolicQuotMeasure k (m + 1)‖ ≤ (mirabolicQuotMeasure k (m + 1)).real (box k (m + 1) (X ^ 2)) * (ε * X ^ r) := by
  have := S.X_pos
  have := S.nonneg
  rw [← smul_eq_mul, ← integral_indicator_const _ (measurableSet_box _)]
  refine (norm_integral_le_of_norm_le (S.integrable_box _).restrict ?_).trans
    (setIntegral_le_integral (S.integrable_box _) (.of_forall (Set.indicator_nonneg fun _ _ => by positivity)))
  filter_upwards [ae_restrict_of_ae ae_real, ae_restrict_mem (measurableSet_long _)] with g re lo
  refine S.le_indicator (fun ne => ?_) ?_
  · by_cases zero : orbitSum (MirabolicSubgroup₄ k n) f (block e h x g) = 0
    exacts [S.mean_quotient e top (by rwa [zero, sub_zero] at ne), S.quotient e top zero]
  · have := norm_cell_le (S.shear r m e hr hK h top g re lo x)
    rwa [integral_sub (integrable_cellMeasure ?_) (integrable_const _), integral_const, probReal_univ, one_smul] at this
    exact S.continuous.comp (by fun_prop)

end Setting

theorem exists_shearMean (hψ : IsChar p₀ ψ) (e : r + (m + 1) = n) : ∃ c : ℝ, 0 < c ∧ ∀ f : G k n → ℂ, IsCompactWhittaker ψ f →
    ∀ h x g, shearMean e f (block e h x g) * weight r g = c * orbitSum (MirabolicSubgroup₄ k (m + 1)) (reduced e f (x (.last m)) h) g := by
  obtain ⟨c, pos, H⟩ := integral_orbitSum_shear hψ e
  refine ⟨c, pos, fun f hf h x g => ?_⟩
  rw [shearMean, H f hf, mul_assoc, orbitSum, ← tsum_mul_right]
  refine congrArg _ (tsum_congr fun a => ?_)
  rw [reduced, absDet_mul, absDet_of_mem_global a.out.2.1, one_mul, weight]

theorem eventually_truncated (hψ : IsChar p₀ ψ) (K : ℕ) (e : r + (m + 1) = n) (hr : 1 ≤ r) :
    ∀ᶠ C : ℕ in atTop, ∀ (f : G k n → ℂ) ℓ M X ε, Setting p₀ ψ K f ℓ M X ε → C ≤ M → Truncated f ℓ M e (X ^ C * ε) := by
  induction m using Nat.strong_induction_on generalizing r with | _ m ih
  obtain ⟨C₀, ih⟩ := (eventually_splittings (n := n) fun r' m' e' => eventually_all.2 fun lt =>
    eventually_all.2 fun h => ih m' lt (r := r') e' h).exists
  obtain ⟨C₁, one₁, cut⟩ := exists_cutting k (m + 1) (by omega)
  obtain ⟨C₂, vol⟩ := exists_volume_box k (m + 1) (by omega)
  obtain ⟨c, c0, hc⟩ := exists_shearMean hψ e
  obtain ⟨c', c0', hc'⟩ := integral_orbitSum_mirabolic hψ (m + 1)
  choose L oneL lift using exists_lift k
  have big (a : ℝ) : ∀ᶠ C : ℕ in atTop, a ≤ C := tendsto_natCast_atTop_atTop.eventually_ge_atTop a
  filter_upwards [(eventually_all_finite (Set.finite_Iic n)).2 fun i _ => big (L i * C₁), big (c * c'),
    eventually_ge_atTop (2 * C₁ + ((2 * n + 2) * r + C₀) + 2 * C₂ + r + 2)] with C hL hcc hC f ℓ M X ε S hM h top x
  have X0 := S.X_pos
  have X1 := S.one_le_X
  have M0 := S.M_pos
  have ε0 := S.nonneg
  by_cases! hK : K < r
  · have this (g) : orbitSum (MirabolicSubgroup₄ k n) f (block e h x g) = 0 := by_contra fun ne =>
      hK.not_ge ((le_finrank_shortSpan_block (mul_pos M0 (S.ℓ_pos _)).le e top x g).trans (S.rank _ _ ne))
    simp only [this, zero_mul, integral_zero, norm_zero]
    positivity
  obtain ⟨y, hf⟩ := S.test
  have eq := hc f hf.compactWhittaker h x
  have whit := isWhittaker_reduced e hf.whittaker (x (.last m)) h
  have cont := continuous_reduced e hf.compactWhittaker (x (.last m)) h
  have cpt := compactMod_reduced e hf.support (x (.last m)) h
  have fix := fixed_real_reduced e hf.real (x (.last m)) h
  obtain ⟨int, total⟩ := hc' _ whit cont cpt fix
  replace int : Integrable (fun g => shearMean e f (block e h x g) * weight r g) (mirabolicQuotMeasure k (m + 1)) := by
    simp only [eq]
    exact int.const_mul _
  replace total : ‖∫ g, shearMean e f (block e h x g) * weight r g ∂mirabolicQuotMeasure k (m + 1)‖ ≤ X ^ 1 * ε := by
    simp only [eq, mirabolicQuotMeasure]
    rw [integral_const_mul, total, ← mul_assoc]
    refine norm_mul_le_of_le ?_ (S.period r m e hr hK h top _)
    simpa [abs_of_pos c0, abs_of_pos c0'] using (hcc.trans hM).trans S.le
  have sup {g} {A : ℝ} (le : ‖shearMean e f (block e h x g)‖ ≤ A) : ‖shearMean e f (block e h x g) * weight r g‖ ≤ A * X ^ r := by
    have := (norm_nonneg _).trans le
    exact (S.le_indicator (S.mean_quotient e top) le).trans (Set.indicator_le_self' (fun _ _ => by positivity) g)
  have up {s n'} (e : r + s = n') (le : n' ≤ n) {i x g} {v : Fin n' → k}
      (mem : (fun i => v (split e (.inr i))) ∈ shortSpan (C₁ * ℓ (r + i)) g) : v ∈ shortSpan (M * ℓ (r + i)) (block e h x g) := by
    have := S.ℓ_pos (r + i)
    refine shortSpan_mono ?_ _ (lift n' r s e h x g _ (by positivity) (top_mono top ?_) v mem)
    · grw [← mul_assoc, hL n' le, hM]
    · exact ((S.ladder r hr hK).trans (S.mono (by omega))).trans (le_mul_of_one_le_left this.le (by exact_mod_cast one₁))
  have rest := cut (X ^ 2) (S.two_le_pow two_ne_zero) (fun i => ℓ (r + i)) (fun _ _ h => S.mono (by omega)) (S.ℓ_pos _)
    ((S.ℓ_le _).trans (S.le_one _)) ((X ^ (2 * n + 2)) ^ r * (X ^ C₀ * ε)) (fun g => shearMean e f (block e h x g) * weight r g)
    (by positivity) (by simpa only [eq] using (continuous_orbitSum _ cpt cont).measurable.const_mul _)
    (S.bounded.elim fun A hA => ⟨_, fun g _ => sup (norm_cell_le fun _ => hA _)⟩)
    (fun γ hγ g => by
      simp only [eq]
      rw [orbitSum_mul (whit.isPeriodic hψ) (rationalGL_mem_global_inf_mirabolic hγ)])
    (fun a ha g => by simp only [eq, orbitSum_right _ g a, fix a ha])
    (fun g _ ne => S.mean_quotient e top (left_ne_zero_of_mul ne))
    (fun g _ mem => by
      refine (sup (A := ε) (norm_cell_le fun y => ?_)).trans ?_
      · obtain ⟨x', eq⟩ := exists_shear_mul e y h x
        refine eq g ▸ S.inside _ _ (up e le_rfl (i := m + 1) ?_)
        convert mem using 2 with i
        exact if_congr (by rw [val_split_inr]; omega) rfl rfl
      · rw [mul_comm]
        gcongr
        exacts [le_self_pow₀ X1 (by omega), le_mul_of_one_le_left ε0 (one_le_pow₀ X1)])
    (fun t u e' ht h' _ top' x' _ => S.piece e e' (by omega) (by positivity)
      (ih _ u _ (by omega) (by omega) f ℓ M X ε S (le_trans (by exact_mod_cast by omega) hM)) top
      (fun y => Submodule.eq_top_iff'.2 fun v => Nat.add_sub_assoc ht r ▸ up rfl (by omega) (top'.ge Submodule.mem_top)) x x')
  have diff := S.mean_sub_le e hr hK top x
  simp only [sub_mul] at diff
  rw [integral_sub int.restrict (S.integrable e top x).restrict, Measure.real] at diff
  grw [ENNReal.toReal_le_of_le_ofReal (by positivity) (vol _ (S.two_le_pow two_ne_zero))] at diff
  rw [← integral_add_compl (measurableSet_long (ℓ r)) int] at total
  have small {a : ℕ} (h : a + 2 ≤ C) : X ^ a * ε ≤ X ^ C * ε / 4 := by
    have := pow_le_pow_right₀ X1 h
    grw [← this, pow_add, ← pow_le_pow_left₀ zero_le_two S.two_le_X 2]
    linarith
  have key {a b c : ℂ} {E : ℝ} (h₁ : ‖a + b‖ ≤ E / 4) (h₂ : ‖b‖ ≤ E / 4) (h₃ : ‖a - c‖ ≤ E / 4) : ‖c‖ ≤ E := by
    linarith [norm_le_add_norm_add a b, norm_le_insert a c, norm_nonneg b]
  exact key (total.trans (small (by omega)))
    (rest.trans (le_of_eq_of_le (by ring) (small (a := 2 * C₁ + ((2 * n + 2) * r + C₀)) (by omega))))
    (diff.trans (le_of_eq_of_le (by ring) (small (a := 2 * C₂ + r) (by omega))))

end AutomorphicGLn.Family.GeometricSide₂
