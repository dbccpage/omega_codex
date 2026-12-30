import Gln.GaussianModel.RankTwo.Automorphic.Vectors.UnipotentConvolution

noncomputable section
namespace Automorphic.Standard
open NumberField Topology GaussianFoundations.Ideles RankTwoForms.Statement ComplexConjugate Tate Vectors FourierTransform
open MeasureTheory hiding integral
open Matrix.GeneralLinearGroup (map upperRightHom)
open mixedEmbedding (mixedSpace)
open scoped ContDiff Matrix.Norms.Operator Classical SchwartzMap
variable {F : Type} [Field F] [NumberField F] {f : Eigenform F} {R : Space f} {S : Finset (Place F)} {φ : Fn F} {x : Adele F}

theorem exists_kernel (V : 𝓢(mixedSpace F, ℂ)) : ∃ k : 𝓢(mixedSpace F, ℂ), ∀ y, ∫ x, k x * 𝐞 (tr (y * x)) = V y := by
  let e := toEuclidean (E := mixedSpace F)
  let A := (InnerProductSpace.toDual ℝ _).symm.toLinearMap ∘ₗ LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    ((LinearMap.mul ℝ (mixedSpace F)).compr₂ tr.toLinearMap).compl₂ e.symm.toLinearMap
  have inn (x y) : inner ℝ (A x) (e y) = tr (y * x) := by simp [A, mul_comm]
  let B := (A.linearEquivOfInjective ((injective_iff_map_eq_zero _).2 fun x z => by rw [← sum_tr_smul x]; simp [← inn, z]) (by simp)).toContinuousLinearEquiv
  let U := V.compCLMOfContinuousLinearEquiv ℂ e.symm
  obtain ⟨c, eq⟩ : ∃ c : NNReal, volume = c • Measure.map B volume := ⟨_, Measure.isAddLeftInvariant_eq_smul ..⟩
  refine ⟨(c : ℝ) • (𝓕 U).compCLMOfContinuousLinearEquiv ℂ B, fun y => ?_⟩
  rw [show V y = (𝓕⁻ (𝓕 U) : 𝓢(_, ℂ)) (e y) by simp [U], SchwartzMap.fourierInv_coe, Real.fourierInv_eq, eq, integral_smul_nnreal_measure,
    (show MeasurableEmbedding B from B.toHomeomorph.measurableEmbedding).integral_map, NNReal.smul_def, ← integral_smul]
  congr with x; simp [B, inn, Circle.smul_def]; ring

def Local (S : Finset (Place F)) (x : Adele F) : Prop := arch x = 0 ∧ ∀ v ∉ S, ev v x = 0

structure Base (R : Space f) (φ : Fn F) : Prop where
  has : R.Has ∅ φ
  right (g) {k} : k ∈ congruence f.level → φ (g * k) = φ g

def translates (R : Space f) (S : Finset (Place F)) : Submodule ℂ (Fn F) := .span ℂ {φ' | ∃ x φ, Local S x ∧ Base R φ ∧ rightBy (upperRightHom x) φ = φ'}

theorem Base.upper (b : Base R φ) (l : Local S x) : R.Has S (rightBy (upperRightHom x) φ) :=
  (b.has.mono S.empty_subset).right fun v n _ => by rw [map_upper, l.2 v n, AddChar.map_zero_eq_one]; exact one_mem _

theorem has_of_mem (m : φ ∈ translates R S) : R.Has S φ := (Submodule.span_le (p := R.vectors S)).2 (by rintro _ ⟨x, φ, l, b, rfl⟩; exact b.upper l) m

theorem W_translate (m : IsVector f S φ) (x y) : W (rightBy (upperRightHom x) φ) (diagonalGL y 1) = psi (y.1 * x) * W φ (diagonalGL y 1) := by
  rw [W_rightBy, rightBy_apply, diagonalGL_mul_upper, m.W_upper, inv_one, mul_one]

theorem isOpen_psi (a : arch x = 0) (c) : IsOpen {y | psi (y * x) = c} := isOpen_iff_mem_nhds.2 fun y (m : _ = _) => by
  filter_upwards [(isOpen_integral.preimage ((continuous_sub_right y).mul_const x)).mem_nhds (x := y) (by simp)] with w (h : (w - y) * x ∈ integral F)
  rw [← m, ← div_eq_one, ← psi.map_sub_eq_div, ← sub_mul, psi_finite (by simp [a]) h]

theorem translate_mem (m : φ ∈ translates R S) (l : Local S x) : rightBy (upperRightHom x) φ ∈ translates R S := by
  induction m using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨z, φ, k, b, rfl⟩ := m
    exact Submodule.subset_span ⟨x + z, φ, by simp +contextual [Local, l.1, l.2, k.1, k.2], b, by rw [AddChar.map_add_eq_mul, rightBy_mul]⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  | smul c _ _ a => rw [map_smul]; exact Submodule.smul_mem _ c a

theorem exists_step (m : φ ∈ translates R S) (l : Local S x) (c : ℂ) :
    ∃ φ' ∈ translates R S, ∀ y, W φ' (diagonalGL y 1) = (psi (y.1 * x) - c) * W φ (diagonalGL y 1) := by
  have e (T : Fn F →L[ℂ] Fn F) (a b g) : T (a - c • b) g = T a g - c * T b g := by simp
  exact ⟨_, sub_mem (translate_mem m l) (Submodule.smul_mem _ c m), fun y => by rw [e, W_translate (has_of_mem m).1, sub_mul]⟩

theorem exists_finite_cutoff (b : Base R φ) (S) (z : Adele F) {r : Place F → ℝ} (p : ∀ v, 0 < r v) : ∃ φ' ∈ translates R S, ∃ h : Adele F → ℝ, 0 ≤ h ∧ h z ≠ 0 ∧
    ∀ y, W φ' (diagonalGL y 1) = h y.1 * W φ (diagonalGL y 1) ∧ (W φ' (diagonalGL y 1) ≠ 0 → ∀ v ∈ S, ‖ev v (y.1 - z)‖ < r v) := by
  obtain ⟨N, n, le⟩ := b.has.le_envelope (isCompact_singleton (x := 1))
  obtain ⟨C, -, le⟩ := le 0
  obtain ⟨d, -, e⟩ := exists_idele (F := F) (fun _ => N) (by simp [n]) (eventually_norm_nat F n)
  have o : IsOpen (⋂ v ∈ S, {y | ‖ev v (y - z)‖ < r v}) := isOpen_biInter_finset fun v _ => isOpen_lt (by fun_prop) continuous_const
  obtain ⟨T, cover⟩ := (((isCompact_cube (r := 0)).image (continuous_const_mul d⁻¹.1)).diff o).elim_finite_subcover
    (fun i : {i : Adele F × Circle // Local S i.1 ∧ psi (z * i.1) ≠ i.2} => {y | psi (y * i.1.1) = i.1.2})
    (fun i => isOpen_psi i.2.1.1 _) fun y m => by
      obtain ⟨v, s, l⟩ : ∃ v ∈ S, r v ≤ ‖ev v (y - z)‖ := by simpa using m.2
      obtain ⟨a, ne⟩ := exists_psi_adeleAt_ne v
      refine Set.mem_iUnion.2 ⟨⟨(adeleAt v (a / ev v (y - z)), psi (y * adeleAt v (a / ev v (y - z)))),
        ⟨by simp, fun w n => ev_adeleAt_ne (ne_of_mem_of_not_mem s n).symm _⟩, .symm ?_⟩, by simp⟩
      rwa [← div_ne_one, ← psi.map_sub_eq_div, ← sub_mul, mul_adeleAt, mul_div_cancel₀ _ (norm_pos_iff.1 ((p v).trans_le l))]
  obtain ⟨φ', m, eq⟩ : ∃ φ' ∈ translates R S, ∀ y, W φ' (diagonalGL y 1) = (∏ i ∈ T, Complex.normSq (psi (y.1 * i.1.1) - i.1.2) : ℝ) * W φ (diagonalGL y 1) := by
    refine T.induction ⟨φ, Submodule.subset_span ⟨0, φ, by simp [Local], b, by simp only [AddChar.map_zero_eq_one, rightBy_one]⟩, by simp⟩ fun i T n ⟨_, m, e⟩ => ?_
    obtain ⟨_, m, e'⟩ := exists_step m i.2.1 i.1.2
    obtain ⟨φ', m, e''⟩ := exists_step m (x := -i.1.1) (by simpa [Local] using i.2.1) (conj i.1.2)
    refine ⟨φ', m, fun y => ?_⟩
    rw [e'', e', e, Finset.prod_insert n, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self, mul_neg, psi.map_neg_eq_inv, Circle.coe_inv_eq_conj, map_sub]; ring
  refine ⟨φ', m, fun y => ∏ i ∈ T, Complex.normSq (psi (y * i.1.1) - i.1.2), fun _ => Finset.prod_nonneg fun _ _ => Complex.normSq_nonneg _,
    Finset.prod_ne_zero_iff.2 fun i _ => (map_ne_zero _).2 (sub_ne_zero.2 (Circle.coe_injective.ne i.2.2)), fun y => ⟨eq y, not_imp_comm.1 fun far => ?_⟩⟩
  replace le := le 1 rfl y
  by_cases int : N * y.1 ∈ integral F; swap
  · simpa [eq, envelope, int] using Or.inr le
  obtain ⟨i, m, h⟩ := Set.mem_iUnion₂.1 (cover (a := withArch 0 y.1) ⟨⟨_, ⟨by simp, fun v => by simpa [e] using int v⟩, d.inv_mul_cancel_left _⟩, by simpa using far⟩)
  rw [eq, Finset.prod_eq_zero m (by rw [← h.out, show withArch 0 y.1 * i.1.1 = y.1 * i.1.1 by apply Adele.ext <;> simp [i.2.1.1]]; simp)]; simp

theorem weyl_eq (m : IsVector f S φ) (y g) : φ (diagonalGL y 1 * g) = f.ω y * φ (diagonalGL y⁻¹ 1 * weylGL * g) := by
  rw [← m.left weylGL, ← m.central, map_weylGL]; simp only [← mul_assoc]
  congr 2; ext : 1; simp

def Small (A : ℝ) (n : ℕ) (M : ℝ) (φ : Fn F) : Prop := ∀ y x,
  ‖φ (diagonalGL y 1 * archGL (upperRightHom x))‖ ≤ M * (1 + ‖x‖) ^ n * Real.exp (-A * |pos (y : Class F)|)

theorem exists_small (m : IsVector f S φ) {A : ℝ} (p : 0 ≤ A) : ∃ n, ∃ M ≥ 0, Small A n M φ := by
  obtain ⟨C, c, n, le⟩ := m.decay_arch (Set.toFinite {1, weylGL}).isCompact p
  refine ⟨2 * n, C * 2 ^ (2 * n), by positivity, fun y x => ?_⟩
  have u (x : mixedSpace F) : ‖(upperRightHom x).1‖ ≤ 2 * (1 + ‖x‖) := by
    have : ‖(1 : mixedSpace F)‖ ≤ 1 := norm_le_iff_normAtPlace.2 (by simp)
    grw [norm_mat_le]; simp; linarith [norm_nonneg x]
  have : stretch (archGL (upperRightHom x)) ^ n ≤ 2 ^ (2 * n) * (1 + ‖x‖) ^ (2 * n) := by
    grw [stretch, map_inv, arch_archGL, ← AddChar.map_neg_eq_inv, u, u, norm_neg, ← sq, ← pow_mul, mul_pow]
  replace le (k m y) := le k m 0 y (upperRightHom x)
  simp only [AddChar.map_zero_eq_one, one_mul, inorm_eq_exp, ← Real.exp_mul] at le
  grw [mul_assoc C, ← this]
  obtain e | e := abs_choice (pos (y : Class F))
  · grw [weyl_eq m, norm_mul, le _ (.inr rfl), e]; simp [mul_comm]
  · simpa only [mul_one, e, mul_comm (-A)] using le 1 (.inl rfl) y

theorem exists_multiplier {V : mixedSpace F → ℂ} (d : ContDiff ℝ ∞ V) (c : HasCompactSupport V) (A n) : ∃ C ≥ 0, ∀ {S φ}, R.Has S φ → ∃ φ', R.Has S φ' ∧
    (∀ y, W φ' (diagonalGL y 1) = V (arch y.1) * W φ (diagonalGL y 1)) ∧ (Base R φ → S = ∅ → Base R φ') ∧ ∀ M ≥ 0, Small A n M φ → Small A n (C * M) φ' := by
  obtain ⟨k, e⟩ := exists_kernel (c.toSchwartzMap d)
  have i : Integrable fun x => (1 + ‖x‖) ^ n * ‖k x‖ := by
    simp only [add_pow, Finset.sum_mul]
    exact integrable_finsetSum _ fun j _ => ((k.integrable_pow_mul _ (n - j)).mul_const (n.choose j)).congr (.of_forall fun _ => by ring)
  refine ⟨∫ x, (1 + ‖x‖) ^ n * ‖k x‖, by positivity, fun {S φ} m => ?_⟩
  obtain ⟨φ', m', p, -, q⟩ := m.convolve k.continuous.aestronglyMeasurable (k.integrable_pow_mul _)
  refine ⟨φ', m', fun y => by rw [q, e]; rfl, fun b s => ⟨s ▸ m', fun g h l => ?_⟩, fun M _ s y x => ?_⟩
  · simp only [p, mul_assoc, ← archGL_comm (mem_congruence.1 l).1]; simp only [← mul_assoc, b.right _ l]
  rw [p, mul_assoc, mul_assoc, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (i.mul_const _) (.of_forall fun z => ?_)
  grw [mul_assoc, ← map_mul, ← AddChar.map_add_eq_mul, norm_mul, s y,
    show 1 + ‖x + z‖ ≤ (1 + ‖x‖) * (1 + ‖z‖) by nlinarith [norm_add_le x z, norm_nonneg x, norm_nonneg z], mul_pow]
  linarith

end Automorphic.Standard
