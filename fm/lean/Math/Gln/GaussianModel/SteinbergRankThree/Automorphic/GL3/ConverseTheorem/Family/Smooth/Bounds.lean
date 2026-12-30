import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Smooth.SmoothnessComparison

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory ComplexConjugate Topology Filter
open scoped ContDiff

variable {k : Type} [Field k] [NumberField k] {n r d d' : ℕ} {φ φ' : G k n → ℂ} {A A' : ℝ} {ι : Type*}

open Calculus

theorem Tame.norm_le (h : Tame d A φ) (g) : ‖φ g‖ ≤ A := h [] (by simp [words]) g
theorem Tame.nonneg (h : Tame d A φ) : 0 ≤ A := (norm_nonneg _).trans (h.norm_le 1)
theorem Tame.mono (h : Tame d A φ) (hd : d' ≤ d) (hA : A ≤ A') : Tame d' A' φ :=
  fun L hL g => (h L ⟨hL.1.trans hd, hL.2⟩ g).trans hA

theorem Tame.smul (h : Tame d A φ) (c : ℂ) : Tame d (‖c‖ * A) (c • φ) := fun L hL g => by
  rw [derivs_smul]; exact norm_mul_le_of_le le_rfl (h L hL g)

theorem Tame.add (h : Tame d A φ) (h' : Tame d A' φ') (s : IsSmooth φ) (s' : IsSmooth φ') : Tame d (A + A') (φ + φ') :=
  fun L hL g => by rw [derivs_add s s']; exact norm_add_le_of_le (h L hL g) (h' L hL g)

theorem Tame.sub (h : Tame d A φ) (h' : Tame d A' φ') (s : IsSmooth φ) (s' : IsSmooth φ') : Tame d (A + A') (φ - φ') :=
  fun L hL g => by rw [derivs_sub s s']; exact norm_sub_le_of_le (h L hL g) (h' L hL g)

theorem tame_sum {s : Finset ι} {f : ι → G k n → ℂ} {A : ι → ℝ} (h : ∀ i ∈ s, Tame d (A i) (f i)) (sm : ∀ i ∈ s, IsSmooth (f i)) :
    Tame d (∑ i ∈ s, A i) (∑ i ∈ s, f i) := fun L hL g => by
  rw [derivs_sum sm, Finset.sum_apply]; exact norm_sum_le_of_le _ fun i hi => h i hi L hL g

theorem Tame.mul_of_fixed (h : Tame d A φ) {χ : G k n → ℂ} (hχ : ∀ g a, χ (g * atInfinity a) = χ g) (le : ∀ g, ‖χ g‖ ≤ A') :
    Tame d (A' * A) (χ * φ) := fun L hL g => by
  rw [derivs_mul_of_fixed L hχ]; exact norm_mul_le_of_le (le g) (h L hL g)

theorem Tame.left (h : Tame d A φ) (a) : Tame d A fun g => φ (a * g) := fun L hL g => by
  rw [derivs_left]; exact h L hL _

theorem Tame.right_of_finite (h : Tame d A φ) {a : G k n} (ha : infPart a = 1) : Tame d A (right a φ) := fun L hL g => by
  rw [derivs_right_of_finite L ha]; exact h L hL _

theorem Tame.derivs (h : Tame (d + d') A φ) {L} (hL : L ∈ words n d') : Tame d A (derivs L φ) := fun L' hL' g => by
  rw [← derivs_append]
  exact h _ ⟨by simpa using add_le_add hL'.1 hL.1, List.forall_mem_append.2 ⟨hL'.2, hL.2⟩⟩ g

theorem Calculus.derivs_map_smul (M : ℝ) (L : List (Lie n)) : derivs (L.map (M • ·)) φ = (M : ℂ) ^ L.length • derivs L φ := by
  induction L with
  | nil => simp
  | cons X L ih => rw [List.map_cons, derivs_smul_cons, derivs_cons, ih, derivs_smul, smul_smul, ← pow_succ']; rfl

theorem Tame.norm_derivs_le (h : Tame d A φ) {L : List (Lie n)} (hL : L.length ≤ d) {M : ℝ} (hM : 0 ≤ M)
    (le : ∀ X ∈ L, ∀ i j, ‖X i j‖ ≤ M) (g) : ‖Adelic.derivs L φ g‖ ≤ M ^ L.length * A := by
  have e : (L.map (M⁻¹ • ·)).map (M • ·) = L := by
    rw [List.map_map]
    refine (List.map_congr_left fun X hX => ?_).trans L.map_id
    obtain rfl | ne := eq_or_ne M 0
    · ext i j; simpa [eq_comm] using le X hX i j
    · simp [ne]
  have := derivs_map_smul (φ := φ) M (L.map (M⁻¹ • ·))
  rw [e] at this
  rw [this]
  refine norm_mul_le_of_le (by simp [abs_of_nonneg hM]) (h _ ⟨by simpa, List.forall_mem_map.2 fun X hX i j => ?_⟩ g)
  simpa [abs_of_nonneg hM] using inv_mul_le_one_of_le₀ (le X hX i j) hM

theorem Calculus.exists_entries_le (L : List (Lie n)) : ∃ M : ℝ, 1 ≤ M ∧ ∀ X ∈ L, ∀ i j, ‖X i j‖ ≤ M :=
  ((eventually_ge_atTop 1).and (L.finite_toSet.eventually_all.2 fun _ _ =>
    eventually_all.2 fun _ => eventually_all.2 fun _ => eventually_ge_atTop _)).exists

theorem exists_tame_diffOp (Z : List (Lie n) →₀ ℂ) (hZ : ∀ L ∈ Z.support, L.length ≤ d') :
    ∃ C > 0, ∀ (d A) (φ : G k n → ℂ), IsSmooth φ → Tame (d + d') A φ → Tame d (C * A) (diffOp Z φ) := by
  choose M one le using exists_entries_le (n := n)
  refine ⟨max 1 (∑ L ∈ Z.support, ‖Z L‖ * M L ^ L.length), by positivity, fun d A φ sm h => ?_⟩
  refine (tame_sum (A := fun L => ‖Z L‖ * (M L ^ L.length * A)) (fun L hL => Tame.smul ?_ _)
    fun L _ => (sm.derivs L).smul _).mono le_rfl ?_
  · have pos : 0 < M L := one_pos.trans_le (one L)
    have := (h.derivs (L := L.map ((M L)⁻¹ • ·)) ⟨by simpa using hZ L hL, List.forall_mem_map.2 fun X hX i j => by
      simpa [abs_of_pos pos] using inv_mul_le_one_of_le₀ (le L X hX i j) pos.le⟩).smul ((M L : ℂ) ^ (L.map ((M L)⁻¹ • ·)).length)
    rw [← derivs_map_smul] at this
    simpa [Function.comp_def, pos.ne', abs_of_pos pos] using this
  · simp only [← mul_assoc, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) h.nonneg

def Calculus.letter (a : Fin n × Fin n × Bool) : Lie n := .single a.1 a.2.1 (if a.2.2 then 1 else .I)

theorem Calculus.sum_letter (X : Lie n) :
    ∑ a, (if a.2.2 then (X a.1 a.2.1).re else (X a.1 a.2.1).im) • letter a = X := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, letter, Matrix.smul_single, ← Matrix.single_add]
  simpa using (Matrix.matrix_eq_sum_single X).symm

theorem Calculus.letter_injective : Function.Injective (letter (n := n)) := by
  rintro ⟨i, j, b⟩ ⟨i', j', b'⟩ h
  have := congr($h i j)
  simp only [letter, Matrix.single_apply] at this
  split_ifs at this <;> simp_all [Complex.ext_iff]

theorem exists_finset_words (n d : ℕ) : ∃ s : Finset (List (Lie n)), ↑s ⊆ words n d ∧ ∀ φ : G k n → ℂ, IsSmooth φ →
    ∀ L ∈ words n d, ∀ g, ‖derivs L φ g‖ ≤ ∑ L' ∈ s, ‖derivs L' φ g‖ := by
  classical
  induction d with
  | zero => exact ⟨{[]}, by simp [words], fun φ _ L hL g => by simp [show L = [] by simpa using hL.1]⟩
  | succ d ih =>
    obtain ⟨s, sub, le⟩ := ih
    refine ⟨insert [] ((s ×ˢ .univ).image fun p => p.1 ++ [letter p.2]), ?_, fun φ sm L hL g => ?_⟩
    · simp only [Finset.coe_insert, Set.insert_subset_iff, Finset.coe_image, Set.image_subset_iff]
      refine ⟨by simp [words], fun p hp => ?_⟩
      have := sub (Finset.mem_product.1 hp).1
      refine ⟨by simpa using this.1, List.forall_mem_append.2 ⟨this.2, List.forall_mem_singleton.2 fun i j => ?_⟩⟩
      simp only [letter, Matrix.single_apply]
      split_ifs <;> simp
    rw [Finset.sum_insert (by simp), Finset.sum_image fun p _ q _ e => Prod.ext_iff.2 (by
      simpa only [List.append_singleton_inj, letter_injective.eq_iff] using e), Finset.sum_product]
    obtain rfl | ⟨L, X, rfl⟩ := L.eq_nil_or_concat'
    · exact le_add_of_nonneg_right (by positivity)
    rw [derivs_append]
    refine le_add_of_nonneg_of_le (norm_nonneg _) ((le _ (sm.derivs _) L
      ⟨by simpa using hL.1, fun Y hY => hL.2 Y (by simp [hY])⟩ g).trans (Finset.sum_le_sum fun L' _ => ?_))
    rw [← sum_letter X, derivs_sum_cons sm, derivs_sum fun _ _ => sm.derivs _, Finset.sum_apply]
    refine norm_sum_le_of_le _ fun a _ => ?_
    rw [derivs_smul_cons, derivs_smul, derivs_append, Pi.smul_apply, norm_smul, Complex.norm_real]
    refine mul_le_of_le_one_left (norm_nonneg _) (le_trans ?_ (hL.2 X (by simp) a.1 a.2.1))
    split_ifs
    exacts [Complex.abs_re_le_norm _, Complex.abs_im_le_norm _]

theorem tame_of_bounded (sm : IsSmooth φ) (h : ∀ L, ∃ A, ∀ g, ‖derivs L φ g‖ ≤ A) (d) : ∃ A, Tame d A φ := by
  obtain ⟨s, -, le⟩ := exists_finset_words (k := k) n d
  choose A hA using h
  exact ⟨∑ L ∈ s, A L, fun L hL g => (le φ sm L hL g).trans (Finset.sum_le_sum fun L _ => hA L g)⟩

theorem tame_of_compactMod (sm : IsSmooth φ) {H : Subgroup (G k n)} (cpt : CompactMod H φ)
    (inv : ∀ u ∈ H, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ g, φ (u * g) = c * φ g) (d) : ∃ A, Tame d A φ := by
  obtain ⟨C, hC, sub⟩ := cpt
  obtain ⟨U, cU, hU⟩ := exists_compact_mem_nhds (1 : G k n)
  refine tame_of_bounded sm (fun L => ?_) d
  obtain ⟨A, hA⟩ := (hC.mul cU).exists_bound_of_continuousOn (sm.continuous L).continuousOn
  refine ⟨max A 0, fun g => ?_⟩
  by_cases z : derivs L φ g = 0
  · simp [z]
  obtain ⟨x, hx, ne⟩ := mem_closure_iff_nhds.1 (support_derivs_subset isClosed_closure subset_closure L z) _
    ((continuous_inv.mul_const g).tendsto' g 1 (by simp) hU)
  obtain ⟨u, hu, mem⟩ := sub x ne
  obtain ⟨c, one, hc⟩ := inv u hu
  exact le_max_of_le_left (by simpa [mul_assoc, derivs_left_eq hc, one] using hA _ (Set.mul_mem_mul mem (show x⁻¹ * g ∈ U from hx)))

theorem _root_.AutomorphicGLn.Statement.Adelic.IsSmooth.norm_sub_le (h : IsSmooth φ) {X : Lie n} {g : G k n} {t : ℝ}
    (le : ∀ s ∈ Set.uIcc 0 t, ‖derivs [X] φ (g * flow X s)‖ ≤ A) : ‖φ (g * flow X t) - φ g‖ ≤ A * |t| := by
  simpa using (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (h.hasDerivAt X g s).hasDerivWithinAt) le Set.left_mem_uIcc Set.right_mem_uIcc

open scoped Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false

theorem exists_lipschitz (n : ℕ) : ∃ C > 0, ∀ (A ε : ℝ) (φ : G k n → ℂ) (a : GL (Fin n) ℂ), IsSmooth φ → Tame 1 A φ → 0 ≤ ε →
    (∀ i j, ‖(a.1 - 1) i j‖ ≤ ε) → ∀ g, ‖φ (g * atInfinity a) - φ g‖ ≤ C * A * ε := by
  have : ∀ᶠ x : Lie n in 𝓝 1, IsUnit x ∧ ∀ i j, ‖Ring.inverse x i j‖ ≤ 2 := by
    refine Eventually.and (Units.nhds (1 : GL (Fin n) ℂ)) (eventually_all.2 fun i => eventually_all.2 fun j => ?_)
    refine ((continuous_id.matrix_elem i j).continuousAt.comp
      (NormedRing.inverse_continuousAt (1 : GL (Fin n) ℂ))).norm.eventually_le_const ?_
    by_cases e : i = j <;> simp [e]
  obtain ⟨δ, hδ, ball⟩ := Metric.eventually_nhds_iff_ball.1 this
  refine ⟨2 * n + 2 * n / δ + 1, by positivity, fun A ε φ a sm h hε le g => ?_⟩
  have hA := h.nonneg
  have op {x : Lie n} (h : ∀ i j, ‖x i j‖ ≤ ε) : ‖x‖ ≤ n * ε := by
    lift ε to NNReal using hε
    rw [Matrix.linfty_opNorm_def]
    norm_cast
    exact Finset.sup_le fun i _ => by simpa using Finset.sum_le_card_nsmul .univ (fun j => ‖x i j‖₊) ε fun j _ => h i j
  obtain big | small := le_or_gt δ (n * ε)
  · calc _ ≤ A + A := norm_sub_le_of_le (h.norm_le _) (h.norm_le _)
      _ = 2 / δ * A * δ := by field_simp; ring
      _ ≤ 2 / δ * A * (n * ε) := by gcongr
      _ = (0 + 2 * n / δ + 0) * A * ε := by ring
      _ ≤ _ := by gcongr <;> positivity
  have good (t : ℝ) (ht : t ∈ Set.Icc 0 1) := ball _ ((convex_ball (1 : Lie n) δ).add_smul_sub_mem (Metric.mem_ball_self hδ)
    (y := a.1) (mem_ball_iff_norm.2 ((op le).trans_lt small)) ht)
  have der (t ht) := (differentiableAt_near sm g (good t ht).1.unit).hasFDerivAt.comp_hasDerivAt_of_eq t
    (((hasDerivAt_id t).smul_const (a.1 - 1)).const_add 1) rfl
  have := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun t => near φ g (1 + t • (a.1 - 1))) (C := n * (2 * ε) * A)
    (f' := fun t => fderiv ℝ (near φ g) (1 + t • (a.1 - 1)) ((1 : ℝ) • (a.1 - 1)))
    (fun t ht => (der t ht).hasDerivWithinAt) fun t ht => by
    obtain ⟨⟨u, hu⟩, inv⟩ := good t (Set.Ico_subset_Icc_self ht)
    rw [← hu, Ring.inverse_unit] at inv
    rw [← hu, one_smul, ← u.mul_inv_cancel_left (a.1 - 1), fderiv_near sm, ← pow_one (n * (2 * ε))]
    refine h.norm_derivs_le (L := [_]) le_rfl (by positivity) (List.forall_mem_singleton.2 fun i j => ?_) _
    exact (norm_sum_le_of_le _ fun l _ => norm_mul_le_of_le (inv i l) (le l j)).trans (by simp)
  have e : near φ g 1 = φ g := by simpa using near_val (φ := φ) g 1
  calc _ ≤ n * (2 * ε) * A := by simpa [e] using this
    _ = (2 * n + 0 + 0) * A * ε := by ring
    _ ≤ _ := by gcongr <;> positivity

end AutomorphicGLn.Family
