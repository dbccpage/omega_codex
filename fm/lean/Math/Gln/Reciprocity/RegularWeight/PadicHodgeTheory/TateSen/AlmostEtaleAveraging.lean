import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.PowerExpansions
section

open scoped Matrix Topology
open PadicHodge Matrix Filter

namespace PhiModuleTheory.T
noncomputable section
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime]

namespace AlmostEtaleAveraging
open SmallSequenceLimit FixedMatricesTower NormalizedTraceTwist

theorem exists_nrm (s : Set (Γ p)) (hs : s ∈ 𝓝 (1 : Γ p)) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ U.Normal ∧ (U : Set (Γ p)) ⊆ s := by
  obtain ⟨L, hL⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois _).1 hs
  refine ⟨L.fixingSubgroup, ?_, ?_, hL⟩
  · exact IntermediateField.fixingSubgroup_isOpen L.toIntermediateField
  · exact (InfiniteGalois.normal_iff_isGalois L.toIntermediateField).2 L.isGalois

section
variable {Λ : Type} [NormedCommRing Λ] [NormedAlgebra ℂ_[p] Λ] {σ : Γ p → Λ →+* Λ} {a b : Type}

theorem entriesNormLe_smul₂ [IsUltrametricDist Λ] {x : Λ} {X : Matrix a b Λ} {t s : ℝ} (ht : 0 ≤ t) (hx : ‖x‖ ≤ t)
    (hX : EntriesNormLe₃ s X) : EntriesNormLe₃ (t * s) (x • X) := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul]
  exact (norm_mul_le _ _).trans (mul_le_mul hx (hX i j) (norm_nonneg _) ht)

theorem entriesNormLe_sum₂ [IsUltrametricDist Λ] {ι : Type} (S : Finset ι) (F : ι → Matrix a b Λ) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ i ∈ S, EntriesNormLe₃ s (F i)) : EntriesNormLe₃ s (∑ i ∈ S, F i) := fun i j => by
  rw [Matrix.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hs fun l hl => h l hl i j

theorem map_smul' (g : Λ →+* Λ) (x : Λ) (X : Matrix a b Λ) : (x • X).map g = g x • X.map g := by
  ext i j; simp

theorem map_one' (g : Λ →+* Λ) {n : ℕ} : (1 : Matrix (Fin n) (Fin n) Λ).map g = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

theorem map_act_one (hA : IsIsometricSemilinearAction σ) (X : Matrix a b Λ) : X.map (σ 1) = X := by
  ext i j; simp [hA.one]

theorem map_act_mul (hA : IsIsometricSemilinearAction σ) (g h : Γ p) (X : Matrix a b Λ) :
    X.map (σ (g * h)) = (X.map (σ h)).map (σ g) := by
  ext i j; simp [hA.mul]

theorem isContinuousCocycle_conj {n : ℕ} (hA : IsIsometricSemilinearAction σ) {K : Subgroup (Γ p)} {U : Γ p → Matrix (Fin n) (Fin n) Λ}
    (hU : IsContinuousMatrixOneCocycle σ K U) (M : GL (Fin n) Λ) :
    IsContinuousMatrixOneCocycle σ K (fun g => M⁻¹.val * U g * M.val.map (σ g)) := by
  refine ⟨?_, fun g hg h hh => ?_, ?_⟩
  · simp [hU.one, map_act_one hA]
  · have hP : M.val.map (σ g) * M⁻¹.val.map (σ g) = 1 := by
      rw [← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one']
    simp only [hU.mul g hg h hh, Matrix.map_mul, map_act_mul hA g h]
    have e : M⁻¹.val * U g * M.val.map (σ g) * (M⁻¹.val.map (σ g) * (U h).map (σ g) *
        (M.val.map (σ h)).map (σ g)) = M⁻¹.val * U g * (M.val.map (σ g) * M⁻¹.val.map (σ g)) *
        (U h).map (σ g) * (M.val.map (σ h)).map (σ g) := by simp only [mul_assoc]
    rw [e, hP, mul_one]
    simp only [mul_assoc]
  · have c : Continuous fun x : (K : Set (Γ p)) => U x :=
      continuousOn_iff_continuous_domRestrict.1 hU.cont
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    refine Continuous.matrix_mul (Continuous.matrix_mul continuous_const c) ?_
    refine continuous_matrix fun i j => ?_
    exact (hA.cont _).comp continuous_subtype_val

variable [CompleteSpace Λ] [IsUltrametricDist Λ]

theorem avg_step (h1 : AlmostEtaleDescent p) (hA : IsIsometricSemilinearAction σ) {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {n : ℕ}
    {U : Γ p → Matrix (Fin n) (Fin n) Λ} (hU : IsContinuousMatrixOneCocycle σ (CyclotomicKernelSubgroup₃ H) U) {r ε : ℝ} (hr : 0 ≤ r)
    (hpr : (p : ℝ) * r < 1) (hε : 0 < ε) (sU : ∀ g ∈ CyclotomicKernelSubgroup₃ H, EntriesNormLe₃ r (U g - 1)) :
    ∃ M : GL (Fin n) Λ, EntriesNormLe₃ (p * r) (M.val - 1) ∧ EntriesNormLe₃ (p * r) (M⁻¹.val - 1) ∧
      ∀ g ∈ CyclotomicKernelSubgroup₃ H, EntriesNormLe₃ ε (M⁻¹.val * U g * M.val.map (σ g) - 1) := by
  classical
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hn1 := hA.nrm
  obtain ⟨ε', hε', hεp⟩ : ∃ ε' : ℝ, 0 < ε' ∧ (p : ℝ) * ε' = ε :=
    ⟨ε / p, by positivity, by field_simp⟩
  have hnear : ∀ᶠ g in 𝓝[(CyclotomicKernelSubgroup₃ H : Set (Γ p))] (1 : Γ p), ∀ i j, ‖(U g - 1) i j‖ < ε' := by
    rw [eventually_all]; intro i
    rw [eventually_all]; intro j
    have c : ContinuousWithinAt (fun g => U g i j) (CyclotomicKernelSubgroup₃ H : Set (Γ p)) 1 :=
      ((continuous_apply_apply i j).continuousAt.comp_continuousWithinAt
        (hU.cont 1 (Subgroup.one_mem _)))
    have t := (Metric.tendsto_nhds.1 c) ε' hε'
    filter_upwards [t] with g hg
    rw [hU.one, dist_eq_norm] at hg
    exact hg
  rw [eventually_nhdsWithin_iff] at hnear
  obtain ⟨U', oU, nU, sub⟩ := exists_nrm _ hnear
  obtain ⟨S, α, hS, hun, hα, hfix, hsum⟩ := h1 H U' hH oU nU
  obtain ⟨A, hAd⟩ : ∃ A : Γ p → Λ, A = fun x => algebraMap ℂ_[p] Λ ((x α : Qp p) : ℂ_[p]) := ⟨_, rfl⟩
  have nA : ∀ x, ‖A x‖ ≤ p := fun x => by
    rw [hAd]
    change ‖algebraMap ℂ_[p] Λ ((x α : Qp p) : ℂ_[p])‖ ≤ p
    rw [norm_algebraMap, PadicComplex.norm_extends, norm_gal]
    exact (mul_le_of_le_one_right (norm_nonneg _) hn1).trans hα
  have sumA : ∑ s ∈ S, A s = 1 := by
    have e : ∑ s ∈ S, ((s α : Qp p) : ℂ_[p]) = 1 := by
      simp only [PadicComplex.coe_eq]
      rw [← map_sum, hsum, map_one]
    simp only [hAd]
    rw [← map_sum, e, map_one]
  obtain ⟨F, hFd⟩ : ∃ F : Γ p → Matrix (Fin n) (Fin n) Λ, F = fun x => A x • U x := ⟨_, rfl⟩
  obtain ⟨M0, hM0⟩ : ∃ M0, M0 = ∑ s ∈ S, F s := ⟨_, rfl⟩
  have m1 : M0 - 1 = ∑ s ∈ S, A s • (U s - 1) := by
    simp only [hM0, hFd, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sumA, one_smul]
  have s1 : EntriesNormLe₃ (p * r) (M0 - 1) := by
    rw [m1]
    exact entriesNormLe_sum₂ _ _ (by positivity) fun s hs => entriesNormLe_smul₂ hp.le (nA s) (sU s (hS s hs))
  have hr1 : r ≤ 1 := by nlinarith
  obtain ⟨M, hM, hMi⟩ := gl_near hn1 (by positivity) hpr s1
  have hMv : M.val = M0 := by rw [hM]; abel
  refine ⟨M, by rw [hMv]; exact s1, hMi, fun g hg => ?_⟩
  have hf : ∀ s ∈ S, ∃ t, t ∈ S ∧ t⁻¹ * (g * s) ∈ U' := fun s hs =>
    (hun (g * s) ((CyclotomicKernelSubgroup₃ H).mul_mem hg (hS s hs))).exists
  choose! f fS fU using hf
  have inj : Set.InjOn f (S : Set (Γ p)) := fun s hs t ht e => by
    have a1 := fU s hs
    have a2 := fU t ht
    rw [← e] at a2
    have a3 := U'.mul_mem (U'.inv_mem a1) a2
    rw [show (((f s)⁻¹ * (g * s))⁻¹ * ((f s)⁻¹ * (g * t))) = s⁻¹ * t by group] at a3
    exact (hun t (hS t ht)).unique ⟨hs, a3⟩ ⟨ht, by simp⟩
  have img : S.image f = S := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.2 fun s hs => fS s hs) (by rw [Finset.card_image_of_injOn inj])
  have e1 : ∑ s ∈ S, F (f s) = M0 := by
    rw [hM0, ← Finset.sum_image (f := F) inj, img]
  have e2 : U g * M0.map (σ g) = ∑ s ∈ S, A (g * s) • U (g * s) := by
    have e3 : M0.map (σ g) = ∑ s ∈ S, (F s).map (σ g) := by
      ext i j; simp [Matrix.sum_apply, hM0]
    rw [e3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [hU.mul g hg s (hS s hs), hFd]
    simp only [map_smul', Matrix.mul_smul]
    congr 1
    rw [hAd]
    simp only [hA.alg, σC_coe]
    rfl
  have key : EntriesNormLe₃ (p * ε') (U g * M0.map (σ g) - M0) := by
    rw [e2, ← e1, ← Finset.sum_sub_distrib]
    refine entriesNormLe_sum₂ _ _ (by positivity) fun s hs => ?_
    obtain ⟨u, hud⟩ : ∃ u, u = (f s)⁻¹ * (g * s) := ⟨_, rfl⟩
    have huU : u ∈ U' := hud ▸ fU s hs
    have hfs := hS _ (fS s hs)
    have huH : u ∈ CyclotomicKernelSubgroup₃ H := by
      rw [hud]
      exact (CyclotomicKernelSubgroup₃ H).mul_mem ((CyclotomicKernelSubgroup₃ H).inv_mem hfs) ((CyclotomicKernelSubgroup₃ H).mul_mem hg (hS s hs))
    have egs : g * s = f s * u := by rw [hud]; group
    have eA : A (f s * u) = A (f s) := by
      rw [hAd]
      simp only [AlgEquiv.mul_apply, hfix u huH huU]
    have hsm : EntriesNormLe₃ ε' (U u - 1) := fun i j => (sub huU huH i j).le
    have i1 : A (g * s) • U (g * s) - F (f s) =
        A (f s) • (U (f s) * (U u - 1).map (σ (f s))) := by
      rw [egs, eA, hU.mul _ hfs _ huH, hFd, NormalizedTraceTwist.map_sub', map_one', Matrix.mul_sub, Matrix.mul_one, smul_sub]
    rw [i1]
    refine entriesNormLe_smul₂ hp.le (nA _) ?_
    simpa using entriesNormLe_mul₂ zero_le_one hε'.le (entriesNormLe_one_of_sub_one hn1 hr1 (sU _ hfs)) (entriesNormLe_map_of_norm_eq _ (hA.iso _) hsm)
  have i2 : M⁻¹.val * U g * M.val.map (σ g) - 1 = M⁻¹.val * (U g * M.val.map (σ g) - M.val) := by
    have : M⁻¹.val * M.val = 1 := by simp
    rw [mul_sub, this, mul_assoc]
  rw [i2, hMv, ← hεp]
  have := entriesNormLe_mul₂ zero_le_one (by positivity) (entriesNormLe_one_of_sub_one hn1 (le_of_lt (by simpa using hpr : (p : ℝ) * r < 1)) hMi) key
  simpa using this

theorem exists_coboundary_near_one_of_pos (h1 : AlmostEtaleDescent p) (hA : IsIsometricSemilinearAction σ) {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {n : ℕ}
    {U : Γ p → Matrix (Fin n) (Fin n) Λ} (hU : IsContinuousMatrixOneCocycle σ (CyclotomicKernelSubgroup₃ H) U) {r : ℝ} (hr : 0 < r)
    (hpr : (p : ℝ) * r < 1) (sU : ∀ g ∈ CyclotomicKernelSubgroup₃ H, EntriesNormLe₃ r (U g - 1)) :
    ∃ M : GL (Fin n) Λ, EntriesNormLe₃ (p * r) (M.val - 1) ∧ EntriesNormLe₃ (p * r) (M⁻¹.val - 1) ∧
      ∀ h ∈ CyclotomicKernelSubgroup₃ H, U h * M.val.map (σ h) = M.val := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hn1 := hA.nrm
  have hq : ∀ k : ℕ, (1 / 2 : ℝ) ^ k ≤ 1 := fun k => pow_le_one₀ (by norm_num) (by norm_num)
  have hq0 : ∀ k : ℕ, 0 < (1 / 2 : ℝ) ^ k := fun k => by positivity
  let P : ℕ → (Γ p → Matrix (Fin n) (Fin n) Λ) × GL (Fin n) Λ → Prop := fun k x =>
    IsContinuousMatrixOneCocycle σ (CyclotomicKernelSubgroup₃ H) x.1 ∧ (∀ g ∈ CyclotomicKernelSubgroup₃ H, EntriesNormLe₃ (r * (1 / 2) ^ k) (x.1 g - 1)) ∧
      EntriesNormLe₃ (p * r) (x.2.val - 1) ∧ ∀ g ∈ CyclotomicKernelSubgroup₃ H, U g * x.2.val.map (σ g) = x.2.val * x.1 g
  let Q : ℕ → (Γ p → Matrix (Fin n) (Fin n) Λ) × GL (Fin n) Λ →
      (Γ p → Matrix (Fin n) (Fin n) Λ) × GL (Fin n) Λ → Prop := fun k x y =>
    EntriesNormLe₃ (p * r * (1 / 2) ^ k) (y.2.val - x.2.val)
  have hpr0 : 0 ≤ (p : ℝ) * r := by positivity
  have P0 : P 0 (U, 1) := by
    refine ⟨hU, fun g hg => by simpa using sU g hg, ?_, fun g _ => ?_⟩
    · simpa using entriesNormLe_zero₂ hpr0
    · simp
  have step : ∀ k x, P k x → ∃ y, P (k + 1) y ∧ Q k x y := by
    rintro k ⟨V, N⟩ ⟨a1, a2, a3, a4⟩
    have hs : 0 < r * (1 / 2) ^ k := mul_pos hr (hq0 k)
    have hps : (p : ℝ) * (r * (1 / 2) ^ k) ≤ p * r := by
      have := hq k
      nlinarith [mul_pos (by linarith : (0 : ℝ) < p) hr]
    obtain ⟨M, b1, -, b3⟩ := avg_step (ε := r * (1 / 2) ^ (k + 1)) h1 hA hH a1 hs.le
      (hps.trans_lt hpr) (by positivity) a2
    refine ⟨⟨fun g => M⁻¹.val * V g * M.val.map (σ g), N * M⟩,
      ⟨isContinuousCocycle_conj hA a1 M, b3, ?_, fun g hg => ?_⟩, ?_⟩
    · exact entriesNormLe_mul_sub_one hpr0 hpr.le a3 (entriesNormLe_mono₂ b1 hps)
    · have e1 : M.val * M⁻¹.val = 1 := by simp
      simp only [Units.val_mul, Matrix.map_mul]
      rw [← mul_assoc, a4 g hg]
      calc N.val * V g * M.val.map (σ g) = N.val * (M.val * M⁻¹.val) * V g * M.val.map (σ g) := by
            rw [e1, mul_one]
        _ = _ := by simp only [mul_assoc]
    · change EntriesNormLe₃ _ ((N * M).val - N.val)
      have e2 : (N * M).val - N.val = N.val * (M.val - 1) := by
        rw [Units.val_mul, mul_sub, mul_one]
      rw [e2]
      have := entriesNormLe_mul₂ zero_le_one (by positivity) (entriesNormLe_one_of_sub_one hn1 hpr.le a3) b1
      exact entriesNormLe_mono₂ this (le_of_eq (by ring))
  obtain ⟨f, f0, hf⟩ := dep_choice P Q _ P0 step
  obtain ⟨L, hL⟩ := lim_seq (fun k => (f k).2.val) hpr0 (q := 1 / 2) (by norm_num) (by norm_num)
    fun k => (hf k).2
  have sL : EntriesNormLe₃ (p * r) (L - 1) := by
    have := hL 0
    simpa [f0] using this
  obtain ⟨M, hM, hMi⟩ := gl_near hn1 hpr0 hpr sL
  have hMv : M.val = L := by rw [hM]; abel
  refine ⟨M, by rw [hMv]; exact sL, hMi, fun h hh => ?_⟩
  rw [hMv, ← sub_eq_zero]
  refine eq_zero_of_pow (B := p * r) (q := 1 / 2) (by norm_num) (by norm_num) fun k => ?_
  obtain ⟨b1, b2, b3, b4⟩ := (hf k).1
  have hk := hL k
  have hb : 0 ≤ (p : ℝ) * r * (1 / 2) ^ k := by positivity
  have hr1 : r ≤ 1 := by nlinarith
  have i1 : U h * L.map (σ h) - L = U h * (L - (f k).2.val).map (σ h) +
      (f k).2.val * ((f k).1 h - 1) - (L - (f k).2.val) := by
    rw [NormalizedTraceTwist.map_sub', mul_sub, mul_sub, b4 h hh, mul_one]; abel
  rw [i1]
  refine entriesNormLe_sub₂ (entriesNormLe_add₂ ?_ ?_) hk
  · simpa using entriesNormLe_mul₂ zero_le_one hb (entriesNormLe_one_of_sub_one hn1 hr1 (sU h hh)) (entriesNormLe_map_of_norm_eq _ (hA.iso h) hk)
  · have := entriesNormLe_mul₂ zero_le_one (by positivity) (entriesNormLe_one_of_sub_one hn1 hpr.le b3) (b2 h hh)
    refine entriesNormLe_mono₂ this ?_
    have := hq0 k
    nlinarith [mul_pos this hr]

end
end AlmostEtaleAveraging

open SmallSequenceLimit AlmostEtaleAveraging in
theorem multiplicative_H1_of_almostEtaleDescent (p : ℕ) [Fact p.Prime] : AlmostEtaleDescent p → GeneralLinearH1NearOne p := by
  intro h1 Λ _ _ _ _ σ H n U r hA hH hU hr hrp sU
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  rcases hr.eq_or_lt with rfl | hr
  · refine ⟨1, by simpa using entriesNormLe_zero₂ le_rfl, by simpa using entriesNormLe_zero₂ le_rfl, fun h hh => ?_⟩
    have : U h = 1 := by
      rw [← sub_eq_zero]
      ext i j
      simpa using sU h hh i j
    simp [this, map_one']
  · exact exists_coboundary_near_one_of_pos h1 hA hH hU hr (by nlinarith) sU

end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology
open PadicHodge Matrix Filter

namespace PhiModuleTheory.T
noncomputable section
set_option linter.unusedSectionVars false

open SmallSequenceLimit FixedMatricesTower AlmostEtaleAveraging in
theorem additive_H1_of_almostEtaleDescent (p : ℕ) [Fact p.Prime] : AlmostEtaleDescent p → AdditiveH1Vanishing p := by
  intro h1 Λ _ _ _ _ σ H w hA hH hw hco
  have hn1 := hA.nrm
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have om := (CyclotomicKernelSubgroup₃ H).one_mem
  have w1 : w 1 = 0 := by
    have := hco 1 om 1 om
    rw [mul_one, hA.one] at this
    simpa using this
  have hnear : ∀ᶠ g in 𝓝[(CyclotomicKernelSubgroup₃ H : Set (Γ p))] (1 : Γ p), ‖w g‖ < 1 := by
    have t := (Metric.tendsto_nhds.1 (hw 1 om)) 1 one_pos
    filter_upwards [t] with g hg
    rwa [w1, dist_zero_right] at hg
  rw [eventually_nhdsWithin_iff] at hnear
  obtain ⟨U', oU, nU, sub⟩ := exists_nrm _ hnear
  obtain ⟨S, α, hS, hun, -, -, -⟩ := h1 H U' hH oU nU
  obtain ⟨B, hBd⟩ : ∃ B, B = 1 + ∑ s ∈ S, ‖w s‖ := ⟨_, rfl⟩
  have hsum0 : 0 ≤ ∑ s ∈ S, ‖w s‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hB1 : 1 ≤ B := by linarith
  have hB : ∀ h ∈ CyclotomicKernelSubgroup₃ H, ‖w h‖ ≤ B := fun h hh => by
    obtain ⟨s, ⟨hs, hu⟩, -⟩ := hun h hh
    have huH : s⁻¹ * h ∈ CyclotomicKernelSubgroup₃ H := (CyclotomicKernelSubgroup₃ H).mul_mem ((CyclotomicKernelSubgroup₃ H).inv_mem (hS s hs)) hh
    have e : w h = w s + σ s (w (s⁻¹ * h)) := by
      rw [← hco s (hS s hs) _ huH]; simp
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · have : ‖w s‖ ≤ ∑ s ∈ S, ‖w s‖ :=
        Finset.single_le_sum (f := fun s => ‖w s‖) (fun _ _ => norm_nonneg _) hs
      linarith
    · rw [hA.iso]
      exact (sub hu huH).le.trans hB1
  obtain ⟨q, hqd⟩ : ∃ q, q = ‖(p : ℂ_[p])‖ := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := hqd ▸ norm_nonneg _
  have hq1 : q < 1 := hqd ▸ norm_p_lt
  obtain ⟨k, hk⟩ : ∃ k : ℕ, B * q ^ k * (p : ℝ) ^ 2 < 1 := by
    have t : Tendsto (fun k : ℕ => B * q ^ k * (p : ℝ) ^ 2) atTop (𝓝 (B * 0 * (p : ℝ) ^ 2)) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul B).mul_const _
    simp only [mul_zero, zero_mul] at t
    exact (t.eventually (gt_mem_nhds one_pos)).exists
  obtain ⟨π, hπd⟩ : ∃ π, π = algebraMap ℂ_[p] Λ ((p : ℂ_[p]) ^ k) := ⟨_, rfl⟩
  obtain ⟨π', hπd'⟩ : ∃ π', π' = algebraMap ℂ_[p] Λ ((p : ℂ_[p]) ^ k)⁻¹ := ⟨_, rfl⟩
  have nπ : ‖π‖ ≤ q ^ k := by
    rw [hπd, norm_algebraMap, norm_pow, ← hqd]
    exact mul_le_of_le_one_right (pow_nonneg hq0 k) hn1
  have fπ : ∀ g, σ g π = π := fun g => by
    rw [hπd, hA.alg, map_pow, map_natCast]
  have fπ' : ∀ g, σ g π' = π' := fun g => by
    rw [hπd', hA.alg, map_inv₀, map_pow, map_natCast]
  have ππ : π * π' = 1 := by
    rw [hπd, hπd', ← map_mul, mul_inv_cancel₀ (pow_ne_zero _ p_ne_zero), map_one]
  obtain ⟨r, hrd⟩ : ∃ r, r = B * q ^ k := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := hrd ▸ mul_nonneg (by linarith) (pow_nonneg hq0 k)
  have hc : IsContinuousMatrixOneCocycle σ (CyclotomicKernelSubgroup₃ H) (fun g => !![1, π * w g; 0, 1]) := by
    refine ⟨?_, fun g hg h hh => ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [w1]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hco g hg h hh, fπ, mul_add]
      ring
    · refine continuousOn_iff_continuous_domRestrict.2 ?_
      have c : Continuous fun x : (CyclotomicKernelSubgroup₃ H : Set (Γ p)) => w x :=
        continuousOn_iff_continuous_domRestrict.1 hw
      refine continuous_matrix fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp
      all_goals first | exact continuous_const | exact continuous_const.mul c
  have hs : ∀ g ∈ CyclotomicKernelSubgroup₃ H, EntriesNormLe₃ r ((!![1, π * w g; 0, 1] : Matrix (Fin 2) (Fin 2) Λ) - 1) := fun g hg i j => by
    have b : ‖π * w g‖ ≤ r := by
      rw [hrd]
      refine (norm_mul_le _ _).trans ?_
      rw [mul_comm B]
      exact mul_le_mul nπ (hB g hg) (norm_nonneg _) (pow_nonneg hq0 k)
    fin_cases i <;> fin_cases j <;> simp [hr0, b]
  obtain ⟨M, sM, -, hM⟩ := multiplicative_H1_of_almostEtaleDescent p h1 Λ σ H 2 _ r hA hH hc hr0 (by rw [hrd]; exact hk) hs
  have hk' : r * (p : ℝ) ^ 2 < 1 := by rw [hrd]; exact hk
  have hpr : (p : ℝ) * r < 1 := by nlinarith
  obtain ⟨d, hd⟩ : ∃ d, d = M.val 1 1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = M.val 0 1 := ⟨_, rfl⟩
  have nd : ‖1 - d‖ < 1 := by
    have := sM 1 1
    rw [Matrix.sub_apply, Matrix.one_apply_eq, ← hd, norm_sub_rev] at this
    exact this.trans_lt hpr
  obtain ⟨d', dd⟩ : ∃ d', d * d' = 1 := by
    refine ⟨((Units.oneSub (1 - d) nd)⁻¹ : Λˣ).val, ?_⟩
    have e : ((Units.oneSub (1 - d) nd : Λˣ) : Λ) = d := by simp
    nth_rewrite 1 [← e]
    simp
  refine ⟨-(π' * d' * b), fun h hh => ?_⟩
  have m1 := congrFun (congrFun (hM h hh) 1) 1
  have m0 := congrFun (congrFun (hM h hh) 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply] at m0 m1
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, one_mul, zero_mul, zero_add] at m0 m1
  rw [← hd] at m0 m1
  rw [← hb] at m0
  have fd' : σ h d' = d' := by
    have e := congrArg (σ h) dd
    rw [map_mul, m1, map_one] at e
    calc σ h d' = (d * d') * σ h d' := by rw [dd, one_mul]
      _ = d' * (d * σ h d') := by ring
      _ = d' := by rw [e, mul_one]
  rw [m1] at m0
  rw [map_neg, map_mul, map_mul, fπ', fd']
  linear_combination (π' * d') * m0 - w h * d * d' * ππ - w h * dd

end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology
open PadicHodge Matrix Filter

namespace PhiModuleTheory.T
noncomputable section
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime]

namespace DecompletionInduction
open SmallSequenceLimit FixedMatricesTower NormalizedTraceTwist AlmostEtaleAveraging

section
variable {Λ : Type} [NormedCommRing Λ] [NormedAlgebra ℂ_[p] Λ] [CompleteSpace Λ] [IsUltrametricDist Λ]
  {σ : Γ p → Λ →+* Λ} {H : Subgroup (Γ p)} {m n : ℕ} {γ : Γ p} {C : ℝ} {R : Λ → Λ}

def ConjugationStage (σ : Γ p → Λ →+* Λ) (H : Subgroup (Γ p)) (γ : Γ p) (C d : ℝ) (R : Λ → Λ)
    (G₀ : Matrix (Fin n) (Fin n) Λ) (k : ℕ) (x : Matrix (Fin n) (Fin n) Λ × GL (Fin n) Λ) : Prop :=
  Mfx σ (CyclotomicKernelSubgroup₃ H) x.2.val ∧ Mfx σ (CyclotomicKernelSubgroup₃ H) x.1 ∧ x.2.val * x.1 = G₀ * x.2.val.map (σ γ) ∧
    EntriesNormLe₃ (C * d) (x.2.val - 1) ∧ EntriesNormLe₃ d (x.1.map R - 1) ∧ EntriesNormLe₃ (d * (1 / 2) ^ k) (x.1 - x.1.map R)

theorem exists_conjugationStage_succ (hA : IsIsometricSemilinearAction σ) (hT : IsTateSenNormalisedTrace σ H m γ C R) (hC : 1 ≤ C) {d : ℝ} (hd0 : 0 ≤ d)
    (hd : C * C * d * 2 ≤ 1) {G₀ : Matrix (Fin n) (Fin n) Λ} (k : ℕ)
    (y : Matrix (Fin n) (Fin n) Λ × GL (Fin n) Λ) (hy : ConjugationStage σ H γ C d R G₀ k y) :
    ∃ z, ConjugationStage σ H γ C d R G₀ (k + 1) z ∧ EntriesNormLe₃ (C * d * (1 / 2) ^ k) (z.2.val - y.2.val) := by
  obtain ⟨G, N⟩ := y
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hy
  simp only at a1 a2 a3 a4 a5 a6
  have hn1 := hA.nrm
  have hC0 : 0 ≤ C := by linarith
  have hle := Hinf_le_Hmm_level H m
  have hγ := Hmm_le H m hT.mem
  have hCd : C * d ≤ 1 / 2 := by nlinarith [mul_nonneg hC0 hd0]
  have hdle : d ≤ C * d := by nlinarith
  obtain ⟨x, hxd⟩ : ∃ x, x = d * (1 / 2) ^ k := ⟨_, rfl⟩
  have hq : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hx0 : 0 ≤ x := hxd ▸ by positivity
  have hxd' : x ≤ d := by rw [hxd]; nlinarith
  rw [← hxd] at a6
  have hCx : C * x ≤ C * d := mul_le_mul_of_nonneg_left hxd' hC0
  have hCx0 : 0 ≤ C * x := mul_nonneg hC0 hx0
  obtain ⟨W, hW⟩ : ∃ W, W = G.map R := ⟨_, rfl⟩
  rw [← hW] at a5 a6
  have fW : Mfx σ (Hmm H m) W := hW ▸ matrixFixed_map_normalizedTrace hT a2
  have fW' := matrixFixed_of_le hle fW
  obtain ⟨X, hX⟩ : ∃ X, X = G - W := ⟨_, rfl⟩
  rw [← hX] at a6
  have hG : G = W + X := by rw [hX]; abel
  have fX : Mfx σ (CyclotomicKernelSubgroup₃ H) X := hX ▸ matrixFixed_sub a2 fW'
  have rX : (W - G).map R = 0 := by rw [map_normalisedTrace_sub hT fW' a2, map_normalisedTrace_eq_self hT fW, ← hW, sub_self]
  have sX' : EntriesNormLe₃ x (W - G) := by
    have : W - G = -X := by rw [hX]; abel
    rw [this]; exact entriesNormLe_neg a6
  obtain ⟨Z, z1, -, z3, z4⟩ := solve_m hT hC0 (matrixFixed_sub fW' a2) rX sX'
  obtain ⟨T, t1, t2⟩ := gl_near hn1 hCx0 (by linarith) z4
  have fT : Mfx σ (CyclotomicKernelSubgroup₃ H) T.val := t1 ▸ matrixFixed_add matrixFixed_one z1
  have fTi := matrixFixed_inv fT
  have hTg : T.val.map (σ γ) = T.val - X := by
    have e : Z.map (σ γ) = Z + (W - G) := by rw [← z3]; abel
    rw [t1, map_add', map_one', e, hX]; abel
  have hTT : T.val * T⁻¹.val = 1 := by simp
  have sT1 : EntriesNormLe₃ 1 T⁻¹.val := entriesNormLe_one_of_sub_one hn1 (by linarith) t2
  obtain ⟨G', hG'⟩ : ∃ G', G' = T⁻¹.val * G * T.val.map (σ γ) := ⟨_, rfl⟩
  have fG' : Mfx σ (CyclotomicKernelSubgroup₃ H) G' := hG' ▸ matrixFixed_mul (matrixFixed_mul fTi a2) (matrixFixed_cyclotomicKernel_map hA hγ fT)
  obtain ⟨E, hE⟩ : ∃ E, E = G' - W := ⟨_, rfl⟩
  have fE : Mfx σ (CyclotomicKernelSubgroup₃ H) E := hE ▸ matrixFixed_sub fG' fW'
  have hTE : T.val * E = (W - 1) * Z - Z * (W - 1) - (W - 1) * X + X * Z - X * X := by
    have e : T.val * G' = G * T.val.map (σ γ) := by
      rw [hG', ← mul_assoc, ← mul_assoc, hTT, one_mul]
    rw [hE, mul_sub, e, hTg, t1, hG]
    noncomm_ring
  have sZ := z4
  have hy0 : 0 ≤ d * (C * x) := mul_nonneg hd0 hCx0
  have hxC : x ≤ C * x := by nlinarith
  have sTE : EntriesNormLe₃ (d * (C * x)) (T.val * E) := by
    rw [hTE]
    refine entriesNormLe_sub₂ (entriesNormLe_add₂ (entriesNormLe_sub₂ (entriesNormLe_sub₂ ?_ ?_) ?_) ?_) ?_
    · exact entriesNormLe_mul₂ hd0 hCx0 a5 sZ
    · exact entriesNormLe_mono₂ (entriesNormLe_mul₂ hCx0 hd0 sZ a5) (by rw [mul_comm])
    · exact entriesNormLe_mono₂ (entriesNormLe_mul₂ hd0 hx0 a5 a6) (mul_le_mul_of_nonneg_left hxC hd0)
    · exact entriesNormLe_mono₂ (entriesNormLe_mul₂ hx0 hCx0 a6 sZ) (mul_le_mul_of_nonneg_right hxd' hCx0)
    · exact entriesNormLe_mono₂ (entriesNormLe_mul₂ hx0 hx0 a6 a6) (mul_le_mul hxd' hxC hx0 hd0)
  have sE : EntriesNormLe₃ (d * (C * x)) E := by
    have e : E = T⁻¹.val * (T.val * E) := by
      rw [← mul_assoc, show T⁻¹.val * T.val = 1 by simp, one_mul]
    rw [e]
    simpa using entriesNormLe_mul₂ zero_le_one hy0 sT1 sTE
  have sRE := small_map_of_fixed hT hC0 fE sE
  have hGW : G' = W + E := by rw [hE]; abel
  have hRG : G'.map R = W + E.map R := by
    rw [hGW, map_normalisedTrace_add hT fW' fE, map_normalisedTrace_eq_self hT fW]
  have hCy : C * (d * (C * x)) ≤ x / 2 := by
    have : C * (d * (C * x)) = (C * C * d * 2) * (x / 2) := by ring
    rw [this]
    exact mul_le_of_le_one_left (by linarith) hd
  refine ⟨⟨G', N * T⟩, ⟨?_, fG', ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact matrixFixed_mul a1 fT
  · change (N * T).val * G' = G₀ * (N * T).val.map (σ γ)
    rw [Units.val_mul, Matrix.map_mul, ← mul_assoc, ← a3, hG', mul_assoc N.val, ← mul_assoc T.val,
      ← mul_assoc T.val, hTT, one_mul, mul_assoc]
  · exact entriesNormLe_mul_sub_one (mul_nonneg hC0 hd0) (by linarith) a4 (entriesNormLe_mono₂ (by rw [t1]; simpa using sZ) hCx)
  · change EntriesNormLe₃ d (G'.map R - 1)
    have e : G'.map R - 1 = (W - 1) + E.map R := by rw [hRG]; abel
    rw [e]
    exact entriesNormLe_add₂ a5 (entriesNormLe_mono₂ sRE (by linarith))
  · change EntriesNormLe₃ (d * (1 / 2) ^ (k + 1)) (G' - G'.map R)
    have e : G' - G'.map R = E - E.map R := by rw [hRG, hGW]; abel
    have hb : d * (1 / 2) ^ (k + 1) = x / 2 := by rw [hxd, pow_succ]; ring
    rw [e, hb]
    refine entriesNormLe_sub₂ (entriesNormLe_mono₂ sE ?_) (entriesNormLe_mono₂ sRE hCy)
    have : d * (C * x) ≤ C * (d * (C * x)) := by nlinarith
    linarith
  · change EntriesNormLe₃ _ ((N * T).val - N.val)
    have e : (N * T).val - N.val = N.val * Z := by
      rw [Units.val_mul, t1, mul_add, mul_one]; abel
    rw [e]
    have := entriesNormLe_mul₂ zero_le_one hCx0 (entriesNormLe_one_of_sub_one hn1 (by linarith) a4) sZ
    rw [one_mul] at this
    rw [mul_assoc, ← hxd]
    exact this

theorem exists_decompleting_conjugation (hA : IsIsometricSemilinearAction σ) (hT : IsTateSenNormalisedTrace σ H m γ C R) (hC : 1 ≤ C) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : C * C * (C * δ) * 2 ≤ 1) {G₀ : Matrix (Fin n) (Fin n) Λ} (f0 : Mfx σ (CyclotomicKernelSubgroup₃ H) G₀)
    (s0 : EntriesNormLe₃ δ (G₀ - 1)) : ∃ N : GL (Fin n) Λ, Mfx σ (CyclotomicKernelSubgroup₃ H) N.val ∧ EntriesNormLe₃ (C * (C * δ)) (N.val - 1) ∧
      EntriesNormLe₃ (C * (C * δ)) (N⁻¹.val - 1) ∧ Mfx σ (Hmm H m) (N⁻¹.val * G₀ * N.val.map (σ γ)) := by
  have hn1 := hA.nrm
  have hC0 : 0 ≤ C := by linarith
  have hle := Hinf_le_Hmm_level H m
  have hγ := Hmm_le H m hT.mem
  obtain ⟨d, hdd⟩ : ∃ d, d = C * δ := ⟨_, rfl⟩
  rw [← hdd] at hδ ⊢
  have hd0 : 0 ≤ d := hdd ▸ mul_nonneg hC0 hδ0
  have hδd : δ ≤ d := by rw [hdd]; nlinarith
  have hCd0 : 0 ≤ C * d := mul_nonneg hC0 hd0
  have hCd : C * d ≤ 1 / 2 := by nlinarith
  have hdle : d ≤ C * d := by nlinarith
  have o1 : Mfx σ (Hmm H m) (1 : Matrix (Fin n) (Fin n) Λ) := matrixFixed_one
  have o1' := matrixFixed_of_le hle o1
  have e1 : G₀.map R - 1 = (G₀ - 1).map R := by rw [map_normalisedTrace_sub hT f0 o1', map_normalisedTrace_eq_self hT o1]
  have f1 : Mfx σ (CyclotomicKernelSubgroup₃ H) (G₀ - 1) := matrixFixed_sub f0 o1'
  have s1 : EntriesNormLe₃ d ((G₀ - 1).map R) := hdd ▸ small_map_of_fixed hT hC0 f1 s0
  have P0 : ConjugationStage σ H γ C d R G₀ 0 (G₀, 1) := by
    refine ⟨by simpa using o1', f0, by simp, by simpa using entriesNormLe_zero₂ hCd0, ?_, ?_⟩
    · simp only; rw [e1]; exact s1
    · have e : G₀ - G₀.map R = (G₀ - 1) - (G₀ - 1).map R := by rw [← e1]; abel
      simp only
      rw [e]
      simpa using entriesNormLe_sub₂ (entriesNormLe_mono₂ s0 hδd) s1
  obtain ⟨f, f0', hf⟩ := dep_choice (ConjugationStage σ H γ C d R G₀)
    (fun k x y => EntriesNormLe₃ (C * d * (1 / 2) ^ k) (y.2.val - x.2.val)) _ P0
    (fun k y hy => exists_conjugationStage_succ hA hT hC hd0 hδ k y hy)
  obtain ⟨L, hL⟩ := lim_seq (fun k => (f k).2.val) hCd0 (q := 1 / 2) (by norm_num) (by norm_num)
    fun k => (hf k).2
  have sL : EntriesNormLe₃ (C * d) (L - 1) := by
    have := hL 0
    simpa [f0'] using this
  obtain ⟨Nf, hM, hMi⟩ := gl_near hn1 hCd0 (by linarith) sL
  have hMv : Nf.val = L := by rw [hM]; abel
  have fL : Mfx σ (CyclotomicKernelSubgroup₃ H) L := matrixFixed_of_approximation hA fun ε hε => by
    have t : Tendsto (fun k : ℕ => C * d * (1 / 2 : ℝ) ^ k) atTop (𝓝 (C * d * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
    rw [mul_zero] at t
    obtain ⟨k, hk⟩ := (t.eventually (gt_mem_nhds hε)).exists
    exact ⟨(f k).2.val, (hf k).1.1, entriesNormLe_mono₂ (hL k) hk.le⟩
  refine ⟨Nf, hMv ▸ fL, hMv ▸ sL, hMi, ?_⟩
  obtain ⟨Gf, hGf⟩ : ∃ Gf, Gf = Nf⁻¹.val * G₀ * Nf.val.map (σ γ) := ⟨_, rfl⟩
  rw [← hGf]
  have fNi := matrixFixed_inv (hMv ▸ fL : Mfx σ (CyclotomicKernelSubgroup₃ H) Nf.val)
  have fGf : Mfx σ (CyclotomicKernelSubgroup₃ H) Gf :=
    hGf ▸ matrixFixed_mul (matrixFixed_mul fNi f0) (matrixFixed_cyclotomicKernel_map hA hγ (hMv ▸ fL))
  have hNN : Nf.val * Nf⁻¹.val = 1 := by simp
  have hLG : L * Gf = G₀ * L.map (σ γ) := by
    rw [hGf, hMv, ← mul_assoc, ← mul_assoc, ← hMv, hNN, one_mul]
  have sNi : EntriesNormLe₃ 1 Nf⁻¹.val := entriesNormLe_one_of_sub_one hn1 (by linarith) hMi
  have sG0 : EntriesNormLe₃ 1 G₀ := entriesNormLe_one_of_sub_one hn1 (by linarith) s0
  have key : Gf - Gf.map R = 0 := by
    refine eq_zero_of_pow (B := C * (C * d)) (q := 1 / 2) (by norm_num) (by norm_num) fun k => ?_
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := (hf k).1
    have hk : EntriesNormLe₃ (C * d * (1 / 2) ^ k) (L - (f k).2.val) := hL k
    generalize f k = y at a1 a2 a3 a4 a5 a6 hk
    obtain ⟨G, N⟩ := y
    simp only at a1 a2 a3 a4 a5 a6 hk
    have hq : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hq0 : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
    obtain ⟨t, ht⟩ : ∃ t, t = C * d * (1 / 2) ^ k := ⟨_, rfl⟩
    rw [← ht] at hk
    have ht0 : 0 ≤ t := ht ▸ mul_nonneg hCd0 hq0
    have sG : EntriesNormLe₃ 1 G := by
      have e : G - 1 = (G - G.map R) + (G.map R - 1) := by abel
      refine entriesNormLe_one_of_sub_one hn1 (s := d) (by linarith) ?_
      rw [e]
      exact entriesNormLe_add₂ (entriesNormLe_mono₂ a6 (by nlinarith)) a5
    obtain ⟨D, hDd⟩ : ∃ D, D = Gf - G := ⟨_, rfl⟩
    have hLD : L * D = G₀ * (L - N.val).map (σ γ) - (L - N.val) * G := by
      rw [hDd, mul_sub, hLG, NormalizedTraceTwist.map_sub', mul_sub, sub_mul, a3]; abel
    have sLD : EntriesNormLe₃ t (L * D) := by
      rw [hLD]
      refine entriesNormLe_sub₂ ?_ ?_
      · simpa using entriesNormLe_mul₂ zero_le_one ht0 sG0 (entriesNormLe_map_of_norm_eq _ (hA.iso γ) hk)
      · simpa using entriesNormLe_mul₂ ht0 zero_le_one hk sG
    have hD : D = Nf⁻¹.val * (L * D) := by
      rw [← mul_assoc, ← hMv, show Nf⁻¹.val * Nf.val = 1 by simp, one_mul]
    have sD : EntriesNormLe₃ t D := by
      rw [hD]
      simpa using entriesNormLe_mul₂ zero_le_one ht0 sNi sLD
    have fD : Mfx σ (CyclotomicKernelSubgroup₃ H) D := hDd ▸ matrixFixed_sub fGf a2
    have hGD : Gf = D + G := by rw [hDd]; abel
    have e : Gf - Gf.map R = (D - D.map R) + (G - G.map R) := by
      rw [hGD, map_normalisedTrace_add hT fD a2]; abel
    have hCt : C * (C * d) * (1 / 2) ^ k = C * t := by rw [ht]; ring
    rw [e, hCt]
    refine entriesNormLe_add₂ (entriesNormLe_sub₂ (entriesNormLe_mono₂ sD (by nlinarith)) (small_map_of_fixed hT hC0 fD sD)) (entriesNormLe_mono₂ a6 ?_)
    rw [ht]
    have : d * (1 / 2) ^ k ≤ C * d * (1 / 2) ^ k := mul_le_mul_of_nonneg_right hdle hq0
    nlinarith [mul_nonneg hCd0 hq0]
  have : Gf = Gf.map R := sub_eq_zero.1 key
  rw [this]
  exact matrixFixed_map_normalizedTrace hT fGf

end
end DecompletionInduction
end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology
open PadicHodge Matrix Filter

namespace PhiModuleTheory.T
noncomputable section
set_option linter.unusedSectionVars false

namespace DecompletionConstants

theorem consts {P C c r : ℝ} (hP : 1 ≤ P) (hC : 1 ≤ C) (hc : 0 < c) (hm : c * P * C ^ 3 = 1 / 8)
    (hr : 0 < r) (hrc : r ≤ c) : r * c * P ^ 2 < 1 ∧ C * C * (C * (P * (r * c))) * 2 ≤ 1 ∧
      C * (C * (P * (r * c))) ≤ r := by
  have hC3 : 1 ≤ C ^ 3 := one_le_pow₀ hC
  have hC2 : C ^ 2 ≤ C ^ 3 := pow_le_pow_right₀ hC (by norm_num)
  have hcP0 : 0 < c * P := by positivity
  have hcP : c * P ≤ 1 / 8 := by nlinarith
  have hc8 : c ≤ 1 / 8 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have : r * c * P ^ 2 ≤ (c * P) * (c * P) := by
      have : r * c * P ^ 2 ≤ c * c * P ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrc hc.le) (by positivity)
      nlinarith
    nlinarith
  · have : C * C * (C * (P * (r * c))) * 2 = 2 * r * (c * P * C ^ 3) := by ring
    rw [this, hm]
    linarith
  · have : C * (C * (P * (r * c))) = r * (c * P * C ^ 2) := by ring
    rw [this]
    refine mul_le_of_le_one_right hr.le ?_
    nlinarith

end DecompletionConstants

open SmallSequenceLimit FixedMatricesTower NormalizedTraceTwist AlmostEtaleAveraging DecompletionInduction DecompletionConstants in
theorem decompletion_of_almostEtaleDescent (p : ℕ) [Fact p.Prime] : AlmostEtaleDescent p → DecompletionOverLambda p := by
  intro h1 C hC
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hC3 : 1 ≤ C ^ 3 := one_le_pow₀ hC
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = 1 / (8 * p * C ^ 3) := ⟨_, rfl⟩
  have hc0 : 0 < c := hcd ▸ by positivity
  have hm : c * p * C ^ 3 = 1 / 8 := by rw [hcd]; field_simp
  have hcC : c * C < 1 := by
    have h2 : C ≤ C ^ 3 := by
      calc C = C ^ 1 := (pow_one C).symm
        _ ≤ C ^ 3 := pow_le_pow_right₀ hC (by norm_num)
    have h3 : c * C ≤ c * p * C ^ 3 := by
      have : c * C ≤ c * C ^ 3 := mul_le_mul_of_nonneg_left h2 hc0.le
      have : c * C ^ 3 ≤ c * p * C ^ 3 := by nlinarith [mul_pos hc0 (by linarith : (0 : ℝ) < C ^ 3)]
      linarith
    linarith
  refine ⟨c, hc0, hcC, ?_⟩
  intro Λ _ _ _ _ σ H m γ R n U r hA hT hU hr hrc sU
  have hn1 := hA.nrm
  obtain ⟨F1, F2, F3⟩ := consts hp1 hC hc0 hm hr hrc
  have hC0 : 0 ≤ C := by linarith
  have hrc0 : 0 ≤ r * c := by positivity
  have hle := cyclotomicKernelSubgroup_le H
  have hγ := Hmm_le H m hT.mem
  have cU : IsContinuousMatrixOneCocycle σ (CyclotomicKernelSubgroup₃ H) U := ⟨hU.one, fun g hg h hh => hU.mul g (hle hg) h (hle hh),
    hU.cont.mono fun _ hx => hle hx⟩
  obtain ⟨M1, m1, m2, m3⟩ := multiplicative_H1_of_almostEtaleDescent p h1 Λ σ H n U (r * c) hA hT.op cU hrc0 F1
    fun g hg => sU g (hle hg)
  obtain ⟨δ, hδd⟩ : ∃ δ : ℝ, δ = p * (r * c) := ⟨_, rfl⟩
  rw [← hδd] at F2 F3 m1 m2
  have hδ0 : 0 ≤ δ := hδd ▸ by positivity
  obtain ⟨s, hsd⟩ : ∃ s : ℝ, s = C * (C * δ) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hsd ▸ by positivity
  have hδs : δ ≤ s := by
    rw [hsd]
    have : δ ≤ C * δ := by nlinarith
    nlinarith [mul_nonneg hC0 hδ0]
  have hsC : s * C < 1 := by
    have : s * C * 2 ≤ 1 := by rw [hsd]; linarith
    have : 0 ≤ s * C := mul_nonneg hs0 hC0
    by_contra hh
    linarith
  have hs1 : s ≤ 1 := by nlinarith
  have hδ1 : δ ≤ 1 := hδs.trans hs1
  have hrcδ : r * c ≤ δ := by rw [hδd]; nlinarith
  obtain ⟨V1, hV⟩ : ∃ V1 : Γ p → Matrix (Fin n) (Fin n) Λ,
    V1 = fun g => M1⁻¹.val * U g * M1.val.map (σ g) := ⟨_, rfl⟩
  have hV' : ∀ g, V1 g = M1⁻¹.val * U g * M1.val.map (σ g) := fun g => by rw [hV]
  have cV : IsContinuousMatrixOneCocycle σ H V1 := hV ▸ isContinuousCocycle_conj hA hU M1
  have i1 : ∀ h ∈ CyclotomicKernelSubgroup₃ H, V1 h = 1 := fun h hh => by
    rw [hV', mul_assoc, m3 h hh]; simp
  have mapn : ∀ (M : Matrix (Fin n) (Fin n) Λ) (g : Γ p), M.map (σ g) - 1 = (M - 1).map (σ g) :=
    fun M g => by rw [NormalizedTraceTwist.map_sub', map_one']
  have sV : ∀ g ∈ H, EntriesNormLe₃ δ (V1 g - 1) := fun g hg => by
    rw [hV']
    refine entriesNormLe_mul_sub_one hδ0 hδ1 (entriesNormLe_mul_sub_one hδ0 hδ1 m2 (entriesNormLe_mono₂ (sU g hg) hrcδ)) ?_
    rw [mapn]
    exact entriesNormLe_map_of_norm_eq _ (hA.iso g) m1
  have fV : ∀ g ∈ H, Mfx σ (CyclotomicKernelSubgroup₃ H) (V1 g) := fun g hg => matrixFixed_iff_map_eq.2 fun h hh => by
    have e1 := cV.mul h (hle hh) g hg
    have e2 := cV.mul g hg _ (hle (conj_mem hg hh))
    rw [show g * (g⁻¹ * h * g) = h * g by group, i1 _ (conj_mem hg hh), map_one', mul_one] at e2
    rw [i1 h hh, one_mul] at e1
    rw [← e1, e2]
  obtain ⟨N, n1, n2, n3, n4⟩ := exists_decompleting_conjugation hA hT hC hδ0 F2 (fV γ hγ) (sV γ hγ)
  rw [← hsd] at n2 n3
  obtain ⟨Vf, hVf⟩ : ∃ Vf : Γ p → Matrix (Fin n) (Fin n) Λ,
    Vf = fun g => N⁻¹.val * V1 g * N.val.map (σ g) := ⟨_, rfl⟩
  have hVf' : ∀ g, Vf g = N⁻¹.val * V1 g * N.val.map (σ g) := fun g => by rw [hVf]
  have cVf : IsContinuousMatrixOneCocycle σ H Vf := hVf ▸ isContinuousCocycle_conj hA cV N
  have iF : ∀ h ∈ CyclotomicKernelSubgroup₃ H, Vf h = 1 := fun h hh => by
    rw [hVf', i1 h hh, matrixFixed_iff_map_eq.1 n1 h hh]; simp
  have sF : ∀ g ∈ H, EntriesNormLe₃ s (Vf g - 1) := fun g hg => by
    rw [hVf']
    refine entriesNormLe_mul_sub_one hs0 hs1 (entriesNormLe_mul_sub_one hs0 hs1 n3 (entriesNormLe_mono₂ (sV g hg) hδs)) ?_
    rw [mapn]
    exact entriesNormLe_map_of_norm_eq _ (hA.iso g) n2
  have fF : ∀ g ∈ H, Mfx σ (CyclotomicKernelSubgroup₃ H) (Vf g) := fun g hg => by
    rw [hVf']
    exact matrixFixed_mul (matrixFixed_mul (matrixFixed_inv n1) (fV g hg)) (matrixFixed_cyclotomicKernel_map hA hg n1)
  refine ⟨M1 * N, Vf, fun g hg => ?_, iF, fun g hg => ?_, fun g hg => entriesNormLe_mono₂ (sF g hg) (hsd ▸ F3)⟩
  · have a : U g * M1.val.map (σ g) = M1.val * V1 g := by
      rw [hV', ← mul_assoc, ← mul_assoc, show M1.val * M1⁻¹.val = 1 by simp, one_mul]
    have b : N.val * Vf g = V1 g * N.val.map (σ g) := by
      rw [hVf', ← mul_assoc, ← mul_assoc, show N.val * N⁻¹.val = 1 by simp, one_mul]
    rw [Units.val_mul, Matrix.map_mul, ← mul_assoc, a, mul_assoc, mul_assoc, b]
  · have gH := Hmm_le H m hg
    have fG : Mfx σ (Hmm H m) (Vf γ) := by rw [hVf']; exact n4
    obtain ⟨Gg, g1, g2⟩ := gl_near hn1 hs0 (by nlinarith) (sF γ hγ)
    have hGv : Gg.val = Vf γ := by rw [g1]; abel
    have fGi : Mfx σ (Hmm H m) Gg⁻¹.val := matrixFixed_inv (hGv ▸ fG)
    have hc := comm_mem gH hγ
    have e1 := cVf.mul g gH γ hγ
    have e2 := cVf.mul γ hγ g gH
    have e3 := cVf.mul (γ * g) (H.mul_mem hγ gH) _ (hle hc)
    rw [show γ * g * ((γ * g)⁻¹ * (g * γ)) = g * γ by group, iF _ hc, map_one', mul_one] at e3
    rw [matrixFixed_iff_map_eq.1 fG g hg] at e1
    have e4 : Vf g * Vf γ = Vf γ * (Vf g).map (σ γ) := by rw [← e1, e3, e2]
    have e5 : Vf γ * (Vf g).map (σ γ) * Gg⁻¹.val - Vf g = 0 := by
      rw [← e4, ← hGv, mul_assoc, show Gg.val * Gg⁻¹.val = 1 by simp, mul_one, sub_self]
    refine NormalizedTraceTwist.tw1 hA hT hC hs0 hsC fG fGi (sF γ hγ) g2 (Vf g) (fF g gH) ?_
    rw [e5]
    exact fun _ _ => fixedBySubgroup_zero

end
end PhiModuleTheory.T
end
section

namespace PhiModuleTheory.T

theorem twistPerturbation_and_H1add_H1mul_Dec0_of_TS1 (p : ℕ) [Fact p.Prime] :
    TwistPerturbation p ∧ (AlmostEtaleDescent p → AdditiveH1Vanishing p) ∧ (AlmostEtaleDescent p → GeneralLinearH1NearOne p) ∧ (AlmostEtaleDescent p → DecompletionOverLambda p) :=
  ⟨twistPerturbation_holds p, additive_H1_of_almostEtaleDescent p, multiplicative_H1_of_almostEtaleDescent p, decompletion_of_almostEtaleDescent p⟩

end PhiModuleTheory.T
end
