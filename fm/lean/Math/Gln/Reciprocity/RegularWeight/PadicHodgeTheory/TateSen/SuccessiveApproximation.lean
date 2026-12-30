import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.PowerExpansions
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.ResiduesAndInertia
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.AverageBounds
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.Eigenbasis
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.AlmostEtaleAveraging
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamFamilies.NormalisedTraces
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodData.PositiveSlope
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamFamilies.HodgeTateOperations
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamFamilies.SenPolynomial
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodData.ExtensionVanishing
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamFamilies.CoefficientDescent
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamFamilies.LimitsOfPoints
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.BoundedBasis
section

open scoped Matrix Topology
open PadicHodge Matrix Filter PowerSeries

namespace PhiModuleTheory.T
noncomputable section
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime]

namespace ApproximationCocycleStep
open SubringExpansionSeries TruncatedExpansion GeneralLinearLift TwistedCocycleCyclotomicFixed FixedMatricesTower NormalizedTraceTwist

section
variable {B Λ : Type} [CommRing B] [CommRing Λ] {θ : B →+* Λ} {t : B} {ℓ : Λ → B} {F : Subring Λ}

theorem hasExpansion_pow (L : IsSectionWithPrincipalKernel θ t ℓ F) (κ s : ℕ) : HasTruncatedExpansionIn t ℓ F κ (t ^ s) := by
  induction s with
  | zero => simpa using hasTruncatedExpansionIn_one L κ
  | succ s ih => rw [pow_succ]; exact hasTruncatedExpansionIn_mul L κ _ _ ih (hasTruncatedExpansionIn_self L κ)

theorem hasExpansion_add_pow_mul (L : IsSectionWithPrincipalKernel θ t ℓ F) {κ : ℕ} {E c : B} (hE : HasTruncatedExpansionIn t ℓ F (κ + 1) E) (hc : θ c ∈ F) :
    HasTruncatedExpansionIn t ℓ F (κ + 1) (E + t ^ κ * c) := by
  obtain ⟨q, hq⟩ : t ∣ c - ℓ (θ c) := (L.ker _).1 (by rw [map_sub, L.th _ hc, sub_self])
  have e : E + t ^ κ * c = (E + t ^ κ * ℓ (θ c)) + t ^ (κ + 1) * q := by
    linear_combination t ^ κ * hq
  rw [e]
  exact hasTruncatedExpansionIn_add L _ _ _ (hasTruncatedExpansionIn_add L _ _ _ hE (hasTruncatedExpansionIn_mul L _ _ _ (hasExpansion_pow L _ _) (hasTruncatedExpansionIn_ell L _ hc)))
    (Dk_pow_mul L _ _)

theorem coef_fix (L : IsSectionWithPrincipalKernel θ t ℓ F) (s : B →+* B) (hs : ∀ a ∈ F, s (ℓ a) = ℓ a) (ht : s t = t) {κ : ℕ}
    {E q : B} (hE : HasTruncatedExpansionIn t ℓ F (κ + 1) E) (h : t ^ (κ + 1) ∣ s (E + t ^ κ * q) - (E + t ^ κ * q)) :
    θ (s q) = θ q := by
  have h1 := pow_dvd_map_sub_of_hasTruncatedExpansionIn L s hs ht (κ + 1) E hE
  have h2 : t ^ (κ + 1) ∣ t ^ κ * (s q - q) := by
    have := dvd_sub h h1
    rwa [show s (E + t ^ κ * q) - (E + t ^ κ * q) - (s E - E) = t ^ κ * (s q - q) by
      rw [map_add, map_mul, map_pow, ht]; ring] at this
  have h3 := pow_dvd_of_pow_add_dvd_pow_mul₂ L κ 1 h2
  rw [pow_one] at h3
  have := (L.ker _).2 h3
  rwa [map_sub, sub_eq_zero] at this

end

variable {Λ : Type} [NormedCommRing Λ] [NormedAlgebra ℂ_[p] Λ] {B : Type} [CommRing B]
  [TopologicalSpace B] {σ : Γ p → Λ →+* Λ} {τ : Γ p → B →+* B} {θ : B →+* Λ} {t : B}
  {j : Qp p →+* B} {ℓ : Λ → B} {n : ℕ} {H : Subgroup (Γ p)} {m : ℕ} {γ : Γ p}

structure ApproximationState (σ : Γ p → Λ →+* Λ) (τ : Γ p → B →+* B) (θ : B →+* Λ) (t : B) (ℓ : Λ → B)
    (H : Subgroup (Γ p)) (m : ℕ) (γ : Γ p) (V₀ : Γ p → Matrix (Fin n) (Fin n) Λ) (κ s : ℕ)
    (V : Γ p → Matrix (Fin n) (Fin n) B) : Prop where
  cy : IsContinuousMatrixOneCocycle τ H V
  th : ∀ g ∈ H, (V g).map θ = V₀ g
  hi : ∀ h ∈ CyclotomicKernelSubgroup₃ H, MatrixDivisibleBy₂ (t ^ s) (V h - 1)
  ga : ∀ i k, HasTruncatedExpansionIn t ℓ (FixedSubring₂ σ (Hmm H m)) κ (V γ i k)

theorem exists_lift (hD : IsAdicThickening B σ τ θ t j ℓ) (z : Matrix (Fin n) (Fin n) Λ) :
    ∃ Z : Matrix (Fin n) (Fin n) B, Z.map θ = z := by
  choose f hf using hD.surj
  exact ⟨z.map f, by ext i k; simp [hf]⟩

theorem gl_one (hD : IsAdicThickening B σ τ θ t j ℓ) {κ : ℕ} (hκ : 1 ≤ κ) (Z : Matrix (Fin n) (Fin n) B) :
    ∃ P : GL (Fin n) B, P.val = 1 + t ^ κ • Z := by
  refine gl_lift hD.cpl θ hD.surj hD.ker _ ?_
  have e : (1 + t ^ κ • Z).map θ = 1 := by
    have h0 : θ (t ^ κ) = 0 := (hD.ker _).2 (dvd_pow_self t (show κ ≠ 0 by omega))
    rw [map_ad, map_one', matrix_map_ringHom_smul, h0, zero_smul, add_zero]
  rw [e, Matrix.det_one]
  exact isUnit_one

theorem entriesDvd_pow_succ_smul {κ : ℕ} {X : Matrix (Fin n) (Fin n) B} (h : MatrixDivisibleBy₂ t X) : MatrixDivisibleBy₂ (t ^ (κ + 1)) (t ^ κ • X) := by
  obtain ⟨Q, rfl⟩ := h
  exact ⟨Q, by rw [smul_smul, pow_succ]⟩

theorem st_tw (hD : IsAdicThickening B σ τ θ t j ℓ) (hH : IsOpen (H : Set (Γ p))) {V₀ : Γ p → Matrix (Fin n) (Fin n) Λ}
    {κ s s' : ℕ} (hκ : 1 ≤ κ) {V : Γ p → Matrix (Fin n) (Fin n) B}
    (st : ApproximationState σ τ θ t ℓ H m γ V₀ κ s V) {P : GL (Fin n) B} {Z : Matrix (Fin n) (Fin n) B}
    (hP : P.val = 1 + t ^ κ • Z) (hi : ∀ h ∈ CyclotomicKernelSubgroup₃ H, MatrixDivisibleBy₂ (t ^ s') (cj τ P V h - 1)) :
    ApproximationState σ τ θ t ℓ H m γ V₀ κ s' (cj τ P V) where
  cy := isContinuousCocycle_cj hD P st.cy
  th g hg := by rw [map_theta_twistedConj hD hκ P Z hP, st.th g hg]
  hi := hi
  ga i k := by
    have L := lift_fixedSubring_of_isAdicThickening hD (isOpen_cyclotomicLevelSubgroup hH m) (σ := σ)
    have e := congrFun (congrFun (twistedConj_sub_self_eq_pow_smul hD κ P Z hP V γ) i) k
    have e2 : cj τ P V γ i k = V γ i k + t ^ κ *
        (j (epsL γ) ^ κ • (V γ * Z.map (τ γ)) - Z * cj τ P V γ) i k := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at e ⊢
      linear_combination e
    rw [e2]
    exact hasTruncatedExpansionIn_add L _ _ _ (st.ga i k) (Dk_pow_mul L _ _)

theorem D_inf (hD : IsAdicThickening B σ τ θ t j ℓ) {V₀ : Γ p → Matrix (Fin n) (Fin n) Λ} {κ s : ℕ} (hκ : 1 ≤ κ)
    {V : Γ p → Matrix (Fin n) (Fin n) B} (st : ApproximationState σ τ θ t ℓ H m γ V₀ κ s V)
    (h1 : ∀ h ∈ CyclotomicKernelSubgroup₃ H, V₀ h = 1) {P : GL (Fin n) B} {Z : Matrix (Fin n) (Fin n) B}
    (hP : P.val = 1 + t ^ κ • Z) {h : Γ p} (hh : h ∈ CyclotomicKernelSubgroup₃ H) :
    (j (epsL h) ^ κ • (V h * Z.map (τ h)) - Z * cj τ P V h).map θ =
      (Z.map θ).map (σ h) - Z.map θ := by
  have e1 : (V h).map θ = 1 := by rw [st.th h (cyclotomicKernelSubgroup_le H hh), h1 h hh]
  rw [map_theta_twist_first_order_term hD, map_theta_twistedConj hD hκ P Z hP, e1, cyclotomicCharacterUnit_eq_one_of_mem_kernel hh, one_pow, one_smul, Matrix.one_mul, Matrix.mul_one]

theorem y_cont (hD : IsAdicThickening B σ τ θ t j ℓ) {V : Γ p → Matrix (Fin n) (Fin n) B} (hV : IsContinuousMatrixOneCocycle τ H V)
    {κ : ℕ} {y : Γ p → Matrix (Fin n) (Fin n) B} (hy : ∀ h ∈ CyclotomicKernelSubgroup₃ H, V h - 1 = t ^ κ • y h) (i k : Fin n) :
    ContinuousOn (fun h => θ (y h i k)) (CyclotomicKernelSubgroup₃ H) := by
  refine hD.div κ (fun h => y h i k) _ ?_
  have := hD.ring
  have c0 : ContinuousOn (fun h => V h i k) H :=
    (continuous_id.matrix_elem i k).comp_continuousOn hV.cont
  have c1 : ContinuousOn (fun h => V h i k - (1 : Matrix (Fin n) (Fin n) B) i k) (CyclotomicKernelSubgroup₃ H) :=
    (c0.mono (cyclotomicKernelSubgroup_le H)).sub continuousOn_const
  refine c1.congr fun h hh => ?_
  have := congrFun (congrFun (hy h hh) i) k
  simpa using this.symm

theorem map_theta_additive_cocycle (hD : IsAdicThickening B σ τ θ t j ℓ) (hH : IsOpen (H : Set (Γ p)))
    {V : Γ p → Matrix (Fin n) (Fin n) B} (hV : IsContinuousMatrixOneCocycle τ H V)
    {κ : ℕ} (hκ : 1 ≤ κ) {y : Γ p → Matrix (Fin n) (Fin n) B} (hy : ∀ h ∈ CyclotomicKernelSubgroup₃ H, V h - 1 = t ^ κ • y h)
    {h h' : Γ p} (hh : h ∈ CyclotomicKernelSubgroup₃ H) (hh' : h' ∈ CyclotomicKernelSubgroup₃ H) :
    (y (h * h')).map θ = (y h).map θ + ((y h').map θ).map (σ h) := by
  have L := lift_fixedSubring_of_isAdicThickening hD (isOpen_cyclotomicLevelSubgroup hH 0) (σ := σ)
  have e := hV.mul h (cyclotomicKernelSubgroup_le H hh) h' (cyclotomicKernelSubgroup_le H hh')
  have a1 : V h = 1 + t ^ κ • y h := by rw [← hy h hh]; abel
  have a2 : V h' = 1 + t ^ κ • y h' := by rw [← hy h' hh']; abel
  have a3 : V (h * h') = 1 + t ^ κ • y (h * h') := by
    rw [← hy _ ((CyclotomicKernelSubgroup₃ H).mul_mem hh hh')]; abel
  have a4 : τ h (t ^ κ) = t ^ κ := by rw [map_pow, tau_t_inf hD hh]
  rw [a1, a2, a3, map_ad, map_one', matrix_map_ringHom_smul, a4, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add,
    Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, add_assoc, add_right_inj, ← smul_add,
    ← smul_add] at e
  have e2 : y (h * h') = (y h).map (fun x => x) + (y h').map (τ h) + t ^ κ • (y h * (y h').map (τ h)) := by
    ext i k
    have := congrFun (congrFun e i) k
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply] at this
    refine sub_eq_zero.1 (eq_zero_of_t_pow_mul_eq_zero L κ ?_)
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] at this ⊢
    linear_combination this
  have h0 : θ (t ^ κ) = 0 := (hD.ker _).2 (dvd_pow_self t (show κ ≠ 0 by omega))
  rw [e2, map_ad, matrix_map_ringHom_smul, h0, zero_smul, add_zero, map_ad, map_th_tau hD]
  rfl

theorem approximation_step_cyclotomicKernel [CompleteSpace Λ] [IsUltrametricDist Λ] (h1 : AdditiveH1Vanishing p) (hA : IsIsometricSemilinearAction σ)
    (hD : IsAdicThickening B σ τ θ t j ℓ) (hH : IsOpen (H : Set (Γ p))) {V₀ : Γ p → Matrix (Fin n) (Fin n) Λ}
    (hv : ∀ h ∈ CyclotomicKernelSubgroup₃ H, V₀ h = 1) {κ : ℕ} (hκ : 1 ≤ κ) {V : Γ p → Matrix (Fin n) (Fin n) B}
    (st : ApproximationState σ τ θ t ℓ H m γ V₀ κ κ V) :
    ∃ (P : GL (Fin n) B) (Z : Matrix (Fin n) (Fin n) B), P.val = 1 + t ^ κ • Z ∧
      ApproximationState σ τ θ t ℓ H m γ V₀ κ (κ + 1) (cj τ P V) := by
  choose! y hy using st.hi
  have hb : ∀ i k, ∃ b, ∀ h ∈ CyclotomicKernelSubgroup₃ H, θ (y h i k) = σ h b - b := fun i k =>
    h1 Λ σ H (fun h => θ (y h i k)) hA hH (y_cont hD st.cy hy i k) fun g hg h hh => by
      have := congrFun (congrFun (map_theta_additive_cocycle hD hH st.cy hκ hy hg hh) i) k
      simpa using this
  choose b hb using hb
  obtain ⟨Z, hZ⟩ := exists_lift hD (-(Matrix.of b))
  obtain ⟨P, hP⟩ := gl_one hD hκ Z
  refine ⟨P, Z, hP, st_tw hD hH hκ st hP fun h hh => ?_⟩
  have e : cj τ P V h - 1 = t ^ κ • ((j (epsL h) ^ κ • (V h * Z.map (τ h)) - Z * cj τ P V h) + y h) := by
    rw [smul_add, ← twistedConj_sub_self_eq_pow_smul hD κ P Z hP V h, ← hy h hh]; abel
  rw [e]
  refine entriesDvd_pow_succ_smul (matrixDivisibleBy_of_dvd dvd_rfl ?_)
  have e2 : ((j (epsL h) ^ κ • (V h * Z.map (τ h)) - Z * cj τ P V h) + y h).map θ =
      (0 : Matrix (Fin n) (Fin n) B).map θ := by
    rw [map_ad, D_inf hD hκ st hv hP hh, hZ]
    ext i k
    simp [hb i k h hh]
  have := matrixDivisibleBy_sub_of_map_theta_eq hD e2
  rwa [sub_zero] at this

end ApproximationCocycleStep
end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology
open PadicHodge Matrix Filter PowerSeries

namespace PhiModuleTheory.T
noncomputable section
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime]

namespace ApproximationInductiveStep
open SubringExpansionSeries TruncatedExpansion GeneralLinearLift TwistedCocycleCyclotomicFixed ApproximationCocycleStep FixedMatricesTower NormalizedTraceTwist

variable {Λ : Type} [NormedCommRing Λ] [NormedAlgebra ℂ_[p] Λ] {B : Type} [CommRing B]
  [TopologicalSpace B] {σ : Γ p → Λ →+* Λ} {τ : Γ p → B →+* B} {θ : B →+* Λ} {t : B}
  {j : Qp p →+* B} {ℓ : Λ → B} {n : ℕ} {H : Subgroup (Γ p)} {m : ℕ} {γ : Γ p} {C : ℝ} {R : Λ → Λ}

structure LevelOneData (σ : Γ p → Λ →+* Λ) (H : Subgroup (Γ p)) (m : ℕ) (γ : Γ p) (R : Λ → Λ)
    (V₀ : Γ p → Matrix (Fin n) (Fin n) Λ) (Ti : Matrix (Fin n) (Fin n) Λ) : Prop where
  inf : ∀ h ∈ CyclotomicKernelSubgroup₃ H, V₀ h = 1
  fx : ∀ g ∈ Hmm H m, Mfx σ (Hmm H m) (V₀ g)
  li : Ti * V₀ γ = 1
  ri : V₀ γ * Ti = 1
  tf : Mfx σ (Hmm H m) Ti
  t1 : ∀ (κ : ℕ) (Y : Matrix (Fin n) (Fin n) Λ), Mfx σ (CyclotomicKernelSubgroup₃ H) Y →
    Mfx σ (Hmm H m) (((chU Λ γ : Λ) ^ κ • V₀ γ) * Y.map (σ γ) * Ti - Y) → Mfx σ (Hmm H m) Y
  t2 : ∀ (κ : ℕ) (X : Matrix (Fin n) (Fin n) Λ) (r : ℝ),
    (∀ i k, Fxd σ (CyclotomicKernelSubgroup₃ H) (X i k) ∧ R (X i k) = 0) → EntriesNormLe₃ r X →
    ∃ Y : Matrix (Fin n) (Fin n) Λ, (∀ i k, Fxd σ (CyclotomicKernelSubgroup₃ H) (Y i k)) ∧
      ((chU Λ γ : Λ) ^ κ • V₀ γ) * Y.map (σ γ) * Ti - Y = X

theorem approximation_step_generator (hD : IsAdicThickening B σ τ θ t j ℓ) (hT : IsTateSenNormalisedTrace σ H m γ C R)
    {V₀ : Γ p → Matrix (Fin n) (Fin n) Λ} {Ti : Matrix (Fin n) (Fin n) Λ} (hb : LevelOneData σ H m γ R V₀ Ti)
    {κ : ℕ} (hκ : 1 ≤ κ) {V : Γ p → Matrix (Fin n) (Fin n) B}
    (st : ApproximationState σ τ θ t ℓ H m γ V₀ κ (κ + 1) V) :
    ∃ (P : GL (Fin n) B) (Z : Matrix (Fin n) (Fin n) B), P.val = 1 + t ^ κ • Z ∧
      ApproximationState σ τ θ t ℓ H m γ V₀ (κ + 1) (κ + 1) (cj τ P V) := by
  have hH := hT.op
  have hK := isOpen_cyclotomicLevelSubgroup hH m
  have L := lift_fixedSubring_of_isAdicThickening hD hK (σ := σ)
  have hγ : γ ∈ H := Hmm_le H m hT.mem
  have hle := Hinf_le_Hmm_level H m
  choose E Q hE hQ using fun i k => exists_eq_add_pow_mul_of_hasTruncatedExpansionIn L κ _ (st.ga i k)
  obtain ⟨Y, eY⟩ : ∃ Y : Matrix (Fin n) (Fin n) Λ, Y = (Matrix.of Q).map θ := ⟨_, rfl⟩
  have hY : Mfx σ (CyclotomicKernelSubgroup₃ H) Y := fun i k h hh => by
    have d := matrixDivisibleBy_iff.1 (cyc_fix hD st.cy st.hi hγ hh) i k
    simp only [Matrix.sub_apply, Matrix.map_apply, hQ i k] at d
    have := coef_fix L (τ h) (fun a ha => tau_ell hD hK ha (hle hh)) (tau_t_inf hD hh) (hE i k _) d
    rw [hD.θτ] at this
    simpa [eY] using this
  have hRY : Mfx σ (Hmm H m) (Y.map R) := matrixFixed_map_normalizedTrace hT hY
  obtain ⟨X, eX⟩ : ∃ X, X = (Y.map R - Y) * Ti := ⟨_, rfl⟩
  have hD1 : Mfx σ (CyclotomicKernelSubgroup₃ H) (Y.map R - Y) := matrixFixed_sub (matrixFixed_of_le hle hRY) hY
  have hXf : Mfx σ (CyclotomicKernelSubgroup₃ H) X := eX ▸ matrixFixed_mul hD1 (matrixFixed_of_le hle hb.tf)
  have hXR : X.map R = 0 := by
    rw [eX, map_normalisedTrace_mul_right hT hD1 hb.tf, map_normalisedTrace_sub hT (matrixFixed_of_le hle hRY) hY, map_normalisedTrace_eq_self hT hRY, sub_self, Matrix.zero_mul]
  obtain ⟨r, -, hr⟩ := exists_entriesNormLe X
  obtain ⟨z, hzf, hz⟩ := hb.t2 κ X r (fun i k => ⟨hXf i k, congrFun (congrFun hXR i) k⟩) hr
  obtain ⟨Z, hZ⟩ := exists_lift hD z
  obtain ⟨P, hP⟩ := gl_one hD hκ Z
  refine ⟨P, Z, hP, ?_⟩
  have hi : ∀ h ∈ CyclotomicKernelSubgroup₃ H, MatrixDivisibleBy₂ (t ^ (κ + 1)) (cj τ P V h - 1) := fun h hh => by
    have e : cj τ P V h - 1 = t ^ κ • (j (epsL h) ^ κ • (V h * Z.map (τ h)) - Z * cj τ P V h) +
        (V h - 1) := by
      rw [← twistedConj_sub_self_eq_pow_smul hD κ P Z hP V h]; abel
    rw [e]
    refine matrixDivisibleBy_add (entriesDvd_pow_succ_smul ?_) (st.hi h hh)
    have e2 : (j (epsL h) ^ κ • (V h * Z.map (τ h)) - Z * cj τ P V h).map θ =
        (0 : Matrix (Fin n) (Fin n) B).map θ := by
      rw [D_inf hD hκ st hb.inf hP hh, hZ]
      ext i k
      simp [hzf i k h hh]
    have := matrixDivisibleBy_sub_of_map_theta_eq hD e2
    rwa [sub_zero] at this
  have base := st_tw hD hH hκ st hP hi
  refine ⟨base.cy, base.th, hi, fun i k => ?_⟩
  obtain ⟨D, eD⟩ : ∃ D, D = j (epsL γ) ^ κ • (V γ * Z.map (τ γ)) - Z * cj τ P V γ := ⟨_, rfl⟩
  have hm : (Matrix.of Q + D).map θ = Y.map R := by
    rw [map_ad, eD, map_theta_twist_first_order_term hD, map_theta_twistedConj hD hκ P Z hP, st.th γ hγ, hZ, ← eY]
    have a1 : (((chU Λ γ : Λ) ^ κ • V₀ γ) * z.map (σ γ)) = (X + z) * V₀ γ := by
      rw [← hz, sub_add_cancel, Matrix.mul_assoc _ Ti, hb.li, Matrix.mul_one]
    have a2 : X * V₀ γ = Y.map R - Y := by rw [eX, Matrix.mul_assoc, hb.li, Matrix.mul_one]
    rw [← Matrix.smul_mul, a1, Matrix.add_mul, a2]
    abel
  have e2 : cj τ P V γ i k = E i k + t ^ κ * (Matrix.of Q + D) i k := by
    have e := congrFun (congrFun (twistedConj_sub_self_eq_pow_smul hD κ P Z hP V γ) i) k
    rw [← eD] at e
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hQ i k] at e
    simp only [Matrix.add_apply, Matrix.of_apply]
    linear_combination e
  rw [e2]
  refine hasExpansion_add_pow_mul L (hE i k _) ?_
  have := congrFun (congrFun hm i) k
  simp only [Matrix.map_apply] at this
  rw [this]
  exact hRY i k

theorem step [CompleteSpace Λ] [IsUltrametricDist Λ] (h1 : AdditiveH1Vanishing p) (hA : IsIsometricSemilinearAction σ)
    (hD : IsAdicThickening B σ τ θ t j ℓ) (hT : IsTateSenNormalisedTrace σ H m γ C R)
    {V₀ : Γ p → Matrix (Fin n) (Fin n) Λ} {Ti : Matrix (Fin n) (Fin n) Λ} (hb : LevelOneData σ H m γ R V₀ Ti)
    {κ : ℕ} (hκ : 1 ≤ κ) {V : Γ p → Matrix (Fin n) (Fin n) B} (st : ApproximationState σ τ θ t ℓ H m γ V₀ κ κ V) :
    ∃ (P : GL (Fin n) B) (Z : Matrix (Fin n) (Fin n) B), P.val = 1 + t ^ κ • Z ∧
      ApproximationState σ τ θ t ℓ H m γ V₀ (κ + 1) (κ + 1) (cj τ P V) := by
  obtain ⟨P₁, Z₁, e₁, s₁⟩ := approximation_step_cyclotomicKernel h1 hA hD hT.op hb.inf hκ st
  obtain ⟨P₂, Z₂, e₂, s₂⟩ := approximation_step_generator hD hT hb hκ s₁
  refine ⟨P₁ * P₂, Z₁ + Z₂ + t ^ κ • (Z₁ * Z₂), ?_, ?_⟩
  · rw [Units.val_mul, e₁, e₂, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_add]
    abel
  · have : cj τ (P₁ * P₂) V = cj τ P₂ (cj τ P₁ V) := funext fun g => twistedConj_mul₃ _ _ _ _
    rwa [this]

end ApproximationInductiveStep
end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology
open PadicHodge Matrix Filter PowerSeries

namespace PhiModuleTheory.T
noncomputable section
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime]

namespace ApproximationLimitSeries
open SubringExpansionSeries TruncatedExpansion GeneralLinearLift TwistedCocycleCyclotomicFixed ApproximationCocycleStep ApproximationInductiveStep SmallSequenceLimit FixedMatricesTower NormalizedTraceTwist

variable {Λ : Type} [NormedCommRing Λ] [NormedAlgebra ℂ_[p] Λ] {B : Type} [CommRing B]
  [TopologicalSpace B] {σ : Γ p → Λ →+* Λ} {τ : Γ p → B →+* B} {θ : B →+* Λ} {t : B}
  {j : Qp p →+* B} {ℓ : Λ → B} {n : ℕ} {H : Subgroup (Γ p)} {m : ℕ} {γ : Γ p} {C : ℝ} {R : Λ → Λ}

theorem limit [CompleteSpace Λ] [IsUltrametricDist Λ] (h1 : AdditiveH1Vanishing p) (hA : IsIsometricSemilinearAction σ)
    (hD : IsAdicThickening B σ τ θ t j ℓ) (hT : IsTateSenNormalisedTrace σ H m γ C R)
    {V₀ : Γ p → Matrix (Fin n) (Fin n) Λ} {Ti : Matrix (Fin n) (Fin n) Λ} (hb : LevelOneData σ H m γ R V₀ Ti)
    {U : Γ p → Matrix (Fin n) (Fin n) B} {M₁ : GL (Fin n) B}
    (st : ApproximationState σ τ θ t ℓ H m γ V₀ 1 1 (cj τ M₁ U)) :
    ∃ M : GL (Fin n) B, (∀ g ∈ H, (cj τ M U g).map θ = V₀ g) ∧ (∀ h ∈ CyclotomicKernelSubgroup₃ H, cj τ M U h = 1) ∧
      ∀ κ i k, HasTruncatedExpansionIn t ℓ (FixedSubring₂ σ (Hmm H m)) κ (cj τ M U γ i k) := by
  have L := lift_fixedSubring_of_isAdicThickening hD (isOpen_cyclotomicLevelSubgroup hT.op m) (σ := σ)
  obtain ⟨f, -, hf⟩ := dep_choice (fun k (M : GL (Fin n) B) => ApproximationState σ τ θ t ℓ H m γ V₀ (k + 1) (k + 1) (cj τ M U))
    (fun k M M' => MatrixDivisibleBy₂ (t ^ (k + 1)) (M'.val - M.val)) M₁ st (fun k M hM => by
      obtain ⟨P, Z, hP, hs⟩ := step h1 hA hD hT hb (Nat.le_add_left 1 k) hM
      refine ⟨M * P, ?_, M.val * Z, ?_⟩
      · have : cj τ (M * P) U = cj τ P (cj τ M U) := funext fun g => twistedConj_mul₃ _ _ _ _
        rw [this]; exact hs
      · rw [Units.val_mul, hP, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]; abel)
  have hL : ∀ i k, ∃ L, ∀ κ, t ^ κ ∣ L - (f κ).val i k := fun i k =>
    lim_dvd hD.cpl (fun κ => (f κ).val i k) fun κ =>
      (pow_dvd_pow t (Nat.le_succ κ)).trans (matrixDivisibleBy_iff.1 (hf κ).2 i k)
  choose Lm hLm using hL
  have hc : ∀ κ, MatrixDivisibleBy₂ (t ^ κ) (Matrix.of Lm - (f κ).val) := fun κ => matrixDivisibleBy_iff.2 fun i k => hLm i k κ
  have hu : IsUnit ((Matrix.of Lm).map θ).det := by
    have e : θ (f 1).val.det = ((f 1).val.map θ).det := RingHom.map_det θ _
    rw [map_theta_eq_of_matrixDivisibleBy_sub hD (by simpa using hc 1), ← e]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 (f 1).isUnit).map θ
  obtain ⟨M, hM⟩ := gl_lift hD.cpl θ hD.surj hD.ker _ hu
  have hcl : ∀ κ g, MatrixDivisibleBy₂ (t ^ κ) (cj τ M U g - cj τ (f κ) U g) := fun κ g =>
    Md_cj_sub_cj hD κ M (f κ) (hM ▸ hc κ) U g
  refine ⟨M, fun g hg => ?_, fun h hh => ?_, fun κ i k => ?_⟩
  · rw [map_theta_eq_of_matrixDivisibleBy_sub hD (by simpa using hcl 1 g), (hf 1).1.th g hg]
  · have : ∀ κ, MatrixDivisibleBy₂ (t ^ κ) (cj τ M U h - 1) := fun κ => by
      have e : cj τ M U h - 1 = (cj τ M U h - cj τ (f κ) U h) + (cj τ (f κ) U h - 1) := by abel
      rw [e]
      exact matrixDivisibleBy_add (hcl κ h) (matrixDivisibleBy_of_dvd (pow_dvd_pow t (Nat.le_succ κ)) ((hf κ).1.hi h hh))
    ext i k
    have := eq_zero_of_dvd hD.cpl fun κ => matrixDivisibleBy_iff.1 (this κ) i k
    simpa [sub_eq_zero] using this
  · obtain ⟨c, hc'⟩ := matrixDivisibleBy_iff.1 (hcl κ γ) i k
    have e : cj τ M U γ i k = cj τ (f κ) U γ i k + t ^ κ * c := by
      rw [Matrix.sub_apply] at hc'
      linear_combination hc'
    rw [e]
    exact hasTruncatedExpansionIn_add L _ _ _ (hasTruncatedExpansionIn_of_succ L κ _ ((hf κ).1.ga i k)) (Dk_pow_mul L κ c)

theorem comm_tw (hD : IsAdicThickening B σ τ θ t j ℓ) {V : Γ p → Matrix (Fin n) (Fin n) B} (hV : IsContinuousMatrixOneCocycle τ H V)
    (hi : ∀ h ∈ CyclotomicKernelSubgroup₃ H, V h = 1) {g γ : Γ p} (hg : g ∈ H) (hγ : γ ∈ H) :
    V γ * (V g).map (τ γ) = V g * (V γ).map (τ g) := by
  have hc := comm_mem hγ hg
  have e : γ * g = (g * γ) * ((g * γ)⁻¹ * (γ * g)) := by group
  rw [← hV.mul γ hγ g hg, ← hV.mul g hg γ hγ, e, hV.mul _ (H.mul_mem hg hγ) _ (cyclotomicKernelSubgroup_le H hc),
    hi _ hc, map_one', Matrix.mul_one]

theorem hasExpansion_matrix_mul {F : Subring Λ} (L : IsSectionWithPrincipalKernel θ t ℓ F) {s : ℕ} {X Y : Matrix (Fin n) (Fin n) B}
    (hX : ∀ i k, HasTruncatedExpansionIn t ℓ F s (X i k)) (hY : ∀ i k, HasTruncatedExpansionIn t ℓ F s (Y i k)) (i k : Fin n) :
    HasTruncatedExpansionIn t ℓ F s ((X * Y) i k) := by
  rw [Matrix.mul_apply]
  exact hasTruncatedExpansionIn_sum L s _ _ fun l _ => hasTruncatedExpansionIn_mul L s _ _ (hX i l) (hY l k)

theorem action_uniformizer_eq_cyclotomic_mul (hA : IsIsometricSemilinearAction σ) (hD : IsAdicThickening B σ τ θ t j ℓ) {K : Subgroup (Γ p)}
    (hK : IsOpen (K : Set (Γ p))) (g : Γ p) : τ g t = ℓ (chU Λ g) * t := by
  rw [hD.τt, j_eps hA hD hK]

theorem hasExpansion_of_mem_level (hA : IsIsometricSemilinearAction σ) (hD : IsAdicThickening B σ τ θ t j ℓ) (hT : IsTateSenNormalisedTrace σ H m γ C R)
    {V₀ : Γ p → Matrix (Fin n) (Fin n) Λ} {Ti : Matrix (Fin n) (Fin n) Λ} (hb : LevelOneData σ H m γ R V₀ Ti)
    {V : Γ p → Matrix (Fin n) (Fin n) B} (hV : IsContinuousMatrixOneCocycle τ H V) (hth : ∀ g ∈ H, (V g).map θ = V₀ g)
    (hi : ∀ h ∈ CyclotomicKernelSubgroup₃ H, V h = 1) (hγ : ∀ κ i k, HasTruncatedExpansionIn t ℓ (FixedSubring₂ σ (Hmm H m)) κ (V γ i k))
    {g : Γ p} (hg : g ∈ Hmm H m) (κ : ℕ) : ∀ i k, HasTruncatedExpansionIn t ℓ (FixedSubring₂ σ (Hmm H m)) κ (V g i k) := by
  have hK := isOpen_cyclotomicLevelSubgroup hT.op m
  have L := lift_fixedSubring_of_isAdicThickening hD hK (σ := σ)
  have hγH : γ ∈ H := Hmm_le H m hT.mem
  have hgH : g ∈ H := Hmm_le H m hg
  have hle := Hinf_le_Hmm_level H m
  have hfx : ∀ {x : Γ p}, x ∈ Hmm H m → ∀ a ∈ FixedSubring₂ σ (Hmm H m), τ x (ℓ a) = ℓ a :=
    fun hx a ha => tau_ell hD hK ha hx
  have hmp : ∀ {x : Γ p}, x ∈ Hmm H m → ∀ (s : ℕ) (y : B), HasTruncatedExpansionIn t ℓ (FixedSubring₂ σ (Hmm H m)) s y →
      HasTruncatedExpansionIn t ℓ (FixedSubring₂ σ (Hmm H m)) s (τ x y) := fun {x} hx s y hy =>
    hasTruncatedExpansionIn_map L (τ x) (cyclotomicCharacterUnit_mem_fixedSubring hA _ x) (hfx hx) (action_uniformizer_eq_cyclotomic_mul hA hD hK x) s y hy
  induction κ with
  | zero => intro _ _; trivial
  | succ κ ih =>
    choose E Q hE hQ using fun i k => exists_eq_add_pow_mul_of_hasTruncatedExpansionIn L κ _ (ih i k)
    obtain ⟨Y, eY⟩ : ∃ Y : Matrix (Fin n) (Fin n) Λ, Y = (Matrix.of Q).map θ := ⟨_, rfl⟩
    have hG : V g = Matrix.of E + t ^ κ • Matrix.of Q := by
      ext i k; simp [hQ i k]
    have hY : Mfx σ (CyclotomicKernelSubgroup₃ H) Y := fun i k h hh => by
      have d := matrixDivisibleBy_iff.1 (cyc_fix (κ := κ + 1) hD hV (fun h hh => by rw [hi h hh, sub_self]; exact matrixDivisibleBy_zero _)
        hgH hh) i k
      simp only [Matrix.sub_apply, Matrix.map_apply, hQ i k] at d
      have := coef_fix L (τ h) (fun a ha => tau_ell hD hK ha (hle hh)) (tau_t_inf hD hh) (hE i k _) d
      rw [hD.θτ] at this
      simpa [eY] using this
    obtain ⟨N, eN⟩ : ∃ N, N = j (epsL γ) ^ κ • (V γ * (Matrix.of Q).map (τ γ)) -
      Matrix.of Q * (V γ).map (τ g) := ⟨_, rfl⟩
    have e1 : t ^ κ • N = Matrix.of E * (V γ).map (τ g) - V γ * (Matrix.of E).map (τ γ) := by
      have c := comm_tw hD hV hi hgH hγH
      rw [hG, map_ad, matrix_map_ringHom_smul, tau_t_pow_eq hD, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
        Matrix.mul_smul] at c
      rw [eN]
      linear_combination (norm := module) c
    have hNd : ∀ i k, HasTruncatedExpansionIn t ℓ (FixedSubring₂ σ (Hmm H m)) (κ + 1) (t ^ κ * N i k) := fun i k => by
      have := congrFun (congrFun e1 i) k
      simp only [Matrix.smul_apply, smul_eq_mul] at this
      rw [this]
      exact hasTruncatedExpansionIn_sub L _ (hasExpansion_matrix_mul L (fun i k => hE i k _) (fun i k => hmp hg _ _ (hγ _ i k)) i k)
        (hasExpansion_matrix_mul L (hγ _) (fun i k => hmp hT.mem _ _ (hE i k _)) i k)
    have hN : Mfx σ (Hmm H m) (N.map θ) := fun i k => theta_mem_of_hasTruncatedExpansionIn_pow_mul L κ _ (hNd i k)
    have hT0 : (V₀ γ).map (σ g) = V₀ γ := matrixFixed_iff_map_eq.1 (hb.fx γ hT.mem) g hg
    have eN2 : N.map θ = (((chU Λ γ : Λ) ^ κ • V₀ γ) * Y.map (σ γ)) - Y * V₀ γ := by
      rw [eN, map_theta_twist_first_order_term hD, map_th_tau hD, hth γ hγH, hT0, ← eY, Matrix.smul_mul]
    have hw : Mfx σ (Hmm H m) Y := by
      refine hb.t1 κ Y hY ?_
      have e : ((chU Λ γ : Λ) ^ κ • V₀ γ) * Y.map (σ γ) * Ti - Y = N.map θ * Ti := by
        rw [eN2, Matrix.sub_mul, Matrix.mul_assoc Y, hb.ri, Matrix.mul_one]
      rw [e]
      exact matrixFixed_mul hN hb.tf
    intro i k
    rw [hQ i k]
    refine hasExpansion_add_pow_mul L (hE i k _) ?_
    have : θ (Q i k) = Y i k := by simp [eY]
    rw [this]
    exact hw i k

theorem ser_cont (hD : IsAdicThickening B σ τ θ t j ℓ) {K : Subgroup (Γ p)} (hK : IsOpen (K : Set (Γ p)))
    {S : Set (Γ p)} {y : Γ p → B} (hc : ContinuousOn y S)
    (hy : ∀ g ∈ S, ∀ κ, HasTruncatedExpansionIn t ℓ (FixedSubring₂ σ K) κ (y g)) (k : ℕ) :
    ContinuousOn (fun g => coeff k (ser θ t ℓ (y g))) S := by
  have L := lift_fixedSubring_of_isAdicThickening hD hK (σ := σ)
  have := hD.ring
  have hd : ∀ (k : ℕ) (g : Γ p), g ∈ S → ∀ κ, HasTruncatedExpansionIn t ℓ (FixedSubring₂ σ K) κ ((sh θ t ℓ)^[k] (y g)) := fun k g hg => by
    induction k with
    | zero => exact hy g hg
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hasTruncatedExpansionIn_shift L ih
  have hm : ∀ k, ContinuousOn (fun g => t ^ k * (sh θ t ℓ)^[k] (y g)) S := fun k => by
    induction k with
    | zero => simpa using hc
    | succ k ih =>
      have c1 := hD.div k (fun g => (sh θ t ℓ)^[k] (y g)) S ih
      have c2 := hD.lc K hK (fun g => θ ((sh θ t ℓ)^[k] (y g))) S
        (fun g hg => (sh_spec L (hd k g hg 1)).1) c1
      have c3 : ContinuousOn (fun g => t ^ k * (sh θ t ℓ)^[k] (y g) -
          t ^ k * ℓ (θ ((sh θ t ℓ)^[k] (y g)))) S := ih.sub ((continuousOn_const (c := t ^ k)).mul c2)
      refine c3.congr fun g hg => ?_
      have e := (sh_spec L (hd k g hg 1)).2.2
      simp only [Function.iterate_succ_apply']
      linear_combination (-t ^ k) * e
  have := hD.div k (fun g => (sh θ t ℓ)^[k] (y g)) S (hm k)
  simpa [ser] using this

end ApproximationLimitSeries
end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology
open PadicHodge Matrix Filter PowerSeries

namespace PhiModuleTheory.T
noncomputable section
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime]

namespace ApproximationBaseCase
open SubringExpansionSeries TruncatedExpansion GeneralLinearLift TwistedCocycleCyclotomicFixed ApproximationCocycleStep ApproximationInductiveStep SmallSequenceLimit FixedMatricesTower NormalizedTraceTwist

variable {Λ : Type} [NormedCommRing Λ] [NormedAlgebra ℂ_[p] Λ] {B : Type} [CommRing B]
  [TopologicalSpace B] {σ : Γ p → Λ →+* Λ} {τ : Γ p → B →+* B} {θ : B →+* Λ} {t : B}
  {j : Qp p →+* B} {ℓ : Λ → B} {n : ℕ} {H : Subgroup (Γ p)} {m : ℕ} {γ : Γ p} {C : ℝ} {R : Λ → Λ}

theorem isContinuousCocycle_map_theta (hD : IsAdicThickening B σ τ θ t j ℓ) {U : Γ p → Matrix (Fin n) (Fin n) B} (hU : IsContinuousMatrixOneCocycle τ H U) :
    IsContinuousMatrixOneCocycle σ H (fun g => (U g).map θ) where
  one := by simp only [hU.one, map_one']
  mul g hg h hh := by simp only [hU.mul g hg h hh, Matrix.map_mul, map_th_tau hD]
  cont := by
    have := hD.ring
    rw [continuousOn_iff_continuous_restrict]
    refine continuous_matrix fun i k => ?_
    have c0 : ContinuousOn (fun h => U h i k) H :=
      (continuous_id.matrix_elem i k).comp_continuousOn hU.cont
    exact continuousOn_iff_continuous_restrict.1
      (hD.div 0 (fun h => U h i k) H (by simpa using c0))

theorem v0_mul (hA : IsIsometricSemilinearAction σ) {Ub V₀ : Γ p → Matrix (Fin n) (Fin n) Λ} (hU : IsContinuousMatrixOneCocycle σ H Ub)
    {M₀ : GL (Fin n) Λ} (e : ∀ g ∈ H, Ub g * M₀.val.map (σ g) = M₀.val * V₀ g) {g h : Γ p}
    (hg : g ∈ H) (hh : h ∈ H) : V₀ (g * h) = V₀ g * (V₀ h).map (σ g) := by
  have k : M₀.val * V₀ (g * h) = M₀.val * (V₀ g * (V₀ h).map (σ g)) := by
    have a : M₀.val.map (σ (g * h)) = (M₀.val.map (σ h)).map (σ g) := by
      ext i k; simp [hA.mul]
    rw [← e _ (H.mul_mem hg hh), hU.mul g hg h hh, a, Matrix.mul_assoc, ← Matrix.map_mul, e h hh,
      Matrix.map_mul, ← Matrix.mul_assoc, e g hg, Matrix.mul_assoc]
  have := congrArg (M₀⁻¹.val * ·) k
  simpa only [← Matrix.mul_assoc, P_inv_mul, Matrix.one_mul] using this

theorem coe_cyclotomicUnit_eq (g : Γ p) : (chU Λ g : Λ) =
    ((algebraMap ℂ_[p] Λ).comp ((algebraMap (Qp p) ℂ_[p]).comp (algebraMap ℤ_[p] (Qp p)))) (chi g) := rfl

theorem nrm_z (h1 : ‖(1 : Λ)‖ ≤ 1) (a : ℤ_[p]) :
    ‖((algebraMap ℂ_[p] Λ).comp ((algebraMap (Qp p) ℂ_[p]).comp (algebraMap ℤ_[p] (Qp p)))) a‖ ≤ ‖a‖ := by
  rw [RingHom.comp_apply, norm_algebraMap, RingHom.comp_apply]
  have e : ‖algebraMap (Qp p) ℂ_[p] (algebraMap ℤ_[p] (Qp p) a)‖ = ‖a‖ := by
    rw [← norm_algebraMap_padicInt₆ a]; exact PadicComplex.norm_extends _ _
  rw [e]
  exact mul_le_of_le_one_right (norm_nonneg _) h1

theorem norm_cyclotomicUnit_le_one (h1 : ‖(1 : Λ)‖ ≤ 1) (g : Γ p) : ‖(chU Λ g : Λ)‖ ≤ 1 := by
  rw [coe_cyclotomicUnit_eq]
  exact (nrm_z h1 _).trans (PadicInt.norm_le_one _)

theorem norm_cyclotomicUnit_sub_one_le (h1 : ‖(1 : Λ)‖ ≤ 1) (g : Γ p) : ‖(chU Λ g : Λ) - 1‖ ≤ ‖chi g - 1‖ := by
  rw [coe_cyclotomicUnit_eq, ← map_one ((algebraMap ℂ_[p] Λ).comp ((algebraMap (Qp p) ℂ_[p]).comp (algebraMap ℤ_[p] (Qp p)))),
    ← map_sub]
  exact nrm_z h1 _

theorem cyclotomicUnit_pow (g : Γ p) (κ : ℕ) : (chU Λ g : Λ) ^ κ = chU Λ (g ^ κ) := by
  rw [coe_cyclotomicUnit_eq, coe_cyclotomicUnit_eq, chi_pow, map_pow]

theorem entriesNormLe_cyclotomic_pow_smul_sub_one [IsUltrametricDist Λ] (h1 : ‖(1 : Λ)‖ ≤ 1) {r : ℝ} (hm : (p : ℝ) ^ (-m : ℤ) ≤ r)
    (hγ : γ ∈ Hmm H m) {T : Matrix (Fin n) (Fin n) Λ} (hT : EntriesNormLe₃ r (T - 1)) (κ : ℕ) :
    EntriesNormLe₃ r (((chU Λ γ : Λ) ^ κ • T) - 1) := by
  have e : ((chU Λ γ : Λ) ^ κ • T) - 1 = (chU Λ γ : Λ) ^ κ • (T - 1) + ((chU Λ γ : Λ) ^ κ - 1) • 1 := by
    module
  rw [e, cyclotomicUnit_pow]
  refine entriesNormLe_add₂ (fun i k => ?_) (fun i k => ?_)
  · rw [Matrix.smul_apply, smul_eq_mul]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (norm_cyclotomicUnit_le_one h1 _)).trans (hT i k))
  · rw [Matrix.smul_apply, smul_eq_mul]
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (entriesNormLe_one₂ h1 i k)).trans ?_)
    exact ((norm_cyclotomicUnit_sub_one_le h1 _).trans (mem_Hmm.1 ((Hmm H m).pow_mem hγ κ)).2).trans hm

theorem levelOneData_of_cocycle [CompleteSpace Λ] [IsUltrametricDist Λ] (h2 : TwistPerturbation p) (hA : IsIsometricSemilinearAction σ)
    (hT : IsTateSenNormalisedTrace σ H m γ C R) (hC : 1 ≤ C) {r : ℝ} (hr0 : 0 ≤ r) (hrC : r * C < 1)
    (hm : (p : ℝ) ^ (-m : ℤ) ≤ r) {V₀ : Γ p → Matrix (Fin n) (Fin n) Λ}
    (hinf : ∀ h ∈ CyclotomicKernelSubgroup₃ H, V₀ h = 1) (hfx : ∀ g ∈ Hmm H m, Mfx σ (Hmm H m) (V₀ g))
    (hsm : ∀ g ∈ H, EntriesNormLe₃ r (V₀ g - 1))
    (hmul : ∀ g ∈ H, ∀ h ∈ H, V₀ (g * h) = V₀ g * (V₀ h).map (σ g)) :
    LevelOneData σ H m γ R V₀ (V₀ γ⁻¹) := by
  have hγ := hT.mem
  have hγi : γ⁻¹ ∈ Hmm H m := (Hmm H m).inv_mem hγ
  have hγH := Hmm_le H m hγ
  have hγiH := Hmm_le H m hγi
  have h11 : V₀ 1 = 1 := hinf 1 (CyclotomicKernelSubgroup₃ H).one_mem
  have hfa : ∀ κ : ℕ, Mfx σ (Hmm H m) ((chU Λ γ : Λ) ^ κ • V₀ γ) := fun κ i k => by
    rw [Matrix.smul_apply, smul_eq_mul]
    exact fixedBySubgroup_mul (((FixedSubring₂ σ (Hmm H m)).pow_mem (cyclotomicCharacterUnit_mem_fixedSubring hA _ γ) κ)) (hfx γ hγ i k)
  have tw := fun κ : ℕ => h2 Λ σ H m γ C r R n n ((chU Λ γ : Λ) ^ κ • V₀ γ) (V₀ γ⁻¹) hA hT hC hr0 hrC
    (hfa κ) (hfx _ hγi) (entriesNormLe_cyclotomic_pow_smul_sub_one hA.nrm hm hγ (hsm γ hγH) κ) (hsm _ hγiH)
  refine ⟨hinf, hfx, ?_, ?_, hfx _ hγi, fun κ Y h1 h3 => (tw κ).1 Y h1 h3, fun κ X r' h1 h3 => ?_⟩
  · have := hmul _ hγiH _ hγH
    rwa [inv_mul_cancel, h11, matrixFixed_iff_map_eq.1 (hfx γ hγ) _ hγi, eq_comm] at this
  · have := hmul _ hγH _ hγiH
    rwa [mul_inv_cancel, h11, matrixFixed_iff_map_eq.1 (hfx _ hγi) _ hγ, eq_comm] at this
  · obtain ⟨Y, hY, e, -⟩ := (tw κ).2 X r' h1 h3
    exact ⟨Y, fun i k => (hY i k).1, e⟩

theorem st_one (hD : IsAdicThickening B σ τ θ t j ℓ) (hH : IsOpen (H : Set (Γ p)))
    {U : Γ p → Matrix (Fin n) (Fin n) B} (hU : IsContinuousMatrixOneCocycle τ H U) {M₀ : GL (Fin n) Λ}
    {V₀ : Γ p → Matrix (Fin n) (Fin n) Λ}
    (e : ∀ g ∈ H, (U g).map θ * M₀.val.map (σ g) = M₀.val * V₀ g)
    (hinf : ∀ h ∈ CyclotomicKernelSubgroup₃ H, V₀ h = 1) (hγ : γ ∈ H) (hfx : Mfx σ (Hmm H m) (V₀ γ)) :
    ∃ M₁ : GL (Fin n) B, ApproximationState σ τ θ t ℓ H m γ V₀ 1 1 (cj τ M₁ U) := by
  obtain ⟨Z, hZ⟩ := exists_lift hD M₀.val
  obtain ⟨M₁, hM⟩ := gl_lift hD.cpl θ hD.surj hD.ker Z (by
    rw [hZ]; exact (Matrix.isUnit_iff_isUnit_det _).1 M₀.isUnit)
  have hinv : M₁⁻¹.val.map θ = M₀⁻¹.val := by
    have a : M₁⁻¹.val.map θ * M₀.val = 1 := by
      rw [← hZ, ← hM, ← Matrix.map_mul, P_inv_mul, map_one']
    calc M₁⁻¹.val.map θ = M₁⁻¹.val.map θ * (M₀.val * M₀⁻¹.val) := by rw [P_mul_inv, Matrix.mul_one]
      _ = M₀⁻¹.val := by rw [← Matrix.mul_assoc, a, Matrix.one_mul]
  have hth : ∀ g ∈ H, (cj τ M₁ U g).map θ = V₀ g := fun g hg => by
    rw [cj, Matrix.map_mul, Matrix.map_mul, hinv, map_th_tau hD, hM, hZ, Matrix.mul_assoc, e g hg,
      ← Matrix.mul_assoc, P_inv_mul, Matrix.one_mul]
  have L := lift_fixedSubring_of_isAdicThickening hD (isOpen_cyclotomicLevelSubgroup hH m) (σ := σ)
  refine ⟨M₁, isContinuousCocycle_cj hD M₁ hU, hth, fun h hh => ?_, fun i k => ?_⟩
  · rw [pow_one]
    refine matrixDivisibleBy_sub_of_map_theta_eq hD ?_
    rw [hth h (cyclotomicKernelSubgroup_le H hh), hinf h hh, map_one']
  · have := hasExpansion_add_pow_mul (κ := 0) L (hasTruncatedExpansionIn_zero L 1) (c := cj τ M₁ U γ i k) (by
      have a := congrFun (congrFun (hth γ hγ) i) k
      simp only [Matrix.map_apply] at a
      rw [a]
      exact hfx i k)
    simpa using this

end ApproximationBaseCase
end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology
open PadicHodge Matrix Filter PowerSeries

namespace PhiModuleTheory.T
noncomputable section
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime]

namespace DecompletionOverThickening
open SubringExpansionSeries TruncatedExpansion GeneralLinearLift TwistedCocycleCyclotomicFixed ApproximationCocycleStep ApproximationInductiveStep ApproximationLimitSeries ApproximationBaseCase SmallSequenceLimit FixedMatricesTower NormalizedTraceTwist

section
variable {Λ : Type} [NormedCommRing Λ] [NormedAlgebra ℂ_[p] Λ] {B : Type} [CommRing B]
  [TopologicalSpace B] {σ : Γ p → Λ →+* Λ} {τ : Γ p → B →+* B} {θ : B →+* Λ} {t : B}
  {j : Qp p →+* B} {ℓ : Λ → B} {n : ℕ} {H : Subgroup (Γ p)} {m : ℕ} {γ : Γ p} {C : ℝ} {R : Λ → Λ}

def ExpansionMatrix (θ : B →+* Λ) (t : B) (ℓ : Λ → B) (V : Γ p → Matrix (Fin n) (Fin n) B) (g : Γ p) :
    Matrix (Fin n) (Fin n) Λ⟦X⟧ := Matrix.of fun i k => ser θ t ℓ (V g i k)

theorem wf_apply (V : Γ p → Matrix (Fin n) (Fin n) B) (g : Γ p) (i k : Fin n) :
    ExpansionMatrix θ t ℓ V g i k = ser θ t ℓ (V g i k) := rfl

theorem fin_W (hA : IsIsometricSemilinearAction σ) (hD : IsAdicThickening B σ τ θ t j ℓ) (hT : IsTateSenNormalisedTrace σ H m γ C R)
    {V₀ : Γ p → Matrix (Fin n) (Fin n) Λ} {V : Γ p → Matrix (Fin n) (Fin n) B} (hV : IsContinuousMatrixOneCocycle τ H V)
    (hth : ∀ g ∈ H, (V g).map θ = V₀ g) (hi : ∀ h ∈ CyclotomicKernelSubgroup₃ H, V h = 1)
    (hall : ∀ g ∈ Hmm H m, ∀ κ i k, HasTruncatedExpansionIn t ℓ (FixedSubring₂ σ (Hmm H m)) κ (V g i k))
    (hsm : ∀ g ∈ H, EntriesNormLe₃ ((p : ℝ) ^ (-2 : ℤ)) (V₀ g - 1)) :
    IsPowerSeriesCocycle (Hmm H m) γ (chU Λ) (ExpansionMatrix θ t ℓ V) ∧ ∀ g ∈ Hmm H m, (∀ i k, HasAdicExpansion t ℓ (V g i k) (ExpansionMatrix θ t ℓ V g i k)) ∧
      ∀ κ i k, Fxd σ (Hmm H m) (coeff κ (ExpansionMatrix θ t ℓ V g i k)) := by
  have hK := isOpen_cyclotomicLevelSubgroup hT.op m
  have L := lift_fixedSubring_of_isAdicThickening hD hK (σ := σ)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hfc : ∀ g ∈ Hmm H m, ∀ i k, Fco (FixedSubring₂ σ (Hmm H m)) (ExpansionMatrix θ t ℓ V g i k) := fun g hg i k κ =>
    coeff_expansionSeries_mem L κ _ fun s => hall g hg s i k
  have hex : ∀ g ∈ Hmm H m, ∀ i k, HasAdicExpansion t ℓ (V g i k) (ExpansionMatrix θ t ℓ V g i k) := fun g hg i k κ =>
    ser_exp L κ _ fun s => hall g hg s i k
  refine ⟨⟨hK, hT.mem, fun h => ?_, ?_, fun g hg => ?_, fun g hg h hh => ?_, fun h hh => ?_,
    fun k i l => ?_, fun g hg => ?_⟩, fun g hg => ⟨hex g hg, fun κ i k => hfc g hg i k κ⟩⟩
  · have := hT.gen
    rw [h, sub_self, norm_zero] at this
    exact (zpow_pos (by linarith) _).ne this
  · rw [hT.gen]
    exact zpow_le_zpow_right₀ hp1.le (by have := hT.two; omega)
  · rw [hT.gen]
    exact (mem_Hmm.1 hg).2
  · ext1 i k
    have hgh := (Hmm H m).mul_mem hg hh
    have hgH := Hmm_le H m hg
    have hhH := Hmm_le H m hh
    have hf2 : ∀ l, Fco (FixedSubring₂ σ (Hmm H m)) (rescale (chU Λ g : Λ) (ExpansionMatrix θ t ℓ V h l k)) := fun l =>
      coeffs_mem_rescale (hfc h hh l k) (cyclotomicCharacterUnit_mem_fixedSubring hA _ g)
    rw [Matrix.mul_apply]
    simp only [Matrix.map_apply]
    refine hasAdicExpansion_unique L (hfc _ hgh i k) (coeffs_mem_sum _ _ fun l _ => coeffs_mem_mul (hfc g hg i l) (hf2 l))
      (hex _ hgh i k) ?_
    rw [hV.mul g hgH h hhH, Matrix.mul_apply]
    simp only [Matrix.map_apply]
    refine exp_sum L _ _ _ (fun l _ => coeffs_mem_mul (hfc g hg i l) (hf2 l)) fun l _ =>
      exp_mul L (hfc g hg i l) (hf2 l) (hex g hg i l) ?_
    exact exp_map L (τ g) (cyclotomicCharacterUnit_mem_fixedSubring hA _ g) (fun a ha => tau_ell hD hK ha hg) (action_uniformizer_eq_cyclotomic_mul hA hD hK g)
      (hfc h hh l k) (hex h hh l k)
  · obtain ⟨a, b⟩ := mem_cyclotomicKernelSubgroup_iff.1 hh
    have hh1 : h ∈ CyclotomicKernelSubgroup₃ H := mem_cyclotomicKernelSubgroup_iff.2 ⟨Hmm_le H m a, b⟩
    have e := hi h hh1
    ext1 i k
    have h2 := hex h a i k
    rw [e] at h2
    by_cases hik : i = k
    · subst hik
      rw [Matrix.one_apply_eq] at h2 ⊢
      exact hasAdicExpansion_unique L (hfc h a i i) coeffMem_one h2 (exp_one L)
    · rw [Matrix.one_apply_ne hik] at h2 ⊢
      exact hasAdicExpansion_unique L (hfc h a i k) coeffs_mem_zero h2 (exp_zero L)
  · have c0 : ContinuousOn (fun h => V h i l) H :=
      (continuous_id.matrix_elem i l).comp_continuousOn hV.cont
    exact ser_cont hD hK (c0.mono (Hmm_le H m)) (fun g hg κ => hall g hg κ i l) k
  · have e : (ExpansionMatrix θ t ℓ V g).map constantCoeff = V₀ g := by
      rw [← hth g (Hmm_le H m hg)]
      ext i k
      simp [wf_apply, ser]
    rw [e]
    exact hsm g (Hmm_le H m hg)

end

theorem decompletion_over_thickening (p : ℕ) [Fact p.Prime] : DecompletionOverLambda p → AdditiveH1Vanishing p → TwistPerturbation p → DecompletionOverAdicThickening p := by
  intro h0 h1 h2 C hC
  obtain ⟨c₀, hc0, hc0C, hdec⟩ := h0 C hC
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨r, er⟩ : ∃ r, r = min c₀ ((p : ℝ) ^ (-2 : ℤ)) := ⟨_, rfl⟩
  have hr : 0 < r := by rw [er]; exact lt_min hc0 (zpow_pos hp0 _)
  have hrc : r ≤ c₀ := by rw [er]; exact min_le_left _ _
  have hr2 : r ≤ (p : ℝ) ^ (-2 : ℤ) := by rw [er]; exact min_le_right _ _
  refine ⟨min (r * c₀) r, lt_min (mul_pos hr hc0) hr, ?_⟩
  intro Λ _ _ _ _ B _ _ σ τ θ t j ℓ H m γ R n U hA hD hT hm hU hs
  have hb1 := isContinuousCocycle_map_theta hD hU
  obtain ⟨M₀, V₀, e1, e2, e3, e4⟩ := hdec Λ σ H m γ R n _ r hA hT hb1 hr hrc
    fun g hg => entriesNormLe_mono₂ (hs g hg) (min_le_left _ _)
  have hrC : r * C < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hrc (by linarith)) hc0C
  have hb := levelOneData_of_cocycle h2 hA hT hC hr.le hrC (hm.trans (min_le_right _ _)) e2 e3 e4
    fun g hg h hh => v0_mul hA hb1 e1 hg hh
  obtain ⟨M₁, st⟩ := st_one hD hT.op hU e1 e2 (Hmm_le H m hT.mem) (e3 γ hT.mem)
  obtain ⟨M, l1, l2, l3⟩ := limit h1 hA hD hT hb st
  have hV := isContinuousCocycle_cj hD M hU
  obtain ⟨hP, hE⟩ := fin_W hA hD hT hV l1 l2
    (fun g hg κ => hasExpansion_of_mem_level hA hD hT hb hV l1 l2 l3 hg κ) fun g hg => entriesNormLe_mono₂ (e4 g hg) hr2
  exact ⟨M, cj τ M U, ExpansionMatrix θ t ℓ (cj τ M U), hP, fun g hg =>
    ⟨(mul_twistedConj_eq M U g).symm, (hE g hg).1, (hE g hg).2⟩⟩

end DecompletionOverThickening

theorem decompletion_over_thickening_of_h1 (p : ℕ) [Fact p.Prime] : DecompletionOverLambda p → AdditiveH1Vanishing p → TwistPerturbation p → DecompletionOverAdicThickening p := DecompletionOverThickening.decompletion_over_thickening p

end
end PhiModuleTheory.T
end
section

namespace PhiModuleTheory.T
variable (p : ℕ) [Fact p.Prime]
theorem normalisedTracesExist_holds : NormalisedTracesExist p := ts2 p (ts1 p)
theorem dec0Main : DecompletionOverLambda p := decompletion_of_almostEtaleDescent p (ts1 p)
theorem decBMain : DecompletionOverAdicThickening p := decompletion_over_thickening_of_h1 p (dec0Main p) (additive_H1_of_almostEtaleDescent p (ts1 p)) (twistPerturbation_holds p)
theorem critPMain : EigenbasisCriterionAtPoint p := critP p (eigenbasisOfEquations_holds p) (equationsOfOpenEigenbasis_holds p) (eigenbasis_mem_decompletion p (normalisedTracesExist_holds p) (twistPerturbation_holds p))
theorem lawSMain : SenPolynomialLaws p := senPolynomial_laws p (normalisedTracesExist_holds p) (twistPerturbation_holds p) (dec0Main p) (senOperator_of_factors_through_cyclotomic p)
theorem classicality_of_specialization (h : FamilyRingsAndPointsExist p) : ClA p :=
  clA p (normalisedTracesExist_holds p) (tateSenCoordinatewise_holds p) (decBMain p) (senOperator_of_factors_through_cyclotomic p) (evP p) (critPMain p) h (deRhamBasis_laws p) (lawSMain p)
end PhiModuleTheory.T
end
section

namespace PhiModuleTheory.T
variable (p : ℕ) [Fact p.Prime]
theorem clAMain : ClA p := classicality_of_specialization p (familyRingsAndPointsExist_holds p)
theorem clPMain : LimitsOfPointsProperty p := clP p (clAMain p) (deRhamBasis_laws p) (lawSMain p)
theorem finAMain : ApproxInvariantsFiniteModPow p := approximate_invariants_finite_mod_prime_pow p (normalisedTracesExist_holds p) (dec0Main p)
end PhiModuleTheory.T
end
