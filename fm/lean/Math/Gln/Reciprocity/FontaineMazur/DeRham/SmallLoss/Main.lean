import Gln.Reciprocity.FontaineMazur.DeRham.SmallLoss.StepMarkings
import Gln.Reciprocity.FontaineMazur.DeRham.TatePeriod.CombMarkings
import Gln.Reciprocity.FontaineMazur.DeRham.Loss.Defs
import Gln.Reciprocity.FontaineMazur.CurvesAndFibres

noncomputable section

open Real Set MetricLattice RealFiltration Discrete
open scoped BigOperators NNReal

namespace FontaineMazurTheory.DeRham.NoLoss

open Cover Fibres Tate

section

variable {Λ : DepthSpace} {K : Type} [Fintype K] [Group K] {P : PrimeDepths Λ} {bad : Finset ℕ} {law : ℕ → K → ℝ}
  (V : PlaceDepths P bad law) {G : Ground Λ} [Registers G] (ρ : K →* LocalPerm) {y : RealFiltration G.Sub} {J : ℕ}
  {A : Finset ℕ} {b M : ℝ}

theorem teethMarking_mul (u : ℝ) (g κ : K) : teethMarking ρ y J A u (g * κ) = (ρ κ)⁻¹ • teethMarking ρ y J A u g := by
  unfold teethMarking
  split_ifs
  · rw [map_mul, mul_inv_rev, mul_smul]
  · first | exact (smul_zero _).symm | exact (Ground.perm_zero _).symm | (rw [← RealFiltration.zero_smul y, smul_comm, RealFiltration.zero_smul, RealFiltration.zero_smul])

theorem eta_mul {z : Marking K G.toBundle} (hb : 0 < b) (h : ∀ u g κ, z u (g * κ) = (ρ κ)⁻¹ • z u g) (x : ℝ) (g κ : K) :
    eta V b z x (g * κ) = (ρ κ)⁻¹ • eta V b z x g := by
  rw [eta, eta, smul_comm, Ground.perm_barycentre (apart_depth V hb x _)]
  exact congrArg _ (barycentre_congr fun v _ => by rw [← mul_assoc, h])

theorem hasSize_teethMarking (hb : 0 < b) (hM : 3 ≤ M) (hJ : J + 1 ≤ M) (sub : A ⊆ .range J) (bounded : y.IsBounded M)
    (ht : HtLE y 0) : HasSize b M (teethMarking ρ y J A) := by
  have whole := Registers.hasSize_marking ρ hb le_rfl hM bounded ht
  have value (u κ) : ∃ v, teethMarking ρ y J A u κ = Registers.marking ρ y 1 v κ := by
    unfold teethMarking
    split_ifs
    exacts [⟨0, by simp [Registers.marking]⟩, ⟨1, by norm_num [Registers.marking]⟩]
  refine ⟨fun u hu => funext fun κ => if_neg ?_, fun u κ => ?_, fun u κ => ?_,
    (Finset.range (J + 1)).image fun i : ℕ => -((i : ℝ) / J), ?_, fun u v uv none => funext fun κ => ?_⟩
  · rintro ⟨i, hi, low, high⟩
    have le : (i + 1 : ℝ) / J ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Finset.mem_range.1 (sub hi)) J.cast_nonneg
    have one : 1 ≤ log M := by rw [le_log_iff_exp_le (by linarith)]; linarith [exp_one_lt_d9]
    exact hu ⟨by linarith, high.le.trans (neg_nonpos.2 (by positivity))⟩
  · obtain ⟨v, e⟩ := value u κ; exact e ▸ whole.isBounded v κ
  · obtain ⟨v, e⟩ := value u κ; exact e ▸ whole.htLE v κ
  · exact le_trans (by exact_mod_cast Finset.card_image_le.trans_eq (Finset.card_range _)) hJ
  · have e : (∃ i ∈ A, u ∈ tooth J i) ↔ ∃ i ∈ A, v ∈ tooth J i := exists_congr fun i => and_congr_right fun hi => by
      have lt := Finset.mem_range.1 (sub hi)
      have h1 := none _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega : i < J + 1)))
      have h2 := none _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega : i + 1 < J + 1)))
      push_cast at h2
      exact ⟨fun m => ⟨m.1.trans uv, not_le.1 fun le => h1 ⟨m.2.le, le⟩⟩,
        fun m => ⟨not_lt.1 fun lt => h2 ⟨lt.le, m.1⟩, uv.trans_lt m.2⟩⟩
    unfold teethMarking
    by_cases h : ∃ i ∈ A, u ∈ tooth J i
    · rw [if_pos h, if_pos (e.1 h)]
    · rw [if_neg h, if_neg (e.not.1 h)]

theorem _root_.FontaineMazurTheory.DeRham.IsEnergy.isRegularLoss {ϖ : Λ} {Δ : ℝ} {loss : (K → RealFiltration G.Sub) → ℝ} (h : IsEnergy ϖ Δ loss) :
    IsRegularLoss Δ loss where
  nonneg := h.const_nonneg
  zero := h.fixed (isInterleaved_self 0 le_rfl)
  translate := h.translate
  le_add {y y' R e} hR he b b' near := by
    have inf (κ) : ((y ⊓ y') κ).IsBounded R := ⟨le_inf (b κ).1 (b' κ).1, inf_le_left.trans (b κ).2⟩
    have h1 := (abs_le.1 (h.of_le hR inf b inf_le_left)).2
    have h2 := (abs_le.1 (h.of_le hR inf b' inf_le_right)).1
    have le : 𝔼 κ, ((y κ).mean - ((y ⊓ y') κ).mean) + 𝔼 κ, ((y' κ).mean - ((y ⊓ y') κ).mean) ≤ e := by
      rw [← Finset.expect_add_distrib]
      refine Finset.expect_le Finset.univ_nonempty fun κ _ => le_trans ?_ (near κ)
      have mass : CompleteMetricLattice.mass G.Sub = 1 := G.dim_eq
      have sq := dist_translate_sq (y κ ⊓ y' κ) (y κ ⊔ y' κ) ((y κ ⊔ y' κ).mean - (y κ ⊓ y' κ).mean) 0
      rw [mass, IsSortingLattice.dist_inf_sup] at sq
      have : (y κ ⊔ y' κ).mean - (y κ ⊓ y' κ).mean ≤ dist (y κ) (y' κ) :=
        le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg (by linarith [(sq_nonneg _).trans_eq sq])
      rw [Pi.inf_apply]
      linarith [mean_sup_add_mean_inf (y κ) (y' κ)]
    linarith [mul_le_mul_of_nonneg_left le (mul_nonneg h.const_nonneg hR)]

end

theorem exists_losesNothing : ∃ C : ℕ, ∀ {Λ : DepthSpace} {G : Ground Λ} [Registers G] {P : PrimeDepths Λ}
    {F : Type} [Field F] [NumberField F] [IsGalois ℚ F] {V : PlaceDepths P (Primes.ramified F) (Primes.law F)}
    {Q} {loss : (Gal(F/ℚ) → RealFiltration G.Sub) → ℝ} {γ 𝔡 Δ : ℝ} {ℓ : ℕ}, G.HasCurve V.toPlaces Q → ℓ.Prime →
    (∀ d > (0 : ℝ), ∃ (E B : Bundle Λ) (t : Tensor E G.toBundle B) (S : _ → E.Sub),
      IsCurve V.toPlaces Q d S ∧ IsLoss t S d (P ℓ) 𝔡 loss) → IsEnergy (P ℓ) Δ loss → 2 ≤ γ →
    (∀ p ∈ Primes.ramified F, (p : ℝ) ≤ γ) → NumberField.logRootDiscr F ≤ γ → 𝔡 ∈ Icc 0 (1000 * γ) → Δ ≤ 1000 * γ →
    LosesNothing V loss C γ := by
  obtain ⟨C₀, fibres⟩ := exists_hasFibres_of_galois
  obtain ⟨C₁, main⟩ := exists_loss_le C₀
  refine ⟨C₁ + 1000, ?_⟩
  intro Λ G _ P F _ _ _ V Q loss γ 𝔡 Δ ℓ curve hℓ curves energy two ramified discr h𝔡 hΔ ρ y J A M b x δ large hγ hJ sub bounded ht
    hb far low high congruent
  push_cast at large
  have hC : (0 : ℝ) ≤ C₁ := C₁.cast_nonneg
  have M1 : 1 ≤ M := by linarith
  have sq : 1000 * γ ≤ M ^ 2 := by nlinarith
  have pow : M ^ C₁ ≤ M ^ (C₁ + 1000) := pow_le_pow_right₀ M1 (by omega)
  have x0 : 0 ≤ x := by simpa using (one_le_pow₀ M1).trans far
  have δ0 : 0 < δ := lt_of_lt_of_le (by positivity) low
  refine main (γ' := NumberField.logRootDiscr F + 4) (𝔡 := 𝔡) (fibres curve two ramified discr) (fun d hd => ?_) hℓ
    (energy.isRegularLoss.mono (hΔ.trans sq)) ⟨h𝔡.1, h𝔡.2.trans sq⟩ (by linarith) (by linarith)
    (fun p hp => (ramified p hp).trans hγ) hb (hasSize_teethMarking ρ hb (by linarith) hJ sub bounded ht) (by linarith) ⟨low, high⟩
    (pow.trans far) fun p hp good range => Finset.expect_le Finset.univ_nonempty fun κ _ => ?_
  · obtain ⟨E, B, t, S, isCurve, isLoss⟩ := curves d hd
    exact ⟨E, B, t, S, Q, isCurve, curve.conductorLE, isLoss⟩
  · have e := eta_mul V ρ hb (teethMarking_mul ρ (y := y) (J := J) (A := A))
    have first := e x 1 κ
    rw [one_mul] at first
    simp only [first, e]
    rw [Registers.mismatch_perm V δ0.le]
    exact (congruent p hp good range.1 (range.2.trans (by gcongr; omega))).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) pow)

end FontaineMazurTheory.DeRham.NoLoss
