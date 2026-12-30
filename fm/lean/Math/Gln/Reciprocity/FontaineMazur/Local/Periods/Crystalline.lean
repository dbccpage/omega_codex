import Gln.Reciprocity.FontaineMazur.Local.Periods.Matrix
import Gln.Reciprocity.FontaineMazur.Local.Transport.FrobeniusBound

noncomputable section

open PeriodRingTheory Module Filter Matrix NumberField FontaineMazurTheory.Character FontaineMazurTheory.Local.Transport

namespace FontaineMazurTheory.Local.Periods

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime] {B : AdicBase ℓ}
  {bad : Finset ℕ} {m r w : ℕ} {R : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) B.Adic} (e : Ω →+* PadicAlgCl ℓ)

local notation "𝕜" => PadicAlgCl ℓ

theorem exists_extension (l : B.Adic →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) : ∃ L : 𝕜 →ₗ[ℚ_[ℓ]] ℚ_[ℓ], ∀ x, L (B.toCl x) = l x := by
  let b := finBasis ℤ_[ℓ] B.Adic
  let f : B.Adic →ₐ[ℤ_[ℓ]] 𝕜 := ⟨B.toCl, toCl_algebraMap B⟩
  have ind := (LinearIndependent.iff_fractionRing ℤ_[ℓ] ℚ_[ℓ]).1
    (b.linearIndependent.map' f.toLinearMap (LinearMap.ker_eq_bot.2 B.toCl_injective))
  obtain ⟨L, hL⟩ := ((Basis.span ind).constr ℚ_[ℓ] fun i => (l (b i) : ℚ_[ℓ])).exists_extend
  refine ⟨L, LinearMap.congr_fun (b.ext (f₁ := L.restrictScalars ℤ_[ℓ] ∘ₗ f.toLinearMap)
    (f₂ := Algebra.linearMap ℤ_[ℓ] ℚ_[ℓ] ∘ₗ l) fun i => ?_)⟩
  have := LinearMap.congr_fun hL (Basis.span ind i)
  rwa [Basis.constr_basis, Basis.span_apply] at this

theorem form_mem_deRham (dR : ∀ i j, (fun g => B.toCl (R g i j)) ∈ deRhamAlgClosure ℓ Ω) (l : Matrix (Fin r) (Fin r) B.Adic →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) :
    (fun g => (l (R g) : ℚ_[ℓ])) ∈ DeRham.Kummer.deRham (ℓ := ℓ) Ω ⊤ := by
  choose L hL using fun i j => exists_extension (l ∘ₗ singleLinearMap ℤ_[ℓ] i j)
  convert sum_mem (t := .univ) fun i _ => sum_mem (t := .univ) fun j _ => dR i j (L i j) with g
  conv_lhs => rw [matrix_eq_sum_single (R g)]
  simp [hL, PadicInt.coe_sum]

variable (R) in
structure IsSystem {μ : Type} [Fintype μ] (Φ : Matrix μ μ B.Adic) (D : Matrix μ (Fin r) B.Adic →ₗ[ℤ_[ℓ]] Bmax ℓ) : Prop where
  galois : ∀ (g : GalK ℚ_[ℓ]) Y, g • D (Y * R (restrict e g)) = D Y
  frobenius : ∀ Y, D (Φ * Y) = fr (D Y)
  dvd : ∀ Y, twoPiI ℓ ∣ D Y
  independent : ∀ Y : Matrix μ (Fin r) B.Adic, (∀ X : Matrix (Fin r) (Fin r) B.Adic, D (Y * X) = 0) → Y = 0

variable {e} {μ : Type} [Fintype μ] {Φ : Matrix μ μ B.Adic} {D : Matrix μ (Fin r) B.Adic →ₗ[ℤ_[ℓ]] Bmax ℓ}

set_option maxHeartbeats 800000 in
theorem IsSystem.exists_isCrystal (h : IsSystem R e Φ D) (form : IsIntegralForm B bad w R) (step : HasStep B m)
    (dR : ∀ i j, (fun g => B.toCl (R g i j)) ∈ deRhamAlgClosure ℓ Ω) {n κ : Type} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
    (b : Basis n ℤ_[ℓ] (Matrix (Fin r) (Fin r) B.Adic)) (c : Basis κ ℤ_[ℓ] (Matrix μ (Fin r) B.Adic)) :
    ∃ Ψ, IsCrystal R b c e (mulLeftLinearMap (Fin r) B.Adic Φ) Ψ := by
  obtain ⟨l, hl⟩ := exists_nondegenerate B r
  obtain ⟨Γ, inv⟩ := (isUnit_gram b l hl).exists_left_inv
  have back (Ψ : n → Bmax ℓ) : Ψ = Γ *ᵥ fun c => ∑ a, l (b c * b a) • Ψ a := by
    conv_lhs => rw [← one_mulVec Ψ, ← inv, ← mulVec_mulVec]
    rfl
  choose ψ period eq using fun Y : Matrix μ (Fin r) B.Adic => exists_isPeriod (ℓ := ℓ) (N := 0) b l hl (fun g => R (restrict e g))
    (D ∘ₗ mulLeftLinearMap (Fin r) ℤ_[ℓ] Y) fun g X => by simpa [Matrix.mul_assoc] using h.galois g (Y * X)
  simp only [LinearMap.comp_apply, mulLeftLinearMap_apply] at eq
  have unique (Y) (Ψ : n → Bmax ℓ) (k : ∀ X : Matrix (Fin r) (Fin r) B.Adic, D (Y * X) = ∑ a, l (X * b a) • Ψ a) : ψ Y = Ψ := by
    rw [back (ψ Y), back Ψ]; simp only [← k, ← eq]
  obtain ⟨d, hd⟩ := (eventually_all.2 fun i => eventually_all.2 fun a =>
    eventually_norm_le (ℓ := ℓ) (ψ (c i) a) (norm_ell_pos (ℓ := ℓ))).exists
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : Matrix μ (Fin r) B.Adic →ₗ[ℤ_[ℓ]] n → Bmax ℓ, ∀ Y, Ψ Y = fun a => (ℓ : Bmax ℓ) ^ d * ψ Y a := by
    refine ⟨IsLinearMap.mk' (fun Y a => (ℓ : Bmax ℓ) ^ d * ψ Y a) ⟨fun Y Z => ?_, fun x Y => ?_⟩, IsLinearMap.mk'_apply _⟩
    · rw [unique (Y + Z) (ψ Y + ψ Z) fun X => by simp only [Matrix.add_mul, map_add, eq, Pi.add_apply, smul_add, Finset.sum_add_distrib]]
      ext; simp only [Pi.add_apply, mul_add]
    · rw [unique (x • Y) (x • ψ Y) fun X => by simp only [Matrix.smul_mul, map_smul, eq, Pi.smul_apply, Finset.smul_sum, smul_comm x]]
      ext; simp only [Pi.smul_apply, mul_smul_comm]
  have periods (Y) : IsPeriod (leftRep R b ∘ restrict e) 0 (Ψ Y) := by rw [hΨ]; exact (period Y).ell_pow_mul d
  refine ⟨Ψ, periods, fun i a => ?_, fun Y a => ?_, fun α Y a => ?_, ?_⟩
  · rw [hΨ]
    refine isSmall_of_twoPiI_dvd (ℓ := ℓ) (hd i a) (.mul_left ?_ _)
    rw [back (ψ _)]
    simp only [← eq]
    exact Finset.dvd_sum fun _ _ => (h.dvd _).mul_left _
  · simp only [hΨ, mulLeftLinearMap_apply, map_mul, map_pow, map_natCast]
    rw [unique (Φ * Y) (fun a => fr (ψ Y a)) fun X => by
      simp only [Matrix.mul_assoc, h.frobenius, eq Y, map_sum, Algebra.smul_def (A := Bmax ℓ), map_mul, fr_algebraMap_int]]
  · simp only [hΨ]
    rw [unique (α • Y) (fun a => ∑ a', b.repr (α • b a') a • ψ Y a') fun X => ?_]
    · simp only [Finset.mul_sum, mul_smul_comm]
    rw [Matrix.smul_mul, ← Matrix.mul_smul, eq]
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    conv_lhs => rw [Matrix.smul_mul, ← Matrix.mul_smul, ← b.sum_repr (α • b a)]
    simp only [← Finset.sum_smul, Finset.mul_sum, map_sum, mul_smul_comm, map_smul l, smul_eq_mul, mul_comm]
  refine exists_left_inverse e (continuous_leftRep step R b form) (fun a a' => ?_) (fun _ => periods _) <|
    (LinearIndependent.iff_fractionRing ℤ_[ℓ] ℚ_[ℓ]).1 <| c.linearIndependent.map' Ψ <| LinearMap.ker_eq_bot'.2 fun Y zero => ?_
  · simp only [leftRep_apply]; exact form_mem_deRham dR (b.coord a ∘ₗ .mulRight _ (b a'))
  · have all (a) : ψ Y a = 0 := ((isUnit_ell (ℓ := ℓ)).pow d).mul_right_eq_zero.1 (congrFun ((hΨ Y).symm.trans zero) a)
    exact h.independent Y fun X => by simp only [eq, all, smul_zero, Finset.sum_const_zero]

instance {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {T : Sites K Λ} {q : ℕ} (s : Situation T q) :
    s.scale.Moderate (B.Level (Matrix μ (Fin r) B.Adic)) :=
  s.moderate (finrank B.Adic (Matrix μ (Fin r) B.Adic) * B.unit) fun k => by
    have := B.unit_pos
    rw [B.log_card_level, mul_right_comm]; gcongr; linarith

theorem IsSystem.hasPeriod (h : IsSystem R e Φ D) (form : IsIntegralForm B bad w R) (step : HasStep B m)
    (dR : ∀ i j, (fun g => B.toCl (R g i j)) ∈ deRhamAlgClosure ℓ Ω) {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ}
    [Registers G] (T : Tower K Ω G) {M : Window.Models} (windows : Window.HasWindows G T.places M) :
    HasPeriod T ℓ R (C := B.Level (Matrix μ (Fin r) B.Adic)) fun k => QuotSMulTop.map (B.gen ^ k) (mulLeftLinearMap (Fin r) B.Adic Φ) := by
  obtain ⟨Ψ, crystal⟩ := h.exists_isCrystal form step dR (finBasis _ _) (finBasis _ _)
  obtain ⟨L, y, mild, regular, generic⟩ := crystal.exists_isFrobeniusPeriod T step windows form
  exact ⟨L, _, mild, generic, fun 𝔔 _ _ => ⟨y, regular, fun _ h => h 𝔔⟩⟩

variable (e)

set_option maxHeartbeats 800000 in
theorem isSmall_of_matrix (ρ : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) 𝕜) (span : Submodule.span 𝕜 (Set.range ρ) = ⊤)
    (ar : IsArithmetic bad ⊤ w fun g => (ρ g).trace) (dR : ∀ i j, (ρ · i j) ∈ deRhamAlgClosure ℓ Ω) (D : (Fin r → 𝕜) →ₗ[ℚ_[ℓ]] Bmax ℓ)
    (hD : ∀ (g : GalK ℚ_[ℓ]) x, g • D (x ᵥ* ρ (restrict e g)) = D x) (dvd : ∀ x, twoPiI ℓ ∣ D x) {x} (ne : D x ≠ 0) {α : 𝕜}
    (le : ‖α‖ ≤ 1) (eigen : ∀ x, D (α • x) = fr (D x)) : Monodromy.IsSmall (ℓ ^ w) α := by
  have : NeZero r := ⟨by rintro rfl; exact ne (by rw [Subsingleton.elim x 0, map_zero])⟩
  obtain ⟨P, forms⟩ := exists_isIntegralForm ρ (Monodromy.continuous_of_trace span ar.continuous) span ar
  obtain ⟨c, pos, small⟩ := NormedField.exists_norm_lt ℚ_[ℓ] (show 0 < 1 / (‖x ᵥ* P⁻¹.val‖ + 1) by positivity)
  have le' (i) : ‖((c • x) ᵥ* P⁻¹.val) i‖ ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at small
    grw [norm_le_pi_norm _ i, smul_vecMul, norm_smul]
    linarith
  obtain ⟨B, ⟨⟨m, step⟩, -⟩, ⟨R, form, conj⟩, hy, ⟨α, rfl⟩, field⟩ := ((frequently_hasStep (nonempty_complexEmbedding ℓ).some).and_eventually
    (forms.and ((eventually_all.2 fun i => eventually_integer (le' i)).and ((eventually_integer le).and
      (eventually_imp_distrib_left.2 (eventually_mem_range (y := α))))))).exists
  choose y hy using hy
  let row : Matrix Unit (Fin r) B.Adic →ₗ[ℤ_[ℓ]] Fin r → 𝕜 :=
    { toFun X := (X.map B.toCl * P.val) ()
      map_add' _ _ := by ext; simp [mul_apply, add_mul, Finset.sum_add_distrib]
      map_smul' _ _ := by ext; simp [mul_apply, Finset.smul_sum] }
  have row_mul (X g) : row (X * R g) = row X ᵥ* ρ g := by
    change ((X * R g).map B.toCl * P.val) () = (X.map B.toCl * P.val * ρ g) ()
    simp only [Matrix.map_mul, conj, Matrix.mul_assoc, Units.inv_mul, mul_one]
  have row_smul (X) : row ((α • 1 : Matrix Unit Unit B.Adic) * X) = B.toCl α • row X := by
    ext; simp [row, mul_apply, Finset.mul_sum, mul_assoc]
  have row_eq : row (.of fun _ => y) = c • x := by
    change (fun j => B.toCl (y j)) ᵥ* P.val = _
    simp only [hy, vecMul_vecMul, Units.inv_mul, vecMul_one]
  have system : IsSystem R e (α • 1) (D.restrictScalars ℤ_[ℓ] ∘ₗ row) := by
    refine ⟨fun g Y => ?_, fun Y => ?_, fun _ => dvd _, fun Y zero => Matrix.ext fun i j => ?_⟩
    · simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, row_mul, hD]
    · simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, row_smul, eigen]
    by_contra big
    obtain ⟨a, ha, z, hz⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ_[ℓ]) (Y i j)).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero big)
    have := zero (vecMulVec (Pi.single j z) y)
    rw [show Y * vecMulVec (Pi.single j z) y = a • Matrix.of fun _ => y by
      ext; simp [mul_vecMulVec, vecMulVec_apply, Algebra.smul_def (A := B.Adic) a, hz, mul_comm z], map_smul, LinearMap.comp_apply, row_eq,
      LinearMap.restrictScalars_apply, map_smul] at this
    exact smul_ne_zero (PadicInt.coe_ne_zero.2 ha) (smul_ne_zero (norm_pos_iff.1 pos) ne) this
  have dR' (i j) : (fun g => B.toCl (R g i j)) ∈ deRhamAlgClosure ℓ Ω := by
    convert form_mem_deRhamAlgClosure dR (entryLinearMap 𝕜 𝕜 i j ∘ₗ .mulRight _ P⁻¹.val ∘ₗ .mulLeft _ P.val) with g
    exact congrFun₂ (conj g) i j
  obtain ⟨Λ, G, _, _, K, _, _, T, _, rank, -, windows⟩ := exists_galoisTower_hasWindows Ω
  obtain ⟨Z⟩ := form.nonempty_farBoxes T ℓ
  obtain ⟨a, rfl, bound⟩ := Z.exists_integer (α := α) Fact.out (.inl rank) (system.hasPeriod form step dR' T windows)
    (fun k c => by obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ c; simp)
    (fun k => by
      rw [B.log_card_level, mul_assoc, mul_comm]
      exact le_mul_of_one_le_left (mul_nonneg k.cast_nonneg B.unit_pos.le) (Nat.one_le_cast.2 finrank_pos)) fun alg => by
      obtain ⟨z, hz⟩ := field ((alg.algHom B.toCl.toIntAlgHom).extendScalars (algebraMap ℤ ℚ).injective_int).isIntegral
      obtain ⟨⟨a, d⟩, eq⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 B.E)) z
      exact ⟨a, d, nonZeroDivisors.coe_ne_zero d, B.toCl_injective (by simpa [hz, mul_comm] using congrArg B.j eq)⟩
  rw [B.toCl_algebraMap]
  exact ⟨a.isIntegral_coe.map B.j.toIntAlgHom, fun σ => bound (.mk (σ.comp B.j))⟩

end FontaineMazurTheory.Local.Periods
