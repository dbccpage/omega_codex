import Gln.Reciprocity.FontaineMazur.DeRham.Loss.Mean
import Gln.Reciprocity.FontaineMazur.DeRham.Loss.ContactOnLine
import Gln.Reciprocity.FontaineMazur.JetTransfer.Ground
import Gln.Reciprocity.FontaineMazur.JetTransfer.ExactContact.Different
import Gln.Reciprocity.FontaineMazur.DeRham.Loss.Disc

noncomputable section
open Filter Topology MetricLattice Real Set NumberField IsDedekindDomain
open RealFiltration (const)
open scoped NNReal BigOperators
namespace FontaineMazurTheory.DeRham
open Cover Transfer Window

variable {Λ : DepthSpace} {P : PrimeDepths Λ} {G : Ground Λ} {E B : Bundle Λ} {t : Tensor E G.toBundle B} {d : ℝ}

theorem Energy.eq_of_isLoss [G.Perms] {K : Type} [Fintype K] [Nonempty K] {S : (Pt K → ℝ) → E.Sub} {ϖ : Λ} {Δ Δ' 𝔡 : ℝ}
    {L : Energy G K ϖ Δ} {L' : Energy G K ϖ Δ'} (pos : 0 < d) (h : IsLoss t S d ϖ 𝔡 L) (h' : IsLoss t S d ϖ 𝔡 L') :
    L.toFun = L'.toFun := funext fun y => by
  refine Loss.of_bounded y (isClosed_eq L.continuous L'.continuous) fun R y bounded => ?_
  rw [← L.isEnergy.translate bounded (-R), ← L'.isEnergy.translate bounded (-R)]
  obtain ⟨x, eq, mem⟩ : ∃ x, (fun κ => (y κ).translate (-R)) = x ∧ ∀ κ, x κ ∈ Icc (const (-(2 * R))) (const 0) := by
    refine ⟨_, rfl, fun κ => ⟨fun s => ?_, fun s => ?_⟩⟩ <;> simp only [RealFiltration.step_const, RealFiltration.step_translate] <;> split_ifs
    exacts [((bounded κ).top _ (by linarith)).ge, bot_le, le_top, ((bounded κ).bot _ (by linarith)).le]
  have deriv {Δ} {L : Energy G K ϖ Δ} (h : IsLoss t S d ϖ 𝔡 L) :
      Tendsto (fun r => r⁻¹ * (d * sheetContact t S ((2 * 𝔡 * (2 * R) * exp (0 + r) + 1) • ϖ) (Ico 0 (0 + r)) x)) (𝓝[>] 0)
        (𝓝 (size ϖ * (𝔡 / 2 * 𝔼 κ, ‖x κ‖ ^ 2 - L x))) := by
    have cont : Continuous fun v => 𝔡 / 2 * exp v * 𝔼 κ, ‖x κ‖ ^ 2 - L ((exp v).toNNReal • x) / exp v :=
      .sub (by fun_prop) (.div (L.continuous.comp ((continuous_real_toNNReal.comp continuous_exp).smul continuous_const))
        continuous_exp exp_ne_zero)
    obtain ⟨θ, θ0, room⟩ := exists_pos_mul_lt pos (2 * R)
    have lim := ((cont.integral_hasStrictDerivAt 0 0).hasDerivAt.const_mul (size ϖ)).tendsto_slope_zero_right
    simp only [exp_zero, mul_one, toNNReal_one, one_smul, div_one] at lim
    refine lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT θ0, Ioo_mem_nhdsGT one_half_pos] with r small half
    rw [h (by positivity) mem small.1 half.2.le (room.trans_le' (by gcongr; exact small.2.le)) (lt_add_one _)]
    simp
  simpa [eq, (size_pos L.isEnergy.pos).ne'] using tendsto_nhds_unique (deriv h) (deriv h')

variable {F F₁ : Type} [Field F] [NumberField F] [Field F₁] [NumberField F₁] [Algebra F F₁] {V : FieldDepths P F}
  {V₁ : FieldDepths P F₁} (Φ : Formats G V₁) {ℓ : ℕ} {z : 𝓞 F} {𝔏 : HeightOneSpectrum (𝓞 F₁)}

theorem exists_discEnergy [G.Perms] {Γ : Type} [Fintype Γ] [Nonempty Γ] [DecidableEq Γ] {z : Γ → 𝓞 F₁} {𝔡 : ℕ}
    (hz : Jet.HasDifferent 𝔏.asIdeal z 𝔡) : ∃ L : Energy G Γ (V₁ 𝔏) (10 * 𝔡), L.toFun = extend (Jet.loss Φ 𝔏 𝔡 (Jet.disc 𝔏.asIdeal z 1)) ∧
    ∀ {y : Γ → RealFiltration G.Sub} {a δ : ℝ}, 0 < a → (∀ γ, y γ ∈ Icc (const (-a)) (const 0)) → 2 * 𝔡 * a < δ → ∀ᶠ n : ℝ in atTop,
      n / Fintype.card Γ * con (δ • V₁ 𝔏) .univ (fun γ => Transfer.sections (Φ.lineSub n (.some (z γ))) (y γ)) =
        size (V₁ 𝔏) * (𝔡 / 2 * 𝔼 γ, ‖y γ‖ ^ 2 - L y) := hz.exists_energy Φ

variable (ℓ z) in
structure IsCoordinate : Prop where
  injective : Function.Injective fun γ : Gal(F/ℚ) => γ • z
  ord : ∀ 𝔩 ∈ primeSupport (ℓ : 𝓞 F), ∀ γ : Gal(F/ℚ), 𝔩.ord ((γ • z : 𝓞 F) : F) = 1

variable (F) in
theorem exists_isCoordinate (prime : ℓ.Prime) : ∃ z : 𝓞 F, IsCoordinate ℓ z :=
  (exists_coordinate F prime.ne_zero).imp fun _ h => ⟨h.1, h.2⟩

instance (𝔩 : HeightOneSpectrum (𝓞 F)) (γ : Gal(F/ℚ)) : Nonempty (cluster 𝔩 γ) := ⟨γ, (mem_cluster 𝔩).2 rfl⟩

variable (𝔏 z) in
def clusterPoints (γ₀ : Gal(F/ℚ)) (γ : cluster (𝔏.under (𝓞 F)) γ₀) : 𝓞 F₁ := algebraMap (𝓞 F) (𝓞 F₁) (γ.1 • z)

variable (F 𝔏) in
def differentAt : ℕ := 𝔏.asIdeal.ramificationIdx (𝓞 F) * (𝔏.under (𝓞 F)).differentExponent ℚ

variable (𝔏 z) in
def clusterLoss (γ₀ : Gal(F/ℚ)) (y : Gal(F/ℚ) → RealFiltration G.Sub) : ℝ :=
  extend (Jet.loss Φ 𝔏 (differentAt F 𝔏) (Jet.disc 𝔏.asIdeal (clusterPoints z 𝔏 γ₀) 1)) fun γ => y γ

variable (ℓ z) in
def meanLoss (y : Gal(F/ℚ) → RealFiltration G.Sub) : ℝ :=
  (∑ 𝔏 ∈ primeSupport (ℓ : 𝓞 F₁), size (V₁ 𝔏) * 𝔼 γ₀, clusterLoss Φ z 𝔏 γ₀ y) / log ℓ

variable [IsGalois ℚ F]

variable (F) in
theorem differentAt_eq (prime : ℓ.Prime) (mem : 𝔏 ∈ primeSupport (ℓ : 𝓞 F₁)) :
    differentAt F 𝔏 = 𝔏.asIdeal.ramificationIdx ℤ * discrExponent F ℓ := by
  have tower := 𝔏.ord_algebraMap (ℓ : F)
  rw [map_natCast, (of_over prime mem).2, (of_over prime (under_over F mem)).2] at tower
  norm_cast at tower
  rw [differentAt, tower, Nat.cast_mul, Nat.cast_mul, differentExponent_eq prime (under_over F mem), mul_assoc]

theorem hasDifferent_cluster [DecidableEq Gal(F/ℚ)] {γ₀ : Gal(F/ℚ)}
    (ord : ∀ γ ∈ cluster (𝔏.under (𝓞 F)) γ₀, (𝔏.under (𝓞 F)).ord ((γ • z : 𝓞 F) : F) = 1) :
    Jet.HasDifferent 𝔏.asIdeal (clusterPoints z 𝔏 γ₀) (differentAt F 𝔏) := fun γ => by
  have hilbert (k) := prod_cluster_mem_iff (k := k) (ord γ γ.2)
  have same : cluster (𝔏.under (𝓞 F)) γ.1 = cluster (𝔏.under (𝓞 F)) γ₀ := Finset.ext fun _ => by
    simp only [mem_cluster, (mem_cluster _).1 γ.2]
  simp only [clusterPoints, ← map_sub, ← map_prod, Finset.univ_eq_attach, Finset.prod_erase_attach fun γ' => γ.1 • z - γ' • z]
  rw [same] at hilbert
  generalize ∏ γ' ∈ (cluster (𝔏.under (𝓞 F)) γ₀).erase γ.1, (γ.1 • z - γ' • z) = x at hilbert ⊢
  have ne : x ≠ 0 := fun h => Nat.not_succ_le_self _ ((hilbert _).1 (h ▸ zero_mem _))
  simp only [← (𝔏.under (𝓞 F)).natCast_le_ord_algebraMap_iff (K := F) ne] at hilbert
  have : 𝔏.ord (algebraMap (𝓞 F₁) F₁ (algebraMap (𝓞 F) (𝓞 F₁) x)) = differentAt F 𝔏 := (𝔏.ord_algebraMap (x : F)).trans <| congrArg _ <|
    le_antisymm (Int.le_of_lt_add_one (not_le.1 ((hilbert _).not.2 (Nat.not_succ_le_self _)))) ((hilbert _).2 le_rfl)
  simp only [← 𝔏.natCast_le_ord_algebraMap_iff (K := F₁) ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 F₁))).2 ne), this]
  omega

variable [IsGalois ℚ F₁] [Registers G]

theorem exists_meanEnergy (prime : ℓ.Prime) (hz : IsCoordinate ℓ z) :
    ∃ L : Energy G Gal(F/ℚ) (P ℓ) (10 * discrExponent F ℓ), L.toFun = meanLoss Φ ℓ z := by
  classical
  have sum := sum_localDepth V₁ prime
  refine (Energy.exists_overPrimes (f := fun 𝔏 y => (𝔼 γ₀, clusterLoss Φ z 𝔏 γ₀ y) / 𝔏.asIdeal.ramificationIdx ℤ)
    (Finset.nonempty_of_sum_ne_zero (sum.trans_ne fun h => prime.log_pos.ne (by simpa [h] using P.size_eq prime)))
    ⟨fun _ _ => localDepth_pos.le, fun _ _ _ _ ne => Depth.smul_inf_smul_eq_zero (V₁.disjoint ne) (index_pos _).le (index_pos _).le⟩
    sum fun 𝔏 mem => ?_).imp fun L h => h.trans (funext fun y => ?_)
  · choose L eq _ using fun γ₀ => exists_discEnergy Φ (hasDifferent_cluster (γ₀ := γ₀) fun γ _ => hz.ord _ (under_over F mem) γ)
    refine ⟨((Energy.overClusters L (fun _ γ => γ.1) fun f => ?_).rescale (index_pos 𝔏)).mono ?_, funext fun y => ?_⟩
    · rw [← expect_expect_cluster (𝔏.under (𝓞 F)) f]
      simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_coe, Finset.sum_coe_sort _ f]
    · rw [differentAt_eq F prime mem, div_le_iff₀ (index_pos 𝔏)]
      exact le_of_eq (by ring)
    · simp only [clusterLoss, ← eq]
      rfl
  rw [meanLoss, P.size_eq prime]
  refine congrArg (· / _) (Finset.sum_congr rfl fun 𝔏 _ => ?_)
  have := index_pos 𝔏
  rw [localDepth, size_smul]
  field_simp

variable {Φ} in
theorem isLoss_meanLoss {X : FiltrationCone F₁} {W : ReceivesPaths X G V₁} {Q S} (h : IsTypical V.galois.toPlaces Q d S t)
    (refines : Refines V V₁) (lines : HasLines W Φ) (prime : ℓ.Prime) (hz : IsCoordinate ℓ z) :
    IsLoss t S d (P ℓ) (discrExponent F ℓ) (meanLoss Φ ℓ z) := by
  classical
  refine h.isLoss_of_formats refines lines prime hz.1 hz.2 (discrExponent_nonneg F ℓ) fun 𝔏 mem γ₀ y a δ pos bounded deep => ?_
  obtain ⟨L, eq, line⟩ := exists_discEnergy Φ (hasDifferent_cluster (γ₀ := γ₀) fun γ _ => hz.ord _ (under_over F mem) γ)
  rw [← differentAt_eq F prime mem] at deep ⊢
  rw [clusterLoss, ← eq]
  exact line pos (fun γ => bounded γ) deep

variable (G ℓ) in
structure FieldLoss (V : FontaineMazurTheory.Places Λ) (σ : F →+* AlgebraicClosure ℚ) where
  Q : Form Gal(F/ℚ)
  L : Energy G Gal(F/ℚ) (V.primes ℓ) (10 * discrExponent F ℓ)
  curves : ∀ d > (0 : ℝ), ∃ S : _ → G.Sub, IsCurve (V.field σ).galois.toPlaces Q d S ∧
    IsLoss G.tensor S d (V.primes ℓ) (discrExponent F ℓ) L ∧ ∀ p : ℕ, p.Prime → p ∉ Primes.ramified F → IsLoss G.tensor S d (V.primes p) 0 0
  eq_meanLoss : ∀ {F₁ : Type} [Field F₁] [NumberField F₁] [IsGalois ℚ F₁] [Algebra F F₁] {σ₁ : F₁ →+* AlgebraicClosure ℚ} {X : FiltrationCone F₁}
    {W : ReceivesPaths X G (V.field σ₁)} {Φ : Formats G (V.field σ₁)} {z : 𝓞 F},
    σ₁.comp (algebraMap F F₁) = σ → HasLines W Φ → IsCoordinate ℓ z → L.toFun = meanLoss Φ ℓ z

theorem nonempty_fieldLoss {V : FontaineMazurTheory.Places Λ} {M : Models} {σ : F →+* AlgebraicClosure ℚ} {Q} (all : HasAllLines G V M) (prime : ℓ.Prime)
    (h : ∀ d > 0, ∃ S : _ → G.Sub, IsTypical (V.field σ).galois.toPlaces Q d S G.tensor) : Nonempty (FieldLoss G ℓ V σ) := by
  obtain ⟨W, Φ, lines⟩ := all F σ
  obtain ⟨z, hz⟩ := exists_isCoordinate F prime
  obtain ⟨L, eq⟩ := exists_meanEnergy Φ prime hz
  refine ⟨Q, L, fun d pos => (h d pos).imp fun S h => ⟨h.1, eq ▸ isLoss_meanLoss h refines_self lines prime hz, fun _ => h.apart all⟩, ?_⟩
  rintro F₁ _ _ _ _ σ₁ X W₁ Φ₁ z₁ rfl lines₁ hz₁
  obtain ⟨S, h⟩ := h 1 one_pos
  obtain ⟨L₁, eq₁⟩ := exists_meanEnergy Φ₁ prime hz₁
  exact (Energy.eq_of_isLoss (t := G.tensor) (S := S) (𝔡 := discrExponent F ℓ) one_pos (eq ▸ isLoss_meanLoss h refines_self lines prime hz)
    (eq₁ ▸ isLoss_meanLoss h (refines_places V σ₁) lines₁ prime hz₁)).trans eq₁

theorem exists_lossGround (prime : ℓ.Prime) {κ : Type} [Countable κ] (F : κ → Type) [∀ k, Field (F k)] [∀ k, NumberField (F k)]
    [∀ k, IsGalois ℚ (F k)] (σ : ∀ k, F k →+* AlgebraicClosure ℚ) :
    ∃ (Λ : DepthSpace) (G : Ground Λ) (V : FontaineMazurTheory.Places Λ) (_ : Registers G) (M : Models),
      HasAllLines G V M ∧ ∀ k, Nonempty (FieldLoss G ℓ V (σ k)) :=
  have ⟨Λ, G, V, registers, M, all, h⟩ := exists_exactGround F σ
  ⟨Λ, G, V, registers, M, all, fun k => (h k).elim fun _ => nonempty_fieldLoss all prime⟩

end FontaineMazurTheory.DeRham
