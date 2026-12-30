import Gln.Reciprocity.FontaineMazur.Marks.Windows.Sheets

later_mathlib

open NumberField IsDedekindDomain Discrete CatZeroCone EuclideanCone Finset FiltrationCone ModP
  DigitProfile Function Filter LatticeBox Module LocalFrame MeasureTheory
open scoped NNReal RealInnerProductSpace
set_option maxHeartbeats 600000
noncomputable section
namespace FontaineMazurTheory.Windows

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F} {l l' : ℝ≥0}

theorem large_primes {R κ : Type} [CommRing R] [Fintype κ] [DecidableEq κ] (C : SplittingHoms F R κ)
    (ω : Basis κ ℤ R) {N : ℕ} [NeZero N] {E : SampleSpace → κ → ZMod N} (hE : Uniform E) (even : 2 ∣ N)
    (separating : ∀ᶠ Q in atTop, ∀ 𝔮 : HeightOneSpectrum (𝓞 F), 𝔮.residueChar = Q →
      ∃ φ, (frame A C ω 𝔮).IsFrobenius φ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in atTop, ∀ 𝔭 : HeightOneSpectrum (𝓞 F), 𝔭.residueChar = p → ∀ φ, (frame A C ω 𝔭).IsFrobenius φ →
      ∀ l > 0, ∀ k, len l ^ 2 - ε * l ^ 2 ≤ (A.localPairingAt 𝔭).pair
        ((𝔭.residueChar : ℝ≥0)⁻¹ • z A (𝔭.residueChar * l) (sheet C k (boxRep ω ∘ E)))
        (z A l (sheet C (φ.c k) (boxRep ω ∘ E))) := by
  obtain ⟨s, s_pos, s_le, small⟩ : ∃ s : ℝ≥0, 0 < s ∧ s ≤ 1 ∧ (2 * (1 + ‖info A E‖)) ^ 2 * s ≤ ε / 2 := by
    obtain ⟨s, pos, lt⟩ := exists_pos_mul_lt (half_pos hε) ((2 * (1 + ‖info A E‖)) ^ 2)
    lift s to ℝ≥0 using pos.le
    exact ⟨min s 1, lt_min pos one_pos, min_le_right .., by grw [min_le_left, lt]⟩
  obtain ⟨η, η_pos, tiny⟩ := exists_pos_mul_lt (a := ((s : ℝ) ^ 3 * (ε / 2) : ℝ)) (by positivity) (65 * finrank ℚ F + 4 : ℝ)
  obtain ⟨m₀, sharp⟩ := eventually_atTop.1 <| eventually_all.2 fun k =>
    sharp_height (fun j => C.hom (ω j) k) A ((N + 2) * 2) η_pos
  filter_upwards [eventually_forall_ge_atTop.2 separating, eventually_gt_atTop (2 ^ 2 ^ m₀),
    eventually_gt_atTop (discr F).natAbs] with p separating large above 𝔭 eq φ h l hl k
  have two : 2 ≤ p := eq ▸ 𝔭.residueChar_prime.two_le
  have le_sq : p ≤ p ^ 2 := Nat.le_self_pow two_ne_zero p
  obtain ⟨m, lower, upper⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun m => p ^ 2 ≤ 2 ^ 2 ^ m)
    (by simp; nlinarith only [two]) ⟨p ^ 2, (Nat.lt_two_pow_self.trans Nat.lt_two_pow_self).le⟩
  obtain ⟨Q, hQ, lo, hi⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ 2 ^ (m + 1)) (by positivity)
  have late : m₀ ≤ m + 1 := (Nat.pow_le_pow_iff_right one_lt_two).1 <| (Nat.pow_le_pow_iff_right one_lt_two).1 (by omega)
  have below : 2 ^ (m + 1) * Real.log 2 ≤ Real.log Q := by
    simpa using Real.log_le_log (x := (2 : ℝ) ^ (2 ^ (m + 1) : ℕ)) (y := Q) (by positivity) (mod_cast lo.le)
  have w_pos := 𝔭.normalizedLogNorm_pos
  have weight : Real.log Q ≤ 5 * (finrank ℚ F * 𝔭.normalizedLogNorm) := by
    have : Q ≤ p ^ 5 := calc Q ≤ 2 * (2 ^ 2 ^ m) ^ 2 := by rwa [← pow_mul, ← pow_succ]
      _ ≤ p * (p ^ 2) ^ 2 := Nat.mul_le_mul two (Nat.pow_le_pow_left (by omega) 2)
      _ = _ := by ring
    have pos := 𝔭.logNorm_pos
    rw [HeightOneSpectrum.normalizedLogNorm, mul_div_cancel₀ _ (mod_cast finrank_pos.ne')]
    rw [HeightOneSpectrum.logNorm_eq_inertiaDeg_mul, eq] at pos ⊢
    grw [Real.log_le_log (x := Q) (y := (p : ℝ) ^ (5 : ℕ)) (mod_cast hQ.pos) (mod_cast this), Real.log_pow, Nat.cast_ofNat]
    gcongr
    exact le_mul_of_one_le_left (by positivity) (mod_cast Nat.one_le_iff_ne_zero.2 fun e => by simp [e] at pos)
  have main := removal C ω hE even hl h hQ (by rw [eq]; omega)
    (fun dvd => by have := Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero F)) (Int.natCast_dvd.1 dvd); omega)
    (separating Q (by omega)) k (D := (len l ^ 2 + η * l ^ 2) * Real.log Q)
    ((sharp _ late _ l hl).mono (by grw [hi, mul_assoc]) le_rfl (by grw [below])) s_le
  replace main := main.trans (c := 𝔭.normalizedLogNorm * (s ^ 3 * (ε / 2) * l ^ 2)) <| by
    grw [add_mul (len l ^ 2), mul_comm (len l ^ 2), add_sub_cancel_left, len_le hl, weight, ← tiny]
    exact le_of_eq (by ring)
  refine le_of_mul_le_mul_left (a := (s : ℝ) ^ 3) ?_ (by positivity)
  linarith only [le_of_mul_le_mul_left main w_pos,
    mul_le_mul_of_nonneg_left small (show (0 : ℝ) ≤ s ^ 3 * l ^ 2 by positivity)]

theorem inner_ramps (hl : 0 < l) (lo : l ≤ l') (hi : l' ≤ 2 * l) :
    profileInner (fun _ : Unit => rampOn l) (fun _ => rampOn l') = 2 * l ^ 2 - l' ^ 2 / 2 := by
  have pos : (0 : ℝ) < l := hl
  have lo' : (l : ℝ) ≤ l' := lo
  have inside : (rampOn l).IsSupportedIn 1 l (2 * l) := isSupportedIn_column (fun _ => le_rfl) ()
  have value (μ : ℝ) : (rampOn l 0 μ * rampOn l' 0 μ : ℝ) / μ = (Set.Ioc (l' : ℝ) (2 * l)).indicator (·) μ := by
    simp only [rampOn_apply, Set.indicator_apply, Set.mem_Ioc]
    grind
  simp only [profileInner, Fintype.sum_unique, inside.logInner_eq pos, sum_range_one, value]
  rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi l'.coe_nonneg)),
    ← intervalIntegral.integral_of_le (show (l' : ℝ) ≤ 2 * l from hi), integral_id]
  ring

theorem len_sq (hl : 0 < l) : len l ^ 2 = 3 / 2 * l ^ 2 := by
  rw [len, Real.sq_sqrt (profileInner_nonneg ..), inner_ramps hl le_rfl (le_mul_of_one_le_left' one_le_two)]
  ring

def Separating (𝔭 : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∃ r : 𝓞 F, ∀ σ τ : Gal(F/ℚ), σ • r - τ • r ∈ 𝔭.asIdeal → σ = τ

theorem residue_eq_iff (𝔭 : HeightOneSpectrum (𝓞 F)) {x y : 𝓞 F} :
    𝔭.point.toResidue x = 𝔭.point.toResidue y ↔ x - y ∈ 𝔭.asIdeal := by
  have ker_eq : RingHom.ker 𝔭.point.toResidue = 𝔭.asIdeal := 𝔭.exists_ringHom_ker_eq.choose_spec
  rw [← RingHom.sub_mem_ker_iff, ker_eq]

theorem eventually_separating :
    ∀ᶠ p in atTop, ∀ 𝔭 : HeightOneSpectrum (𝓞 F), 𝔭.residueChar = p → Separating 𝔭 := by
  obtain ⟨v, large⟩ := PadicPoint.exists_lt_p F (Fintype.card Gal(F/ℚ))
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le (α := Gal(F/ℚ)) (β := ZMod (v.p ^ 1)) (by simpa using large.le)
  obtain ⟨r, hr⟩ := SplittingHoms.galois.surjective v 1 e
  filter_upwards [ResiduePoint.eventually_injOn_toResidue (Set.finite_range fun τ : Gal(F/ℚ) => τ • r)] with p apart 𝔭 eq
  refine ⟨r, fun σ τ mem => e.injective ?_⟩
  rw [← hr]
  exact congrArg (v.toZModPow 1) (apart 𝔭.point eq ⟨σ, rfl⟩ ⟨τ, rfl⟩ ((residue_eq_iff 𝔭).2 mem))

theorem Separating.isFrobenius {𝔭 : HeightOneSpectrum (𝓞 F)} (h : Separating 𝔭) {c : Gal(F/ℚ)}
    (hc : ActsAsPow c 𝔭.residueChar 𝔭) (ω : Basis Gal(F/ℚ) ℤ (𝓞 F)) :
    (frame A .galois ω 𝔭).IsFrobenius ⟨Equiv.mulLeft c, 𝔭.residueChar_prime.one_lt⟩ := by
  obtain ⟨r, hr⟩ := h
  refine ⟨fun τ => ⟨r, ?_, fun σ eq => hr _ _ ((residue_eq_iff 𝔭).1 (congrArg _ eq))⟩, fun τ x => ?_⟩
  · rintro _ ⟨σ, rfl⟩ _ ⟨σ', rfl⟩ eq
    rw [hr σ σ' ((residue_eq_iff 𝔭).1 eq)]
  · change 𝔭.point.toResidue ((c * τ) • x) = 𝔭.point.toResidue (τ • x) ^ 𝔭.residueChar
    rw [← map_pow, residue_eq_iff, mul_smul]
    exact hc _

structure IsWindows {α : Type} (N : ℕ) (E : SampleSpace → α) (x : ℝ≥0 → Gal(F/ℚ) → A) : Prop where
  uniform : Uniform E
  centered : ∀ μ τ, IsCentered (x μ τ) ∧ DependsOnVar (x μ τ) E
  gram : ∀ μ > 0, ∀ ν, μ ≤ ν → ν ≤ 2 * μ → ∀ τ, ⟪x μ τ, x ν τ⟫ = (2 * μ / ν - ν / (2 * μ) : ℝ)
  orthogonal : ∀ μ > 0, ∀ σ τ, σ ≠ τ → ⟪x μ σ, x μ τ⟫ = 0
  tails : ∀ μ > 0, ∀ τ, ∀ R : ℝ≥0, (2 : ℝ) ^ 21 ≤ R → dist (x μ τ) ((x μ τ).truncate R) ≤ 4 * Real.exp (-(R / 8))
  height : ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ μ > 0, ∀ τ Λ, lipschitzHeight Λ 0 (x μ τ) ≤ C * μ + Λ * ε
  apart : ∀ 𝔭 : HeightOneSpectrum (𝓞 F), 𝔭.residueChar ∣ N → Separating 𝔭 → ∀ μ > 0, ∀ σ τ, σ ≠ τ →
    ∀ δ : ℝ≥0, (limitLatticePairing 𝔭).pair (x μ σ) (δ • x μ τ) = 0
  exact : ∀ 𝔭 : HeightOneSpectrum (𝓞 F), 𝔭.residueChar ∣ N → Separating 𝔭 →
    ∀ c : Gal(F/ℚ), ActsAsPow c 𝔭.residueChar 𝔭 → ∀ μ > 0, ∀ τ y,
    (limitLatticePairing 𝔭).pair y (μ • x (𝔭.residueChar * μ) (c⁻¹ * τ)) = (limitLatticePairing 𝔭).pair y (μ • x μ τ)
  large : ∀ ε > (0 : ℝ), ∀ᶠ p in atTop, ∀ 𝔭 : HeightOneSpectrum (𝓞 F), 𝔭.residueChar = p →
    ∀ c : Gal(F/ℚ), ActsAsPow c p 𝔭 → ∀ μ > (0 : ℝ≥0), ∀ τ,
    (3 / 2 - ε) * μ ≤ (limitLatticePairing 𝔭).pair (x (p * μ) (c⁻¹ * τ)) (μ • x μ τ)

theorem exists_windows [IsGalois ℚ F] (A : FiltrationCone F) {N : ℕ} (hN : N ≠ 0) :
    ∃ (α : Type) (E : SampleSpace → α) (x : ℝ≥0 → Gal(F/ℚ) → A), IsWindows N E x := by
  classical
  obtain ⟨ω⟩ : Nonempty (Basis Gal(F/ℚ) ℤ (𝓞 F)) := ⟨(finBasis ℤ (𝓞 F)).reindex (Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, RingOfIntegers.rank, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]))⟩
  have : NeZero ((2 * N) ^ 2) := ⟨by positivity⟩
  obtain ⟨E, hE, fresh⟩ := (uniform_pattern ∅).isLocal.exists_uniform_independent (Gal(F/ℚ) → ZMod ((2 * N) ^ 2))
  have square {p} (dvd : p ∣ 2 * N) : UniformMod ω (p ^ 2) (boxRep ω ∘ E) :=
    (uniformMod_boxRep ω hE fresh).unconditional.mono (pow_dvd_pow_of_dvd dvd 2) .rfl
  have mod {p} (dvd : p ∣ 2 * N) : UniformMod ω p (boxRep ω ∘ E) := (square dvd).mono (dvd_pow_self _ two_ne_zero) .rfl
  have two := dvd_mul_right 2 N
  have full {μ} (hμ : 0 < μ) := full_sheet (A := A) .galois Nat.prime_two hμ (mod two)
  have orth {μ σ τ} (hμ : 0 < μ) (ne : σ ≠ τ) := inner_sheets (A := A) .galois Nat.prime_two hμ (mod two) ne
  refine ⟨_, E, fun μ τ => μ⁻¹ • z A μ (sheet .galois τ (boxRep ω ∘ E)), hE, fun μ τ => ⟨inferInstance,
    (dependsOnVar_digitPoint.mono fun _ _ e => by funext _; simp [vec, sheet, e]).nnreal_smul _⟩,
    ?gram, ?orthogonal, ?tails, ?height, ?apart, ?exact, ?large⟩
  case gram =>
    intro μ hμ ν lo hi τ
    have hν := hμ.trans_le lo
    have hi' : (ν : ℝ) ≤ 2 * μ := hi
    have wide := ((isWindowSum_window Nat.prime_two (NNReal.coe_pos.2 hμ) 1 2).hasFullNorm_hom (X := A) (C := .galois)
      (square two)).comp_of_injective (e := fun _ : Unit => τ) fun _ _ _ => rfl
    have both : A.HasFullNorm ((fun _ => rampOn μ) + fun _ => rampOn ν) (vec (sheet .galois τ (boxRep ω ∘ E))) :=
      wide.of_le_smul (c := 2 * μ + 2 * ν) fun _ => by
        rw [add_smul]
        exact add_le_add (rampOn_le (by push_cast; linarith [μ.coe_nonneg])) fun j t =>
          (rampOn_le le_rfl j t).trans (mul_le_mul_right (window_mono (n := 1) (NNReal.coe_le_coe.2 lo) (by push_cast; linarith) j t) _)
    rw [inner_smul_smul, both.inner_digitPoint, inner_ramps hμ lo hi]
    push_cast
    field
  case orthogonal => exact fun μ hμ σ τ ne => by rw [inner_smul_smul, orth hμ ne, mul_zero]
  case tails =>
    intro μ hμ τ R hR
    rw [z, ← digitPoint_smul]
    refine (((full hμ τ).of_le_smul (c := μ⁻¹) fun _ => le_rfl).dist_truncate_le (ϱ := 2) (n := 1) (t := R / 8)
      (NNReal.coe_pos.2 hμ) (fun _ j t => ?_) (by simp; linarith)).trans_eq (by norm_num)
    refine (inv_mul_le_iff₀ hμ).2 ((rampOn_le (hi := 3 * μ) (by linarith [μ.coe_nonneg]) j t).trans_eq ?_)
    exact (mul_assoc ..).trans (mul_left_comm ..)
  case height =>
    intro ε hε
    choose c C bound using fun τ : Gal(F/ℚ) => small_height A (fun j => SplittingHoms.galois.hom (ω j) τ) univ
    obtain ⟨k, small, large⟩ := ((tendsto_one_div_atTop_nhds_zero_nat.eventually_lt_const hε).and
      (eventually_gt_atTop ((2 * N) ^ 2))).exists
    obtain ⟨M, le⟩ := Finite.exists_le fun τ => (c τ * k ^ C τ : ℝ)
    refine ⟨M, fun μ hμ τ => ((bound τ k (by omega) μ hμ _
      (fun o => smallCombinations_mono (boxRep_mem _ ω (E o) τ) large.le) (full hμ τ)).smul μ⁻¹).mono ?_ ?_⟩
    · exact le_trans (le_of_eq (by push_cast; field)) small.le
    · grw [← le τ]
      exact le_of_eq (by push_cast; field)
  case apart =>
    intro 𝔭 dvd sep μ hμ σ τ ne δ
    obtain ⟨c, hc⟩ := exists_actsAsPow_residueChar 𝔭
    have kept := (((preserved (k := τ) (k' := σ) (sep.isFrobenius (A := A) hc ω) hμ (mod (dvd.mul_left 2))).smul μ⁻¹).symm.smul μ⁻¹).smul δ
    rw [← localPairingAt_pair, ((LocalPairing.pair_le_inner_red ..).trans kept).antisymm (LocalPairing.inner_le_pairing ..),
      EuclideanCone.inner_smul_right, inner_smul_smul, orth hμ ne, mul_zero, mul_zero]
  case exact =>
    intro 𝔭 dvd sep c hc μ hμ τ y
    have := frobenius (sep.isFrobenius (A := A) hc ω) hμ (square (dvd.mul_left 2)) (c⁻¹ * τ) y
    rw [← localPairingAt_pair, ← localPairingAt_pair, mul_inv_rev, mul_smul, smul_inv_smul₀ hμ.ne', smul_inv_smul₀ hμ.ne']
    simpa only [Equiv.coe_mulLeft, mul_inv_cancel_left] using this.symm
  case large =>
    intro ε hε
    filter_upwards [eventually_separating (F := F), large_primes (A := A) .galois ω hE (two.pow two_ne_zero)
      (eventually_separating.mono fun _ sep 𝔮 eq => ⟨_, (sep 𝔮 eq).isFrobenius (exists_actsAsPow_residueChar 𝔮).choose_spec ω⟩) hε]
      with p sep main 𝔭 eq c hc μ hμ τ
    subst eq
    have := main 𝔭 rfl _ ((sep 𝔭 rfl).isFrobenius hc ω) μ hμ (c⁻¹ * τ)
    simp only [Equiv.coe_mulLeft, mul_inv_cancel_left, len_sq hμ] at this
    rw [← localPairingAt_pair, mul_inv_rev, mul_smul, smul_inv_smul₀ hμ.ne', BusemannPairing.smul_left, NNReal.coe_inv,
      le_inv_mul_iff₀ (NNReal.coe_pos.2 hμ)]
    linarith only [this]

end FontaineMazurTheory.Windows
