import Gln.Reciprocity.FontaineMazur.Heights.Fibre.ModuloPrime
import Gln.Reciprocity.FontaineMazur.Heights.Absorption
import Gln.Reciprocity.FontaineMazur.Heights.Profiles

open Finset Filter Topology NumberField Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open scoped NNReal RealInnerProductSpace Matrix
noncomputable section
namespace FontaineMazurTheory.Heights

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ Γ Δ : Type} [Fintype ι]
  [Fintype κ] [Finite Γ] [Nonempty Γ] [Finite Δ] [Nonempty Δ]

namespace FibreDescentReading

open ParabolicBundle HeightUpperBound SpectralMeasure CenteredFamily

theorem absorbsTranslation_add {α β : κ → DigitProfile} {V : SampleSpace → κ → 𝓞 F} {ξ ξ'}
    (h : X.AbsorbsTranslation α V ξ) (h' : X.AbsorbsTranslation β V ξ') :
    X.AbsorbsTranslation (α + β) V (ξ ∔ ξ') := by
  filter_upwards [h, h'] with I ⟨z, hz, le⟩ ⟨z', hz', le'⟩
  refine ⟨fun k => z k ∔ z' k, by simpa using hz.coneAdd hz', fun k => ?_⟩
  rw [digitFiltrationModP, piFiltration_add]
  exact (le k).leAlong_coneAdd (le' k)

variable {I : 𝓞 F} (sq : (I : F) ^ 2 = -1) {n lo hi : ℝ} (low : 0 < lo) {K : ℕ} (hK : 0 < K) {a c : ℝ → ℕ}
  (ha : IsCount n lo hi a) (hc : IsCount n lo hi c)

include low hK ha hc in
theorem absorbsTranslation_jets {r ε : ℝ} (pos : 0 < r) (hε : 0 < ε) {Y : SampleSpace → Fin (K + 1) → 𝓞 F}
    {x : Fin 4 → X} {α η : Fin (K + 1) → DigitProfile}
    (hx : ∀ v, X.AbsorbsTranslation α (fun o => jetMatrix (fourMarkedPoints _ v) (K + 1) (K + 1) *ᵥ Y o)
      (X.reduce (x v)))
    (hα : ∀ μ b j, (j < a μ → r * K ≤ α b j μ) ∧ (j < a μ + c μ → r * (K - b.1) ≤ α b j μ))
    (hη : ∀ l j μ, η l j μ ≠ 0 → η l j μ + ε ≤ r * K * gain r K a c l j μ) :
    X.AbsorbsTranslation η (fun o => jetMatrix (.some I) (K + 1) (K + 1) *ᵥ Y o)
      (X.reduce (harderNarasimhanFibre (fourthRoots sq) x (0 : F))) := by
  classical
  have roots {R : Type} [CommRing R] (f : 𝓞 F →+* R) (v) : fourthRoot (f I) v = f (fourthRoot I v) := by
    fin_cases v <;> simp
  have hν (v) : fourthRoots sq v = (OnePoint.some (fourthRoot I v)).map (algebraMap (𝓞 F) F) :=
    congrArg OnePoint.some (roots _ v)
  have sq' : I ^ 2 = -1 := RingOfIntegers.ext (by simpa using sq)
  obtain ⟨ν', nodes⟩ := exists_reduced_markedPoints hν
  obtain ⟨ϱ, bound⟩ := exists_le_smul_one η
  filter_upwards [eventually_all.2 hx] with J hJ
  choose z hz le using hJ
  obtain ⟨τ, rep, near⟩ := exists_dist_reduce_harderNarasimhanFibre_le (s := 0) hν
    (zero_notMem_range_fourthRoots sq) nodes x hz
  obtain rfl : X.reduce (harderNarasimhanFibre (fourthRoots sq) x (0 : F)) = τ := by simpa using near
  have residues (k : Stage F) (s : OnePoint (𝓞 F)) :
      residuesAt k ((fun o => jetMatrix s (K + 1) (K + 1) *ᵥ Y o) ∘ ofPattern J) = fun o l =>
        form k.1 (jetMatrix (s.map k.2.toPadicInt) (K + 1) (K + 1) l) (residuesAt k Y (ofPattern J o)) := by
    ext o l
    simp [← jetMatrix_map, form, Matrix.mulVec, dotProduct, PadicPoint.toZModPow]
  let g (k : Stage F) := hnS (X.spectralMeasure k) (ν' k) (z · k) 0
  let good (k : Stage F) := ModP.LeAlong
    (residuesAt k ((fun o => jetMatrix (.some I) (K + 1) (K + 1) *ᵥ Y o) ∘ ofPattern J))
    (X.digitFiltrationModP k η) (g k)
  have almost : ∀ᶠ k in stageUltrafilter F, good k := by
    filter_upwards [nodes, eventually_le_depth F 1, eventually_le_depth F ⌈2 * n⌉₊,
      X.eventually_isInRange fun _ : Unit => DigitProfile.isCompactlySupported_window 1 low hi,
      eventually_le_prime fun _ => K + 1, eventually_le_prime fun _ => 2 * (r / lo) + 6,
      eventually_le_prime fun m => (15 * K + 5 + 4 * m) * hi / ε + 1] with k nd one deep range ltK large small
    have : NeZero k.1 := ⟨by omega⟩
    simp only [good, residues]
    refine leAlong_jets (X.spectralMeasure k) (I := k.2.toPadicInt I) (fun v => ?_) pos
      (by rw [← map_pow, sq', map_neg, map_one]) low hK ha hc hα hε hη
      (fun μ mem => (@range () 0 μ (by simpa [DigitProfile.window_apply] using mem)).2)
      (Nat.ceil_le.1 deep) (by exact_mod_cast ltK) (by linarith)
      ((div_lt_comm₀ hε (Nat.cast_pos.2 (NeZero.pos _))).1 (by linarith)) fun v => ?_
    · rw [nd, ← k.2.pointModP_map_toZModPow (n := k.1) (by omega), roots]
      rfl
    · simpa only [residues, map_fourMarkedPoints] using le v k
  refine ⟨fun k => if good k then g k else ϱ • 1, ?_, fun k => ?_⟩
  · refine rep.congr_dist (tendsto_const_nhds.congr' (almost.mono fun k h => ?_))
    simp [h, g, hnS, harderNarasimhanFibre_apply _ _ _ (uniform_pattern J)]
  · beta_reduce
    split_ifs with h
    exacts [h, leAlong_smul_one (piFiltration_le_smul_one _ bound) _]

theorem ramp_sub_mem_Icc (K c : ℕ) {m m' : ℕ} (le : m ≤ m') :
    descentCoefficient K c m - descentCoefficient K c m' ∈ Set.Icc (0 : ℝ) (2 * (m' - m)) := by
  have : (((K - m : ℕ) - (m + 1 - c : ℕ)) - ((K - m' : ℕ) - (m' + 1 - c : ℕ)) : ℤ) ∈
    Set.Icc (0 : ℤ) (2 * (m' - m)) := ⟨by omega, by omega⟩
  unfold descentCoefficient
  exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩

include hK

theorem gap_div_mem {r : ℝ} (pos : 0 < r) (μ : ℝ) : gap r μ / (r * K) ∈ Set.Icc (0 : ℝ) (1 / K) :=
  ⟨div_nonneg (gap_nonneg ..) (by positivity), by
    rw [← div_div]; gcongr; exact (div_le_one pos).2 (gap_le pos μ)⟩

theorem gain_sub_mem {r : ℝ} (pos : 0 < r) {l l' : ℕ} (le : l ≤ l') (j μ) :
    gain r K a c l j μ - gain r K a c l' j μ ∈ Set.Icc (0 : ℝ) (2 * (l' - l) / K) := by
  have : (0 : ℝ) ≤ 2 * (l' - l) / K := by have := sub_nonneg.2 ((Nat.cast_le (α := ℝ)).2 le); positivity
  obtain ⟨g₀, g₁⟩ := gap_div_mem hK pos μ
  obtain ⟨r₀, r₁⟩ := ramp_sub_mem_Icc K (c μ) (Nat.add_le_add_right le (j - a μ))
  rw [Nat.cast_add, Nat.cast_add] at r₁
  unfold gain
  split_ifs
  · simpa
  · exact ⟨by linarith [mul_nonneg g₀ r₀], by linear_combination mul_le_mul g₁ r₁ r₀ (g₀.trans g₁)⟩
  · simpa

include ha hc

theorem exists_profile_gain {r : ℝ} (pos : 0 < r) (l : ℕ) :
    ∃ η : DigitProfile, ∀ j μ, (η j μ : ℝ) = max 0 (gain r K a c l j μ) := by
  have four (j μ) : gain r K a c l j μ ≤ 4 := by
    obtain ⟨g₀, g₁⟩ := gap_div_mem hK pos μ
    have : descentCoefficient K (c μ) (l + (j - a μ)) ≤ K :=
      (sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.2 (Nat.sub_le ..))
    rw [le_div_iff₀ (by positivity)] at g₁
    unfold gain
    split_ifs <;> nlinarith
  refine ⟨_, profile_apply (C := max 0 4) (fun j => measurable_const.max ?_) (fun _ _ => le_max_left ..)
    (fun μ => max_le_max le_rfl (four _ _)) fun j μ => ?_⟩
  · refine (measurable_from_prod_countable_left
      (f := fun q : ℝ × ℕ × ℕ => gain r K (fun _ => q.2.1) (fun _ => q.2.2) l j q.1) fun q => ?_).comp
      (measurable_id.prodMk (ha.measurable.prodMk hc.measurable))
    have : Measurable (gap r) := (continuous_gap.comp (.prodMk_right r)).measurable
    simp only [gain]
    split_ifs <;> fun_prop
  by_cases h : j < a μ
  · exact max_le_max le_rfl ((four ..).trans (if_pos h).ge)
  by_cases h' : j + 1 < a μ + c μ
  · refine max_le_max le_rfl ?_
    rw [gain, gain, if_neg (by omega), if_pos h', if_neg h, if_pos (by omega)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_nonneg.1 (ramp_sub_mem_Icc _ _ (by omega)).1)
      (gap_div_mem hK pos μ).1)
  · rw [gain, if_neg (by omega), if_neg h']
    simp

include low

theorem absorbs_fibre_coneAdd {Δ : Type} [Fintype Δ] [Nonempty Δ] {r : ℝ≥0} (pos : 0 < r)
    {φ : Δ → Fin (K + 1) → ℤ} {x : Fin 4 → CenteredFamily X Δ}
    (hx : ∀ v, Absorbs (flag K (digits a) (digits (a + c))) (fun d => jets K v *ᵥ φ d) (x v))
    {w : CenteredFamily X Δ} {t : Fin (K + 1) → ℝ≥0} (mono : Monotone t)
    (hw : Absorbs (fun l => t l • (1 : DigitProfile)) φ w) {β : Fin (K + 1) → DigitProfile}
    (hβ : ∀ l l', l ≤ l' → ∀ j μ, (β l j μ : ℝ) ≤ gain r K a c l' j μ + t l') :
    Absorbs β φ (fibre (fourthRoots sq) (r * K) x 0 ∔ w) := by
  refine isClosed_absorbs.mem_of_tendsto (b := 𝓝[>] (0 : ℝ≥0))
    (f := fun ε => fibre (fourthRoots sq) (r * K) x 0 ∔ (w ∔ ε • 1))
    (((continuous_const.coneAdd (continuous_const.coneAdd (continuous_id.smul continuous_const))).tendsto'
      0 _ (by simp [EuclideanCone.zero_smul])).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) D hD => ?_)
  choose η hη using exists_profile_gain hK ha hc (r := r) pos
  let η' (l : Fin (K + 1)) := (η l).excessOver (ε • 1)
  have value (l j μ) : η' l j μ = η l j μ - ε := by simp [η']
  let Y (o) (k : Fin (K + 1)) : 𝓞 F := φ (D o) k
  have flags := absorbsTranslation_jets sq low hK ha hc (r := r) (ε := r * K * ε) pos (by positivity) (Y := Y)
    (x := fun v => (r * K) • x v D) (α := (r * K) • flag K (digits a) (digits (a + c))) (η := (r * K) • η')
    (fun v => by
      rw [X.isConeEmbedding_reduce.map_smul]
      refine ((hx v D hD).smul _).congr fun k _ o => ?_
      rw [← map_fourMarkedPoints (Int.castRingHom (𝓞 F)), ← jetMatrix_map]
      exact ((Int.castRingHom (𝓞 F)).map_mulVec ..).symm)
    (fun μ b j => by
      have : ((((r * K) • flag K (digits a) (digits (a + c))) b j μ : ℝ≥0) : ℝ) =
          r * (K - b.1) * digits (a + c) j μ + r * b.1 * digits a j μ := by
        show ((r * K * ((K - b.1 : ℕ) / K * digits (a + c) j μ + b.1 / K * digits a j μ) : ℝ≥0) : ℝ) = _
        simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_div, NNReal.coe_natCast, Nat.cast_sub b.is_le]
        field_simp
      rw [this, digits_apply (a := a + c) (ha.measurable.add hc.measurable), Pi.add_apply]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [digits_apply ha.measurable, if_pos h, if_pos (by omega), NNReal.coe_one]
        linarith
      · rw [if_pos h, NNReal.coe_one, mul_one]
        exact le_add_of_nonneg_right (by positivity))
    (fun l j μ (ne : r * K * η' l j μ ≠ 0) => by
      have lt : ε < η l j μ := tsub_pos_iff_lt.1 (value .. ▸ (right_ne_zero_of_mul ne).pos)
      have : 0 < max 0 (gain r K a c l j μ) := hη .. ▸ NNReal.coe_pos.2 (hε.trans lt)
      show r * K * (η' l j μ : ℝ) + _ ≤ _
      rw [value, NNReal.coe_sub lt.le, hη, max_eq_right (by grind)]
      linarith)
  replace flags := flags.smul (r * K)⁻¹
  rw [inv_smul_smul₀ (by positivity), ← X.isConeEmbedding_reduce.map_smul,
    ← fibre_apply (zero_notMem_range_fourthRoots sq) hD] at flags
  have upper : (jetMatrix (.some I) (K + 1) (K + 1)).BlockTriangular id := fun i j (h : j.1 < i.1) => by
    rw [jetMatrix_coe_apply, Nat.choose_eq_zero_of_lt h, Nat.cast_zero, mul_zero]
  have := (isUnit_jetMatrix (.some I) (K + 1)).invertible
  generalize jetMatrix (.some I) (K + 1) (K + 1) = J at *
  have added := (hw.coneAdd (absorbs_one (le_refl (ε • 1))) D hD).comp (Matrix.toLin' J)
    (d := fun l => t l • 1 + ε • 1) fun i j ne => by
      rw [LinearMap.toMatrix'_toLin'] at ne
      exact add_le_add (smul_le_smul_of_nonneg_right (mono (not_lt.1 fun h => ne (upper h))) _root_.zero_le) le_rfl
  rw [CenteredFamily.add_apply, X.isConeEmbedding_reduce.map_coneAdd]
  refine ((absorbsTranslation_add flags added).comp (Matrix.toLin' J⁻¹) (d := β) fun l l' ne => ?_).congr
    fun k _ o => by simp [Y]
  rw [LinearMap.toMatrix'_toLin'] at ne
  refine DigitProfile.le_def.2 fun j μ => NNReal.coe_le_coe.1 ((hβ l l'
    (not_lt.1 fun h => ne (Matrix.blockTriangular_inv_of_blockTriangular upper h)) j μ).trans ?_)
  show _ ≤ (η' l' j μ + (t l' * 1 + ε * 1) : ℝ)
  rw [value, NNReal.coe_sub_def, hη]
  grind

end FibreDescentReading

end FontaineMazurTheory.Heights
