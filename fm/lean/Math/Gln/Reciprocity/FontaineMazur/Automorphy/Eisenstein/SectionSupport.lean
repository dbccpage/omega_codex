import Gln.Reciprocity.FontaineMazur.Automorphy.Eisenstein.SphericalSection
import Gln.Reciprocity.FontaineMazur.Automorphy.Basic.Volume
import Gln.Reciprocity.FontaineMazur.Automorphy.ShalikaSeries.ConstantTerms

noncomputable section

open Filter Topology MeasureTheory FontaineMazurTheory.Automorphy.Hecke
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct φK)

namespace FontaineMazurTheory.Automorphy.Eisenstein

variable {K : Type} [Field K] [NumberField K] {v : Place K} {n k l N : ℕ} {g c y z : G K (k + l)} {m : G K k × G K l}
  {u : Fin k → Fin l → Adele K}

private theorem entry_eq {R : Type} [CommRing R] {u : Fin k → Fin l → R} {z} (h : b₁₂ (shear u * z) = 0) (i j) :
    ((shear u).val - 1) i j = 0 ∨ ((shear u).val - 1) i j = -((shear u).val * (z.val - 1)) i j := by
  rw [mul_sub, mul_one, ← Units.val_mul, ← Units.val_one]
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [Matrix.sub_apply, entry₁₁, entry₁₂, entry₂₁, entry₂₂, h] <;> simp

private theorem displacement_shear_le {w} (e : infinite c = shear w) (h : b₁₂ (infinite (c * z)) = 0)
    (hz : displacement z ≤ 1 / 2) : displacement c ≤ 2 * displacement z := by
  rw [map_mul, e] at h
  have le : displacement c ≤ archNorm (c.val * (z.val - 1)) := (archNorm_le_iff (archNorm_nonneg _)).2 fun i =>
    (Finset.sum_le_sum fun j _ => by
      change ‖arch (c.val - 1) i j‖ ≤ ‖arch (c.val * (z.val - 1)) i j‖
      simp only [map_sub, map_mul, map_one, show arch c.val = _ from congrArg Units.val e]
      rcases entry_eq h i j with h | h <;> rw [h]
      exacts [norm_zero.trans_le (norm_nonneg _), (norm_neg _).le]).trans (sum_le_archNorm _ i)
  nlinarith [le.trans (archNorm_mul_le_of_le (d := displacement z) (archNorm_le_displacement c) le_rfl), displacement_nonneg c]

theorem displacement_mul_le' {g : G K n} (le : displacement g ≤ 1) (h : G K n) :
    displacement (g * h) ≤ displacement g + 2 * displacement h := by
  nlinarith [displacement_mul_le g h, displacement_nonneg h]

private theorem displacement_div (hN : 20 ≤ N) (hy : y ∈ near K (k + l) N) (hc : c ∈ near K (k + l) N) :
    N * displacement (y * c⁻¹) ≤ 5 ∧ displacement (y * c⁻¹) ≤ 1 / 2 := by
  have hN' : (20 : ℝ) ≤ N := mod_cast hN
  have h1 := displacement_inv_le (displacement_le_half hc (by omega))
  have h2 := displacement_mul_le' ((displacement_le_half hy (by omega)).trans (by norm_num)) c⁻¹
  have : N * displacement (y * c⁻¹) ≤ 5 := by nlinarith [hy.2, hc.2]
  exact ⟨this, by nlinarith⟩

def Close (N : ℕ) (g : G K n) : Prop := HasLevel N g ∧ N * displacement g ≤ 20

theorem Close.mem_near {g : G K n} {M : ℕ} (h : Close (M * N) g) (hN : 20 ≤ N) : g ∈ near K n M := by
  have hN' : (20 : ℝ) ≤ N := mod_cast hN
  refine ⟨h.1.of_dvd (dvd_mul_right ..), ?_⟩
  have := h.2; push_cast at this; nlinarith

variable (K n) in
theorem eventually_close {P : G K n → Prop} (h : ∀ᶠ g in 𝓝 1, P g) : ∀ᶠ N in divisible, ∀ g, Close N g → P g := by
  obtain ⟨M, sub, pos⟩ := ((eventually_near_subset h).and (eventually_ge_nat 1)).exists
  filter_upwards [eventually_dvd pos, eventually_ge_nat (M * 20)]
  rintro _ ⟨N, rfl⟩ le g hg
  exact sub (hg.mem_near (Nat.le_of_mul_le_mul_left le pos))

theorem Lies.close (h : Lies N (shear u * y) m) (hN : 20 ≤ N) (hy : y ∈ near K (k + l) N)
    (int : shear u ∈ unitsOff K (k + l) N) : Close N (shear u) ∧ Close N m.1 ∧ Close N m.2 := by
  obtain ⟨p, c, hp, hc, e⟩ := h
  rw [eq_mul_inv_of_mul_eq e.symm, mul_assoc] at hp
  obtain ⟨five, half⟩ := displacement_div hN hy hc.1
  have level := hy.1.mul hc.1.1.symm
  generalize y * c⁻¹ = z at *
  have d₁ := displacement_shear_le (map_shear _ u) hp.infinite.2 half
  have d₂ := displacement_mul_le' (g := shear u) (by linarith) z
  have fin (v : Place K) : finNorm v ((shear u).val - 1) ≤ ‖(N : v.adicCompletion K)‖ := by
    by_cases hv : Divides v N
    · have le : finNorm v ((shear u).val - 1) ≤ finNorm v ((shear u).val * (z.val - 1)) :=
        (finNorm_le_iff (finNorm_nonneg ..)).2 fun i j => by
          rcases entry_eq hp.2 i j with h | h <;> rw [h]
          exacts [by simp [finNorm_nonneg], by rw [map_neg, norm_neg]; exact le_finNorm ..]
      have whole := finNorm_add_le (le_max_left (finNorm v ((shear u).val - 1)) 1) ((IsIntegral.one.le v).trans (le_max_right ..))
      rw [sub_add_cancel] at whole
      have lt := norm_natCast_lt_one_iff.2 hv
      have := le.trans (finNorm_mul_le whole (level.finNorm_le v))
      rcases max_cases (finNorm v ((shear u).val - 1)) 1 with h | h <;> rw [h.1] at this <;> nlinarith [h.2]
    · rw [norm_natCast_eq_one hv, sub_eq_add_neg]
      exact finNorm_add_le ((finNorm_le_iff zero_le_one).2 (mem_maximalCompact_iff_integral_inv.1 (int v hv)).1) (IsIntegral.one.neg.le v)
  have level' : HasLevel N (shear u) := .of_finNorm fin fun v => by
    have mem : component v (shear u) ∈ RamanujanSelberg.KO v (k + l) :=
      mem_maximalCompact_iff_order_eq_zero.2 ⟨IsIntegral.of_sub_one fin v, by rw [component, map_shear, order_unipotent (shear_mem _)]⟩
    exact (mem_maximalCompact_iff_integral_inv.1 mem).2
  obtain ⟨l₁, l₂⟩ := hp.hasLevel (level'.mul level)
  obtain ⟨m₁, m₂⟩ := hp.displacement_le
  have := N.cast_nonneg (α := ℝ)
  exact ⟨⟨level', by nlinarith⟩, ⟨l₁, by nlinarith⟩, l₂, by nlinarith⟩

open scoped Matrix.Norms.Operator in
private theorem isUnit_block (h : displacement z < 1) : IsUnit (arch (b₁₁ z)) := by
  have le : archNorm (b₁₁ z - 1) ≤ displacement z := (archNorm_le_iff (displacement_nonneg z)).2 fun i => by
    refine le_trans ?_ (sum_le_archNorm _ (Fin.castAdd l i))
    rw [Fin.sum_univ_add]
    exact le_add_of_le_of_nonneg (by simp [entry₁₁, Matrix.one_apply]) (by positivity)
  rw [archNorm_eq, map_sub, map_one, norm_sub_rev] at le
  simpa using isUnit_one_sub_of_norm_lt_one (le.trans_lt h)

theorem exists_lies (hN : 4 ≤ N) (hg : g ∈ near K (k + l) (N * N)) : ∃ m, Lies N g m := by
  have hN' : (4 : ℝ) ≤ N := mod_cast hN
  have small : N * displacement g ≤ 1 / 4 := by have := hg.2; push_cast at this; nlinarith
  have quarter : displacement g ≤ 1 / 4 := by nlinarith
  obtain ⟨w, _, hw⟩ := exists_hasLevi_mul_shear (g := infinite g) (isUnit_block (z := g) (by linarith))
  obtain ⟨p, inf, fin⟩ := exists_infinite_eq (infinite g * shear w)
  obtain ⟨m, hp⟩ := exists_hasLevi (p := p) <| Matrix.ext fun i j => adele_ext (congrFun₂ (inf ▸ hw).2 i j)
    fun v => congrFun₂ ((congrArg b₁₂ (fin v)).trans b₁₂_one) i j
  have e : infinite (p⁻¹ * g) = shear (-w) := by simp [inf, shear_neg]
  have d₁ := displacement_inv_le (g := g) (by linarith)
  have d₂ := displacement_shear_le (z := g⁻¹) e (by rw [mul_inv_cancel_right]; exact hp.inv.infinite.2) (by linarith)
  exact ⟨m, p, p⁻¹ * g, hp, ⟨⟨(hasLevel_of_components fin).symm.mul (hg.1.of_dvd (dvd_mul_right ..)), by nlinarith⟩, _, e⟩, by simp⟩

theorem Lies.isUnit {γ : GL (Fin (k + l)) K} (h : Lies N (rat K γ * (g * y)) m) (hN : 20 ≤ N)
    (hg : g ∈ unipotent (k + l) (Adele K)) (hy : y ∈ near K (k + l) N) : IsUnit (b₁₁ γ) := by
  obtain ⟨p, c, hp, hc, e⟩ := h
  obtain ⟨u, m', -, -, e'⟩ := exists_shear_mul_levi (inv_mem hg)
  have unit := isUnit_block ((displacement_div hN hc.1 hy).2.trans_lt (by norm_num))
  have eq : rat K γ = p * (c * y⁻¹) * (shear u * levi m') := by rw [← e', eq_mul_inv_of_mul_eq e]; group
  generalize c * y⁻¹ = z at *
  have : IsUnit (arch (b₁₁ (rat K γ))) := by
    rw [show b₁₁ (rat K γ) = m.1.val * b₁₁ z * m'.1.val by simp [eq, hp.1, hp.2], map_mul, map_mul]
    exact ((m.1.isUnit.map _).mul unit).mul (m'.1.isUnit.map _)
  change IsUnit (((RingHom.fst _ _).comp (φK K)).mapMatrix (b₁₁ γ)) at this
  rw [Matrix.isUnit_iff_isUnit_det] at this ⊢
  rw [← RingHom.map_det] at this
  exact isUnit_iff_ne_zero.2 (ne_zero_of_map this.ne_zero)

variable (K k l) in
def radicalMeasure : Measure (Fin k → Fin l → Adele K) := .pi fun _ => .pi fun _ => adeleMeasure K

instance isAddHaarMeasure_radicalMeasure : (radicalMeasure K k l).IsAddHaarMeasure :=
  have : (adeleMeasure K).IsAddHaarMeasure := inferInstance
  have : (Measure.pi fun _ : Fin l => adeleMeasure K).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  Measure.pi.isAddHaarMeasure _

instance sigmaFinite_radicalMeasure : SigmaFinite (radicalMeasure K k l) := ((isTorus_vector K l).pi (Fin k)).sigmaFinite

theorem isCompact_preimage_shear {S : Set (G K (k + l))} (h : IsCompact S) : IsCompact (shear ⁻¹' S) :=
  have : Continuous fun (g : G K (k + l)) i j => b₁₂ g i j := Units.continuous_val.matrix_submatrix _ _
  (h.image this).of_isClosed_subset (h.isClosed.preimage continuous_shear) fun u hu => ⟨_, hu, b₁₂_shear⟩

variable (K k l) in
theorem exists_le_measure : ∃ c : ℕ, ∀ᶠ N : ℕ in divisible,
    1 ≤ N ^ c * (radicalMeasure K k l).real (shear ⁻¹' near K (k + l) N) := by
  obtain ⟨c, cover⟩ := Volume.exists_cover K (k + l)
  have fin {N} (h : 2 ≤ N) : radicalMeasure K k l (shear ⁻¹' near K (k + l) N) ≠ ⊤ :=
    (isCompact_preimage_shear (isCompact_near h)).measure_ne_top
  have pos : 0 < (radicalMeasure K k l).real (shear ⁻¹' near K (k + l) 2) := ENNReal.toReal_pos
    (Measure.measure_pos_of_mem_nhds _ (continuous_shear.tendsto' 0 1 shear_zero (near_mem_nhds two_pos))).ne' (fin le_rfl)
  refine ⟨3 * c + 1, ?_⟩
  filter_upwards [(tendsto_pow_divisible three_ne_zero).eventually (divisible_le_atTop cover), eventually_ge_nat 3,
    eventually_ge (1 / (radicalMeasure K k l).real (shear ⁻¹' near K (k + l) 2))] with N ⟨s, card, cover⟩ hN large
  have N0 : 0 < N := by omega
  have piece (y : G K (k + l)) : radicalMeasure K k l {u | y⁻¹ * shear u ∈ near K (k + l) (N ^ 3)} ≤
      radicalMeasure K k l (shear ⁻¹' near K (k + l) N) := by
    obtain e | ⟨u₀, h⟩ := Set.eq_empty_or_nonempty {u | y⁻¹ * shear u ∈ near K (k + l) (N ^ 3)}
    · rw [e]; simp
    refine (measure_mono fun u hu => ?_).trans (measure_preimage_add _ (-u₀) _).le
    rw [pow_three'] at h hu
    simpa [shear_add, shear_neg, mul_assoc] using
      mul_mem_near (inv_mem_near h (by positivity) (by omega)) (near_anti (dvd_mul_right ..) (by positivity) hu) N0 hN
  have le : radicalMeasure K k l (shear ⁻¹' near K (k + l) 2) ≤ s.card • radicalMeasure K k l (shear ⁻¹' near K (k + l) N) := by
    refine le_trans (measure_mono fun u hu => ?_) ((measure_biUnion_finset_le s _).trans (s.sum_le_card_nsmul _ _ fun y _ => piece y))
    simpa using cover _ (near_subset_ball le_rfl (Nat.one_lt_pow three_ne_zero (by omega)) hu)
  have le' := ENNReal.toReal_mono (by rw [nsmul_eq_mul]; exact ENNReal.mul_ne_top (by simp) (fin (by omega))) le
  simp only [nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def] at le'
  refine ((div_le_iff₀ pos).1 large).trans ?_
  grw [le', card]
  exact le_of_eq (by push_cast; ring)

end FontaineMazurTheory.Automorphy.Eisenstein
