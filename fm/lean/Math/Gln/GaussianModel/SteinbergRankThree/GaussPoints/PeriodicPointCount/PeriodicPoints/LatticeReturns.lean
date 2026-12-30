import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.PeriodicPoints.ClosingLemma
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.PeriodicPoints.Mixing

noncomputable section
namespace SteinbergRankThree.Gauss.Count.Points
open Filter Topology MeasureTheory Set
open scoped MatrixGroups ENNReal

variable [Datum] {p : ℕ} [P : Fact p.Prime] (s : Split ℚ_[p]) {S T W : Set G}

theorem card_mul_le {α : Type} [Fintype α] (u : α → G) (m : MeasurableSet S) (w : ∀ g ∈ S, ∀ i, g * u i ∈ W)
    (d : ∀ g ∈ S, ∀ i k, g * (u i * (u k)⁻¹) ∈ S → i = k) : Fintype.card α * volume S ≤ volume W := by
  have := measure_iUnion (μ := volume) (f := fun i => (· * (u i)⁻¹) ⁻¹' S)
    (fun i k n => disjoint_left.2 fun g a b => n (d _ a i k (by simpa [mul_assoc] using b))) fun i => m.preimage (by fun_prop)
  simp only [measure_preimage_mul_right, tsum_fintype, Finset.sum_const, nsmul_eq_mul] at this
  exact this.ge.trans (measure_mono (iUnion_subset fun i g a => by simpa using w _ a i))

theorem pow_mul_le (m : MeasurableSet S) (w : ∀ g ∈ S, ∀ k ∈ integers p, g * s.sl k ∈ W) {r : ℕ}
    (d : ∀ g ∈ S, ∀ y, upper y ∈ integers p → g * s.sl (upper y) ∈ S → ‖y‖ ≤ (p : ℝ) ^ (-r : ℤ)) : p ^ (2 * r) * volume S ≤ volume W := by
  have int (a b : ℤ) : upper (a, b) ∈ integers p := upper_mem (Padic.norm_int_le_one _) (Padic.norm_int_le_one _)
  have eq {i k : Fin (p ^ r)} (h : ‖((i - k : ℤ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-r : ℤ)) : i = k :=
    Fin.ext ((Nat.modEq_of_dvd (by simpa using (Padic.norm_int_le_pow_iff_dvd _ _).1 h)).eq_of_lt_of_lt k.2 i.2).symm
  refine le_trans (by simp [two_mul, pow_add]) (card_mul_le (fun i : Fin (p ^ r) × Fin (p ^ r) => s.sl (upper ((i.1 : ℤ), (i.2 : ℤ)))) m
    (fun g a i => w g a _ (int ..)) fun g a i k b => ?_)
  rw [← map_inv, ← map_mul, inv_upper, ← upper_add, ← sub_eq_add_neg, Prod.mk_sub_mk, ← Int.cast_sub, ← Int.cast_sub] at b
  exact Prod.ext_iff.2 ((norm_prod_le_iff.1 (d g a _ (int ..) b)).imp eq eq)

def Within (Θ : G → ℝ) (j : ℕ) : Prop :=
  ∀ w ∈ tsupport Θ, ∀ w' ∈ tsupport Θ, ∀ k ∈ integers p, ∀ i, ‖((s.slAt w)⁻¹ * k * s.slAt w').1 0 i‖ ≤ (p : ℝ) ^ j

variable {s} {Θ : G → ℝ} {j : ℕ}

theorem Within.volume_le (h : Within s Θ j) (c : Continuous Θ) (t : MeasurableSet T) (w : ∀ g ∈ T, ∀ k ∈ integers p, g * s.sl k ∈ W) {n r : ℕ}
    (e : 3 * n = j + r) (δ : G) : p ^ (2 * r) * volume ({g | g⁻¹ * δ * g * s.sl (Separation.slope p ^ n) ∈ tsupport Θ} ∩ T) ≤ volume W := by
  refine pow_mul_le s (((isClosed_tsupport _).preimage (by fun_prop)).measurableSet.inter t) (fun g m => w g m.2) fun g a y i b => ?_
  have pos : (0 : ℝ) < p := Nat.cast_pos.2 P.out.pos
  obtain ⟨z, rfl⟩ : ∃ z, ((p : ℚ_[p]) ^ n) ^ 3 • z = y := ⟨_, smul_inv_smul₀ (by simp [P.out.ne_zero]) y⟩
  have k := h _ a.1 _ b.1 _ i
  rw [show _ * _ * s.slAt _ = upper z by
    rw [← inv_mul_eq_of_eq_mul (upper_mul_slope z n)]; simp only [map_mul, map_inv, s.slAt_sl]; group] at k
  grw [norm_smul, (norm_prod_le_iff.2 ⟨k 1, k 2⟩ : ‖z‖ ≤ _), ← pow_mul', e]
  simp [pow_add]; field_simp; rfl

theorem exists_mul_pow_le_sum {I : Set SL(3, ℚ_[ℓ])} (i : IsInertCompactOpen I) (b : Bump Θ) (h : Within s Θ j) (t : IsCompact T) (c : IsCompact W)
    (w : ∀ g ∈ T, ∀ k ∈ integers p, g * s.sl k ∈ W) (v : 0 < volume.real T) {A : ℝ} (pos : 0 ≤ A)
    (lt : A * (p ^ (2 * j) * volume.real W / volume.real T) < (∫ g, Θ g) * (volume.real I / volume.real Γ.domain)) :
    ∀ᶠ n : ℕ in atTop, ∃ (t : Finset Γ) (g : Γ → G), (∀ δ ∈ t, Γ.toSL δ ∈ I ∧ g δ ∈ T ∧ Θ ((g δ)⁻¹ * Γ.toG δ * g δ * s.sl (Separation.slope p ^ n)) ≠ 0) ∧
      A * p ^ (6 * n) ≤ ∑ δ ∈ t, Θ ((g δ)⁻¹ * Γ.toG δ * g δ * s.sl (Separation.slope p ^ n)) := by
  classical
  have := b.continuous
  obtain ⟨B, lt, k⟩ := exists_between lt
  have posB : 0 ≤ B := le_trans (by positivity) lt.le
  have mix : Mixing ((atTop.map fun n : ℕ => s.sl (Separation.slope p ^ n)).map (·, 1)) := fun f ψ a b c d => (s.mixing f ψ a b c d).mono_left
    (tendsto_map'_iff.2 (tendsto_comap_iff.2 (tendsto_slope.congr fun _ => (s.slAt_sl _).symm)))
  filter_upwards [eventually_map.1 (return_displacement_equidistribution mix i.isCompact i.isOpen b t (A := .ofReal B) (by
    refine ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg posB).2 k).trans_le (ENNReal.ofReal_le_of_le_toReal ?_)
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall b.nonneg) this.aestronglyMeasurable]; simp [Measure.real])), eventually_ge_atTop j] with n k l
  obtain ⟨r, e⟩ := Nat.exists_eq_add_of_le (show j ≤ 3 * n by omega)
  let f δ (g : G) := Θ (g⁻¹ * Γ.toG δ * g * s.sl (Separation.slope p ^ n))
  choose g m top using fun δ => t.exists_isMaxOn (nonempty_of_measureReal_ne_zero v.ne') (f := f δ) (by fun_prop)
  by_contra! no
  have each (δ) : p ^ (2 * r) * ∫⁻ x in T, .ofReal (f δ x) ≤ volume W * .ofReal (f δ (g δ)) := by
    grw [← h.volume_le this t.measurableSet w e (Γ.toG δ), mul_assoc, ← Measure.restrict_apply' t.measurableSet, mul_comm _ (ENNReal.ofReal _),
      ← lintegral_indicator_const_le]
    exact mul_le_mul' le_rfl (setLIntegral_mono' t.measurableSet fun x m => le_indicator_apply (fun _ => ENNReal.ofReal_le_ofReal (top δ m))
      fun z => (ENNReal.ofReal_of_nonpos (image_eq_zero_of_notMem_tsupport (f := Θ) z).le).le)
  have all : ∑' δ, .ofReal (f δ (g δ)) * I.indicator 1 (Γ.toSL δ) ≤ ENNReal.ofReal (A * p ^ (6 * n)) := ENNReal.summable.tsum_le_of_sum_le fun t => by
    grw [← no {δ ∈ t | Γ.toSL δ ∈ I ∧ g δ ∈ T ∧ f δ (g δ) ≠ 0} g fun _ a => (Finset.mem_filter.1 a).2,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => b.nonneg _, Finset.sum_filter]
    refine Finset.sum_le_sum fun δ _ => show _ ≤ ite _ (ENNReal.ofReal (f δ (g δ))) _ from ?_
    by_cases a : Γ.toSL δ ∈ I <;> by_cases z : f δ (g δ) = 0 <;> simp [a, z, m]
  have le : p ^ (2 * r) * (.ofReal B * volume T) ≤ volume W * .ofReal (A * p ^ (6 * n)) := by
    grw [k, ← all, lintegral_tsum fun _ => by fun_prop, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun δ => ?_
    rw [lintegral_mul_const _ (by fun_prop), ← mul_assoc, ← mul_assoc]
    exact mul_le_mul' (each δ) le_rfl
  replace le := ENNReal.toReal_mono (ENNReal.mul_ne_top c.measure_ne_top ENNReal.ofReal_ne_top) le
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ← measureReal_def] at le
  rw [ENNReal.toReal_ofReal posB, ENNReal.toReal_ofReal (by positivity), show 6 * n = 2 * j + 2 * r by omega, pow_add] at le
  rw [← mul_div_assoc, div_lt_iff₀ v] at lt
  linarith [mul_lt_mul_of_pos_left lt (pow_pos (Nat.cast_pos.2 P.out.pos) (2 * r))]

end SteinbergRankThree.Gauss.Count.Points
