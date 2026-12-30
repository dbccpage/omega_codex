import Gln.PadicHodgeTheory.DeRham.TateSen.IntervalConditions
import Gln.PadicHodgeTheory.DeRham.LocallyAnalytic.Actions

noncomputable section

namespace DeRhamLocal.ExpansionAux

open Filter Topology

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

theorem q_pos : (0 : ℝ) < 𝐪 := inv_pos.2 (Nat.cast_pos.2 (Fact.out : p.Prime).pos)

theorem q_lt_one : (𝐪 : ℝ) < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)

theorem hasSum_of_eq {M : Type} [AddCommMonoid M] [TopologicalSpace M] {f f' : ℕ → M} {s : M} (h : HasSum f s)
    (e : ∀ n, f' n = f n) : HasSum f' s := (funext e : f' = f) ▸ h

section
variable {k R : Type} [NormedField k] [NormedRing R] [NormedAlgebra k R]

theorem norm_term_le {a : ℕ → R} {A C : ℝ} (ha : ∀ i, ‖a i‖ ≤ A * C ^ i) (x : k) (i : ℕ) :
    ‖x ^ i • a i‖ ≤ A * (C * ‖x‖) ^ i := by
  rw [norm_smul, norm_pow, mul_pow]
  calc ‖x‖ ^ i * ‖a i‖ ≤ ‖x‖ ^ i * (A * C ^ i) := by gcongr; exact ha i
    _ = _ := by ring

theorem summable_norm_term {a : ℕ → R} {A C : ℝ} (ha : ∀ i, ‖a i‖ ≤ A * C ^ i) (hC : 0 ≤ C) {x : k}
    (hx : C * ‖x‖ < 1) : Summable fun i => ‖x ^ i • a i‖ :=
  .of_nonneg_of_le (fun _ => norm_nonneg _) (norm_term_le ha x)
    ((summable_geometric_of_lt_one (by positivity) hx).mul_left A)

theorem hasSum_cauchy [CompleteSpace R] {a b : ℕ → R} {A B C : ℝ} (ha : ∀ i, ‖a i‖ ≤ A * C ^ i)
    (hb : ∀ i, ‖b i‖ ≤ B * C ^ i) (hC : 0 ≤ C) {x : k} (hx : C * ‖x‖ < 1) {s t : R}
    (hs : HasSum (fun i => x ^ i • a i) s) (ht : HasSum (fun i => x ^ i • b i) t) :
    HasSum (fun n => x ^ n • ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, a ij.1 * b ij.2) (s * t) := by
  have sa := summable_norm_term ha hC hx
  have sb := summable_norm_term hb hC hx
  have h := (summable_norm_sum_mul_antidiagonal_of_summable_norm sa sb).of_norm.hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm sa sb, hs.tsum_eq, ht.tsum_eq] at h
  refine hasSum_of_eq h fun n => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [smul_mul_smul_comm, ← pow_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hij]
end

theorem coeff_eq_of_mul {R : Type} [NormedRing R] [NormedAlgebra ℚ_[p] R] [CompleteSpace R] [IsUltrametricDist R]
    {a b c : ℕ → R} {A B D C δ : ℝ} (ha : ∀ i, ‖a i‖ ≤ A * C ^ i) (hb : ∀ i, ‖b i‖ ≤ B * C ^ i)
    (hc : ∀ i, ‖c i‖ ≤ D * C ^ i) (hC : 0 ≤ C) (pos : 0 < δ) (lt : C * δ < 1)
    (h : ∀ g : PadicAbsoluteGaloisGroup₃ p, ‖cyclotomicCharSubOne g‖ ≤ δ → ∃ s t, HasSum (fun i => cyclotomicCharSubOne g ^ i • a i) s ∧
      HasSum (fun i => cyclotomicCharSubOne g ^ i • b i) t ∧ HasSum (fun i => cyclotomicCharSubOne g ^ i • c i) (s * t)) (n : ℕ) :
    c n = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, a ij.1 * b ij.2 := by
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (ha 0)
  have hB : 0 ≤ B := by simpa using (norm_nonneg _).trans (hb 0)
  refine sub_eq_zero.1 (eq_zero_of_hasSum (p := p) (A := D + A * B) (C := C)
    (c := fun n => c n - ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, a ij.1 * b ij.2) (fun i => ?_) pos (fun g hg => ?_) n)
  · refine (norm_sub_le _ _).trans ?_
    rw [add_mul]
    refine add_le_add (hc i) (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun ij hij => ?_)
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hij]
    calc ‖a ij.1 * b ij.2‖ ≤ ‖a ij.1‖ * ‖b ij.2‖ := norm_mul_le _ _
      _ ≤ (A * C ^ ij.1) * (B * C ^ ij.2) := mul_le_mul (ha _) (hb _) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · obtain ⟨s, t, hs, ht, hst⟩ := h g hg
    have := hst.sub (hasSum_cauchy ha hb hC ((mul_le_mul_of_nonneg_left hg hC).trans_lt lt) hs ht)
    simpa only [sub_self, smul_sub] using this

theorem norm_cyclotomicTeichmullerRobba_sub_one_pos (n : ℕ) : 0 < ‖CyclotomicTeichmullerRobba p (n + 1) - 1‖ := by
  rw [norm_cyclotomicTeichmullerRobba_sub_one]; exact Real.rpow_pos_of_pos q_pos _

theorem norm_cyclotomicTeichmullerRobba_succ_sub_one_lt (n : ℕ) : ‖CyclotomicTeichmullerRobba p (n + 1) - 1‖ < 1 := by
  rw [norm_cyclotomicTeichmullerRobba_sub_one]
  have h1 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have h2 : 0 < rad p := q_pos.trans inv_lt_rad
  exact Real.rpow_lt_one q_pos.le q_lt_one (div_pos h2 (mul_pos (sub_pos.2 h1) (by positivity)))

theorem norm_cyclotomicTeichmullerRobba₂ (n : ℕ) : ‖CyclotomicTeichmullerRobba p (n + 1)‖ = 1 := by
  have h := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := CyclotomicTeichmullerRobba p (n + 1) - 1) (y := 1)
    (by rw [norm_one]; exact (norm_cyclotomicTeichmullerRobba_succ_sub_one_lt n).ne)
  rwa [sub_add_cancel, norm_one, max_eq_right (norm_cyclotomicTeichmullerRobba_succ_sub_one_lt n).le] at h

theorem eventually_norm_smul_sub_le_cyclotomicLayerField (n : ℕ) {η : ℝ} (pos : 0 < η) :
    ∀ᶠ g in 𝓝 (1 : PadicAbsoluteGaloisGroup₃ p), ∀ a ∈ CyclotomicLayerField₂ p (n + 1), ‖g • a - a‖ ≤ η * ‖a‖ := by
  have h0 := norm_cyclotomicTeichmullerRobba_sub_one_pos (p := p) n
  have h := (continuous_orbit_robba (CyclotomicTeichmullerRobba p (n + 1))).tendsto 1
  rw [one_smul] at h
  filter_upwards [Metric.tendsto_nhds.1 h _ (mul_pos pos h0)] with g hg a ha
  rw [dist_eq_norm] at hg
  refine le_of_mul_le_mul_right ((norm_smul_sub_le g ha).trans ?_) h0
  calc _ ≤ η * ‖CyclotomicTeichmullerRobba p (n + 1) - 1‖ * ‖a‖ := by gcongr
    _ = _ := by ring

theorem isClosed_cyclotomicLayerField₂ (n : ℕ) : IsClosed (CyclotomicLayerField₂ p n : Set (ExtendedRobbaField p)) := Subalgebra.isClosed_topologicalClosure _

instance (n : ℕ) : CompleteSpace (CyclotomicLayerField₂ p n) := (isClosed_cyclotomicLayerField₂ n).completeSpace_coe

theorem cyclotomicTeichmullerRobba_mem_layerField₂ (n : ℕ) : CyclotomicTeichmullerRobba p n ∈ CyclotomicLayerField₂ p n :=
  Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin (by simp))

theorem inv_cyclotomicTeichmullerRobba_sub_one_mem (n : ℕ) : (CyclotomicTeichmullerRobba p n - 1)⁻¹ ∈ CyclotomicLayerField₂ p n :=
  Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin (by simp))

theorem cyclotomicLevel_algHom_ext {n : ℕ} {f f' : CyclotomicLayerField₂ p (n + 1) →ₐ[ℚ_[p]] ExtendedRobbaField p} (cf : Continuous f) (cf' : Continuous f')
    (h : f ⟨_, cyclotomicTeichmullerRobba_mem_layerField₂ _⟩ = f' ⟨_, cyclotomicTeichmullerRobba_mem_layerField₂ _⟩) : f = f' := by
  have ne : CyclotomicTeichmullerRobba p (n + 1) - 1 ≠ 0 := norm_pos_iff.1 (norm_cyclotomicTeichmullerRobba_sub_one_pos n)
  have one : (⟨_, inv_cyclotomicTeichmullerRobba_sub_one_mem _⟩ * (⟨_, cyclotomicTeichmullerRobba_mem_layerField₂ _⟩ - 1) : CyclotomicLayerField₂ p (n + 1)) = 1 := Subtype.ext (inv_mul_cancel₀ ne)
  have inv : ∀ φ : CyclotomicLayerField₂ p (n + 1) →ₐ[ℚ_[p]] ExtendedRobbaField p, φ ⟨_, inv_cyclotomicTeichmullerRobba_sub_one_mem _⟩ = (φ ⟨_, cyclotomicTeichmullerRobba_mem_layerField₂ _⟩ - 1)⁻¹ := fun φ =>
    eq_inv_of_mul_eq_one_left (by simpa using congrArg φ one)
  have le : CyclotomicLayerField₂ p (n + 1) ≤ (AlgHom.equalizer f f').map (CyclotomicLayerField₂ p (n + 1)).val := by
    refine Subalgebra.topologicalClosure_minimal (Algebra.adjoin_le ?_) ?_
    · rintro _ (rfl | rfl)
      · exact ⟨⟨_, cyclotomicTeichmullerRobba_mem_layerField₂ _⟩, h, rfl⟩
      · exact ⟨⟨_, inv_cyclotomicTeichmullerRobba_sub_one_mem _⟩, show f _ = f' _ by rw [inv, inv, h], rfl⟩
    · exact (isClosed_cyclotomicLayerField₂ _).isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_eq cf cf')
  ext a
  obtain ⟨b, hb, e⟩ := le a.2
  obtain rfl : b = a := Subtype.ext e
  exact hb

theorem cyclotomicLevel_algHom_ext_of_period_t {n : ℕ} {f f' : CyclotomicLayerField₂ p (n + 1) →ₐ[ℚ_[p]] ExtendedRobbaField p} (cf : Continuous f) (cf' : Continuous f')
    (nf : ‖f ⟨_, cyclotomicTeichmullerRobba_mem_layerField₂ _⟩ - CyclotomicTeichmullerRobba p (n + 1)‖ ≤ 𝐪 ^ 2) (nf' : ‖f' ⟨_, cyclotomicTeichmullerRobba_mem_layerField₂ _⟩ - CyclotomicTeichmullerRobba p (n + 1)‖ ≤ 𝐪 ^ 2)
    (h : f ⟨_, res_period_mem_cyclotomicLayerField n⟩ = f' ⟨_, res_period_mem_cyclotomicLayerField n⟩) : f = f' := by
  refine cyclotomicLevel_algHom_ext cf cf' ?_
  have : NormOneClass (CyclotomicLayerField₂ p (n + 1)) := ⟨norm_one (α := ExtendedRobbaField p)⟩
  have hE : ‖(⟨_, cyclotomicTeichmullerRobba_mem_layerField₂ _⟩ : CyclotomicLayerField₂ p (n + 1)) - 1‖ < 1 := norm_cyclotomicTeichmullerRobba_succ_sub_one_lt n
  have ht : (⟨_, res_period_mem_cyclotomicLayerField n⟩ : CyclotomicLayerField₂ p (n + 1)) = p ^ (n + 1) * padicBanachLog p (⟨_, cyclotomicTeichmullerRobba_mem_layerField₂ _⟩ : CyclotomicLayerField₂ p (n + 1)) := by
    apply Subtype.ext
    have := map_padicLog (CyclotomicLayerField₂ p (n + 1)).val continuous_subtype_val hE
    simp only [Subalgebra.coe_val] at this
    simp only [res_period_eq_padicBanachLog (n + 1), MulMemClass.coe_mul, SubmonoidClass.coe_pow, this, SubringClass.coe_natCast]
  rw [ht, map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast, map_padicLog f cf hE, map_padicLog f' cf' hE] at h
  have h := mul_left_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) h
  have ne : CyclotomicTeichmullerRobba p (n + 1) ≠ 0 := norm_pos_iff.1 (by rw [norm_cyclotomicTeichmullerRobba₂]; exact one_pos)
  have q2 : (𝐪 : ℝ) ^ 2 < 1 := pow_lt_one₀ q_pos.le q_lt_one two_ne_zero
  have key : ∀ u : ExtendedRobbaField p, ‖u - CyclotomicTeichmullerRobba p (n + 1)‖ ≤ 𝐪 ^ 2 → ‖u / CyclotomicTeichmullerRobba p (n + 1) - 1‖ ≤ 𝐪 ^ 2 ∧
      padicBanachLog p u = padicBanachLog p (u / CyclotomicTeichmullerRobba p (n + 1)) + padicBanachLog p (CyclotomicTeichmullerRobba p (n + 1)) := fun u hu => by
    have h1 : ‖u / CyclotomicTeichmullerRobba p (n + 1) - 1‖ ≤ 𝐪 ^ 2 := by
      rwa [div_sub_one ne, norm_div, norm_cyclotomicTeichmullerRobba₂, div_one]
    refine ⟨h1, ?_⟩
    rw [← padicBanachLog_mul (h1.trans_lt q2) (norm_cyclotomicTeichmullerRobba_succ_sub_one_lt n), div_mul_cancel₀ _ ne]
  obtain ⟨a1, a2⟩ := key _ nf
  obtain ⟨b1, b2⟩ := key _ nf'
  rw [a2, b2, add_left_inj] at h
  have := norm_padicBanachLog_sub a1 b1
  rw [h, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at this
  exact (div_left_inj' ne).1 this

variable (p) in
def cyclotomicLayerFieldAction (n : ℕ) : PadicAbsoluteGaloisGroup₃ p →* Module.End ℚ_[p] (CyclotomicLayerField₂ p (n + 1)) where
  toFun g :=
    { toFun a := ⟨g • a.1, smul_mem_cyclotomicLayerField g a.2⟩
      map_add' a b := Subtype.ext (smul_add g a.1 b.1)
      map_smul' c a := Subtype.ext ((robbaMap (.gal g)).toLinearMap.map_smul c a.1) }
  map_one' := LinearMap.ext fun a => Subtype.ext (one_smul _ a.1)
  map_mul' g g' := LinearMap.ext fun a => Subtype.ext (mul_smul g g' a.1)

theorem exists_coeff (n : ℕ) : ∃ (c : ℕ → CyclotomicLayerField₂ p (n + 1) →ₗ[ℚ_[p]] ExtendedRobbaField p) (C δ : ℝ), 1 ≤ C ∧ 0 < δ ∧ C * δ < 1 ∧
    (∀ a, c 0 a = a) ∧ (∀ i a, ‖c i a‖ ≤ C ^ i * ‖a‖) ∧
    ∀ g : PadicAbsoluteGaloisGroup₃ p, ‖cyclotomicCharSubOne g‖ ≤ δ → ∀ a, HasSum (fun i => cyclotomicCharSubOne g ^ i • c i a) (g • a.1) := by
  obtain ⟨N, C, δ, h1, h2, h3, h4, h5⟩ := exists_nabla (cyclotomicLayerFieldAction p n)
    (fun h hh => LinearMap.ext fun a => Subtype.ext (smul_eq_of_mem_cyclotomicLimit hh (cyclotomicLevel_le_cyclotomicLimit n a.2)))
    (fun v => (continuous_orbit_robba v.1).subtype_mk _)
    ((eventually_norm_smul_sub_le_cyclotomicLayerField n (pow_pos q_pos 2)).mono fun g hg v => hg v.1 v.2)
  refine ⟨fun i => (CyclotomicLayerField₂ p (n + 1)).val.toLinearMap ∘ₗ bin p N i, C, δ, h1, h2, h3, fun a => rfl, h4,
    fun g hg a => ?_⟩
  exact (h5 g hg a).map (CyclotomicLayerField₂ p (n + 1)).val continuous_subtype_val

end DeRhamLocal.ExpansionAux
