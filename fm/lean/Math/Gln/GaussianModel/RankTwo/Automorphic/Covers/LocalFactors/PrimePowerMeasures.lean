import Gln.GaussianModel.RankTwo.Automorphic.Covers.LocalFactors.HeckeCharacter
import Gln.GaussianModel.RankTwo.Automorphic.Covers.LocalFactors.Separation

noncomputable section
namespace Automorphic.Local
open GaussianFoundations HeckeCharacters₂ Filter Finset MeasureTheory ComplexConjugate NumberField Submodule Classical
open ArithmeticFunction (vonMangoldt)
open scoped BoundedContinuousFunction Pointwise ComplexOrder
variable {F G : Type} [Field F] [NumberField F] [TopologicalSpace G] [MeasurableSpace G] {d n : ℕ} {f χ : G → ℂ} {ψ φ : Hecke F}

theorem ae_zero [OpensMeasurableSpace G] {μ : Measure G} [IsFiniteMeasure μ] (f : G →ᵇ ℂ) (h : ∫ g, f g * conj (f g) ∂μ = 0) : ∀ᵐ g ∂μ, f g = 0 := by
  simp only [Complex.mul_conj, integral_complex_ofReal, Complex.ofReal_eq_zero] at h
  simpa [EventuallyEq] using (integral_eq_zero_iff_of_nonneg (fun g => Complex.normSq_nonneg _) (by simpa [Complex.norm_mul_self_eq_normSq] using ((f * f).integrable μ).norm)).1 h

theorem integral_mul_eq [OpensMeasurableSpace G] {μ : Measure G} [IsProbabilityMeasure μ] (f : G →ᵇ ℂ) {c} (e : ∫ g, f g ∂μ = c)
    (h : ∫ g, f g * conj (f g) ∂μ = c * conj c) (χ : G → ℂ) : ∫ g, f g * χ g ∂μ = c * ∫ g, χ g ∂μ := by
  rw [← integral_const_mul]
  refine integral_congr_ae ((ae_zero (μ := μ) (f - .const G c) ?_).mono fun g z => congrArg (· * χ g) (sub_eq_zero.1 z))
  have i := f.integrable μ
  have j : Integrable (fun g => conj (f g)) μ := (star f).integrable μ
  have k : Integrable (fun g => f g * conj (f g)) μ := (f * star f).integrable μ
  simp (disch := fun_prop) [mul_sub, sub_mul, integral_sub, integral_const_mul, integral_mul_const, integral_conj, e, h]

variable [Group G] (W : Weil F G)

omit [MeasurableSpace G] in
theorem exists_bounded (h : IsChar d f) : ∃ g : G →ᵇ ℂ, ⇑g = f := ⟨.ofNormedAddCommGroup f h.continuous d h.norm_le, rfl⟩

theorem primitive_mul (h : φ.𝔪 = ⊤) (p : ψ.Primitive) : (φ * ψ).Primitive := by
  simp only [Statement.Hecke.Primitive, Statement.Hecke.mul_𝔪, h, top_inf_eq]
  refine fun 𝔫 le H => p 𝔫 le fun a z c m => ?_
  have n : (a : F) ≠ 0 := by simpa
  simpa [Statement.Hecke.arch_add n, φ.eq_arch z (by simp [h]), Statement.Hecke.arch_ne_zero n] using H a z c m

theorem values_mul : values (φ * ψ) = values φ * values ψ := funext fun _ => mul_pow ..

variable (F G) in
abbrev Pair := (G →ᵇ ℂ) × (Power F → ℂ)

def unramified : Submonoid (Pair F G) where
  carrier := {z | ∃ ψ, ψ.𝔪 = ⊤ ∧ W.Matches z.1 ψ ∧ z.2 = values ψ}
  one_mem' := ⟨1, rfl, ⟨isChar_one, .of_forall fun v => (Statement.Hecke.one_χ v.ne_bot).symm⟩, funext fun x => by simp [values, Statement.Hecke.one_χ x.1.ne_bot]⟩
  mul_mem' := fun ⟨ψ, t, m, e⟩ ⟨φ, t', m', e'⟩ => ⟨ψ * φ, by simp [t, t'], matches_mul m m', by simp [e, e', values_mul]⟩

theorem exists_peaks : ∃ T : Finset (Pair F G), (∀ z ∈ T, z ∈ unramified W) ∧ ∀ x, ∃ E ∈ span ℂ (T : Set (Pair F G)), (∀ g, 0 ≤ E.1 g) ∧
    ∀ y ∈ powers F (size x), E.2 y = if y = x then 1 else 0 := by
  obtain ⟨ψ, top, sep⟩ := exists_separate F
  have ex i : ∃ χ : G →ᵇ ℂ, W.Matches χ (ψ i) := by obtain ⟨χ, m⟩ := W.hecke (ψ i); obtain ⟨χ, rfl⟩ := exists_bounded m.1; exact ⟨χ, m⟩
  choose χ m using ex
  let z i : Pair F G := (χ i, values (ψ i))
  obtain ⟨T, one, mem, sub⟩ : ∃ T : Finset (Pair F G), 1 ∈ T ∧ (∀ i, z i ∈ T ∧ star (z i) ∈ T) ∧ (T : Set (Pair F G)) ⊆ unramified W := by
    refine ⟨insert 1 (univ.image z ∪ univ.image (star z)), mem_insert_self .., by simp, ?_⟩
    simp only [coe_insert, coe_union, coe_image, coe_univ, Set.image_univ, Set.insert_subset_iff, Set.union_subset_iff, Set.range_subset_iff]
    exact ⟨one_mem _, fun i => ⟨_, top i, m i, rfl⟩, fun i => ⟨(ψ i)⁻¹, top i, ⟨(m i).1.star, EventuallyEq.fun_comp (m i).2 conj⟩, funext fun x => star_pow ..⟩⟩
  let V := span ℂ (T : Set (Pair F G))
  refine ⟨(T * T) ^ Module.finrank ℚ F, fun z k => Submonoid.closure_le.2 (Submonoid.mul_subset sub sub)
    (Submonoid.closure_pow_le (n := Module.finrank ℚ F) (Submonoid.subset_closure (mod_cast k))), fun x => ?_⟩
  have ex y (k : y ∈ (powers F (size x)).erase x) : ∃ E ∈ V * V, (∀ g, 0 ≤ E.1 g) ∧ E.2 x = 1 ∧ E.2 y = 0 := by
    obtain ⟨i, ne⟩ : ∃ i, values (ψ i) x - values (ψ i) y ≠ 0 := not_forall.1 fun h => ne_of_mem_erase k (pow_injective (sep _ (pow_ne_zero _ x.1.ne_bot) _
      (pow_ne_zero _ y.1.ne_bot) (by simpa [size, eq_comm] using mem_of_mem_erase k) (by simpa [values, sub_eq_zero] using h))).symm
    let e := (values (ψ i) x - values (ψ i) y)⁻¹ • (z i - values (ψ i) y • 1)
    have e₁ : e.2 x = 1 := by simp [e, z, ne]
    have e₂ : e.2 y = 0 := by simp [e, z]
    refine ⟨e * star e, mul_mem_mul ?_ ?_, fun g => mul_star_self_nonneg (e.1 g), by simp [e₁, e₂]⟩
    · exact V.smul_mem _ (V.sub_mem (subset_span (mem i).1) (V.smul_mem _ (subset_span one)))
    · simp only [e, star_smul, star_sub, star_one]; exact V.smul_mem _ (V.sub_mem (subset_span (mem i).2) (V.smul_mem _ (subset_span one)))
  choose! E mem pos e₁ e₂ using ex
  have card : #(powers F (size x)) ≤ Module.finrank ℚ F := by
    rw [← card_image_of_injOn (f := Prod.fst) fun a h b k e => Prod.ext e (PNat.eq (Nat.pow_right_injective (one_lt_pnorm b.1) (by
      simpa only [size, e] using (mem_powers.1 h).trans (mem_powers.1 k).symm)))]
    exact card_over_le (Nat.minFac_prime ((isPrimePow_absNorm x.1).pow x.2.ne_zero).ne_one).one_lt
      (forall_mem_image.2 fun y k => (Nat.pow_minFac y.2.ne_zero).symm.trans (congrArg _ (mem_powers.1 k)))
  refine ⟨∏ y ∈ (powers F (size x)).erase x, E y, ?_, fun g => by simpa [Prod.fst_prod] using prod_nonneg fun y k => pos y k g, fun y k => ?_⟩
  · refine span_mono (coe_subset.2 (Finset.pow_subset_pow_right (by simpa using Finset.mul_mem_mul one one) ((card_erase_le (a := x)).trans card))) ?_
    rw [Finset.coe_pow, Finset.coe_mul, ← span_pow, ← span_mul_span]
    refine (V * V).pow_subset_pow ?_
    rw [← prod_const]; exact Set.finsetProd_mem_finsetProd _ _ _ mem
  rw [Prod.snd_prod, Finset.prod_apply]; split_ifs with e
  exacts [prod_eq_one (e ▸ e₁), prod_eq_zero (mem_erase.2 ⟨e, k⟩) (e₂ y (mem_erase.2 ⟨e, k⟩))]

def slice (n : ℕ) : Measure G := (vonMangoldt n).toNNReal • W.μ (Real.log n)

instance : IsFiniteMeasure (slice W n) := by
  have : IsFiniteMeasure (W.μ (Real.log n)) := ⟨(W.mass _).trans_lt (by simp)⟩
  unfold slice; infer_instance

theorem integral_slice (f : G → ℂ) : ∫ g, f g ∂slice W n = vonMangoldt n * W.terms f (Real.log n) := by
  simp [slice, LGroup.terms, NNReal.smul_def, ArithmeticFunction.vonMangoldt_nonneg]

variable [OpensMeasurableSpace G]

def agrees (n : ℕ) : Submodule ℂ (Pair F G) where
  carrier := {z | ∫ g, z.1 g ∂slice W n = powerSum z.2 n}
  zero_mem' := by simp [powerSum]
  add_mem' {a b} h k := (integral_add (a.1.integrable _) (b.1.integrable _)).trans (by rw [h, k]; simp [powerSum, mul_add, sum_add_distrib])
  smul_mem' c a h := (integral_const_mul c a.1).trans (by rw [h]; simp [powerSum, mul_sum, mul_left_comm])

theorem exists_measures : ∃ m : Power F → Measure G, (∀ n (f : G →ᵇ ℂ), ∫ g, f g ∂slice W n = powerSum (fun x => ∫ g, f g ∂m x) n) ∧
    (∀ χ ψ, W.Matches χ ψ → ψ.Primitive → ∀ x, ∫ g, χ g ∂m x = values ψ x) ∧
      ∀ d f, IsChar d f → ∀ᶠ v in cofinite, ∀ k, ∫ g, f g ∂m (v, k) = f (W.Fr v ^ (k : ℕ)) := by
  obtain ⟨T, sub, h⟩ := exists_peaks W
  choose E mem pos peak using h
  replace pos x g := Complex.eq_coe_norm_of_nonneg (pos x g)
  have log (x : Power F) : 0 < Real.log (pnorm x.1) := Real.log_pos (mod_cast one_lt_pnorm _)
  obtain ⟨m, int⟩ : ∃ m : Power F → Measure G, ∀ x (f : G → ℂ), Real.log (pnorm x.1) * ∫ g, f g ∂m x = ∫ g, (E x).1 g * f g ∂slice W (size x) := by
    refine ⟨fun x => (Real.log (pnorm x.1))⁻¹.toNNReal • (slice W (size x)).withDensity (‖(E x).1 ·‖₊), fun x f => ?_⟩
    rw [integral_smul_nnreal_measure, integral_withDensity_eq_integral_smul (E x).1.continuous.nnnorm.measurable]
    simp only [NNReal.smul_def, Complex.real_smul, coe_nnnorm, ← pos, Real.coe_toNNReal _ (inv_pos.2 (log x)).le, Complex.ofReal_inv]
    exact mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 (log x).ne') _
  have mean x (z : Pair F G) (h : ∀ t ∈ T, t * z ∈ agrees W (size x)) : ∫ g, z.1 g ∂m x = z.2 x := by
    refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (log x).ne') ((int x _).trans (.trans
      (span_le (p := (agrees W (size x)).comap (LinearMap.mulRight ℂ z)) |>.2 h (mem x)) ?_))
    rw [powerSum, sum_eq_single_of_mem x (by simp)] <;> simp +contextual [peak]
  have prim {χ : G →ᵇ ℂ} {ψ} (h : W.Matches χ ψ) (p : ψ.Primitive) (n) : ∀ t ∈ unramified W, t * (χ, values ψ) ∈ agrees W n := fun t ⟨φ, top, k, e⟩ =>
    (integral_slice W _).trans (((classical_terms (matches_mul k h) (primitive_mul top p)).1 n).trans (by rw [values_mul, ← e]; rfl))
  refine ⟨m, fun n f => ?_, fun χ ψ h p x => ?_, fun d f h => ?_⟩
  · let z := 1 - ∑ x ∈ powers F n, E x
    have a : z ∈ Algebra.adjoin ℂ (unramified W : Set (Pair F G)) := sub_mem (one_mem _) (sum_mem fun x _ => Algebra.span_le_adjoin ℂ _ (span_mono sub (mem x)))
    have b : z * z ∈ agrees W n := (span_le (s := (unramified W : Set (Pair F G)))).2 (fun t ⟨φ, top, k, e⟩ => by simpa [← e] using prim k (φ.primitive_of_top top) n 1 (one_mem _))
      (by rw [← (unramified W).closure_eq, ← Algebra.adjoin_eq_span]; exact Subalgebra.mul_mem _ a a)
    have ae := ae_zero (μ := slice W n) z.1 (.trans (by
      have c x g : conj ((E x).1 g) = (E x).1 g := by rw [pos, Complex.conj_ofReal]
      simp [z, Prod.fst_sum, c]) (b.trans (sum_eq_zero fun y k => by
        have : ∑ x ∈ powers F n, (E x).2 y = 1 := by rw [sum_congr rfl fun x h => peak x y (mem_powers.1 h ▸ k), sum_ite_eq_of_mem _ _ _ k]
        simp [z, Prod.snd_sum, this])))
    rw [powerSum, sum_congr rfl fun x k => (int x f).trans (by rw [mem_powers.1 k]), ← integral_finsetSum _ fun x _ => by exact ((E x).1 * f).integrable _]
    exact integral_congr_ae (ae.mono fun g e => by simp [z, Prod.fst_sum, sub_eq_zero] at e; simp [← sum_mul, ← e])
  · obtain ⟨χ, rfl⟩ := exists_bounded h.1
    exact mean x (χ, values ψ) fun t k => prim h p _ t (sub t k)
  obtain ⟨f, rfl⟩ := exists_bounded h
  let z : Pair F G := (f, fun x => f (W.Fr x.1 ^ (x.2 : ℕ)))
  suffices ∀ t ∈ T, ∀ᶠ v : Place F in cofinite, ∀ k, t * z ∈ agrees W (size (v, k)) from
    (T.eventually_all.2 this).mono fun v h k => mean (v, k) z fun t m => h t m k
  intro t k
  obtain ⟨φ, -, k, e⟩ := sub t k
  exact eventually_size (P := (t * z ∈ agrees W ·)) ((large (k.1.mul h) (g := (t * z).2) ((matches_values k).mono fun v h k => by simp [h, e, z])).mono
    fun p h hp j pos => (integral_slice W _).trans (h hp j pos))

theorem exists_means (h : IsChar d f) : ∃ b : Power F → ℂ, (∀ x, ‖b x‖ ≤ d) ∧ ∀ᶠ v in cofinite, (∀ k, b (v, k) = f (W.Fr v ^ (k : ℕ))) ∧
    ∀ χ ψ, W.Matches χ ψ → ψ.Primitive → ψ.𝔪 = v.asIdeal → ∀ n : ℕ, vonMangoldt n * W.terms (f * χ) (Real.log n) = powerSum (b * values ψ) n := by
  obtain ⟨m, sum, hecke, large⟩ := exists_measures W
  have prob x : IsProbabilityMeasure (m x) := by
    obtain ⟨φ, top, k, e⟩ := (unramified W).one_mem
    exact isProbabilityMeasure_iff_real.2 (by simpa [← e] using hecke _ _ k (φ.primitive_of_top top) x)
  refine ⟨fun x => ∫ g, f g ∂m x, fun x => by simpa using norm_integral_le_of_norm_le_const (μ := m x) (.of_forall h.norm_le), ?_⟩
  filter_upwards [large _ _ h, large _ _ (h.mul h.star)] with v e₁ e₂
  refine ⟨e₁, fun χ ψ k p mod n => ?_⟩
  obtain ⟨f, rfl⟩ := exists_bounded h
  obtain ⟨χ, rfl⟩ := exists_bounded k.1
  refine (integral_slice W _).symm.trans ((sum n (f * χ)).trans (congrArg (powerSum · n) (funext fun ⟨w, j⟩ => ?_)))
  obtain rfl | ne := eq_or_ne w v
  · exact (integral_mul_eq f (e₁ j) (e₂ j) χ).trans (by simp [e₁, hecke _ _ k p])
  have one := ψ.norm_eq _ w.ne_bot (by simpa [mod, isCoprime_place])
  simpa [mul_comm] using integral_mul_eq χ (hecke _ _ k p (w, j)) (by simp only [Complex.mul_conj']; simp [k.1.norm_eq, values, one]) f

end Automorphic.Local
