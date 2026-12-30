import Gln.Reciprocity.FontaineMazur.Automorphy.Defs
import Gln.Reciprocity.FontaineMazur.Automorphy.Kirillov.CharacterMeans

noncomputable section

open NumberField Filter Topology Real LocalHarmonicAnalysis.StrongMultiplicityOne₂
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct)

namespace FontaineMazurTheory.Automorphy.Kirillov

variable {K : Type} [Field K] [NumberField K] {M N : ℕ} {x : Adele K}

structure IsBounded (M : ℕ) (x : Adele K) : Prop where
  arch : ‖x.1‖ ≤ M
  finite : ∀ v : Place K, ‖(M : v.adicCompletion K)‖ * ‖at_ v x‖ ≤ 1

structure IsSmall (M : ℕ) (x : Adele K) : Prop where
  arch : M * ‖x.1‖ ≤ 1
  finite : ∀ v : Place K, ‖at_ v x‖ ≤ ‖(M : v.adicCompletion K)‖

theorem norm_nat_le (v : Place K) (M : ℕ) : ‖(M : v.adicCompletion K)‖ ≤ 1 :=
  IsUltrametricDist.norm_natCast_le_one _ M

theorem norm_nat_anti (v : Place K) (h : N ∣ M) : ‖(M : v.adicCompletion K)‖ ≤ ‖(N : v.adicCompletion K)‖ := by
  obtain ⟨c, rfl⟩ := h
  grw [Nat.cast_mul, norm_mul, norm_nat_le v c, mul_one]

theorem norm_nat_pos (v : Place K) (h : 0 < M) : 0 < ‖(M : v.adicCompletion K)‖ := by
  rw [norm_pos_iff, ← map_natCast (AdelicSymplecticBasics.toV v), map_ne_zero]; exact_mod_cast h.ne'

theorem IsBounded.mono (h : IsBounded N x) (dvd : N ∣ M) (pos : 0 < M) : IsBounded M x :=
  ⟨h.arch.trans (mod_cast Nat.le_of_dvd pos dvd), fun v => by grw [norm_nat_anti v dvd, h.finite]⟩

theorem IsSmall.mono (h : IsSmall M x) (dvd : N ∣ M) (pos : 0 < M) : IsSmall N x :=
  ⟨by grw [Nat.le_of_dvd pos dvd, h.arch], fun v => (h.finite v).trans (norm_nat_anti v dvd)⟩

@[fun_prop] theorem continuous_at (v : Place K) : Continuous (at_ v) :=
  (RestrictedProduct.continuous_eval v).comp continuous_snd

theorem isClosed_isSmall : IsClosed {x : Adele K | IsSmall M x} := by
  simp only [show ∀ x : Adele K, IsSmall M x ↔ _ ∧ _ from fun x => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩,
    Set.setOf_and, Set.setOf_forall]
  exact (isClosed_le (by fun_prop) continuous_const).inter
    (isClosed_iInter fun v => isClosed_le (continuous_at v).norm continuous_const)

private theorem norm_int_le (v : Place K) (a : 𝓞 K) : ‖AdelicSymplecticBasics.toV v (a : K)‖ ≤ 1 := FinitePlace.norm_le_one K v a

private def trace : ArchimedeanCompletionProduct K →L[ℝ] ℝ := (AddMonoidHom.mk' trI archimedeanTrace_add).toRealLinearMap <| by
  change Continuous trI; unfold trI; fun_prop

private theorem psi_of_integral (h : ∀ v, ‖at_ v x‖ ≤ 1) :
    psi K x = Complex.exp (Complex.I * (2 * π * trace x.1 : ℝ)) := by
  rw [psi, χK_ap, finiteAdeleCharacter_eq_of_norm_sub_le (q := 0) fun v => by rw [map_zero, zero_sub, norm_neg]; exact h v, neg_zero,
    AddChar.map_zero_eq_one, Circle.coe_one, mul_one, Circle.coe_exp, mul_comm]
  rfl

private theorem large (c : ℝ) : ∀ᶠ M : ℕ in divisible, c ≤ M :=
  divisible_le_atTop (tendsto_natCast_atTop_atTop.eventually_ge_atTop c)

variable (K) in
private theorem separate_arch : ∀ᶠ M : ℕ in divisible, ∃ u : Module.Free.ChooseBasisIndex ℤ (𝓞 K) → ArchimedeanCompletionProduct K,
    (∀ k, ‖u k‖ ≤ 1) ∧ ∀ x : Adele K, ‖x.1‖ ≤ M → 1 < M * ‖x.1‖ → ∃ k, 1 ≤ M ^ 4 * ‖psi K (x * (u k, 0)) - 1‖ := by
  let L : ArchimedeanCompletionProduct K →ₗ[ℝ] _ → ℝ := .pi fun k => trace.toLinearMap ∘ₗ .mulRight ℝ (RankinSelbergTheory.bR K k)
  obtain ⟨C, -, hC⟩ := L.exists_antilipschitzWith <| LinearMap.ker_eq_bot'.2 fun x hx => by
    have : trace.toLinearMap ∘ₗ .mulLeft ℝ x = 0 := (RankinSelbergTheory.bR K).ext fun k => congrFun hx k
    refine congrArg Prod.fst (standardAdeleCharacter_nondegenerate (x, 0) fun y => (psi_of_integral fun v => by simp [at_]).trans ?_)
    simp [mul_comm y.1, show trace (x * y.1) = 0 from congr($this y.1)]
  filter_upwards [large 1, large C, large (2 * ‖L.toContinuousLinearMap‖), eventually_all.2 fun k => large ‖RankinSelbergTheory.bR K k‖]
    with M h1 h2 h3 h4
  have pos : (0 : ℝ) < M := by linarith
  refine ⟨fun k => ((M : ℝ) ^ 2)⁻¹ • RankinSelbergTheory.bR K k, fun k => ?_, fun x up low => ?_⟩
  · rw [norm_smul, norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]; nlinarith [h4 k]
  obtain ⟨k, hk⟩ : ∃ k, ((M : ℝ) ^ 2)⁻¹ < |L x.1 k| := by
    by_contra! h
    refine low.not_ge ?_
    grw [hC.le_mul_norm (map_zero L), h2, (pi_norm_le_iff_of_nonneg (x := L x.1) (by positivity)).2 h]
    exact le_of_eq (by field_simp)
  have le : |L x.1 k| ≤ M / 2 * M :=
    (norm_le_pi_norm (L x.1) k).trans (L.toContinuousLinearMap.le_of_opNorm_le_of_le (by linarith) up)
  have eq : 2 * π * trace (x * (((M : ℝ) ^ 2)⁻¹ • RankinSelbergTheory.bR K k, 0)).1 / 2 = π / M ^ 2 * L x.1 k := by
    simp [L]; ring
  refine ⟨k, ?_⟩
  have abs : |π / M ^ 2 * L x.1 k| = π / M ^ 2 * |L x.1 k| := by rw [abs_mul, abs_of_pos (by positivity)]
  rw [psi_of_integral fun v => by simp [at_], Complex.norm_exp_I_mul_ofReal_sub_one, eq, norm_eq_abs, abs_mul, abs_two]
  have sin := mul_abs_le_abs_sin (x := π / M ^ 2 * L x.1 k) (by grw [abs, le]; exact le_of_eq (by field_simp))
  grw [← sin, abs, ← hk.le]
  field_simp; norm_num

variable (K) in
private theorem separate_finite : ∀ᶠ M : ℕ in divisible, ∃ u : Module.Free.ChooseBasisIndex ℤ (𝓞 K) → Adele K,
    (∀ k, (u k).1 = 0 ∧ IsBounded (M ^ 2) (u k)) ∧ ∀ (x : Adele K) v, IsBounded M x →
      ‖(M : v.adicCompletion K)‖ < ‖at_ v x‖ → ∃ k, 1 ≤ M ^ 4 * ‖psi K (x * u k) - 1‖ := by
  obtain ⟨D, D0, hD⟩ := LocalHarmonicAnalysis.WeilRepresentationPresentation.exists_den (F := K)
  have pos : 0 < Ideal.absNorm (.span {D}) := Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot])
  filter_upwards [eventually_dvd pos, divisible_le_atTop (eventually_gt_atTop 0)] with M dvd (M0 : 0 < M)
  obtain ⟨E, hE⟩ : D ∣ M := (Ideal.mem_span_singleton.1 (Ideal.absNorm_mem _)).trans (Nat.cast_dvd_cast dvd)
  obtain ⟨u, hu⟩ : ∃ u : 𝓞 K → Adele K, ∀ a, (u a).1 = 0 ∧ ∀ v, at_ v (u a) = AdelicSymplecticBasics.toV v (a : K) / M ^ 2 :=
    ⟨fun a => (0, algebraMap K _ (a / M ^ 2)), fun a => ⟨rfl, fun v => (AutomorphicRepresentationsGL.ev_alg v _).trans (by simp)⟩⟩
  have nz (v : Place K) := norm_nat_pos v M0
  have bdd (a) : IsBounded (M ^ 2) (u a) := ⟨by simp [(hu a).1], fun v => by
    rw [(hu a).2, norm_div, Nat.cast_pow, mul_div_cancel₀ _ (by rw [norm_pow]; exact (pow_pos (nz v) 2).ne')]
    exact norm_int_le v a⟩
  refine ⟨fun k => u (RingOfIntegers.basis K k), fun k => ⟨(hu _).1, bdd _⟩, fun x v hx lt => ?_⟩
  suffices ∃ k, psi K (x * u (RingOfIntegers.basis K k)) ≠ 1 from this.imp fun k hk => by
    rw [← Nat.cast_pow]
    refine one_le_mul_norm_sub_one (pow_pos M0 4) ?_ hk
    rw [← AddChar.map_nsmul_eq_pow, psi_of_integral fun w => ?_]
    · simp [(hu _).1]
    refine le_of_eq_of_le ?_ (mul_le_one₀ (mul_le_one₀ (hx.finite w) (norm_nonneg _) (norm_nat_le w M)) (by positivity)
      ((bdd (RingOfIntegers.basis K k)).finite w))
    simp; ring
  by_contra! h
  obtain ⟨q, hq⟩ := ex_f (x * u 1).2
  replace hq (w) : ‖AdelicSymplecticBasics.toV w q - at_ w x / M ^ 2‖ ≤ 1 := by
    have : ‖AdelicSymplecticBasics.toV w q - at_ w (x * u 1)‖ ≤ 1 := hq w
    simpa [(hu 1).2, div_eq_mul_inv] using this
  have val (a : 𝓞 K) : psi K (x * u a) = LocalHarmonicAnalysis.WeilRepresentationPresentation.eT (-q * a) := by
    rw [psi, χK_ap, finiteAdeleCharacter_eq_of_norm_sub_le (q := q * a) fun w => ?_]
    · simp [(hu a).1, trI]
    change ‖_ - at_ w (x * u a)‖ ≤ 1
    refine le_of_eq_of_le ?_ (mul_le_one₀ (hq w) (norm_nonneg _) (norm_int_le w a))
    rw [← norm_mul, map_mul, map_mul, (hu a).2]; congr 1; ring
  obtain ⟨b, hb⟩ := hD (-q) fun a => by
    refine Submodule.span_induction (p := fun (a : 𝓞 K) _ => LocalHarmonicAnalysis.WeilRepresentationPresentation.eT (-q * a) = 1) ?_ (by simp)
      (fun a b _ _ ha hb => ?_) (fun m a _ ha => ?_) ((RingOfIntegers.basis K).mem_span a)
    · rintro _ ⟨k, rfl⟩; exact Circle.coe_eq_one.1 ((val _).symm.trans (h k))
    · push_cast; rw [mul_add, AddChar.map_add_eq_mul, ha, hb, mul_one]
    · rw [RingOfIntegers.coe_eq_algebraMap, map_zsmul, mul_smul_comm, AddChar.map_zsmul_eq_zpow, ha, one_zpow]
  have h1 : ‖M * AdelicSymplecticBasics.toV v q‖ ≤ 1 := by
    have e : ((-(b * E) : 𝓞 K) : K) = M * q := by
      have : (M : K) = D * E := mod_cast congrArg (algebraMap (𝓞 K) K) hE
      simp [this, hb, mul_right_comm]
    simpa only [e, map_mul (AdelicSymplecticBasics.toV v), map_natCast] using norm_int_le v (-(b * E))
  have h2 : ‖-(M * (AdelicSymplecticBasics.toV v q - at_ v x / M ^ 2))‖ ≤ 1 := by grw [norm_neg, norm_mul, hq, norm_nat_le, mul_one]
  refine lt.not_ge ((div_le_one (nz v)).1 (le_of_eq_of_le ?_ ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2))))
  have := norm_pos_iff.1 (nz v)
  rw [← norm_div]; congr 1; field_simp; ring

variable (K) in
theorem eventually_exists_peak (n : ℕ) : ∀ᶠ M : ℕ in divisible, ∃ φ : (Fin n → Adele K) → ℝ,
    IsCharacterMean (psi K) {u | ∀ b, IsBounded (M ^ 10) (u b)} (fun x => φ x) ∧ (∀ x, φ x ∈ Set.Icc 0 1) ∧
    (∀ x b, IsBounded M (x b) → ¬IsSmall M (x b) → φ x ≤ exp (-M)) ∧
    ∀ x, (∀ b, IsSmall (M ^ 11) (x b)) → 1 / 2 ≤ φ x := by
  let I := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  filter_upwards [separate_arch K, separate_finite K, large 1, large (Fintype.card (Fin n × (I ⊕ I)) * 4),
    large (4 * π * ‖trace (K := K)‖ * n)] with M ⟨u₁, b₁, s₁⟩ ⟨u₂, b₂, s₂⟩ h1 h2 h3
  have pos : (0 : ℝ) < M := by linarith
  let P (r : ℕ) (u : Adele K) := ‖u.1‖ ≤ r ∧ ∀ v : Place K, ‖((M ^ 2 : ℕ) : v.adicCompletion K)‖ * ‖at_ v u‖ ≤ 1
  let u : I ⊕ I → Adele K := Sum.elim (fun k => (u₁ k, 0)) u₂
  have hu : ∀ k, P 1 (u k) := Sum.forall.2 ⟨fun k => by simpa [P, u, at_] using b₁ k,
    fun k => ⟨by simp [u, (b₂ k).1], (b₂ k).2.finite⟩⟩
  have zero (r) : P r 0 := by simp [P]
  have single (b k c) : P 1 ((Pi.single b (u k) : Fin n → Adele K) c) := by
    rw [Pi.single_apply]; split_ifs; exacts [hu k, zero 1]
  obtain ⟨φ, wave, bound, le⟩ := exists_characterMean_le_exp (ψ := psi K) χK_nrm (fun r => {u : Fin n → Adele K | ∀ b, P r (u b)})
    (fun r _ => zero r) (fun r x hx y hy b => ⟨(norm_add_le_of_le (hx b).1 (hy b).1).trans (by simp [add_comm]), fun v => by
      grw [Pi.add_apply, map_add, IsUltrametricDist.norm_add_le_max, mul_max_of_nonneg _ _ (norm_nonneg _)]
      exact max_le ((hx b).2 v) ((hy b).2 v)⟩)
    (fun k : Fin n × (I ⊕ I) => Pi.single k.1 (u k.2))
    (fun k => ⟨single _ _, fun c => by simpa [P] using single k.1 k.2 c⟩) (4 * M ^ 9)
  replace wave := wave.mono (S' := {u | ∀ b, IsBounded (M ^ 10) (u b)}) fun x hx b =>
    ⟨(hx b).1.trans (by push_cast; grw [← mul_assoc, h2]; linarith), fun v => by
      grw [norm_nat_anti v (pow_dvd_pow M (by norm_num : 2 ≤ 10)), (hx b).2]⟩
  refine ⟨φ, wave, bound, fun x b hx far => ?_, fun x hx => ?_⟩
  · obtain ⟨k, hk⟩ : ∃ k, 1 ≤ M ^ 4 * ‖psi K (x b * u k) - 1‖ := by
      by_contra h
      exact far ⟨not_lt.1 fun lt => h (Sum.exists.2 (.inl (s₁ _ hx.arch lt))),
        fun v => not_lt.1 fun lt => h (Sum.exists.2 (.inr (s₂ _ v hx lt)))⟩
    refine (le x (b, k)).trans (exp_le_exp.2 (neg_le_neg ?_))
    rw [dotProduct_single]; push_cast
    linarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hk) pos.le]
  have := wave.norm_sub_le (x := x) (c := 1) (δ := 1 / 2) fun y hy => by
    have term (b) : ‖(x b * y b).1‖ ≤ 1 / M := by
      grw [Prod.fst_mul, norm_mul_le, (hy b).arch, le_div_iff₀ pos, ← (hx b).arch]; push_cast; linarith
    rw [psi_of_integral fun v => ?_]
    · grw [norm_exp_I_mul_ofReal_sub_one_le, norm_mul, (trace (K := K)).le_opNorm, dotProduct, Prod.fst_sum,
        norm_sum_le_of_le _ fun b _ => term b, norm_of_nonneg (by positivity : 0 ≤ 2 * π), Fin.sum_const, nsmul_eq_mul]
      field_simp; linarith
    rw [dotProduct, map_sum]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun b _ => by
      grw [map_mul, norm_mul, (hx b).finite, norm_nat_anti v (pow_dvd_pow M (by norm_num : 10 ≤ 11)), (hy b).finite]
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real] at this
  linarith [(abs_le.1 this).1]

end FontaineMazurTheory.Automorphy.Kirillov
