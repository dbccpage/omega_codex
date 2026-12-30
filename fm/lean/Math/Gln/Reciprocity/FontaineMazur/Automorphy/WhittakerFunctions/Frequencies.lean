import Gln.Reciprocity.FontaineMazur.Automorphy.WhittakerFunctions.Heights

noncomputable section

open NumberField
open LocalHarmonicAnalysis.FlathNumberField (φK)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (trI)

namespace FontaineMazurTheory.Automorphy.Forms

variable {K : Type} [Field K] [NumberField K] {κ : Type} {L m : ℕ} {c : (κ → K) → ℂ}

structure Decays (L m : ℕ) (c : (κ → K) → ℂ) : Prop where
  pos : 0 < L
  le_one : ∀ ξ, ‖c ξ‖ ≤ 1
  le : ∀ ξ k (x : Adele K), (∀ v, ‖at_ v x‖ ≤ ‖(L : v.adicCompletion K)‖) → L * ‖x.1‖ ≤ 1 →
    ‖psi K (φK K (ξ k) * x) - 1‖ ^ m * ‖c ξ‖ ≤ (L * ‖x.1‖) ^ m

variable (K) in
private def frequency (L : ℕ) (z : κ × Module.Free.ChooseBasisIndex ℤ (𝓞 K) → ℤ) (k : κ) : K :=
  (L : K)⁻¹ * ∑ b, z (k, b) * (integralBasis K).traceDual b

private theorem frequency_eq_iff (hL : 0 < L) {z} {ξ : κ → K} :
    frequency K L z = ξ ↔ ∀ k b, Algebra.trace ℚ K (ξ k * (L * integralBasis K b)) = z (k, b) := by
  rw [funext_iff]
  refine forall_congr' fun k => ?_
  have : ∑ b, z (k, b) * (integralBasis K).traceDual b = ∑ b, (z (k, b) : ℚ) • (integralBasis K).traceDual b := by
    simp [Rat.smul_def]
  rw [frequency, inv_mul_eq_iff_eq_mul₀ (mod_cast hL.ne'), this, eq_comm, (integralBasis K).traceDual.ext_elem_iff]
  refine forall_congr' fun b => ?_
  rw [Module.Basis.repr_sum_self, Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply, mul_assoc, mul_left_comm]

private theorem psi_arch (ξ q : K) (t : ℝ) :
    psi K (φK K ξ * (t • (φK K q).1, 0)) = Circle.exp (2 * Real.pi * (t * Algebra.trace ℚ K (ξ * q))) := by
  have lin (x : LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct K) : trI (t • x) = t * trI x := by simp [trI, Finset.mul_sum, mul_add, mul_left_comm]
  rw [psi, LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_ap, ← LocalHarmonicAnalysis.StrongMultiplicityOne₂.archimedeanTrace_rational, ← lin, map_mul (φK K)]
  simp only [Prod.fst_mul, Prod.snd_mul, mul_smul_comm, mul_zero, AddChar.map_zero_eq_one, Circle.coe_one, mul_one]

private theorem Decays.support (h : Decays L (m + 1) c) {ξ} (ne : c ξ ≠ 0) : ξ ∈ Set.range (frequency K L) := by
  suffices ∀ k b, ∃ z : ℤ, Algebra.trace ℚ K (ξ k * (L * integralBasis K b)) = z by
    choose z hz using this
    exact ⟨fun p => z p.1 p.2, (frequency_eq_iff h.pos).2 hz⟩
  intro k b
  set q := L * integralBasis K b with hq
  have h1 := h.le ξ k (0, (φK K q).2) (fun v => by
    change ‖at_ v (φK K q)‖ ≤ _
    simp only [hq, map_mul, map_natCast, norm_mul, integralBasis_apply]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_at_integer_le v _)) (by simp)
  have h2 : psi K (φK K (ξ k) * (0, (φK K q).2)) = 1 := by
    by_contra k
    simpa using (mul_pos (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 k)) _) (norm_pos_iff.2 ne)).trans_le h1
  have h3 : psi K (φK K (ξ k) * (((1 : ℝ) • (φK K q).1, 0) + (0, (φK K q).2))) = 1 := by
    simpa using LocalHarmonicAnalysis.StrongMultiplicityOne₂.psK.rat (ξ k * q)
  rw [mul_add, AddChar.map_add_eq_mul, h2, mul_one, psi_arch, Circle.coe_eq_one, Circle.exp_eq_one] at h3
  refine h3.imp fun z hz => Rat.cast_injective (α := ℝ) (mul_left_cancel₀ Real.two_pi_pos.ne' ?_)
  push_cast; linarith

private theorem Decays.bound [Fintype κ] (h : Decays L m c) {A : ℝ} (A0 : 0 < A)
    (hA : ∀ b, ‖(φK K (integralBasis K b)).1‖ ≤ A) (z) : ‖z‖ ^ m * ‖c (frequency K L z)‖ ≤ (A * L ^ 2) ^ m := by
  rcases le_or_gt ‖z‖ (A * L ^ 2) with le | lt
  · grw [le, h.le_one, mul_one]
  have pos : 0 < ‖z‖ := lt.trans_le' (by positivity)
  obtain ⟨⟨k, b⟩, big⟩ := not_forall.1 (mt (pi_norm_lt_iff pos).2 (lt_irrefl _))
  have eq : |(z (k, b) : ℝ)| = ‖z‖ := le_antisymm (norm_le_pi_norm z (k, b)) (not_lt.1 big)
  have ne : (z (k, b) : ℝ) ≠ 0 := abs_pos.1 (eq ▸ pos)
  have size : L * ‖(2 * z (k, b) : ℝ)⁻¹ • (φK K (L * integralBasis K b)).1‖ ≤ A * L ^ 2 / ‖z‖ := by
    grw [norm_smul, Real.norm_eq_abs, abs_inv, abs_mul, eq, ← nsmul_eq_mul L (integralBasis K b), map_nsmul,
      Prod.smul_fst, norm_nsmul_le, hA, ← one_le_two.trans (le_abs_self (2 : ℝ))]
    exact le_of_eq (by ring)
  have h1 := h.le (frequency K L z) k (_, 0) (fun v => by simp [at_]) (size.trans ((div_le_one pos).2 lt.le))
  rw [psi_arch, (frequency_eq_iff h.pos).1 rfl,
    show 2 * Real.pi * ((2 * z (k, b) : ℝ)⁻¹ * ((z (k, b) : ℚ) : ℝ)) = Real.pi by push_cast; field_simp,
    Circle.coe_exp, Complex.exp_pi_mul_I] at h1
  rw [← le_div_iff₀' (by positivity), ← div_pow]
  exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num))).trans
    (h1.trans (pow_le_pow_left₀ (by positivity) size m))

private theorem exists_summable (κ : Type) [Fintype κ] : ∃ d : ℕ, Summable fun z : κ → ℤ => ‖z‖⁻¹ ^ d := by
  let Λ := Submodule.span ℤ (Set.range (Pi.basisFun ℝ κ))
  let j (z : κ → ℤ) : Λ := ⟨fun k => z k, ((Pi.basisFun ℝ κ).mem_span_iff_repr_mem ℤ _).2 (by simp)⟩
  exact ⟨_, (ZLattice.summable_norm_pow_inv Λ _ (Nat.lt_succ_self _)).comp_injective (i := j)
    fun a b e => funext fun k => Int.cast_injective (congrFun (congrArg Subtype.val e) k)⟩

variable (K κ) in
theorem exists_large_coefficient [Fintype κ] : ∃ m, ∀ {ι : Type} {N L : ι → ℕ} {M : ι → ℝ} {c : ι → (κ → K) → ℂ},
    (IsPoly N fun i => L i) → IsPoly N M → (∀ i, Decays (L i) m (c i)) → (∀ i, c i 0 = 0) →
    (∀ i, Summable (c i) → 1 ≤ M i * ‖∑' ξ, c i ξ‖) →
    ∃ (ξ : ι → κ → K) (R : ι → ℝ), (∀ k, (ξ · k) ∈ small K N) ∧ IsPoly N R ∧ ∀ i, 1 ≤ R i * ‖c i (ξ i)‖ := by
  obtain ⟨d, S, hS⟩ := exists_summable (κ × Module.Free.ChooseBasisIndex ℤ (𝓞 K))
  have S0 : 0 ≤ S := hS.nonneg fun _ => by positivity
  obtain ⟨A, A0, hA⟩ := ((Filter.eventually_gt_atTop 0).and (Filter.eventually_all.2 fun b =>
    Filter.eventually_ge_atTop ‖(φK K (integralBasis K b)).1‖)).exists
  refine ⟨d + 1, fun {ι N L M c} pL pM dec zero large => ?_⟩
  have key (i) : ∃ z, 1 ≤ (S + 1) * M i * ‖z‖ ^ d * ‖c i (frequency K (L i) z)‖ ∧
      ‖z‖ ≤ (S + 1) * M i * (A * L i ^ 2) ^ (d + 1) := by
    have inj : Function.Injective (frequency K (κ := κ) (L i)) := fun z z' e => funext fun p =>
      Int.cast_injective (((frequency_eq_iff (dec i).pos).1 e p.1 p.2).symm.trans
        ((frequency_eq_iff (dec i).pos).1 rfl p.1 p.2))
    have major {T : ℝ} (T0 : 0 ≤ T) (h : ∀ z, 1 ≤ ‖z‖ → ‖z‖ ^ d * ‖c i (frequency K (L i) z)‖ ≤ T) (z) :
        ‖c i (frequency K (L i) z)‖ ≤ ‖z‖⁻¹ ^ d * T := by
      rcases eq_or_ne z 0 with rfl | ne
      · rw [show frequency K (L i) 0 = 0 by ext; simp [frequency], zero, norm_zero]; positivity
      obtain ⟨p, hp⟩ := Function.ne_iff.1 ne
      rw [inv_pow, le_inv_mul_iff₀ (by positivity)]
      exact h z (le_trans (by rw [Int.norm_eq_abs]; exact mod_cast Int.one_le_abs hp) (norm_le_pi_norm z p))
    have big := large i <| (inj.summable_iff fun ξ h => not_not.1 (mt (dec i).support h)).1 <|
      (hS.summable.mul_right _).of_norm_bounded <| major (T := (A * L i ^ 2) ^ (d + 1)) (by positivity) fun z hz =>
        le_trans (by gcongr; omega) ((dec i).bound A0 hA z)
    have M0 : 0 < M i := pos_of_mul_pos_left (one_pos.trans_le big) (norm_nonneg _)
    obtain ⟨z, hz⟩ : ∃ z, 1 ≤ (S + 1) * M i * ‖z‖ ^ d * ‖c i (frequency K (L i) z)‖ := by
      by_contra! h
      have le := tsum_of_norm_bounded (hS.mul_right _) <| major (T := 1 / ((S + 1) * M i)) (by positivity)
        fun z _ => by rw [le_div_iff₀ (by positivity)]; linarith [h z]
      rw [inj.tsum_eq fun _ => (dec i).support, mul_one_div, le_div_iff₀ (by positivity)] at le
      nlinarith
    refine ⟨z, hz, ?_⟩
    grw [← (dec i).bound A0 hA z, pow_succ]
    nlinarith [norm_nonneg z]
  choose z hz le using key
  have pz := ((IsPoly.const (S + 1)).mul pM).mul (((IsPoly.const A).mul (pL.pow 2)).pow (d + 1))
  refine ⟨fun i => frequency K (L i) (z i), _, fun k => ?_,
    ((IsPoly.const _).mul pM).mul ((pz.of_le fun i => (abs_norm _).trans_le (le i)).pow d), hz⟩
  convert mul_mem (inv_mem_small (intCast_mem_small (K := K) (z := fun i => L i) pL))
    (sum_mem (t := .univ) fun b _ => mul_mem (intCast_mem_small (z := fun i => z i (k, b))
      (pz.of_le fun i => (norm_le_pi_norm (z i) (k, b)).trans (le i))) (const_mem_small ((integralBasis K).traceDual b)))
  simp [frequency]

end FontaineMazurTheory.Automorphy.Forms
