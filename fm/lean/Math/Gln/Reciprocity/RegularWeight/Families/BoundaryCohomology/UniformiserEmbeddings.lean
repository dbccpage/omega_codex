import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCuspForms.Statements
import Gln.ForMathlib.Compatibility.MemLp
section

open LocalLiftingRing (Cf OE)
open AutomorphyLiftingStatement (Ql Ol)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation
namespace EntrySumsAndNorms
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem partialSum_add_mul {m : ℕ} (f g : Fin m → ℤ) (c : ℤ) (i : ℕ) :
    PeriodModule.partialWeightSum (fun j => f j + c * g j) i = PeriodModule.partialWeightSum f i + c * PeriodModule.partialWeightSum g i := by
  unfold PeriodModule.partialWeightSum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

theorem partialSum_succ_sub {m : ℕ} (g : Fin m → ℤ) (a : Fin m) : PeriodModule.partialWeightSum g (a.val + 1) - PeriodModule.partialWeightSum g a.val = g a := by
  unfold PeriodModule.partialWeightSum
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single a]
  · simp
  · intro j _ hj
    have : j.val ≠ a.val := fun h => hj (Fin.ext h)
    split_ifs <;> first | (exfalso; omega) | ring
  · simp

theorem norm_le_of_mem (y : OE E) : ‖(y : Ql l)‖ ≤ 1 := by
  have h : (y : Ql l) ∈ (Ol l) := (Subring.mem_inf.mp y.2).2
  have h' : Valued.v (y : Ql l) ≤ 1 := h
  rw [PadicAlgCl.valuation_def] at h'
  rw [← coe_nnnorm]; exact_mod_cast h'

theorem isUnit_of_norm (y : OE E) (hy : ‖(y : Ql l)‖ = 1) : IsUnit y := by
  have h0 : (y : Ql l) ≠ 0 := by
    intro h; rw [h, norm_zero] at hy; exact zero_ne_one hy
  have hE : (y : Ql l) ∈ E.toSubring := (Subring.mem_inf.mp y.2).1
  have hEi : (y : Ql l)⁻¹ ∈ E.toSubring := E.inv_mem hE
  have hOi : (y : Ql l)⁻¹ ∈ (Ol l).toSubring := by
    show (y : Ql l)⁻¹ ∈ Ol l
    show Valued.v (y : Ql l)⁻¹ ≤ 1
    rw [PadicAlgCl.valuation_def, ← NNReal.coe_le_coe, coe_nnnorm, norm_inv, hy]; simp
  let z : OE E := ⟨(y : Ql l)⁻¹, Subring.mem_inf.mpr ⟨hEi, hOi⟩⟩
  have h1 : y * z = 1 := Subtype.ext (by show (y : Ql l) * (y : Ql l)⁻¹ = 1; exact mul_inv_cancel₀ h0)
  exact ⟨⟨y, z, h1, by rw [mul_comm]; exact h1⟩, rfl⟩

theorem embedding_uniformiser_ne_zero (Lc : Classicality.LocalDataAtPrime l (OE E) E) (e : Lc.Emb) : Classicality.piE Lc e ≠ 0 := by
  unfold Classicality.piE
  have h0 : Lc.τ e (Lc.ϖ (Lc.pl e) : Lc.K (Lc.pl e)) ≠ 0 := (map_ne_zero (Lc.τ e)).mpr (Units.ne_zero _)
  intro h; apply h0; exact_mod_cast h

theorem norm_embedding_uniformiser_lt_one (Lc : Classicality.LocalDataAtPrime l (OE E) E) (e : Lc.Emb) : ‖Classicality.piE Lc e‖ < 1 := by
  obtain ⟨y, hy⟩ := Lc.τint e _ (Lc.mem _).1
  have hnu := Lc.τϖ e y hy
  have h1 : Classicality.piE Lc e = (y : Ql l) := by unfold Classicality.piE; rw [← hy]; rfl
  rw [h1]
  exact lt_of_le_of_ne (norm_le_of_mem y) (fun h => hnu (isUnit_of_norm y h))

theorem ex_emb (Lc : Classicality.LocalDataAtPrime l (OE E) E) (v : Lc.V) : ∃ e, Lc.pl e = v := by
  by_contra hno
  push Not at hno
  have hf : Finset.univ.filter (Lc.pl · = v) = ∅ := by ext e; simp [hno e]
  have h := Lc.nrm v (fun w => algebraMap ℚ_[l] (Lc.K w) (l : ℚ_[l]))
  rw [hf, Finset.prod_empty] at h
  haveI : Module.Free ℚ_[l] (Lc.K v) := Module.Free.of_basis (Lc.bs v)
  haveI : Module.Finite ℚ_[l] (Lc.K v) := Module.Finite.of_basis (Lc.bs v)
  rw [Algebra.norm_algebraMap] at h
  have h2 : (l : ℚ_[l]) ^ Module.finrank ℚ_[l] (Lc.K v) = 1 :=
    (algebraMap ℚ_[l] E).injective (by rw [h, map_one])
  have hpos : 0 < Module.finrank ℚ_[l] (Lc.K v) := Module.finrank_pos
  have h3 : ((l ^ Module.finrank ℚ_[l] (Lc.K v) : ℕ) : ℚ_[l]) = ((1 : ℕ) : ℚ_[l]) := by push_cast; exact h2
  have h4 := Nat.cast_injective h3
  rw [Nat.pow_eq_one] at h4
  have := (Fact.out : l.Prime).one_lt
  omega

end EntrySumsAndNorms
end FramedDeformation
end
end
section

open LocalLiftingRing (Cf OE)
open AutomorphyLiftingStatement (Ql Ol)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation
namespace UniformiserNormProduct
variable {l : ℕ} [Fact l.Prime] {E : Cf l} (Lc : Classicality.LocalDataAtPrime l (OE E) E) (v₀ : Lc.V)

def embeddingsOverPlace : Finset Lc.Emb := Finset.univ.filter (Lc.pl · = v₀)
def uniformizerNormProd : ℝ := ∏ e ∈ embeddingsOverPlace Lc v₀, ‖Classicality.piE Lc e‖

theorem uniformizerNormProd_pos : 0 < uniformizerNormProd Lc v₀ :=
  Finset.prod_pos fun e _ => norm_pos_iff.mpr (EntrySumsAndNorms.embedding_uniformiser_ne_zero Lc e)

theorem uniformizerNormProd_lt : uniformizerNormProd Lc v₀ < 1 := by
  obtain ⟨e₀, he₀⟩ := EntrySumsAndNorms.ex_emb Lc v₀
  have hm : e₀ ∈ embeddingsOverPlace Lc v₀ := by simp [embeddingsOverPlace, he₀]
  unfold uniformizerNormProd
  rw [← Finset.mul_prod_erase _ _ hm]
  have h1 : ∏ x ∈ (embeddingsOverPlace Lc v₀).erase e₀, ‖Classicality.piE Lc x‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun x _ => (EntrySumsAndNorms.norm_embedding_uniformiser_lt_one Lc x).le)
  calc ‖Classicality.piE Lc e₀‖ * ∏ x ∈ (embeddingsOverPlace Lc v₀).erase e₀, ‖Classicality.piE Lc x‖ ≤ ‖Classicality.piE Lc e₀‖ * 1 :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact EntrySumsAndNorms.norm_embedding_uniformiser_lt_one Lc e₀

def constantNormFactor (q : ℕ) {m : ℕ} (wb : Lc.Emb → Fin m → ℤ) (Y0 : ℕ → Ql l) (i : ℕ) : ℝ :=
  ‖(q : Ql l)‖ ^ (i * (i - 1) / 2) * ‖Y0 i‖ * ∏ e ∈ embeddingsOverPlace Lc v₀, ‖Classicality.piE Lc e‖ ^ PeriodModule.partialWeightSum (wb e) i

theorem constantNormFactor_ne_zero (q : ℕ) (hq : q ≠ 0) {m : ℕ} (wb : Lc.Emb → Fin m → ℤ) (Y0 : ℕ → Ql l) (i : ℕ) (hY : Y0 i ≠ 0) :
    constantNormFactor Lc v₀ q wb Y0 i ≠ 0 := by
  unfold constantNormFactor
  have hq' : (q : Ql l) ≠ 0 := Nat.cast_ne_zero.mpr hq
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr hq')) (norm_ne_zero_iff.mpr hY)) ?_
  exact Finset.prod_ne_zero_iff.mpr fun e _ => zpow_ne_zero _ (norm_ne_zero_iff.mpr (EntrySumsAndNorms.embedding_uniformiser_ne_zero Lc e))

theorem normalisedProduct_ne_zero (q : ℕ) (hq : q ≠ 0) {m : ℕ} (μ : Lc.Emb → Fin m → ℤ) (Y : ℕ → Ql l) (i : ℕ) (hY : Y i ≠ 0) :
    Classicality.normalisedUpEigenvalue v₀ q μ Y i ≠ 0 := by
  unfold Classicality.normalisedUpEigenvalue
  have hq' : (q : Ql l) ≠ 0 := Nat.cast_ne_zero.mpr hq
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq') hY) ?_
  exact Finset.prod_ne_zero_iff.mpr fun e _ => zpow_ne_zero _ (EntrySumsAndNorms.embedding_uniformiser_ne_zero Lc e)

theorem norm_prdA_eq_cstC_mul_pow (q : ℕ) {m : ℕ} (wb μ : Lc.Emb → Fin m → ℤ) (c : ℤ) (s : Fin m → ℤ)
    (hμ : ∀ e, Lc.pl e = v₀ → μ e = fun j => wb e j + c * s j) (Y Y0 : ℕ → Ql l) (i : ℕ) (hY : ‖Y i‖ = ‖Y0 i‖) :
    ‖Classicality.normalisedUpEigenvalue v₀ q μ Y i‖ = constantNormFactor Lc v₀ q wb Y0 i * uniformizerNormProd Lc v₀ ^ (c * PeriodModule.partialWeightSum s i) := by
  unfold Classicality.normalisedUpEigenvalue constantNormFactor uniformizerNormProd
  have h1 : ∀ e ∈ embeddingsOverPlace Lc v₀, ‖Classicality.piE Lc e ^ PeriodModule.partialWeightSum (μ e) i‖ =
      ‖Classicality.piE Lc e‖ ^ PeriodModule.partialWeightSum (wb e) i * ‖Classicality.piE Lc e‖ ^ (c * PeriodModule.partialWeightSum s i) := by
    intro e he
    have he' : Lc.pl e = v₀ := (Finset.mem_filter.mp he).2
    rw [norm_zpow, hμ e he', EntrySumsAndNorms.partialSum_add_mul, zpow_add₀ (norm_ne_zero_iff.mpr (EntrySumsAndNorms.embedding_uniformiser_ne_zero Lc e))]
  rw [norm_mul, norm_mul, norm_pow, hY, norm_prod]
  unfold embeddingsOverPlace at h1 ⊢
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_zpow]
  ring

end UniformiserNormProduct
end FramedDeformation
end
end
section

open LocalLiftingRing (Cf OE)
open AutomorphyLiftingStatement (Ql Ol)
open FramedDeformation.UniformiserNormProduct
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation
namespace UniformiserNormCoincidence
variable {l : ℕ} [Fact l.Prime] {E : Cf l} (Lc : Classicality.LocalDataAtPrime l (OE E) E) (v₀ : Lc.V)

def coincidenceValue (q : ℕ) {m : ℕ} (wb : Lc.Emb → Fin m → ℤ) (Y0 : ℕ → Ql l) (a b : ℕ) : ℝ :=
  ‖(q : Ql l)‖ * constantNormFactor Lc v₀ q wb Y0 (b + 1) * constantNormFactor Lc v₀ q wb Y0 a / (constantNormFactor Lc v₀ q wb Y0 (a + 1) * constantNormFactor Lc v₀ q wb Y0 b)

theorem uniformizerNormProd_pow_eq_of_coincidence (q : ℕ) (hq : q ≠ 0) {m : ℕ} (wb μ : Lc.Emb → Fin m → ℤ) (c : ℤ) (s : Fin m → ℤ)
    (hμ : ∀ e, Lc.pl e = v₀ → μ e = fun j => wb e j + c * s j) (Y Y0 : ℕ → Ql l)
    (hY0 : ∀ i ≤ m, Y0 i ≠ 0) (hY : ∀ i ≤ m, ‖Y i‖ = ‖Y0 i‖) (a b : Fin m)
    (heq : Classicality.normalisedUpEigenvalue v₀ q μ Y (a.val + 1) / Classicality.normalisedUpEigenvalue v₀ q μ Y a.val =
      (q : Ql l) * (Classicality.normalisedUpEigenvalue v₀ q μ Y (b.val + 1) / Classicality.normalisedUpEigenvalue v₀ q μ Y b.val)) :
    uniformizerNormProd Lc v₀ ^ (c * (s a - s b)) = coincidenceValue Lc v₀ q wb Y0 a.val b.val := by
  have hYn : ∀ i ≤ m, Y i ≠ 0 := fun i hi h => hY0 i hi (norm_eq_zero.mp (by rw [← hY i hi, h, norm_zero]))
  have hu : ∀ i ≤ m, Classicality.normalisedUpEigenvalue v₀ q μ Y i ≠ 0 := fun i hi => normalisedProduct_ne_zero Lc v₀ q hq μ Y i (hYn i hi)
  have ha := a.2
  have hb := b.2
  have hua := hu a.val (by omega)
  have hub := hu b.val (by omega)
  have h2 : Classicality.normalisedUpEigenvalue v₀ q μ Y (a.val + 1) * Classicality.normalisedUpEigenvalue v₀ q μ Y b.val =
      (q : Ql l) * Classicality.normalisedUpEigenvalue v₀ q μ Y (b.val + 1) * Classicality.normalisedUpEigenvalue v₀ q μ Y a.val := by
    rw [div_eq_iff hua] at heq
    rw [heq]
    field_simp
  have h3 := congrArg norm h2
  simp only [norm_mul] at h3
  rw [norm_prdA_eq_cstC_mul_pow Lc v₀ q wb μ c s hμ Y Y0 _ (hY _ (by omega)), norm_prdA_eq_cstC_mul_pow Lc v₀ q wb μ c s hμ Y Y0 _ (hY _ (by omega)),
    norm_prdA_eq_cstC_mul_pow Lc v₀ q wb μ c s hμ Y Y0 _ (hY _ (by omega)), norm_prdA_eq_cstC_mul_pow Lc v₀ q wb μ c s hμ Y Y0 _ (hY _ (by omega))] at h3
  have hP : uniformizerNormProd Lc v₀ ≠ 0 := (uniformizerNormProd_pos Lc v₀).ne'
  have hsa := EntrySumsAndNorms.partialSum_succ_sub s a
  have hsb := EntrySumsAndNorms.partialSum_succ_sub s b
  have hexp : c * (s a - s b) = (c * PeriodModule.partialWeightSum s (a.val + 1) + c * PeriodModule.partialWeightSum s b.val) - (c * PeriodModule.partialWeightSum s (b.val + 1) + c * PeriodModule.partialWeightSum s a.val) := by
    linear_combination (-c) * hsa + c * hsb
  rw [hexp, zpow_sub₀ hP, zpow_add₀ hP, zpow_add₀ hP]
  unfold coincidenceValue
  have hC : ∀ i ≤ m, constantNormFactor Lc v₀ q wb Y0 i ≠ 0 := fun i hi => constantNormFactor_ne_zero Lc v₀ q hq wb Y0 i (hY0 i hi)
  have hX : ∀ i : ℕ, uniformizerNormProd Lc v₀ ^ (c * PeriodModule.partialWeightSum s i) ≠ 0 := fun i => zpow_ne_zero _ hP
  rw [div_eq_div_iff (mul_ne_zero (hX _) (hX _)) (mul_ne_zero (hC _ (by omega)) (hC _ (by omega)))]
  linear_combination h3

end UniformiserNormCoincidence
end FramedDeformation
end
end
section

open LocalLiftingRing (Cf OE)
open AutomorphyLiftingStatement (Ql Ol)
open Filter
open FramedDeformation.UniformiserNormProduct FramedDeformation.UniformiserNormCoincidence
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation
namespace UniformiserEmbeddings₂
variable {l : ℕ} [Fact l.Prime] {E : Cf l} (Lc : Classicality.LocalDataAtPrime l (OE E) E) (v₀ : Lc.V)

theorem once (P : ℝ) (h0 : 0 < P) (h1 : P < 1) (M : ℕ) (hM : 0 < M) (d : ℤ) (hd : d ≠ 0) (D : ℝ) :
    ∃ K : ℕ, ∀ k ≥ K, P ^ (((l : ℤ) ^ k * M) * d) ≠ D := by
  have hl : 2 ≤ l := (Fact.out : l.Prime).two_le
  by_cases h : ∃ k : ℕ, P ^ (((l : ℤ) ^ k * M) * d) = D
  · obtain ⟨k1, hk1⟩ := h
    refine ⟨k1 + 1, fun k hk heq => ?_⟩
    have h4 := (zpow_right_strictAnti₀ h0 h1).injective (heq.trans hk1.symm)
    have hMd : (M : ℤ) * d ≠ 0 := mul_ne_zero (by exact_mod_cast hM.ne') hd
    have h5 : (l : ℤ) ^ k * (M * d) = (l : ℤ) ^ k1 * (M * d) := by linear_combination h4
    have h6 : (l : ℤ) ^ k = (l : ℤ) ^ k1 := mul_right_cancel₀ hMd h5
    have h7 : l ^ k = l ^ k1 := by exact_mod_cast h6
    have := Nat.pow_right_injective hl h7
    omega
  · push Not at h
    exact ⟨0, fun k _ => h k⟩

theorem key (q : ℕ) (hq : q ≠ 0) {m : ℕ} (wb wη : Lc.Emb → Fin m → ℤ) (M : ℕ) (hM : 0 < M) (s : Fin m → ℤ)
    (hs : Function.Injective s) (hη : ∀ e, Lc.pl e = v₀ → wη e = fun i => (M : ℤ) * s i)
    (Y0 : ℕ → Ql l) (hY0 : ∀ i ≤ m, Y0 i ≠ 0) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ Y : ℕ → Ql l, (∀ i ≤ m, ‖Y i‖ = ‖Y0 i‖) →
      (∀ i ≤ m, Classicality.normalisedUpEigenvalue v₀ q (fun e i => wb e i + (l : ℤ) ^ k * wη e i) Y i ≠ 0) ∧
      ∀ a b : Fin m, a ≠ b →
        Classicality.normalisedUpEigenvalue v₀ q (fun e i => wb e i + (l : ℤ) ^ k * wη e i) Y (a.val + 1) /
            Classicality.normalisedUpEigenvalue v₀ q (fun e i => wb e i + (l : ℤ) ^ k * wη e i) Y a.val ≠
          (q : Ql l) * (Classicality.normalisedUpEigenvalue v₀ q (fun e i => wb e i + (l : ℤ) ^ k * wη e i) Y (b.val + 1) /
            Classicality.normalisedUpEigenvalue v₀ q (fun e i => wb e i + (l : ℤ) ^ k * wη e i) Y b.val) := by
  have hall : ∀ᶠ k in atTop, ∀ a b : Fin m, a ≠ b →
      uniformizerNormProd Lc v₀ ^ (((l : ℤ) ^ k * M) * (s a - s b)) ≠ coincidenceValue Lc v₀ q wb Y0 a.val b.val := by
    rw [eventually_all]
    intro a
    rw [eventually_all]
    intro b
    by_cases hab : a = b
    · exact Eventually.of_forall fun _ h => absurd hab h
    obtain ⟨K, hK⟩ := once (l := l) (uniformizerNormProd Lc v₀) (uniformizerNormProd_pos Lc v₀) (uniformizerNormProd_lt Lc v₀) M hM (s a - s b)
      (sub_ne_zero.mpr (hs.ne hab)) (coincidenceValue Lc v₀ q wb Y0 a.val b.val)
    exact eventually_atTop.mpr ⟨K, fun k hk _ => hK k hk⟩
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hall
  refine ⟨k₀, fun k hk Y hY => ⟨fun i hi => ?_, fun a b hab heq => ?_⟩⟩
  · refine normalisedProduct_ne_zero Lc v₀ q hq _ Y i fun h => hY0 i hi (norm_eq_zero.mp ?_)
    rw [← hY i hi, h, norm_zero]
  · have hμ : ∀ e, Lc.pl e = v₀ → (fun i => wb e i + (l : ℤ) ^ k * wη e i) = fun j => wb e j + ((l : ℤ) ^ k * M) * s j := by
      intro e he
      funext j
      rw [hη e he]
      ring
    exact hk₀ k hk a b hab (uniformizerNormProd_pow_eq_of_coincidence Lc v₀ q hq wb _ ((l : ℤ) ^ k * M) s hμ Y Y0 hY0 hY a b heq)

end UniformiserEmbeddings₂
end FramedDeformation
end
end
