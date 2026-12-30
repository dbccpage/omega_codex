import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.KillingCohomology
import Gln.Reciprocity.RegularWeight.Families.Classicality.FreeModelExactness
import Gln.Reciprocity.RegularWeight.Families.Classicality.CochainExactness
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Defs
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.CosetSums.RightCosetRepresentatives
section

open ChangeOfWeight ChangeOfWeight.CochainCone CategoryTheory Filter
open scoped Classical Pointwise

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace ShortExactAnnihilation₂
open Classicality Classicality.CohomologyKillingQuotient
section cx
variable {T : Type} [CommRing T] {A B C : NonnegCochainComplex T}
theorem kilZ_mul_of_shortExact (f : NonnegCochainMap A B) (g : NonnegCochainMap B C) (hf : ∀ j, Function.Injective (f.f j))
    (hg : ∀ j, Function.Surjective (g.f j)) (hx : ∀ j v, g.f j v = 0 ↔ ∃ u, f.f j u = v) {j : ℕ} {a c : T}
    (ha : SendsCocyclesToCoboundaries A j a) (hc : SendsCocyclesToCoboundaries C j c) : SendsCocyclesToCoboundaries B j (a * c) := by
  intro v hv
  have hgv : C.d j (g.f j v) = 0 := by rw [← g.comm, hv, map_zero]
  obtain ⟨w, hw, hwv⟩ := exists_coboundary_lift₂ g hg j _ (hc _ hgv)
  have h2 : g.f j (c • v - w) = 0 := by rw [map_sub, map_smul, hwv, sub_self]
  obtain ⟨u, hu⟩ := (hx j _).1 h2
  have hdu : A.d j u = 0 := by
    apply hf (j + 1)
    rw [f.comm, hu, map_sub, map_smul, hv, smul_zero, dB0 B j w hw, sub_zero, map_zero]
  have e : (a * c) • v = a • w + f.f j (a • u) := by
    rw [map_smul, hu, smul_sub, mul_smul]; abel
  rw [e]
  exact add_mem (Submodule.smul_mem _ _ hw) (hom_b A f j _ (ha u hdu))
end cx
section fm
variable {O Δ : Type} [CommRing O] [Monoid Δ]
def smulKernel (a : FiniteCoefficientModule O Δ) (ϖ : O) : Submodule O a.X := LinearMap.ker (ϖ • LinearMap.id)
theorem act_mem_smulKernel (a : FiniteCoefficientModule O Δ) (ϖ : O) (δ : Δ) : ∀ v ∈ smulKernel a ϖ, a.act δ v ∈ smulKernel a ϖ := by
  intro v hv
  simp only [smulKernel, LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply] at hv ⊢
  rw [← map_smul, hv, map_zero]
def smulKernelModule (a : FiniteCoefficientModule O Δ) (ϖ : O) : FiniteCoefficientModule O Δ where
  X := smulKernel a ϖ
  fin := by have := a.fin; exact Subtype.finite
  act := { toFun := fun δ => (a.act δ).restrict (act_mem_smulKernel a ϖ δ)
           map_one' := by ext v; simp
           map_mul' := fun δ δ' => by ext v; simp }
def smulKernelQuotient (a : FiniteCoefficientModule O Δ) (ϖ : O) : FiniteCoefficientModule O Δ where
  X := a.X ⧸ smulKernel a ϖ
  fin := by have := a.fin; exact Finite.of_surjective _ (Submodule.mkQ_surjective _)
  act := { toFun := fun δ => Submodule.mapQ _ _ (a.act δ) (act_mem_smulKernel a ϖ δ)
           map_one' := by ext v; simp
           map_mul' := fun δ δ' => by ext v; simp }
def smulKernelInclusion (a : FiniteCoefficientModule O Δ) (ϖ : O) : FiniteCoefficientModule.Hom (smulKernelModule a ϖ) a := ⟨(smulKernel a ϖ).subtype, fun δ v => rfl⟩
def smulKernelProjection (a : FiniteCoefficientModule O Δ) (ϖ : O) : FiniteCoefficientModule.Hom a (smulKernelQuotient a ϖ) := ⟨(smulKernel a ϖ).mkQ, fun δ v => rfl⟩
theorem smul_smulKernelModule_eq_zero (a : FiniteCoefficientModule O Δ) (ϖ : O) (v : (smulKernelModule a ϖ).X) : ϖ • v = 0 := by
  have := v.2
  simp only [smulKernel, LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply] at this
  exact Subtype.ext this
theorem pow_smul_smulKernelQuotient_eq_zero (a : FiniteCoefficientModule O Δ) (ϖ : O) (k : ℕ) (h : ∀ v : a.X, ϖ ^ (k + 1) • v = 0) :
    ∀ v : (smulKernelQuotient a ϖ).X, ϖ ^ k • v = 0 := by
  show ∀ v : a.X ⧸ smulKernel a ϖ, ϖ ^ k • v = 0
  intro v
  induction v using Submodule.Quotient.induction_on with
  | H v =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    simp only [smulKernel, LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply]
    rw [smul_smul, ← pow_succ']; exact h v
end fm
end ShortExactAnnihilation₂
end IntegralDuality
namespace IntegralDuality
namespace ShortExactAnnihilation₂
open Classicality Classicality.CohomologyKillingQuotient
variable {O Γ 𝒢 σ Y : Type} [CommRing O] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor O Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : InvariantDownwardFamily Γ Y)
theorem top_bot {M : Type} [AddCommGroup M] [Module O M] (ϖ : O) (hI : 𝒳.I = Ideal.span {ϖ}) (n : ℕ)
    (h : ∀ v : M, ϖ ^ 𝒳.κ n • v = 0) : (𝒳.I ^ 𝒳.κ n • ⊤ : Submodule O M) = ⊥ := by
  rw [hI, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul, eq_bot_iff]
  intro x hx
  obtain ⟨v, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
  exact (Submodule.mem_bot _).2 (h v)
theorem kilZ_mul_of_sub_of_quot (ϖ : O) (hI : 𝒳.I = Ideal.span {ϖ}) (n : ℕ) (a : FiniteCoefficientModule O P.Δ) (hk : ∀ v : a.X, ϖ ^ 𝒳.κ n • v = 0)
    {j : ℕ} {b c : MvPolynomial σ (R n)} (h1 : SendsCocyclesToCoboundaries (cyC 𝒜 ℬ (indRep P (𝒳.F n) (smulKernelModule a ϖ))) j b)
    (h2 : SendsCocyclesToCoboundaries (cyC 𝒜 ℬ (indRep P (𝒳.F n) (smulKernelQuotient a ϖ))) j c) : SendsCocyclesToCoboundaries (cyC 𝒜 ℬ (indRep P (𝒳.F n) a)) j (b * c) := by
  have := a.fin
  obtain ⟨hi, hs, he⟩ := 𝒳.exact n (smulKernelModule a ϖ).X a.X (smulKernelQuotient a ϖ).X (smulKernelInclusion a ϖ).1 (smulKernelProjection a ϖ).1 a.fin
    (top_bot 𝒳 ϖ hI n hk) Subtype.val_injective (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
  have hinj : Function.Injective (indMap P (𝒳.F n) (smulKernelInclusion a ϖ)).hom := fun x x' e =>
    InducedCoefficientExactness.ind_inj P (𝒳.F n) (smulKernelInclusion a ϖ) hi x x' e
  refine kilZ_mul_of_shortExact (coefficientChangeMap 𝒜 ℬ (indMap P (𝒳.F n) (smulKernelInclusion a ϖ))) (coefficientChangeMap 𝒜 ℬ (indMap P (𝒳.F n) (smulKernelProjection a ϖ)))
    (fun k => CochainTermwiseExactness.coefficientChangeMap_injective₂ 𝒜 ℬ _ hinj k)
    (fun k => CochainTermwiseExactness.coefficientChangeMap_surjective 𝒜 ℬ _ (fun z => InducedCoefficientExactness.ind_surj P (𝒳.F n) (smulKernelProjection a ϖ) hs z) k) (fun k v => ?_) h1 h2
  have e := CochainTermwiseExactness.range_eq_ker_coefficientChangeMap 𝒜 ℬ _ _ hinj (fun v => InducedCoefficientExactness.ind_exact P (𝒳.F n) (smulKernelInclusion a ϖ) (smulKernelProjection a ϖ) hi he v) k
  rw [← LinearMap.mem_ker, ← e, LinearMap.mem_range]
theorem devissage_uniformizer_pow (ϖ : O) (hI : 𝒳.I = Ideal.span {ϖ}) (b : ∀ n, MvPolynomial σ (R n))
    (h : ∀ a : FiniteCoefficientModule O P.Δ, (∀ v : a.X, ϖ • v = 0) → ∃ e : ℕ, ∀ᶠ n in (U : Filter ℕ), ∀ j,
      SendsCocyclesToCoboundaries (cyC 𝒜 ℬ (indRep P (𝒳.F n) a)) j (b n ^ e)) :
    ∀ k (a : FiniteCoefficientModule O P.Δ), (∀ v : a.X, ϖ ^ k • v = 0) → ∃ e : ℕ, ∀ᶠ n in (U : Filter ℕ), ∀ j,
      SendsCocyclesToCoboundaries (cyC 𝒜 ℬ (indRep P (𝒳.F n) a)) j (b n ^ e) := by
  intro k
  induction k with
  | zero =>
    intro a ha
    exact h a fun v => by
      have hv : v = 0 := by simpa using ha v
      rw [hv, smul_zero]
  | succ k ih =>
    intro a ha
    obtain ⟨e₁, h₁⟩ := h (smulKernelModule a ϖ) (smul_smulKernelModule_eq_zero a ϖ)
    obtain ⟨e₂, h₂⟩ := ih (smulKernelQuotient a ϖ) (pow_smul_smulKernelQuotient_eq_zero a ϖ k ha)
    refine ⟨e₁ + e₂, ((h₁.and h₂).and (𝒳.lim.eventually_ge_atTop (k + 1))).mono fun n g j => ?_⟩
    rw [pow_add]
    refine kilZ_mul_of_sub_of_quot 𝒳 P 𝒜 ℬ ϖ hI n a (fun v => ?_) (g.1.1 j) (g.1.2 j)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le g.2
    rw [hd, pow_add, mul_comm (ϖ ^ (k + 1)), mul_smul, ha, smul_zero]
end ShortExactAnnihilation₂
end IntegralDuality
end
end
section

open Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace IntegralDuality
namespace PadicLimitScaling

theorem mem_integers_of_norm_le_one₇ {l : ℕ} [Fact l.Prime] (E : Cf l) {x : Ql l} (hE : x ∈ E) (hn : ‖x‖ ≤ 1) : x ∈ OE E := by
  refine Subring.mem_inf.mpr ⟨hE, ?_⟩
  rw [ValuationSubring.mem_toSubring, Valuation.mem_valuationSubring_iff]
  show ‖x‖₊ ≤ 1
  rw [← NNReal.coe_le_coe]; simpa using hn

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {H : ℕ → Type} [∀ n, CommRing (H n)]
  {s : ∀ n, OE E →+* H n} {T : Type} [CommRing T] {ι : (∀ n, H n) →+* T} {z : T →+* Ql l}

theorem point_eval_polynomial (hz : ∀ o : OE E, z (ι fun n => s n o) = (o : Ql l)) (a : ℕ → ℕ) (Q : Polynomial (OE E)) :
    z (ι fun n => s n (Q.eval (a n : OE E))) = (Q.map (OE E).subtype).eval (z (ι fun n => (a n : H n))) := by
  have hA : (fun n => s n (Q.eval (a n : OE E))) = ∑ i ∈ Finset.range (Q.natDegree + 1),
      (fun n => s n (Q.coeff i)) * (fun n => (a n : H n)) ^ i := by
    funext n
    rw [Polynomial.eval_eq_sum_range, map_sum, Finset.sum_apply]
    simp [map_mul, map_pow, map_natCast]
  rw [hA, map_sum, map_sum, Polynomial.eval_eq_sum_range' (n := Q.natDegree + 1)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, map_pow, map_pow, hz, Polynomial.coeff_map]; rfl
  · exact Polynomial.natDegree_map_le.trans_lt (Nat.lt_succ_self _)

theorem evalN (a : ℕ) (Q : Polynomial (OE E)) :
    ((Q.eval (a : OE E) : OE E) : Ql l) = (Q.map (OE E).subtype).eval (a : Ql l) := by
  rw [Polynomial.eval_map, ← map_natCast (OE E).subtype, Polynomial.eval₂_at_apply]; rfl

theorem normEq {x β : Ql l} (h : ‖x - β‖ < ‖β‖) : ‖x‖ = ‖β‖ := by
  have h2 : ‖β + (x - β)‖ = max ‖β‖ ‖x - β‖ :=
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h)
  rw [add_sub_cancel] at h2
  rw [h2, max_eq_left h.le]

theorem key (U : Ultrafilter ℕ)
    (hz : ∀ o : OE E, z (ι fun n => s n o) = (o : Ql l))
    (h0 : ∀ f : ∀ n, H n, (∀ᶠ n in (U : Filter ℕ), f n = 0) → z (ι f) = 0)
    (a : ℕ → ℕ) (α : Ql l) (hl : Tendsto (fun n => (a n : Ql l)) (U : Filter ℕ) (nhds α))
    (Q : Polynomial (OE E)) (hQ : (Q.map (OE E).subtype).eval α ≠ 0) :
    (Q.map (OE E).subtype).eval (z (ι fun n => (a n : H n))) ≠ 0 := by
  set β := (Q.map (OE E).subtype).eval α with hβ
  set q : ℕ → OE E := fun n => Q.eval (a n : OE E) with hqd
  have hq : ∀ n, ((q n : OE E) : Ql l) = (Q.map (OE E).subtype).eval (a n : Ql l) := fun n => evalN (a n) Q
  have ht : Tendsto (fun n => ((q n : OE E) : Ql l)) (U : Filter ℕ) (nhds β) := by
    simp only [hq]; exact ((Polynomial.continuous _).tendsto α).comp hl
  have hb : 0 < ‖β‖ := norm_pos_iff.mpr hQ
  have hS : ∀ᶠ n in (U : Filter ℕ), ‖((q n : OE E) : Ql l)‖ = ‖β‖ := by
    filter_upwards [Metric.tendsto_nhds.mp ht _ hb] with n hn
    exact normEq (by rwa [dist_eq_norm] at hn)
  obtain ⟨n₀, hn₀⟩ := hS.exists
  set c : OE E := q n₀
  have hc : ((c : OE E) : Ql l) ≠ 0 := by
    intro h; rw [h, norm_zero] at hn₀; exact hb.ne hn₀
  have hw : ∀ n, ∃ w : OE E, ‖((q n : OE E) : Ql l)‖ = ‖β‖ → q n * w = c := by
    intro n
    by_cases hn : ‖((q n : OE E) : Ql l)‖ = ‖β‖
    · have hqn : ((q n : OE E) : Ql l) ≠ 0 := by
        intro h; rw [h, norm_zero] at hn; exact hb.ne hn
      have hE : ((c : OE E) : Ql l) / (q n : Ql l) ∈ E :=
        div_mem (Subring.mem_inf.mp c.2).1 (Subring.mem_inf.mp (q n).2).1
      refine ⟨⟨_, mem_integers_of_norm_le_one₇ E hE (by rw [norm_div, hn, hn₀, div_self hb.ne'])⟩, fun _ => ?_⟩
      apply Subtype.ext
      simp only [Subring.coe_mul]
      field_simp
    · exact ⟨0, fun h => absurd h hn⟩
  choose w hw using hw
  have hprod : z (ι fun n => s n (q n)) * z (ι fun n => s n (w n)) = (c : Ql l) := by
    rw [← map_mul, ← map_mul, ← hz c, ← sub_eq_zero, ← map_sub, ← map_sub]
    apply h0
    filter_upwards [hS] with n hn
    simp only [Pi.sub_apply, Pi.mul_apply, ← map_mul, hw n hn, sub_self]
  rw [← point_eval_polynomial hz a Q]
  intro h
  rw [h, zero_mul] at hprod
  exact hc hprod.symm


theorem memRange {l : ℕ} [Fact l.Prime] {U : Ultrafilter ℕ} (a : ℕ → ℕ) (α : Ql l)
    (hl : Tendsto (fun n => (a n : Ql l)) (U : Filter ℕ) (nhds α)) :
    ∃ q : ℚ_[l], algebraMap ℚ_[l] (Ql l) q = α := by
  have hi : Isometry (algebraMap ℚ_[l] (Ql l)) :=
    AddMonoidHomClass.isometry_of_norm _ fun x => PadicAlgCl.norm_extends l x
  have hc : IsClosed (Set.range (algebraMap ℚ_[l] (Ql l))) :=
    (hi.isUniformInducing.isComplete_range).isClosed
  exact hc.mem_of_tendsto hl (Eventually.of_forall fun n => ⟨(a n : ℚ_[l]), by simp⟩)

theorem scale {l : ℕ} [Fact l.Prime] (P : Polynomial ℚ_[l]) :
    ∃ N : ℕ, ∀ i, ‖(l : ℚ_[l]) ^ N * P.coeff i‖ ≤ 1 := by
  set M := ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖
  have hM : ∀ i, ‖P.coeff i‖ ≤ M := by
    intro i
    by_cases hi : i ≤ P.natDegree
    · exact Finset.single_le_sum (f := fun i => ‖P.coeff i‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]
      exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hl1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt M hl1
  refine ⟨N, fun i => ?_⟩
  have hpos : (0 : ℝ) < (l : ℝ) ^ N := by positivity
  rw [norm_mul, norm_pow, Padic.norm_p, inv_pow]
  rw [inv_mul_le_iff₀ hpos, mul_one]
  exact (hM i).trans hN.le

end PadicLimitScaling

theorem zLim_of : ZLim := by
  intro l _ E U H _ s T _ ι z a α hz h0 hl
  obtain ⟨q, rfl⟩ := PadicLimitScaling.memRange a α hl
  set y := z (ι fun n => (a n : H n)) with hy
  have hint : IsIntegral ℚ_[l] y := Algebra.IsIntegral.isIntegral y
  set P := minpoly ℚ_[l] y
  obtain ⟨N, hN⟩ := PadicLimitScaling.scale P
  set Q0 : Polynomial (Ql l) := Polynomial.C ((l : Ql l) ^ N) * P.map (algebraMap ℚ_[l] (Ql l)) with hQ0
  have hco : ∀ i, Q0.coeff i = algebraMap ℚ_[l] (Ql l) ((l : ℚ_[l]) ^ N * P.coeff i) := by
    intro i; rw [hQ0, Polynomial.coeff_C_mul, Polynomial.coeff_map, map_mul, map_pow, map_natCast]
  have hsub : (↑Q0.coeffs : Set (Ql l)) ⊆ OE E := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Polynomial.mem_coeffs_iff.mp hx
    rw [hco i]
    exact PadicLimitScaling.mem_integers_of_norm_le_one₇ E (IntermediateField.algebraMap_mem E _)
      ((PadicAlgCl.norm_extends l _).trans_le (hN i))
  set Q := Q0.toSubring (OE E) hsub
  have hQm : Q.map (OE E).subtype = Q0 := Polynomial.map_toSubring _ _ hsub
  have hev : ∀ x : ℚ_[l], Q0.eval (algebraMap ℚ_[l] (Ql l) x) =
      (l : Ql l) ^ N * algebraMap ℚ_[l] (Ql l) (P.eval x) := by
    intro x
    rw [hQ0, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map, Polynomial.eval₂_at_apply]
  have hy0 : Q0.eval y = 0 := by
    rw [hQ0, Polynomial.eval_mul, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval, mul_zero]
  have hα : Q0.eval (algebraMap ℚ_[l] (Ql l) q) = 0 := by
    by_contra hne
    exact PadicLimitScaling.key U hz h0 a _ hl Q (by rwa [hQm]) (by rw [hQm]; exact hy0)
  have hlN : (l : Ql l) ^ N ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero)
  rw [hev, mul_eq_zero, or_iff_right hlN, map_eq_zero] at hα
  have hdeg : P.degree = 1 := Polynomial.degree_eq_one_of_irreducible_of_root (minpoly.irreducible hint) hα
  have hnd : P.natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some hdeg
  obtain ⟨q', hq'⟩ := minpoly.natDegree_eq_one_iff.mp hnd
  have hP : P = Polynomial.X - Polynomial.C q' := by
    show minpoly ℚ_[l] y = _
    rw [← hq', minpoly.eq_X_sub_C]
  rw [hP, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hα
  rw [← hq', hα]

end IntegralDuality

end
end
