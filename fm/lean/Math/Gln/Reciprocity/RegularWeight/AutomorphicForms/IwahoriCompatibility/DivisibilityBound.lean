import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
import Mathlib
section

open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers
namespace FormalHeckeSumEvaluation

section
variable {𝒢 M : Type} [Group 𝒢] [AddCommGroup M]
def fEval (F : 𝒢 → M) : MonoidAlgebra ℤ 𝒢 →+ M :=
  (Finsupp.liftAddHom fun h => zmultiplesHom M (F h)).comp MonoidAlgebra.coeffAddEquiv.toAddMonoidHom

theorem fZ_single (F : 𝒢 → M) (h : 𝒢) (c : ℤ) : fEval F (MonoidAlgebra.single h c) = c • F h := by
  simp [fEval, MonoidAlgebra.coeffAddEquiv, MonoidAlgebra.coeff_single]

theorem fZ_mul_single (F : 𝒢 → M) (k : 𝒢) (hk : ∀ h, F (h * k) = F h) (a : MonoidAlgebra ℤ 𝒢) :
    fEval F (a * MonoidAlgebra.single k 1) = fEval F a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul, map_add, map_add, hx, hy]
  | single h c => rw [MonoidAlgebra.single_mul_single, mul_one, fZ_single, fZ_single, hk]

theorem fZ_ideal (F : 𝒢 → M) (K : Subgroup 𝒢) (hK : ∀ h, ∀ k ∈ K, F (h * k) = F h) :
    ∀ r ∈ (ArithmeticGroupCohomology.Level.triv ℤ K).ideal, fEval F r = 0 := by
  intro r hr
  suffices H : ∀ a, fEval F (a * r) = 0 by simpa using H 1
  induction hr using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    intro a
    have h1 : ((ArithmeticGroupCohomology.Level.triv ℤ K).χ k).val = 1 := rfl
    show fEval F (a * (MonoidAlgebra.single k.1 1 - MonoidAlgebra.single 1 ((ArithmeticGroupCohomology.Level.triv ℤ K).χ k).val)) = 0
    rw [h1, mul_sub, map_sub, fZ_mul_single F k.1 (fun h => hK h k.1 k.2), ← MonoidAlgebra.one_def, mul_one, sub_self]
  | zero => intro a; simp
  | add x y _ _ hx hy => intro a; rw [mul_add, map_add, hx, hy, add_zero]
  | smul b x _ hx => intro a; rw [smul_eq_mul, ← mul_assoc]; exact hx _
end

section
variable {H 𝒢 M : Type} [Group H] [Group 𝒢] [AddCommGroup M]
theorem dbl_fin {S : Type} [CommRing S] (j : H →* 𝒢) (Kw : Subgroup H) (δ : H) (hs : (MulAction.orbit Kw (δ : H ⧸ Kw)).Finite) :
    ArithmeticGroupCohomology.dbl S j Kw δ = ∑ h ∈ hs.toFinset, MonoidAlgebra.single (j h.out) 1 :=
  finsum_mem_eq_finite_toFinset_sum _ hs

theorem dbl_inf {S : Type} [CommRing S] [Nontrivial S] (j : H →* 𝒢) (Kw : Subgroup H) (δ : H)
    (hs : ¬ (MulAction.orbit Kw (δ : H ⧸ Kw)).Finite) : ArithmeticGroupCohomology.dbl S j Kw δ = 0 := by
  refine finsum_mem_eq_zero_of_infinite ?_
  have hsu : Function.support (fun h : H ⧸ Kw => MonoidAlgebra.single (j h.out) (1 : S)) = Set.univ :=
    Set.eq_univ_of_forall fun h => (MonoidAlgebra.single_ne_zero (m := j h.out)).2 one_ne_zero
  rw [hsu, Set.inter_univ]
  exact hs

theorem out_inj (Kw : Subgroup H) : Function.Injective fun h : H ⧸ Kw => h.out := fun a b hab => by
  have := congrArg (fun x : H => (x : H ⧸ Kw)) hab
  simpa using this

theorem coeff_sum_single_one {S : Type} [CommRing S] [Nontrivial S] (U : Finset H) (y : H) :
    (∑ x ∈ U, MonoidAlgebra.single x (1 : S)).coeff y = if y ∈ U then 1 else 0 := by
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  exact Finset.sum_ite_eq' U y (fun _ => (1 : S))

theorem dbl_eq {S : Type} [CommRing S] [Nontrivial S] (j : H →* 𝒢) (Kw : Subgroup H) (δ : H) (G : 𝒢 → M) :
    (∀ x ∈ (ArithmeticGroupCohomology.dbl S (MonoidHom.id H) Kw δ).coeff.support, (ArithmeticGroupCohomology.dbl S (MonoidHom.id H) Kw δ).coeff x = 1) ∧
    fEval G (ArithmeticGroupCohomology.dbl ℤ j Kw δ) = ∑ x ∈ (ArithmeticGroupCohomology.dbl S (MonoidHom.id H) Kw δ).coeff.support, G (j x) := by
  by_cases hs : (MulAction.orbit Kw (δ : H ⧸ Kw)).Finite
  · have e1 : ArithmeticGroupCohomology.dbl S (MonoidHom.id H) Kw δ = ∑ x ∈ hs.toFinset.image (fun h : H ⧸ Kw => h.out), MonoidAlgebra.single x 1 := by
      rw [dbl_fin _ _ _ hs, Finset.sum_image fun a _ b _ hab => out_inj Kw hab]
      rfl
    have e2 : (ArithmeticGroupCohomology.dbl S (MonoidHom.id H) Kw δ).coeff.support = hs.toFinset.image (fun h : H ⧸ Kw => h.out) := by
      ext y
      rw [Finsupp.mem_support_iff, e1, coeff_sum_single_one]
      split_ifs with h
      · simp [h]
      · simp [h]
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [e2] at hx
      rw [e1, coeff_sum_single_one, if_pos hx]
    · rw [e2, dbl_fin _ _ _ hs, map_sum, Finset.sum_image fun a _ b _ hab => out_inj Kw hab]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [fZ_single, one_smul]
  · rw [dbl_inf _ _ _ hs, dbl_inf _ _ _ hs]
    simp
end

end FormalHeckeSumEvaluation
end NonPolarizableAndCovers
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.X.P
namespace IntegralEigenvectorSolutions

theorem ratSol {Λ E I : Type} [CommRing Λ] [IsDomain Λ] [Field E] [Algebra Λ E]
    (hinj : Function.Injective (algebraMap Λ E)) {n : ℕ} (Mx : I → Fin n → Fin n → Λ) (c : I → E)
    (a : Fin n → E) (j0 : Fin n) (ha : a j0 ≠ 0)
    (hc : ∀ i, ∃ u v : Λ, v ≠ 0 ∧ c i * algebraMap Λ E v = algebraMap Λ E u)
    (he : ∀ i k, ∑ j, algebraMap Λ E (Mx i k j) * a j = c i * a k) :
    ∃ (z : Fin n → FractionRing Λ) (cc : I → FractionRing Λ), z j0 ≠ 0 ∧
      (∀ i, IsFractionRing.lift hinj (cc i) = c i) ∧
      ∀ i k, ∑ j, algebraMap Λ _ (Mx i k j) * z j = cc i * z k := by
  classical
  let _ : Algebra (FractionRing Λ) E := (IsFractionRing.lift hinj).toAlgebra
  have hL : ∀ o : Λ, algebraMap (FractionRing Λ) E (algebraMap Λ _ o) = algebraMap Λ E o :=
    fun o => IsFractionRing.lift_algebraMap hinj o
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_ne_zero (FractionRing Λ) ha
  choose u v hv huv using hc
  have h1 : ∀ (x : FractionRing Λ) (w : E), g (algebraMap (FractionRing Λ) E x * w) = x * g w :=
    fun x w => by rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  let cc : I → FractionRing Λ := fun i => algebraMap Λ _ (u i) / algebraMap Λ _ (v i)
  have hcc : ∀ i, algebraMap (FractionRing Λ) E (cc i) = c i := by
    intro i
    have hv' : algebraMap Λ E (v i) ≠ 0 := fun h0 => hv i (hinj (by rw [h0, map_zero]))
    simp only [cc, map_div₀, hL]
    rw [div_eq_iff hv']
    exact (huv i).symm
  refine ⟨fun j => g (a j), cc, hg, hcc, fun i k => ?_⟩
  have := congrArg g (he i k)
  rw [map_sum, ← hcc i, h1] at this
  rw [← this]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hL, h1]

theorem intSol {Λ I : Type} [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] {n : ℕ}
    (Mx : I → Fin n → Fin n → Λ) (z : Fin n → FractionRing Λ) (cc : I → FractionRing Λ) (j0 : Fin n)
    (hz : z j0 ≠ 0) (he : ∀ i k, ∑ j, algebraMap Λ _ (Mx i k j) * z j = cc i * z k) :
    ∃ (w : Fin n → Λ) (j1 : Fin n) (θ : I → Λ), w j1 = 1 ∧ (∀ i, algebraMap Λ _ (θ i) = cc i) ∧
      ∀ i k, ∑ j, Mx i k j * w j = θ i * w k := by
  classical
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors Λ) z
  have hd' : ∀ j, ∃ r : Λ, algebraMap Λ (FractionRing Λ) r = (d : Λ) • z j := fun j => hd j
  choose zz hzz using hd'
  have hdK : algebraMap Λ (FractionRing Λ) d ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2
  have hinj := IsFractionRing.injective Λ (FractionRing Λ)
  have he2 : ∀ i k, ∑ j, algebraMap Λ (FractionRing Λ) (Mx i k j) * algebraMap Λ _ (zz j) =
      cc i * algebraMap Λ _ (zz k) := by
    intro i k
    simp_rw [hzz, Algebra.smul_def]
    calc _ = algebraMap Λ (FractionRing Λ) d * ∑ j, algebraMap Λ _ (Mx i k j) * z j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [he]; ring
  have hz0 : zz j0 ≠ 0 := by
    intro h0
    have := hzz j0
    rw [h0, map_zero, Algebra.smul_def, eq_comm] at this
    exact hz ((mul_eq_zero.1 this).resolve_left hdK)
  obtain ⟨j1, -, hj1⟩ := Finset.exists_min_image Finset.univ
    (fun j => IsDiscreteValuationRing.addVal Λ (zz j)) ⟨j0, Finset.mem_univ _⟩
  have hz1 : zz j1 ≠ 0 := by
    intro h0
    have := hj1 j0 (Finset.mem_univ _)
    rw [h0, IsDiscreteValuationRing.addVal_zero, top_le_iff, IsDiscreteValuationRing.addVal_eq_top_iff] at this
    exact hz0 this
  have hdv : ∀ j, zz j1 ∣ zz j := fun j =>
    IsDiscreteValuationRing.addVal_le_iff_dvd.1 (hj1 j (Finset.mem_univ _))
  choose w hw using hdv
  have hw1 : w j1 = 1 := mul_left_cancel₀ hz1 (by rw [← hw, mul_one])
  have hK1 : algebraMap Λ (FractionRing Λ) (zz j1) ≠ 0 := fun h0 => hz1 (hinj (by rw [h0, map_zero]))
  have he3 : ∀ i k, ∑ j, algebraMap Λ (FractionRing Λ) (Mx i k j) * algebraMap Λ _ (w j) =
      cc i * algebraMap Λ _ (w k) := by
    intro i k
    apply mul_left_cancel₀ hK1
    have := he2 i k
    rw [hw k, map_mul] at this
    rw [Finset.mul_sum]
    calc _ = ∑ j, algebraMap Λ (FractionRing Λ) (Mx i k j) * algebraMap Λ _ (zz j) :=
          Finset.sum_congr rfl fun j _ => by rw [hw j, map_mul]; ring
      _ = _ := by rw [this]; ring
  refine ⟨w, j1, fun i => ∑ j, Mx i j1 j * w j, hw1, fun i => ?_, fun i k => ?_⟩
  · have := he3 i j1
    rw [hw1, map_one, mul_one] at this
    rw [← this, map_sum]
    simp_rw [map_mul]
  · apply hinj
    have := he3 i k
    rw [map_mul, map_sum]
    simp_rw [map_mul, map_sum, map_mul]
    rw [this]
    congr 1
    have := he3 i j1
    rw [hw1, map_one, mul_one] at this
    rw [← this]

theorem eigSol {Λ I : Type} [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra Λ ℂ]
    (hinj : Function.Injective (algebraMap Λ ℂ)) {n : ℕ} (Mx : I → Fin n → Fin n → Λ) (c : I → ℂ)
    (a : Fin n → ℂ) (j0 : Fin n) (ha : a j0 ≠ 0)
    (hc : ∀ i, ∃ u v : Λ, v ≠ 0 ∧ c i * algebraMap Λ ℂ v = algebraMap Λ ℂ u)
    (he : ∀ i k, ∑ j, algebraMap Λ ℂ (Mx i k j) * a j = c i * a k) :
    ∃ (w : Fin n → Λ) (j1 : Fin n) (θ : I → Λ), w j1 = 1 ∧ (∀ i, algebraMap Λ ℂ (θ i) = c i) ∧
      ∀ i k, ∑ j, Mx i k j * w j = θ i * w k := by
  obtain ⟨z, cc, hz, hcc, he'⟩ := ratSol hinj Mx c a j0 ha hc he
  obtain ⟨w, j1, θ, h1, hθ, hw⟩ := intSol Mx z cc j0 hz he'
  exact ⟨w, j1, θ, h1, fun i => by rw [← hcc i, ← hθ i, IsFractionRing.lift_algebraMap], hw⟩

theorem valLem {Λ : Type} [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] (r : Λ) (hr : r ≠ 0) :
    ∃ e : ℕ, ∀ (p o : Λ) (k : ℕ) (z : Λ), Irreducible p → o * r = p ^ k * z → p ^ (k - e) ∣ o := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible Λ
  obtain ⟨e, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr hϖ
  refine ⟨e, fun p o k z hp hz => ?_⟩
  obtain ⟨v, hv⟩ := IsDiscreteValuationRing.associated_of_irreducible Λ hp hϖ
  have h1 : p ^ k ∣ o * p ^ e * ↑(u * v ^ e) := by
    refine ⟨z, ?_⟩
    rw [← hz, hu, ← hv]
    push_cast
    ring
  rw [Units.dvd_mul_right] at h1
  rcases le_or_gt k e with hk | hk
  · rw [Nat.sub_eq_zero_of_le hk, pow_zero]
    exact one_dvd o
  · rw [← pow_sub_mul_pow p hk.le] at h1
    exact (mul_dvd_mul_iff_right (pow_ne_zero e hp.ne_zero)).1 h1

end IntegralEigenvectorSolutions
end NonPolarizableAndCovers.X.P
end
end
