import Mathlib
import Gln.ForMathlib.Compatibility.Lemmas
section
noncomputable section
namespace EichlerShimuraIwahori.EvaluationIntertwining
variable {R : Type} [Ring R] {σ : Type}

def evH (op : σ → R) (hc : ∀ a b, Commute (op a) (op b)) : MvPolynomial σ ℤ →+* R :=
  letI : CommRing (Subring.closure (Set.range op)) := Subring.closureCommRingOfComm (by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ -; exact (hc a b).eq)
  (Subring.closure (Set.range op)).subtype.comp
    (MvPolynomial.eval₂Hom (Int.castRingHom _) fun a => ⟨op a, Subring.subset_closure ⟨a, rfl⟩⟩)

theorem evH_apply_X (op : σ → R) (hc : ∀ a b, Commute (op a) (op b)) (a : σ) : evH op hc (MvPolynomial.X a) = op a := by
  simp [evH]

theorem intertwine {S : Type} [Ring S] {M M' : Type} [AddCommGroup M] [AddCommGroup M'] [Module S M']
    {Rg : Type} [Ring Rg] [Module Rg M]
    (op : σ → Module.End Rg M) (hc : ∀ a b, Commute (op a) (op b)) (ρ : MvPolynomial σ ℤ →+* Module.End S M')
    (q : M →+ M') (h : ∀ a x, q (op a x) = ρ (MvPolynomial.X a) (q x)) (P : MvPolynomial σ ℤ) (x : M) :
    q (evH op hc P x) = ρ P (q x) := by
  induction P using MvPolynomial.induction_on generalizing x with
  | C z => rw [eq_intCast MvPolynomial.C z, map_intCast, map_intCast, Module.End.intCast_apply, Module.End.intCast_apply, map_zsmul]
  | add P Q hP hQ => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hP, hQ]
  | mul_X P a hP => rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, evH_apply_X, hP, h]
end EichlerShimuraIwahori.EvaluationIntertwining
end
end
section
open Polynomial
noncomputable section
namespace EichlerShimuraIwahori.NewtonPolygonBound
variable {l : ℕ} [Fact l.Prime]

theorem norm_coeff_le_one_of_irreducible_dvd {p χ : ℚ_[l][X]} (hp : Irreducible p) (hm : p.Monic) (hχ : χ.Monic) (hi : ∀ n, ‖χ.coeff n‖ ≤ 1)
    (hd : p ∣ χ) : (∀ n, ‖p.coeff n‖ ≤ 1) ∧ (‖p.coeff 0‖ < 1 → ∀ n < p.natDegree, ‖p.coeff n‖ < 1) := by
  haveI := Fact.mk hp
  set x : AdjoinRoot p := AdjoinRoot.root p
  have hmin : minpoly ℚ_[l] x = p := by
    rw [AdjoinRoot.minpoly_root hp.ne_zero, hm.leadingCoeff, inv_one, C_1, mul_one]
  have : FiniteDimensional ℚ_[l] (AdjoinRoot p) := (AdjoinRoot.powerBasis hp.ne_zero).finite
  have hx : aeval x χ = 0 := by
    obtain ⟨r, rfl⟩ := hd
    rw [map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
  have h1 : spectralNorm ℚ_[l] (AdjoinRoot p) x ≤ spectralValue χ :=
    norm_root_le_spectralValue (f := spectralAlgNorm ℚ_[l] (AdjoinRoot p)) spectralAlgNorm_isPowMul
      isNonarchimedean_spectralNorm hχ hx
  have h2 : spectralValue χ ≤ 1 := (spectralValue_le_one_iff hχ).2 hi
  have h3 : spectralNorm ℚ_[l] (AdjoinRoot p) x = spectralValue p := by
    rw [spectralNorm, hmin]
  refine ⟨(spectralValue_le_one_iff hm).1 (h3 ▸ h1.trans h2), fun h0 n hn => ?_⟩
  have hdeg : 0 < p.natDegree := Irreducible.natDegree_pos hp
  have h4 : spectralValue p < 1 := by
    rw [← h3, spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow, hmin]
    exact Real.rpow_lt_one (norm_nonneg _) h0 (by positivity)
  have h5 : spectralValueTerms p n ≤ spectralValue p := le_ciSup (spectralValueTerms_bddAbove p) n
  rw [spectralValueTerms_of_lt_natDegree _ hn] at h5
  by_contra hc
  push Not at hc
  have : 1 ≤ ‖p.coeff n‖ ^ (1 / (p.natDegree - n : ℝ)) :=
    Real.one_le_rpow hc (by rw [one_div_nonneg, sub_nonneg, Nat.cast_le]; exact hn.le)
  linarith
end EichlerShimuraIwahori.NewtonPolygonBound
end
end
section
open Polynomial UniqueFactorizationMonoid
noncomputable section
namespace EichlerShimuraIwahori.IntegralSmallPolynomials
variable {l : ℕ} [Fact l.Prime]

def HasIntegralCoeffs₅ (p : ℚ_[l][X]) : Prop := ∀ n, ‖p.coeff n‖ ≤ 1
def SmP (p : ℚ_[l][X]) : Prop := ∀ n < p.natDegree, ‖p.coeff n‖ < 1

theorem hasIntegralCoeffs_mul₂ {p q : ℚ_[l][X]} (hp : HasIntegralCoeffs₅ p) (hq : HasIntegralCoeffs₅ q) : HasIntegralCoeffs₅ (p * q) := fun n => by
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (hp _) (norm_nonneg _) (hq _)

theorem hasIntegralCoeffs_one : HasIntegralCoeffs₅ (1 : ℚ_[l][X]) := fun n => by
  rw [coeff_one]; split_ifs <;> simp

theorem smP_mul {p q : ℚ_[l][X]} (hpm : p.Monic) (hqm : q.Monic) (hp : HasIntegralCoeffs₅ p) (hq : HasIntegralCoeffs₅ q) (hp' : SmP p)
    (hq' : SmP q) : SmP (p * q) := fun n hn => by
  rw [hpm.natDegree_mul hqm] at hn
  rw [coeff_mul]
  obtain ⟨x, hx, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (⟨(0, n), Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add n)⟩ : (Finset.HasAntidiagonal.antidiagonal n).Nonempty)
    (fun x : ℕ × ℕ => p.coeff x.1 * q.coeff x.2)
  refine lt_of_le_of_lt hle ?_
  rw [norm_mul]
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  by_cases h1 : x.1 < p.natDegree
  · exact lt_of_lt_of_le (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (hp' _ h1) (hq _) (norm_nonneg _) one_pos)
      (by rw [one_mul])
  · have h2 : x.2 < q.natDegree := by omega
    calc ‖p.coeff x.1‖ * ‖q.coeff x.2‖ ≤ 1 * ‖q.coeff x.2‖ :=
          mul_le_mul_of_nonneg_right (hp _) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hq' _ h2

theorem smP_one : SmP (1 : ℚ_[l][X]) := fun n hn => by simp at hn

theorem prod_int (s : Multiset ℚ_[l][X]) (h : ∀ p ∈ s, HasIntegralCoeffs₅ p) : HasIntegralCoeffs₅ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using hasIntegralCoeffs_one
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact hasIntegralCoeffs_mul₂ (h a (Multiset.mem_cons_self _ _)) (ih fun p hp => h p (Multiset.mem_cons_of_mem hp))

theorem smP_multiset_prod (s : Multiset ℚ_[l][X]) (h : ∀ p ∈ s, p.Monic ∧ HasIntegralCoeffs₅ p ∧ SmP p) : SmP s.prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using smP_one
  | cons a s ih =>
    rw [Multiset.prod_cons]
    have h' : ∀ p ∈ s, p.Monic ∧ HasIntegralCoeffs₅ p ∧ SmP p := fun p hp => h p (Multiset.mem_cons_of_mem hp)
    obtain ⟨ha1, ha2, ha3⟩ := h a (Multiset.mem_cons_self _ _)
    exact smP_mul ha1 (by simpa using monic_multiset_prod_of_monic s id fun p hp => (h' p hp).1) ha2
      (prod_int s fun p hp => (h' p hp).2.1) ha3 (ih h')
end EichlerShimuraIwahori.IntegralSmallPolynomials
end
end
section
open Polynomial UniqueFactorizationMonoid
noncomputable section
namespace EichlerShimuraIwahori.PolynomialSlopeSplitting
open EichlerShimuraIwahori.IntegralSmallPolynomials
variable {l : ℕ} [Fact l.Prime]

theorem norm_coeff0_prod (t : Multiset ℚ_[l][X]) (h : ∀ p ∈ t, ‖p.coeff 0‖ = 1) : ‖t.prod.coeff 0‖ = 1 := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.prod_cons, mul_coeff_zero, norm_mul, h a (Multiset.mem_cons_self _ _),
      ih fun p hp => h p (Multiset.mem_cons_of_mem hp), one_mul]

theorem split {χ : ℚ_[l][X]} (hχ : χ.Monic) (hi : HasIntegralCoeffs₅ χ) : ∃ P Q : ℚ_[l][X], P.Monic ∧ Q.Monic ∧ χ = P * Q ∧
    HasIntegralCoeffs₅ P ∧ ‖P.coeff 0‖ = 1 ∧ HasIntegralCoeffs₅ Q ∧ SmP Q := by
  classical
  set s := normalizedFactors χ
  have hprod : s.prod = χ := by rw [prod_normalizedFactors_eq hχ.ne_zero]; exact hχ.normalize_eq_self
  have hmem : ∀ p ∈ s, Irreducible p ∧ p.Monic ∧ p ∣ χ := fun p hp => by
    have hirr := irreducible_of_normalized_factor p hp
    refine ⟨hirr, ?_, dvd_of_mem_normalizedFactors hp⟩
    rw [← normalize_normalized_factor p hp]
    exact monic_normalize hirr.ne_zero
  have hn := fun p (hp : p ∈ s) => EichlerShimuraIwahori.NewtonPolygonBound.norm_coeff_le_one_of_irreducible_dvd (hmem p hp).1 (hmem p hp).2.1 hχ hi (hmem p hp).2.2
  refine ⟨(s.filter fun p => ¬ ‖p.coeff 0‖ < 1).prod, (s.filter fun p => ‖p.coeff 0‖ < 1).prod, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using monic_multiset_prod_of_monic _ id fun p hp => (hmem p (Multiset.mem_of_mem_filter hp)).2.1
  · simpa using monic_multiset_prod_of_monic _ id fun p hp => (hmem p (Multiset.mem_of_mem_filter hp)).2.1
  · rw [mul_comm, Multiset.prod_filter_mul_prod_filter_not, hprod]
  · exact prod_int _ fun p hp => (hn p (Multiset.mem_of_mem_filter hp)).1
  · refine norm_coeff0_prod _ fun p hp => ?_
    have h1 := (hn p (Multiset.mem_of_mem_filter hp)).1 0
    have h2 := (Multiset.mem_filter.1 hp).2
    push Not at h2
    exact le_antisymm h1 h2
  · exact prod_int _ fun p hp => (hn p (Multiset.mem_of_mem_filter hp)).1
  · refine smP_multiset_prod _ fun p hp => ⟨(hmem p (Multiset.mem_of_mem_filter hp)).2.1,
      (hn p (Multiset.mem_of_mem_filter hp)).1, (hn p (Multiset.mem_of_mem_filter hp)).2 (Multiset.mem_filter.1 hp).2⟩
end EichlerShimuraIwahori.PolynomialSlopeSplitting
end
end
section
open Polynomial TensorProduct
noncomputable section
namespace EichlerShimuraIwahori.AevalTensorStable
open EichlerShimuraIwahori.IntegralSmallPolynomials EichlerShimuraIwahori.PolynomialSlopeSplitting
variable {l : ℕ} [Fact l.Prime]

theorem lift_int (p : ℚ_[l][X]) (h : HasIntegralCoeffs₅ p) : ∃ q : ℤ_[l][X], q.map (algebraMap ℤ_[l] ℚ_[l]) = p := by
  have : p ∈ Polynomial.lifts (algebraMap ℤ_[l] ℚ_[l]) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨p.coeff n, h n⟩, rfl⟩
  obtain ⟨q, hq⟩ := this
  exact ⟨q, hq⟩

variable {M : Type} [AddCommGroup M] [Module ℤ_[l] M]

theorem aeval_tmul (u : Module.End ℤ_[l] M) (p : ℤ_[l][X]) (a : ℚ_[l]) (m : M) :
    aeval (u.baseChange ℚ_[l]) (p.map (algebraMap ℤ_[l] ℚ_[l])) (a ⊗ₜ m) = a ⊗ₜ (aeval u p m) := by
  induction p using Polynomial.induction_on generalizing a m with
  | C b =>
    rw [Polynomial.map_C, aeval_C, aeval_C, Module.algebraMap_end_apply, Module.algebraMap_end_apply,
      TensorProduct.smul_tmul', smul_eq_mul, TensorProduct.tmul_smul]
    rw [TensorProduct.smul_tmul', Algebra.smul_def, mul_comm]
  | add p q hp hq => rw [Polynomial.map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hp, hq,
      TensorProduct.tmul_add]
  | monomial n b ih =>
    rw [pow_succ, ← mul_assoc, Polynomial.map_mul, Polynomial.map_X, map_mul, map_mul, aeval_X, aeval_X,
      Module.End.mul_apply, Module.End.mul_apply, LinearMap.baseChange_tmul, ih]

theorem comm_aeval {u T : Module.End ℤ_[l] M} (hc : Commute u T) (p : ℤ_[l][X]) : Commute (aeval u p) T := by
  induction p using Polynomial.induction_on with
  | C b => rw [aeval_C]; exact Algebra.commute_algebraMap_left _ _
  | add p q hp hq => rw [map_add]; exact hp.add_left hq
  | monomial n b ih => rw [pow_succ, ← mul_assoc, map_mul, aeval_X]; exact ih.mul_left hc

theorem stab {H : Type} [AddCommGroup H] [Module ℤ_[l] H] (q : M →ₗ[ℤ_[l]] H) (u : Module.End ℤ_[l] M)
    (hu : ∀ y, q y = 0 → q (u y) = 0) (p : ℤ_[l][X]) (y : M) (hy : q y = 0) : q (aeval u p y) = 0 := by
  induction p using Polynomial.induction_on generalizing y with
  | C b => rw [aeval_C, Module.algebraMap_end_apply, map_smul, hy, smul_zero]
  | add p r hp hr => rw [map_add, LinearMap.add_apply, map_add, hp y hy, hr y hy, add_zero]
  | monomial n b ih => rw [pow_succ, ← mul_assoc, map_mul, aeval_X, Module.End.mul_apply]; exact ih _ (hu y hy)
end EichlerShimuraIwahori.AevalTensorStable
end
end
section
open Polynomial TensorProduct
noncomputable section
namespace EichlerShimuraIwahori.KilledTensorLimit
open EichlerShimuraIwahori.IntegralSmallPolynomials EichlerShimuraIwahori.PolynomialSlopeSplitting EichlerShimuraIwahori.AevalTensorStable
variable {l : ℕ} [Fact l.Prime]

theorem exists_monic_baseChange_aeval_eq_zero {M : Type} [AddCommGroup M] [Module ℤ_[l] M] [Module.Finite ℤ_[l] M]
    (u T : Module.End ℤ_[l] M) (hc : Commute u T) {ι : Type} {H : ι → Type} [∀ n, AddCommGroup (H n)]
    [∀ n, Module ℤ_[l] (H n)] (q : ∀ n, M →ₗ[ℤ_[l]] H n) (hq : ∀ x, (∀ n, q n x = 0) → x = 0)
    (hu : ∀ n y, q n y = 0 → q n (u y) = 0) (hK : ∀ x n, ∃ m, q n ((u ^ m * T) x) = 0) :
    ∃ Q : ℚ_[l][X], Q.Monic ∧ (∀ i < Q.natDegree, ‖Q.coeff i‖ < 1) ∧
      ∀ y : ℚ_[l] ⊗[ℤ_[l]] M, T.baseChange ℚ_[l] (aeval (u.baseChange ℚ_[l]) Q y) = 0 := by
  obtain ⟨χZ, hmon, hev⟩ := LinearMap.exists_monic_and_aeval_eq_zero ℤ_[l] u
  have hχm : (χZ.map (algebraMap ℤ_[l] ℚ_[l])).Monic := hmon.map _
  have hχi : HasIntegralCoeffs₅ (χZ.map (algebraMap ℤ_[l] ℚ_[l])) := fun n => by
    rw [coeff_map]; exact PadicInt.norm_le_one _
  obtain ⟨P, Q, hP, hQ, hPQ, hPi, hP0, hQi, hQs⟩ := split hχm hχi
  obtain ⟨PZ, rfl⟩ := lift_int P hPi
  obtain ⟨QZ, rfl⟩ := lift_int Q hQi
  have hinj : Function.Injective (Polynomial.map (algebraMap ℤ_[l] ℚ_[l])) :=
    Polynomial.map_injective _ (fun a b h => Subtype.ext h)
  have hZ : χZ = PZ * QZ := hinj (by rw [Polynomial.map_mul]; exact hPQ)
  have ha : IsUnit (PZ.coeff 0) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_def]; rwa [coeff_map] at hP0
  obtain ⟨a, ha'⟩ := ha
  set c : ℤ_[l][X] := C (-(↑a⁻¹ : ℤ_[l])) * PZ.divX
  have key : ∀ t : M, T (aeval u QZ t) = 0 := by
    intro t
    set t' := aeval u QZ t
    have h0 : aeval u PZ t' = 0 := by
      rw [← Module.End.mul_apply, ← map_mul, ← hZ, hev]; rfl
    have h1 : t' = aeval u (X * c) t' := by
      have e : PZ = X * PZ.divX + C (PZ.coeff 0) := (X_mul_divX_add PZ).symm
      rw [e, map_add, map_mul, aeval_X, aeval_C, LinearMap.add_apply, Module.End.mul_apply,
        Module.algebraMap_end_apply, ← ha'] at h0
      rw [map_mul, aeval_X, map_mul, aeval_C, Module.End.mul_apply, Module.End.mul_apply,
        Module.algebraMap_end_apply]
      have h2 : (↑a : ℤ_[l]) • t' = -u (aeval u PZ.divX t') := eq_neg_of_add_eq_zero_right h0
      rw [map_smul]
      conv_lhs => rw [← one_smul ℤ_[l] t', ← Units.inv_mul a, mul_smul, h2]
      rw [smul_neg, neg_smul]
    have h3 : ∀ m : ℕ, t' = aeval u (X ^ m * c ^ m) t' := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        calc t' = aeval u (X ^ m * c ^ m) t' := ih
          _ = aeval u (X ^ m * c ^ m) (aeval u (X * c) t') := by rw [← h1]
          _ = aeval u (X ^ (m + 1) * c ^ (m + 1)) t' := by
            rw [← Module.End.mul_apply, ← map_mul]; congr 2; ring
    refine hq _ fun n => ?_
    obtain ⟨m, hm⟩ := hK t' n
    have e4 : T (aeval u (X ^ m * c ^ m) t') = aeval u (c ^ m) ((u ^ m * T) t') := by
      have hs : aeval u (X ^ m * c ^ m) = aeval u (c ^ m) * u ^ m := by
        rw [mul_comm, map_mul (aeval u) (c ^ m) (X ^ m), map_pow (aeval u) X m, aeval_X]
      rw [← Module.End.mul_apply T, ← (comm_aeval hc _).eq, hs, mul_assoc, Module.End.mul_apply]
    have e5 : T t' = aeval u (c ^ m) ((u ^ m * T) t') := by
      conv_lhs => rw [h3 m]
      exact e4
    rw [e5]
    exact stab (q n) u (hu n) _ _ hm
  refine ⟨_, hQ, hQs, fun y => ?_⟩
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul a m => rw [aeval_tmul, LinearMap.baseChange_tmul, key, TensorProduct.tmul_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
end EichlerShimuraIwahori.KilledTensorLimit
end
end
section
noncomputable section
namespace EichlerShimuraIwahori.ListProductReindex
variable {R : Type} [CommMonoid R]

def ext1 {n : ℕ} (f : Fin n → R) (i : ℕ) : R := if h : i < n then f ⟨i, h⟩ else 1

theorem prod_fin_list {n : ℕ} (f : Fin n → R) : ∏ i, f i = ((List.range n).map (ext1 f)).prod := by
  have e := Fin.prod_univ_eq_prod_range (ext1 f) n
  have e' : ∀ i : Fin n, ext1 f (i : ℕ) = f i := fun i => by rw [ext1, dif_pos i.2]
  simp only [e'] at e
  rw [e, Finset.prod_eq_multiset_prod, Finset.range_val, Multiset.range, Multiset.map_coe, Multiset.prod_coe]

theorem prod_equiv_list {Gn : Type} [Fintype Gn] {N : ℕ} (e : Gn ≃ Fin (N + 1) × Bool) (f : Gn → R) :
    ∏ g, f g = ((List.range (N + 1)).map (ext1 fun j => f (e.symm (j, false)) * f (e.symm (j, true)))).prod := by
  rw [← prod_fin_list, ← Fintype.prod_equiv e.symm (fun p => f (e.symm p)) f (fun _ => rfl), Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fintype.prod_bool, mul_comm]
end EichlerShimuraIwahori.ListProductReindex
end
end
