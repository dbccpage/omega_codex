import Gln.GaussianModel.Varieties.Transfer.TaylorFormula
import Gln.GaussianModel.Varieties.Transfer.GeneratedSubspaces
import Gln.GaussianModel.Cohomology.Weil.Statement
noncomputable section
namespace GaussianVarieties.Transfer
open MvPolynomial
open scoped TensorProduct
variable {σ τ A B K K' : Type} [CommRing A] [CommRing B] [Field K] [Field K'] {s : Set (MvPolynomial σ ℤ)}

variable (A) in
def ideal (s : Set (MvPolynomial σ ℤ)) : Ideal (MvPolynomial σ A) := .span (map (Int.castRingHom A) '' s)

@[simp] theorem map_int (e : A →+* B) (f : MvPolynomial σ ℤ) : map e (map (Int.castRingHom A) f) = map (Int.castRingHom B) f := by
  rw [map_map, RingHom.ext_int (e.comp _)]

theorem map_ideal (e : A →+* B) : (ideal A s).map (map e) = ideal B s := by simp [ideal, Ideal.map_span, Set.image_image]

theorem map_mem_ideal (e : A →+* B) {f} (m : f ∈ ideal A s) : map e f ∈ ideal B s := map_ideal e ▸ Ideal.mem_map_of_mem _ m

section
variable [Algebra K K'] {N : Ideal (MvPolynomial σ K)} {F : MvPolynomial σ K'}

def down (φ : K' →ₗ[K] K) : MvPolynomial σ K' →ₗ[K] MvPolynomial σ K :=
  (basisMonomials σ K).repr.symm.toLinearMap ∘ₗ Finsupp.mapRange.linearMap φ ∘ₗ (basisMonomials σ K').repr.toLinearMap.restrictScalars K

@[simp] theorem coeff_down (φ : K' →ₗ[K] K) (m) : (down φ F).coeff m = φ (F.coeff m) := rfl

theorem down_mul (φ : K' →ₗ[K] K) (f) : down φ (map (algebraMap K K') f * F) = f * down φ F := by
  classical ext; simp [coeff_mul, coeff_map, ← Algebra.smul_def]

theorem mem_span_down (F : MvPolynomial σ K') : F ∈ Submodule.span K' (.range fun φ : K' →ₗ[K] K => map (algebraMap K K') (down φ F)) := by
  classical
  let b := Module.Free.chooseBasis K K'
  convert sum_mem (t := F.support.biUnion fun m => (b.repr (F.coeff m)).support) fun i _ => Submodule.smul_mem _ (b i)
    (Submodule.subset_span (R := K') (Set.mem_range_self (f := fun φ => map (algebraMap K K') (down φ F)) (b.coord i)))
  ext m
  rw [← b.linearCombination_repr (F.coeff m), Finsupp.linearCombination_apply, coeff_sum, Finsupp.sum_of_support_subset _ _ _ (by simp)]
  · exact Finset.sum_congr rfl fun i _ => by rw [coeff_smul]; simp [coeff_map, Algebra.smul_def, mul_comm]
  · exact fun i h => Finset.mem_biUnion.2 ⟨m, mem_support_iff.2 fun z => by simp [z] at h, h⟩

theorem mem_map_iff : F ∈ N.map (map (algebraMap K K')) ↔ ∀ φ : K' →ₗ[K] K, down φ F ∈ N := by
  refine ⟨fun m φ => ?_, fun h => (Submodule.span_le (p := (N.map (map (algebraMap K K'))).restrictScalars K')).2
    (Set.range_subset_iff.2 fun φ => Ideal.mem_map_of_mem _ (h φ)) (mem_span_down F)⟩
  obtain ⟨t, l, c, rfl⟩ := (Submodule.mem_span_image_iff_exists_fun _).1 m
  simp only [map_sum, smul_eq_mul, mul_comm (c _), down_mul]
  exact sum_mem fun i _ => N.mul_mem_right _ (l i.2)

theorem regular_map {h} (r : h ∈ regular N) : map (algebraMap K K') h ∈ regular (N.map (map (algebraMap K K'))) :=
  fun F m => mem_map_iff.2 fun φ => r _ (down_mul φ h ▸ mem_map_iff.1 m φ)

theorem map_sat [Finite σ] : (sat N).map (map (algebraMap K K')) = sat (N.map (map (algebraMap K K'))) := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun f m => mem_sat.2 fun j => (mem_sat.1 m j).imp fun k m => ?_)
    fun F m => mem_map_iff.2 fun φ => mem_sat.2 fun j => (mem_sat.1 m j).imp fun k m => ?_
  · simpa using Ideal.mem_map_of_mem (map (algebraMap K K')) m
  · simpa [← down_mul] using mem_map_iff.1 m φ
end

theorem exists_multiple {f} (m : map (Int.castRingHom ℚ) f ∈ ideal ℚ s) : ∃ d ≠ 0, C d * f ∈ Ideal.span s := by
  let := algebraMvPolynomial (σ := σ) (R := ℤ) (S := ℚ)
  obtain ⟨_, ⟨d, n, rfl⟩, h⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff ((nonZeroDivisors ℤ).map (C (σ := σ))) (MvPolynomial σ ℚ) (.span s) f).1
    (by rwa [Ideal.map_span])
  exact ⟨d, nonZeroDivisors.ne_zero n, h⟩

theorem regular_of_flat {𝒪 B : Type} [CommRing 𝒪] [CommRing B] [Module.IsTorsionFree ℤ B] (q : MvPolynomial σ ℤ →+* B) (r : B →+* _ ⧸ ideal 𝒪 s) (hq : ∀ g ∈ s, q g = 0)
    (hr : ∀ j, r (q (X j)) = Ideal.Quotient.mk _ (X j)) {a} (n : a ∈ nonZeroDivisors 𝒪) : C a ∈ regular (ideal 𝒪 s) := fun f h => by
  let θ : MvPolynomial σ 𝒪 →ₐ[𝒪] 𝒪 ⊗[ℤ] B := aeval fun j => (1 : 𝒪) ⊗ₜ[ℤ] q (X j)
  have int : θ.toRingHom.comp (map (Int.castRingHom 𝒪)) = Algebra.TensorProduct.includeRight.toRingHom.comp q := ringHom_ext' (RingHom.ext_int ..) (by simp [θ])
  have z : θ (a • f) = 0 := smul_eq_C_mul f a ▸ (Ideal.span_le (I := RingHom.ker θ)).2 (Set.image_subset_iff.2 fun g m => congr($int g).trans (by simp [hq g m])) h
  rw [map_smul] at z
  have {Q : Type} [CommRing Q] [Algebra 𝒪 Q] (p : MvPolynomial σ 𝒪 →ₐ[𝒪] Q) (r : B →+* Q) (hr : ∀ j, r (q (X j)) = p (X j)) : p f = 0 := by
    have : p = (Algebra.TensorProduct.lift (R := ℤ) (Algebra.ofId 𝒪 Q) r.toIntAlgHom fun _ _ => .all ..).comp θ := algHom_ext (by simp [θ, hr])
    simp [this, (Module.Flat.isSMulRegular_of_nonZeroDivisors n).right_eq_zero_of_smul z]
  exact Ideal.Quotient.eq_zero_iff_mem.1 (this (Ideal.Quotient.mkₐ ..) r hr)

theorem exists_pure [Finite σ] (s : Set (MvPolynomial σ ℤ)) : ∃ D : ℤ, D ≠ 0 ∧ ∀ (𝒪 K : Type) [CommRing 𝒪] [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K],
    IsUnit (D : 𝒪) → ∀ f, map (algebraMap 𝒪 K) f ∈ ideal K s → f ∈ ideal 𝒪 s := by
  let N := (ideal ℚ s).comap (map (Int.castRingHom ℚ))
  obtain ⟨t, ht⟩ := IsNoetherian.noetherian N
  choose d n hd using fun f : t => exists_multiple (ht.le (Submodule.subset_span f.2))
  refine ⟨∏ f, d f, Finset.prod_ne_zero_iff.2 fun f _ => n f, fun 𝒪 K _ _ _ _ u f m => ?_⟩
  have le : N ≤ (ideal 𝒪 s).comap (map (Int.castRingHom 𝒪)) := ht.ge.trans (Ideal.span_le.2 fun f m => by
    rw [Int.cast_prod, IsUnit.prod_univ_iff] at u
    refine (Ideal.unit_mul_mem_iff_mem (ideal 𝒪 s) ((u ⟨f, m⟩).map C)).1 ?_
    simpa [Ideal.map_span, ideal] using Ideal.mem_map_of_mem (map (Int.castRingHom 𝒪)) (hd ⟨f, m⟩))
  let := algebraMvPolynomial (σ := σ) (R := 𝒪) (S := K)
  obtain ⟨_, ⟨a, r, rfl⟩, h⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff ((nonZeroDivisors 𝒪).map (C (σ := σ))) (MvPolynomial σ K) (ideal 𝒪 s) f).1
    ((map_ideal (algebraMap 𝒪 K)).ge m)
  have : Module.IsTorsionFree ℤ (_ ⧸ N) := .of_smul_eq_zero fun d => Ideal.Quotient.mk_surjective.forall.2 fun f z => or_iff_not_imp_left.2 fun n => by
    rw [← map_zsmul] at z
    rw [Ideal.Quotient.eq_zero_iff_mem] at z ⊢
    exact (Ideal.unit_mul_mem_iff_mem (ideal ℚ s) ((Int.cast_ne_zero.2 n).isUnit.map C)).1 (by simpa [N] using z)
  exact regular_of_flat (Ideal.Quotient.mk N) (Ideal.quotientMap _ _ le) (fun g m => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_image_of_mem _ m)))
    (by simp) r f h

theorem exists_int_point {ι : Type} [Finite ι] [CharZero K] (F : ι → MvPolynomial τ K) (h : ∀ i, ∃ x, eval x (F i) ≠ 0) :
    ∃ x : τ → ℤ, ∀ i, eval (R := K) (x ·) (F i) ≠ 0 := by
  have := Fintype.ofFinite ι
  by_contra! n
  obtain ⟨i, -, z⟩ := Finset.prod_eq_zero_iff.1 <| funext_set (p := ∏ i, F i) (q := 0) (fun _ => .range Int.cast)
    (fun _ => Set.infinite_range_of_injective Int.cast_injective) fun x m => by
      obtain ⟨x, rfl⟩ := (Set.range_piMap _).ge m
      rw [map_prod, map_zero]; exact (n x).elim fun i z => Finset.prod_eq_zero (Finset.mem_univ i) z
  simpa [z] using h i

variable [Fintype σ] [Fintype τ] [DecidableEq τ] {ν : τ → σ → ℤ}

theorem euler_mul {I : Ideal (MvPolynomial σ A)} {f : τ → _} {g h} (hf : ∀ l, f l ∈ I) (m : g ∈ I) (a) :
    h * (a * g) - ∑ l, f l * deriv ν l (a * g) ∈ I ^ 2 ↔ a * (h * g - ∑ l, f l * deriv ν l g) ∈ I ^ 2 := by
  rw [← Ideal.add_mem_iff_left _ (sq I ▸ Ideal.mul_mem_mul m (sum_mem (t := .univ) fun l _ => I.mul_mem_right (deriv ν l a) (hf l)))]
  congr! 1; simp [mul_add, Finset.sum_add_distrib, mul_left_comm (f _), ← Finset.mul_sum]; ring

theorem euler_span {I : Ideal (MvPolynomial σ A)} {f : τ → _} {t : Set _} {g h} (hf : ∀ l, f l ∈ I) (le : .span t ≤ I)
    (e : ∀ g ∈ t, h * g - ∑ l, f l * deriv ν l g ∈ I ^ 2) (m : g ∈ Ideal.span t) : h * g - ∑ l, f l * deriv ν l g ∈ I ^ 2 := by
  induction m using Submodule.span_induction with
  | mem g m => exact e g m
  | zero => simp
  | add _ _ _ _ a b => convert add_mem a b using 1; simp [mul_add, Finset.sum_add_distrib]; ring
  | smul a _ m b => exact (euler_mul hf (le m) a).2 (Ideal.mul_mem_left _ _ b)

theorem chart_map {I : Ideal (MvPolynomial σ A)} {h} (e : A →+* B) : h ∈ chart ν I → map e h ∈ chart ν (I.map (map e)) := fun ⟨f, a, b, c⟩ =>
  have m (l) := Ideal.mem_map_of_mem (map e) (a l)
  ⟨_, m, fun k l => by simpa [deriv_map, apply_ite (map e)] using Ideal.mem_map_of_mem (map e) (b k l), fun _ => euler_span m le_rfl
    (Set.forall_mem_image.2 fun g k => by simpa [deriv_map, Ideal.map_pow] using Ideal.mem_map_of_mem (map e) (c g k))⟩

theorem det_mem_chart {I : Ideal (MvPolynomial σ A)} {f : τ → _} {u} (hf : ∀ l, f l ∈ I) (hu : ∀ g ∈ I, u * g ∈ Ideal.span (.range f)) :
    u * (Matrix.of fun l k => deriv ν l (f k)).det ∈ chart ν I := by
  set M := Matrix.of fun l k => deriv ν l (f k)
  have m (l) : ∑ k, M.adjugate k l * f k ∈ I := sum_mem fun k _ => I.mul_mem_left _ (hf k)
  refine ⟨_, fun l => I.mul_mem_left u (m l), fun k l => ?_, fun g hg => ?_⟩
  · have := congr(Ideal.Quotient.mk I (u * $(M.mul_adjugate) l k))
    rw [← Ideal.Quotient.eq]
    simpa [Ideal.Quotient.eq_zero_iff_mem.2 (hf _), Matrix.mul_apply, Matrix.one_apply, M, mul_comm] using this
  have := (euler_mul m hg u).1 (euler_span (ν := ν) (h := M.det) m (Ideal.span_le.2 (Set.range_subset_iff.2 hf)) (Set.forall_mem_range.2 fun k => ?_) (hu g hg))
  · simpa only [mul_assoc, ← Finset.mul_sum, mul_sub] using this
  have := congr(Matrix.vecMul f $(M.adjugate_mul) k)
  rw [← Matrix.vecMul_vecMul, Matrix.vecMul_smul, Matrix.vecMul_one] at this
  simp only [mul_comm _ (f _)] 
  convert zero_mem (I ^ 2); exact sub_eq_zero.2 ((mul_comm ..).trans this.symm)

omit [Fintype τ] [DecidableEq τ] in
theorem deriv_eq (l) (f : MvPolynomial σ A) : deriv ν l f = ∑ j, ν l j • pderiv j f := by
  classical
  induction f using MvPolynomial.induction_on with
  | C => simp
  | add => simp [*, Finset.sum_add_distrib]
  | mul_X f j ih => rw [Derivation.leibniz, ih]; simp [deriv, Finset.sum_add_distrib, Pi.single_apply, Finset.mul_sum, mul_comm, mul_left_comm]

theorem exists_local {c} (fin : s.Finite) (sm : GaussianCohomology.Weil.SmoothEquations (map (Int.castRingHom ℚ) '' s) c) (x : σ → AlgebraicClosure ℚ) (ne : x ≠ 0)
    (on : ∀ f ∈ map (Int.castRingHom ℚ) '' s, aeval x f = 0) : ∃ (f : Fin c → MvPolynomial σ ℤ), (∀ k, f k ∈ s) ∧
      LinearIndependent (AlgebraicClosure ℚ) (fun k j => aeval x (pderiv j (f k))) ∧ ∃ u ∈ forms σ ℤ, aeval x u ≠ 0 ∧ ∀ g ∈ Ideal.span s, u * g ∈ Ideal.span (.range f) := by
  classical
  have ev (x : σ → AlgebraicClosure ℚ) (f) : aeval x (map (Int.castRingHom ℚ) f) = aeval x f := aeval_map_algebraMap ..
  have hom {f} (m : f ∈ s) : f ∈ forms σ ℤ := (sm.homogeneous _ ⟨f, m, rfl⟩).imp fun _ e => e.of_map Int.cast_injective
  obtain ⟨f', m, li, gen⟩ := sm.jacobian x ne on
  choose f m e using m
  obtain rfl := funext e
  have (g : s) : ∃ u ∈ forms σ ℤ, aeval x u ≠ 0 ∧ u * g ∈ Ideal.span (.range f) := by
    obtain ⟨u, n, k⟩ := gen _ ⟨g, g.2, rfl⟩
    obtain ⟨d, v, hd, e⟩ := exists_denominator (𝒪 := ℤ) u
    obtain ⟨d', hd', k⟩ := exists_multiple (s := .range f) (f := v * g) (by
      rw [map_mul, ideal, ← Set.range_comp, ← algebraMap_int_eq, e, mul_assoc]; exact Ideal.mul_mem_left _ _ k)
    have : aeval x (C d' * v) ≠ 0 := by rw [map_mul, ← ev _ v, ← algebraMap_int_eq, e]; simpa [hd', n] using hd
    rw [← sum_homogeneousComponent (C d' * v), map_sum] at this
    obtain ⟨i, -, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero this
    refine ⟨_, ⟨i, homogeneousComponent_isHomogeneous ..⟩, n, ?_⟩
    rw [mul_comm, ← component_mul (hom g.2).choose_spec, mul_comm, mul_assoc]
    exact component_mem (Set.range_subset_iff.2 fun k => hom (m k)) k _
  choose u a n k using this
  have := fin.fintype
  refine ⟨f, m, by simpa only [pderiv_map, ev] using li, ∏ g, u g, prod_mem fun g _ => a g, by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun g _ => n g, ?_⟩
  rw [← Ideal.span_singleton_mul_le_iff, Ideal.span_mul_span, Ideal.span_le]
  rintro _ ⟨_, rfl, g, m, rfl⟩
  exact Ideal.mem_of_dvd _ (mul_dvd_mul_right (Finset.dvd_prod_of_mem u (Finset.mem_univ (⟨g, m⟩ : s))) g) (k ⟨g, m⟩)

theorem exists_chart {c} (fin : s.Finite) (sm : GaussianCohomology.Weil.SmoothEquations (map (Int.castRingHom ℚ) '' s) c) {j₀} (reg : X j₀ ∈ regular (ideal ℚ s)) :
    ∃ ν : Fin c → σ → ℤ, ∃ h ∈ chart ν (.span s), h ∈ forms σ ℤ ∧ map (Int.castRingHom ℚ) h ∈ regular (ideal ℚ s) := by
  classical
  let Ω := AlgebraicClosure ℚ
  let ι := associatedPrimes (MvPolynomial σ ℚ) (_ ⧸ ideal ℚ s)
  have : Fintype ι := (associatedPrimes.finite ..).fintype
  have key (h) : h ∈ regular (ideal ℚ s) ↔ ∀ p : ι, h ∉ p.1 := by
    have := not_congr (Set.ext_iff.1 (biUnion_associatedPrimes_eq_compl_regular (MvPolynomial σ ℚ) (_ ⧸ ideal ℚ s)) h)
    exact (isSMulRegular_quotient_iff_mem_of_smul_mem ..).symm.trans (by simpa using this.symm)
  have ev (x : σ → Ω) (f) : aeval x (map (Int.castRingHom ℚ) f) = aeval x f := aeval_map_algebraMap ..
  have hom {f} (m : f ∈ s) : f ∈ forms σ ℤ := (sm.homogeneous _ ⟨f, m, rfl⟩).imp fun _ e => e.of_map Int.cast_injective
  have pt (p : ι) : ∃ x : σ → Ω, (∀ f ∈ p.1, aeval x f = 0) ∧ x j₀ ≠ 0 := by
    have := p.2.isPrime
    by_contra! n
    exact (key _).1 reg p ((IsPrime.vanishingIdeal_zeroLocus (K := Ω) p.1).le fun x h => (aeval_X ..).trans (n x h))
  choose x on ne using pt
  choose f m li u hu nu gen using fun p : ι => exists_local fin sm (x p) (fun z => ne p congr($z j₀)) fun f m => on p f (p.2.annihilator_le (by
    rw [Submodule.annihilator_top, Ideal.annihilator_quotient]; exact Ideal.subset_span m))
  obtain ⟨ν, hν⟩ := exists_int_point (fun p => (Matrix.of fun l k : Fin c => ∑ j, X (l, j) * C (aeval (x p) (pderiv j (f p k)))).det) fun p => by
    obtain ⟨B, e⟩ := (Matrix.of fun k j => aeval (x p) (pderiv j (f p k))).vecMulLinear.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (Matrix.vecMul_injective_iff.2 (li p)))
    refine ⟨fun q => B (fun j => if q.2 = j then 1 else 0) q.1, ?_⟩
    rw [RingHom.map_det]
    convert (Matrix.det_one (n := Fin c) (R := Ω)).trans_ne one_ne_zero
    ext l k
    have := congr($e (Pi.single k 1) l)
    rw [LinearMap.comp_apply, B.pi_apply_eq_sum_univ] at this
    simpa [Pi.single_apply, Matrix.one_apply, ↓eval_C, -map_aeval, mul_comm] using this
  have (p : ι) : ∃ h ∈ chart ν.curry (.span s), h ∈ forms σ ℤ ∧ aeval (x p) h ≠ 0 := by
    refine ⟨_, det_mem_chart (fun k => Ideal.subset_span (m p k)) (gen p), mul_mem (hu p) ?_, ?_⟩
    · choose n hn using fun k => hom (m p k)
      rw [Matrix.det_apply]
      refine ⟨∑ k, (n k - 1), .sum _ _ _ fun _ _ => zsmul_mem (K := homogeneousSubmodule ..) (IsHomogeneous.prod _ _ _ fun k _ => ?_) _⟩
      rw [Matrix.of_apply, deriv_eq]
      exact .sum _ _ _ fun _ _ => zsmul_mem (K := homogeneousSubmodule ..) (hn k).pderiv _
    · rw [map_mul]
      refine mul_ne_zero (nu p) ?_
      convert hν p
      rw [RingHom.map_det, AlgHom.map_det]; congr 1; ext; simp [deriv_eq, -map_aeval]
  choose h ch hh nh using this
  choose n hh using hh
  obtain ⟨a, ha⟩ := exists_int_point (fun p => ∑ q, X q * C (aeval (x p) (X j₀ ^ (∑ r, n r - n q) * h q))) fun p => ⟨Pi.single p 1, by simp [Pi.single_apply, ne, nh, -map_aeval]⟩
  refine ⟨ν.curry, ∑ q, a q • (X j₀ ^ (∑ r, n r - n q) * h q), sum_mem fun q _ => zsmul_mem (Ideal.mul_mem_left _ _ (ch q)) _,
    ⟨∑ r, n r, .sum _ _ _ fun q m => zsmul_mem (K := homogeneousSubmodule ..) ?_ _⟩, (key _).2 fun p m => ha p (by simpa [-map_aeval] using (ev ..).symm.trans (on p _ m))⟩
  exact Nat.sub_add_cancel (Finset.single_le_sum (f := n) (by simp) m) ▸ by simpa using (isHomogeneous_X_pow j₀ (∑ r, n r - n q)).mul (hh q)

end GaussianVarieties.Transfer
