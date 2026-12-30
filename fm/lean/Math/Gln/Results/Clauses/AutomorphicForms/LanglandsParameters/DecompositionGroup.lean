import Mathlib

set_option autoImplicit false

open NumberField Polynomial Topology

namespace MainClauses.ArithmeticGeometry.Param
variable {p : ℕ} [hp : Fact p.Prime] (ι : AlgebraicClosure ℚ →+* PadicAlgCl p)

theorem norm_of_integral {y : PadicAlgCl p} (h : IsIntegral ℤ y) : ‖y‖ ≤ 1 := by
  have := (Valuation.integer.integers (Valued.v : Valuation (PadicAlgCl p) NNReal)).mem_of_integral (x := y) h.tower_top
  rw [Valuation.mem_integer_iff] at this
  exact_mod_cast this

theorem norm_int (a : 𝓞 (AlgebraicClosure ℚ)) : ‖ι a‖ ≤ 1 :=
  norm_of_integral (map_isIntegral_int ι a.isIntegral_coe)

theorem norm_prime : ‖(p : PadicAlgCl p)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']
  exact Padic.norm_p_lt_one

theorem norm_aut (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (x) : ‖σ x‖ = ‖x‖ := (spectralNorm_eq_of_equiv σ x).symm

theorem pow_le_norm_prod {ε : ℝ} (e : 0 ≤ ε) (s : Multiset (PadicAlgCl p)) (h : ∀ y ∈ s, ε ≤ ‖y‖) : ε ^ s.card ≤ ‖s.prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, Multiset.prod_cons, norm_mul, pow_succ']
    exact mul_le_mul (h a (by simp)) (ih fun y k => h y (by simp [k])) (by positivity) (norm_nonneg _)

theorem approx {x : PadicAlgCl p} (hx : ‖x‖ ≤ 1) {ε : ℝ} (e : 0 < ε) : ∃ a : 𝓞 (AlgebraicClosure ℚ), ‖x - ι a‖ < ε := by
  have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) x)
  have hc := (spectralValue_le_one_iff hm).1 hx
  have h0 := minpoly.aeval ℚ_[p] x
  generalize minpoly ℚ_[p] x = f at hm hc h0
  rw [hm.as_sum] at h0
  generalize f.natDegree = n at h0
  have : ∀ i, ∃ m : ℤ, ‖(m : ℚ_[p]) - f.coeff i‖ < ε ^ n / 2 := fun i => by
    obtain ⟨c, hcv⟩ : ∃ c : ℤ_[p], (c : ℚ_[p]) = f.coeff i := ⟨⟨f.coeff i, hc i⟩, rfl⟩
    obtain ⟨m, h⟩ := PadicInt.denseRange_intCast.exists_dist_lt c (show 0 < ε ^ n / 2 by positivity)
    refine ⟨m, ?_⟩
    rwa [dist_eq_norm', PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_intCast, hcv] at h
  choose m hm' using this
  have dl : (∑ i : Fin n, C (m i) * X ^ (i : ℕ) : ℤ[X]).degree < n := degree_sum_fin_lt _
  set g : ℤ[X] := X ^ n + ∑ i : Fin n, C (m i) * X ^ (i : ℕ) with hg
  have gm : g.Monic := monic_X_pow_add dl
  have gd : g.natDegree = n := by
    rw [hg, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  have gx : ‖g.eval₂ (Int.castRingHom _) x‖ ≤ ε ^ n / 2 := by
    have : g.eval₂ (Int.castRingHom _) x = ∑ i : Fin n, algebraMap ℚ_[p] (PadicAlgCl p) ((m i : ℚ_[p]) - f.coeff i) * x ^ (i : ℕ) := by
      rw [Finset.sum_range] at h0
      simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C] at h0
      simp only [hg, eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul, eval₂_C, map_sub, sub_mul, Finset.sum_sub_distrib, map_intCast, Int.coe_castRingHom]
      linear_combination h0
    rw [this]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
    rw [norm_mul, norm_algebraMap', norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans (hm' i).le
  have sp := IsAlgClosed.splits (g.map (Int.castRingHom (AlgebraicClosure ℚ)))
  have Gm := gm.map (Int.castRingHom (AlgebraicClosure ℚ))
  have pr := congrArg (eval₂RingHom ι x) (sp.eq_prod_roots_of_monic Gm)
  rw [map_multiset_prod, Multiset.map_map, coe_eval₂RingHom, eval₂_map, RingHom.ext_int (ι.comp _) (Int.castRingHom _)] at pr
  by_contra! H
  rw [pr] at gx
  have := pow_le_norm_prod e.le _ (fun y hy => ?_) |>.trans gx
  · rw [Multiset.card_map, ← sp.natDegree_eq_card_roots, gm.natDegree_map, gd] at this
    linarith [pow_pos e n]
  · obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hy
    have : IsIntegral ℤ r := ⟨g, gm, by
      rw [RingHom.ext_int (algebraMap ℤ _) (Int.castRingHom _)]; simpa [eval_map] using (mem_roots Gm.ne_zero).1 hr⟩
    have k : ε ≤ ‖x - ι r‖ := H ⟨r, this⟩
    simpa using k

theorem eq_one_of_fixes {τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p} (h : ∀ a, τ (ι a) = ι a) : τ = 1 := by
  have k : ∀ x, ‖x‖ ≤ 1 → τ x = x := fun x hx => by
    refine eq_of_forall_dist_le fun ε e => ?_
    obtain ⟨a, ha⟩ := approx ι hx e
    refine (IsUltrametricDist.dist_triangle_max _ (ι a) _).trans (max_le ?_ ?_)
    · rw [dist_eq_norm, ← h, ← map_sub, norm_aut]; exact ha.le
    · rw [dist_eq_norm']; exact ha.le
  ext x
  rcases le_total ‖x‖ 1 with l | l
  · exact k x l
  · simpa using k x⁻¹ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ l)

theorem exists_finset {W : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)} (h : W ∈ 𝓝 1) :
    ∃ a : AlgebraicClosure ℚ, ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, σ a = a → σ ∈ W := by
  obtain ⟨E, _, hE⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 h
  let b := Field.powerBasisOfFiniteOfSeparable ℚ E
  refine ⟨b.gen, fun σ k => hE ?_⟩
  have : σ.toAlgHom.comp E.val = E.val := b.algHom_ext k
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => DFunLike.congr_fun this ⟨x, hx⟩

theorem exists_res : ∃ r : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) →* (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
    Continuous r ∧ ∀ τ a, ι (r τ a) = τ (ι a) := by
  have : ∀ τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, ∀ a, ι (σ a) = τ (ι a) := fun τ => by
    letI := ι.toAlgebra
    haveI : IsScalarTower ℚ (AlgebraicClosure ℚ) (PadicAlgCl p) := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    let t : PadicAlgCl p ≃ₐ[ℚ] PadicAlgCl p := AlgEquiv.ofRingEquiv (f := τ.toRingEquiv) fun x => by simp
    exact ⟨t.restrictNormal _, fun a => t.restrictNormal_commutes _ a⟩
  choose r hr using this
  let R := MonoidHom.mk' r fun s t => AlgEquiv.ext fun a => ι.injective (by simp [hr])
  refine ⟨R, continuous_of_continuousAt_one R fun W hW => ?_, hr⟩
  rw [map_one] at hW
  obtain ⟨a, ha⟩ := exists_finset hW
  refine Filter.mem_map.2 <| Filter.mem_of_superset ((stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) (ι a)).mem_nhds (one_mem _)) fun τ h => ha _ (ι.injective ?_)
  exact (hr τ a).trans h

theorem exists_fix {V : Set (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} (h : V ∈ 𝓝 1) :
    ∃ a, ∀ τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, τ (ι a) = ι a → τ ∈ V := by
  obtain ⟨r, c, hr⟩ := exists_res ι
  have i : Function.Injective r := (injective_iff_map_eq_one r).2 fun τ k => eq_one_of_fixes ι fun a => by rw [← hr, k]; rfl
  rw [(c.isClosedEmbedding i).isInducing.nhds_eq_comap, map_one] at h
  obtain ⟨W, hW, k⟩ := h
  obtain ⟨a, ha⟩ := exists_finset hW
  exact ⟨a, fun τ t => k (ha _ (ι.injective ((hr τ a).trans t)))⟩

def primeOf : Ideal (𝓞 (AlgebraicClosure ℚ)) where
  carrier := {a | ‖ι a‖ < 1}
  zero_mem' := by simp
  add_mem' {a b} h k := by
    simp only [Set.mem_setOf_eq, map_add] at h k ⊢
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h k)
  smul_mem' c a h := by
    simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul, norm_mul] at h ⊢
    exact mul_lt_one_of_nonneg_of_lt_one_right (norm_int ι c) (norm_nonneg _) h

theorem mem_primeOf {a : 𝓞 (AlgebraicClosure ℚ)} : a ∈ primeOf ι ↔ ‖ι a‖ < 1 := Iff.rfl

theorem prime_mem : (p : 𝓞 (AlgebraicClosure ℚ)) ∈ primeOf ι := by
  rw [mem_primeOf]; simpa using norm_prime (p := p)

theorem primeOf_max : (primeOf ι).IsMaximal := by
  refine Ideal.isMaximal_iff.2 ⟨by simp [mem_primeOf], fun J a le h k => ?_⟩
  have n : ‖ι a‖ = 1 := le_antisymm (norm_int ι a) (not_lt.1 h)
  have z : ι a ≠ 0 := by intro z; simp [z] at n
  obtain ⟨b, hb⟩ := approx ι (x := (ι a)⁻¹) (by simp [n]) one_pos
  have : 1 - a * b ∈ primeOf ι := by
    rw [mem_primeOf]
    have : ι ((1 - a * b : 𝓞 (AlgebraicClosure ℚ)) : AlgebraicClosure ℚ) = ι a * ((ι a)⁻¹ - ι b) := by
      rw [mul_sub, mul_inv_cancel₀ z]; simp
    rwa [this, norm_mul, n, one_mul]
  simpa using J.add_mem (le this) (J.mul_mem_right b k)

theorem lt_one_of_eq {κ : AlgebraicClosure ℚ →+* PadicAlgCl p} (h : primeOf ι = primeOf κ) {y} (hy : ‖ι y‖ < 1) : ‖κ y‖ < 1 := by
  let K := IntermediateField.adjoin ℚ {y}
  haveI : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)
  haveI : NumberField K := ⟨⟩
  let f : 𝓞 K →+* 𝓞 (AlgebraicClosure ℚ) := RingOfIntegers.mapRingHom K.val.toRingHom
  haveI := (primeOf_max ι).isPrime
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨(primeOf ι).comap f, inferInstance, fun z => by
    have : (p : 𝓞 K) ∈ (primeOf ι).comap f := by rw [Ideal.mem_comap, map_natCast]; exact prime_mem ι
    rw [z, Ideal.mem_bot, Nat.cast_eq_zero] at this
    exact hp.out.ne_zero this⟩
  obtain ⟨n, ⟨d, hd⟩, k⟩ := v.exists_primeCompl_mul_eq_or_mul_eq (K := K) ⟨y, IntermediateField.mem_adjoin_simple_self ℚ y⟩
  have d1 : f d ∉ primeOf ι := hd
  have d2 : ‖κ (f d)‖ = 1 := le_antisymm (norm_int κ _) (not_lt.1 (h ▸ d1 : f d ∉ primeOf κ))
  have d3 : ‖ι (f d)‖ = 1 := le_antisymm (norm_int ι _) (not_lt.1 d1)
  rcases k with k | k
  · have k : y * f d = f n := congrArg Subtype.val k
    have : f n ∈ primeOf ι := by rw [mem_primeOf, ← k, map_mul, norm_mul, d3, mul_one]; exact hy
    rwa [h, mem_primeOf, ← k, map_mul, norm_mul, d2, mul_one] at this
  · have k : y * f n = f d := congrArg Subtype.val k
    rw [← k, map_mul, norm_mul] at d3
    exact absurd d3 (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hy (norm_int ι _)).ne

theorem exists_ext (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (h : primeOf ι = primeOf (ι.comp (σ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ))) :
    ∃ τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, ∀ a, τ (ι a) = ι (σ a) := by
  obtain ⟨r, c, hr⟩ := exists_res ι
  let H : ClosedSubgroup (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) := ⟨r.range, (isCompact_range c).isClosed⟩
  suffices σ ∈ H.1 by
    obtain ⟨τ, rfl⟩ := this
    exact ⟨τ, fun a => (hr τ a).symm⟩
  rw [← InfiniteGalois.fixingSubgroup_fixedField H, IntermediateField.mem_fixingSubgroup_iff]
  intro a ha
  rw [IntermediateField.mem_fixedField_iff] at ha
  obtain ⟨z, hz⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ_[p]) (ι a)).2 fun τ => by rw [← hr, ha _ ⟨τ, rfl⟩]
  refine ι.injective (eq_of_forall_dist_le fun ε e => ?_)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one e (norm_prime (p := p))
  have pos : 0 < ‖(p : PadicAlgCl p)‖ ^ k := pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.out.ne_zero)) _
  obtain ⟨q, hq⟩ := Padic.rat_dense p z pos
  rw [← norm_algebraMap' (PadicAlgCl p), map_sub, hz, map_ratCast] at hq
  have := lt_one_of_eq ι h (y := (a - q) / p ^ k) (by simpa [div_lt_one pos] using hq)
  have : ‖ι (σ a) - q‖ < ‖(p : PadicAlgCl p)‖ ^ k := by simpa [div_lt_one pos] using this
  refine (IsUltrametricDist.dist_triangle_max _ (q : PadicAlgCl p) _).trans (max_le ?_ ?_)
  · rw [dist_eq_norm]; linarith
  · rw [dist_eq_norm']; linarith

theorem not_frob {a b : ℕ} (l : a < b) : ∃ x : PadicAlgCl p, ‖x‖ ≤ 1 ∧ x ^ p ^ b - x ^ p ^ a = 1 := by
  have l' : p ^ a < p ^ b := Nat.pow_lt_pow_right hp.out.one_lt l
  have z : 0 < p ^ a := pow_pos hp.out.pos _
  have d : (X ^ p ^ a + C 1 : ℤ[X]).degree < (p ^ b : ℕ) := by rw [degree_X_pow_add_C z]; exact_mod_cast l'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_eval₂_eq_zero_of_injective (algebraMap ℤ (PadicAlgCl p)) (RingHom.injective_int _) (X ^ p ^ b - (X ^ p ^ a + C 1)) (by
    rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
    exact_mod_cast (z.trans l').ne')
  refine ⟨x, norm_of_integral ⟨_, monic_X_pow_sub d, hx⟩, ?_⟩
  simp only [eval₂_sub, eval₂_add, eval₂_X_pow, map_one, eval₂_one] at hx
  linear_combination hx

end MainClauses.ArithmeticGeometry.Param
