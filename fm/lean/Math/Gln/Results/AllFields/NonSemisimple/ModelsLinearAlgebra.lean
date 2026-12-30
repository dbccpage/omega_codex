import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.SolubleDescent

set_option autoImplicit false

open Polynomial Matrix

namespace SectionsAndComplements.Close.Gs.Models
variable {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} {E : IntermediateField ℚ ℂ}

theorem esymm_mem {m : Multiset ℂ} (h : ∀ k, (m.map (· ^ k)).sum ∈ E) (k : ℕ) : m.esymm k ∈ E := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep m
  have e : (Quot.mk _ l : Multiset ℂ) = Finset.univ.val.map l.get := by rw [Fin.univ_val_map, List.ofFn_get]; rfl
  rw [e] at h ⊢
  induction k using Nat.strong_induction_on with | _ k ih
  rcases k.eq_zero_or_pos with rfl | pos
  · simp [Multiset.esymm]
  have N := congrArg (MvPolynomial.aeval l.get) (MvPolynomial.mul_esymm_eq_sum (Fin l.length) ℚ k)
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.psum, MvPolynomial.aeval_X] at N
  rw [(eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.2 pos.ne')).2 N]
  have s (a : ℕ) : (-1 : ℂ) ^ a ∈ E := pow_mem (neg_mem E.one_mem) a
  refine mul_mem (inv_mem (natCast_mem E k)) (mul_mem (s _) (sum_mem fun a ha => mul_mem (mul_mem (s _) (ih _ (Finset.mem_filter.1 ha).2)) ?_))
  have := h a.2
  rwa [Multiset.map_map] at this

theorem exists_charpoly (h : ∀ k, (M ^ k).trace ∈ E) : ∃ χ : E[X], χ.map (algebraMap E ℂ) = M.charpoly ∧ χ.natDegree = n ∧ χ.Monic := by
  have := lifts_and_natDegree_eq_and_monic (f := algebraMap E ℂ) ((lifts_iff_coeff_lifts _).2 fun k => ?_) M.charpoly_monic
  · rwa [charpoly_natDegree_eq_dim, Fintype.card_fin] at this
  refine ⟨⟨M.charpoly.coeff k, ?_⟩, rfl⟩
  rcases le_or_gt k M.charpoly.natDegree with le | lt
  · rw [coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits _) le, M.charpoly_monic.leadingCoeff, one_mul]
    exact mul_mem (pow_mem (neg_mem E.one_mem) _) (esymm_mem (fun k => AutomorphicRepresentationsGL.tr_pow M k ▸ h k) _)
  · rw [coeff_eq_zero_of_natDegree_lt lt]
    exact E.zero_mem

theorem aeval_lin {F : Type} [Field F] [Algebra F ℂ] (r : F[X]) : aeval M.mulVecLin (r.map (algebraMap F ℂ)) = toLinAlgEquiv' (R := ℂ) (aeval M r) := by
  rw [← aeval_map_algebraMap ℂ M r, ← aeval_algHom_apply]
  rfl

theorem isSemisimple {F : Type} [Field F] [Algebra F ℂ] {r : F[X]} (s : r.Separable) (z : aeval M r = 0) : Module.End.IsSemisimple M.mulVecLin :=
  Module.End.isSemisimple_of_squarefree_aeval_eq_zero (s.map (f := algebraMap F ℂ)).squarefree (by rw [aeval_lin, z, map_zero])

theorem exists_separable [FiniteDimensional ℚ E] (h : ∀ k, (M ^ k).trace ∈ E) (s : Module.End.IsSemisimple M.mulVecLin) : ∃ r : ℚ[X], r.Separable ∧ aeval M r = 0 := by
  obtain ⟨χ, e, -, mon⟩ := exists_charpoly h
  obtain ⟨g, mon, z⟩ : IsIntegral ℚ M := isIntegral_trans (A := E) M ⟨χ, mon, by rw [← aeval_def, ← aeval_map_algebraMap ℂ, e, aeval_self_charpoly]⟩
  obtain ⟨r, k, sq, -, c, d⟩ := exists_squarefree_dvd_pow_of_ne_zero mon.ne_zero
  refine ⟨r, PerfectField.separable_iff_squarefree.2 sq, (map_eq_zero_iff _ (toLinAlgEquiv' (R := ℂ)).injective).1 ?_⟩
  refine Module.End.eq_zero_of_isNilpotent_isSemisimple (IsNilpotent.map ⟨k, ?_⟩ _) (aeval_lin (M := M) r ▸ s.aeval _)
  rw [← map_pow, d, map_mul, aeval_def, z, zero_mul]

theorem exists_semisimple (h : ∀ k, (M ^ k).trace ∈ E) : ∃ S : Matrix (Fin n) (Fin n) E,
    (S.map (algebraMap E ℂ)).charpoly = M.charpoly ∧ Module.End.IsSemisimple (S.map (algebraMap E ℂ)).mulVecLin := by
  obtain ⟨χ, e, rfl, mon⟩ := exists_charpoly h
  obtain ⟨r, k, sq, -, c, d⟩ := exists_squarefree_dvd_pow_of_ne_zero mon.ne_zero
  rw [← PerfectField.separable_iff_squarefree] at sq
  have z : aeval (AdjoinRoot.root χ) (r ^ k) = 0 := by rw [d, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
  obtain ⟨a, b, o⟩ : IsCoprime (r ^ k) (derivative r) := sq.pow_left
  obtain ⟨s, ⟨nil, z⟩, -⟩ := existsUnique_nilpotent_sub_and_aeval_eq_zero (x := AdjoinRoot.root χ) (P := r) ⟨k, by rw [← map_pow, z]⟩
    (.of_mul_eq_one_right (aeval _ b) (by simpa only [map_add, map_mul, map_one, z, mul_zero, zero_add] using congrArg (aeval (AdjoinRoot.root χ)) o))
  let p := AdjoinRoot.powerBasis mon.ne_zero
  let f : AdjoinRoot χ →ₐ[E] Matrix (Fin χ.natDegree) (Fin χ.natDegree) ℂ := (Algebra.ofId E ℂ).mapMatrix.comp (Algebra.leftMulMatrix p.basis)
  have e' : (f (.root χ)).charpoly = M.charpoly :=
    (charpoly_map _ (algebraMap E ℂ)).trans ((congrArg _ ((charpoly_leftMulMatrix p).trans (AdjoinRoot.minpoly_powerBasis_gen_of_monic mon))).trans e)
  refine ⟨Algebra.leftMulMatrix p.basis s, ?_, isSemisimple (M := f s) sq (by rw [aeval_algHom_apply, z, map_zero])⟩
  rw [← e', AutomorphicRepresentationsGL.charpoly_eq_polyOf_roots, AutomorphicRepresentationsGL.charpoly_eq_polyOf_roots (f _)]
  refine congrArg _ (AutomorphicRepresentationsGL.psum_inj fun j => ?_)
  obtain ⟨t, ht⟩ := sub_dvd_pow_sub_pow (AdjoinRoot.root χ) s j
  have := (isNilpotent_trace_of_isNilpotent (((Commute.all _ t).isNilpotent_mul_right nil).map f)).eq_zero
  rw [← ht, map_sub, trace_sub, map_pow, map_pow, sub_eq_zero, AutomorphicRepresentationsGL.tr_pow, AutomorphicRepresentationsGL.tr_pow] at this
  exact this.symm

theorem trace_zpow {a b : (Matrix (Fin n) (Fin n) ℂ)ˣ} (e : a.val.charpoly = b.val.charpoly) (d : ℤ) :
    (∃ p : ℂ[X], (a ^ d).val = aeval a.val p) ∧ (a ^ d).val.trace = (b ^ d).val.trace := by
  have t (p : ℂ[X]) : (aeval a.val p).trace = (aeval b.val p).trace := by
    induction p using Polynomial.induction_on' with
    | add p q u v => rw [map_add, map_add, trace_add, trace_add, u, v]
    | monomial k c => simp only [aeval_monomial, ← Algebra.smul_def, trace_smul, AutomorphicRepresentationsGL.tr_pow, e]
  obtain ⟨u, v, o⟩ : IsCoprime X b.val.charpoly := (irreducible_X.coprime_iff_not_dvd).2 fun h =>
    b.isUnit.map detMonoidHom |>.ne_zero (by rw [coe_detMonoidHom, det_eq_sign_charpoly_coeff, X_dvd_iff.1 h, mul_zero])
  have i (c : (Matrix (Fin n) (Fin n) ℂ)ˣ) (h : c.val.charpoly = b.val.charpoly) : c⁻¹.val = aeval c.val u := Units.inv_eq_of_mul_eq_one_left (by
    simpa only [map_add, map_mul, map_one, aeval_X, ← h, aeval_self_charpoly, mul_zero, add_zero] using congrArg (aeval c.val) o)
  obtain ⟨p, u, v⟩ : ∃ p : ℂ[X], (a ^ d).val = aeval a.val p ∧ (b ^ d).val = aeval b.val p := by
    obtain ⟨k, rfl | rfl⟩ := d.eq_nat_or_neg
    · exact ⟨X ^ k, by simp, by simp⟩
    · exact ⟨u ^ k, by rw [_root_.zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, i a e, map_pow],
        by rw [_root_.zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, i b rfl, map_pow]⟩
  exact ⟨⟨p, u⟩, by rw [u, v, t]⟩

theorem exists_inverse (Y : Matrix (Fin n) (Fin n) ℂ) : ∃ G, Y * G * Y = Y := by
  obtain ⟨a, ha⟩ := (toLin' Y).rangeRestrict.exists_rightInverse_of_surjective (toLin' Y).range_rangeRestrict
  obtain ⟨b, hb⟩ := (LinearMap.range (toLin' Y)).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  refine ⟨LinearMap.toMatrix' (a ∘ₗ b), toLin'.injective (LinearMap.ext fun v => ?_)⟩
  rw [toLin'_mul, toLin'_mul, toLin'_toMatrix']
  exact (congrArg (fun y => toLin' Y (a y)) (LinearMap.congr_fun hb ⟨_, v, rfl⟩)).trans (congrArg Subtype.val (LinearMap.congr_fun ha ⟨_, v, rfl⟩))

theorem trOn_range {Y G : Matrix (Fin n) (Fin n) ℂ} {c : ℂ} (g : Y * G * Y = Y) (h : M * Y = c • (Y * M)) :
    WeilDeligneTheory.trOn M (LinearMap.range Y.mulVecLin) = (M * Y * G).trace := by
  have s (v) : (M * Y) *ᵥ v ∈ LinearMap.range Y.mulVecLin := ⟨c • M *ᵥ v, by rw [h, map_smul, smul_mulVec, ← mulVec_mulVec]; rfl⟩
  rw [WeilDeligneTheory.trOn, dite_eq_left fun _ ⟨v, e⟩ => e ▸ (mulVec_mulVec v M Y ▸ s v :), ← trace_toLin'_eq,
    ← LinearMap.trace_restrict_eq_of_forall_mem (LinearMap.range Y.mulVecLin) _ fun v => by rw [toLin'_apply, ← mulVec_mulVec]; exact s _]
  refine congrArg _ (LinearMap.ext fun ⟨_, v, e⟩ => Subtype.ext ?_)
  subst e
  change M *ᵥ Y *ᵥ v = (M * Y * G) *ᵥ Y *ᵥ v
  rw [mulVec_mulVec, mulVec_mulVec, mul_assoc M, mul_assoc M, g]

theorem trOn_integral {r : ℚ[X]} (ne : r ≠ 0) (z : aeval M r = 0) (S) : IsIntegral ℚ (WeilDeligneTheory.trOn M S) := by
  rw [WeilDeligneTheory.trOn]
  split_ifs with h
  · rw [Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
    refine IsIntegral.multiset_sum fun a ha => IsAlgebraic.isIntegral ⟨r, ne, ?_⟩
    obtain ⟨v, hv⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ a).2 (isRoot_of_mem_roots ha)).exists_hasEigenvector
    have w : Module.End.HasEigenvector M.mulVecLin a v.1 :=
      ⟨Module.End.mem_eigenspace_iff.2 (congrArg Subtype.val hv.apply_eq_smul), fun e => hv.2 (Subtype.ext e)⟩
    have := Module.End.aeval_apply_of_hasEigenvector (p := r.map (algebraMap ℚ ℂ)) w
    rw [aeval_lin, z, map_zero, eval_map_algebraMap] at this
    exact (smul_eq_zero_iff_left w.2).1 this.symm
  · exact isIntegral_zero

theorem nullstellensatz (K A : Type) [Field K] [IsAlgClosed K] [CommRing A] [Nontrivial A] [Algebra K A] [Algebra.FiniteType K A] : Nonempty (A →ₐ[K] K) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing K (A ⧸ m)
  exact ⟨(IsAlgClosed.lift : A ⧸ m →ₐ[K] K).comp (Ideal.Quotient.mkₐ K m)⟩

theorem exists_point {T : Set ℂ} (fin : T.Finite) : ∃ (A : Subalgebra ℚ ℂ) (s : A →ₐ[ℚ] ℂ), T ⊆ A ∧ ∀ a, IsIntegral ℚ (s a) ∧ (IsIntegral ℚ a.1 → s a = a) := by
  let K := algebraicClosure ℚ ℂ
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ
  let A := Algebra.adjoin K T
  have : Algebra.FiniteType K A := .adjoin_of_finite fin
  obtain ⟨s⟩ := nullstellensatz K A
  exact ⟨A.restrictScalars ℚ, ((algebraMap K ℂ).comp s.toRingHom).toRatAlgHom, Algebra.subset_adjoin (R := K), fun a =>
    ⟨mem_algebraicClosure_iff'.1 (s a).2, fun h => congrArg Subtype.val (s.commutes ⟨a.1, mem_algebraicClosure_iff'.2 h⟩)⟩⟩

end SectionsAndComplements.Close.Gs.Models
