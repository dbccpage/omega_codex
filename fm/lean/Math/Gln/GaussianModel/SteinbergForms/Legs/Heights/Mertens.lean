import Gln.GaussianModel.Foundations.Hecke.Defs
import Gln.GaussianModel.RankTwo.Lattices.PrimeSums
import Gln.GaussianModel.SteinbergForms.Legs.Heights.ReductionsAtInfinity

noncomputable section
namespace SteinbergForms.Legs.Heights
open Abelian NumberField Module Finset
open GaussianFoundations.Ideles (Place pnorm)
open scoped nonZeroDivisors

variable {k M : Type} [Field k] [NumberField k] [Field M] [NumberField M] {p : ℕ}

open mixedEmbedding in
variable (M) in
theorem exists_minkowski : ∃ C ≥ (1 : ℝ), ∀ I : Ideal (𝓞 M), I ≠ ⊥ → ∀ R > (0 : ℝ), I.absNorm ≤ R ^ finrank ℚ M →
    ∃ b ∈ I, b ≠ 0 ∧ ∀ e : M →+* ℂ, ‖e b‖ ≤ C * R := by
  classical
  obtain ⟨C, h⟩ := ENNReal.exists_nat_gt (minkowskiBound_lt_top M 1).ne
  have c : 0 < C := by exact_mod_cast pos_of_gt h
  refine ⟨C, mod_cast c, fun I n R r l => ?_⟩
  lift R to NNReal using r.le
  obtain ⟨_, ⟨b, m, rfl⟩, z, k⟩ := exists_ne_zero_mem_ideal_lt M (FractionalIdeal.mk0 M ⟨I, mem_nonZeroDivisors_of_ne_zero n⟩) (f := fun _ => C * R) <| calc
    _ = I.absNorm * minkowskiBound M 1 := by
      rw [minkowskiBound, minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis, volume_fundamentalDomain_fractionalIdealLatticeBasis]
      simp [FractionalIdeal.coeIdeal_absNorm, mul_assoc]
    _ < I.absNorm * C := ENNReal.mul_lt_mul_right (by simpa [Ideal.absNorm_eq_zero_iff]) (by simp) h
    _ ≤ _ := by
      rw [convexBodyLT_volume, prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, mul_pow]
      have l : (I.absNorm : NNReal) ≤ R ^ finrank ℚ M := mod_cast l
      have : (I.absNorm * C : NNReal) ≤ convexBodyLTFactor M * (C ^ finrank ℚ M * R ^ finrank ℚ M) := by
        grw [← one_le_convexBodyLTFactor M, ← l, ← le_self_pow₀ (Nat.one_le_cast.2 c) finrank_pos.ne', one_mul, mul_comm]
      exact_mod_cast this
  exact ⟨b, m, by simpa using z, fun e => by simpa using (k (.mk e)).le⟩

variable (M p) in
def ofNorm : Finset (Place M) := ((Ideal.finite_setOfPred_absNorm_eq p).preimage (f := fun v : Place M => v.asIdeal) fun _ _ _ _ => IsDedekindDomain.HeightOneSpectrum.ext).toFinset

@[simp] theorem mem_ofNorm {v} : v ∈ ofNorm M p ↔ pnorm v = p := Set.Finite.mem_toFinset _

theorem pnorm_eq_iff (prime : p.Prime) {v : Place M} : pnorm v = p ↔ (p : 𝓞 M) ∈ v.asIdeal ∧ ∀ x, x ^ p - x ∈ v.asIdeal := by
  classical
  let I := v.asIdeal
  let _ := Ideal.Quotient.field I
  have : Finite (𝓞 M ⧸ I) := I.finiteQuotientOfFreeOfNeBot v.ne_bot
  let _ := Fintype.ofFinite (𝓞 M ⧸ I)
  have e : pnorm v = Fintype.card (𝓞 M ⧸ I) := Nat.card_eq_fintype_card (α := 𝓞 M ⧸ I)
  refine ⟨fun h => ⟨h ▸ I.absNorm_mem, fun x => Ideal.Quotient.eq.1 (by rw [map_pow, ← h, e, FiniteField.pow_card])⟩, fun ⟨m, h⟩ => e.trans (le_antisymm ?_ ?_)⟩
  · rw [← FiniteField.X_pow_card_sub_X_natDegree_eq (𝓞 M ⧸ I) prime.one_lt]
    refine Polynomial.card_le_degree_of_subset_roots fun x _ => (Polynomial.mem_roots (FiniteField.X_pow_card_sub_X_ne_zero _ prime.one_lt)).2 ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    simpa using Ideal.Quotient.eq_zero_iff_mem.2 (h x)
  have := Fact.mk prime
  rw [← addOrderOf_eq_prime (x := (1 : 𝓞 M ⧸ I)) (p := p) (by simpa using Ideal.Quotient.eq_zero_iff_mem.2 m) one_ne_zero]; exact addOrderOf_le_card_univ

variable (M) in
theorem mertens : ∃ C, ∀ x ≥ (1 : ℝ), |∑ p ∈ Nat.primesLE ⌊x⌋₊, #(ofNorm M p) * (Real.log p / p) - Real.log x| ≤ C := by
  classical
  obtain ⟨C, -, h⟩ := RankTwoForms.Lattices.PrimeSums.mertens (v := Subtype.val (p := fun v : Place M => (pnorm v).Prime)) Subtype.val_injective
    (Set.finite_empty.subset fun v h => h.2 ⟨⟨v, h.1⟩, rfl⟩) (S := fun x => ((Nat.primesLE ⌊x⌋₊).biUnion (ofNorm M)).subtype _)
    fun x v => by simp [Nat.mem_primesLE, v.2, Nat.le_floor_iff' v.2.ne_zero]
  refine ⟨C, fun x l => le_of_eq_of_le ?_ (h x l)⟩
  erw [sum_subtype_of_mem (fun v : Place M => Real.log (pnorm v) / pnorm v) (by simp [Nat.mem_primesLE])]
  rw [sum_biUnion fun _ _ _ _ n => disjoint_left.2 fun _ a b => n ((mem_ofNorm.1 a).symm.trans (mem_ofNorm.1 b))]
  congr! 3; rw [← nsmul_eq_mul, sum_eq_card_nsmul]; simp +contextual

theorem mem_prod_ofNorm {x} : x ∈ ∏ v ∈ ofNorm M p, v.asIdeal ↔ ∀ v : Place M, pnorm v = p → x ∈ v.asIdeal := by
  rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime fun v _ w _ n => v.isCoprime_of_ne w n]; simp

theorem absNorm_prod_ofNorm : (∏ v ∈ ofNorm M p, v.asIdeal).absNorm = p ^ #(ofNorm M p) := by rw [map_prod]; exact prod_eq_pow_card fun _ => mem_ofNorm.1

theorem prod_ofNorm_le (prime : p.Prime) {I : Ideal (𝓞 M)} (m : (p : 𝓞 M) ∈ I) (h : ∀ x, x ^ p - x ∈ I) : ∏ v ∈ ofNorm M p, v.asIdeal ≤ I := by
  rw [← ((I.isRadical_iff_pow_one_lt p prime.one_lt).2 fun x k => by simpa using I.sub_mem k (h x)).radical, Ideal.radical_eq_sInf]
  exact le_sInf fun J ⟨l, q⟩ x k => mem_prod_ofNorm.1 k ⟨J, q, fun e => by simpa [e, prime.ne_zero] using l m⟩ ((pnorm_eq_iff prime).2 ⟨l m, fun x => l (h x)⟩)

variable [Algebra k M]

theorem exists_bad (prime : p.Prime) : ∏ v ∈ ofNorm M p, v.asIdeal ∣ (∏ v ∈ ofNorm k p, v.asIdeal).map (algebraMap _ (𝓞 M)) := by
  refine Ideal.dvd_iff_le.2 (Ideal.map_le_iff_le_comap.2 fun x m => mem_prod_ofNorm.2 fun v e => ?_)
  obtain ⟨a, b⟩ := (pnorm_eq_iff prime).1 e
  have a : (p : 𝓞 k) ∈ v.asIdeal.comap (algebraMap _ _) := by simpa
  exact mem_prod_ofNorm.1 m ⟨v.asIdeal.comap (algebraMap _ _), inferInstance, fun e => by simp [e, prime.ne_zero] at a⟩
    ((pnorm_eq_iff prime).2 ⟨a, fun x => by simpa using b _⟩)

open Polynomial in
theorem exists_different {τ σ : M →+* Qbar} (n : σ ≠ τ) (e : ∀ x : k, σ (algebraMap k M x) = τ (algebraMap k M x)) : ∃ Δ : 𝓞 M, Δ ≠ 0 ∧
    ∀ p : ℕ, p.Prime → ∀ I, (∏ v ∈ ofNorm k p, v.asIdeal).map (algebraMap _ (𝓞 M)) = (∏ v ∈ ofNorm M p, v.asIdeal) * I →
      ∀ y : Qbar, IsIntegral ℤ (p * y) → (∀ x : 𝓞 M, IsIntegral ℤ ((τ x ^ p - σ x) * y)) → ∀ a ∈ I, IsIntegral ℤ (τ a * (τ Δ * y)) := by
  obtain ⟨m, ne⟩ : ∃ m : 𝓞 M, σ m ≠ τ m := by contrapose! n; exact IsFractionRing.ringHom_ext (A := 𝓞 M) n
  obtain ⟨f, monic, root⟩ := RingOfIntegers.isIntegral m
  obtain ⟨g, eq, z⟩ := (f.map (algebraMap ℤ (𝓞 M))).exists_eq_pow_rootMultiplicity_mul_and_not_dvd (monic.map _).ne_zero m
  refine ⟨g.eval m, fun h => z (dvd_iff_isRoot.2 h), fun p prime I fac y py h a mem => ?_⟩
  let J : Ideal (𝓞 Qbar) := ⟨⟨⟨{x | IsIntegral ℤ (x * y)}, fun a b => by simpa [add_mul] using IsIntegral.add a b⟩, by simpa using isIntegral_zero⟩,
    fun c x a => show IsIntegral ℤ (c * x * y : Qbar) by rw [mul_assoc]; exact .mul (by convert! RingOfIntegers.isIntegral_coe c) a⟩
  let t := RingOfIntegers.mapRingHom τ
  let s := RingOfIntegers.mapRingHom σ
  have h (x) : t x ^ p - s x ∈ J := h x
  have one : g.eval (m ^ p) ∈ J.comap t := by
    have z : f.eval₂ (algebraMap ℤ _) (s m) = 0 := by rw [RingHom.ext_int (algebraMap ℤ _) (s.comp (algebraMap ℤ _)), ← hom_eval₂, root, map_zero]
    rw [RingHom.ext_int (algebraMap ℤ _) (t.comp (algebraMap ℤ _)), ← eval₂_map, eq, eval₂_mul, eval₂_pow, eval₂_sub, eval₂_X, eval₂_C] at z
    have z := (mul_eq_zero.1 z).resolve_left (pow_ne_zero _ (sub_ne_zero.2 fun e => ne congr(($e : Qbar))))
    have := J.mem_of_dvd (sub_dvd_eval_sub _ _ (g.map t)) (h m)
    rwa [eval_map, eval_map, z, sub_zero, ← map_pow, eval₂_at_apply] at this
  have two : (g.eval (m ^ p) - g.eval m) * a ∈ J.comap t := by
    refine (fac ▸ Ideal.map_le_iff_le_comap.2 (prod_ofNorm_le prime ?_ fun x => ?_) : _ * I ≤ J.comap t)
      (Ideal.mul_mem_mul (mem_prod_ofNorm.2 fun v e => Ideal.mem_of_dvd _ (sub_dvd_eval_sub ..) (((pnorm_eq_iff prime).1 e).2 m)) mem)
    · simp only [Ideal.mem_comap, map_natCast]; exact py
    simp only [Ideal.mem_comap, map_sub, map_pow]; convert h (algebraMap _ _ x) using 2; exact RingOfIntegers.ext (e x).symm
  have := sub_mem (Ideal.mul_mem_right a _ one) two
  rw [← sub_mul, sub_sub_cancel, mul_comm, Ideal.mem_comap, map_mul] at this
  rw [← mul_assoc]; exact this

variable (k) in
theorem exists_sharp (τ : M →+* Qbar) : ∃ C ≥ 1, ∀ r ≥ (1 : ℝ), ∃ β : Qbar, β ≠ 0 ∧ IsIntegral ℤ β ∧
    (∀ e : Qbar →+* ℂ, ‖e β‖ ≤ C * r ^ ((finrank ℚ k : ℝ)⁻¹ - (finrank ℚ M : ℝ)⁻¹)) ∧
    ∀ p : ℕ, p.Prime → p ≤ r → ∀ σ ≠ τ, (∀ x : k, σ (algebraMap k M x) = τ (algebraMap k M x)) →
      ∀ y : Qbar, IsIntegral ℤ (p * y) → (∀ x : 𝓞 M, IsIntegral ℤ ((τ x ^ p - σ x) * y)) → IsIntegral ℤ (β ^ p * y) := by
  classical
  choose Δ Δ0 diff using fun σ : {σ // σ ≠ τ ∧ ∀ x : k, σ (algebraMap k M x) = τ (algebraMap k M x)} => exists_different σ.2.1 σ.2.2
  choose! I fac using fun p (h : Nat.Prime p) => exists_bad (k := k) (M := M) h
  obtain ⟨C, C1, mink⟩ := exists_minkowski M
  obtain ⟨D, D1, house⟩ := exists_house (∏ σ, τ (Δ σ))
  obtain ⟨a, upper⟩ := mertens k
  obtain ⟨c, lower⟩ := mertens M
  have int (x : 𝓞 M) : IsIntegral ℤ (τ x) := (RingOfIntegers.isIntegral_coe x).map τ.toIntAlgHom
  have : 0 < finrank ℚ M := finrank_pos
  have : 0 < finrank k M := finrank_pos
  have : 0 < finrank ℚ k := finrank_pos
  have norm {p : ℕ} (h : p.Prime) : (I p).absNorm = Real.exp ((finrank k M * #(ofNorm k p) - #(ofNorm M p)) * Real.log p) := by
    have e := congr((($(fac p h)).absNorm : ℝ))
    have z : (0 : ℝ) < p := mod_cast h.pos
    rw [Ideal.absNorm_algebraMap, map_mul, absNorm_prod_ofNorm, absNorm_prod_ofNorm, ← IsFractionRing.finrank_eq (𝓞 k) k (𝓞 M) M] at e
    simp only [sub_mul, mul_assoc, Real.exp_sub, Real.exp_nat_mul, Real.exp_log z]; push_cast at e; rw [e]; field
  refine ⟨D * C * .exp |(finrank k M * a + c) / finrank ℚ M|, by bound, fun r r1 => ?_⟩
  obtain ⟨j, j0, dvd⟩ : ∃ j > 0, ∀ p ∈ Nat.primesLE ⌊r⌋₊, p ∣ j :=
    ⟨_, ⌊r⌋₊.factorial_pos, fun p m => Nat.dvd_factorial (Nat.mem_primesLE.1 m).2.pos (Nat.mem_primesLE.1 m).1⟩
  have total : (∏ p ∈ Nat.primesLE ⌊r⌋₊, I p ^ (j / p)).absNorm = Real.exp (j * (finrank k M * ∑ p ∈ Nat.primesLE ⌊r⌋₊, #(ofNorm k p) * (Real.log p / p) -
      ∑ p ∈ Nat.primesLE ⌊r⌋₊, #(ofNorm M p) * (Real.log p / p))) := by
    rw [map_prod, Nat.cast_prod, mul_sum, ← sum_sub_distrib, mul_sum, Real.exp_sum]
    refine prod_congr rfl fun p m => ?_
    rw [map_pow, Nat.cast_pow, norm (Nat.mem_primesLE.1 m).2, ← Real.exp_nat_mul, Nat.cast_div_charZero (dvd p m)]; ring_nf
  obtain ⟨b, mem, b0, small⟩ := mink (∏ p ∈ Nat.primesLE ⌊r⌋₊, I p ^ (j / p)) (fun z => by rw [z] at total; simpa using total.symm)
    ((.exp |(finrank k M * a + c) / finrank ℚ M| * r ^ ((finrank ℚ k : ℝ)⁻¹ - (finrank ℚ M : ℝ)⁻¹)) ^ j) (by positivity) <| by
      grw [total, ← le_abs_self, sub_le_iff_le_add.1 (abs_le.1 (upper r r1)).2, ← le_sub_iff_add_le.1 (abs_le.1 (lower r r1)).1]
      rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← finrank_mul_finrank ℚ k M, Real.exp_le_exp]
      apply le_of_eq; push_cast; field
  obtain ⟨β, root⟩ := IsAlgClosed.exists_pow_nat_eq (τ b) j0
  have all (s) : IsIntegral ℤ (∏ σ ∈ s, τ (Δ σ)) := .prod _ fun _ _ => int _
  refine ⟨(∏ σ, τ (Δ σ)) * β, mul_ne_zero (by simp [prod_eq_zero_iff, Δ0]) fun z => by simpa [z, j0.ne', b0] using root.symm,
    (all _).mul (.of_pow j0 (root ▸ int b)), fun e => ?_, fun p prime le σ n same y py h => ?_⟩
  · rw [map_mul, norm_mul, mul_assoc, mul_assoc]; gcongr; · exact house e
    refine le_of_pow_le_pow_left₀ j0.ne' (by positivity) ?_
    grw [← norm_pow, ← map_pow, root, mul_pow, ← le_self_pow₀ C1 j0.ne']; exact small (e.comp τ)
  have m := Nat.mem_primesLE.2 ⟨Nat.le_floor le, prime⟩
  have key (t : ℕ) : ∀ b ∈ I p ^ t, IsIntegral ℤ (τ b * (τ (Δ ⟨σ, n, same⟩) * y) ^ t) := by
    induction t with
    | zero => simpa using int
    | succ t ih =>
      rw [pow_succ]
      refine fun b m => Submodule.mul_induction_on m (fun a x b z => ?_) fun _ _ a b => by simpa [add_mul] using a.add b
      convert (ih a x).mul (diff ⟨σ, n, same⟩ p prime _ (fac p prime) y py h b z) using 1; simp; ring
  have key := key (j / p) b (Ideal.le_of_dvd (dvd_prod_of_mem (fun p => I p ^ (j / p)) m) mem)
  rw [← root, ← Nat.mul_div_cancel' (dvd p m), pow_mul, Nat.mul_div_cancel' (dvd p m), ← mul_pow] at key
  convert (((all univ).pow (p - 1)).mul (all (univ.erase ⟨σ, n, same⟩))).mul (key.of_pow (Nat.div_pos (Nat.le_of_dvd j0 (dvd p m)) prime.pos)) using 1
  rw [mul_pow, ← pow_sub_one_mul prime.ne_zero, ← prod_erase_mul univ _ (mem_univ ⟨σ, n, same⟩)]; ring

end SteinbergForms.Legs.Heights
