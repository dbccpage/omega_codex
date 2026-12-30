import Gln.GaussianModel.Ramanujan.Tube.WittVectors.DigitFiltration

noncomputable section
namespace RamanujanBound.Witt
open IsLocalRing
variable {F : Local} {R : Type} [CommRing R] {ι : F.𝔽 →+* R} {x : Witt ι} {n : ℕ}

instance instNontrivial [Nontrivial R] : Nontrivial (Witt ι) := res.domain_nontrivial
instance instIsLocalRing [IsLocalRing R] : IsLocalRing (Witt ι) := res.domain_isLocalRing

section
variable [PerfectRing R F.p]

theorem isReduced_of_perfect (F : Local) [PerfectRing R F.p] : IsReduced R :=
  (isReduced_iff_pow_one_lt F.p F.p_prime.one_lt).2 fun _ h => (PerfectRing.bijective_frobenius (p := F.p)).1 (by simpa)

theorem pow_dvd_iff : ϖ ι ^ n ∣ x ↔ x ∈ tail ι n := by
  refine ⟨mem_tail_of_dvd, fun h => ?_⟩
  have s := (PerfectRing.bijective_frobenius (R := R) (p := F.p)).2.iterate n
  rw [pow_iterate] at s
  choose r e using s
  refine ⟨⟨fun i => r (x.coeff (i + n))⟩, ?_⟩
  ext i; rw [coeff_ϖ_pow_mul]; split_ifs with l
  · exact mem_tail.1 h i l
  · simp [e, Nat.sub_add_cancel (not_lt.1 l)]

theorem dvd_iff : ϖ ι ∣ x ↔ res x = 0 := by simpa [mem_tail_one] using pow_dvd_iff (x := x) (n := 1)

theorem ker_res : RingHom.ker (res (ι := ι)) = .span {ϖ ι} := by ext; simp [Ideal.mem_span_singleton, dvd_iff]

instance : IsAdicComplete (.span {ϖ ι}) (Witt ι) := by
  have e (n) : Ideal.span {ϖ ι} ^ n • ⊤ = tail ι n := by ext; simp [Ideal.span_singleton_pow, Ideal.mem_span_singleton, pow_dvd_iff]
  refine { haus' := ?_, prec' := ?_ } <;> simp only [e, SModEq.sub_mem]
  exacts [fun _ => eq_of_tail, fun x h => exists_limit fun n => sub_mem_comm_iff.1 (h n.le_succ)]

theorem σ_bijective : Function.Bijective (σ (ι := ι)) := by
  have s := (PerfectRing.bijective_frobenius (R := R) (p := F.p)).iterate F.f
  rw [pow_iterate] at s
  exact ⟨map_injective _ s.1, map_surjective _ s.2⟩
end

section
variable {k : Type} [Field k] [PerfectRing k F.p] {ι : F.𝔽 →+* k} {x : Witt ι}

theorem exists_eq_pow_mul (h : x ≠ 0) : ∃ (n : ℕ) (u : (Witt ι)ˣ), x = ϖ ι ^ n * u := by
  have : FiniteMultiplicity (ϖ ι) x := by
    by_contra k
    exact h (eq_of_tail fun n => by simpa using mem_tail_of_dvd (FiniteMultiplicity.not_iff_forall.1 k n))
  obtain ⟨u, e, k⟩ := this.exists_eq_pow_mul_and_not_dvd
  exact ⟨_, (isUnit_iff.2 (Ne.isUnit (mt dvd_iff.2 k))).unit, e⟩

instance instIsDomain : IsDomain (Witt ι) := by
  have : NoZeroDivisors (Witt ι) := ⟨fun {x y} e => or_iff_not_imp_left.2 fun h => by
    obtain ⟨n, u, rfl⟩ := exists_eq_pow_mul h
    exact ((isRegular_ϖ.pow n).mul u.isRegular).left (by simpa using e)⟩
  exact NoZeroDivisors.to_isDomain _

theorem irreducible_ϖ : Irreducible (ϖ ι) := Prime.irreducible ⟨isRegular_ϖ.ne_zero, by simp [isUnit_iff], by simp [dvd_iff]⟩

instance : IsDiscreteValuationRing (Witt ι) := .ofHasUnitMulPowIrreducibleFactorization ⟨ϖ ι, irreducible_ϖ, fun h =>
  let ⟨n, u, e⟩ := exists_eq_pow_mul h; ⟨n, u, e.symm⟩⟩

theorem maximalIdeal_eq : maximalIdeal (Witt ι) = .span {ϖ ι} := irreducible_ϖ.maximalIdeal_eq
end

theorem algebraMap_injective [IsReduced R] [Nontrivial R] : Function.Injective (algebraMap F.O (Witt ι)) := by
  refine (injective_iff_map_eq_zero _).2 fun c h => by_contra fun k => ?_
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible k (irreducible_unif F.O)
  rw [map_mul, map_pow] at h
  exact ((u.isUnit.map _).isRegular.mul (isRegular_ϖ.pow n)).ne_zero h

instance : IsAdicComplete (maximalIdeal F.O) F.O := by
  let I := maximalIdeal ℤ_[F.p]
  have c : IsPrecomplete (I.map (algebraMap _ F.O)) F.O := by
    rw [IsPrecomplete.map_algebraMap_iff, ← AdicCompletion.of_surjective_iff]
    intro x
    obtain ⟨t, rfl⟩ := AdicCompletion.ofTensorProduct_surjective_of_finite I F.O x
    induction t with
    | add _ _ h h' => obtain ⟨⟨a, h⟩, b, h'⟩ := And.intro h h'; exact ⟨a + b, by simp [h, h']⟩
    | tmul a x =>
      obtain ⟨a, rfl⟩ := AdicCompletion.of_surjective I _ a
      exact ⟨a • x, by rw [AdicCompletion.ofTensorProduct_tmul, map_smul]; exact (algebraMap_smul (AdicCompletion I ℤ_[F.p]) a _).symm⟩
  have e : I.map (algebraMap _ F.O) = .span {(F.p : F.O)} := by simp [I, PadicInt.maximalIdeal_eq_span_p, Ideal.map_span]
  obtain ⟨d, h⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible (s := .span {(F.p : F.O)}) (by simp) (irreducible_unif F.O)
  have pos : 0 < d := Nat.pos_of_ne_zero fun z =>
    (irreducible_unif F.O).not_isUnit (isUnit_of_dvd_unit F.ϖ_dvd_p (by simpa [z] using h))
  rw [e, h, ← Ideal.span_singleton_pow, ← (irreducible_unif F.O).maximalIdeal_eq] at c
  refine { prec' := fun x k => ?_ }
  obtain ⟨y, l⟩ := c.prec (f := fun n => x (d * n)) fun l => by rw [← pow_mul]; exact k (Nat.mul_le_mul_left _ l)
  refine ⟨y, fun n => (k (Nat.le_mul_of_pos_left n pos)).trans ((l n).mono (Submodule.smul_mono_left ?_))⟩
  exact Ideal.pow_right_mono (Ideal.pow_le_self pos.ne') _

theorem algebraMap_surjective : Function.Surjective (algebraMap F.O (Witt (.id F.𝔽))) := by
  have : PerfectRing F.𝔽 F.p := .ofFiniteOfIsReduced _ _
  have e : (maximalIdeal F.O).map (algebraMap _ (Witt (.id F.𝔽))) = .span {ϖ _} := by
    simp [(irreducible_unif F.O).maximalIdeal_eq, Ideal.map_span]
  have : IsHausdorff ((maximalIdeal F.O).map (algebraMap _ (Witt (.id F.𝔽)))) (Witt (.id F.𝔽)) := by rw [e]; infer_instance
  refine surjective_of_mk_map_comp_surjective (I := maximalIdeal F.O) _ ?_
  rintro ⟨x⟩
  obtain ⟨c, h⟩ := residue_surjective (res x)
  exact ⟨c, Ideal.Quotient.eq.2 (by simp [e, ← ker_res, h])⟩

theorem σ_eq_self [IsDomain R] : σ x = x ↔ ∃ c, algebraMap F.O _ c = x := by
  refine ⟨fun h => ?_, by rintro ⟨c, rfl⟩; simp⟩
  have (i : ℕ) : ∃ c, ι c = x.coeff i := by
    have := Fintype.ofFinite F.𝔽
    have q : Fintype.card F.𝔽 = F.q := Fintype.card_eq_nat_card
    refine Polynomial.Splits.mem_range_of_isRoot ?_ (FiniteField.X_pow_card_sub_X_ne_zero F.𝔽 (Fintype.one_lt_card (α := F.𝔽))) ?_
    · rw [Polynomial.splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X, FiniteField.X_pow_card_sub_X_natDegree_eq _ Fintype.one_lt_card]; rfl
    · simpa [q, sub_eq_zero] using congr(($h).coeff i)
  choose c e using this
  obtain ⟨a, k⟩ := algebraMap_surjective ⟨c⟩
  exact ⟨a, by rw [← (map (ι := .id _) ι fun _ => rfl).commutes, k]; ext; exact e _⟩

end RamanujanBound.Witt
