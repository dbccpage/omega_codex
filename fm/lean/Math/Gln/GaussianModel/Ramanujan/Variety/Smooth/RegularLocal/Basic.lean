import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularLocal.EmbeddingDimension

namespace RamanujanBound.RegularLocal
open IsLocalRing RingTheory.Sequence Function
variable {R S : Type} [CommRing R] [CommRing S] {l : List R} {J : Ideal R}

variable (R) in
theorem dim_eq [IsRegularLocalRing R] : ringKrullDim R = embeddingDimension R := IsRegularLocalRing.spanFinrank_maximalIdeal.symm

theorem of_quotient [IsLocalRing R] [IsNoetherianRing R] (h : IsWeaklyRegular R l) (q : IsRegularLocalRing (R ⧸ Ideal.ofList l)) :
    IsRegularLocalRing R := by
  classical
  obtain ⟨s, c, e⟩ := exists_lift (Ideal.Quotient.mk_surjective (I := .ofList l))
  refine .of_spanFinrank_maximalIdeal_le R ?_
  rw [← ringKrullDim_add_length_eq_ringKrullDim_of_isRegular l (.of_isWeaklyRegular_of_mem_maximalIdeal R (ofList_le.1 (le_of_quotient _)) h),
    dim_eq, ← Nat.cast_add, Nat.cast_le]
  exact (embeddingDim_le_card (s := s ∪ l.toFinset) (by simpa [Ideal.span_union] using e)).trans
    ((Finset.card_union_le ..).trans (add_le_add c l.toFinset_card_le))

instance instIsRegularLocalRingQuotientIdealMaximalIdeal [IsLocalRing R] : IsRegularLocalRing (R ⧸ maximalIdeal R) := inferInstanceAs (IsRegularLocalRing (ResidueField R))

variable [IsRegularLocalRing R]

theorem quotient_singleton {x : R} (h : x ∈ maximalIdeal R) (n : x ∉ maximalIdeal R ^ 2) : IsRegularLocalRing (R ⧸ Ideal.span {x}) := by
  have := isLocalRing_quotient ((Ideal.span_singleton_le_iff_mem _).2 h)
  refine .of_spanFinrank_maximalIdeal_le _ (ENat.WithBot.add_le_add_one_right_iff.1 (le_trans ?_ (Ideal.height_le_ringKrullDim_quotient_add_one h)))
  rw [maximalIdeal_height_eq_ringKrullDim, dim_eq R]
  exact_mod_cast embeddingDim_lt_of_surjective Ideal.Quotient.mk_surjective (Ideal.Quotient.mk_singleton_self x) n

instance (priority := 90) isDomain (R : Type) [CommRing R] [IsRegularLocalRing R] : IsDomain R := by
  induction e : embeddingDimension R using Nat.strong_induction_on generalizing R with | _ n ih => ?_
  suffices (⊥ : Ideal R).IsPrime from .of_bot_isPrime R
  by_cases b : maximalIdeal R = ⊥
  · rw [← b]; infer_instance
  obtain ⟨x, m, m2, h⟩ := exists_notMem b (minimalPrimes.finite_of_isNoetherianRing R) (fun _ h => h.isPrime) fun h => b <| embeddingDim_eq_zero_iff.1 <| by
    have := dim_eq R
    rw [← maximalIdeal_height_eq_ringKrullDim, Ideal.height_eq_zero_iff.2 h] at this
    exact_mod_cast this.symm
  have := quotient_singleton m m2
  have := (Ideal.Quotient.isDomain_iff_prime _).1 <|
    ih _ (e ▸ embeddingDim_lt_of_surjective Ideal.Quotient.mk_surjective (Ideal.Quotient.mk_singleton_self x) m2) (R ⧸ Ideal.span {x}) rfl
  obtain ⟨P, hP, le⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ Ideal.span {x})
  suffices P ≤ ⊥ from le_bot_iff.1 this ▸ hP.isPrime
  refine nakayama fun a ha => ?_
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 (le ha)
  exact Ideal.mem_sup_right (Ideal.mul_mem_mul m ((hP.isPrime.mem_or_mem ha).resolve_left (h P hP)))

theorem injective_of_ker_le [IsRegularLocalRing S] {f : R →+* S} (hf : Surjective f) (h : RingHom.ker f ≤ maximalIdeal R ^ 2) : Injective f := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => by_contra fun n => ?_
  have d := ringKrullDim_succ_le_of_surjective f hf (mem_nonZeroDivisors_of_ne_zero n) ha
  obtain ⟨s, c, e⟩ := exists_lift hf
  have := embeddingDim_le_card (s := s) (le_antisymm (le_sup_left.trans e.le) (nakayama (e.ge.trans (sup_le_sup_left (h.trans (pow_two _).le) _))))
  rw [dim_eq, dim_eq] at d
  norm_cast at d
  omega

theorem mk_mem_sq [IsLocalRing (R ⧸ J)] {a : R} : Ideal.Quotient.mk J a ∈ maximalIdeal (R ⧸ J) ^ 2 ↔ a ∈ J ⊔ maximalIdeal R ^ 2 := by
  rw [← map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective, ← Ideal.map_pow, Ideal.mem_quotient_iff_mem_sup, sup_comm]

theorem Params.quotient (h : Params l) : IsRegularLocalRing (R ⧸ Ideal.ofList l) := by
  induction h with
  | nil => rw [Ideal.ofList_nil]; exact .of_ringEquiv (RingEquiv.quotientBot R).symm
  | @snoc l a _ m n ih =>
    have := quotient_singleton ((map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective).le (Ideal.mem_map_of_mem _ m)) (mt mk_mem_sq.1 n)
    rw [← Set.image_singleton, ← Ideal.map_span] at this
    rw [ofList_snoc]
    exact .of_ringEquiv (DoubleQuot.quotQuotEquivQuotSup _ _)

theorem Params.isWeaklyRegular (h : Params l) : IsWeaklyRegular R l := by
  induction h with
  | nil => exact .nil ..
  | @snoc l a h m n ih =>
    have := h.quotient
    refine isWeaklyRegular_snoc.2 ⟨ih, fun b => ?_⟩
    simp only [smul_eq_mul, Ideal.mul_top]
    exact fun e => (((Ideal.Quotient.isDomain_iff_prime _).1 (isDomain _)).mem_or_mem e).resolve_left fun e => n (Ideal.mem_sup_left e)

theorem Params.dim (h : Params l) : ringKrullDim (R ⧸ Ideal.ofList l) + l.length = ringKrullDim R :=
  ringKrullDim_add_length_eq_ringKrullDim_of_isRegular l (.of_isWeaklyRegular_of_mem_maximalIdeal R h.mem h.isWeaklyRegular)

theorem Params.length (h : Params l) (e : .ofList l = maximalIdeal R) : l.length = ringKrullDim R := by
  rw [← h.dim, e, show ringKrullDim (R ⧸ maximalIdeal R) = 0 from ringKrullDim_eq_zero_of_field (ResidueField R), zero_add]

theorem exists_params [IsRegularLocalRing (R ⧸ J)] {ι : Type*} (v : ι → R) (e : .span (.range v) = J) :
    ∃ l : List ι, Params (l.map v) ∧ .ofList (l.map v) = J := by
  obtain ⟨l, p, le, sq⟩ := exists_params_le v e (le_of_quotient J)
  have := p.quotient
  have i := injective_of_ker_le (Ideal.Quotient.factor_surjective le) <| Ideal.Quotient.mk_surjective.forall.2 fun a ha =>
    mk_mem_sq.2 (sq (Ideal.Quotient.eq_zero_iff_mem.1 ha))
  exact ⟨l, p, le_antisymm le fun a ha => Ideal.Quotient.eq_zero_iff_mem.1 (i (Ideal.Quotient.eq_zero_iff_mem.2 ha))⟩

theorem quotient_iff (n : J ≠ ⊤) : IsRegularLocalRing (R ⧸ J) ↔ J ⊓ maximalIdeal R ^ 2 ≤ maximalIdeal R * J := by
  have e : Ideal.span (.range (Subtype.val : J → R)) = J := by simp
  refine ⟨fun _ => ?_, fun h => ?_⟩
  · obtain ⟨l, p, e⟩ := exists_params _ e
    simpa only [e] using p.inf_le
  · obtain ⟨l, p, le, sq⟩ := exists_params_le _ e (le_maximalIdeal n)
    have := p.quotient
    rwa [le_antisymm le (nakayama ?_)] at this
    refine (le_inf sq le_rfl).trans ?_
    rw [sup_inf_assoc_of_le _ le, inf_comm]
    exact sup_le_sup_left h _

variable (R) in
theorem exists_isWeaklyRegular : ∃ l : List R, IsWeaklyRegular R l ∧ .ofList l = maximalIdeal R ∧ l.length = ringKrullDim R := by
  obtain ⟨l, p, e⟩ := exists_params (J := maximalIdeal R) (Subtype.val : maximalIdeal R → R) (by rw [Subtype.range_coe_subtype]; exact Ideal.span_eq (maximalIdeal R))
  exact ⟨_, p.isWeaklyRegular, e, p.length e⟩

end RamanujanBound.RegularLocal
