import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularLocal.Basic
import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularLocal.Presentations

namespace RamanujanBound.RegularLocal
open IsLocalRing CategoryTheory RingTheory.Sequence
variable {R : Type} [CommRing R] {l : List R}

theorem hasProjectiveDimensionLE [IsRegularLocalRing R] {n : ℕ} (h : ringKrullDim R ≤ n) (M : ModuleCat.{0} R) :
    HasProjectiveDimensionLE M n := by
  obtain ⟨l, r, e, d⟩ := exists_isWeaklyRegular R
  have := hasProjectiveDimensionLE_of_finite (fun M _ _ _ => projectiveDimensionAtMost_of_isWeaklyRegular (l := []) r e (.nil R M)) M
  exact hasProjectiveDimensionLT_of_ge M (l.length + 1) _ (Nat.succ_le_succ (Nat.cast_le.1 (d.trans_le h)))

theorem isWeaklyRegular_of_dim [IsRegularLocalRing R] (m : ∀ a ∈ l, a ∈ maximalIdeal R)
    (h : ringKrullDim (R ⧸ Ideal.ofList l) + l.length ≤ ringKrullDim R) : IsWeaklyRegular R l := by
  obtain ⟨t, r, e, d⟩ := exists_isWeaklyRegular R
  exact Depth.isWeaklyRegular ⟨t, rfl, ofList_le.1 e.le, r⟩ bot_le m (by rwa [bot_sup_eq, d])

theorem isWeaklyRegular [IsRegularLocalRing R] (m : ∀ a ∈ l, a ∈ maximalIdeal R) (h : l.length ≤ (Ideal.ofList l).height) :
    IsWeaklyRegular R l := by
  have := isLocalRing_quotient (ofList_le.2 m)
  obtain ⟨n, e⟩ := exists_dim (R ⧸ Ideal.ofList l)
  exact isWeaklyRegular_of_dim m (by rw [e]; exact add_le_dim h e.ge)

theorem of_projectiveDimensionAtMost_residueField [IsLocalRing R] [IsNoetherianRing R] {n : ℕ} (h : ProjectiveDimensionAtMost R (R ⧸ maximalIdeal R) n) : IsRegularLocalRing R := by
  have base {R : Type} [CommRing R] [IsLocalRing R] (_ : Module.Free R (R ⧸ maximalIdeal R)) : maximalIdeal R = ⊥ := by
    rw [← Ideal.annihilator_quotient (I := maximalIdeal R), Module.annihilator_eq_bot]; infer_instance
  have field {R : Type} [CommRing R] [IsLocalRing R] (b : maximalIdeal R = ⊥) : IsRegularLocalRing R :=
    .of_ringEquiv ((Ideal.quotEquivOfEq b).trans (.quotientBot R))
  induction n generalizing R with
  | zero =>
    have := projectiveDimensionAtMost_zero_iff.1 h
    have : Module.Flat R (R ⧸ maximalIdeal R) := .of_projective
    exact field (base Module.free_of_flat_of_isLocalRing)
  | succ n ih =>
    by_cases b : maximalIdeal R = ⊥
    · exact field b
    obtain ⟨x, m, m2, hx⟩ := exists_notMem b (associatedPrimes.finite R R) (fun _ h => h.isPrime) fun a => b <| base <| by
      obtain ⟨-, z, e⟩ := isAssociatedPrime_iff.1 a
      exact h.free (z := z) (fun z0 => (maximalIdeal R).one_notMem (by simp [e, z0])) (by simp [e, mul_comm])
    have r : IsSMulRegular R x := by_contra fun c => by
      obtain ⟨P, hP, m⟩ := Set.mem_iUnion₂.1 ((biUnion_associatedPrimes_eq_compl_regular R R).ge c)
      exact hx P hP m
    have := isLocalRing_quotient ((Ideal.span_singleton_le_iff_mem _).2 m)
    exact of_quotient ((isWeaklyRegular_singleton_iff ..).2 r) (by rw [Ideal.ofList_singleton]; exact ih (h.residue r m m2))

theorem localization [IsRegularLocalRing R] (P : Ideal R) [P.IsPrime] (S : Type) [CommRing S] [Algebra R S] [IsLocalization.AtPrime S P] :
    IsRegularLocalRing S := by
  have := IsLocalization.AtPrime.isLocalRing S P
  have := IsLocalization.isNoetherianRing P.primeCompl S inferInstance
  have := IsLocalization.flat S P.primeCompl
  have := ProjectiveDimensionAtMost.baseChange S (hasProjectiveDimensionLE (dim_eq R).le (.of R (R ⧸ P)))
  refine of_projectiveDimensionAtMost_residueField (n := embeddingDimension R) ?_
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P S]
  exact ModuleCat.hasProjectiveDimensionLE_of_linearEquiv (M := .of S (TensorProduct R S (R ⧸ P)))
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S P).symm.toLinearEquiv _

theorem atPrime_of_le {P Q : Ideal R} [P.IsPrime] [Q.IsPrime] (h : IsRegularLocalRing (Localization.AtPrime Q)) (le : P ≤ Q) :
    IsRegularLocalRing (Localization.AtPrime P) := by
  have d : Disjoint (Q.primeCompl : Set R) P := Set.disjoint_left.2 fun _ n m => n (le m)
  obtain ⟨q, _, rfl⟩ : ∃ q : Ideal (Localization.AtPrime Q), q.IsPrime ∧ q.comap (algebraMap R _) = P :=
    ⟨_, IsLocalization.isPrime_of_isPrime_disjoint Q.primeCompl _ P ‹_› d, IsLocalization.under_map_of_isPrime_disjoint Q.primeCompl _ ‹_› d⟩
  have := localization q (Localization.AtPrime q)
  exact .of_ringEquiv (IsLocalization.localizationLocalizationAtPrimeIsoLocalization Q.primeCompl q).symm.toRingEquiv

theorem atPrime_quotient_iff {J P : Ideal R} {q : Ideal (R ⧸ J)} [P.IsPrime] [q.IsPrime] (e : P = q.comap (Ideal.Quotient.mk J)) :
    IsRegularLocalRing (Localization.AtPrime q) ↔ IsRegularLocalRing (Localization.AtPrime P ⧸ J.map (algebraMap R (Localization.AtPrime P))) := by
  have : Algebra.algebraMapSubmonoid (R ⧸ J) P.primeCompl = q.primeCompl := by
    subst e; exact Submonoid.map_comap_eq_of_surjective (f := Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective q.primeCompl
  have : IsLocalization q.primeCompl (Localization.AtPrime P ⧸ J.map (algebraMap R (Localization.AtPrime P))) := by rw [← this]; infer_instance
  have i := (Localization.algEquiv q.primeCompl (Localization.AtPrime P ⧸ J.map (algebraMap R (Localization.AtPrime P)))).toRingEquiv
  exact ⟨fun _ => .of_ringEquiv i, fun _ => .of_ringEquiv i.symm⟩

theorem isWeaklyRegular_atPrime {P : Ideal R} [P.IsPrime] [IsRegularLocalRing (Localization.AtPrime P)] (m : ∀ a ∈ l, a ∈ P)
    (h : ∀ Q : Ideal R, Q.IsPrime → Q ≤ P → (∀ a ∈ l, a ∈ Q) → l.length ≤ Q.height) : IsWeaklyRegular (Localization.AtPrime P) l := by
  refine (isWeaklyRegular_map_algebraMap_iff (Localization.AtPrime P) _ l).1 <|
    isWeaklyRegular (List.forall_mem_map.2 fun a ha => (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P a).2 (m a ha)) ?_
  rw [List.length_map, Ideal.height_eq_inf_minimalPrimes]
  refine le_iInf₂ fun Q hQ => ?_
  have := hQ.isPrime
  rw [← IsLocalization.height_under P.primeCompl Q]
  exact h _ inferInstance (fun a ha => (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P a).1 (le_maximalIdeal this.ne_top ha))
    fun a ha => ofList_le.1 hQ.1.2 _ (List.mem_map_of_mem ha)

theorem of_formallySmooth (k : Type) [Field k] [Algebra k R] [IsLocalRing R] [Algebra.EssFiniteType k R] [Algebra.FormallySmooth k R] :
    IsRegularLocalRing R := by
  obtain ⟨P, _, _, f, s, _, _, _⟩ := exists_presentation k R
  have := (quotient_iff (RingHom.ker_ne_top f)).2 fun a ⟨h, sq⟩ => (formallySmooth_iff f s).1 ‹_› a h <| by
    refine Submodule.mul_induction_on (r := a) ((pow_two (maximalIdeal P)).le sq) (fun b hb c hc => ?_) fun _ _ p q => by simpa using add_mem p q
    rw [Derivation.leibniz]
    exact add_mem (Submodule.smul_mem_smul hb trivial) (Submodule.smul_mem_smul hc trivial)
  exact .of_ringEquiv (Ideal.quotientKerAlgEquivOfSurjective s).toRingEquiv

theorem formallySmooth_of_residueField (k : Type) [Field k] [Algebra k R] [IsRegularLocalRing R] [Algebra.EssFiniteType k R]
    [Algebra.FormallySmooth k (ResidueField R)] : Algebra.FormallySmooth k R := by
  obtain ⟨P, _, _, f, s, _, _, _⟩ := exists_presentation k R
  let g := (IsScalarTower.toAlgHom k R (ResidueField R)).comp f
  have t : Function.Surjective g := residue_surjective.comp s
  refine (formallySmooth_iff f s).2 fun a h d =>
    (quotient_iff (RingHom.ker_ne_top f)).1 (.of_ringEquiv (Ideal.quotientKerAlgEquivOfSurjective s).symm.toRingEquiv) ⟨h, ?_⟩
  have := (formallySmooth_iff g t).1 ‹_› a (by simp [g, h]) d
  rwa [eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective g t), ← pow_two] at this

theorem formallySmooth (k : Type) [Field k] [PerfectField k] [Algebra k R] [IsRegularLocalRing R] [Algebra.EssFiniteType k R] :
    Algebra.FormallySmooth k R :=
  have : Algebra.EssFiniteType k (ResidueField R) := .comp k R _
  formallySmooth_of_residueField k

variable (R) (S : Type) [CommRing S] [Algebra R S]

theorem of_flat [IsRegularLocalRing R] [IsLocalRing S] [IsNoetherianRing S] [Module.Flat R S]
    (h : IsRegularLocalRing (S ⧸ (maximalIdeal R).map (algebraMap R S))) : IsRegularLocalRing S := by
  obtain ⟨l, r, e, -⟩ := exists_isWeaklyRegular R
  exact of_quotient r.of_flat (by rwa [← Ideal.map_ofList, e])

theorem iff_of_flat [IsLocalRing R] [IsNoetherianRing R] [IsLocalRing S] [IsNoetherianRing S] [Module.Flat R S]
    (e : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S) : IsRegularLocalRing R ↔ IsRegularLocalRing S := by
  classical
  refine ⟨fun _ => of_flat R S (by rw [e]; infer_instance), fun _ => .of_spanFinrank_maximalIdeal_le R ?_⟩
  have : IsLocalHom (algebraMap R S) := ⟨fun a u => by_contra fun n => e.le (Ideal.mem_map_of_mem _ n) u⟩
  have : Module.FaithfullyFlat R S := .of_flat_of_isLocalHom
  obtain ⟨l, p, g⟩ := exists_params (J := maximalIdeal S) (algebraMap R S ∘ (Subtype.val : maximalIdeal R → R))
    (by rw [Set.range_comp, Subtype.range_coe_subtype]; exact e)
  have n := p.length g
  rw [← e, ← List.map_map, ← Ideal.map_ofList] at g
  have le := (embeddingDim_le_card (s := (l.map Subtype.val).toFinset) (by rw [List.coe_toFinset]; exact Ideal.map_injective_of_faithfullyFlat g)).trans
    (List.toFinset_card_le _)
  have d := Ideal.height_le_height_add_of_liesOver (maximalIdeal R) (maximalIdeal S)
  rw [e, Ideal.map_quotient_self, Ideal.height_bot, add_zero] at d
  rw [List.length_map] at n le
  rw [← maximalIdeal_height_eq_ringKrullDim] at n ⊢
  exact (Nat.cast_le.2 le).trans (n.trans_le (WithBot.coe_le_coe.2 d))

theorem flat [IsRegularLocalRing R] [IsRegularLocalRing S] [IsLocalHom (algebraMap R S)]
    (h : ringKrullDim (S ⧸ (maximalIdeal R).map (algebraMap R S)) + ringKrullDim R ≤ ringKrullDim S) : Module.Flat R S := by
  obtain ⟨l, -, e, d⟩ := exists_isWeaklyRegular R
  exact flat_of_isWeaklyRegular S e <| (isWeaklyRegular_map_algebraMap_iff S S l).1 <|
    isWeaklyRegular_of_dim (List.forall_mem_map.2 fun a ha => map_nonunit _ a (ofList_le.1 e.le a ha))
      (by rwa [← Ideal.map_ofList, e, List.length_map, d])

end RamanujanBound.RegularLocal
