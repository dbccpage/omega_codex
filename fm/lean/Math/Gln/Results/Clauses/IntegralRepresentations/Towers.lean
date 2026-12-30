import Gln.Results.Clauses.IntegralRepresentations.IntermediateStatements

set_option autoImplicit false

noncomputable section
namespace MainClauses.IntegralRep
open NumberField IsDedekindDomain Filter

namespace TTowers

section
variable {K : Type} [Field K] [NumberField K]

theorem discr_mem {E : Type} [Field E] [CharZero E] [IsAlgClosed E] (𝔓 : Ideal (𝓞 E)) {f g : K →+* E} (hfg : f ≠ g)
    (h : ∀ x, RingOfIntegers.mapRingHom f x - RingOfIntegers.mapRingHom g x ∈ 𝔓) : (NumberField.discr K : 𝓞 E) ∈ 𝔓 := by
  classical
  let e : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ (K →ₐ[ℚ] E) :=
    Fintype.equivOfCardEq (by rw [AlgHom.card, Module.finrank_eq_card_basis (integralBasis K)])
  let M := Matrix.of fun i j => RingOfIntegers.mapRingHom (e j).toRingHom (RingOfIntegers.basis K i)
  have hM : (NumberField.discr K : 𝓞 E) = M.det ^ 2 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 E) E
    have hd := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ E (integralBasis K) e
    rw [← coe_discr, map_intCast] at hd
    rw [map_intCast, hd, map_pow, RingHom.map_det]
    congr 2
    ext i j
    exact congrArg (e j) (integralBasis_apply K i)
  rw [hM]
  refine Ideal.pow_mem_of_mem _ ?_ 2 two_pos
  rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_det]
  refine Matrix.det_zero_of_column_eq (i := e.symm f.toRatAlgHom) (j := e.symm g.toRatAlgHom)
    (fun he => hfg (congrArg AlgHom.toRingHom (e.symm.injective he))) fun i => ?_
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M, Matrix.of_apply, Equiv.apply_symm_apply]
  exact Ideal.Quotient.eq.mpr (h _)

variable {E : Type} [Field E] [Algebra K E]

omit [NumberField K] in
theorem liesOver_iff {𝔓 : Ideal (𝓞 E)} {v : Place K} (h : 𝔓.LiesOver v.asIdeal) (p : ℕ) : LiesOver v p ↔ (p : 𝓞 E) ∈ 𝔓 := by
  rw [LiesOver, Ideal.mem_of_liesOver 𝔓 v.asIdeal, map_natCast]

variable (K) in
theorem exists_place {𝔓 : Ideal (𝓞 E)} (h𝔓 : 𝔓.IsPrime) {p : ℕ} (hp : p ≠ 0) (h : (p : 𝓞 E) ∈ 𝔓) :
    ∃ v : Place K, 𝔓.LiesOver v.asIdeal := by
  refine ⟨⟨𝔓.under (𝓞 K), inferInstance, fun h0 => hp ?_⟩, ⟨rfl⟩⟩
  have hm : (p : 𝓞 K) ∈ 𝔓.under (𝓞 K) := by simpa using h
  rw [h0] at hm
  simpa using hm

theorem exists_frobenius (hF : St_frobenius) [IsAlgClosure K E] (v : Place K) :
    ∃ (σ : E ≃ₐ[K] E) (𝔓 : Ideal (𝓞 E)), 𝔓.IsPrime ∧ 𝔓.LiesOver v.asIdeal ∧ ∀ x, σ • x - x ^ norm v ∈ 𝔓 := by
  obtain ⟨⟨𝔓, h𝔓⟩, hσ, -⟩ := hF K v
  obtain ⟨σ, hσ⟩ := hσ 𝔓 h𝔓
  obtain ⟨h₁, h₂⟩ := h𝔓
  let e : E ≃ₐ[K] AlgebraicClosure K := IsAlgClosure.equiv K E _
  let φ : 𝓞 E ≃ₐ[𝓞 K] 𝓞 (AlgebraicClosure K) := RingOfIntegers.mapAlgEquiv e
  refine ⟨e.trans (σ.trans e.symm), 𝔓.comap φ, inferInstance, inferInstance, fun x => ?_⟩
  have hx : φ (e.trans (σ.trans e.symm) • x) = σ • φ x := RingOfIntegers.ext (e.apply_symm_apply _)
  rw [Ideal.mem_comap, map_sub, map_pow, hx]
  exact hσ _

theorem norm_ne_zero (v : Place K) : norm v ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot

theorem liesOver_norm (v : Place K) : LiesOver v (norm v) := Ideal.absNorm_mem _

end

variable {k k' : IntermediateField ℚ Qbar} [NumberField k] [NumberField k']

theorem unram {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ NumberField.discr k) : (ofSub k).Unram p := by
  rintro σ ⟨𝔓, h𝔓, hp𝔓, hσ⟩
  have h : (σ : Qbar →+* Qbar).comp (algebraMap k Qbar) = algebraMap k Qbar := by
    by_contra hne
    have hm := discr_mem 𝔓 hne fun x => hσ (algebraMap (𝓞 k) (𝓞 Qbar) x)
    obtain ⟨a, b, hab⟩ := (((Nat.prime_iff_prime_int.mp hp).irreducible.coprime_iff_not_dvd).mpr hd).intCast (R := 𝓞 Qbar)
    refine h𝔓.ne_top ((Ideal.eq_top_iff_one _).mpr ?_)
    rw [← hab, Int.cast_natCast]
    exact add_mem (𝔓.mul_mem_left _ hp𝔓) (𝔓.mul_mem_left _ hm)
  exact fun x => RingHom.congr_fun h x

theorem frob (hF : St_frobenius) (v : Place k) : ∃ σ, (ofSub k).Frob v σ := by
  have : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
  have : IsAlgClosure k Qbar := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) k⟩
  obtain ⟨σ, 𝔓, h₁, h₂, h₃⟩ := exists_frobenius (E := Qbar) hF v
  exact ⟨k.fixingSubgroupEquiv.symm σ, 𝔓, h₁, h₂, h₃⟩

theorem good (hP : PlaceFacts k) {ℓ r : ℕ} [Fact ℓ.Prime] (R : k.fixingSubgroup →ₜ* Mat r ℚ_[ℓ])
    (hR : ∀ᶠ v in cofinite, ∀ σ, (ofSub k).Inert v σ → R σ = 1) : {v | ¬ (ofSub k).Good R v}.Finite := by
  choose q hq hu using hP.prime
  have hS := (((eventually_cofinite.mp hR).image q).union (NumberField.discr k).natAbs.divisors.finite_toSet).insert ℓ
  refine ((hS.inter_of_left {p | p.Prime}).biUnion fun p hp => (hP.finite_over p hp.2).1).subset fun v hv => ?_
  refine Set.mem_biUnion (x := q v) ⟨?_, (hq v).1⟩ (hq v).2
  by_contra hn
  refine hv ⟨q v, (hq v).1, (hq v).2, fun h => hn (.inl h), unram (hq v).1 fun h => hn (.inr (.inr ?_)), fun v' hv' => ?_⟩
  · exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp h, Int.natAbs_ne_zero.mpr (discr_ne_zero k)⟩
  · by_contra h
    exact hn (.inr (.inl ⟨v', h, (hu v' _ ⟨(hq v).1, hv'⟩).symm⟩))

theorem inertQ {p : ℕ} {σ : k.fixingSubgroup} (hp : p.Prime) : IsInertiaRat p σ.1 ↔ ∃ v, LiesOver v p ∧ (ofSub k).Inert v σ := by
  constructor
  · rintro ⟨𝔓, h𝔓, hp𝔓, hσ⟩
    obtain ⟨v, hv⟩ := exists_place k h𝔓 hp.ne_zero hp𝔓
    exact ⟨v, (liesOver_iff hv p).mpr hp𝔓, 𝔓, h𝔓, hv, hσ⟩
  · rintro ⟨v, hvp, 𝔓, h𝔓, hv, hσ⟩
    exact ⟨𝔓, h𝔓, (liesOver_iff hv p).mp hvp, hσ⟩

variable (k) in
theorem exists_below {𝔓 : Ideal (𝓞 Qbar)} (h𝔓 : 𝔓.IsPrime) {v' : Place k'} (hv' : 𝔓.LiesOver v'.asIdeal) :
    ∃ v : Place k, 𝔓.LiesOver v.asIdeal ∧ ∀ p, LiesOver v p ↔ LiesOver v' p := by
  obtain ⟨v, hv⟩ := exists_place k h𝔓 (norm_ne_zero v') ((liesOver_iff hv' _).mp (liesOver_norm v'))
  exact ⟨v, hv, fun p => (liesOver_iff hv p).trans (liesOver_iff hv' p).symm⟩

theorem norm_dvd (h : k ≤ k') {𝔓 : Ideal (𝓞 Qbar)} {v : Place k} {v' : Place k'} (hv : 𝔓.LiesOver v.asIdeal)
    (hv' : 𝔓.LiesOver v'.asIdeal) : norm v ∣ norm v' := by
  let f : 𝓞 k →+* 𝓞 k' := RingOfIntegers.mapRingHom (IntermediateField.inclusion h).toRingHom
  have hf : v.asIdeal = v'.asIdeal.comap f := by
    rw [hv.over, hv'.over]
    rfl
  exact AddSubgroup.card_dvd_of_injective (Ideal.quotientMap v'.asIdeal f hf.le).toAddMonoidHom
    (Ideal.quotientMap_injective' (H := hf.le) hf.ge)

end TTowers

theorem discr : St_discr := fun _ _ _ hp hd => TTowers.unram hp hd

theorem sub_facts (h₁ : St_places) (h₂ : St_frobenius) : St_sub_facts := by
  intro k _
  refine ⟨TTowers.frob h₂, TTowers.good (h₁ k), TTowers.inertQ, ?_, ?_⟩
  · rintro k' _ h v' σ ⟨𝔓, h𝔓, hv', hσ⟩
    obtain ⟨v, hv, hp⟩ := TTowers.exists_below k h𝔓 hv'
    exact ⟨v, ⟨𝔓, h𝔓, hv, hσ⟩, hp⟩
  · rintro k' _ h v' σ hN ⟨𝔓, h𝔓, hv', hσ⟩
    obtain ⟨v, hv, hp⟩ := TTowers.exists_below k h𝔓 hv'
    have hn : norm v = norm v' := (Nat.dvd_prime_two_le hN ((h₁ k).two_le v)).mp (TTowers.norm_dvd h hv hv')
    refine ⟨v, hn, ⟨𝔓, h𝔓, hv, ?_⟩, hp⟩
    rw [hn]
    exact hσ

end MainClauses.IntegralRep
