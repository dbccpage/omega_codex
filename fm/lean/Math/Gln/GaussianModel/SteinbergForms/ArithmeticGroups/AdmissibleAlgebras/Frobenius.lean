import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.AdmissibleAlgebras.InertPrimes
import Mathlib.FieldTheory.Galois.Abelian

noncomputable section
namespace SteinbergForms.Hasse
open NumberField IsDedekindDomain Ideal
open GaussianFoundations.Ideles hiding ord
open scoped Pointwise IsMulCommutative
set_option linter.unusedSectionVars false

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {p q n : ℕ} {σ : Gal(E/F)}

variable (p E) in
def NoInertia : Prop := ∀ P : Ideal (𝓞 E), P.IsMaximal → (p : 𝓞 E) ∈ P → ∀ g : Gal(E/ℚ), (∀ x, g • x - x ∈ P) → g = 1

theorem notMem_of_coprime {P : Ideal (𝓞 E)} [h : P.IsPrime] (c : p.Coprime q) (m : (p : 𝓞 E) ∈ P) : (q : 𝓞 E) ∉ P := fun k =>
  have ⟨_, _, e⟩ := c.cast (R := 𝓞 E); h.ne_top (P.eq_top_iff_one.2 (e ▸ add_mem (P.mul_mem_left _ m) (P.mul_mem_left _ k)))

variable (F) in
theorem exists_under (P : Ideal (𝓞 E)) [P.IsMaximal] (m : (p : 𝓞 E) ∈ P) : ∃ v : Place F, P.LiesOver v.asIdeal ∧ (p : 𝓞 F) ∈ v.asIdeal :=
  ⟨⟨P.under _, inferInstance, NeZero.ne _⟩, ⟨rfl⟩, by simpa⟩

variable (E) in
theorem exists_noInertia [IsGalois ℚ E] : ∃ N, ∀ p > N, p.Prime → NoInertia E p := by
  obtain ⟨r, z, h⟩ := exists_unramified ℚ E
  refine ⟨r, fun p l k P x m => ?_⟩
  obtain ⟨v, o, m⟩ := exists_under ℚ P m
  exact h v (notMem_of_coprime (Nat.coprime_of_lt_prime z l k) m) P x o

theorem eq_of_roots {P : Ideal (𝓞 E)} [P.IsPrime] (n : (q : 𝓞 E) ∉ P) {x y : 𝓞 E} (a : x ^ q = 1) (b : y ^ q = 1) (m : x - y ∈ P) : x = y := by
  have := geom_sum₂_mul x y q
  rw [a, b, sub_self, mul_eq_zero, sub_eq_zero] at this
  refine this.resolve_left fun e => n (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
  replace e := congr(Ideal.Quotient.mk P ($e * y))
  simp only [map_mul, map_sum, map_pow, Ideal.Quotient.eq.2 m, geom_sum₂_self] at e
  rw [mul_assoc, pow_sub_one_mul (by rintro rfl; simp at n), ← map_pow, b] at e
  simpa using e

variable [prime : Fact p.Prime]

variable (E p) in
theorem exists_over : ∃ v : Place E, (p : 𝓞 E) ∈ v.asIdeal := by
  obtain ⟨I, x, m⟩ := exists_max_ideal_of_mem_nonunits (a := (p : 𝓞 E)) fun u => by
    have := Int.isUnit_iff.1 (IsUnit.of_map (algebraMap ℤ (𝓞 E)) (p : ℤ) (by simpa using u)); have := prime.1.one_lt; omega
  exact ⟨⟨I, x.isPrime, NeZero.ne I⟩, m⟩

theorem IsFrobenius.root (h : IsFrobenius p σ) (c : p.Coprime q) {ζ : E} (e : ζ ^ q = 1) : σ ζ = ζ ^ p := by
  obtain ⟨v, m⟩ := exists_over E p
  let z : 𝓞 E := ⟨ζ, IsIntegral.of_pow (Nat.pos_of_ne_zero fun z : q = 0 => prime.1.ne_one (by simpa [z] using c)) (e ▸ isIntegral_one)⟩
  have e : z ^ q = 1 := RingOfIntegers.ext e
  exact congrArg (algebraMap _ E) (eq_of_roots (notMem_of_coprime c m) (by rw [← smul_pow', e, smul_one]) (by rw [pow_right_comm, e, one_pow]) (h.mem m z))

theorem IsFrobenius.noInertia [IsGalois ℚ E] (h : IsFrobenius p σ) : NoInertia E p := fun P x m =>
  have ⟨_, o, m⟩ := exists_under ℚ P m
  unramified (σ := σ.restrictScalars ℚ) h m P x o

theorem IsFrobenius.unique [IsGalois F E] (h : IsFrobenius p σ) {τ : Gal(E/F)} (k : IsFrobenius p τ) : σ = τ := by
  obtain ⟨w, m⟩ := exists_over E p
  obtain ⟨v, o, l⟩ := exists_under F w.asIdeal m
  exact mul_inv_eq_one.1 (h.unramified l _ w.isMaximal o _ fun x => by simpa [mul_smul] using sub_mem (h.mem m (τ⁻¹ • x)) (k.mem m (τ⁻¹ • x)))

theorem NoInertia.exists_isFrobenius [IsAbelianGalois ℚ E] (h : NoInertia E p) {v : Place F} (e : pnorm v = p) : ∃ σ : Gal(E/F), IsFrobenius p σ := by
  have := IsGalois.tower_top_of_isGalois ℚ F E
  have z : span {(p : 𝓞 E)} ≠ ⊥ := by simp [prime.1.ne_zero]
  have lies (P : Ideal (𝓞 E)) [x : P.IsMaximal] (m : (p : 𝓞 E) ∈ P) : P.LiesOver (span {(p : ℤ)}) :=
    ⟨IsMaximal.eq_of_le inferInstance IsPrime.ne_top' (by simpa [span_singleton_le_iff_mem])⟩
  have free : Squarefree (span {(p : 𝓞 E)}) := (squarefree_iff_no_irreducibles z).2 fun P i d => by
    have x := (isPrime_of_prime i.prime).isMaximal i.ne_zero
    have m := dvd_span_singleton.1 ((dvd_mul_left ..).trans d)
    have := lies P m
    have k := card_inertia_eq_ramificationIdxIn (G := Gal(E/ℚ)) (span {(p : ℤ)}) P
    have s : (span {(p : ℤ)}).map (algebraMap _ (𝓞 E)) = span {(p : 𝓞 E)} := by simp [map_span]
    rw [ramificationIdxIn_eq_ramificationIdx _ P Gal(E/ℚ), (Subgroup.eq_bot_iff_forall (P.inertia _)).2 (h P x m),
      IsDedekindDomain.ramificationIdx_eq_multiplicity (span {(p : ℤ)}) P (s ▸ z), s] at k
    exact (FiniteMultiplicity.of_prime_left i.prime z).not_pow_dvd_of_multiplicity_lt (m := 2) (by simp [← k]) (by rwa [sq])
  obtain ⟨Q, _, o⟩ := v.asIdeal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E)
  obtain ⟨g, k⟩ := GaussianFoundations.Artin.exists_frob F Q
  rw [GaussianFoundations.Artin.frob_iff, ← o.1, ← pnorm, e] at k
  refine ⟨g, isFrobenius_iff.2 fun x => ?_⟩
  obtain ⟨i, m⟩ : g • x - x ^ p ∈ (span {(p : 𝓞 E)}).radical := (radical_eq_sInf _).ge <| mem_sInf.2 fun P ⟨l, r⟩ => by
    have := r.isMaximal (ne_bot_of_le_ne_bot z l)
    obtain ⟨T, rfl⟩ := Algebra.IsInvariant.exists_smul_of_under_eq ℤ (𝓞 E) Gal(E/ℚ) Q P <|
      (lies Q (by simpa [← e] using (mem_of_liesOver Q _ _).1 v.asIdeal.absNorm_mem)).1.symm.trans (lies P (l (mem_span_singleton_self _))).1
    rw [mem_pointwise_smul_iff_inv_smul_mem, smul_sub, smul_pow',
      show T⁻¹ • g • x = g • T⁻¹ • x from RingOfIntegers.ext congr($(mul_comm T⁻¹ (g.restrictScalars ℚ)) x)]
    exact k _
  exact mem_span_singleton.1 (dvd_span_singleton.1 (free.isRadical i _ (by rwa [span_singleton_pow, dvd_span_singleton])))

theorem exists_rat : ∃ v : Place ℚ, pnorm v = p := (exists_over ℚ p).imp fun v m => by
  have := absNorm_dvd_absNorm_of_le (v.asIdeal.span_singleton_le_iff_mem.2 m)
  rw [absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one] at this
  exact (prime.1.eq_one_or_self_of_dvd _ this).resolve_left (one_lt_pnorm v).ne'

theorem IsFrobenius.smul_ne [IsGalois ℚ F] (h : IsFrobenius p σ) {v : Place F} (m : (p : 𝓞 F) ∈ v.asIdeal) {τ : Gal(F/ℚ)} (n : τ ≠ 1) : τ • v ≠ v :=
  fun e => n <| h.base.noInertia v.asIdeal v.isMaximal m τ fun x => by
    obtain ⟨k, l⟩ := SteinbergRankThree.Places.exists_int_near_of_prime (h.pnorm_eq m ▸ prime.1) (norm_int_le v x)
    have a := (norm_int_lt_iff v (x - k)).1 (by simpa only [RingOfIntegers.coe_eq_algebraMap, map_sub, map_intCast] using l)
    have b : MulSemiringAction.toRingHom _ _ τ (x - k) ∈ (τ • v).asIdeal := smul_mem_pointwise_smul τ _ _ a
    rw [e, map_sub, map_intCast] at b
    simpa using sub_mem b a

variable (F p n) in
structure InertField where
  M : Type
  [field : Field M]
  [numberField : NumberField M]
  [abelian : IsAbelianGalois ℚ M]
  [algebra : Algebra F M]
  frob : Gal(M/F)
  generates : Generates frob n
  isFrobenius : IsFrobenius p frob

attribute [instance] InertField.field InertField.algebra InertField.numberField InertField.abelian

instance [IsTotallyComplex F] (I : InertField F p n) : IsCMField I.M := have := isTotallyComplex_of_algebra F I.M; inferInstance

theorem exists_inertField [IsAbelianGalois ℚ E] {C : Type} [Group C] (θ : Gal(E/F) →* C) (h : IsFrobenius p σ) (o : orderOf (θ σ) = n)
    (gen : ∀ g, θ g ∈ Subgroup.zpowers (θ σ)) :
    ∃ I : InertField F p n, ∀ (q : ℕ) [Fact q.Prime] (g : Gal(E/F)), IsFrobenius q g → θ g = 1 → IsFrobenius q (1 : Gal(I.M/I.M)) := by
  have := IsAbelianGalois.tower_top ℚ F E
  let M := IntermediateField.fixedField θ.ker
  have : IsAbelianGalois ℚ M := .of_algHom M.val.toRingHom.toRatAlgHom
  let ρ : Gal(E/F) →* Gal(M/F) := AlgEquiv.restrictNormalHom M
  have k : ρ.ker = θ.ker := M.restrictNormalHom_ker.trans (IntermediateField.fixingSubgroup_fixedField _)
  have f {q : ℕ} [Fact q.Prime] {g : Gal(E/F)} (h : IsFrobenius q g) : IsFrobenius q (ρ g) := h.comap (algebraMap M E) fun x => (g.restrictNormal_commutes M x).symm
  refine ⟨⟨M, ρ σ, ⟨?_, .trans (orderOf_eq_orderOf_iff.2 fun i => ?_) o⟩, f h⟩, fun q _ g h e => ?_⟩
  · rw [M.finrank_eq_fixingSubgroup_index, IntermediateField.fixingSubgroup_fixedField, Subgroup.index_ker, ← o, ← Nat.card_zpowers,
      show θ.range = _ from le_antisymm (Set.range_subset_iff.2 gen) (Subgroup.zpowers_le.2 ⟨σ, rfl⟩)]
  · simpa only [MonoidHom.mem_ker, map_pow] using SetLike.ext_iff.1 k (σ ^ i)
  · have := f h; rwa [show ρ g = 1 from k.ge e] at this

theorem exists_compositum (k A B : Type) [Field k] [Field A] [Field B] [Algebra k A] [Algebra k B] [IsAbelianGalois k A] [IsAbelianGalois k B]
    [FiniteDimensional k A] [FiniteDimensional k B] : ∃ (E : Type) (_ : Field E) (_ : Algebra k E), IsAbelianGalois k E ∧ FiniteDimensional k E ∧
      ∃ (i : A →+* E) (j : B →+* E), ∀ g : Gal(E/k), (∀ x, g (i x) = i x) → (∀ x, g (j x) = j x) → g = 1 := by
  let i : A →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  let j : B →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  have := IsAbelianGalois.of_algHom i.equivFieldRange.symm.toAlgHom
  have := IsAbelianGalois.of_algHom j.equivFieldRange.symm.toAlgHom
  have := i.equivFieldRange.toLinearEquiv.finiteDimensional
  have := j.equivFieldRange.toLinearEquiv.finiteDimensional
  refine ⟨↥(i.fieldRange ⊔ j.fieldRange), inferInstance, inferInstance, inferInstance, inferInstance,
    i.toRingHom.codRestrict _ fun x => le_sup_left (a := i.fieldRange) ⟨x, rfl⟩, j.toRingHom.codRestrict _ fun x => le_sup_right (b := j.fieldRange) ⟨x, rfl⟩,
    fun g a b => AlgEquiv.coe_toAlgHom_injective (IntermediateField.algHom_ext_of_eq_adjoin k (IntermediateField.sup_def ..) ?_)⟩
  rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
  exacts [a x, b x]

omit prime in
variable (F) in
theorem exists_cyclotomic [IsAbelianGalois ℚ F] (q : ℕ) [NeZero q] : ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (ζ : E),
    IsAbelianGalois ℚ E ∧ IsPrimitiveRoot ζ q ∧ ∀ p, p.Coprime q → NoInertia F p → NoInertia E p := by
  obtain ⟨B, _, _, _⟩ : ∃ (B : Type) (_ : Field B) (_ : NumberField B), IsCyclotomicExtension {q} ℚ B :=
    ⟨CyclotomicField q ℚ, inferInstance, inferInstance, CyclotomicField.isCyclotomicExtension q ℚ⟩
  have := IsCyclotomicExtension.isAbelianGalois {q} ℚ B
  obtain ⟨E, _, a, ab, _, i, j, ext⟩ := exists_compositum ℚ F B
  have := NumberField.of_module_finite ℚ E
  obtain rfl : a = DivisionRing.toRatAlgebra := Subsingleton.elim ..
  let := i.toAlgebra
  have r := IsCyclotomicExtension.zeta_spec q ℚ B
  have s := r.map_of_injective j.injective
  refine ⟨E, _, ‹_›, this, _, ab, s, fun p c h P _ m g k => ext g (fun x => ?_) fun x => ?_⟩
  · refine (g.restrictNormal_commutes F x).symm.trans (congrArg i congr($(h (P.under _) inferInstance (by simpa) (g.restrictNormal F) fun x => ?_) x))
    rw [mem_comap, map_sub, show algebraMap _ (𝓞 E) (g.restrictNormal F • x) = g • algebraMap _ _ x from RingOfIntegers.ext (g.restrictNormal_commutes F x)]
    exact k _
  · have e := s.toInteger_isPrimitiveRoot.pow_eq_one
    have := eq_of_roots (notMem_of_coprime c m) (by rw [← smul_pow', e, smul_one]) e (k _)
    exact congr($((r.powerBasis ℚ).algHom_ext (f := g.toAlgHom.comp j.toRatAlgHom) (g := j.toRatAlgHom)
      (by rw [r.powerBasis_gen ℚ]; exact congrArg (algebraMap (𝓞 E) E) this)) x)

end SteinbergForms.Hasse
