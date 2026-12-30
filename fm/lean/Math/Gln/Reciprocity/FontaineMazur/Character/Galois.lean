import Gln.Reciprocity.FontaineMazur.Character.Galois.Inertia
import Gln.Reciprocity.FontaineMazur.Character.Galois.Eigenvalues
import Gln.Reciprocity.FontaineMazur.Traces.Galois.Cyclotomic
import Gln.ForMathlib.Padic.Place.Basic

noncomputable section

open NumberField Filter Topology Polynomial
open scoped ComplexConjugate

namespace FontaineMazurTheory.Character

variable {Ω : Type} [Field Ω] [CharZero Ω] {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {bad bad' : Finset ℕ}
  {H T : Subgroup Gal(Ω/ℚ)} {p w w' : ℕ} {φ φ' : Gal(Ω/ℚ)} {τ τ' : Gal(Ω/ℚ) → PadicAlgCl ℓ}

variable (ℓ) in
theorem nonempty_complexEmbedding : Nonempty (PadicAlgCl ℓ →+* ℂ) :=
  ⟨(Classical.arbitrary (PadicPlace ℓ)).equiv.symm.toRingHom.comp (algebraMap _ ℂ_[ℓ])⟩

theorem exists_complexEmbedding {E : Type} [Field E] [NumberField E] (j : E →+* PadicAlgCl ℓ) (ι : E →+* ℂ) :
    ∃ σ : PadicAlgCl ℓ →+* ℂ, σ.comp j = ι := by
  obtain ⟨σ⟩ := nonempty_complexEmbedding ℓ
  have : Countable E := Finsupp.Countable.of_moduleFinite (R := ℚ)
  obtain ⟨e, he⟩ := Complex.exists_ringEquiv_apply_eq (σ.comp j) ι
  exact ⟨e.toRingHom.comp σ, RingHom.ext he⟩

theorem isPure_natCast (n : ℕ) : IsPure (n ^ 2) (n : PadicAlgCl ℓ) := ⟨isIntegral_natCast n, by simp⟩

namespace IsPure

variable {q q' : ℕ} {α β : PadicAlgCl ℓ}

theorem norm_eq (h : IsPure q α) (σ : PadicAlgCl ℓ →+* ℂ) : ‖σ α‖ = √q := by
  rw [← h.norm_sq σ, Real.sqrt_sq (norm_nonneg _)]

theorem mul (h : IsPure q α) (h' : IsPure q' β) : IsPure (q * q') (α * β) :=
  ⟨h.1.mul h'.1, fun σ => by simp [mul_pow, h.2, h'.2]⟩

theorem pow (h : IsPure q α) (m : ℕ) : IsPure (q ^ m) (α ^ m) :=
  ⟨h.1.pow m, fun σ => by rw [map_pow, norm_pow, pow_right_comm, h.2, Nat.cast_pow]⟩

theorem of_pow {m : ℕ} (h : IsPure (q ^ m) (α ^ m)) (hm : m ≠ 0) : IsPure q α :=
  ⟨h.1.of_pow hm.bot_lt, fun σ => (pow_left_inj₀ (by positivity) (by positivity) hm).1 <| by
    rw [pow_right_comm]; simpa using h.2 σ⟩

theorem conj_eq (h : IsPure q α) (σ : PadicAlgCl ℓ →+* ℂ) : conj (σ α) = σ (q / α) := by
  rcases eq_or_ne α 0 with rfl | ne
  · simp
  rw [map_div₀, map_natCast, eq_div_iff (by simpa), Complex.conj_mul']
  exact_mod_cast h.2 σ

theorem dual (h : IsPure q α) : IsPure q ((q : PadicAlgCl ℓ) / α) := by
  obtain ⟨σ⟩ := nonempty_complexEmbedding ℓ
  refine ⟨?_, fun σ => by rw [← h.conj_eq, Complex.norm_conj, h.2]⟩
  obtain ⟨P, monic, root⟩ := h.1
  refine ⟨P, monic, σ.injective ?_⟩
  have := congrArg ((starRingEnd ℂ).comp σ) root
  rw [hom_eval₂, map_zero] at this ⊢
  rw [← h.conj_eq, ← this]
  exact congrArg (eval₂ · _ P) (Subsingleton.elim _ _)

theorem norm_eq_pow {n : ℕ} (h : IsPure (p ^ n) α) (σ : PadicAlgCl ℓ →+* ℂ) : ‖σ α‖ = √p ^ n :=
  (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 <| by
    rw [h.2, pow_right_comm, Real.sq_sqrt p.cast_nonneg, Nat.cast_pow]

end IsPure

namespace IsPureTrace

theorem eventually_isNeat_eigenvalues (h : IsPureTrace bad H w τ) : ∀ᶠ g in 𝓝 1, IsNeat (eigenvalues τ g) :=
  (h.isTrace.eventually_norm_sub_one_lt h.isOpen h.continuous (by simpa using hℓ.out.ne_zero)).mono
    fun _ => isNeat_of_norm_sub_one_lt

theorem apply_eq_of_coe_eq (h : IsPureTrace bad H w τ) {g g' : Gal(Ω/ℚ)}
    (eq : (g : Gal(Ω/ℚ) ⧸ inertiaOutside Ω bad) = g') : τ g = τ g' := by
  simpa using (h.unramified _ (QuotientGroup.eq.1 eq) g).symm

theorem unramified_of_mem (h : IsPureTrace bad H w τ) (mem : τ' ∈ translates τ) :
    ∀ σ ∈ inertiaOutside Ω bad, ∀ g, τ' (g * σ) = τ' g := fun σ hσ g =>
  LinearMap.eqOn_span (f := LinearMap.proj (R := PadicAlgCl ℓ) (φ := fun _ => PadicAlgCl ℓ) (g * σ))
    (g := LinearMap.proj g) (Set.forall_mem_range.2 fun x => by simp [← mul_assoc, h.unramified σ hσ]) mem

theorem of_isSummand (h : IsPureTrace bad H w τ) (sum : IsSummand H τ' τ) : IsPureTrace bad H w τ' :=
  { h with
    isTrace := sum.left
    continuous := sum.continuous h.continuous
    unramified := h.unramified_of_mem sum.mem_translates
    pure := fun hφ i mem α hα => h.pure hφ i mem α (Multiset.mem_of_le (sum.eigenvalues_le mem) hα) }

theorem norm_le (h : IsPureTrace bad H w τ) (σ : PadicAlgCl ℓ →+* ℂ) (hφ : IsGoodFrobenius bad p φ) (i : ℕ) :
    ‖σ (τ (φ ^ i))‖ ≤ ‖σ (τ 1)‖ * √p ^ (i * w) := by
  by_cases mem : φ ^ i ∈ H
  · rw [← h.isTrace.sum_eigenvalues mem, ← h.isTrace.cast_card_eigenvalues mem, map_multiset_sum]
    refine (norm_multiset_sum_le _).trans_eq ?_
    rw [Multiset.map_map, Function.comp_def, Multiset.map_congr rfl fun α hα => (h.pure hφ i mem α hα).norm_eq_pow σ]
    simp
  · rw [h.isTrace.zero _ mem, map_zero, norm_zero]
    positivity

theorem mul_apply_inv (h : IsPureTrace bad H w τ) {g : Gal(Ω/ℚ)} (mem : g ∈ H) (c : PadicAlgCl ℓ) :
    c * τ g⁻¹ = ((eigenvalues τ g).map (c / ·)).sum := by
  rw [← zpow_neg_one, h.isTrace.apply_zpow mem]
  simp [div_eq_mul_inv, Multiset.sum_map_mul_left]

theorem conj_eq (h : IsPureTrace bad H w τ) (σ : PadicAlgCl ℓ →+* ℂ) (hφ : IsGoodFrobenius bad p φ) (i : ℕ) :
    conj (σ (τ (φ ^ i))) = p ^ (i * w) * σ (τ (φ ^ i)⁻¹) := by
  by_cases mem : φ ^ i ∈ H
  · rw [← Nat.cast_pow, ← map_natCast σ, ← map_mul, h.mul_apply_inv mem, ← h.isTrace.sum_eigenvalues mem]
    simp only [map_multiset_sum, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun α hα => (h.pure hφ i mem α hα).conj_eq σ)
  · simp [h.isTrace.zero _ mem, h.isTrace.zero _ (mt H.inv_mem_iff.1 mem)]

theorem isIntegral (h : IsPureTrace bad H w τ) (hφ : IsGoodFrobenius bad p φ) (i : ℕ) : IsIntegral ℤ (τ (φ ^ i)) := by
  by_cases mem : φ ^ i ∈ H
  · exact h.isTrace.sum_eigenvalues mem ▸ .multiset_sum fun α hα => (h.pure hφ i mem α hα).1
  · exact h.isTrace.zero _ mem ▸ isIntegral_zero

theorem isIntegral_inv (h : IsPureTrace bad H w τ) (hφ : IsGoodFrobenius bad p φ) (i : ℕ) :
    IsIntegral ℤ (p ^ (i * w) * τ (φ ^ i)⁻¹) := by
  by_cases mem : φ ^ i ∈ H
  · rw [← Nat.cast_pow, h.mul_apply_inv mem]
    exact .multiset_sum (Multiset.forall_mem_map_iff.2 fun α hα => (h.pure hφ i mem α hα).dual.1)
  · rw [h.isTrace.zero _ (mt H.inv_mem_iff.1 mem), mul_zero]
    exact isIntegral_zero

variable [IsGalois ℚ Ω]

theorem finiteIndex (h : IsPureTrace bad H w τ) : H.FiniteIndex := finiteIndex_of_isOpen_galois h.isOpen

theorem apply_pow_eq (h : IsPureTrace bad ⊤ w τ) (hφ : IsGoodFrobenius bad p φ) (hφ' : IsGoodFrobenius bad p φ')
    (i : ℕ) : τ (φ ^ i) = τ (φ' ^ i) := by
  obtain ⟨γ, σ, hσ, rfl⟩ := hφ.exists_eq hφ'
  rw [← h.isTrace.conj γ trivial, ← inv_mul_mul_pow]
  exact h.apply_eq_of_coe_eq (by rw [QuotientGroup.mk_pow, QuotientGroup.mk_pow, QuotientGroup.mk_mul_of_mem _ hσ])

theorem induce (h : IsPureTrace bad H w τ) : IsPureTrace bad ⊤ w (ind H τ) := by
  have := h.finiteIndex
  let := Fintype.ofFinite (Gal(Ω/ℚ) ⧸ H)
  refine ⟨h.ell_mem, isOpen_univ, le_top, h.isTrace.induce, ?_, fun σ hσ g => finsum_congr fun x => ?_,
    fun {p φ} hφ i _ α hα => ?_⟩
  · have := h.continuous
    unfold ind
    simp only [finsum_eq_sum_of_fintype]
    fun_prop
  · exact h.apply_eq_of_coe_eq (by simp [(QuotientGroup.eq_one_iff σ).2 hσ])
  · have core (γ : Gal(Ω/ℚ)) : γ⁻¹ * (φ ^ i) ^ H.normalCore.index * γ ∈ H := by
      simpa using H.normalCore.pow_index_mem (φ ^ i) γ⁻¹
    obtain ⟨γ, mem⟩ := h.isTrace.exists_mem_eigenvalues_conj core (α := α ^ H.normalCore.index)
      (by rw [h.isTrace.induce.eigenvalues_of_pow trivial]; exact Multiset.mem_map_of_mem _ hα)
    specialize core γ
    rw [← pow_mul, ← inv_mul_mul_pow] at mem core
    refine .of_pow (m := H.normalCore.index) ?_ Subgroup.FiniteIndex.index_ne_zero
    rw [← pow_mul, mul_right_comm]
    exact h.pure (hφ.conj γ) _ core _ mem

end IsPureTrace

namespace IsArithmetic

theorem mono (h : IsArithmetic bad H w τ) (le : bad ⊆ bad') : IsArithmetic bad' H w τ :=
  ⟨⟨le h.ell_mem, h.isOpen, (inertiaOutside_anti le).trans h.inertia_le, h.isTrace, h.continuous,
    fun σ hσ => h.unramified σ (inertiaOutside_anti le hσ), fun hφ => h.pure (hφ.anti le)⟩,
    h.rational.imp fun _ hE => ⟨hE.1, fun hφ => hE.2 (hφ.anti le)⟩⟩

theorem restrict (h : IsArithmetic bad H w τ) (le : T ≤ H) (isOpen : IsOpen (T : Set Gal(Ω/ℚ)))
    (inertia : inertiaOutside Ω bad ≤ T) : IsArithmetic bad T w (res T τ) := by
  refine ⟨⟨h.ell_mem, isOpen, inertia, h.isTrace.restrict le,
    IsClopen.continuous_indicator ⟨T.isClosed_of_isOpen isOpen, isOpen⟩ h.continuous, fun σ hσ g => ?_,
    fun hφ i mem => ?_⟩, h.rational.imp fun E hE => ⟨hE.1, fun {p φ} hφ i => ?_⟩⟩
  · exact Set.indicator_eq_indicator (T.mul_mem_cancel_right (inertia hσ)) (h.unramified σ hσ g)
  · rw [eigenvalues_eq_of_forall fun j => res_of_mem (pow_mem mem j)]
    exact h.pure hφ i (le mem)
  · by_cases mem : φ ^ i ∈ T
    · rw [res_of_mem mem]; exact hE.2 hφ i
    · rw [res_of_notMem mem]; exact zero_mem E

theorem conjugate (h : IsArithmetic bad H w τ) (γ : Gal(Ω/ℚ)) :
    IsArithmetic bad (H.comap (MulAut.conj γ⁻¹).toMonoidHom) w fun g => τ (γ⁻¹ * g * γ) := by
  refine ⟨⟨h.ell_mem, h.isOpen.preimage (f := fun g => γ⁻¹ * g * γ) (by fun_prop),
    fun σ hσ => h.inertia_le (inertiaOutside_normal.conj_mem σ hσ γ⁻¹), h.isTrace.comp _,
    h.continuous.comp (by fun_prop), fun σ hσ g => ?_, fun {p φ} hφ i mem => ?_⟩,
    h.rational.imp fun E hE => ⟨hE.1, fun hφ i => inv_mul_mul_pow γ _ i ▸ hE.2 (hφ.conj γ) i⟩⟩
  · exact h.apply_eq_of_coe_eq (by simp [(QuotientGroup.eq_one_iff σ).2 hσ])
  · rw [eigenvalues_eq_of_forall (τ' := τ) (g' := (γ⁻¹ * φ * γ) ^ i) fun j => by simp only [inv_mul_mul_pow]]
    exact h.pure (hφ.conj γ) i (by rwa [inv_mul_mul_pow])

theorem add (h : IsArithmetic bad H w τ) (h' : IsArithmetic bad H w τ') : IsArithmetic bad H w (τ + τ') := by
  obtain ⟨E, _, hE⟩ := h.rational
  obtain ⟨E', _, hE'⟩ := h'.rational
  refine ⟨⟨h.ell_mem, h.isOpen, h.inertia_le, h.isTrace.add h'.isTrace, h.continuous.add h'.continuous,
    fun σ hσ g => by simp [h.unramified σ hσ, h'.unramified σ hσ], fun hφ i mem α hα => ?_⟩, E ⊔ E', inferInstance,
    fun hφ i => add_mem (le_sup_left (b := E') (hE hφ i)) (le_sup_right (a := E) (hE' hφ i))⟩
  rw [h.isTrace.eigenvalues_of_add h'.isTrace mem, Multiset.mem_add] at hα
  exact hα.elim (h.pure hφ i mem α) (h'.pure hφ i mem α)

theorem mul (h : IsArithmetic bad H w τ) (h' : IsArithmetic bad H w' τ') : IsArithmetic bad H (w + w') (τ * τ') := by
  obtain ⟨E, _, hE⟩ := h.rational
  obtain ⟨E', _, hE'⟩ := h'.rational
  refine ⟨⟨h.ell_mem, h.isOpen, h.inertia_le, h.isTrace.mul h'.isTrace, h.continuous.mul h'.continuous,
    fun σ hσ g => by simp [h.unramified σ hσ, h'.unramified σ hσ], fun hφ i mem α hα => ?_⟩, E ⊔ E', inferInstance,
    fun hφ i => mul_mem (le_sup_left (b := E') (hE hφ i)) (le_sup_right (a := E) (hE' hφ i))⟩
  simp only [h.isTrace.eigenvalues_of_mul h'.isTrace mem, Multiset.mem_bind, Multiset.mem_map] at hα
  obtain ⟨α, hα, β, hβ, rfl⟩ := hα
  rw [mul_add, pow_add]
  exact (h.pure hφ i mem α hα).mul (h'.pure hφ i mem β hβ)

variable [IsGalois ℚ Ω]

theorem induce (h : IsArithmetic bad H w τ) : IsArithmetic bad ⊤ w (ind H τ) :=
  ⟨h.toIsPureTrace.induce, h.rational.imp fun E hE => ⟨hE.1, fun hφ i =>
    finsum_induction (· ∈ E) (zero_mem E) (fun _ _ => add_mem) fun x =>
      inv_mul_mul_pow x.out _ i ▸ hE.2 (hφ.conj _) i⟩⟩

end IsArithmetic

theorem exists_integer_eq {E : Type} [Field E] (j : E →+* PadicAlgCl ℓ) {x : PadicAlgCl ℓ} (mem : x ∈ j.fieldRange)
    (int : IsIntegral ℤ x) : ∃ a : 𝓞 E, x = j a := by
  obtain ⟨a, rfl⟩ := mem
  obtain ⟨P, monic, root⟩ := int
  refine ⟨⟨a, P, monic, j.injective ?_⟩, rfl⟩
  rw [hom_eval₂, map_zero, ← root]
  exact congrArg (eval₂ · _ P) (Subsingleton.elim _ _)

theorem IsArithmetic.exists_field [IsGalois ℚ Ω] (h : IsArithmetic bad H w τ) :
    ∃ E₀ : IntermediateField ℚ (PadicAlgCl ℓ), FiniteDimensional ℚ E₀ ∧
    ∀ (E : Type) [Field E] [NumberField E] (j : E →+* PadicAlgCl ℓ), (E₀ : Set _) ⊆ Set.range j → ∀ p,
      ∃ P : (𝓞 E)[X], ∀ φ, IsGoodFrobenius bad p φ →
        P.map (j.comp (algebraMap _ _)) = ((eigenvalues (ind H τ) φ).map (X - C ·)).prod ∧
        ∀ i : ℕ, ∃ a b : 𝓞 E, τ (φ ^ i) = j a ∧ p ^ (i * w) * τ (φ ^ i)⁻¹ = j b := by
  obtain ⟨E₁, _, h₁⟩ := h.rational
  obtain ⟨E₂, _, h₂⟩ := h.induce.rational
  refine ⟨E₁ ⊔ E₂, inferInstance, fun E _ _ j sub p => ?_⟩
  by_cases ex : ∃ φ : Gal(Ω/ℚ), IsGoodFrobenius bad p φ
  swap
  · exact ⟨0, fun φ hφ => (ex ⟨φ, hφ⟩).elim⟩
  obtain ⟨φ₀, h₀⟩ := ex
  have int : ((eigenvalues (ind H τ) φ₀).map (X - C ·)).prod ∈ liftsRing (integralClosure ℤ (PadicAlgCl ℓ)).val.toRingHom :=
    multiset_prod_mem _ (Multiset.forall_mem_map_iff.2 fun α hα =>
      ⟨X - C ⟨α, (h.induce.pure h₀ 1 trivial α (by rwa [pow_one])).1⟩, by simp⟩)
  obtain ⟨P, hP⟩ : ((eigenvalues (ind H τ) φ₀).map (X - C ·)).prod ∈ lifts (j.comp (algebraMap (𝓞 E) E)) := by
    refine (lifts_iff_coeff_lifts _).2 fun n => ?_
    obtain ⟨x, hx⟩ := (lifts_iff_coeff_lifts _).1 ((lifts_iff_liftsRing _ _).2 int) n
    exact (exists_integer_eq j (h.induce.isTrace.coeff_mem trivial _
      (fun i => sub (le_sup_right (a := E₁) (h₂ h₀ i))) n) (hx ▸ x.2)).imp fun _ => Eq.symm
  refine ⟨P, fun φ hφ => ⟨?_, fun i => ?_⟩⟩
  · rwa [eigenvalues_eq_of_forall (h.induce.apply_pow_eq hφ h₀)]
  · have mem (i : ℕ) : τ (φ ^ i) ∈ j.fieldRange := sub (le_sup_left (b := E₂) (h₁ hφ i))
    obtain ⟨a, ha⟩ := exists_integer_eq j (mem i) (h.isIntegral hφ i)
    obtain ⟨b, hb⟩ := exists_integer_eq j (mul_mem (pow_mem (natCast_mem _ p) _)
      (h.isTrace.apply_inv_mem _ fun k => pow_mul φ i k ▸ mem _)) (h.isIntegral_inv hφ i)
    exact ⟨a, b, ha, hb⟩

structure IsTate (χ : Gal(Ω/ℚ) →* PadicAlgCl ℓ) : Prop where
  isArithmetic : IsArithmetic {ℓ} ⊤ 2 ⇑χ
  apply : ∀ {p φ}, IsGoodFrobenius {ℓ} p φ → χ φ = p

variable (Ω ℓ) in
def inverseCyclotomic : Gal(Ω/ℚ) →* PadicAlgCl ℓ :=
  (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)).toMonoidHom.comp (Traces.Galois.normCharacter Ω ℓ)

open Traces.Galois in
variable (Ω ℓ) in
theorem isTate_inverseCyclotomic [IsAlgClosed Ω] : IsTate (inverseCyclotomic Ω ℓ) := by
  let f : ℤ_[ℓ] →+* PadicAlgCl ℓ := (algebraMap ℚ_[ℓ] _).comp PadicInt.Coe.ringHom
  let χ := f.toMonoidHom.comp (normCharacter Ω ℓ)
  have cont : Continuous χ :=
    ((continuous_algebraMap ℚ_[ℓ] _).comp continuous_subtype_val).comp (continuous_normCharacter Ω ℓ)
  have apply {p φ} (hφ : IsGoodFrobenius {ℓ} p φ) : χ φ = p :=
    (congrArg f (normCharacter_of_isFrobenius hφ.prime (by simpa using hφ.good) hφ.isFrobenius)).trans (map_natCast f p)
  have le : inertiaOutside Ω {ℓ} ≤ χ.ker := by
    refine inertiaOutside_le_of_isClosed (isClosed_eq cont continuous_const) fun p good hp 𝔓 max mem σ hσ => ?_
    exact (congrArg f (normCharacter_eq (m := 1) (natCast_notMem_of_ne max.ne_top hp hℓ.out (by simpa using good) mem)
      fun x => by rw [pow_one]; exact inv_mem hσ x)).trans (by simp)
  change IsTate χ
  clear_value χ
  refine ⟨⟨⟨by simp, isOpen_univ, le_top, isTrace_monoidHom χ, cont, fun σ hσ g => by rw [map_mul, le hσ, mul_one],
    fun {p φ} hφ i _ => ?_⟩, ⊥, inferInstance, fun hφ i => ?_⟩, apply⟩
  · rw [eigenvalues_eq (Z := {χ (φ ^ i)}) (by simp)]
    simpa [apply hφ, pow_mul] using isPure_natCast (ℓ := ℓ) (p ^ i)
  · rw [map_pow, apply hφ]
    exact pow_mem (natCast_mem _ _) i

variable (Ω ℓ) in
theorem exists_isTate [IsAlgClosed Ω] : ∃ χ : Gal(Ω/ℚ) →* PadicAlgCl ℓ, IsTate χ := ⟨_, isTate_inverseCyclotomic Ω ℓ⟩

theorem IsArithmetic.dual {χ : Gal(Ω/ℚ) →* PadicAlgCl ℓ} (h : IsArithmetic bad H w τ) (hχ : IsTate χ) :
    IsArithmetic bad H w fun g => χ g ^ w * τ g⁻¹ := by
  have sub := Finset.singleton_subset_iff.2 h.ell_mem
  have apply {p φ} (hφ : IsGoodFrobenius bad p φ) (i : ℕ) : χ (φ ^ i) ^ w = (p ^ (i * w) : ℕ) := by
    simp [hχ.apply (hφ.anti sub), pow_mul]
  refine ⟨⟨h.ell_mem, h.isOpen, h.inertia_le, ?_,
    (hχ.isArithmetic.continuous.pow w).mul (h.continuous.comp continuous_inv), fun σ hσ g => ?_, fun hφ i mem => ?_⟩,
    h.rational.imp fun E hE => ⟨hE.1, fun {p φ} hφ i => ?_⟩⟩
  · convert ((isTrace_monoidHom (χ ^ w)).restrict le_top).mul h.isTrace.dual using 2 with g
    by_cases mem : g ∈ H
    · simp [res_of_mem mem]
    · simp [h.isTrace.zero _ (mt H.inv_mem_iff.1 mem)]
  · rw [(hχ.isArithmetic.mono sub).unramified σ hσ]
    exact congrArg _ (h.apply_eq_of_coe_eq (by simp [(QuotientGroup.eq_one_iff σ).2 hσ]))
  · have := h.isTrace.eigenvalues_of_dual (χ ^ w) mem
    simp only [MonoidHom.pow_apply, apply hφ] at this
    exact this ▸ Multiset.forall_mem_map_iff.2 fun α hα => (h.pure hφ i mem α hα).dual
  · rw [apply hφ]
    exact mul_mem (natCast_mem _ _) (h.isTrace.apply_inv_mem E.toSubfield fun k => pow_mul φ i k ▸ hE.2 hφ _)

end FontaineMazurTheory.Character
