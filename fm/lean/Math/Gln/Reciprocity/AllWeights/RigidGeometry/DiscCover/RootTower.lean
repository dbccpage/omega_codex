import Gln.Reciprocity.AllWeights.RigidGeometry.DiscCover.DeckGroup

noncomputable section

open DeRhamLocal Polynomial

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

variable (p) in
structure Shift where
  Ψ : TateIntegralClosure₂ p ≃ₐ[ℂ_[p]] TateIntegralClosure₂ p
  norm_eq : ∀ f, ‖Ψ f‖ = ‖f‖
  map_T : Ψ (algebraMap _ _ (Tate.T p)) = algebraMap _ _ (Tate.T p) ^ p
  map_mem : ∀ r : Tate p, ∃ r' : Tate p, Ψ (algebraMap _ _ r) = algebraMap _ _ r'
  conj : ∀ h : Deck p, h.1.2 = 1 → ∃ h' : Deck p, h'.1.2 = 1 ∧ ∀ f : TateIntegralClosure₂ p, Ψ (h' • f) = h • Ψ f
  fixed : ∀ f : TateIntegralClosure₂ p, (∀ h : Deck p, h.1.2 = 1 → (∀ n : ℕ, h • (Ψ ^ n).symm (algebraMap _ _ (Tate.T p)) =
    (Ψ ^ n).symm (algebraMap _ _ (Tate.T p))) → h • f = f) → ∃ (n : ℕ) (r : Tate p), (Ψ ^ n) f = algebraMap _ _ r

namespace Tower

theorem exists_equiv {R S L M : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [Field L] [Field M]
    [Algebra R L] [Algebra S M] [IsAlgClosed L] [IsAlgClosed M] [Algebra.IsAlgebraic R L] [Algebra.IsAlgebraic S M]
    (hL : Function.Injective (algebraMap R L)) (hM : Function.Injective (algebraMap S M))
    (ψ : R →+* S) (inj : Function.Injective ψ) (int : ψ.IsIntegral) :
    ∃ Φ : L ≃+* M, (∀ r, Φ (algebraMap R L r) = algebraMap S M (ψ r)) ∧ ∀ z, IsIntegral S (Φ z) ↔ IsIntegral R z := by
  letI : Algebra R S := ψ.toAlgebra
  letI : Algebra R M := ((algebraMap S M).comp ψ).toAlgebra
  haveI : IsScalarTower R S M := .of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsIntegral R S := ⟨int⟩
  haveI : Module.IsTorsionFree R L := Module.isTorsionFree_iff_algebraMap_injective.2 hL
  haveI : Module.IsTorsionFree R M := Module.isTorsionFree_iff_algebraMap_injective.2 (hM.comp inj)
  haveI : IsAlgClosure R L := ⟨inferInstance, inferInstance⟩
  haveI : IsAlgClosure R M := ⟨inferInstance, Algebra.IsAlgebraic.trans R S M⟩
  refine ⟨(IsAlgClosure.equiv R L M).toRingEquiv, fun r => (IsAlgClosure.equiv R L M).commutes r, fun z => ?_⟩
  rw [← isIntegral_algEquiv (IsAlgClosure.equiv R L M)]
  exact ⟨fun h => isIntegral_trans _ h, fun h => h.tower_top⟩

theorem isIntegral_of_span {R S ι : Type} [CommRing R] [CommRing S] [Fintype ι] (ψ : R →+* S) (t : ι → S)
    (span : ∀ f, ∃ r : ι → R, f = ∑ i, ψ (r i) * t i) : ψ.IsIntegral := by
  letI : Algebra R S := ψ.toAlgebra
  haveI : Module.Finite R S := Module.Finite.of_surjective (Fintype.linearCombination R t) fun f => by
    obtain ⟨r, hr⟩ := span f
    exact ⟨r, by rw [hr, Fintype.linearCombination_apply]; rfl⟩
  exact fun f => IsIntegral.of_finite R f

def union {K L : Type} [Field K] [Field L] [Algebra K L] (Φ : L ≃+* L)
    (mem : ∀ k : K, ∃ k' : K, Φ (algebraMap K L k) = algebraMap K L k') : IntermediateField K L :=
  have up : ∀ (m n : ℕ) (z : L), (∃ k : K, (Φ ^ n) z = algebraMap K L k) → ∃ k : K, (Φ ^ (m + n)) z = algebraMap K L k := by
    intro m n z h
    induction m with
    | zero => simpa using h
    | succ m ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨k', hk'⟩ := mem k
      refine ⟨k', ?_⟩
      rw [Nat.add_right_comm, pow_succ', RingAut.mul_apply, hk, hk']
  { carrier := {z | ∃ (n : ℕ) (k : K), (Φ ^ n) z = algebraMap K L k}
    add_mem' := by
      rintro a b ⟨m, ha⟩ ⟨n, hb⟩
      obtain ⟨k, hk⟩ := up n m a ha
      obtain ⟨k', hk'⟩ := up m n b hb
      exact ⟨m + n, k + k', by rw [map_add, map_add, hk', add_comm m n, hk]⟩
    mul_mem' := by
      rintro a b ⟨m, ha⟩ ⟨n, hb⟩
      obtain ⟨k, hk⟩ := up n m a ha
      obtain ⟨k', hk'⟩ := up m n b hb
      exact ⟨m + n, k * k', by rw [map_mul, map_mul, hk', add_comm m n, hk]⟩
    algebraMap_mem' := fun k => ⟨0, k, rfl⟩
    inv_mem' := by
      rintro a ⟨n, k, hk⟩
      exact ⟨n, k⁻¹, by rw [map_inv₀, map_inv₀, hk]⟩ }

theorem norm_T : ‖Tate.T p‖ = 1 := by
  simpa using Tate.norm_T_sub (p := p) (c := 0) (by simp)

theorem algebraMap_tate_algebraicClosure_injective : Function.Injective (algebraMap (Tate p) (TateFractionAlgebraicClosure p)) := by
  rw [IsScalarTower.algebraMap_eq (Tate p) (Frac p) (TateFractionAlgebraicClosure p)]
  exact (algebraMap (Frac p) (TateFractionAlgebraicClosure p)).injective.comp (IsFractionRing.injective _ _)

theorem algebraMap_Clo_Om_injective : Function.Injective (algebraMap (TateIntegralClosure₂ p) (TateFractionAlgebraicClosure p)) :=
  IsIntegralClosure.algebraMap_injective (TateIntegralClosure₂ p) (Tate p) (TateFractionAlgebraicClosure p)

theorem exists_restrict (Φ : TateFractionAlgebraicClosure p ≃+* TateFractionAlgebraicClosure p) (int : ∀ z, IsIntegral (Tate p) (Φ z) ↔ IsIntegral (Tate p) z)
    (const : ∀ c : ℂ_[p], Φ (algebraMap (Tate p) _ (algebraMap _ _ c)) = algebraMap (Tate p) _ (algebraMap _ _ c)) :
    ∃ Ψ : TateIntegralClosure₂ p ≃ₐ[ℂ_[p]] TateIntegralClosure₂ p, ∀ f, algebraMap _ (TateFractionAlgebraicClosure p) (Ψ f) = Φ (algebraMap _ (TateFractionAlgebraicClosure p) f) :=
  ⟨{ toFun := fun f => ⟨Φ f.1, (int _).2 f.2⟩
     invFun := fun f => ⟨Φ.symm f.1, (int _).1 (by rw [Φ.apply_symm_apply]; exact f.2)⟩
     left_inv := fun f => Subtype.ext (Φ.symm_apply_apply _)
     right_inv := fun f => Subtype.ext (Φ.apply_symm_apply _)
     map_mul' := fun f g => Subtype.ext (map_mul Φ f.1 g.1)
     map_add' := fun f g => Subtype.ext (map_add Φ f.1 g.1)
     commutes' := fun c => Subtype.ext (const c) }, fun _ => rfl⟩

end Tower

open Tower in
variable (p) in
theorem nonempty_shift : Nonempty (Shift p) := by
  obtain ⟨ψ, iso, ψT, span⟩ := Tate.exists_expand (p := p)
  have inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    rw [← norm_eq_zero, ← iso, ha, norm_zero]
  haveI : Algebra.IsAlgebraic (Tate p) (Frac p) := IsLocalization.isAlgebraic _ (nonZeroDivisors (Tate p))
  haveI : Algebra.IsAlgebraic (Tate p) (TateFractionAlgebraicClosure p) := Algebra.IsAlgebraic.trans (Tate p) (Frac p) (TateFractionAlgebraicClosure p)
  obtain ⟨Φ, hΦ, int⟩ := exists_equiv (algebraMap_tate_algebraicClosure_injective (p := p)) (algebraMap_tate_algebraicClosure_injective (p := p)) ψ.toRingHom inj
    (isIntegral_of_span _ (fun i : Fin p => Tate.T p ^ (i : ℕ)) fun f => (span f).imp fun _ h => h.2)
  replace hΦ : ∀ r, Φ (algebraMap (Tate p) (TateFractionAlgebraicClosure p) r) = algebraMap (Tate p) (TateFractionAlgebraicClosure p) (ψ r) := hΦ
  obtain ⟨Ψ, hΨ⟩ := exists_restrict Φ int fun c => by rw [hΦ, ψ.commutes]
  have tow : ∀ r : Tate p, algebraMap (TateIntegralClosure₂ p) (TateFractionAlgebraicClosure p) (algebraMap _ _ r) = algebraMap _ _ r := fun _ => rfl
  have on : ∀ r : Tate p, Ψ (algebraMap _ _ r) = algebraMap _ _ (ψ r) := fun r =>
    algebraMap_Clo_Om_injective (by rw [hΨ, tow, tow, hΦ])
  have hpow : ∀ (n : ℕ) f, algebraMap _ (TateFractionAlgebraicClosure p) ((Ψ ^ n) f) = (Φ ^ n) (algebraMap _ (TateFractionAlgebraicClosure p) f) := by
    intro n f
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ', AlgEquiv.mul_apply, RingAut.mul_apply, hΨ, ih]
  have back : ∀ r : Tate p, Ψ.symm (algebraMap _ _ (ψ r)) = algebraMap _ _ r := fun r => by
    rw [← on, Ψ.symm_apply_apply]
  have root : ‖Ψ.symm (algebraMap _ _ (Tate.T p))‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) (Fact.out : p.Prime).ne_zero, ← TateIntegralClosure₂.norm_pow, ← map_pow, ← map_pow,
      ← ψT, back, TateIntegralClosure₂.norm_algebraMap, norm_T]
  have le₁ : ∀ f, ‖Ψ f‖ ≤ ‖f‖ := TateIntegralClosure₂.norm_map_le TateIntegralClosure₂.norm_pow (Ψ : TateIntegralClosure₂ p →+* TateIntegralClosure₂ p) fun r => by
    change ‖Ψ _‖ ≤ _
    rw [on, TateIntegralClosure₂.norm_algebraMap, iso]
  have le₂ : ∀ f, ‖Ψ.symm f‖ ≤ ‖f‖ := TateIntegralClosure₂.norm_map_le TateIntegralClosure₂.norm_pow (Ψ.symm : TateIntegralClosure₂ p →+* TateIntegralClosure₂ p) fun f => by
    change ‖Ψ.symm _‖ ≤ _
    obtain ⟨r, hr, e⟩ := span f
    conv_lhs => rw [e, map_sum, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
    rw [map_mul, map_mul, back, map_pow, map_pow]
    refine (norm_mul_le _ _).trans ?_
    rw [TateIntegralClosure₂.norm_pow, root, one_pow, mul_one, TateIntegralClosure₂.norm_algebraMap]
    exact hr i
  have frac : ∀ k : Frac p, ∃ k' : Frac p, Φ (algebraMap _ (TateFractionAlgebraicClosure p) k) = algebraMap _ (TateFractionAlgebraicClosure p) k' := by
    intro k
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Tate p) k
    refine ⟨algebraMap _ _ (ψ a) / algebraMap _ _ (ψ b), ?_⟩
    simp only [map_div₀, ← IsScalarTower.algebraMap_apply, hΦ]
  refine ⟨⟨Ψ, fun f => le_antisymm (le₁ f) ?_, by rw [on, ψT, map_pow], fun r => ⟨_, on r⟩, fun h one => ?_, fun f fix => ?_⟩⟩
  · simpa using le₂ (Ψ f)
  · refine ⟨⟨((Φ.trans h.1.1).trans Φ.symm, 1), fun r => ?_⟩, rfl, fun f => algebraMap_Clo_Om_injective ?_⟩
    · change Φ.symm (h.1.1 (Φ _)) = algebraMap _ _ ((1 : PadicAbsoluteGaloisGroup₃ p) • r)
      rw [hΦ, h.2, one, one_smul, one_smul, ← hΦ, Φ.symm_apply_apply]
    · rw [hΨ, Deck.algebraMap_smul, Deck.algebraMap_smul, hΨ]
      exact Φ.apply_symm_apply _
  · haveI : CharZero (Frac p) := charZero_of_injective_algebraMap (IsFractionRing.injective (Tate p) (Frac p))
    have mem : algebraMap _ (TateFractionAlgebraicClosure p) f ∈ union Φ frac := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup (union Φ frac), IntermediateField.mem_fixedField_iff]
      intro σ hσ
      obtain ⟨h, one, hh⟩ := Deck.exists_of_gal σ
      rw [← hh, ← Deck.algebraMap_smul, fix h one]
      intro n
      apply algebraMap_Clo_Om_injective
      rw [Deck.algebraMap_smul, hh]
      refine (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ _ ⟨n, algebraMap _ _ (Tate.T p), ?_⟩
      rw [← hpow, AlgEquiv.apply_symm_apply, tow, ← IsScalarTower.algebraMap_apply]
    obtain ⟨n, k, hk⟩ := mem
    rw [← hpow] at hk
    have ik : IsIntegral (Tate p) k := by
      rw [← isIntegral_algebraMap_iff (B := TateFractionAlgebraicClosure p), ← hk]
      exact ((Ψ ^ n) f).2
    obtain ⟨r, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral ik
    exact ⟨n, r, algebraMap_Clo_Om_injective (by rw [hk, tow, ← IsScalarTower.algebraMap_apply])⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc
