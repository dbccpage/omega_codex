import Gln.Results.Clauses.AbelianVarieties.Statements.HomomorphismSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj NumberField IsDedekindDomain Filter Matrix Polynomial
open scoped ComplexConjugate Classical

namespace WeilPolynomial

def endIterate {C : Type*} [Category C] {X : C} (π : X ⟶ X) : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | j + 1 => endIterate π j ≫ π

theorem isMonHom_iter {k : Type} [Field k] (B : AbelianVariety k) (π : B.X ⟶ B.X) (h : IsMonHom π) (j : ℕ) : IsMonHom (endIterate π j) := by
  induction j with
  | zero => exact inferInstanceAs (IsMonHom (𝟙 B.X))
  | succ j ih => exact inferInstanceAs (IsMonHom (endIterate π j ≫ π))

theorem induces_iter {k : Type} [Field k] (B : AbelianVariety k) {ℓ n : ℕ} [Fact ℓ.Prime] (S : Coord ℓ n B.Pt) (π : B.X ⟶ B.X)
    (F : Matrix (Fin n) (Fin n) ℚ_[ℓ]) (h : S.Induces S (· ≫ π) F) (j : ℕ) : S.Induces S (· ≫ endIterate π j) (F ^ j) := by
  induction j with
  | zero => intro x; simp [endIterate]
  | succ j ih =>
    intro x
    have h1 := h ((F ^ j) *ᵥ x)
    have h2 := ih x
    simp only at h1 h2 ⊢
    rw [pow_succ', ← Matrix.mulVec_mulVec, h1, h2, endIterate, Category.assoc]

theorem induces_comp {k : Type} [Field k] (B : AbelianVariety k) {ℓ n : ℕ} [Fact ℓ.Prime] (S : Coord ℓ n B.Pt) (α β : B.X ⟶ B.X)
    (F M : Matrix (Fin n) (Fin n) ℚ_[ℓ]) (h : S.Induces S (· ≫ α) F) (h' : S.Induces S (· ≫ β) M) : S.Induces S (· ≫ (α ≫ β)) (M * F) := by
  intro x
  have h1 := h' (F *ᵥ x)
  have h2 := h x
  simp only at h1 h2 ⊢
  rw [← Matrix.mulVec_mulVec, h1, h2, Category.assoc]

theorem residueFieldCard_place_ne_zero {K : Type} [Field K] [NumberField K] (v : Place K) : ResidueFieldCard₂ v ≠ 0 := by
  unfold ResidueFieldCard₂
  rw [Ne, Ideal.absNorm_eq_zero_iff]
  exact v.ne_bot

end WeilPolynomial

open WeilPolynomial in
theorem weil_holds (h₁ : St_reduction) (h₂ : St_charpoly) (h₃ : St_weil_bound) (h₄ : St_coordinates) (h₅ : St_dimension) : Weil := by
  intro K _ _ A
  obtain ⟨g, hg, -, -⟩ := h₅ K A
  filter_upwards [h₁ K A g hg] with v ⟨R⟩
  have hfin : Finite (IsLocalRing.ResidueField (ringAt v)) := Nat.finite_of_card_ne_zero (R.card ▸ residueFieldCard_place_ne_zero v)
  obtain ⟨p, hp⟩ := CharP.exists (IsLocalRing.ResidueField (ringAt v))
  have : Fact p.Prime := ⟨CharP.char_is_prime (IsLocalRing.ResidueField (ringAt v)) p⟩
  have hc := fun α hα => h₂ (AlgebraicClosure (IsLocalRing.ResidueField (ringAt v))) p R.B g α R.smoothB hα
  choose! Pol hPol using hc
  refine ⟨Pol R.π, fun φ j => -(Pol (endIterate R.π j ≫ R.bar φ)).nextCoeff, ?_, ?_⟩
  · intro z hz
    have := h₃ _ R.A₀ R.B R.pr₁ R.π₀ R.π _ R.geometric (R.card ▸ R.power) R.lifts.2 (hPol _ R.lifts.1).2.2 z hz
    rw [this, R.card]
  intro ℓ _ n ρ S hℓ
  obtain ⟨T, e, hpt, hρ⟩ := (h₄ K ℓ A).2 _ ρ S
  have hℓ' : (ℓ : AlgebraicClosure (IsLocalRing.ResidueField (ringAt v))) ≠ 0 := fun h => hℓ ((R.cast_zero ℓ).1 h)
  have hconj : ∀ σ, e.conj (ρ σ) = Matrix.toLin' (T.ρ σ).val := fun σ => by
    refine LinearMap.ext fun x => ?_
    rw [LinearEquiv.conj_apply_apply, hρ, e.apply_symm_apply, Matrix.toLin'_apply]
  refine ⟨fun σ hσ => ?_, fun σ hσ => ?_⟩
  · refine LinearMap.ext fun a => e.injective ?_
    rw [hρ, (R.tate ℓ T σ hℓ).1 hσ]
    simp
  obtain ⟨C, hπ, hbar⟩ := (R.tate ℓ T σ hℓ).2 hσ
  refine ⟨?_, fun φ f j hφ hf => ?_⟩
  · rw [← e.charpoly_conj, hconj, Matrix.charpoly_toLin']
    exact ((hPol _ R.lifts.1).2.2 ℓ _ C _ hℓ' hπ).1
  have hM : T.Induces T φ (LinearMap.toMatrix' (e.conj f)) := fun x => by
    have := hf (e.symm x)
    rw [hpt, hpt, e.apply_symm_apply] at this
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix', LinearEquiv.conj_apply_apply]
    exact this.symm
  have hmon : IsMonHom (endIterate R.π j ≫ R.bar φ) := by
    have := isMonHom_iter R.B R.π R.lifts.1 j
    have := (R.bar_spec φ hφ).1
    infer_instance
  have hch := ((hPol _ hmon).2.2 ℓ _ C _ hℓ' (induces_comp R.B C _ _ _ _ (induces_iter R.B C _ _ hπ j) (hbar φ _ hφ hM))).1
  have he : e.conj (f * ρ σ ^ j) = Matrix.toLin' (LinearMap.toMatrix' (e.conj f) * (T.ρ σ).val ^ j) := by
    have h := map_mul (e.conjRingEquiv) f (ρ σ ^ j)
    rw [map_pow] at h
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_pow, ← hconj]
    exact h
  rw [← LinearMap.trace_conj' _ e, he, Matrix.trace_toLin'_eq, Matrix.trace_eq_neg_charpoly_nextCoeff, hch,
    Polynomial.nextCoeff_map (RingHom.injective_int _)]
  simp

namespace WeilPolynomial
open scoped TensorProduct

theorem dvd_finrank (k B C : Type) [Field k] [CommRing B] [Algebra k B] [Module.Finite k B] [AddCommGroup C] [Module B C] [Module k C] [IsScalarTower k B C]
    [Module.Finite B C] [Module.Flat B C] (a : ℕ) (h : ∀ p : PrimeSpectrum B, Module.rankAtStalk C p = a) : a ∣ Module.finrank k C := by
  have : IsArtinianRing B := IsArtinianRing.of_finite k B
  have rk : ∀ P : MaximalSpectrum B, Module.finrank (B ⧸ P.1) ((B ⧸ P.1) ⊗[B] C) = a := fun P => by
    have := P.isMaximal
    let := Ideal.Quotient.field P.1
    have h1 := Module.rankAtStalk_baseChange (R := B) (M := C) (S := B ⧸ P.1) ⟨⊥, Ideal.isPrime_bot⟩
    rw [h, Module.rankAtStalk_eq_finrank_of_free] at h1
    exact h1
  obtain ⟨b⟩ := Module.nonempty_basis_of_flat_of_finrank_eq B C a rk
  rw [(b.equivFun.restrictScalars k).finrank_eq, Module.finrank_pi_fintype]
  simp

theorem dvd_finrank_spec {k B C : CommRingCat.{0}} (hk : IsField k) (φ : k ⟶ B) (ψ : B ⟶ C) (hφ : φ.hom.Finite) (hψ : ψ.hom.Finite) (hψ' : ψ.hom.Flat) (a : ℕ)
    (h : ∀ y, Scheme.Hom.finrank (Spec.map ψ) y = a) (z) : a ∣ Scheme.Hom.finrank (Spec.map ψ ≫ Spec.map φ) z := by
  let := hk.toField
  have hflat : (φ ≫ ψ).hom.Flat := by
    let := (φ ≫ ψ).hom.toAlgebra
    exact inferInstanceAs (Module.Flat k C)
  rw [← Spec.map_comp, Scheme.Hom.finrank_SpecMap_eq_finrank (f := φ ≫ ψ) (hψ.comp hφ) hflat]
  rw [Scheme.Hom.finrank_SpecMap_eq_finrank hψ hψ'] at h
  algebraize [φ.hom, ψ.hom, ψ.hom.comp φ.hom]
  change a ∣ Module.rankAtStalk (R := k) C z
  rw [Module.rankAtStalk_eq_finrank_of_free]
  exact dvd_finrank k B C a h

theorem dvd_finrank_field {k : CommRingCat.{0}} (hk : IsField k) {X Y : Scheme.{0}} (f : X ⟶ Y) (h : Y ⟶ Spec k) [IsFinite f] [Flat f] [IsFinite h] [Flat (f ≫ h)] (a : ℕ)
    (ha : ∀ y, Scheme.Hom.finrank f y = a) (z) : a ∣ Scheme.Hom.finrank (f ≫ h) z := by
  have : IsAffine Y := isAffine_of_isAffineHom h
  have : IsAffine X := isAffine_of_isAffineHom f
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (Y.isoSpec.inv ≫ h)
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (X.isoSpec.inv ≫ f ≫ Y.isoSpec.hom)
  have h1 : IsFinite (Spec.map φ) := by rw [hφ]; infer_instance
  have h2 : IsFinite (Spec.map ψ) := by rw [hψ]; infer_instance
  have h3 : Flat (Spec.map ψ) := by rw [hψ]; infer_instance
  have h4 : ∀ y, Scheme.Hom.finrank (Spec.map ψ) y = a := fun y => by
    rw [Scheme.Hom.finrank_of_isPullback X.isoSpec.inv (Spec.map ψ) f Y.isoSpec.inv (IsPullback.of_horiz_isIso ⟨by simp [hψ]⟩), ha]
  have := dvd_finrank_spec hk φ ψ ((IsFinite.SpecMap_iff _).1 h1) ((IsFinite.SpecMap_iff _).1 h2) (Flat.SpecMap_iff.1 h3) a h4 z
  have e : Spec.map ψ ≫ Spec.map φ = X.isoSpec.inv ≫ f ≫ h := by simp [hφ, hψ]
  rwa [e, Scheme.Hom.finrank_comp_left_of_isIso] at this

end WeilPolynomial

theorem finrank_comp : St_finrank_comp := by
  intro X Y Z f h a _ _ _ _ _ _ _ _ _ _ _ ha z
  let g := Z.fromSpecResidueField z
  let h' := pullback.snd h g
  let f' := pullback.snd f (pullback.fst h g)
  have hp : IsPullback (pullback.fst f (pullback.fst h g)) (f' ≫ h') (f ≫ h) g := (IsPullback.of_hasPullback _ _).paste_vert (IsPullback.of_hasPullback _ _)
  have : Flat (f' ≫ h') := MorphismProperty.of_isPullback hp inferInstance
  obtain ⟨t⟩ : Nonempty (Spec (Z.residueField z)) := inferInstance
  have key := WeilPolynomial.dvd_finrank_field (Field.toIsField (Z.residueField z)) f' h' a (fun y => by rw [Scheme.Hom.finrank_pullback_snd, ha]) t
  rwa [Scheme.Hom.finrank_of_isPullback _ _ _ _ hp, Scheme.fromSpecResidueField_apply] at key

end MainClauses.AbelianCuspForms
