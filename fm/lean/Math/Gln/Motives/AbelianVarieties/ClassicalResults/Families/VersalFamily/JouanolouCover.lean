import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Statements

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.VersalFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace VersalFamilyCover
open MvPolynomial

theorem int_ext {X : Scheme.{0}} (a b : X ⟶ Spec (.of ℤ)) : a = b :=
  specZIsTerminal.hom_ext _ _

theorem eq_of_isCoords (hC : LCoords) {S : Type} [CommRing S] {n : ℕ} {y y' : Spec (.of S) ⟶ PP ℤ n} {x : Fin (n + 1) → S}
    (h : IsCoords y x) (h' : IsCoords y' x) : y = y' :=
  ((hC ℤ S n).2.2.2 y y' x x h h' (int_ext _ _)).mpr ⟨1, by simp⟩

theorem map_aeval' {σ W S : Type} [CommRing W] [Algebra ℤ W] [CommRing S] [Algebra ℤ S] (φ : W →+* S) (x : σ → W) (g : MvPolynomial σ ℤ) :
    φ (aeval x g) = aeval (φ ∘ x) g := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem aeval_mem_span {n : ℕ} {W : Type} [CommRing W] (x : Fin (n + 1) → W) {g : MvPolynomial (Fin (n + 1)) ℤ} {k : ℕ}
    (hk : 0 < k) (hg : g.IsHomogeneous k) : aeval x g ∈ Ideal.span (Set.range x) := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_aeval']
  have h0 : Ideal.Quotient.mk (Ideal.span (Set.range x)) ∘ x = 0 :=
    funext fun j => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
  have h1 : constantCoeff g = 0 := hg.coeff_eq_zero (by simpa using hk.ne)
  rw [h0, aeval_zero, h1, map_zero]

theorem exists_isUnit {S : Type} [CommRing S] [IsLocalRing S] {r : ℕ} {a b : Fin r → S} (h : ∑ i, a i * b i = 1) :
    ∃ i, IsUnit (b i) := by
  by_contra hn
  have hm : ∑ i, a i * b i ∈ IsLocalRing.maximalIdeal S :=
    Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ fun hi => hn ⟨i, hi⟩
  rw [h] at hm
  exact hm isUnit_one

theorem range_subset {W : Type} [CommRing W] {Y : Scheme.{0}} (c : Spec (.of W) ⟶ Y) (V : Y.Opens)
    (h : ∀ (S : Type) [CommRing S] [IsLocalRing S] (φ : W →+* S), ⊤ ≤ (sp φ ≫ c) ⁻¹ᵁ V) : Set.range c ⊆ Set.range V.ι := by
  rintro _ ⟨p, rfl⟩
  rw [Scheme.Opens.range_ι]
  have := PrimeSpectrum.isPrime (R := W) p
  have hp := h (Localization.AtPrime (PrimeSpectrum.asIdeal p)) (algebraMap W _) (Set.mem_univ (IsLocalRing.closedPoint _))
  have he : sp (algebraMap W (Localization.AtPrime (PrimeSpectrum.asIdeal p))) (IsLocalRing.closedPoint _) = p :=
    PrimeSpectrum.ext (Localization.AtPrime.under_maximalIdeal (I := PrimeSpectrum.asIdeal p))
  have hp' : c (sp (algebraMap W (Localization.AtPrime (PrimeSpectrum.asIdeal p))) (IsLocalRing.closedPoint _)) ∈ V := hp
  exact (congrArg (fun z => c z ∈ V) he).mp hp'

theorem exists_sp_eq {R S : Type} [CommRing R] [CommRing S] (a : Spec (.of S) ⟶ Spec (.of R)) : ∃ φ : R →+* S, sp φ = a :=
  ⟨(Spec.preimage a).hom, Spec.map_preimage a⟩

theorem sp_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (φ : R →+* S) (ψ : S →+* T) :
    sp ψ ≫ sp φ = sp (ψ.comp φ) := (Spec.map_comp _ _).symm

theorem specMap_inj₆ {R S : Type} [CommRing R] [CommRing S] {φ ψ : R →+* S} (h : sp φ = sp ψ) : φ = ψ :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem exists_pullback {A : Type} [CommRing A] (J : Ideal A) {X Y : Scheme.{0}} (j : X ⟶ Y) [IsClosedImmersion j]
    (c : Spec (.of (A ⧸ J)) ⟶ Y) : ∃ (I : Ideal A) (ρ : A ⧸ J →+* A ⧸ I) (q : Spec (.of (A ⧸ I)) ⟶ X),
      ρ.comp (Ideal.Quotient.mk J) = Ideal.Quotient.mk I ∧ IsPullback (sp ρ) q c j := by
  have h0 : IsClosedImmersion (sp (Ideal.Quotient.mk J)) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have h1 : IsClosedImmersion (pullback.fst c j ≫ sp (Ideal.Quotient.mk J)) := inferInstance
  obtain ⟨I, e, he⟩ := IsClosedImmersion.Spec_iff.mp h1
  obtain ⟨ρ, hρ⟩ := exists_sp_eq (R := A ⧸ J) (S := A ⧸ I) (e.inv ≫ pullback.fst c j)
  refine ⟨I, ρ, e.inv ≫ pullback.snd c j, specMap_inj₆ ?_, ?_⟩
  · rw [← sp_comp, hρ, Category.assoc, he, e.inv_hom_id_assoc]
  · rw [hρ]
    exact IsPullback.of_iso_pullback ⟨by rw [Category.assoc, Category.assoc, pullback.condition]⟩ e.symm rfl rfl

end VersalFamilyCover

open VersalFamilyCover MvPolynomial in
theorem cover (hC : LCoords) (hK : PuncturedConeMap) (hO : LOpenProj) : LCover := by
  intro H n em V hem
  let V' : (PP ℤ n).Opens := (V.ι ≫ em).coborderRange
  let j : V.toScheme ⟶ V'.toScheme := (V.ι ≫ em).liftCoborder
  have hj : j ≫ V'.ι = V.ι ≫ em := (V.ι ≫ em).liftCoborder_ι
  have hjc : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion (V.ι ≫ em).liftCoborder)
  obtain ⟨r, f, ⟨k, hk, hf⟩, hV'⟩ := hO n V'
  let e : Fin (n + 1) ⊕ Fin r ≃ Fin (n + 1 + r) := finSumFinEquiv
  let A := MvPolynomial (Fin (n + 1 + r)) ℤ
  let x₀ : Fin (n + 1) → A := fun i => X (e (.inl i))
  let s : A := ∑ i, X (e (.inr i)) * aeval x₀ (f i)
  have hs : ∀ (S : Type) [CommRing S] (φ : A →+* S), φ s = ∑ i, φ (X (e (.inr i))) * aeval (φ ∘ x₀) (f i) := by
    intro S _ φ
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_aeval']
  let J : Ideal A := Ideal.span {s - 1}
  have hJ : Ideal.Quotient.mk J s = 1 := by
    rw [← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq]
    exact Ideal.subset_span rfl
  have hJ' : ∀ (S : Type) [CommRing S] (φ : A ⧸ J →+* S),
      ∑ i, φ (Ideal.Quotient.mk J (X (e (.inr i)))) * aeval (φ ∘ Ideal.Quotient.mk J ∘ x₀) (f i) = 1 := by
    intro S _ φ
    have := hs S (φ.comp (Ideal.Quotient.mk J))
    rw [RingHom.comp_apply, hJ, map_one] at this
    exact this.symm
  obtain ⟨c, hc⟩ := hK (A ⧸ J) n (Ideal.Quotient.mk J ∘ x₀) (by
    rw [Ideal.eq_top_iff_one, ← hJ, hs]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (aeval_mem_span _ hk (hf i)))
  have hcV : Set.range c ⊆ Set.range V'.ι := range_subset c V' fun S _ _ φ =>
    (hV' S _ _ (hc S φ)).mpr (exists_isUnit (hJ' S φ))
  let c' : Spec (.of (A ⧸ J)) ⟶ V'.toScheme := IsOpenImmersion.lift V'.ι c hcV
  have hc' : c' ≫ V'.ι = c := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨I, ρ, q, hρ, hq⟩ := exists_pullback J j c'
  have hρ' : ∀ a, ρ (Ideal.Quotient.mk J a) = Ideal.Quotient.mk I a := fun a => RingHom.congr_fun hρ a
  have hfac : ∀ {Z Y : Scheme.{0}} (U : Y.Opens) (a : Z ⟶ U.toScheme), ⊤ ≤ (a ≫ U.ι) ⁻¹ᵁ U := by
    intro Z Y U a
    rw [Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self]
    exact le_rfl
  have hlift : ∀ {Z : Scheme.{0}} (u : Z ⟶ H), ⊤ ≤ u ⁻¹ᵁ V → ∃ u' : Z ⟶ V.toScheme, u' ≫ V.ι = u := by
    intro Z u hu
    refine ⟨IsOpenImmersion.lift V.ι u ?_, IsOpenImmersion.lift_fac _ _ _⟩
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hu (Set.mem_univ p)
  refine ⟨r, n + 1 + r, f, e, I, q ≫ V.ι, hfac V q, ⟨k, hk, hf⟩, fun S _ _ u x y => ⟨?_, ?_⟩, fun S _ _ u x hu hx => ?_⟩
  · rintro ⟨φ, rfl, hφ⟩
    have hx : (φ.comp ρ) ∘ Ideal.Quotient.mk J ∘ x₀ = x := funext fun i => (congrArg φ (hρ' _)).trans (hφ (.inl i))
    have hy : ∀ i, (φ.comp ρ) (Ideal.Quotient.mk J (X (e (.inr i)))) = y i := fun i => (congrArg φ (hρ' _)).trans (hφ (.inr i))
    refine ⟨by rw [← Category.assoc]; exact hfac V _, ?_, ?_⟩
    · have h1 := hc S (φ.comp ρ)
      rw [hx, ← sp_comp, ← hc', Category.assoc, hq.w_assoc, hj] at h1
      simpa only [Category.assoc] using h1
    · have h1 := hJ' S (φ.comp ρ)
      rw [hx] at h1
      simpa only [hy] using h1
  · rintro ⟨hu, hx, hy⟩
    obtain ⟨u', rfl⟩ := hlift u hu
    let θ : A →+* S := eval₂Hom (Int.castRingHom S) (Sum.elim x y ∘ e.symm)
    have hθ : ∀ i, θ (X (e i)) = Sum.elim x y i := fun i =>
      (eval₂Hom_X' _ _ _).trans (congrArg (Sum.elim x y) (e.symm_apply_apply i))
    have hθx : θ ∘ x₀ = x := funext fun i => hθ (.inl i)
    have hθs : θ s = 1 := by
      rw [hs, hθx, ← hy]
      exact Finset.sum_congr rfl fun i _ => by rw [hθ]; rfl
    let ψ : A ⧸ J →+* S := Ideal.Quotient.lift J θ fun a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [map_mul, map_sub, hθs, map_one, sub_self, mul_zero]
    have h1 : IsCoords (sp ψ ≫ c) x := hθx ▸ hc S ψ
    have h2 : sp ψ ≫ c' = u' ≫ j := by
      rw [← cancel_mono V'.ι, Category.assoc, Category.assoc, hc', hj, ← Category.assoc]
      exact eq_of_isCoords hC h1 hx
    obtain ⟨φ, hφ⟩ := exists_sp_eq (hq.lift _ _ h2)
    refine ⟨φ, by rw [hφ, hq.lift_snd_assoc], fun i => ?_⟩
    have h3 : φ.comp ρ = ψ := specMap_inj₆ (by rw [← sp_comp, hφ, hq.lift_fst])
    rw [← hθ i, ← hρ']
    exact RingHom.congr_fun h3 _
  · obtain ⟨u', rfl⟩ := hlift u hu
    refine (hV' S _ x hx).mp ?_
    rw [Category.assoc, ← hj, ← Category.assoc]
    exact hfac V' _

end AbelianMotives.ClassicalResults₂.VersalFamily
