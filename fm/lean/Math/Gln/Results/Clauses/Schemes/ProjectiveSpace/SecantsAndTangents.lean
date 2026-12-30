import Gln.Results.Clauses.Motives.Correspondences.GeometricSteps

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties ReciprocityAllWeights.EtaleCohomologyOfVarieties.HomogeneousCoordinates TrivSqZeroExt HomogeneousLocalization
open UnitarySimilitudeShimura (Sp spectrumMap₂)

namespace MainClauses.ArithmeticGeometry.Chow

attribute [local instance] MvPolynomial.gradedAlgebra

namespace Secant

theorem lift_open {T : Scheme.{0}} {B C : Type} [CommRing B] [CommRing C] (j : Sp B ⟶ T) [IsOpenImmersion j] (g : Sp C ⟶ T)
    (h : Set.range g ⊆ Set.range j) : ∃ φ : B →+* C, g = spectrumMap₂ φ ≫ j := by
  obtain ⟨φ, hφ⟩ := exists_base (B := .of C) (IsOpenImmersion.lift j g h)
  exact ⟨φ, by rw [← IsOpenImmersion.lift_fac j g h, hφ]⟩

theorem specMap_comp_eq₁₁ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) : spectrumMap₂ g ≫ spectrumMap₂ f = spectrumMap₂ (g.comp f) :=
  (Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)).symm

theorem spm_injective₂ {A B : Type} [CommRing A] [CommRing B] {f g : A →+* B} (h : spectrumMap₂ f = spectrumMap₂ g) : f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem eq_zero_of_dense {T U : Scheme.{0}} (j : U ⟶ T) (hj : DenseRange j) {B : Type} [CommRing B] (o : Sp B ⟶ T) [IsOpenImmersion o] (f : B)
    (h : ∀ (F : Type) [Field F] (φ : B →+* F) (u : Sp F ⟶ U), u ≫ j = spectrumMap₂ φ ≫ o → φ f = 0) {L : Type} [Field L] (σ : B →+* L) : σ f = 0 := by
  by_contra ne
  have op : IsOpen (o '' ((PrimeSpectrum.basicOpen f : TopologicalSpace.Opens (PrimeSpectrum B)) : Set (PrimeSpectrum B))) :=
    o.isOpenEmbedding.isOpenMap _ (PrimeSpectrum.basicOpen f).isOpen
  obtain ⟨u, z, hz, e⟩ := hj.exists_mem_open op ⟨_, ⟨RingHom.ker σ, RingHom.ker_isPrime σ⟩, ne, rfl⟩
  have pt (q : Spec (U.residueField u)) : (U.fromSpecResidueField u ≫ j) q = o z := by
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply, e]
  obtain ⟨φ, hφ⟩ := lift_open (C := U.residueField u) o (U.fromSpecResidueField u ≫ j) (by rintro _ ⟨q, rfl⟩; exact ⟨z, (pt q).symm⟩)
  have zero := h (U.residueField u) φ (U.fromSpecResidueField u) hφ
  have e' : o (spectrumMap₂ φ ⟨⊥, Ideal.isPrime_bot⟩) = o z :=
    (Scheme.Hom.comp_apply (spectrumMap₂ φ) o _).symm.trans (hφ ▸ pt _)
  obtain rfl := o.isOpenEmbedding.injective e'
  exact hz zero

theorem exists_divided {κ B ι : Type} [CommRing κ] [CommRing B] [Fintype ι] (ρ : κ →+* B) (x y : ι → B) (F : MvPolynomial ι κ) :
    ∃ G : ι → B, F.eval₂ ρ y - F.eval₂ ρ x = ∑ q, (y q - x q) * G q ∧ ∀ (L : Type) [CommRing L] (σ : B →+* L) (v : ι → L), (∀ q, σ (y q) = σ (x q)) →
      F.eval₂ ((algebraMap L (DualNumber L)).comp (σ.comp ρ)) (fun q => inl (σ (x q)) + inr (v q)) =
        inl (σ (F.eval₂ ρ x)) + inr (∑ q, v q * σ (G q)) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C r => exact ⟨0, by simp, fun L _ σ v _ => by simp [algebraMap_eq_inl]⟩
  | add p q hp hq =>
    obtain ⟨G, h1, h2⟩ := hp
    obtain ⟨G', h1', h2'⟩ := hq
    refine ⟨G + G', ?_, fun L _ σ v h => ?_⟩
    · simp only [MvPolynomial.eval₂_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      linear_combination h1 + h1'
    · simp only [MvPolynomial.eval₂_add, Pi.add_apply, mul_add, map_add, Finset.sum_add_distrib, h2 L σ v h, h2' L σ v h, inl_add, inr_add]
      abel
  | mul_X p l hp =>
    obtain ⟨G, h1, h2⟩ := hp
    refine ⟨fun q => G q * y l + if q = l then p.eval₂ ρ x else 0, ?_, fun L _ σ v h => ?_⟩
    · simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, ← mul_assoc, ← Finset.sum_mul, ← h1]
      ring
    · rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, h2 L σ v h, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
      simp only [map_add, map_mul, apply_ite σ, map_zero, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, ← mul_assoc, ← Finset.sum_mul, h]
      generalize ∑ q, v q * σ (G q) = S
      ext
      · simp
      · simp

variable {κ : Type} [Field κ] {n : ℕ} {X : Scheme.{0}} (e : X ⟶ Space κ n) [IsClosedImmersion e]

theorem finrank_le (d : ℕ) [SmoothOfRelativeDimension d (e ≫ Space.π κ n)] (L : Type) [Field L] (s : Sp L ⟶ X) :
    Module.finrank L (Submodule.span L (tangents e L s)) ≤ d := by
  obtain ⟨B, _, _, j, u, hx, _, base, _, hu, -, -⟩ := CoordinateChartCover.exists_chart (n := d) e (s default)
  obtain ⟨σ, rfl⟩ := lift_open j s (by rintro _ ⟨q, rfl⟩; rwa [Subsingleton.elim q default])
  have := σ.domain_nontrivial
  have : Algebra.IsStandardSmooth κ B := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth d
  have rank : Module.finrank B Ω[B⁄κ] = d :=
    Module.finrank_eq_of_rank_eq (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential d)
  let β := Module.finBasisOfFinrankEq B Ω[B⁄κ] rank
  let v : Fin d → Fin (sq n + 1) → L := fun m => wedge (fun l => σ (u l)) fun l => σ (β.repr (KaehlerDifferential.D κ B (u l)) m)
  refine (Submodule.finrank_mono (t := Submodule.span L (Set.range v)) (Submodule.span_le.mpr ?_)).trans
    ((finrank_range_le_card v).trans (Fintype.card_fin d).le)
  rintro _ ⟨y, c, ⟨h1, h2⟩, hc, rfl⟩
  obtain ⟨τ, rfl⟩ := lift_open j y (by
    rintro _ ⟨q, rfl⟩
    have hq : q = spectrumMap₂ (fstHom L L L).toRingHom ⟨⊥, Ideal.isPrime_bot⟩ := by
      refine PrimeSpectrum.ext (Ideal.ext fun t => ⟨fun ht => ?_, fun ht => ?_⟩)
      · by_contra ne
        exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ht (isUnit_iff_isUnit_fst.mpr (Ne.isUnit ne)))
      · have ht : t.fst = 0 := ht
        refine q.isPrime.mem_of_pow_mem 2 ?_
        have : t ^ 2 = 0 := by ext <;> simp [pow_two, ht]
        rw [this]
        exact zero_mem _
    obtain ⟨p, rfl⟩ : ∃ p : Sp L, q = spectrumMap₂ (fstHom L L L).toRingHom p := ⟨_, hq⟩
    rw [← Scheme.Hom.comp_apply, h1, Scheme.Hom.comp_apply]
    exact ⟨_, rfl⟩)
  rw [← Category.assoc, cancel_mono, specMap_comp_eq₁₁] at h1
  have h1 (b : B) : (τ b).fst = σ b := RingHom.congr_fun (spm_injective₂ h1) b
  simp only [Category.assoc] at h2
  rw [base] at h2
  have h2 (r : κ) : τ (algebraMap κ B r) = inl (σ (algebraMap κ B r)) :=
    RingHom.congr_fun (spm_injective₂ ((specMap_comp_eq₁₁ _ _).symm.trans (h2.trans ((congrArg _ (specMap_comp_eq₁₁ _ _)).trans (specMap_comp_eq₁₁ _ _))))) r
  let _ := σ.toAlgebra
  let _ := (σ.comp (algebraMap κ B)).toAlgebra
  have : IsScalarTower κ B L := IsScalarTower.of_algebraMap_eq' rfl
  let δ : Derivation κ B L := Derivation.mk'
    { toFun := fun b => (τ b).snd
      map_add' := fun a b => by simp
      map_smul' := fun r b => by
        rw [Algebra.smul_def, map_mul, h2, RingHom.id_apply, Algebra.smul_def]
        simp
        exact Or.inl rfl }
    fun a b => by
      change (τ (a * b)).snd = σ a * (τ b).snd + σ b * (τ a).snd
      rw [map_mul, DualNumber.snd_mul, h1, h1, mul_comm (σ b)]
  have hδ (b : B) : (τ b).snd = ∑ m, δ.liftKaehlerDifferential (β m) * σ (β.repr (KaehlerDifferential.D κ B b) m) := by
    change δ b = _
    rw [← δ.liftKaehlerDifferential_comp_D]
    conv_lhs => rw [← β.sum_repr (KaehlerDifferential.D κ B b), map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, mul_comm]
    rfl
  have hu' := hu.comp (CommRingCat.ofHom τ)
  rw [Category.assoc] at hc
  obtain ⟨t, -, ht⟩ := hu'.exists_unit hc
  have ht (l) : c l = (show DualNumber L from t) * τ (u l) := ht l
  generalize (show DualNumber L from t) = t' at ht
  refine (Submodule.mem_span_range_iff_exists_fun L).mpr ⟨fun m => t'.fst ^ 2 * δ.liftKaehlerDifferential (β m), funext fun l => ?_⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v, wedge, ht, fst_mul, DualNumber.snd_mul, h1]
  have e1 := hδ (u (pair n l).1)
  have e2 := hδ (u (pair n l).2)
  calc _ = t'.fst ^ 2 * (σ (u (pair n l).1) * (τ (u (pair n l).2)).snd - (τ (u (pair n l).1)).snd * σ (u (pair n l).2)) := by
        rw [e1, e2, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
    _ = _ := by ring

theorem exists_chartMap {B : Type} [CommRing B] (g : Sp B ⟶ Space κ n) (i : Fin (n + 1))
    (h : ∀ z, g z ∈ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) κ) (MvPolynomial.X i)) :
    ∃ ψ : Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) κ) (MvPolynomial.X i) →+* B,
      g = spectrumMap₂ ψ ≫ Proj.awayι _ (MvPolynomial.X i) (X_mem i) one_pos := by
  refine lift_open _ g ?_
  rintro _ ⟨z, rfl⟩
  have := h z
  rw [← Proj.opensRange_awayι _ _ (X_mem i) one_pos] at this
  exact this

theorem coords_chartMap {B : Type} [CommRing B] (i : Fin (n + 1))
    (ψ : Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) κ) (MvPolynomial.X i) →+* B) :
    HasCoords (B := .of B) (spectrumMap₂ ψ ≫ Proj.awayι _ (MvPolynomial.X i) (X_mem i) one_pos) fun l => ψ (ratio i l) :=
  ⟨i, ψ, rfl, by simp [HomogeneousCoordinates.ratio_self], fun l => by simp [HomogeneousCoordinates.ratio_self]⟩

theorem limit_affine {T U : Scheme.{0}} (j : U ⟶ T) (a b : T ⟶ X) (k : T ⟶ Space κ (sq n)) (hj : DenseRange j)
    (base : a ≫ e ≫ Space.π κ n = b ≫ e ≫ Space.π κ n) (sec : IsSecant (j ≫ b ≫ e) (j ≫ a ≫ e) (j ≫ k))
    {B : Type} [CommRing B] (o : Sp B ⟶ T) [IsOpenImmersion o] (i : Fin (n + 1))
    (ψ χ : Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) κ) (MvPolynomial.X i) →+* B)
    (hψ : o ≫ b ≫ e = spectrumMap₂ ψ ≫ Proj.awayι _ (MvPolynomial.X i) (X_mem i) one_pos)
    (hχ : o ≫ a ≫ e = spectrumMap₂ χ ≫ Proj.awayι _ (MvPolynomial.X i) (X_mem i) one_pos)
    (w : Fin (sq n + 1) → B) (hw : HasCoords (B := .of B) (o ≫ k) w) (L : Type) [Field L] (σ : B →+* L)
    (h : (spectrumMap₂ σ ≫ o) ≫ a = (spectrumMap₂ σ ≫ o) ≫ b) : ∃ w ∈ tangents e L ((spectrumMap₂ σ ≫ o) ≫ b), HasCoords (B := .of L) ((spectrumMap₂ σ ≫ o) ≫ k) w := by
  obtain ⟨𝔞, -, h𝔞⟩ := DeRhamComparison.exists_ideal e (Proj.awayι _ (MvPolynomial.X i) (X_mem i) one_pos)
  have kψ := (h𝔞 B ψ).mp ⟨o ≫ b, (Category.assoc _ _ _).trans hψ⟩
  have kχ := (h𝔞 B χ).mp ⟨o ≫ a, (Category.assoc _ _ _).trans hχ⟩
  have bψ : o ≫ b ≫ e ≫ Space.π κ n = spectrumMap₂ (ψ.comp (const _)) := by
    refine Eq.trans ?_ (chart_π (B := .of B) i ψ)
    rw [← hψ]
    simp only [Category.assoc]
  have bχ : χ.comp (const _) = ψ.comp (const _) := by
    refine base_eq (B := .of B) ?_
    rw [← hχ]
    simp only [Category.assoc]
    rw [base, bψ]
  have same : σ.comp χ = σ.comp ψ := by
    have := congrArg (· ≫ e) h
    simp only [Category.assoc] at this
    rw [hψ, hχ, ← Category.assoc, ← Category.assoc, cancel_mono, specMap_comp_eq₁₁, specMap_comp_eq₁₁] at this
    exact spm_injective₂ this
  have one : ψ (ratio i i) = 1 := by rw [HomogeneousCoordinates.ratio_self, map_one]
  have one' : χ (ratio i i) = 1 := by rw [HomogeneousCoordinates.ratio_self, map_one]
  have gen (F : Type) [Field F] (φ : B →+* F) (u : Sp F ⟶ U) (hu : u ≫ j = spectrumMap₂ φ ≫ o) : ∃ t : F, ∀ p q,
      φ (w ((pair n).symm (p, q))) = t * (φ (ψ (ratio i p)) * φ (χ (ratio i q)) - φ (χ (ratio i p)) * φ (ψ (ratio i q))) := by
    have h1 := sec.2.2 F u (fun l => φ (ψ (ratio i l))) (fun l => φ (χ (ratio i l)))
      (by rw [reassoc_of% hu, hψ]; exact (coords_chartMap i ψ).comp (CommRingCat.ofHom φ))
      (by rw [reassoc_of% hu, hχ]; exact (coords_chartMap i χ).comp (CommRingCat.ofHom φ))
    rw [reassoc_of% hu] at h1
    obtain ⟨t, -, ht⟩ := h1.exists_unit (hw.comp (CommRingCat.ofHom φ))
    refine ⟨t, fun p q => (ht _).trans ?_⟩
    simp only [wedge, Equiv.apply_symm_apply]
  let v : Fin (n + 1) → B := fun q => w ((pair n).symm (i, q))
  have v0 : σ (v i) = 0 := eq_zero_of_dense j hj o _ (fun F _ φ u hu => by
    obtain ⟨t, ht⟩ := gen F φ u hu
    simp only [v, ht]
    ring) σ
  have wv (p q) : σ (w ((pair n).symm (p, q)) - (ψ (ratio i p) * v q - v p * ψ (ratio i q))) = 0 := eq_zero_of_dense j hj o _ (fun F _ φ u hu => by
    obtain ⟨t, ht⟩ := gen F φ u hu
    simp only [v, map_sub, map_mul, ht, one, one', map_one]
    ring) σ
  let c : Fin (n + 1) → DualNumber L := fun q => inl (σ (ψ (ratio i q))) + inr (σ (v q))
  have c1 : c i = 1 := by simp only [c, one, v0, map_one, inl_one, inr_zero, add_zero]
  let ρ : κ →+* DualNumber L := (algebraMap L (DualNumber L)).comp (σ.comp (ψ.comp (const _)))
  have unit : IsUnit (c i) := c1 ▸ isUnit_one
  let τ := HomogeneousCoordinates.lift (MvPolynomial.eval₂Hom ρ c) (MvPolynomial.X i) (unit_eval ρ unit)
  have τr (l) : τ (ratio i l) = c l := by
    have := lift_ratio ρ unit l
    rw [← this, c1, mul_one]
  have τc : τ.comp (const _) = ρ := RingHom.ext fun r => by rw [RingHom.comp_apply, lift_const, MvPolynomial.eval₂Hom_C]
  have val (f) : ∃ G : Fin (n + 1) → B, χ f - ψ f = ∑ q, (χ (ratio i q) - ψ (ratio i q)) * G q ∧
      τ f = inl (σ (ψ f)) + inr (∑ q, σ (v q) * σ (G q)) := by
    obtain ⟨F, hF⟩ := exists_eval₂_ratio i f
    have hF : F.eval₂ (const _) (ratio i) = f := hF
    subst hF
    obtain ⟨G, h1, h2⟩ := exists_divided (ψ.comp (const _)) (fun q => ψ (ratio i q)) (fun q => χ (ratio i q)) F
    refine ⟨G, ?_, ?_⟩
    · rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left, bχ]
      exact h1
    · rw [MvPolynomial.eval₂_comp_left τ, MvPolynomial.eval₂_comp_left ψ, τc, show τ ∘ ratio i = c from funext τr]
      exact h2 L σ (fun q => σ (v q)) fun q => RingHom.congr_fun same _
  obtain ⟨y, hy⟩ := (h𝔞 (DualNumber L) τ).mpr fun f hf => by
    obtain ⟨G, h1, h2⟩ := val f
    have z1 : ψ f = 0 := kψ hf
    have z2 : χ f = 0 := kχ hf
    have z3 : σ (∑ q, v q * G q) = 0 := eq_zero_of_dense j hj o _ (fun F _ φ u hu => by
      obtain ⟨t, ht⟩ := gen F φ u hu
      have := congrArg (fun z => t * φ z) h1
      simp only [z1, z2, sub_zero, map_zero, mul_zero, map_sum, map_mul, map_sub, Finset.mul_sum] at this
      rw [this, map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [v, map_mul, ht, one, one', map_one]
      ring) σ
    simp only [map_sum, map_mul] at z3
    rw [RingHom.mem_ker, h2, z1, z3, map_zero, inl_zero, inr_zero, add_zero]
  refine ⟨_, ⟨y, c, ⟨?_, ?_⟩, ?_, rfl⟩, ?_⟩
  · rw [← cancel_mono e]
    simp only [Category.assoc]
    rw [hy, hψ, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ _) ((specMap_comp_eq₁₁ _ _).trans (Eq.trans (congrArg spectrumMap₂ (RingHom.ext fun f => ?_)) (specMap_comp_eq₁₁ _ _).symm))
    obtain ⟨G, -, h2⟩ := val f
    change (τ f).fst = σ (ψ f)
    rw [h2, fst_add, fst_inl, fst_inr, add_zero]
  · simp only [Category.assoc]
    rw [bψ, specMap_comp_eq₁₁, specMap_comp_eq₁₁, ← Category.assoc, hy]
    exact (chart_π (B := .of (DualNumber L)) i τ).trans (congrArg spectrumMap₂ τc)
  · rw [hy, ← funext τr]
    exact coords_chartMap i τ
  · have hw' := hw.comp (CommRingCat.ofHom σ)
    rw [Category.assoc]
    convert hw' using 1
    funext l
    have := wv (pair n l).1 (pair n l).2
    rw [Prod.mk.eta, Equiv.symm_apply_apply, map_sub, map_sub, map_mul, map_mul, sub_eq_zero] at this
    refine Eq.trans ?_ this.symm
    simp only [wedge, c, fst_add, fst_inl, fst_inr, snd_add, snd_inl, snd_inr, add_zero, zero_add]

end Secant

theorem st_secant : St_secant := by
  intro κ _ n X e _
  refine ⟨fun d _ L _ s => Secant.finrank_le e d L s, fun T U j a b k hj base sec L _ s h => ?_⟩
  obtain ⟨i, hi⟩ := HomogeneousCoordinates.exists_chart ((b ≫ e) (s default))
  obtain ⟨i', hi'⟩ := HomogeneousCoordinates.exists_chart (k (s default))
  have hi₂ : (a ≫ e) (s default) = (b ≫ e) (s default) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, reassoc_of% h]
  obtain ⟨_, ⟨V, hV, rfl⟩, hx, le⟩ := T.isBasis_affineOpens.exists_subset_of_mem_open
    (show s default ∈ (((b ≫ e) ⁻¹ᵁ Proj.basicOpen _ (MvPolynomial.X i) ⊓ (a ≫ e) ⁻¹ᵁ Proj.basicOpen _ (MvPolynomial.X i) ⊓
      k ⁻¹ᵁ Proj.basicOpen _ (MvPolynomial.X i') : T.Opens) : Set T) from ⟨⟨hi, (hi₂ ▸ hi : (a ≫ e) (s default) ∈ _)⟩, hi'⟩) (TopologicalSpace.Opens.isOpen _)
  have hV : IsAffineOpen V := hV
  have mem (z) := le (hV.range_fromSpec ▸ ⟨z, rfl⟩ : hV.fromSpec z ∈ (V : Set T))
  obtain ⟨ψ, hψ⟩ := Secant.exists_chartMap (B := Γ(T, V)) (hV.fromSpec ≫ b ≫ e) i fun z => by
    rw [Scheme.Hom.comp_apply]
    exact (mem z).1.1
  obtain ⟨χ, hχ⟩ := Secant.exists_chartMap (B := Γ(T, V)) (hV.fromSpec ≫ a ≫ e) i fun z => by
    rw [Scheme.Hom.comp_apply]
    exact (mem z).1.2
  obtain ⟨w, hw⟩ := coords_of_chart (hV.fromSpec ≫ k) i' fun z => by
    rw [Scheme.Hom.comp_apply]
    exact (mem z).2
  have : IsOpenImmersion (X := Sp Γ(T, V)) hV.fromSpec := inferInstanceAs (IsOpenImmersion hV.fromSpec)
  obtain ⟨σ, rfl⟩ := Secant.lift_open (B := Γ(T, V)) hV.fromSpec s (by
    rintro _ ⟨q, rfl⟩
    rw [Subsingleton.elim q default]
    exact hV.range_fromSpec ▸ hx)
  exact Secant.limit_affine e j a b k hj base sec hV.fromSpec i ψ χ hψ hχ w hw L σ h

end MainClauses.ArithmeticGeometry.Chow
