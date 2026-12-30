import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.Degrees
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.PlacesAndUnits
section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct
noncomputable section
namespace UnitaryCusps
namespace GeometricPointCountConstant
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel

theorem card_algHom_eq_finrank_of_formallyUnramified (Ω : Type) [Field Ω] [IsAlgClosed Ω] (E : Type) [CommRing E] [Algebra Ω E] [Module.Finite Ω E]
    [Algebra.FormallyUnramified Ω E] : Nat.card (E →ₐ[Ω] Ω) = Module.finrank Ω E := by
  haveI : IsArtinianRing E := isArtinian_of_tower Ω inferInstance
  haveI : IsReduced E := Algebra.FormallyUnramified.isReduced_of_field Ω E
  have hq : ∀ m : MaximalSpectrum E, Function.Bijective (algebraMap Ω (E ⧸ m.asIdeal)) := by
    intro m
    haveI := m.isMaximal
    letI : Field (E ⧸ m.asIdeal) := Ideal.Quotient.field _
    exact Algebra.FormallyUnramified.bijective_of_isAlgClosed_of_isLocalRing Ω (E ⧸ m.asIdeal)
  let eq : ∀ m : MaximalSpectrum E, (E ⧸ m.asIdeal) ≃ₐ[Ω] Ω := fun m =>
    (AlgEquiv.ofBijective (Algebra.ofId Ω (E ⧸ m.asIdeal)) (hq m)).symm
  have h1 : Nat.card (E →ₐ[Ω] Ω) = Nat.card (MaximalSpectrum E) := by
    refine Nat.card_congr (Equiv.ofBijective (fun σ => ⟨RingHom.ker σ, RingHom.ker_isMaximal_of_surjective _
      fun c => ⟨algebraMap Ω E c, σ.commutes c⟩⟩) ⟨?_, ?_⟩)
    · intro σ σ' e
      have e' : RingHom.ker σ = RingHom.ker σ' := congrArg MaximalSpectrum.asIdeal e
      ext x
      have : x - algebraMap Ω E (σ x) ∈ RingHom.ker σ' := by
        rw [← e', RingHom.mem_ker, map_sub, σ.commutes]; simp
      rw [RingHom.mem_ker, map_sub, σ'.commutes, sub_eq_zero] at this
      simpa using this.symm
    · intro m
      refine ⟨(eq m).toAlgHom.comp (Ideal.Quotient.mkₐ Ω m.asIdeal), ?_⟩
      ext x
      change x ∈ RingHom.ker ((eq m).toAlgHom.comp (Ideal.Quotient.mkₐ Ω m.asIdeal)) ↔ x ∈ m.asIdeal
      rw [RingHom.mem_ker]
      show (eq m) (Ideal.Quotient.mkₐ Ω m.asIdeal x) = 0 ↔ _
      rw [map_eq_zero_iff _ (eq m).injective, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  have hfin : Finite (MaximalSpectrum E) := inferInstance
  have := Fintype.ofFinite (MaximalSpectrum E)
  have h2 : Module.finrank Ω E = Fintype.card (MaximalSpectrum E) := by
    let e1 : E ≃ₐ[Ω] ∀ m : MaximalSpectrum E, E ⧸ m.asIdeal := (IsArtinianRing.equivPi E).restrictScalars Ω
    let e2 : E ≃ₗ[Ω] (MaximalSpectrum E → Ω) := e1.toLinearEquiv.trans (LinearEquiv.piCongrRight fun m => (eq m).toLinearEquiv)
    rw [e2.finrank_eq, Module.finrank_fintype_fun_eq_card]
  rw [h1, h2, Nat.card_eq_fintype_card]

theorem card_hom {T : Type} [CommRing T] [IsLocalRing T] [IsNoetherianRing T] (D : Type) [CommRing D] [Algebra T D]
    [Module.Finite T D] [Module.Free T D] [Algebra.FormallyUnramified T D]
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra T Ω] : Nat.card (D →ₐ[T] Ω) = Module.finrank T D := by
  rw [Nat.card_congr (AlgHom.liftEquiv T Ω D Ω), card_algHom_eq_finrank_of_formallyUnramified,
    Module.finrank_baseChange]

theorem tor_inf {T : Type} [CommRing T] {g : ℕ} (X : AbS T g) (d : X.Lie) {N : ℕ} (hN : IsUnit (N : T))
    {A : Type} [CommRing A] [Algebra T A] (I : Ideal A) (hI : I ^ 2 = ⊥) (x : X.P A) (hx : N • x = 0)
    (h0 : P.map X (Ideal.Quotient.mkₐ T I) x = 0) : x = 0 := by
  have hI' : I * I = ⊥ := by rw [← pow_two, hI]
  obtain ⟨v, rfl⟩ := (d.range A I hI' x).2 h0
  have h1 : d.τ A I hI' (N • v) = d.τ A I hI' 0 := by rw [map_nsmul, hx, map_zero]
  have h2 : (N : T) • v = (N : T) • 0 := by
    rw [Nat.cast_smul_eq_nsmul, smul_zero]; exact d.inj A I hI' h1
  rw [(hN.smul_left_cancel).1 h2, map_zero]

theorem exists_ideal_points_map_eq_zero_iff {T : Type} [CommRing T] {g : ℕ} (Z : AbS T g) {B : Type} [CommRing B] [Algebra T B] (y : Z.P B) :
    ∃ J : Ideal B, ∀ (A : Type) [CommRing A] [Algebra T A] (σ : B →ₐ[T] A),
      P.map Z σ y = 0 ↔ ∀ j ∈ J, σ j = 0 := by
  haveI := Z.bundle.proper
  let a : Sp B ⟶ Z.A := y.1
  let b : Sp B ⟶ Z.A := (0 : Z.P B).1
  have hab : a ≫ Z.f = b ≫ Z.f := by rw [y.2, (0 : Z.P B).2]
  let ℓ := pullback.lift a b hab
  let p : pullback ℓ (pullback.diagonal Z.f) ⟶ Sp B := pullback.fst _ _
  have hci : IsClosedImmersion p := inferInstance
  obtain ⟨J, e, he⟩ := IsClosedImmersion.Spec_iff.1 hci
  refine ⟨J, fun A _ _ σ => ?_⟩
  have h1 : p ≫ ℓ = pullback.snd _ _ ≫ pullback.diagonal Z.f := pullback.condition
  have hp : p ≫ a = p ≫ b := by
    have ha : p ≫ a = pullback.snd _ _ := by
      have := congrArg (· ≫ pullback.fst Z.f Z.f) h1
      dsimp only [ℓ] at this
      rwa [Category.assoc, Category.assoc, pullback.lift_fst, pullback.diagonal_fst, Category.comp_id] at this
    have hb : p ≫ b = pullback.snd _ _ := by
      have := congrArg (· ≫ pullback.snd Z.f Z.f) h1
      dsimp only [ℓ] at this
      rwa [Category.assoc, Category.assoc, pullback.lift_snd, pullback.diagonal_snd, Category.comp_id] at this
    rw [ha, hb]
  have key : P.map Z σ y = 0 ↔ spm σ.toRingHom ≫ a = spm σ.toRingHom ≫ b := by
    conv_lhs => rw [← map_zero (P.map Z σ)]
    exact Subtype.ext_iff
  rw [key]
  constructor
  · intro H
    have hd : spm σ.toRingHom ≫ ℓ = (spm σ.toRingHom ≫ a) ≫ pullback.diagonal Z.f := by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.diagonal_fst, Category.comp_id]
      · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.diagonal_snd, Category.comp_id, H]
    let q := pullback.lift (spm σ.toRingHom) (spm σ.toRingHom ≫ a) hd
    have hq : q ≫ p = spm σ.toRingHom := pullback.lift_fst _ _ _
    let ψ := Spec.preimage (q ≫ e.hom)
    have hψ : Spec.map ψ = q ≫ e.hom := Spec.map_preimage _
    have h2 : spm σ.toRingHom = Spec.map ψ ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) := by
      rw [hψ, Category.assoc, ← he, hq]
    rw [← Spec.map_comp] at h2
    have hσ := Spec.map_injective h2
    intro j hj
    have h3 := congrArg (fun φ => φ.hom j) hσ
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at h3
    change σ j = 0
    rw [show σ j = σ.toRingHom j from rfl, h3, Ideal.Quotient.eq_zero_iff_mem.2 hj, map_zero]
  · intro H
    let ψ : B ⧸ J →+* A := Ideal.Quotient.lift J σ.toRingHom H
    have h2 : spm σ.toRingHom = Spec.map (CommRingCat.ofHom ψ) ≫ e.inv ≫ p := by
      rw [he, e.inv_hom_id_assoc, ← Spec.map_comp]
      congr 1
    rw [h2]
    simp only [Category.assoc, hp]

theorem zero_loc {T : Type} [CommRing T] [IsNoetherianRing T] {g : ℕ} (Z : AbS T g) {N : ℕ} (hN : IsUnit (N : T))
    {B : Type} [CommRing B] [Algebra T B] [Module.Finite T B] (y : Z.P B) (hy : N • y = 0) :
    ∃ e : B, IsIdempotentElem e ∧ ∀ (A : Type) [Field A] [Algebra T A] (σ : B →ₐ[T] A),
      P.map Z σ y = 0 ↔ σ e = 0 := by
  obtain ⟨J, hJ⟩ := exists_ideal_points_map_eq_zero_iff Z y
  obtain ⟨⟨d⟩, -⟩ := UnitaryShimuraModels.lieEx_holds T g Z
  haveI : IsNoetherianRing B := IsNoetherianRing.of_finite T B
  have hJJ : J ≤ J ^ 2 := by
    let I : Ideal (B ⧸ J ^ 2) := J.map (Ideal.Quotient.mk (J ^ 2))
    have hI : I ^ 2 = ⊥ := by
      rw [← Ideal.map_pow, Ideal.map_quotient_self]
    have h0 : P.map Z (Ideal.Quotient.mkₐ T I) (P.map Z (Ideal.Quotient.mkₐ T (J ^ 2)) y) = 0 := by
      rw [UnitaryShimuraModels.Lie.map_map, hJ]
      intro j hj
      rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem _ hj
    have h1 : N • P.map Z (Ideal.Quotient.mkₐ T (J ^ 2)) y = 0 := by rw [← map_nsmul, hy, map_zero]
    have h2 := (hJ _ _).1 (tor_inf Z d hN I hI _ h1 h0)
    intro j hj
    have := h2 j hj
    rwa [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at this
  have hid : IsIdempotentElem J := le_antisymm Ideal.mul_le_right (by rw [← pow_two]; exact hJJ)
  obtain ⟨e, he, hJe⟩ := (Ideal.isIdempotentElem_iff_of_fg J (IsNoetherian.noetherian J)).1 hid
  refine ⟨e, he, fun A _ _ σ => ?_⟩
  rw [hJ, hJe]
  constructor
  · intro H; exact H e (Submodule.mem_span_singleton_self e)
  · intro H j hj
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hj
    rw [smul_eq_mul, map_mul, H, mul_zero]

theorem idem_zero_or_one {K : Type} [Field K] {a : K} (h : IsIdempotentElem a) : a = 0 ∨ a = 1 := by
  have : a * (a - 1) = 0 := by rw [mul_sub, h.eq, mul_one, sub_self]
  rcases mul_eq_zero.1 this with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.1 h1)

theorem idem_prod {B ι : Type} [CommRing B] [Fintype ι] (e : ι → B) (he : ∀ i, IsIdempotentElem (e i)) :
    IsIdempotentElem (∏ i, (1 - e i)) :=
  Finset.prod_induction _ IsIdempotentElem (fun _ _ ha hb => ha.mul hb) (IsIdempotentElem.one)
    fun i _ => (he i).one_sub

theorem quot_free {T : Type} [CommRing T] [IsLocalRing T] [IsNoetherianRing T] {B : Type} [CommRing B] [Algebra T B]
    [Module.Finite T B] [Module.Free T B] (u : B) (hu : IsIdempotentElem u) :
    Module.Free T (B ⧸ Ideal.span {1 - u}) := by
  set J := Ideal.span {1 - u}
  have hk : ∀ a ∈ J, u * a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [mul_comm c, ← mul_assoc, mul_sub, mul_one, hu.eq, sub_self, zero_mul]
  have wd : ∀ a b : B, Ideal.Quotient.mk J a = Ideal.Quotient.mk J b → u * a = u * b := by
    intro a b h
    have := hk _ (Ideal.Quotient.eq.1 h)
    rwa [mul_sub, sub_eq_zero] at this
  have hs : Function.Surjective (Ideal.Quotient.mk J) := Ideal.Quotient.mk_surjective
  set r := Function.surjInv hs
  have hr : ∀ q, Ideal.Quotient.mk J (r q) = q := Function.surjInv_eq hs
  let i : (B ⧸ J) →ₗ[T] B :=
    { toFun := fun q => u * r q
      map_add' := fun q₁ q₂ => by
        rw [← mul_add]; apply wd; rw [map_add, hr, hr, hr]
      map_smul' := fun t q => by
        simp only [RingHom.id_apply]
        rw [← mul_smul_comm]; apply wd
        rw [hr, ← Ideal.Quotient.mkₐ_eq_mk T, map_smul, Ideal.Quotient.mkₐ_eq_mk, hr] }
  have hu1 : Ideal.Quotient.mk J u = 1 := by
    have : Ideal.Quotient.mk J (1 - u) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    rw [map_sub, map_one, sub_eq_zero] at this; exact this.symm
  have hP : Module.Projective T (B ⧸ J) := Module.Projective.of_split i (Ideal.Quotient.mkₐ T J).toLinearMap
    (LinearMap.ext fun q => by
      change Ideal.Quotient.mkₐ T J (u * r q) = q
      rw [Ideal.Quotient.mkₐ_eq_mk, map_mul, hu1, one_mul, hr])
  haveI : Module.Finite T (B ⧸ J) := Module.Finite.of_surjective (Ideal.Quotient.mkₐ T J).toLinearMap hs
  haveI : Module.FinitePresentation T (B ⧸ J) := Module.finitePresentation_of_finite T _
  exact Module.free_of_flat_of_isLocalRing

theorem formallyUnramified_of_torsion_points {T : Type} [CommRing T] {g : ℕ} (X : AbS T g) (d : X.Lie) {N : ℕ} (hN : IsUnit (N : T))
    {B : Type} [CommRing B] [Algebra T B] (x₀ : X.P B) (hx : N • x₀ = 0)
    (hU : ∀ (A : Type) [CommRing A] [Algebra T A] (σ σ' : B →ₐ[T] A), P.map X σ x₀ = P.map X σ' x₀ → σ = σ') :
    Algebra.FormallyUnramified T B := by
  rw [Algebra.FormallyUnramified.iff_comp_injective]
  intro A _ _ I hI σ σ' e
  apply hU A σ σ'
  have h0 : P.map X (Ideal.Quotient.mkₐ T I) (P.map X σ x₀ - P.map X σ' x₀) = 0 := by
    rw [map_sub, UnitaryShimuraModels.Lie.map_map, UnitaryShimuraModels.Lie.map_map, e, sub_self]
  have h1 : N • (P.map X σ x₀ - P.map X σ' x₀) = 0 := by
    rw [smul_sub, ← map_nsmul, ← map_nsmul, hx, map_zero, map_zero, sub_self]
  exact sub_eq_zero.1 (tor_inf X d hN I hI _ h1 h0)

variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W]

theorem count_const (L : SplitPlaceIdempotents O W) {g : ℕ} {T : Type} [CommRing T] [IsNoetherianRing T] [IsLocalRing T] {w : W}
    {X Y : AbelianSchemeWithAction O T g} (f : Hom X.X Y.X) {ι : Type} [Finite ι] (Z : ι → AbS T g) (h : ∀ i, Hom X.X (Z i))
    (hl : IsUnit (L.l : T)) {n : ℕ} (hB : Ord X.X (L.KernelAtPlace w f) n) :
    ∃ c : ℕ, ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra T Ω],
      Nat.card {x : X.X.P Ω // L.KernelAtPlace w f Ω x ∧ ∀ i, Hom.app (h i) _ x = 0} = c := by
  obtain ⟨B, iB, aB, x₀, hfin, hfree, -, hU⟩ := hB
  letI := iB; letI := aB
  have hx0 : L.KernelAtPlace w f B x₀ := ((hU B x₀).1).2 ⟨AlgHom.id T B, UnitaryShimuraModels.Lie.map_id _⟩
  obtain ⟨N, hN, -⟩ := hx0.2
  have hl' : IsUnit (((L.l ^ N : ℕ)) : T) := by push_cast; exact hl.pow N
  obtain ⟨⟨d⟩, -⟩ := UnitaryShimuraModels.lieEx_holds T g X.X
  haveI : Algebra.FormallyUnramified T B :=
    formallyUnramified_of_torsion_points X.X d hl' x₀ hN fun A _ _ σ σ' e => (hU A (P.map X.X σ x₀)).2 σ σ' e
  have := Fintype.ofFinite ι
  choose e he hz using fun i => zero_loc (Z i) hl' (Hom.app (h i) _ x₀)
    (by rw [← map_nsmul, hN, map_zero])
  set u := ∏ i, (1 - e i) with hu_def
  have hu : IsIdempotentElem u := idem_prod e he
  haveI := quot_free (T := T) u hu
  refine ⟨Module.finrank T (B ⧸ Ideal.span {1 - u}), fun Ω _ _ _ => ?_⟩
  rw [← card_hom (B ⧸ Ideal.span {1 - u}) Ω]
  symm
  refine Nat.card_congr ((?_ : (B ⧸ Ideal.span {1 - u} →ₐ[T] Ω) ≃ {σ : B →ₐ[T] Ω // σ (1 - u) = 0}).trans ?_)
  · exact {
      toFun := fun τ => ⟨τ.comp (Ideal.Quotient.mkₐ T _), by
        simp⟩
      invFun := fun σ => Ideal.Quotient.liftₐ _ σ.1 fun a ha => by
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
        rw [map_mul, σ.2, mul_zero]
      left_inv := fun τ => Ideal.Quotient.algHom_ext _ (AlgHom.ext fun b => by
        rfl)
      right_inv := fun σ => Subtype.ext (AlgHom.ext fun b => by
        rfl) }
  · have hcond : ∀ σ : B →ₐ[T] Ω, (∀ i, Hom.app (h i) _ (P.map X.X σ x₀) = 0) ↔ σ (1 - u) = 0 := by
      intro σ
      simp only [UnitaryShimuraModels.Lie.app_map, hz]
      have hi : ∀ i, σ (e i) = 0 ∨ σ (e i) = 1 := fun i => idem_zero_or_one ((he i).map σ)
      rw [map_sub, map_one, sub_eq_zero, hu_def, map_prod]
      constructor
      · intro H; simp [H]
      · intro H i
        rcases hi i with h0 | h1
        · exact h0
        · exfalso
          have : ∏ j, σ (1 - e j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by rw [map_sub, map_one, h1, sub_self])
          rw [← H] at this; exact one_ne_zero this
    refine Equiv.ofBijective (fun σ => ⟨P.map X.X σ.1 x₀, ((hU Ω _).1).2 ⟨σ.1, rfl⟩, (hcond σ.1).2 σ.2⟩) ⟨?_, ?_⟩
    · intro σ σ' e'
      exact Subtype.ext ((hU Ω (P.map X.X σ.1 x₀)).2 σ.1 σ'.1 (congrArg Subtype.val e'))
    · rintro ⟨x, hx, hx'⟩
      obtain ⟨σ, rfl⟩ := ((hU Ω x).1).1 hx
      exact ⟨⟨σ, (hcond σ).1 hx'⟩, rfl⟩

end GeometricPointCountConstant
end UnitaryCusps

namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]

theorem pointCountSpecializationInvariant₂_of (K : IwahoriModel.LocalIsogenyCalculus) : PointCountSpecializationInvariant := by
  intro O _ _ _ _ _ W _ L g T _ _ _ w X Y f ι _ Z h Ω Ω' _ _ _ _ _ _ hl hf
  obtain ⟨⟨d, hd⟩, -⟩ := K.dg O W L g T w X Y Y f hf
  obtain ⟨c, hc⟩ := UnitaryCusps.GeometricPointCountConstant.count_const L f Z h hl hd
  rw [hc Ω, hc Ω']

end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryCusps.PlaceIdealPointEquiv
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel _root_.UnitaryVanishing
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] (L : SplitPlaceIdempotents O W)
def nuI (w : W) : Ideal O where
  carrier := {b | ∃ b', b * L.e w = (L.l : O) * b'}
  add_mem' := by
    rintro a b ⟨a', ha⟩ ⟨b', hb⟩
    exact ⟨a' + b', by rw [add_mul, ha, hb, mul_add]⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c b ⟨b', hb⟩
    exact ⟨c * b', by rw [smul_eq_mul, mul_assoc, hb]; ring⟩
theorem mem_nuI {w : W} {b : O} : b ∈ nuI L w ↔ ∃ b', b * L.e w = (L.l : O) * b' := Iff.rfl
theorem one_notMem_placeIdeal (w : W) : (1 : O) ∉ nuI L w := by
  rintro ⟨b', h⟩
  exact L.e_ne w b' (by rw [← h, one_mul])
theorem idempotent_notMem_placeIdeal (w : W) : L.e w ∉ nuI L w := by
  rintro ⟨b', h⟩
  obtain ⟨c, hc⟩ := IwahoriModel.PlacesAboveResidueChar.idem_dvd L w
  exact L.e_ne w (c + b') (by rw [mul_add, ← hc, ← h]; ring)
theorem l_mem (w : W) : (L.l : O) ∈ nuI L w := ⟨L.e w, rfl⟩
theorem int_mem (w : W) (n : ℤ) (h : (n : O) ∈ nuI L w) : (L.l : ℤ) ∣ n := by
  by_contra hn
  have hp : Prime (L.l : ℤ) := Nat.prime_iff_prime_int.1 L.prime
  have cop : IsCoprime (L.l : ℤ) n := (hp.irreducible.coprime_iff_not_dvd).2 hn
  obtain ⟨a, b, hab⟩ := cop
  apply one_notMem_placeIdeal L w
  have : (1 : O) = (a : O) * (L.l : O) + (b : O) * (n : O) := by exact_mod_cast congrArg (Int.cast : ℤ → O) hab.symm
  rw [this]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (l_mem L w)) (Ideal.mul_mem_left _ _ h)
theorem quot_char (w : W) : CharP (O ⧸ nuI L w) L.l := by
  refine ⟨fun n => ?_⟩
  rw [← map_natCast (Ideal.Quotient.mk (nuI L w)), Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro h
    have := int_mem L w n (by exact_mod_cast h)
    exact_mod_cast this
  · rintro ⟨k, rfl⟩
    push_cast
    exact Ideal.mul_mem_right _ _ (l_mem L w)
theorem quot_mk_int (w : W) (b : O) : ∃ n : ℤ, Ideal.Quotient.mk (nuI L w) b = n := by
  obtain ⟨n, b', h⟩ := L.split w b
  refine ⟨n, ?_⟩
  rw [← map_intCast (Ideal.Quotient.mk (nuI L w)), Ideal.Quotient.eq]
  exact ⟨b', by rw [sub_mul, h]; ring⟩
def zmodEquivQuotientNonunits (w : W) : ZMod L.l ≃+* O ⧸ nuI L w :=
  haveI := quot_char L w
  haveI : Fact L.l.Prime := ⟨L.prime⟩
  haveI : Nontrivial (O ⧸ nuI L w) := Ideal.Quotient.nontrivial_iff.2 ((Ideal.ne_top_iff_one _).2 (one_notMem_placeIdeal L w))
  RingEquiv.ofBijective (ZMod.castHom dvd_rfl (O ⧸ nuI L w)) ⟨RingHom.injective _, fun y => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨n, hn⟩ := quot_mk_int L w b
    exact ⟨n, by rw [hn, map_intCast]⟩⟩
def chi (κ : Type) [Field κ] (hl : (L.l : κ) = 0) (w : W) : O →+* κ :=
  haveI : CharP κ L.l := (CharP.charP_iff_prime_eq_zero L.prime).2 hl
  (ZMod.castHom dvd_rfl κ).comp ((zmodEquivQuotientNonunits L w).symm.toRingHom.comp (Ideal.Quotient.mk (nuI L w)))
theorem chi_eq_zero {κ : Type} [Field κ] (hl : (L.l : κ) = 0) {w : W} {b : O} : chi L κ hl w b = 0 ↔ b ∈ nuI L w := by
  have : CharP κ L.l := (CharP.charP_iff_prime_eq_zero L.prime).2 hl
  have : Fact L.l.Prime := ⟨L.prime⟩
  have i1 := (ZMod.castHom (dvd_rfl (a := L.l)) κ).injective
  have i2 := (zmodEquivQuotientNonunits L w).symm.injective
  simp only [chi, RingHom.comp_apply]
  rw [map_eq_zero_iff _ i1]
  change (zmodEquivQuotientNonunits L w).symm _ = 0 ↔ _
  rw [map_eq_zero_iff _ i2, Ideal.Quotient.eq_zero_iff_mem]
def residueEmbeddings (κ : Type) [Field κ] (hl : (L.l : κ) = 0) : PlaceEmbeddings L κ where
  χ := chi L κ hl
  un w b h := by
    refine isUnit_iff_ne_zero.2 fun h0 => ?_
    obtain ⟨b', hb⟩ := (chi_eq_zero L hl).1 h0
    exact h b' hb
  sep u w h := ⟨L.e w, by
    have h1 : chi L κ hl u (L.e w) = 0 := (chi_eq_zero L hl).2 (by
      obtain ⟨b, hb⟩ := L.e_orth w u (Ne.symm h)
      exact ⟨b, hb⟩)
    rw [h1, sub_zero]
    exact isUnit_iff_ne_zero.2 fun h0 => idempotent_notMem_placeIdeal L w ((chi_eq_zero L hl).1 h0)⟩
end UnitaryCusps.PlaceIdealPointEquiv
end
end
