import Gln.Results.Clauses.Motives.Correspondences.GeometricSteps

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂)

namespace MainClauses.ArithmeticGeometry.Chow

namespace SplittingPrinciple

section algebra

variable {n : ℕ}

def wedgeMap {R : Type} [CommRing R] (a : Fin (n + 1) → R) : (Fin (n + 1) → R) →ₗ[R] Fin (sq n + 1) → R where
  toFun := wedge a
  map_add' b c := funext fun l => by simp only [wedge, Pi.add_apply]; ring
  map_smul' r b := funext fun l => by simp only [wedge, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem map_wedge {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (a b : Fin (n + 1) → R) :
    (fun l => φ (wedge a b l)) = wedge (fun l => φ (a l)) fun l => φ (b l) := funext fun l => by simp only [wedge, map_sub, map_mul]

theorem wedge_scale {R : Type} [CommRing R] (u : R) (a b : Fin (n + 1) → R) : wedge (fun l => u * a l) b = u • wedge a b :=
  funext fun l => by simp only [wedge, Pi.smul_apply, smul_eq_mul]; ring

theorem exists_drop {K : Type} [Field K] {r : ℕ} (T : Submodule K (Fin (n + 1) → K)) (h : Module.finrank K T ≤ r + 1) :
    ∃ x : Fin (n + 1) → K, x ≠ 0 ∧ Module.finrank K (T.map (wedgeMap x)) ≤ r := by
  by_cases bot : T = ⊥
  · exact ⟨1, one_ne_zero, by rw [bot, Submodule.map_bot, finrank_bot]; exact Nat.zero_le r⟩
  obtain ⟨x, hx, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot bot
  refine ⟨x, ne, ?_⟩
  have e := ((wedgeMap x).domRestrict T).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at e
  have pos : 0 < Module.finrank K (LinearMap.ker ((wedgeMap x).domRestrict T)) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    refine ⟨⟨⟨x, hx⟩, funext fun l => ?_⟩, fun z => ne (congrArg (fun y => y.1.1) z)⟩
    exact sub_self _
  omega

theorem exists_frame (O B : Type) [CommRing O] [CommRing B] [Algebra O B] (d : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension d O B] [Nontrivial B] :
    ∃ D : Fin d → Derivation O B B, ∀ (L : Type) [Field L] (θ : B →+* DualNumber L), (∀ r, (θ (algebraMap O B r)).snd = 0) →
      ∃ c : Fin d → L, ∀ b, (θ b).snd = ∑ j, c j * (θ (D j b)).fst := by
  have : Algebra.IsStandardSmooth O B := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth d
  have hr : Module.finrank B (KaehlerDifferential O B) = d :=
    Module.finrank_eq_of_rank_eq (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential d)
  let b := Module.finBasisOfFinrankEq B (KaehlerDifferential O B) hr
  refine ⟨fun j => (b.coord j).compDer (KaehlerDifferential.D O B), fun L _ θ h => ?_⟩
  let : Algebra B L := ((TrivSqZeroExt.fstHom L L L).toRingHom.comp θ).toAlgebra
  let : Algebra O L := ((algebraMap B L).comp (algebraMap O B)).toAlgebra
  have : IsScalarTower O B L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have sm (x : B) (y : L) : x • y = (θ x).fst * y := rfl
  have mul (x y : B) : (θ (x * y)).snd = x • (θ y).snd + y • (θ x).snd := by
    rw [map_mul, DualNumber.snd_mul, sm, sm, mul_comm (θ x).snd]
  let δ : Derivation O B L := Derivation.mk'
    { toFun := fun x => (θ x).snd
      map_add' := fun x y => by rw [map_add, TrivSqZeroExt.snd_add]
      map_smul' := fun r x => by
        rw [Algebra.smul_def, mul, h, smul_zero, add_zero]
        rfl } mul
  refine ⟨fun j => δ.liftKaehlerDifferential (b j), fun x => ?_⟩
  have e : (θ x).snd = δ.liftKaehlerDifferential (KaehlerDifferential.D O B x) := (δ.liftKaehlerDifferential_comp_D x).symm
  rw [e, ← b.sum_repr (KaehlerDifferential.D O B x), map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, sm, mul_comm]
  rfl

def vector {O B L : Type} [CommRing O] [CommRing B] [Algebra O B] [CommRing L] (φ : B →+* L) (D : Derivation O B B) : B →+* DualNumber L where
  toFun b := (φ b, φ (D b))
  map_one' := TrivSqZeroExt.ext (map_one φ) (by simp)
  map_zero' := TrivSqZeroExt.ext (map_zero φ) (by simp)
  map_add' x y := TrivSqZeroExt.ext (map_add φ x y) (show φ (D (x + y)) = φ (D x) + φ (D y) by rw [map_add, map_add])
  map_mul' x y := TrivSqZeroExt.ext (map_mul φ x y) (show φ (D (x * y)) = φ x * φ (D y) + φ (D x) * φ y by simp [mul_comm])

end algebra

section schemes

variable {S S' S'' : Scheme.{0}}

theorem isIso_le (f : S' ⟶ S) {U V : S.Opens} (h : U ≤ V) [IsIso (f ∣_ V)] : IsIso (f ∣_ U) := by
  have sq : IsPullback (S'.homOfLE (f.preimage_mono h)) (f ∣_ U) (f ∣_ V) (S.homOfLE h) :=
    IsPullback.of_right (h₁₂ := (f ⁻¹ᵁ V).ι) (h₂₂ := V.ι) (v₁₃ := f) (by simpa using (isPullback_morphismRestrict f U).flip) (morphismRestrict_homOfLE f U V h).symm
      (isPullback_morphismRestrict f V).flip
  exact MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms _) sq ‹_›

theorem birational_comp [IrreducibleSpace S'] {f : S'' ⟶ S'} {g : S' ⟶ S} (hf : IsBirational f) (hg : IsBirational g) : IsBirational (f ≫ g) := by
  obtain ⟨V, ⟨v⟩, hV⟩ := hf
  obtain ⟨U, ⟨u⟩, hU⟩ := hg
  let i := g ∣_ U ≫ U.ι
  have hi (z : (g ⁻¹ᵁ U).toScheme) : i z = g z.1 := by
    rw [show i = (g ⁻¹ᵁ U).ι ≫ g from morphismRestrict_ι g U]
    rfl
  obtain ⟨z, hz, hz'⟩ := nonempty_preirreducible_inter (g ⁻¹ᵁ U).isOpen V.isOpen ⟨_, (inv (g ∣_ U) u).2⟩ ⟨_, v.2⟩
  have le : i ''ᵁ ((g ⁻¹ᵁ U).ι ⁻¹ᵁ V) ≤ U := by
    rintro _ ⟨y, -, rfl⟩
    exact show i y ∈ U from hi y ▸ y.2
  have le' : g ⁻¹ᵁ (i ''ᵁ ((g ⁻¹ᵁ U).ι ⁻¹ᵁ V)) ≤ V := by
    intro y hy
    have mem := le hy
    obtain ⟨y', h', e⟩ := hy
    obtain rfl : y' = ⟨y, mem⟩ := i.isOpenEmbedding.injective (e.trans (hi ⟨y, mem⟩).symm)
    exact h'
  refine ⟨i ''ᵁ ((g ⁻¹ᵁ U).ι ⁻¹ᵁ V), ⟨⟨_, ⟨z, hz⟩, hz', rfl⟩⟩, ?_⟩
  rw [morphismRestrict_comp]
  exact IsIso.comp_isIso' (isIso_le f le') (isIso_le g le)

theorem factor {A C : CommRingCat.{0}} (g : Spec A ⟶ S) [IsOpenImmersion g] (s : Spec C ⟶ S) (p : Spec C) (hp : ∀ z : Spec C, z.asIdeal ≤ p.asIdeal)
    (h : s p ∈ Set.range g) : ∃ ψ : A ⟶ C, Spec.map ψ ≫ g = s := by
  have range : Set.range s ⊆ Set.range g := by
    rintro _ ⟨z, rfl⟩
    exact (((PrimeSpectrum.le_iff_specializes z p).1 (hp z)).map s.continuous).mem_open g.isOpenEmbedding.isOpen_range h
  obtain ⟨ψ, e⟩ := Spec.map_surjective (IsOpenImmersion.lift g s range)
  exact ⟨ψ, by rw [e, IsOpenImmersion.lift_fac]⟩

theorem factor_field {A : CommRingCat.{0}} {L : Type} [Field L] (g : Spec A ⟶ S) [IsOpenImmersion g] (s : Sp L ⟶ S)
    (h : s default ∈ Set.range g) : ∃ ψ : A ⟶ .of L, Spec.map ψ ≫ g = s :=
  factor g s default (fun z => by rw [Subsingleton.elim z default]) h

variable {K : Type} [Field K]

def Gen (η : Sp K ⟶ S) : Prop := ∃ (B : CommRingCat.{0}) (j : Spec B ⟶ S) (φ : B ⟶ .of K), IsOpenImmersion j ∧ Spec.map φ ≫ j = η ∧
  Function.Injective φ.hom ∧ ∀ x : K, ∃ a b, φ.hom b ≠ 0 ∧ x * φ.hom b = φ.hom a

theorem Gen.mem [IrreducibleSpace S] {η : Sp K ⟶ S} (h : Gen η) {O : Set S} (hO : IsOpen O) (ne : O.Nonempty) : η default ∈ O := by
  obtain ⟨B, j, φ, _, rfl, inj, -⟩ := h
  obtain ⟨_, hz, z, rfl⟩ := nonempty_preirreducible_inter hO j.isOpenEmbedding.isOpen_range ne ⟨_, Spec.map φ default, rfl⟩
  have le : (Spec.map φ default).asIdeal ≤ z.asIdeal := fun b hb => by
    have zero : φ.hom b = 0 := by
      by_contra ne
      exact (default : Sp K).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hb (IsUnit.mk0 _ ne))
    rw [inj (zero.trans (map_zero _).symm)]
    exact zero_mem _
  rw [Scheme.Hom.comp_apply]
  exact (((PrimeSpectrum.le_iff_specializes _ z).1 le).map j.continuous).mem_open hO hz

theorem exists_gen [IsIntegral S] : ∃ (K : Type) (_ : Field K) (η : Sp K ⟶ S), Gen η := by
  obtain ⟨x⟩ : Nonempty S := inferInstance
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hU : IsAffineOpen U := hU
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  refine ⟨FractionRing Γ(S, U), inferInstance, _, _, hU.fromSpec, CommRingCat.ofHom (algebraMap _ _), inferInstance, rfl,
    IsFractionRing.injective _ _, fun y => ?_⟩
  obtain ⟨⟨a, b⟩, e⟩ := IsLocalization.surj (nonZeroDivisors Γ(S, U)) y
  exact ⟨a, b, (IsLocalization.map_units _ b).ne_zero, e⟩

theorem near [IrreducibleSpace S'] {R L : Type} [CommRing R] [Field L] {n : ℕ} (ρ : S' ⟶ S) (k : S' ⟶ Space R n) {η : Sp K ⟶ S'} (hη : Gen η) (s : Sp L ⟶ S')
    {A : CommRingCat.{0}} (g : Spec A ⟶ S) [IsOpenImmersion g] (ψ : A ⟶ .of L) (h : Spec.map ψ ≫ g = s ≫ ρ) :
    ∃ (A' : CommRingCat.{0}) (g' : Spec A' ⟶ S') (β : A ⟶ A') (φ' : A' ⟶ .of K) (ψ' : A' ⟶ .of L) (a : Fin (n + 1) → A'), IsOpenImmersion g' ∧
      Spec.map φ' ≫ g' = η ∧ Spec.map ψ' ≫ g' = s ∧ β ≫ ψ' = ψ ∧ Spec.map (β ≫ φ') ≫ g = η ≫ ρ ∧ HasCoords (g' ≫ k) a := by
  obtain ⟨A', j, a, _, ⟨z, hz⟩, ha⟩ := exists_coords_near (pullback.fst ρ g ≫ k) (pullback.lift s (Spec.map ψ) h.symm default)
  obtain ⟨β, hβ⟩ := Spec.map_surjective (j ≫ pullback.snd ρ g)
  have hs : (j ≫ pullback.fst ρ g) z = s default := by
    rw [Scheme.Hom.comp_apply, hz, ← Scheme.Hom.comp_apply, pullback.lift_fst]
  obtain ⟨ψ', hψ⟩ := factor_field (j ≫ pullback.fst ρ g) s ⟨z, hs⟩
  obtain ⟨φ', hφ⟩ := factor_field (j ≫ pullback.fst ρ g) η (hη.mem (j ≫ pullback.fst ρ g).isOpenEmbedding.isOpen_range ⟨_, z, rfl⟩)
  have e : Spec.map β ≫ g = (j ≫ pullback.fst ρ g) ≫ ρ := by rw [hβ, Category.assoc, Category.assoc, pullback.condition]
  refine ⟨A', _, β, φ', ψ', a, inferInstance, hφ, hψ, Spec.map_injective ?_, ?_, by rwa [Category.assoc]⟩
  · rw [← cancel_mono g, h, Spec.map_comp, Category.assoc, e, ← Category.assoc, hψ]
  · rw [Spec.map_comp, Category.assoc, e, ← Category.assoc, hφ]

end schemes

end SplittingPrinciple

end MainClauses.ArithmeticGeometry.Chow
