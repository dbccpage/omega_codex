import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Statements
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.FieldTheory.Finite.GaloisField

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.VersalFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj Matrix Polynomial
open ShtukaTheory.Abelian (HomologyBasisIndex Qbar GalQ Near IsPrimeOver IsFrob)
open MainClauses.AbelianCuspForms (Coord AbelianScheme IsRootSystem)

namespace TateModuleReductionWeilPairing

theorem sp_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (φ : R →+* S) (h : S →+* T) :
    sp h ≫ sp φ = sp (h.comp φ) := by
  rw [← Spec.map_comp]; rfl

theorem ext_of_injective {R O K : Type} [CommRing R] [CommRing O] [IsDomain O] [CommRing K] (𝒳 : AbelianScheme R) (h : O →+* K)
    (hh : Function.Injective h) (y y' : Spec (.of O) ⟶ 𝒳.X.left) (e : sp h ≫ y = sp h ≫ y') : y = y' := by
  haveI : IsDominant (sp h) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical h).2 (by
    rw [(RingHom.injective_iff_ker_eq_bot h).1 hh]; exact bot_le)⟩
  refine ext_of_isDominant_of_isSeparated 𝒳.X.hom ?_ (sp h) e
  have e' : sp h ≫ y ≫ 𝒳.X.hom = sp h ≫ y' ≫ 𝒳.X.hom := by rw [← Category.assoc, e, Category.assoc]
  obtain ⟨a, ha⟩ := Spec.map_surjective (y ≫ 𝒳.X.hom : Spec (.of O) ⟶ Spec (.of R))
  obtain ⟨b, hb⟩ := Spec.map_surjective (y' ≫ 𝒳.X.hom : Spec (.of O) ⟶ Spec (.of R))
  have e2 : Spec.map (a ≫ CommRingCat.ofHom h) = Spec.map (b ≫ CommRingCat.ofHom h) := by
    rw [Spec.map_comp, Spec.map_comp, ha, hb]; exact e'
  have e3 := Spec.map_injective e2
  have e4 : a = b := by
    ext r
    exact hh (congrArg (fun t => t.hom r) e3)
  exact ha.symm.trans (e4 ▸ hb)

theorem pt_injective {R k : Type} [CommRing R] [Field k] {𝒳 : AbelianScheme R} {φ : R →+* k} (F : Fibre 𝒳 φ) :
    Function.Injective F.pt := fun y y' e =>
  Over.OverMorphism.ext (F.isBase.isPullback.hom_ext e ((Over.w y).trans (Over.w y').symm))

theorem residue_iff {R O k : Type} [CommRing R] [CommRing O] [IsLocalRing O] [Field k] (𝒳 : AbelianScheme R) (h : O →+* k)
    (hh : RingHom.ker h = IsLocalRing.maximalIdeal O) (y y' : Spec (.of O) ⟶ 𝒳.X.left) :
    sp (IsLocalRing.residue O) ≫ y = sp (IsLocalRing.residue O) ≫ y' ↔ sp h ≫ y = sp h ≫ y' := by
  haveI : IsLocalHom h := ⟨fun a ha => by
    by_contra hn
    have : a ∈ RingHom.ker h := by rw [hh]; exact hn
    exact ha.ne_zero this⟩
  have e : sp h = sp (IsLocalRing.ResidueField.lift h) ≫ sp (IsLocalRing.residue O) := by
    rw [sp_comp, IsLocalRing.ResidueField.lift_comp_residue]
  rw [e, Category.assoc, Category.assoc]
  exact ⟨fun t => by rw [t], ext_of_injective 𝒳 _ (IsLocalRing.ResidueField.lift h).injective _ _⟩

theorem roots {ℓ : ℕ} [Fact ℓ.Prime] {k : Type} [Field k] (v : AbsoluteValue Qbar ℝ) (O : ValuationSubring Qbar)
    (hO : ∀ a, a ∈ O ↔ v a ≤ 1) (h : O →+* k) (hℓ : (ℓ : k) ≠ 0) (ζ : ℕ → Qbar) (hζ : IsRootSystem ℓ ζ) :
    ∃ ζ' : ℕ → O, algebraMap O Qbar ∘ ζ' = ζ ∧ IsRootSystem ℓ (h ∘ ζ') := by
  have hpos (m : ℕ) : 0 < ℓ ^ m := pow_pos (Fact.out : ℓ.Prime).pos m
  have hm (m : ℕ) : ζ m ∈ O := by
    rw [hO]
    have h1 : v (ζ m) ^ ℓ ^ m = 1 := by rw [← map_pow, (hζ m).1.pow_eq_one, map_one]
    exact ((pow_eq_one_iff_of_nonneg (v.nonneg _) (hpos m).ne').1 h1).le
  refine ⟨fun m => ⟨ζ m, hm m⟩, rfl, fun m => ⟨?_, ?_⟩⟩
  · have h1 : IsPrimitiveRoot (⟨ζ m, hm m⟩ : O) (ℓ ^ m) :=
      IsPrimitiveRoot.of_map_of_injective (f := O.subtype) (hζ m).1 Subtype.val_injective
    haveI : NeZero ((ℓ ^ m : ℕ) : k) := ⟨by rw [Nat.cast_pow]; exact pow_ne_zero _ hℓ⟩
    have h2 := (h1.isRoot_cyclotomic (hpos m)).map (f := h)
    rw [map_cyclotomic] at h2
    exact isRoot_cyclotomic_iff.1 h2
  · change h _ ^ ℓ = h _
    rw [← map_pow]
    congr 1
    exact Subtype.ext (hζ m).2

end TateModuleReductionWeilPairing
open TateModuleReductionWeilPairing

theorem red (ℓ : ℕ) [Fact ℓ.Prime] (hSch : AbelianSchemeFibreProperties) (hOn : LOn) (hVal : LVal) (hLift : HomomorphismMatrix ℓ) (hSpecial : LSpecial ℓ)
    (hMove : LFormMove ℓ) (hChange : LFormChange ℓ) : SpecialisationMatrixExists ℓ := by
  intro g d U ζ ε C p v φ φ' hζ hv hp hnear
  haveI : Fact p.Prime := ⟨hv.prime⟩
  obtain ⟨O, hO, hm, hu, -, hk⟩ := hVal p v hv
  obtain ⟨h, hh⟩ := hk (AlgebraicClosure (ZMod p))
  have hℓ : IsUnit (ℓ : O) := hu ℓ fun t => hp ((Nat.prime_dvd_prime_iff_eq hv.prime Fact.out).1 t)
  have hℓk : (ℓ : AlgebraicClosure (ZMod p)) ≠ 0 := by
    have := (hℓ.map h).ne_zero
    rwa [map_natCast] at this
  have hℓQ : (ℓ : Qbar) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero
  have hx (i) : U.co φ i ∈ O := (hO _).2 (hnear i).1
  have hy (i) : U.co φ' i ∈ O := by
    have := O.toSubring.sub_mem (hx i) ((hO _).2 (hnear i).2.le)
    rwa [sub_sub_cancel] at this
  obtain ⟨α, hα⟩ := ((hOn g d U).2 Qbar).2 O φ hx
  obtain ⟨β, hβ⟩ := ((hOn g d U).2 Qbar).2 O φ' hy
  have hαβ : h.comp α = h.comp β := (hOn g d U).1 _ (funext fun i => by
    change h (U.co α i) = h (U.co β i)
    rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, hh, hm]
    have := (hnear i).2
    rw [← hα, ← hβ] at this
    exact this)
  obtain ⟨hc, -, hF⟩ := hSch g U.N U.R U.𝒜
  obtain ⟨⟨F'⟩, hF'⟩ := hF _ (h.comp α)
  obtain ⟨hdim, hamp, -⟩ := hF' F'
  obtain ⟨S, hS⟩ := hSpecial g U.R O Qbar _ (toAbelianScheme U.𝒜) α h φ _ (C.fq φ) F' (C.tate φ) hc hdim hℓ hα.symm rfl
  obtain ⟨T, hT⟩ := hSpecial g U.R O Qbar _ (toAbelianScheme U.𝒜) β h φ' _ (C.fq φ') F' (C.tate φ') hc hdim hℓ hβ.symm hαβ
  obtain ⟨F, hF⟩ := (hLift g _ S).2.2.2.2.2 g _ T (MonoidHom.id _)
  have hinj : Function.Injective (algebraMap O Qbar) := Subtype.val_injective
  refine ⟨F, fun a b => ?_, ?_⟩
  · obtain ⟨y, -, hy₁, hy₂⟩ := hS a
    obtain ⟨z, -, hz₁, hz₂⟩ := hT b
    rw [← (hLift g _ T).2.1, hF, MonoidHom.id_apply, ← (pt_injective F').eq_iff, hy₂, hz₂, ← residue_iff _ h hh]
    constructor
    · rintro ⟨O', hO', s, t, hs, ht, hst⟩
      obtain rfl : O' = O := ValuationSubring.ext _ _ fun a => (hO' a).trans (hO a).symm
      have e₁ : y = s := ext_of_injective (toAbelianScheme U.𝒜) _ hinj _ _ (hy₁.symm.trans hs.symm)
      have e₂ : z = t := ext_of_injective (toAbelianScheme U.𝒜) _ hinj _ _ (hz₁.symm.trans ht.symm)
      rw [e₁, e₂]
      exact hst
    · exact fun t => ⟨O, hO, y, z, hy₁.symm, hz₁.symm, t⟩
  · obtain ⟨ζ', rfl, hζ'⟩ := roots v O hO h hℓk ζ hζ
    have f₁ := hMove g U.R O Qbar _ (toAbelianScheme U.𝒜) U.𝒜.pol α _ h φ _ (C.fq φ) F' (C.tate φ) S ζ' _ hc U.𝒜.pol_isInvertible hinj hℓQ
      hα.symm rfl hS (C.form φ)
    have f₂ := hMove g U.R O Qbar _ (toAbelianScheme U.𝒜) U.𝒜.pol β _ h φ' _ (C.fq φ') F' (C.tate φ') T ζ' _ hc U.𝒜.pol_isInvertible hinj hℓQ
      hβ.symm hαβ hT (C.form φ')
    have f₃ := ((hChange g _ F'.B T _ _ hℓk hamp.1 hζ').2 _ f₂).2.1 S F fun a => (hF a).symm
    exact SymplecticGroup.mem_iff'.2 ((hChange g _ F'.B S _ _ hℓk hamp.1 hζ').1.unique f₃ f₁)

end AbelianMotives.ClassicalResults₂.VersalFamily
