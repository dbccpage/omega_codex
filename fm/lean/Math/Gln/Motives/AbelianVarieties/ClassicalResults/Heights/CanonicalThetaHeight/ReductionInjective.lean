import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamilySchemes.AdditionGraphClosed
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamilySchemes.Nullstellensatz
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.HomogeneousCoordinates
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.BasePoints
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.ValuationRing
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.SameReduction
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.AbelianSchemeFibres
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.TorsionSpecialisation

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj Matrix NeronModelInfra GoodReductionJacobian
open ShtukaTheory.Abelian (HomologyBasisIndex Qbar Same HaveSameReduction)
open VersalFamily (Framed sp PP IsCoords Univ Data toAbelianScheme Fibre)
open MainClauses.AbelianCuspForms (AbelianScheme IsBaseChange specAlongRingHom law homAsPoint)
open MainClauses.AbelianCuspForms.PointSpecialisation (pointsAlong)
open SiegelFamily (Frames Pts Link)

attribute [local instance] MvPolynomial.gradedAlgebra

namespace TorsionReductionInjective

theorem injective {R k k' : Type} [CommRing R] [Field k] [Field k'] (X : Over (Spec (.of R))) [GrpObj X] (φ : R →+* k) (e : k →+* k') :
    Function.Injective (pointsAlong X φ e _ rfl) := fun a b h => by
  have : Epi (sp e) := Flat.epi_of_flat_of_surjective _
  exact Over.OverMorphism.ext ((cancel_epi (sp e)).1 (congrArg (fun z : specAlongRingHom _ ⟶ X => z.left) h))

theorem descend {g N : ℕ} {R k : Type} [CommRing R] [Field k] (X : Framed g N R) (φ : R →+* k) (e : k →+* ℂ)
    (y : specAlongRingHom (e.comp φ) ⟶ (toAbelianScheme X).X) (P : Fin (N + 1) → k) (h : IsCoords (y.left ≫ X.frame.toProj) (e ∘ P)) :
    ∃ s : specAlongRingHom φ ⟶ (toAbelianScheme X).X, pointsAlong _ φ e _ rfl s = y ∧ IsCoords (s.left ≫ X.frame.toProj) P := by
  have hci := X.frame_isClosedImmersion
  have hy := SiegelFamily.AdditionGraphClosed.over_π X (homAsPoint y)
  have hu : ∃ i, IsUnit (P i) := by
    obtain ⟨i, -, -, hi, -⟩ := h
    exact ⟨i, Ne.isUnit fun h0 => hi.ne_zero ((congrArg e h0).trans e.map_zero)⟩
  obtain ⟨u, hu₁, hu₂⟩ := (VersalFamily.coords R k N).2.2.1 φ P hu
  obtain ⟨s, rfl⟩ : ∃ s, s ≫ X.frame.toProj = u := by
    refine (SiegelFamily.ProjectivePointsNullstellensatz.points 0 _ φ _ _ hu₁ hu₂).2 fun n hn F hF => e.injective ?_
    rw [MvPolynomial.eval₂_comp_left, map_zero]
    exact (SiegelFamily.ProjectivePointsNullstellensatz.points 0 _ _ _ _ hy h).1 ⟨_, rfl⟩ n hn F hF
  have hs : s ≫ X.f = sp φ := by rw [← hu₁, Category.assoc, X.frame.toProj_π]
  refine ⟨Over.homMk s hs, Over.OverMorphism.ext ((cancel_mono X.frame.toProj).1 ((Category.assoc _ _ _).trans ?_)), hu₂⟩
  refine ((VersalFamily.coords R ℂ N).2.2.2 _ _ _ _ ((VersalFamily.coords R k N).2.1 ℂ e _ _ hu₂) h (Eq.trans ?_ hy.symm)).2 ⟨1, by simp⟩
  rw [Category.assoc, hu₁, SiegelFamily.AdditionGraphClosed.sp_comp]

variable {ℓ : ℕ} [Fact ℓ.Prime] {g d : ℕ} {U : Univ g d} {ζ : ℕ → Qbar} {ε : ℤ} {D : Data ℓ U ζ ε} {Φ : Frames D.family d} (L : Link Φ)

theorem base (O : ValuationSubring Qbar) (x : Fin U.m → Qbar) (e : Qbar →+* ℂ) (z : Pts D.family) (hz : z.1 = e ∘ x) (hx : ∀ i, x i ∈ O) :
    ∃ ψ : U.R →+* O, e.comp (O.subtype.comp ψ) = L.φ z := by
  obtain ⟨φ, rfl⟩ := (((VersalFamily.on g d U).2 Qbar).1 x).1 fun f hf => e.injective (by
    have := z.2 f hf
    rw [hz] at this
    rw [map_zero, ← this]
    exact DFunLike.congr_fun (MvPolynomial.comp_aeval x e.toRatAlgHom) f)
  obtain ⟨ψ, rfl⟩ := ((VersalFamily.on g d U).2 Qbar).2 O φ hx
  exact ⟨ψ, (VersalFamily.on g d U).1 ℂ (((L.co z).trans hz).symm)⟩

theorem hom (z : Pts D.family) (φ : U.R →+* ℂ) (hφ : φ = L.φ z) : ∃ π : AppellHumbert₂.E g → (specAlongRingHom φ ⟶ (toAbelianScheme U.𝒜).X),
    (∀ v w, π (v + w) = π v * π w) ∧ (∀ w, IsCoords ((π w).left ≫ U.𝒜.frame.toProj) ((Φ.fr z).θ w)) ∧
    ∀ (N : ℕ) (a : HomologyBasisIndex g → ℤ), N ≠ 0 → π (rat (Φ.fr z).Ω fun i => a i / N) ^ N = 1 ∧
      (π (rat (Φ.fr z).Ω fun i => a i / N) = 1 → ∃ s, a = N • s) := by
  subst hφ
  let π : AppellHumbert₂.E g → (specAlongRingHom (L.φ z) ⟶ (toAbelianScheme U.𝒜).X) := fun w => Over.homMk (L.pt z w).1 (L.pt z w).2
  have ha (v w) : π (v + w) = π v * π w := MainClauses.AbelianCuspForms.toPt_injective (by
    rw [MainClauses.AbelianCuspForms.toPt_mul, (VersalFamily.abelianScheme_fibre_properties g U.N U.R U.𝒜).2.1]
    exact L.add z v w)
  let π' : Multiplicative (AppellHumbert₂.E g) →* (specAlongRingHom (L.φ z) ⟶ (toAbelianScheme U.𝒜).X) := MonoidHom.mk' (fun w => π w.toAdd) ha
  have h1 (w) : π w = 1 ↔ ∃ a, w = AppellHumbert₂.lat (Φ.fr z).Ω a := by
    rw [← π'.map_one, ← MainClauses.AbelianCuspForms.toPt_injective.eq_iff]
    refine (L.eq_iff z w 0).trans ?_
    simp only [zero_add]
  refine ⟨π, ha, L.coords z, fun N a hN => ⟨?_, fun h => ?_⟩⟩
  · refine (π'.map_pow (.ofAdd _) N).symm.trans ((h1 _).2 ⟨a, ?_⟩)
    refine (map_nsmul (Φ.fr z).Ω N _).symm.trans (congrArg (Φ.fr z).Ω (funext fun i => ?_))
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
    simp only [Pi.smul_apply, nsmul_eq_mul]
    push_cast
    field_simp
  · obtain ⟨s, hs⟩ := (h1 _).1 h
    refine ⟨s, funext fun i => ?_⟩
    have h2 : (((a i : ℚ) / N : ℚ) : ℝ) = s i := congrFun ((Φ.fr z).Ω.injective hs) i
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
    push_cast at h2
    rw [div_eq_iff this] at h2
    rw [Pi.smul_apply, nsmul_eq_mul, mul_comm]
    exact_mod_cast h2

end TorsionReductionInjective

open TorsionReductionInjective in
theorem sSep : SiegelFamilySeparation := by
  intro ℓ _ g d U ζ ε D Φ _ L p v x e z w P P' N a hp hz hx hN hP hP' hm
  obtain ⟨O, hO, hM, hu, -⟩ := VersalFamily.val p v hp
  obtain ⟨ψ, hψ⟩ := base L O x e z hz fun i => (hO _).2 (hx i)
  obtain ⟨π, ha, hc, ht⟩ := hom L z _ hψ
  obtain ⟨h₁, h₂⟩ := ht N a fun h => hN (h ▸ dvd_zero p)
  obtain ⟨s, hs, cs⟩ := descend U.𝒜 _ e _ P (SiegelFamily.AdditionGraphClosed.coords_of_same (hc _) hP)
  obtain ⟨t, ht, ct⟩ := descend U.𝒜 _ e _ P' (SiegelFamily.AdditionGraphClosed.coords_of_same (hc _) hP')
  have hb := MainClauses.AbelianCuspForms.PointSpecialisation.pointsAlong_bijective O (toAbelianScheme U.𝒜).X ψ _ rfl
  obtain ⟨s, rfl⟩ := hb.2 s
  obtain ⟨t, rfl⟩ := hb.2 t
  let r := (pointsAlong (toAbelianScheme U.𝒜).X (O.subtype.comp ψ) e _ rfl).comp (pointsAlong (toAbelianScheme U.𝒜).X ψ O.subtype _ rfl)
  have hr : Function.Injective r := (injective _ _ e).comp hb.1
  have h₃ : r (s⁻¹ * t) = π (rat (Φ.fr z).Ω fun i => a i / N) := by
    rw [map_mul, map_inv, show r s = _ from hs, show r t = _ from ht, ha, inv_mul_cancel_left]
  have hci := U.𝒜.frame_isClosedImmersion
  have h₄ := (VersalFamily.PointsMeetAtPrime.meet_proj VersalFamily.coords v O hO hM ((homAsPoint s).1 ≫ U.𝒜.frame.toProj) ((homAsPoint t).1 ≫ U.𝒜.frame.toProj) P P'
    cs ct ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((SiegelFamily.AdditionGraphClosed.over_π U.𝒜 (homAsPoint s)).trans
      (SiegelFamily.AdditionGraphClosed.over_π U.𝒜 (homAsPoint t)).symm)).trans (Category.assoc _ _ _).symm))).1 hm
  have h₅ : pointsAlong (toAbelianScheme U.𝒜).X ψ (IsLocalRing.residue O) _ rfl s = pointsAlong (toAbelianScheme U.𝒜).X ψ (IsLocalRing.residue O) _ rfl t :=
    Over.OverMorphism.ext ((cancel_mono U.𝒜.frame.toProj).1 h₄)
  have h₆ := VersalFamily.LSpecialAux.rigid (toAbelianScheme U.𝒜) ψ (IsLocalRing.residue O) N (hu N hN) (s⁻¹ * t)
    (hr (by rw [map_pow, h₃, h₁, map_one])) (by rw [map_mul, map_inv, h₅, inv_mul_cancel])
  exact h₂ (by rw [← h₃, h₆, map_one])

end AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
