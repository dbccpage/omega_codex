import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Statements

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.VersalFamily
open CategoryTheory AlgebraicGeometry MonObj Matrix
open ShtukaTheory.Abelian (HomologyBasisIndex Qbar GalQ)
open MainClauses.AbelianCuspForms (Coord AbelianScheme IsBaseChange specAlongRingHom specAlong)

namespace LGalBettiAux

theorem move {ℓ : ℕ} [Fact ℓ.Prime] (h₁ : AbelianSchemeFibreProperties) (h₃ : LSpecial ℓ) {g N : ℕ} {R k k' : Type} [CommRing R] [Field k] [CharZero k] [Field k']
    [IsAlgClosed k'] (X : Framed g N R) (φ : R →+* k) (h : k →+* k') (F : Fibre (toAbelianScheme X) φ) (F' : Fibre (toAbelianScheme X) (h.comp φ))
    (S : Coord ℓ (g + g) F.B.Pt) : ∃ S' : Coord ℓ (g + g) F'.B.Pt, ∀ a, F'.pt (cpt S' a) = sp h ≫ F.pt (cpt S a) := by
  obtain ⟨hc, -, hf⟩ := h₁ g N R X
  obtain ⟨S', hS⟩ := h₃ g R k k k' (toAbelianScheme X) φ h φ (h.comp φ) F F' S hc ((hf k' _).2 F').1
    (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero).isUnit rfl rfl
  refine ⟨S', fun a => ?_⟩
  obtain ⟨y, -, e, e'⟩ := hS a
  have : sp (algebraMap k k) = 𝟙 _ := Spec.map_id _
  rw [e, e', this, Category.id_comp]

end LGalBettiAux

theorem galBetti (ℓ : ℕ) [Fact ℓ.Prime] (h₁ : AbelianSchemeFibreProperties) (h₂ : HomomorphismMatrix ℓ) (h₃ : LSpecial ℓ) (h₄ : LBettiCoord ℓ) : LGalBetti ℓ := by
  intro g d U ζ ε C φ
  refine ⟨fun σ => ?_, fun e => ?_⟩
  · obtain ⟨S', hS⟩ := LGalBettiAux.move h₁ h₃ U.𝒜 φ (σ : Qbar →+* Qbar) (C.fq φ) (C.fq _) (C.tate φ)
    obtain ⟨F, hF⟩ := (h₂ g _ S').2.2.2.2.2 g _ (C.tate _) (MonoidHom.id _)
    exact ⟨F, fun a => (congrArg (C.fq _).pt (hF a)).trans (hS a)⟩
  · obtain ⟨S', hS⟩ := LGalBettiAux.move h₁ h₃ U.𝒜 φ e (C.fq φ) (C.fc _) (C.tate φ)
    obtain ⟨T, hT, -⟩ := h₄ g _ (C.unif (e.comp φ))
    obtain ⟨F, hF⟩ := (h₂ g _ T).2.2.2.2.2 g _ S' (MonoidHom.id _)
    exact ⟨F, fun a j => (hS _).symm.trans (congrArg (C.fc _).pt ((hF _).trans (hT a j)))⟩

end AbelianMotives.ClassicalResults₂.VersalFamily
