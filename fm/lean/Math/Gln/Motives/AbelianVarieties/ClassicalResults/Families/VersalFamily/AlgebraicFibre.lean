import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Statements
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.BaseChange

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.VersalFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj Matrix Polynomial
open ShtukaTheory.Abelian (HomologyBasisIndex Qbar GalQ specOver specAut)
open MainClauses.AbelianCuspForms (Coord AbelianScheme IsBaseChange)

namespace NumberFieldFibreAlgebraic

section
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem specAut_one : specAut (1 : Gal(L/K)) = 𝟙 _ := Over.OverMorphism.ext (Spec.map_id _)

theorem specAut_mul (σ τ : Gal(L/K)) : specAut (σ * τ) = specAut σ ≫ specAut τ :=
  Over.OverMorphism.ext (Spec.map_comp (CommRingCat.ofHom (τ : L →+* L)) (CommRingCat.ofHom (σ : L →+* L)))

theorem exists_tate {ℓ g : ℕ} [Fact ℓ.Prime] (h : HomomorphismMatrix ℓ) (A : ShtukaTheory.Abelian.AbelianVariety K) (T : Coord ℓ (g + g) (specOver K L ⟶ A.X)) :
    ∃ ρ : Representation ℚ_[ℓ] Gal(L/K) (HomologyBasisIndex g → ℚ_[ℓ]), Nonempty (ShtukaTheory.Abelian.TateModule A ρ) ∧
      ∀ (σ : Gal(L/K)) (F : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]), (∀ a, cpt T (F.map (↑) *ᵥ a) = specAut σ ≫ cpt T a) →
        ρ σ = toLin' (F.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ])) := by
  obtain ⟨hadd, -, hrange, -, huniq, hex⟩ := h g _ T
  choose G hG using fun σ : Gal(L/K) =>
    hex g _ T (MonoidHom.mk' (specAut σ ≫ ·) fun a b => MonObj.comp_mul (specAut σ) a b)
  have hG' : ∀ σ a, cpt T ((G σ).map (↑) *ᵥ a) = specAut σ ≫ cpt T a := hG
  have hu : ∀ (σ : Gal(L/K)) (F : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]), (∀ a, cpt T (F.map (↑) *ᵥ a) = specAut σ ≫ cpt T a) → G σ = F :=
    fun σ F hF => huniq g _ _ fun a j => (hG' σ _).trans (hF _).symm
  have h1 : (1 : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) = 1 := Matrix.map_one _ rfl rfl
  have hm : ∀ F F' : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ], (F * F').map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) = F.map (↑) * F'.map (↑) :=
    fun F F' => Matrix.map_mul (f := PadicInt.Coe.ringHom (p := ℓ))
  let ρ : Representation ℚ_[ℓ] Gal(L/K) (HomologyBasisIndex g → ℚ_[ℓ]) :=
    { toFun := fun σ => toLin' ((G σ).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]))
      map_one' := by
        rw [hu 1 1 fun a => by rw [h1, one_mulVec, specAut_one, Category.id_comp], h1]
        exact toLin'_one
      map_mul' := fun σ τ => by
        rw [hu (σ * τ) (G σ * G τ) fun a => by rw [hm, ← mulVec_mulVec, hG', hG', specAut_mul, Category.assoc], hm]
        exact toLin'_mul _ _ }
  refine ⟨ρ, ⟨⟨cpt T, hadd, hrange, ⟨g + g, (Pi.basisFun ℚ_[ℓ] (HomologyBasisIndex g)).reindex finSumFinEquiv, fun a => ?_⟩, hG'⟩⟩,
    fun σ F hF => congrArg (fun N : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ] => toLin' (N.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]))) (hu σ F hF)⟩
  refine (T.ker _).trans (forall_congr' fun i => ?_)
  rw [Module.Basis.repr_reindex_apply, Pi.basisFun_repr, Function.comp_apply]
end

def carry {ℓ n : ℕ} [Fact ℓ.Prime] {M M' : Type} [Group M] [Group M'] (S : Coord ℓ n M) (e : M ≃* M') : Coord ℓ n M' where
  p := e.toMonoidHom.comp S.p
  ker x := (map_eq_one_iff e e.injective).trans (S.ker x)
  range y := by
    obtain ⟨z, rfl⟩ := e.surjective y
    refine Iff.trans (exists_congr fun x => e.injective.eq_iff) ((S.range z).trans (exists_congr fun m => ?_))
    rw [← map_pow, map_eq_one_iff e e.injective]

theorem exists_points {R K L : Type} [CommRing R] [Field K] [Field L] [Algebra K L] {𝒳 : AbelianScheme R} {φ : R →+* K}
    (F₀ : Fibre 𝒳 φ) (F : Fibre 𝒳 ((algebraMap K L).comp φ)) :
    ∃ e : F.B.Pt ≃* (specOver K L ⟶ F₀.B.X), ∀ y, (e y).left ≫ F₀.pr = F.pt y := by
  obtain ⟨e₀, h₀⟩ := F₀.isBase.points (specOver K L) (sp ((algebraMap K L).comp φ))
    (Spec.map_comp (CommRingCat.ofHom φ) (CommRingCat.ofHom (algebraMap K L)))
  obtain ⟨e₁, h₁⟩ := F.isBase.points (MainClauses.AbelianCuspForms.specAlong (algebraMap L L)) (sp ((algebraMap K L).comp φ))
    (Spec.map_comp (CommRingCat.ofHom ((algebraMap K L).comp φ)) (CommRingCat.ofHom (algebraMap L L)))
  exact ⟨e₁.trans e₀.symm, fun y => (h₀ _).symm.trans ((congrArg (·.left) (e₀.apply_symm_apply (e₁ y))).trans (h₁ y))⟩

end NumberFieldFibreAlgebraic

theorem algebraic (ℓ : ℕ) [Fact ℓ.Prime] (h₁ : AbelianSchemeFibreProperties) (h₂ : LOn) (h₃ : HomomorphismMatrix ℓ) : HAlgebraic ℓ := by
  intro d W g K _ _ _ x hx
  obtain ⟨φ, rfl⟩ := (((h₂ g d (W.U g)).2 K).1 x).1 hx
  obtain ⟨F₀⟩ := ((h₁ g _ _ (W.U g).𝒜).2.2 K φ).1
  obtain ⟨e, he⟩ := NumberFieldFibreAlgebraic.exists_points F₀ ((W.D g).fq ((algebraMap K Qbar).comp φ))
  let A : ShtukaTheory.Abelian.AbelianVariety K := @ShtukaTheory.Abelian.AbelianVariety.mk K _ F₀.B.X F₀.B.grp F₀.B.isProper F₀.B.geomIntegral
  obtain ⟨ρ, hρ, hu⟩ := NumberFieldFibreAlgebraic.exists_tate h₃ A (NumberFieldFibreAlgebraic.carry ((W.D g).tate ((algebraMap K Qbar).comp φ)) e)
  refine ⟨A, ρ, hρ, fun σ τ hστ => hu σ _ fun a => F₀.isBase.hom_ext ?_⟩
  have hr : (τ : Qbar →+* Qbar) = (σ : Qbar →+* Qbar) := RingHom.ext fun a => (hστ a).symm
  have hc : (σ : Qbar →+* Qbar).comp ((algebraMap K Qbar).comp φ) = (algebraMap K Qbar).comp φ :=
    RingHom.ext fun r => σ.commutes (φ r)
  have h := (W.D g).gal_spec τ ((algebraMap K Qbar).comp φ) a
  rw [hr, hc] at h
  exact (he _).trans (h.trans ((congrArg (sp (σ : Qbar →+* Qbar) ≫ ·) (he _).symm).trans (Category.assoc _ _ _).symm))

end AbelianMotives.ClassicalResults₂.VersalFamily
