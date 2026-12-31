import Gln.Results.Clauses.AbelianVarieties.Statements.HomomorphismSteps
import Gln.Results.Clauses.AbelianVarieties.TateModules.Coordinates
import Gln.Results.Clauses.AbelianVarieties.TateModules.InducedMatrix
import Gln.Results.Clauses.AbelianVarieties.TateModules.HomologyLattice

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory AlgebraicGeometry MonObj NumberField Matrix

namespace RationalHomologyRealStructure
variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}

lemma isContinuous_toRep {G k : Type} [Group G] [TopologicalSpace G] [Field k] [TopologicalSpace k] [IsTopologicalRing k] {n : ℕ}
    (ρ : G →* GL (Fin n) k) (h : Continuous ρ) : IsContinuous (toRep ρ) := by
  intro v l
  have h1 : Continuous fun σ => (ρ σ).val *ᵥ v := (Units.continuous_val.comp h).matrix_mulVec continuous_const
  exact l.continuous_on_pi.comp h1

lemma exists_module (h₂ : St_lattice_coord) (h₃ : St_galois) {n : ℕ} (q : Multiplicative (Fin n → ℚ) →* A.BarPt)
    (hk : ∀ x, q (.ofAdd x) = 1 ↔ ∀ i, ∃ a : ℤ, x i = a) (hr : ∀ y, y ∈ Set.range q ↔ ∃ m : ℕ, 0 < m ∧ y ^ m = 1) (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ (ρ : Representation ℚ_[ℓ] (GaloisGroup K) (Fin n → ℚ_[ℓ])) (S : TateModule A ρ), IsContinuous ρ ∧
      (∀ (φ : A.X ⟶ A.X) (M : Matrix (Fin n) (Fin n) ℤ), (∀ x, q (.ofAdd (M.map Int.cast *ᵥ x)) = q (.ofAdd x) ≫ φ) →
        S.Induces S φ (M.map Int.cast).toLin') ∧
      ∀ (c : GaloisGroup K) (C : Matrix (Fin n) (Fin n) ℤ), (∀ x, (q (.ofAdd (C.map Int.cast *ᵥ x))).left =
        Spec.map (CommRingCat.ofHom (c : AlgebraicClosure K →+* AlgebraicClosure K)) ≫ (q (.ofAdd x)).left) →
        ∀ a, C.map Int.cast *ᵥ a = ρ c a := by
  obtain ⟨S, hS⟩ := h₂ ℓ n A.BarPt q hk hr
  obtain ⟨ρ, hρ, hg⟩ := h₃ K ℓ n A S
  let T : Tate ℓ A := ⟨n, ρ, S.p, S.ker, S.range, hg⟩
  refine ⟨toRep ρ, TateModuleCoordinates.toModule T, isContinuous_toRep ρ hρ, fun φ M hM a => (hS (· ≫ φ) M hM a).symm, fun c C hC a => ?_⟩
  have h := hS (fun y => specAut c ≫ y) C fun x => Over.OverMorphism.ext (hC x)
  have h' : C.map Int.cast = (ρ c).val := InducedTateMatrix.unique T _ _ fun x =>
    (h x).trans (Over.OverMorphism.ext (hg c x).symm)
  rw [h']
  rfl

open HomologyLatticeEndomorphisms in
def latticeOf (h₄ : St_torsion) (g : ℕ) (r : (A.X ⟶ A.X) → Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ) (hdim : topologicalKrullDim A.X.left = g)
    (hT : ∀ (ℓ) [Fact ℓ.Prime], ∃ (ρ : Representation ℚ_[ℓ] (GaloisGroup K) (Fin (2 * g) → ℚ_[ℓ])) (S : TateModule A ρ),
      IsContinuous ρ ∧ ∀ φ, IsMonHom φ → S.Induces S φ ((r φ).map Int.cast).toLin') : HomologyLattice A where
  g := g
  r := r
  dim := hdim
  inj φ ψ h h' hr := by
    obtain ⟨ρ, S, -, hS⟩ := hT 2
    rw [← mul_inv_eq_one]
    refine h₄ K A A 2 _ Nat.prime_two (hom_mul h (hom_inv h')) fun y hy => ?_
    obtain ⟨a, rfl⟩ := (S.range y).2 hy
    rw [MonObj.comp_mul, GrpObj.comp_inv, hS φ h a, hS ψ h' a, hr, mul_inv_cancel]
  add φ ψ h h' := by
    obtain ⟨ρ, S, -, hS⟩ := hT 2
    apply cast_inj (ℓ := 2)
    refine induces_unique coordinates induced S (hom_mul h h') (hS _ (hom_mul h h')) fun a => ?_
    rw [MonObj.comp_mul, hS φ h a, hS ψ h' a, ← S.point_add, Matrix.map_add _ Int.cast_add, map_add, LinearMap.add_apply]
  comp φ ψ h h' := by
    obtain ⟨ρ, S, -, hS⟩ := hT 2
    apply cast_inj (ℓ := 2)
    refine induces_unique coordinates induced S (hom_comp h h') (hS _ (hom_comp h h')) fun a => ?_
    have := Matrix.map_mul (L := r ψ) (M := r φ) (f := Int.castRingHom ℚ_[2])
    simp only [Int.coe_castRingHom] at this
    rw [← Category.assoc, hS φ h a, hS ψ h', this, Matrix.toLin'_mul, LinearMap.comp_apply]
  one := by
    obtain ⟨ρ, S, -, hS⟩ := hT 2
    apply cast_inj (ℓ := 2)
    refine induces_unique coordinates induced S hom_id (hS _ hom_id) fun a => ?_
    rw [Category.comp_id, Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.toLin'_one, LinearMap.id_apply]
  tate ℓ _ := by
    obtain ⟨ρ, S, hρ, hS⟩ := hT ℓ
    refine ⟨⟨((coordinates K ℓ A).2 _ ρ S).choose⟩, fun T => ?_⟩
    obtain ⟨e, he, hg⟩ := compare coordinates induced S T
    refine ⟨continuous_of hρ T.ρ e hg, e, fun φ h x => ?_⟩
    rw [he, he, hS φ h x, Matrix.toLin'_apply]

variable (K) in
lemma exists_embedding : Nonempty (AlgebraicClosure K →+* ℂ) := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) := Algebra.IsAlgebraic.trans ℚ K _
  exact ⟨(IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosure K) (M := ℂ)).toRingHom⟩

end RationalHomologyRealStructure

theorem homology_holds (h₁ : St_betti) (h₂ : St_lattice_coord) (h₃ : St_galois) : Homology := by
  intro K _ _ A
  obtain ⟨κ⟩ := RationalHomologyRealStructure.exists_embedding K
  obtain ⟨g, q, r, J, hdim, hk, hr, -, hφ, -⟩ := h₁ K A κ
  refine ⟨g, r, hdim, fun ℓ _ => ?_⟩
  obtain ⟨ρ, S, hρ, hS, -⟩ := RationalHomologyRealStructure.exists_module h₂ h₃ q hk hr ℓ
  exact ⟨ρ, S, hρ, fun φ h => hS φ _ (hφ φ h).1⟩

theorem realStructure_holds (h₁ : St_betti) (h₂ : St_lattice_coord) (h₃ : St_galois) (h₄ : St_torsion) : RealStructure := by
  rintro K _ _ A c ⟨κ, hκ⟩
  obtain ⟨g, q, r, J, hdim, hk, hr, hJ, hφ, hc⟩ := h₁ K A κ
  obtain ⟨C, hCJ, hC⟩ := hc c hκ
  refine ⟨RationalHomologyRealStructure.latticeOf h₄ g r hdim fun ℓ _ => ?_, C, J, hJ, hCJ, fun φ h => (hφ φ h).2, fun ℓ _ T => ?_⟩
  · obtain ⟨ρ, S, hρ, hS, -⟩ := RationalHomologyRealStructure.exists_module h₂ h₃ q hk hr ℓ
    exact ⟨ρ, S, hρ, fun φ h => hS φ _ (hφ φ h).1⟩
  · obtain ⟨ρ, S, -, hS, hG⟩ := RationalHomologyRealStructure.exists_module h₂ h₃ q hk hr ℓ
    obtain ⟨e, he, hg⟩ := HomologyLatticeEndomorphisms.compare coordinates induced S T
    refine ⟨e, fun φ h x => ?_, fun x => (congrArg e (hG c C hC x)).trans (hg c x)⟩
    exact (he _).trans ((hS φ _ (hφ φ h).1 x).symm.trans (congrArg (· ≫ φ) (he x).symm))

end MainClauses.AbelianCuspForms
