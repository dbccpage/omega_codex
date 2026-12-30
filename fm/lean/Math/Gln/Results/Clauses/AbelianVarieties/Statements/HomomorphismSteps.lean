import Gln.Results.Clauses.AbelianVarieties.Statements.AlgebraicSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj NumberField IsDedekindDomain Filter Matrix Polynomial
open scoped ComplexConjugate Classical

def St_base_points : Prop := ∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (X : Over (Spec (.of R))) [GrpObj X] (Y : Over (Spec (.of S))) [GrpObj Y] (pr : Y.left ⟶ X.left),
  IsBaseChange f X Y pr → ∀ T : Over (Spec (.of S)), ∃ e : (T ⟶ Y) ≃* (Over.mk (T.hom ≫ Spec.map (CommRingCat.ofHom f)) ⟶ X), ∀ y, (e y).left = y.left ≫ pr
def St_lift_point : Prop := ∀ (K Ω : Type) [Field K] [Field Ω] [IsAlgClosed Ω] (f : K →+* Ω) (X Y : Over (Spec (.of K))) (q : X ⟶ Y), Surjective q.left → LocallyOfFiniteType q.left →
  ∀ y : specAlong f ⟶ Y, ∃ x : specAlong f ⟶ X, x ≫ q = y
def St_graphs_inject : Prop := ∀ (K W : Type) [Field K] [PerfectField K] [CommRing W] [Algebra K W] (w : TensorProduct K (TensorProduct K W (AlgebraicClosure K)) (AlgebraicClosure K)),
  (∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, Algebra.TensorProduct.lift (AlgHom.id K (TensorProduct K W (AlgebraicClosure K)))
    (Algebra.TensorProduct.includeRight.comp (σ : AlgebraicClosure K →ₐ[K] AlgebraicClosure K)) (fun _ _ => .all _ _) w = 0) → w = 0
def St_place_above : Prop := ∀ (K : Type) [Field K] [NumberField K] (v : Place K) (𝔓 : Ideal (𝓞 (AlgebraicClosure K))), 𝔓.IsPrime → 𝔓.LiesOver v.asIdeal →
  ∃ (V : ValuationSubring (AlgebraicClosure K)) (f : ringAt v →+* V), IsLocalHom f ∧ (∀ x, (f x : AlgebraicClosure K) = algebraMap K _ (x : K)) ∧
    (∀ x, x ∈ V ↔ ∃ a s : 𝓞 (AlgebraicClosure K), s ∉ 𝔓 ∧ x * s = a) ∧ ∀ a : 𝓞 (AlgebraicClosure K), V.valuation a < 1 ↔ a ∈ 𝔓
def St_diagonal : Prop := ∀ (E k : Type) [Field E] [NumberField E] [Field k] [CharZero k] [IsAlgClosed k] (g : ℕ) (z : E →+* Matrix (Fin g) (Fin g) k),
  ∃ w : Fin g → (E →+* k), (∀ a, (z a).charpoly = ∏ i, (X - C (w i a))) ∧
    ∀ ψ : E →+* k, Nat.card {i // w i = ψ} = Module.finrank k (⨅ a : E, Module.End.eigenspace (Matrix.toLin' (z a)) (ψ a) : Submodule k (Fin g → k))
def St_end_ring : Prop := ∀ (R : Type) [CommRing R] (X Y : Over (Spec (.of R))) [GrpObj X] [GrpObj Y], IsCommMonObj Y →
  (∀ (T : Over (Spec (.of R))) (x y : T ⟶ Y), x * y = y * x) ∧ (∀ φ ψ : X ⟶ Y, IsMonHom φ → IsMonHom ψ → IsMonHom (φ * ψ) ∧ ∀ n : ℤ, IsMonHom (φ ^ n)) ∧
  ∀ α : Y ⟶ Y, IsMonHom α → ∃ ev : ℤ[X] → (Y ⟶ Y), ev 1 = 𝟙 Y ∧ ev Polynomial.X = α ∧ ∀ F G, IsMonHom (ev F) ∧ ev (F + G) = ev F * ev G ∧ ev (F * G) = ev F ≫ ev G
def St_lie_frobenius : Prop := ∀ (k : Type) [Field k] [Finite k] (g : ℕ) (A₀ : AbelianVariety k) (B : AbelianVariety (AlgebraicClosure k)) (pr : B.X.left ⟶ A₀.X.left) (π₀ : A₀.X ⟶ A₀.X)
  (π : B.X ⟶ B.X) (𝔇 : LieData B.X (Fin g → AlgebraicClosure k)), IsBaseChange (algebraMap _ _) A₀.X B.X pr → IsPowerMap A₀ π₀ (Nat.card k) → π.left ≫ pr = pr ≫ π₀.left → 𝔇.Induces π 0
def St_finrank_comp : Prop := ∀ (X Y Z : Scheme.{0}) (f : X ⟶ Y) (h : Y ⟶ Z) (a : ℕ) [IsIntegral X] [IsIntegral Y] [IsIntegral Z] [IsFinite f] [Flat f] [Surjective f] [IsFinite h] [Surjective h]
  [Flat (f ≫ h)] [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation (f ≫ h)], (∀ y, Scheme.Hom.finrank f y = a) → ∀ z, a ∣ Scheme.Hom.finrank (f ≫ h) z

end MainClauses.AbelianCuspForms
