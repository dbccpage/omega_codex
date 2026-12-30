import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.Steps
import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTateUniqueness.Steps

set_option autoImplicit false

noncomputable section

open NumberField Filter Topology Function
open FontaineMazurTheory.SatoTate (IsMaximalCompact algebraicGroup IsEquidistributed)
open GeneralLinearForms.MainStatements₂ (unitaryMatrixEigenvalues)
open GeneralLinearForms.Unique (Cpt tr IrrOn AgreeOnRelated Over Same Strong componentMapKernel pre CentralIsogenyKernel CircleCharacters Good ann Upto Hilbert Types ForAligned)
open GeneralLinearForms.Unique.Image (Primitive LowRank DerivedGroupCentre)

namespace MainClauses.ArithmeticGeometry.Name
open LocalLanglandsTheory MainClauses.ArithmeticGeometry.Param MainClauses.ArithmeticGeometry.Joint
open CharactersWithLocalConditions (Fld)
open Lift (U)
open Transfer (Grp)

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
def Torus (P : Subgroup G) (ε : G) : Prop := ε ∈ Subgroup.connectedComponentOfOne G ∧ (∀ g ∈ P, Commute g ε) ∧ ε * ε = 1 ∧
  ∃ (W : Subgroup G) (s : ℕ) (a : P →* Equiv.Perm (Fin s)) (θ : Fin s → G → Circle), W ≤ P ∧ IsOpen (W : Set G) ∧ (∀ g ∈ P, ∀ w ∈ W, g⁻¹ * w * g ∈ W) ∧ (∀ g i, a g i = i ↔ g.val ∈ W) ∧
    (∀ i, ContinuousOn (θ i) W ∧ θ i ε = 1 ∧ ∀ w ∈ W, (∀ w' ∈ W, θ i (w * w') = θ i w * θ i w') ∧ ∀ g : P, θ (a g i) w = θ i (g.val⁻¹ * w * g.val)) ∧
    ∀ χ : Subgroup.connectedComponentOfOne G →ₜ* Circle, (∀ x, x.val = ε → χ x = 1) → ∃! m : Fin s → ℤ, ∀ x, χ x = ∏ i, θ i x.val ^ m i
def ConjugacyCaseCondition {d : ℕ} (ρ : G →ₜ* U d) : Prop := CentralIsogenyKernel G ≤ componentMapKernel ρ ∨ IrrOn Set.univ ρ ∧ (Primitive ρ ∨ LowRank d)
end

def St_abel : Prop := ForAligned fun G _ S Φ => ∀ (ε : G) (η : G →ₜ* Circle), Torus ⊤ ε → (η ε : ℂ) = -1 → ∃ Q, Upto S Φ Q (DerivedGroupCentre G)
def St_hilbert : Prop := ∀ (G Γ : Cpt) [TotallyDisconnectedSpace Γ] (γ : G →ₜ* Γ), Over γ → Hilbert Γ → Torus ⊤ (1 : G) → Hilbert G
def St_cover : Prop := ∀ (G Γ : Cpt) [TotallyDisconnectedSpace Γ] [(DerivedGroupCentre G).Normal] (γ : G →ₜ* Γ) (ε : G) (η : G →ₜ* Circle) (d : ℕ) (ρ : G →ₜ* U d), Over γ → Hilbert Γ → Torus ⊤ ε → (η ε : ℂ) = -1 →
  ConjugacyCaseCondition ρ → ∃ X : Subgroup (CircleCharacters (DerivedGroupCentre G)), Good X ∧ ann X ≤ componentMapKernel ρ
def St_cond : Prop := ∀ (G : Cpt) (n : ℕ) (Γ : Subgroup (U n)) (j : G →ₜ* Γ), Surjective j → IsRigid Γ → ConjugacyCaseCondition ((standard Γ).comp j)
def CompactGroupConjugacyCases : Prop := ∀ (G G' Γ₀ Γ₁ : Cpt) [TotallyDisconnectedSpace Γ₀] (γ : G →ₜ* Γ₀) (γ' : G' →ₜ* Γ₀) S Φ (ι : Γ₁ →ₜ* Γ₀) (ε : pre γ ι.toMonoidHom.range) (η : pre γ ι.toMonoidHom.range →ₜ* Circle)
  (n : ℕ) (Γ : Subgroup (U n)) (j : G →ₜ* Γ) (ρ' : G' →ₜ* U n), Strong γ γ' S → GeneralLinearForms.Unique.Aligned γ γ' S Φ → Injective ι → IsOpen (Set.range ι) → Hilbert Γ₁ →
  Torus (pre γ ι.toMonoidHom.range) ε.val → (η ε : ℂ) = -1 → (∀ y, ∃ g, γ g ∈ Set.range ι ∧ j g = y) → IsRigid Γ → AgreeOnRelated S (tr ((standard Γ).comp j)) (tr ρ') →
  ∃ B : U n, (∀ g, γ g ∈ Set.range ι → ∃ g', S g g' ∧ B * (j g).val * B⁻¹ = ρ' g') ∧ ∀ g', γ' g' ∈ Set.range ι → ∃ g, γ g = γ' g' ∧ B * (j g).val * B⁻¹ = ρ' g'
def St_carry : Prop := ∀ (I : Type) (G G' Γ₀ Γ₁ : Cpt) [TotallyDisconnectedSpace Γ₀] (n : ℕ) (K : Subgroup (GL (Fin n) ℂ)) (Γ : Subgroup (U n)) (Δ : Type) [Group Δ] (γ : G →ₜ* Γ₀) (γ' : G' →ₜ* Γ₀)
  (j : G →ₜ* K) (j' : G' →ₜ* Γ) (x : I → G) (x' : I → G') (r : Γ₀ →* Δ) (p : K →* Δ) (q : Γ →* Δ) (e : ConjClasses K ≃ ConjClasses Γ) (u : K →ₜ* U n) (b : GL (Fin n) ℂ)
  (ι : Γ₁ →ₜ* Γ₀) (ε : pre γ' ι.toMonoidHom.range) (η : pre γ' ι.toMonoidHom.range →ₜ* Circle),
  Same (InConjClassAt x') (InConjClassAt x) γ' γ → Surjective j → (∀ g, p (j g) = r (γ g)) → (∀ g, q (j' g) = r (γ' g)) → (∀ y, q y = 1 → ∃ g ∈ componentMapKernel γ', j' g = y) →
  (∀ a, (u a).val = (b * a * b⁻¹).val) → SameEigenvaluesAlmostEverywhere (u ∘ j ∘ x) (fun v => (j' (x' v)).val) → (∀ a c, e (.mk a) = .mk c ↔ GeneralLinearForms.Unique.Rel (InConjClassAt (j ∘ x)) (InConjClassAt (j' ∘ x')) a c) →
  Injective ι → IsOpen (Set.range ι) → Hilbert Γ₁ → Surjective (r ∘ ι) → Torus (pre γ' ι.toMonoidHom.range) ε.val → (η ε : ℂ) = -1 → IsRigid Γ → ∃ b', Carries p q e b' ⊤
def St_fill : Prop := ∀ (F : Type) [Field F] [NumberField F] (C K : Cpt) (f : C →ₜ* K) (x : RamanujanSelberg.Pl F → C), IsEquidistributed x → IsEquidistributed (f ∘ x) → Surjective f
def St_finite : Prop := ∀ (G Γ Γ₁ : Cpt) [TotallyDisconnectedSpace Γ] (γ : G →ₜ* Γ) (Q : Subgroup Γ) (η : pre γ Q →ₜ* Circle) (i : Circle →ₜ* pre γ Q) (ι : Γ₁ →ₜ* Γ), Over γ → Types G → Hilbert G →
  Q.Normal → IsOpen (Q : Set Γ) → (∀ z, η (i z) = z) → Injective ι → IsOpen (Set.range ι) → (∀ g, ι g ∈ Q) → Hilbert Γ₁

section
variable {D : Datum} {k : Fld} [NumberField k] {n m : ℕ}
def Motivic (ρ : Rep D k n) : Prop := ∀ x, (∀ t : ℂˣ, (t : ℂ) = ‖(t : ℂ)‖ → mat ρ (x⁻¹ * D.ι t * x) = 1) ∧ mat ρ (x⁻¹ * D.ι (-1) * x) = mat ρ (D.ι (-1))
def HasType {N : Subgroup GQ} (ξ : N.comap D.gal →ₜ* Circle) (h : GQ → ℤ) : Prop := ∀ x (t : ℂˣ) z, z.val = x⁻¹ * D.ι t * x → (ξ z : ℂ) = ((t : ℂ) / ‖(t : ℂ)‖) ^ h (D.gal x)
def IsOdd (D : Datum) (h : GQ → ℤ) : Prop := ∀ y x, h (y⁻¹ * D.gal D.j * y * x) = -h x
def IsSum (ρ : Rep D k n) (τ : Rep D k m) (ρ' : Rep D k (n + m)) : Prop := ∀ z, (ρ' z).val = sum (ρ z).val (τ z).val
def IsImaginary (D : Datum) (Q : Subgroup GQ) : Prop := IsOpen (Q : Set GQ) ∧ Q.index = 2 ∧ D.gal D.j ∉ Q
def All (D : Datum) : Prop := ∀ (k : Fld) [NumberField k], In D k
end

def St_cases : Prop := ∀ (D : Datum) (k : Fld) [NumberField k], In D k → Cases D k
def St_motivic : Prop := ForAd fun k _ n _ _ σ R => ∀ D c γ (ρ : Rep D k n), In D k → IsGal c γ → IsGeometric R → Tied σ R γ ρ → Motivic ρ
def St_realise : Prop := ∀ (D : Datum) (k : Fld) [NumberField k], In D k → ∀ (n : ℕ) (ρ : Rep D k n), Motivic ρ → ∃ A B, IsLAlgebraic A ∧ AutomorphicTensorProduct.rank A = n ∧ IsUnitaryPart (AutomorphicTensorProduct.satI A) B ∧ IsParameter B ρ
def St_weil : Prop := ∀ D, All D → ∀ (N : Subgroup GQ) (ξ : N.comap D.gal →ₜ* Circle) h (w : ℤ), IsOpen (N : Set GQ) → HasType ξ h → (∀ x, Even (h x - w)) → IsOdd D h
def St_make : Prop := ∀ D, All D → ∀ (N : Subgroup GQ) (h : GQ → ℤ) (w : ℤ), IsOpen (N : Set GQ) → (∀ x, ∀ v ∈ N, h (x * v) = h x) → (∀ x, Even (h x - w)) → IsOdd D h →
  ∃ ξ : N.comap D.gal →ₜ* Circle, HasType ξ h
def St_induce : Prop := ∀ (D : Datum) (k : Fld) [NumberField k] (N : Subgroup GQ) (ξ : N.comap D.gal →ₜ* Circle), N.Normal → IsOpen (N : Set GQ) → ∃ (m : ℕ) (τ : Rep D k m) (s : Fin m → D.Z),
  (∀ y, ∃! i, D.gal (s i * y⁻¹) ∈ N) ∧ (∀ (z : Grp D k) (u : Fin m → N.comap D.gal), (∀ i, (u i).val = s i * z.val * (s i)⁻¹) → (τ z).val = Matrix.diagonal fun i => (ξ (u i) : ℂ)) ∧
  ∀ h (w : ℤ), HasType ξ h → (∀ x, Even (h x - w)) → Motivic τ
def St_quadratic : Prop := ∀ (D : Datum) (H : Subgroup GQ), IsOpen (H : Set GQ) → ∃ Q, IsImaginary D Q ∧ ¬H ≤ Q
def St_blocks : Prop := ∀ (D : Datum) (k : Fld) [NumberField k] (n m : ℕ) (ρ : Rep D k n) (τ : Rep D k m), ∃ ρ', IsSum ρ τ ρ' ∧ (Motivic ρ → Motivic τ → Motivic ρ') ∧ (∀ z, unitaryMatrixEigenvalues (ρ' z) = unitaryMatrixEigenvalues (ρ z) + unitaryMatrixEigenvalues (τ z)) ∧
  ∀ γ : Grp D k →ₜ* AbsGaloisGroupOf k, ∃ π : image (ρ'.prod γ) →ₜ* image (ρ.prod γ), Surjective π ∧ (∀ z, π (toImage _ z) = toImage _ z) ∧ ∀ u, (π u).val.2 = u.val.2
def St_types : Prop := ∀ D, All D → ∀ (k : Fld) [NumberField k] (n : ℕ) (ρ : Rep D k n) c (γ : Grp D k →ₜ* AbsGaloisGroupOf k), IsGal c γ → Motivic ρ →
  ∃ κ : D.Z → ℂˣ → Subgroup.connectedComponentOfOne (image (ρ.prod γ)), (∀ x t (z : Grp D k), z.val = x⁻¹ * D.ι t * x → (κ x t).val = toImage _ z) ∧
    (∀ u : image (ρ.prod γ), u ∈ Subgroup.connectedComponentOfOne _ ↔ u.val.2 = 1) ∧ (∀ x, κ x (-1) = κ 1 (-1)) ∧
    ∀ χ : Subgroup.connectedComponentOfOne (image (ρ.prod γ)) →ₜ* Circle, ∃ h : GQ → ℤ, (∀ x (t : ℂˣ), (χ (κ x t) : ℂ) = ((t : ℂ) / ‖(t : ℂ)‖) ^ h (D.gal x)) ∧ IsOdd D h ∧ (h = 0 → χ = 1)
def St_fixed : Prop := ∀ (D : Datum) (k : Fld) [NumberField k] (n m : ℕ) (ρ : Rep D k n) (τ : Rep D k m) ρ' L q c (γ : Grp D k →ₜ* AbsGaloisGroupOf k) (H : Subgroup GQ), In D k → IsField ρ L q → IsGal c γ → IsSum ρ τ ρ' →
  IsOpen (H : Set GQ) → (∀ g ∈ H, ∀ a ∈ L, g a = a) → (∀ z z' : Grp D k, D.gal z ∈ H → D.gal z' ∈ H → Commute (τ z) (τ z')) →
  ∀ (χ : Subgroup.connectedComponentOfOne (image (ρ'.prod γ)) →ₜ* Circle) (z : Grp D k) a a', D.gal z ∈ H → a'.val = (toImage _ z)⁻¹ * a.val * toImage _ z → χ a' = χ a
def St_torus : Prop := ∀ D, All D → ∀ (k : Fld) [NumberField k] (n : ℕ) (ρ : Rep D k n) L q c (γ : Grp D k →ₜ* AbsGaloisGroupOf k) Q, IsField ρ L q → IsGal c γ → Motivic ρ → IsImaginary D Q →
  ∃ (m : ℕ) (τ : Rep D k m), Motivic τ ∧ ∀ ρ', IsSum ρ τ ρ' → Motivic ρ' → ∀ P : Subgroup (image (ρ'.prod γ)), (∀ u z, γ z = u.val.2 → (u ∈ P ↔ D.gal z ∈ Q)) →
    ∃ (ε : P) (η : P →ₜ* Circle), Torus P ε.val ∧ (η ε : ℂ) = -1
def ExistsCompactGroupOverGalois : Prop := ∃ (G : Cpt) (γ : G →ₜ* GQ), Over γ ∧ Types G ∧ Hilbert G ∧ ∀ (D : Datum) Q, IsImaginary D Q → ∃ (η : pre γ Q →ₜ* Circle) (i : Circle →ₜ* pre γ Q), ∀ z, η (i z) = z
def St_tate : Prop := ∀ (D : Datum) (k : Fld) [NumberField k] (L : IntermediateField k Qb) [FiniteDimensional k L] c (γ : Grp D k →ₜ* AbsGaloisGroupOf k) (r : AbsGaloisGroupOf k →* Gal(L/k)), IsGal c γ → Surjective r →
  (∀ g (a : L), g (c a) = c (r g a)) → ∃ (Q : Subgroup GQ) (Γ₁ : Cpt) (ι : Γ₁ →ₜ* AbsGaloisGroupOf k), IsImaginary D Q ∧ Injective ι ∧ IsOpen (Set.range ι) ∧ Hilbert Γ₁ ∧ Surjective (r ∘ ι) ∧ ∀ z, γ z ∈ Set.range ι ↔ D.gal z ∈ Q
def St_plus : Prop := ForAd fun k _ n ℓ _ σ R => ∀ (m : ℕ) (T : AdicGaloisHom k ℓ m), IsGeometric R → IsGeometric T → ∃ R' : AdicGaloisHom k ℓ (n + m), IsGeometric R' ∧ (∀ g, (R' g).val = sum (R g).val (T g).val) ∧
  ∀ g, phases σ R' g = phases σ R g + phases σ T g
def St_down : Prop := SatoTateMaximalCompact.Geometric → ForAd fun k _ n ℓ _ σ R => ∀ (m : ℕ) (T : AdicGaloisHom k ℓ m) (R' : AdicGaloisHom k ℓ (n + m)) (K : Subgroup (GL (Fin n) ℂ)) (K' : Subgroup (GL (Fin (n + m)) ℂ)) (G : Subgroup (K × AbsGaloisGroupOf k)) (G' : Subgroup (K' × AbsGaloisGroupOf k)), IsGeometric R → IsGeometric R' →
  (∀ g, (R' g).val = sum (R g).val (T g).val) → IsMaximalCompact (algebraicGroup σ.toRingHom R) K → IsMaximalCompact (algebraicGroup σ.toRingHom R') K' → IsBig σ R G → IsBig σ R' G' →
  ∃ j : G' →ₜ* K, Surjective j ∧ (∀ u, (j u, u.val.2) ∈ G) ∧ ∀ u, Fits σ R' u.val.2 u.val.1 → Fits σ R u.val.2 (j u)

end MainClauses.ArithmeticGeometry.Name
