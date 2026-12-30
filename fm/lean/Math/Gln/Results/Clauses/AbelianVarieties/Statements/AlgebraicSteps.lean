import Gln.Results.Clauses.AbelianVarieties.Statements.InfinitePlaces

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj NumberField IsDedekindDomain Filter Matrix Polynomial
open scoped ComplexConjugate Classical

structure Coord (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) (M : Type) [Group M] where
  p : Multiplicative (Fin n → ℚ_[ℓ]) →* M
  ker (x) : p (.ofAdd x) = 1 ↔ ∀ i, ‖x i‖ ≤ 1
  range (y) : y ∈ Set.range p ↔ ∃ m : ℕ, y ^ ℓ ^ m = 1
def Coord.Induces {ℓ : ℕ} [Fact ℓ.Prime] {n n' : ℕ} {M M' : Type} [Group M] [Group M'] (S : Coord ℓ n M) (T : Coord ℓ n' M') (u : M → M')
    (F : Matrix (Fin n') (Fin n) ℚ_[ℓ]) : Prop := ∀ x, T.p (.ofAdd (F *ᵥ x)) = u (S.p (.ofAdd x))

def St_lift : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (n n' : ℕ) (M M' : Type) [Group M] [Group M'] (S : Coord ℓ n M) (T : Coord ℓ n' M') (u : M →* M'),
  (∃! F, S.Induces T u F) ∧ (∀ F, S.Induces T u F → ∀ i j, ‖F i j‖ ≤ 1) ∧ Nat.card {y : M // y ^ ℓ = 1} = ℓ ^ n
def St_coord_exists : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) (M : Type) [Group M], (∀ a b : M, a * b = b * a) →
  (∀ m : ℕ, Nat.card {y : M // y ^ ℓ ^ m = 1} = (ℓ ^ m) ^ n) → Nonempty (Coord ℓ n M)
def St_kernel_size : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) (M : Type) [Group M] (S : Coord ℓ n M) (F : Matrix (Fin n) (Fin n) ℚ_[ℓ]), (∀ i j, ‖F i j‖ ≤ 1) →
  ((Finite {y : M // ∃ x, S.p (.ofAdd x) = y ∧ ∀ i, ‖(F *ᵥ x) i‖ ≤ 1}) ↔ F.det ≠ 0) ∧
  (F.det ≠ 0 → ‖(Nat.card {y : M // ∃ x, S.p (.ofAdd x) = y ∧ ∀ i, ‖(F *ᵥ x) i‖ ≤ 1} : ℚ_[ℓ])‖ = ‖F.det‖)
def St_lattice_coord : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) (M : Type) [Group M] (e : Multiplicative (Fin n → ℚ) →* M),
  (∀ x, e (.ofAdd x) = 1 ↔ ∀ i, ∃ a : ℤ, x i = a) → (∀ y, y ∈ Set.range e ↔ ∃ m : ℕ, 0 < m ∧ y ^ m = 1) →
  ∃ S : Coord ℓ n M, ∀ (u : M → M) (r : Matrix (Fin n) (Fin n) ℤ), (∀ x, e (.ofAdd (r.map Int.cast *ᵥ x)) = u (e (.ofAdd x))) → S.Induces S u (r.map Int.cast)
def St_torus : Prop := ∀ (g : ℕ) (M : Type) [Group M] (b : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)) (e : Multiplicative (Fin g → ℂ) →* M), Function.Surjective e →
  (∀ v, e (.ofAdd v) = 1 ↔ v ∈ Submodule.span ℤ (Set.range b)) →
  ∃ (q : Multiplicative (Fin (2 * g) → ℚ) →* M) (J : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ), (∀ x, q (.ofAdd x) = 1 ↔ ∀ i, ∃ a : ℤ, x i = a) ∧
    (∀ y, y ∈ Set.range q ↔ ∃ m : ℕ, 0 < m ∧ y ^ m = 1) ∧ J * J = -1 ∧
    ∀ (u : M → M) (T : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ)), (∀ v, e (.ofAdd (T v)) = u (e (.ofAdd v))) → ∃ r : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ,
      (∀ x, q (.ofAdd (r.map Int.cast *ᵥ x)) = u (q (.ofAdd x))) ∧
      ((∀ v, T (Complex.I • v) = Complex.I • T v) → r.map (Int.cast : ℤ → ℝ) * J = J * r.map Int.cast) ∧
      ((∀ v, T (Complex.I • v) = -(Complex.I • T v)) → r.map (Int.cast : ℤ → ℝ) * J = -(J * r.map Int.cast))
def St_resultant : Prop := ∀ (N : ℕ) (H : ℤ[X] → ℚ), (∀ d : ℕ, ∃ Φ : MvPolynomial (Fin d) ℚ, Φ.IsHomogeneous N ∧
    ∀ c : Fin d → ℤ, H (∑ i, C (c i) * X ^ (i : ℕ)) = MvPolynomial.eval (fun i => (c i : ℚ)) Φ) → (∀ F G, H F ≠ 0 → H G ≠ 0 → H (F * G) = H F * H G) → H 1 = 1 →
  ∃ P : ℚ[X], P.Monic ∧ P.natDegree = N ∧ ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (F : ℤ[X]), (H F : Ω) = ((P.aroots Ω).map fun z => aeval z F).prod
def St_sizes : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (P Q : ℚ_[ℓ][X]), P.Monic → Q.Monic → P.natDegree = Q.natDegree →
  (∀ F : ℤ[X], ‖((P.aroots (PadicAlgCl ℓ)).map fun z => aeval z F).prod‖ = ‖((Q.aroots (PadicAlgCl ℓ)).map fun z => aeval z F).prod‖) → P = Q
def St_integral : Prop := ∀ (P : ℚ[X]) (H : ℤ[X] → ℤ), P.Monic →
  (∀ (p : ℕ) [Fact p.Prime] (F : ℤ[X]), (H F : PadicAlgCl p) = ((P.aroots (PadicAlgCl p)).map fun z => aeval z F).prod) → ∃ P₀ : ℤ[X], P₀.map (Int.castRingHom ℚ) = P
def St_det_aeval : Prop := ∀ (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (n : ℕ) (M : Matrix (Fin n) (Fin n) k) (F : ℤ[X]),
  algebraMap k Ω (aeval M F).det = ((M.charpoly.aroots Ω).map fun z => aeval z F).prod
def St_power_roots : Prop := ∀ (k : Type) [Field k] [CharZero k] (n j : ℕ) (M : Matrix (Fin n) (Fin n) k) (P : ℤ[X]), M.charpoly = P.map (Int.castRingHom k) →
  (∃ s : ℤ, (M ^ j).trace = s ∧ ((P.aroots ℂ).map (· ^ j)).sum = s) ∧
  ∀ P' : ℤ[X], (M ^ j).charpoly = P'.map (Int.castRingHom k) → ∀ z : ℂ, aeval z P = 0 → aeval (z ^ j) P' = 0
def St_power_bound : Prop := ∀ (w : Multiset ℂ) (r c : ℝ), 0 < r → (∀ j : ℕ, ‖(w.map (· ^ j)).sum‖ ≤ c * r ^ j) → ‖w.prod‖ = r ^ w.card → ∀ z ∈ w, ‖z‖ = r
def St_inequality : Prop := ∀ (p g c h₁ : ℕ) (h : ℕ → ℕ) (U : ℚ[X]), p.Prime → 0 < h₁ → U.Monic → U.natDegree = 2 * g →
  (∀ n, 0 < n → n ^ g * h₁ ≤ h n ∧ h n ≤ (n + c) ^ g * h₁ ∧ ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p → padicNorm ℓ ((h n : ℚ) ^ 2) = padicNorm ℓ ((h₁ : ℚ) ^ 2 * U.eval (n : ℚ))) → 0 ≤ U.nextCoeff
def St_lie_count : Prop := ∀ (R N : Type) [CommRing R] [IsLocalRing R] [Field N] [NumberField N] (𝔓 : Place N) (f : R →+* N) (g : ℕ) (D : Matrix (Fin g) (Fin g) R) (w : Fin g → N),
  (∀ x, 𝔓.valuation N (f x) ≤ 1 ∧ (𝔓.valuation N (f x) < 1 ↔ x ∈ IsLocalRing.maximalIdeal R)) → (D.map f).charpoly = ∏ i, (X - C (w i)) →
  (∀ i, 𝔓.valuation N (w i) < 1 ∨ 𝔓.valuation N (w i - 1) < 1) → D.map (IsLocalRing.residue R) * D.map (IsLocalRing.residue R) = D.map (IsLocalRing.residue R) →
  (D.map (IsLocalRing.residue R)).rank = Nat.card {i // 𝔓.valuation N (w i - 1) < 1}
def twisted {E : Type} [Field E] (Q : E[X]) (a b : E) : E := ∑ i ∈ Finset.range (Q.natDegree + 1), (-1) ^ i * Q.coeff (Q.natDegree - i) * a ^ i * b ^ (Q.natDegree - i)
def St_det_parts : Prop := ∀ (E k : Type) [Field E] [NumberField E] [Field k] [CharZero k] [IsAlgClosed k] (N d : ℕ) (z : E →ₐ[ℚ] Matrix (Fin N) (Fin N) ℚ)
  (u : Matrix (Fin N) (Fin N) k) (Q : E[X]) (a b : E), (∀ ψ : E →+* k, ∃ (n : ℕ) (s : Matrix (Fin n) (Fin n) k) (j : (Fin d → Fin n → k) →ₗ[k] (Fin N → k)),
    Function.Injective j ∧ LinearMap.range j = part z ψ ∧ (∀ x, j (fun i => s *ᵥ x i) = u *ᵥ j x) ∧ s.charpoly = Q.map ψ) →
  ((z a).map (Rat.castHom k) * u + (z b).map (Rat.castHom k)).det = ((Algebra.norm ℚ (twisted Q a b) : ℚ) : k) ^ d
def St_norm_valuation : Prop := ∀ (E N : Type) [Field E] [NumberField E] [Field N] [NumberField N] [IsGalois ℚ N] (𝔓 : Place N) (φ₀ : E →+* N) (Q : E[X]) (a : E), Q.Monic →
  (∀ (φ : E →+* N) (i : ℕ), 𝔓.valuation N (φ (Q.coeff i)) ≤ 1) → (∀ φ : E →+* N, φ ≠ φ₀ → 𝔓.valuation N (φ a) < 1) → 𝔓.valuation N (φ₀ a - 1) < 1 →
  𝔓.valuation N (φ₀ a - 1) < 𝔓.valuation N (φ₀ (Q.coeff 0)) → 𝔓.valuation N ((Algebra.norm ℚ (twisted Q a (1 - a)) : ℚ) : N) = 𝔓.valuation N (φ₀ (Q.coeff 0))

abbrev specAlongRingHom {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : Over (Spec (.of R)) := .mk (Spec.map (CommRingCat.ofHom f))
abbrev AbelianVariety.BarPt {K : Type} [Field K] (A : AbelianVariety K) := specAlong (algebraMap K (AlgebraicClosure K)) ⟶ A.X
abbrev AbelianVariety.Pt {K : Type} [Field K] (A : AbelianVariety K) := specAlong (algebraMap K K) ⟶ A.X
structure AbelianScheme (R : Type) [CommRing R] where
  X : Over (Spec (.of R))
  [grp : GrpObj X]
  [isProper : IsProper X.hom]
  [smooth : Smooth X.hom]
  [geomIntegral : GeometricallyIntegral X.hom]
attribute [instance] AbelianScheme.grp AbelianScheme.isProper AbelianScheme.smooth AbelianScheme.geomIntegral
structure IsBaseChange {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (X : Over (Spec (.of R))) [GrpObj X] (Y : Over (Spec (.of S))) [GrpObj Y] (pr : Y.left ⟶ X.left) : Prop where
  isPullback : IsPullback pr Y.hom X.hom (Spec.map (CommRingCat.ofHom f))
  mul (T : Over (Spec (.of S))) (x y : T ⟶ Y) (x' y' : Over.mk (T.hom ≫ Spec.map (CommRingCat.ofHom f)) ⟶ X) :
    x'.left = x.left ≫ pr → y'.left = y.left ≫ pr → (x' * y').left = (x * y).left ≫ pr
abbrev AbelianVariety.kerStr {K : Type} [Field K] {A B : AbelianVariety K} (φ : A.X ⟶ B.X) := pullback.snd φ.left (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ B.X).left
def AbelianVariety.deg {K : Type} [Field K] (A : AbelianVariety K) (φ : A.X ⟶ A.X) : ℕ :=
  if IsFinite (AbelianVariety.kerStr φ) then Scheme.Hom.finrank (AbelianVariety.kerStr φ) (IsLocalRing.closedPoint K) else 0
def IsSubgroupScheme {K : Type} [Field K] (A : AbelianVariety K) {G : Scheme.{0}} (κ : G ⟶ A.X.left) : Prop := IsClosedImmersion κ ∧ ∀ T : Over (Spec (.of K)),
  (∃ t, t ≫ κ = (1 : T ⟶ A.X).left) ∧ ∀ x y : T ⟶ A.X, (∃ t, t ≫ κ = x.left) → (∃ t, t ≫ κ = y.left) → ∃ t, t ≫ κ = (x * y⁻¹).left
def schemeRank {K : Type} [Field K] (A : AbelianVariety K) {G : Scheme.{0}} (κ : G ⟶ A.X.left) : ℕ := Scheme.Hom.finrank (κ ≫ A.X.hom) (IsLocalRing.closedPoint K)

def St_dimension : Prop := ∀ (K : Type) [Field K] (A : AbelianVariety K), ∃ g : ℕ, SmoothOfRelativeDimension g A.X.hom ∧ topologicalKrullDim A.X.left = g ∧
  ∀ g' : ℕ, SmoothOfRelativeDimension g' A.X.hom → g' = g
def St_base_change : Prop := (∀ (R L : Type) [CommRing R] [Field L] (f : R →+* L) (X : Over (Spec (.of R))) [GrpObj X] [IsProper X.hom] [GeometricallyIntegral X.hom],
    ∃ (B : AbelianVariety L) (pr : B.X.left ⟶ X.left), IsBaseChange f X B.X pr ∧ ∀ g, SmoothOfRelativeDimension g X.hom → SmoothOfRelativeDimension g B.X.hom) ∧
  ∀ (R S U : Type) [CommRing R] [CommRing S] [CommRing U] (f : R →+* S) (h : S →+* U) (X : Over (Spec (.of R))) [GrpObj X] (Y : Over (Spec (.of S))) [GrpObj Y]
    (Z : Over (Spec (.of U))) [GrpObj Z] (pr : Y.left ⟶ X.left) (pr' : Z.left ⟶ Y.left), IsBaseChange f X Y pr → IsBaseChange h Y Z pr' → IsBaseChange (h.comp f) X Z (pr' ≫ pr)
def St_base_hom : Prop := ∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (X X' : Over (Spec (.of R))) [GrpObj X] [GrpObj X'] (Y Y' : Over (Spec (.of S))) [GrpObj Y] [GrpObj Y']
  (pr : Y.left ⟶ X.left) (pr' : Y'.left ⟶ X'.left), IsBaseChange f X Y pr → IsBaseChange f X' Y' pr' →
  (∀ (U : Type) [CommRing U] (h : S →+* U), ∃ e : (specAlongRingHom h ⟶ Y) ≃* (specAlongRingHom (h.comp f) ⟶ X), ∀ y, (e y).left = y.left ≫ pr) ∧
  (∀ φ : X ⟶ X', ∃! φ' : Y ⟶ Y', φ'.left ≫ pr' = pr ≫ φ.left) ∧ ∀ (φ : X ⟶ X') (φ' : Y ⟶ Y'), φ'.left ≫ pr' = pr ≫ φ.left → (IsMonHom φ → IsMonHom φ') ∧
    (φ = 1 → φ' = 1) ∧ ∀ (ψ : X ⟶ X') (ψ' : Y ⟶ Y'), ψ'.left ≫ pr' = pr ≫ ψ.left → (φ' * ψ').left ≫ pr' = pr ≫ (φ * ψ).left
def St_conjugate : Prop := ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (A : AbelianVariety K) (A' : AbelianVariety L) (pr : A'.X.left ⟶ A.X.left),
  IsBaseChange (algebraMap K L) A.X A'.X pr → Epi pr ∧ ∃ s : (L ≃ₐ[K] L) → (A'.X.left ⟶ A'.X.left), (∀ σ t, t = s σ ↔ t ≫ pr = pr ∧ t ≫ A'.X.hom = A'.X.hom ≫ Spec.map (CommRingCat.ofHom (σ : L →+* L))) ∧
    ∀ (B : AbelianVariety K) (B' : AbelianVariety L) (qr : B'.X.left ⟶ B.X.left), IsBaseChange (algebraMap K L) B.X B'.X qr → ∀ (σ : L ≃ₐ[K] L) (t : B'.X.left ⟶ B'.X.left), t ≫ qr = qr →
      t ≫ B'.X.hom = B'.X.hom ≫ Spec.map (CommRingCat.ofHom (σ : L →+* L)) → ∀ φ : A'.X ⟶ B'.X, IsMonHom φ → ∃! φ' : A'.X ⟶ B'.X, IsMonHom φ' ∧ φ'.left ≫ t = s σ ≫ φ.left
def FixedBy {K L : Type} [Field K] [Field L] [Algebra K L] {A B : AbelianVariety K} {A' B' : AbelianVariety L} (pr : A'.X.left ⟶ A.X.left) (qr : B'.X.left ⟶ B.X.left)
    (φ : A'.X ⟶ B'.X) (σ : L ≃ₐ[K] L) : Prop :=
  ∀ s : A'.X.left ⟶ A'.X.left, s ≫ pr = pr → s ≫ A'.X.hom = A'.X.hom ≫ Spec.map (CommRingCat.ofHom (σ : L →+* L)) → s ≫ φ.left ≫ qr = φ.left ≫ qr
def MorphismStabiliserFiniteIndex : Prop := ∀ (K : Type) [Field K] [PerfectField K] (A B : AbelianVariety K) (A' B' : AbelianVariety (AlgebraicClosure K)) (pr : A'.X.left ⟶ A.X.left) (qr : B'.X.left ⟶ B.X.left),
  IsBaseChange (algebraMap K _) A.X A'.X pr → IsBaseChange (algebraMap K _) B.X B'.X qr → ∀ φ : A'.X ⟶ B'.X,
    ∃ H : Subgroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K), H.Normal ∧ H.FiniteIndex ∧ ∀ σ ∈ H, FixedBy pr qr φ σ
def St_descend_hom : Prop := ∀ (K : Type) [Field K] [PerfectField K] (A B : AbelianVariety K) (A' B' : AbelianVariety (AlgebraicClosure K)) (pr : A'.X.left ⟶ A.X.left) (qr : B'.X.left ⟶ B.X.left),
  IsBaseChange (algebraMap K _) A.X A'.X pr → IsBaseChange (algebraMap K _) B.X B'.X qr → ∀ φ' : A'.X ⟶ B'.X, IsMonHom φ' → (∀ σ, FixedBy pr qr φ' σ) →
    ∃ φ : A.X ⟶ B.X, IsMonHom φ ∧ φ'.left ≫ qr = pr ≫ φ.left
def St_count : Prop := ∀ (K Ω : Type) [Field K] [Field Ω] [IsAlgClosed Ω] (f : K →+* Ω) (A : AbelianVariety K) (g n : ℕ), SmoothOfRelativeDimension g A.X.hom → (n : K) ≠ 0 →
  Nat.card {y : specAlong f ⟶ A.X // y ^ n = 1} = n ^ (2 * g)
def St_galois : Prop := ∀ (K : Type) [Field K] [NumberField K] (ℓ n : ℕ) [Fact ℓ.Prime] (A : AbelianVariety K) (S : Coord ℓ n A.BarPt), ∃ ρ : GaloisGroup K →* GL (Fin n) ℚ_[ℓ], Continuous ρ ∧
  ∀ σ x, (S.p (.ofAdd ((ρ σ).val *ᵥ x))).left = Spec.map (CommRingCat.ofHom (σ : AlgebraicClosure K →+* AlgebraicClosure K)) ≫ (S.p (.ofAdd x)).left

def St_torsion_dense : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (A : AbelianVariety k) (ℓ : ℕ) (φ ψ : A.X ⟶ A.X), ℓ.Prime → (ℓ : k) ≠ 0 →
  (∀ y : A.Pt, (∃ m : ℕ, y ^ ℓ ^ m = 1) → y ≫ φ = y ≫ ψ) → φ = ψ
def St_torsion : Prop := ∀ (K : Type) [Field K] [CharZero K] (A B : AbelianVariety K) (ℓ : ℕ) (φ : A.X ⟶ B.X), ℓ.Prime → IsMonHom φ →
  (∀ y : A.BarPt, (∃ m : ℕ, y ^ ℓ ^ m = 1) → y ≫ φ = 1) → φ = 1
def St_kernel : Prop := ∀ (K : Type) [Field K] [CharZero K] (A B : AbelianVariety K) (φ : A.X ⟶ B.X), IsMonHom φ → ∃ (C : AbelianVariety K) (j : C.X ⟶ A.X),
  IsMonHom j ∧ IsClosedImmersion j.left ∧ j ≫ φ = 1 ∧ (j = 1 → IsFinite (AbelianVariety.kerStr φ)) ∧
    ∀ (D : AbelianVariety K) (e : D.X ⟶ A.X), IsMonHom e → e ≫ φ = 1 → ∃ e' : D.X ⟶ C.X, IsMonHom e' ∧ e' ≫ j = e
def St_image : Prop := ∀ (K : Type) [Field K] [CharZero K] (A B : AbelianVariety K) (φ : A.X ⟶ B.X), IsMonHom φ → ∃ (I : AbelianVariety K) (q : A.X ⟶ I.X) (i : I.X ⟶ B.X),
  IsMonHom q ∧ IsMonHom i ∧ Surjective q.left ∧ IsClosedImmersion i.left ∧ q ≫ i = φ
def St_finite_hom : Prop := ∀ (K : Type) [Field K] (A B : AbelianVariety K) (φ : A.X ⟶ B.X), IsMonHom φ → IsFinite (AbelianVariety.kerStr φ) → IsFinite φ.left
def St_injective_closed : Prop := ∀ (K : Type) [Field K] [CharZero K] (A B : AbelianVariety K) (φ : A.X ⟶ B.X), IsMonHom φ → (∀ y : A.BarPt, y ≫ φ = 1 → y = 1) → IsClosedImmersion φ.left
def St_graph : Prop := ∀ (K : Type) [Field K] [CharZero K] (A B C : AbelianVariety K) (φ : B.X ⟶ A.X) (β : B.X ⟶ C.X), IsMonHom φ → IsMonHom β → Surjective φ.left →
  (∀ ξ ξ' : A.X ⟶ C.X, φ ≫ ξ = φ ≫ ξ' → ξ = ξ') ∧ ((∀ y : B.BarPt, y ≫ φ = 1 → y ≫ β = 1) → ∃ ξ : A.X ⟶ C.X, IsMonHom ξ ∧ φ ≫ ξ = β)
def St_simple_isogeny : Prop := ∀ (K : Type) [Field K] [CharZero K] (A B : AbelianVariety K) (φ : A.X ⟶ B.X), A.Simple → B.Simple → IsMonHom φ → φ ≠ 1 → IsFinite φ.left ∧ Surjective φ.left
def St_quasi_inverse : Prop := ∀ (K : Type) [Field K] [CharZero K] (A B : AbelianVariety K) (φ : A.X ⟶ B.X), IsMonHom φ → IsFinite φ.left → Surjective φ.left →
  ∃ (ψ : B.X ⟶ A.X) (m : ℕ), IsMonHom ψ ∧ 0 < m ∧ φ ≫ ψ = 𝟙 A.X ^ m ∧ ψ ≫ φ = 𝟙 B.X ^ m
def St_retraction_closed : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (A B : AbelianVariety k) (j : B.X ⟶ A.X), IsMonHom j → IsClosedImmersion j.left →
  ∃ (π : A.X ⟶ B.X) (n : ℕ), IsMonHom π ∧ 0 < n ∧ j ≫ π = 𝟙 B.X ^ n
def St_retraction : Prop := ∀ (K : Type) [Field K] [CharZero K] (A B : AbelianVariety K) (j : B.X ⟶ A.X), IsMonHom j → IsClosedImmersion j.left →
  ∃ (π : A.X ⟶ B.X) (n : ℕ), IsMonHom π ∧ 0 < n ∧ j ≫ π = 𝟙 B.X ^ n
def St_dimension_lt : Prop := ∀ (K : Type) [Field K] (A B : AbelianVariety K) (j : B.X ⟶ A.X) (a b : ℕ), IsClosedImmersion j.left → ¬ IsIso j →
  topologicalKrullDim A.X.left = a → topologicalKrullDim B.X.left = b → b < a
def St_poincare : Prop := ∀ (K : Type) [Field K] [CharZero K] (A : AbelianVariety K), ∃ (r m : ℕ) (B : Fin r → AbelianVariety K) (i : ∀ a, (B a).X ⟶ A.X) (p : ∀ a, A.X ⟶ (B a).X), 0 < m ∧
  (∀ a, (B a).Simple ∧ IsMonHom (i a) ∧ IsMonHom (p a) ∧ i a ≫ p a = 𝟙 (B a).X ^ m) ∧ (∀ a b, a ≠ b → i a ≫ p b = 1) ∧ (List.ofFn fun a => p a ≫ i a).prod = 𝟙 A.X ^ m
theorem classicalFacts_of (h₁ : St_torsion) (h₂ : St_simple_isogeny) (h₃ : St_quasi_inverse) (h₄ : St_poincare) : ClassicalFacts := fun K _ _ =>
  ⟨h₁ K, h₂ K, h₃ K, h₄ K⟩

def valueAt {G : Scheme.{0}} (x : Spec (.of ℂ) ⟶ G) (U : G.Opens) (h : ⊤ ≤ x ⁻¹ᵁ U) (s : Γ(G, U)) : ℂ := (Scheme.ΓSpecIso (.of ℂ)).hom ((x.appLE U ⊤ h) s)
def Analytic {G : Scheme.{0}} {g : ℕ} (e : (Fin g → ℂ) → (Spec (.of ℂ) ⟶ G)) : Prop := ∀ (U : G.Opens) (s : Γ(G, U)), IsOpen {v | ⊤ ≤ e v ⁻¹ᵁ U} ∧
  ∃ F : (Fin g → ℂ) → ℂ, DifferentiableOn ℂ F {v | ⊤ ≤ e v ⁻¹ᵁ U} ∧ ∀ (v) (h : ⊤ ≤ e v ⁻¹ᵁ U), F v = valueAt (e v) U h s
def ComplexUniformisation : Prop := ∀ (A : AbelianVariety ℂ) (g : ℕ), SmoothOfRelativeDimension g A.X.hom →
  ∃ (b : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)) (e : Multiplicative (Fin g → ℂ) →* A.Pt), Function.Surjective e ∧
    (∀ v, e (.ofAdd v) = 1 ↔ v ∈ Submodule.span ℤ (Set.range b)) ∧ (Analytic fun v => (e (.ofAdd v)).left) ∧
    ∀ (e' : Multiplicative (Fin g → ℂ) →* A.Pt) (φ : A.X ⟶ A.X), Function.Surjective e' → (Analytic fun v => (e' (.ofAdd v)).left) → IsMonHom φ →
      ∃ T : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ), ∀ v, e (.ofAdd (T v)) = e' (.ofAdd v) ≫ φ
def St_conjugate_analytic : Prop := ∀ (K : Type) [Field K] (τ : K →+* ℂ) (A : AbelianVariety K) (B : AbelianVariety ℂ) (pr : B.X.left ⟶ A.X.left) (g : ℕ) (e : Multiplicative (Fin g → ℂ) →* B.Pt),
  (∀ x, conj (τ x) = τ x) → IsBaseChange τ A.X B.X pr → Function.Surjective e → (Analytic fun v => (e (.ofAdd v)).left) →
  ∃ e' : Multiplicative (Fin g → ℂ) →* B.Pt, Function.Surjective e' ∧ (Analytic fun v => (e' (.ofAdd v)).left) ∧
    ∀ v, (e' (.ofAdd v)).left ≫ pr = Spec.map (CommRingCat.ofHom (starRingEnd ℂ)) ≫ (e (.ofAdd (star v))).left ≫ pr
def St_torsion_points : Prop := ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [IsAlgClosed Ω] (κ : AlgebraicClosure K →+* Ω) (A : AbelianVariety K),
  ∃ em : A.BarPt →* (specAlong (κ.comp (algebraMap K _)) ⟶ A.X), Function.Injective em ∧ (∀ y, (em y).left = Spec.map (CommRingCat.ofHom κ) ≫ y.left) ∧
    ∀ z (n : ℕ), 0 < n → z ^ n = 1 → z ∈ Set.range em
def St_betti : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K) (κ : AlgebraicClosure K →+* ℂ),
  ∃ (g : ℕ) (q : Multiplicative (Fin (2 * g) → ℚ) →* A.BarPt) (r : (A.X ⟶ A.X) → Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ) (J : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ),
    topologicalKrullDim A.X.left = g ∧ (∀ x, q (.ofAdd x) = 1 ↔ ∀ i, ∃ a : ℤ, x i = a) ∧ (∀ y, y ∈ Set.range q ↔ ∃ m : ℕ, 0 < m ∧ y ^ m = 1) ∧ J * J = -1 ∧
    (∀ φ, IsMonHom φ → (∀ x, q (.ofAdd ((r φ).map Int.cast *ᵥ x)) = q (.ofAdd x) ≫ φ) ∧ (r φ).map (Int.cast : ℤ → ℝ) * J = J * (r φ).map Int.cast) ∧
    ∀ c : GaloisGroup K, (∀ x, κ (c x) = conj (κ x)) → ∃ C : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ, C.map (Int.cast : ℤ → ℝ) * J = -(J * C.map Int.cast) ∧
      ∀ x, (q (.ofAdd (C.map Int.cast *ᵥ x))).left = Spec.map (CommRingCat.ofHom (c : AlgebraicClosure K →+* AlgebraicClosure K)) ≫ (q (.ofAdd x)).left
def Homology : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K),
  ∃ (g : ℕ) (r : (A.X ⟶ A.X) → Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ), topologicalKrullDim A.X.left = g ∧
    ∀ (ℓ) [Fact ℓ.Prime], ∃ (ρ : Representation ℚ_[ℓ] (GaloisGroup K) (Fin (2 * g) → ℚ_[ℓ])) (S : TateModule A ρ),
      IsContinuous ρ ∧ ∀ φ, IsMonHom φ → S.Induces S φ ((r φ).map Int.cast).toLin'
def Faltings : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) (ρ : Representation ℚ_[ℓ] (GaloisGroup K) (Fin n → ℚ_[ℓ]))
  (S : TateModule A ρ), ρ.IsSemisimpleRepresentation ∧ ∀ u, (∀ σ, Commute (ρ σ) u) → u ∈ Submodule.span ℚ_[ℓ] {f | ∃ φ, IsMonHom φ ∧ S.Induces S φ f}
theorem published_of_homology_faltings (h₁ : Homology) (h₂ : Faltings) : CitedAbelianVarietyFacts := fun K _ _ A =>
  ⟨h₁ K A, fun S => (h₂ K A _ _ _ S).1, fun S => (h₂ K A _ _ _ S).2⟩

def St_rank_local : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (A : AbelianVariety k) (G : Scheme.{0}) (κ : G ⟶ A.X.left), IsSubgroupScheme A κ → IsFinite (κ ≫ A.X.hom) →
  ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : Algebra k R) (_ : Module.Finite k R) (y : specAlong (algebraMap k R) ⟶ A.X) (i : Spec (.of R) ⟶ G), i ≫ κ = y.left ∧
    IsOpenImmersion i ∧ IsSubgroupScheme A y.left ∧ schemeRank A y.left = Module.finrank k R ∧ schemeRank A κ = Nat.card {x : A.Pt // ∃ t, t ≫ κ = x.left} * Module.finrank k R
def St_infinitesimal : Prop := ∀ (k R : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] [CommRing R] [IsLocalRing R] [Algebra k R] [Module.Finite k R]
  (A : AbelianVariety k) (y : specAlong (algebraMap k R) ⟶ A.X), (∀ r : R →ₐ[k] k, Spec.map (CommRingCat.ofHom (r : R →+* k)) ≫ y.left = (1 : A.Pt).left) → ∃ m : ℕ, y ^ p ^ m = 1
def St_rank_dvd : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (A : AbelianVariety k) (g n : ℕ) (G : Scheme.{0}) (κ : G ⟶ A.X.left), SmoothOfRelativeDimension g A.X.hom →
  IsSubgroupScheme A κ → IsFinite (κ ≫ A.X.hom) → n ≠ 0 → κ ≫ (𝟙 A.X ^ n).left = κ ≫ (1 : A.X ⟶ A.X).left → schemeRank A κ ∣ n ^ (2 * g)
def St_rank_points : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] (A : AbelianVariety k) (G : Scheme.{0}) (κ : G ⟶ A.X.left), IsSubgroupScheme A κ →
  IsFinite (κ ≫ A.X.hom) → Finite {x : A.Pt // ∃ t, t ≫ κ = x.left} ∧ ∃ e : ℕ, schemeRank A κ = Nat.card {x : A.Pt // ∃ t, t ≫ κ = x.left} * p ^ e
def St_finite_subgroup : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (A : AbelianVariety k) (ℓ : ℕ) (G : Scheme.{0}) (κ : G ⟶ A.X.left), ℓ.Prime → (ℓ : k) ≠ 0 → IsSubgroupScheme A κ →
  Finite {x : A.Pt // (∃ t, t ≫ κ = x.left) ∧ ∃ m : ℕ, x ^ ℓ ^ m = 1} → IsFinite (κ ≫ A.X.hom)
def St_degree_size : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] (A : AbelianVariety k) (ℓ n : ℕ) [Fact ℓ.Prime] (S : Coord ℓ n A.Pt) (α : A.X ⟶ A.X)
  (F : Matrix (Fin n) (Fin n) ℚ_[ℓ]), ℓ ≠ p → IsMonHom α → S.Induces S (· ≫ α) F → ‖(A.deg α : ℚ_[ℓ])‖ = ‖F.det‖
def St_degree_form : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (A : AbelianVariety k) (g : ℕ), SmoothOfRelativeDimension g A.X.hom → A.deg (𝟙 A.X) = 1 ∧
  (∀ β ξ : A.X ⟶ A.X, IsMonHom β → IsMonHom ξ → A.deg β ≠ 0 → A.deg ξ ≠ 0 → A.deg (β ≫ ξ) = A.deg β * A.deg ξ) ∧
  ∀ (d : ℕ) (α : Fin d → (A.X ⟶ A.X)), (∀ i, IsMonHom (α i)) → ∃ Φ : MvPolynomial (Fin d) ℚ, Φ.IsHomogeneous (2 * g) ∧
    ∀ c : Fin d → ℤ, (A.deg (List.ofFn fun i => α i ^ c i).prod : ℚ) = MvPolynomial.eval (fun i => (c i : ℚ)) Φ
def IsCharpoly {k : Type} [Field k] (A : AbelianVariety k) (α : A.X ⟶ A.X) (P : ℤ[X]) : Prop := ∀ (ℓ n : ℕ) [Fact ℓ.Prime] (S : Coord ℓ n A.Pt) (F : Matrix (Fin n) (Fin n) ℚ_[ℓ]),
  (ℓ : k) ≠ 0 → S.Induces S (· ≫ α) F → F.charpoly = P.map (Int.castRingHom _) ∧ F.det = A.deg α
def St_charpoly : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] (A : AbelianVariety k) (g : ℕ) (α : A.X ⟶ A.X), SmoothOfRelativeDimension g A.X.hom →
  IsMonHom α → ∃ P : ℤ[X], P.Monic ∧ P.natDegree = 2 * g ∧ IsCharpoly A α P

def IsPowerMap {k : Type} [Field k] (A : AbelianVariety k) (π : A.X ⟶ A.X) (q : ℕ) : Prop := IsMonHom π ∧ ∀ (R : Type) [CommRing R] (f : k →+* R) (τ : R →+* R), (∀ x, τ x = x ^ q) →
  ∀ y : specAlong f ⟶ A.X, (y ≫ π).left = Spec.map (CommRingCat.ofHom τ) ≫ y.left
def St_frobenius_end : Prop := ∀ (k : Type) [Field k] [Finite k] (A : AbelianVariety k), ∃ π : ℕ → (A.X ⟶ A.X), π 0 = 𝟙 A.X ∧ (∀ r, π (r + 1) = π r ≫ π 1) ∧
  ∀ r, IsPowerMap A (π r) (Nat.card k ^ r) ∧ (∀ π', IsPowerMap A π' (Nat.card k ^ r) → π' = π r) ∧ ∀ φ : A.X ⟶ A.X, φ ≫ π r = π r ≫ φ
abbrev ringAt {K : Type} [Field K] [NumberField K] (v : Place K) : ValuationSubring K := (v.valuation K).valuationSubring
def St_good_model : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K) (g : ℕ), SmoothOfRelativeDimension g A.X.hom → ∀ᶠ v : Place K in cofinite,
  ∃ (𝒜 : AbelianScheme (ringAt v)) (pr : A.X.left ⟶ 𝒜.X.left), IsBaseChange (ringAt v).subtype 𝒜.X A.X pr ∧ SmoothOfRelativeDimension g 𝒜.X.hom ∧ IsCommMonObj 𝒜.X ∧
    ∀ φ : A.X ⟶ A.X, IsMonHom φ → ∃! Φ : 𝒜.X ⟶ 𝒜.X, IsMonHom Φ ∧ φ.left ≫ pr = pr ≫ Φ.left
def St_torsion_rigid : Prop := ∀ (R S U : Type) [CommRing R] [IsLocalRing R] [CommRing S] [IsDomain S] [CommRing U] [Nontrivial U] (f : R →+* S) (h : S →+* U) (𝒜 : AbelianScheme R) (n : ℕ),
  IsCommMonObj 𝒜.X → IsUnit (n : R) → ∀ x : specAlongRingHom f ⟶ 𝒜.X, x ^ n = 1 → Spec.map (CommRingCat.ofHom h) ≫ x.left = (1 : specAlongRingHom (h.comp f) ⟶ 𝒜.X).left → x = 1
def St_specialise : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K) (v : Place K) (𝒜 : AbelianScheme (ringAt v)) (pr : A.X.left ⟶ 𝒜.X.left)
  (k : Type) [Field k] [IsAlgClosed k] [Algebra (IsLocalRing.ResidueField (ringAt v)) k] [Algebra.IsAlgebraic (IsLocalRing.ResidueField (ringAt v)) k] (𝔓 : Ideal (𝓞 (AlgebraicClosure K))),
  IsBaseChange (ringAt v).subtype 𝒜.X A.X pr → IsCommMonObj 𝒜.X → 𝔓.IsPrime → 𝔓.LiesOver v.asIdeal →
  ∃ red : A.BarPt →* (specAlongRingHom ((algebraMap _ k).comp (IsLocalRing.residue (ringAt v))) ⟶ 𝒜.X),
    (∀ (φ : A.X ⟶ A.X) (Φ : 𝒜.X ⟶ 𝒜.X), φ.left ≫ pr = pr ≫ Φ.left → ∀ y, red (y ≫ φ) = red y ≫ Φ) ∧ (∀ (n : ℕ) y, (n : 𝓞 K) ∉ v.asIdeal → y ^ n = 1 → red y = 1 → y = 1) ∧
    ∀ (σ : GaloisGroup K) (q : ℕ) (τ : k →+* k), 0 < q → (∀ x : 𝓞 (AlgebraicClosure K), σ • x - x ^ q ∈ 𝔓) → (∀ x, τ x = x ^ q) → ∀ y y' : A.BarPt,
      y'.left = Spec.map (CommRingCat.ofHom (σ : AlgebraicClosure K →+* AlgebraicClosure K)) ≫ y.left → (red y').left = Spec.map (CommRingCat.ofHom τ) ≫ (red y).left
structure Reduction {K : Type} [Field K] [NumberField K] (A : AbelianVariety K) (v : Place K) (g : ℕ) where
  𝒜 : AbelianScheme (ringAt v)
  pr : A.X.left ⟶ 𝒜.X.left
  generic : IsBaseChange (ringAt v).subtype 𝒜.X A.X pr
  smooth : SmoothOfRelativeDimension g 𝒜.X.hom
  A₀ : AbelianVariety (IsLocalRing.ResidueField (ringAt v))
  pr₀ : A₀.X.left ⟶ 𝒜.X.left
  special : IsBaseChange (IsLocalRing.residue (ringAt v)) 𝒜.X A₀.X pr₀
  card : Nat.card (IsLocalRing.ResidueField (ringAt v)) = ResidueFieldCard₂ v
  cast_zero (ℓ : ℕ) : (ℓ : AlgebraicClosure (IsLocalRing.ResidueField (ringAt v))) = 0 ↔ (ℓ : 𝓞 K) ∈ v.asIdeal
  B : AbelianVariety (AlgebraicClosure (IsLocalRing.ResidueField (ringAt v)))
  pr₁ : B.X.left ⟶ A₀.X.left
  geometric : IsBaseChange (algebraMap _ _) A₀.X B.X pr₁
  smoothB : SmoothOfRelativeDimension g B.X.hom
  π₀ : A₀.X ⟶ A₀.X
  power : IsPowerMap A₀ π₀ (ResidueFieldCard₂ v)
  π : B.X ⟶ B.X
  lifts : IsMonHom π ∧ π.left ≫ pr₁ = pr₁ ≫ π₀.left
  ext : (A.X ⟶ A.X) → (𝒜.X ⟶ 𝒜.X)
  bar : (A.X ⟶ A.X) → (B.X ⟶ B.X)
  ext_spec (φ) : IsMonHom φ → IsMonHom (ext φ) ∧ φ.left ≫ pr = pr ≫ (ext φ).left
  bar_spec (φ) : IsMonHom φ → IsMonHom (bar φ) ∧ (bar φ).left ≫ pr₁ ≫ pr₀ = pr₁ ≫ pr₀ ≫ (ext φ).left ∧ bar φ ≫ π = π ≫ bar φ
  bar_ring (φ ψ) : IsMonHom φ → IsMonHom ψ → bar (φ * ψ) = bar φ * bar ψ ∧ bar (φ ≫ ψ) = bar φ ≫ bar ψ
  bar_one : bar (𝟙 A.X) = 𝟙 B.X
  tate (ℓ : ℕ) [Fact ℓ.Prime] (T : Tate ℓ A) (σ : GaloisGroup K) : (ℓ : 𝓞 K) ∉ v.asIdeal → (IsInertiaAt v σ → T.ρ σ = 1) ∧ (IsFrobeniusAt v σ →
    ∃ S : Coord ℓ T.N B.Pt, S.Induces S (· ≫ π) (T.ρ σ).val ∧ ∀ φ M, IsMonHom φ → T.Induces T φ M → S.Induces S (· ≫ bar φ) M)
def St_reduction : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K) (g : ℕ), SmoothOfRelativeDimension g A.X.hom → ∀ᶠ v : Place K in cofinite, Nonempty (Reduction A v g)
def St_weil_bound : Prop := ∀ (k : Type) [Field k] [Finite k] (A₀ : AbelianVariety k) (B : AbelianVariety (AlgebraicClosure k)) (pr : B.X.left ⟶ A₀.X.left) (π₀ : A₀.X ⟶ A₀.X) (π : B.X ⟶ B.X) (P : ℤ[X]),
  IsBaseChange (algebraMap _ _) A₀.X B.X pr → IsPowerMap A₀ π₀ (Nat.card k) → π.left ≫ pr = pr ≫ π₀.left → IsCharpoly B π P → ∀ z : ℂ, aeval z P = 0 → ‖z‖ ^ 2 = Nat.card k

structure LieData {R : Type} [CommRing R] (X : Over (Spec (.of R))) [GrpObj X] (Ω : Type) [AddCommGroup Ω] [Module R Ω] where
  i (S : Type) [CommRing S] [Algebra R S] : (Ω →ₗ[R] S) → (specAlongRingHom (algebraMap R (DualNumber S)) ⟶ X)
  inj (S : Type) [CommRing S] [Algebra R S] : Function.Injective (i S)
  range (S : Type) [CommRing S] [Algebra R S] (y) : y ∈ Set.range (i S) ↔
    Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R S S).toRingHom) ≫ y.left = (1 : specAlongRingHom (algebraMap R S) ⟶ X).left
  natural (S S' : Type) [CommRing S] [Algebra R S] [CommRing S'] [Algebra R S'] (h : DualNumber S →+* DualNumber S') (a : S →ₐ[R] S') (c : S') :
    (∀ z, (h z).fst = a z.fst ∧ (h z).snd = c * a z.snd) → ∀ l l', (∀ w, l' w = c * a (l w)) → (i S' l').left = Spec.map (CommRingCat.ofHom h) ≫ (i S l).left
def LieData.Induces {R : Type} [CommRing R] {X : Over (Spec (.of R))} [GrpObj X] {Ω : Type} [AddCommGroup Ω] [Module R Ω] (𝔇 : LieData X Ω) (Φ : X ⟶ X) (d : Ω →ₗ[R] Ω) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra R S] (l : Ω →ₗ[R] S), 𝔇.i S (l ∘ₗ d) = 𝔇.i S l ≫ Φ
def St_cotangent : Prop := ∀ (R : Type) [CommRing R] [IsLocalRing R] (X : Over (Spec (.of R))) [GrpObj X], ∃ (Ω : Type) (_ : AddCommGroup Ω) (_ : Module R Ω), Nonempty (LieData X Ω)
def St_lie_add : Prop := ∀ (R : Type) [CommRing R] (X : Over (Spec (.of R))) [GrpObj X] (Ω : Type) [AddCommGroup Ω] [Module R Ω] (𝔇 : LieData X Ω),
  (∀ (S : Type) [CommRing S] [Algebra R S] (l l' : Ω →ₗ[R] S), 𝔇.i S (l + l') = 𝔇.i S l * 𝔇.i S l') ∧ ∀ Φ : X ⟶ X, IsMonHom Φ → ∃! d, 𝔇.Induces Φ d
def St_lie_free : Prop := ∀ (R : Type) [CommRing R] [IsLocalRing R] (X : Over (Spec (.of R))) [GrpObj X] (g : ℕ), SmoothOfRelativeDimension g X.hom → Nonempty (LieData X (Fin g → R))
def St_lie_base : Prop := ∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (X : Over (Spec (.of R))) [GrpObj X] (Y : Over (Spec (.of S))) [GrpObj Y] (pr : Y.left ⟶ X.left) (g : ℕ)
  (𝔇 : LieData X (Fin g → R)), IsBaseChange f X Y pr → ∃ 𝔈 : LieData Y (Fin g → S), ∀ (Φ : X ⟶ X) (φ : Y ⟶ Y) (D : Matrix (Fin g) (Fin g) R),
    φ.left ≫ pr = pr ≫ Φ.left → 𝔇.Induces Φ (Matrix.toLin' D) → 𝔈.Induces φ (Matrix.toLin' (D.map f))
def St_lie_eigen : Prop := ∀ (K : Type) [Field K] [NumberField K] (P : Pair K ℂ) (τ : K →+* ℂ), ∃ m : ℕ, P.LieDim τ m ∧
  ∀ (N : Type) [Field N] [NumberField N] [IsGalois ℚ N] (j : N →+* ℂ) (τ₀ : K →+* N) (φ₀ : P.E →+* N), j.comp τ₀ = τ → j.comp φ₀ = P.E.subtype →
    ∀ (g : ℕ) (𝔇 : LieData P.A.X (Fin g → K)), ∃ w : Fin g → (P.E →+* N), Nat.card {i // w i = φ₀} = m ∧
      ∀ (e : P.A.Centre) (D : Matrix (Fin g) (Fin g) K), 𝔇.Induces e.1 (Matrix.toLin' D) → (D.map τ₀).charpoly = ∏ i, (X - C (w i (P.toImageField e)))
def St_degree_product : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] (B : AbelianVariety k) (g M : ℕ) (π a b c : B.X ⟶ B.X), SmoothOfRelativeDimension g B.X.hom →
  IsMonHom π → IsMonHom a → IsMonHom b → IsMonHom c → a * b = 𝟙 B.X → a ≫ b = c ^ p ^ M → a ≫ π = π ≫ a → g < M → B.deg π = p ^ g →
  ∃ u : B.X ⟶ B.X, IsMonHom u ∧ ((a ≫ π) * b) ≫ ((b ≫ π) * a) = π ≫ u ∧ ((b ≫ π) * a) ≫ ((a ≫ π) * b) = π ≫ u ∧ π ≫ u = u ≫ π ∧ Nat.Coprime p (B.deg u) ∧
    B.deg ((a ≫ π) * b) * B.deg ((b ≫ π) * a) = p ^ g * B.deg u
def St_height : Prop := ∀ (k R : Type) [Field k] [Finite k] (p : ℕ) [CommRing R] [IsLocalRing R] [Algebra (AlgebraicClosure k) R] [Module.Finite (AlgebraicClosure k) R]
  (A₀ : AbelianVariety k) (B : AbelianVariety (AlgebraicClosure k)) (pr : B.X.left ⟶ A₀.X.left) (π₀ : A₀.X ⟶ A₀.X) (π : B.X ⟶ B.X) (y : specAlong (algebraMap _ R) ⟶ B.X), p.Prime → Nat.card k = p →
  IsBaseChange (algebraMap _ _) A₀.X B.X pr → IsPowerMap A₀ π₀ p → π.left ≫ pr = pr ≫ π₀.left → IsClosedImmersion y.left → y ≫ π = 1 → ∀ x ∈ IsLocalRing.maximalIdeal R, x ^ p = 0
def St_cotangent_kernel : Prop := ∀ (k R : Type) [Field k] [IsAlgClosed k] [CommRing R] [IsLocalRing R] [Algebra k R] [Module.Finite k R] (B : AbelianVariety k) (g : ℕ) (𝔇 : LieData B.X (Fin g → k))
  (β : B.X ⟶ B.X) (D : Matrix (Fin g) (Fin g) k) (y : specAlong (algebraMap k R) ⟶ B.X), 𝔇.Induces β (Matrix.toLin' D) → IsClosedImmersion y.left → y ≫ β = 1 →
  (∀ r : R →ₐ[k] k, Spec.map (CommRingCat.ofHom (r : R →+* k)) ≫ y.left = (1 : B.Pt).left) → Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.CotangentSpace R) + D.rank ≤ g
def St_degree_bound : Prop := ∀ (k : Type) [Field k] [Finite k] (p g : ℕ) (A₀ : AbelianVariety k) (B : AbelianVariety (AlgebraicClosure k)) (pr : B.X.left ⟶ A₀.X.left) (π₀ : A₀.X ⟶ A₀.X)
  (π β β' u : B.X ⟶ B.X) (𝔇 : LieData B.X (Fin g → AlgebraicClosure k)) (D : Matrix (Fin g) (Fin g) (AlgebraicClosure k)), p.Prime → Nat.card k = p → IsBaseChange (algebraMap _ _) A₀.X B.X pr →
  IsPowerMap A₀ π₀ p → π.left ≫ pr = pr ≫ π₀.left → IsMonHom β → IsMonHom β' → IsMonHom u → β ≫ β' = π ≫ u → π ≫ u = u ≫ π → B.deg β ≠ 0 → Nat.Coprime p (B.deg u) →
  𝔇.Induces β (Matrix.toLin' D) → padicValNat p (B.deg β) + D.rank ≤ g
def St_slope : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K) (v : Place K) (g M : ℕ) (𝓡 : Reduction A v g) (a b c : A.X ⟶ A.X) (𝔇 : LieData 𝓡.𝒜.X (Fin g → ringAt v))
  (D : Matrix (Fin g) (Fin g) (ringAt v)), (ResidueFieldCard₂ v).Prime → IsMonHom a → IsMonHom b → IsMonHom c → a * b = 𝟙 A.X → a ≫ b = c ^ ResidueFieldCard₂ v ^ M → g < M → 𝔇.Induces (𝓡.ext a) (Matrix.toLin' D) →
  D.map (IsLocalRing.residue _) * D.map (IsLocalRing.residue _) = D.map (IsLocalRing.residue _) ∧ 𝓡.B.deg ((𝓡.bar a ≫ 𝓡.π) * 𝓡.bar b) ≠ 0 ∧
    padicValNat (ResidueFieldCard₂ v) (𝓡.B.deg ((𝓡.bar a ≫ 𝓡.π) * 𝓡.bar b)) = (D.map (IsLocalRing.residue _)).rank
def St_centre_idempotent : Prop := ∀ (K : Type) [Field K] [NumberField K] (P : Pair K ℂ) (N : Type) [Field N] [NumberField N] (φ₀ : P.E →+* N), ∀ᶠ 𝔓 : Place N in cofinite, (ResidueFieldCard₂ 𝔓).Prime →
  ∀ M : ℕ, ∃ (a b c : P.A.Centre), a.1 * b.1 = 𝟙 P.A.X ∧ a.1 ≫ b.1 = c.1 ^ ResidueFieldCard₂ 𝔓 ^ M ∧ 𝔓.valuation N (φ₀ (P.toImageField a) - 1) < 1 ∧
    𝔓.valuation N (φ₀ (P.toImageField a) - 1) ≤ 𝔓.valuation N (ResidueFieldCard₂ 𝔓 : N) ^ M ∧ ∀ φ : P.E →+* N, φ ≠ φ₀ → 𝔓.valuation N (φ (P.toImageField a)) < 1
def St_degree_norm : Prop := ∀ (K : Type) [Field K] [NumberField K] (P : Pair K ℂ) [NumberField P.E] (g : ℕ), ∀ᶠ v : Place K in cofinite, ∀ 𝓡 : Reduction P.A v g, ∃ Q : P.E[X], Q.Monic ∧
  (∀ i, IsIntegral ℤ (Q.coeff i)) ∧ Q.coeff 0 ≠ 0 ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : 𝓞 K) ∉ v.asIdeal → ∀ (ψ : P.E →+* PadicAlgCl ℓ) (n d : ℕ) (t : Rep K ℓ n) (σ : GaloisGroup K),
    Constituent P.A (P.lam ψ) d t → IsFrobeniusAt v σ → (t σ).val.charpoly = Q.map ψ ∧ ∀ a b : P.A.Centre,
      (𝓡.B.deg ((𝓡.bar a.1 ≫ 𝓡.π) * 𝓡.bar b.1) : ℚ) = Algebra.norm ℚ (twisted Q (P.toImageField a) (P.toImageField b)) ^ d

structure Tree : Prop where
  dimension : St_dimension
  fixer : MorphismStabiliserFiniteIndex
  count : St_count
  torsion_dense : St_torsion_dense
  kernel : St_kernel
  image : St_image
  injective_closed : St_injective_closed
  retraction_closed : St_retraction_closed
  dimension_lt : St_dimension_lt
  uniformisation : ComplexUniformisation
  rank_dvd : St_rank_dvd
  finite_subgroup : St_finite_subgroup
  degree_form : St_degree_form
  frobenius_end : St_frobenius_end
  good_model : St_good_model
  torsion_rigid : St_torsion_rigid
  weil_bound : St_weil_bound
def PremisesFromTree : Prop := Tree → Homology ∧ Weil ∧ ClassicalFacts ∧ RealStructure ∧ (CitedAbelianVarietyFacts → St_frobenius_exists → ShimuraTaniyamaFormula)

end MainClauses.AbelianCuspForms
