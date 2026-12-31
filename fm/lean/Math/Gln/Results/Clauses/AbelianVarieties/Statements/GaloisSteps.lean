import Gln.Results.Clauses.AbelianVarieties.Statements.Hypotheses
import Gln.Results.Clauses.IntegralRepresentations.IntermediateStatements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory AlgebraicGeometry MonObj NumberField Filter Matrix Polynomial
open scoped ComplexConjugate Classical

section
variable {G k k' : Type} [Field k] [Field k'] {n m : ℕ}
def along (f : k →+* k') (r : G → GL (Fin n) k) : G → GL (Fin n) k' := fun g => Matrix.GeneralLinearGroup.map f (r g)
def Embeds (t : G → GL (Fin m) k) (r : G → GL (Fin n) k) : Prop :=
  ∃ j : (Fin m → k) →ₗ[k] (Fin n → k), Function.Injective j ∧ ∀ g x, j ((t g).val *ᵥ x) = (r g).val *ᵥ j x
def Equivalent (t : G → GL (Fin m) k) (r : G → GL (Fin n) k) : Prop :=
  ∃ j : (Fin m → k) ≃ₗ[k] (Fin n → k), ∀ g x, j ((t g).val *ᵥ x) = (r g).val *ᵥ j x
def IsBlockSum {I : Type} {d : I → ℕ} (r : G → GL (Fin n) k) (s : ∀ i, G → GL (Fin (d i)) k) : Prop :=
  ∃ j : (Fin n → k) ≃ₗ[k] ∀ i, Fin (d i) → k, ∀ g x i, j ((r g).val *ᵥ x) i = (s i g).val *ᵥ j x i
def toRep [Group G] (r : G →* GL (Fin n) k) : Representation k G (Fin n → k) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) k ≃ₐ[k] _).toRingEquiv.toRingHom.toMonoidHom.comp ((Units.coeHom _).comp r)
end

def St_extend_semisimple : Prop := ∀ (G k k' : Type) [Group G] [Field k] [CharZero k] [Field k'] (f : k →+* k') (n : ℕ) (r : G →* GL (Fin n) k),
  (Semisimple r ↔ Semisimple (along f r)) ∧ (Semisimple r ↔ (toRep r).IsSemisimpleRepresentation)
def St_commutant_extend : Prop := ∀ (G k k' : Type) [Field k] [Field k'] (f : k →+* k') (n m : ℕ) (r : G → GL (Fin n) k) (s : G → GL (Fin m) k)
  (u : Matrix (Fin m) (Fin n) k'), (∀ g, u * (along f r g).val = (along f s g).val * u) →
  u ∈ Submodule.span k' {w | ∃ M : Matrix (Fin m) (Fin n) k, (∀ g, M * (r g).val = (s g).val * M) ∧ w = M.map f}
def St_embeds : Prop := ∀ (G k k' : Type) [Field k] [Field k'] (f : k →+* k') (m n p : ℕ) (t : G → GL (Fin m) k) (r : G → GL (Fin n) k) (s : G → GL (Fin p) k),
  Embeds t r → Embeds (along f t) (along f r) ∧ (Embeds r s → Embeds t s)
def St_block_sum : Prop := ∀ (G k I : Type) [Group G] [TopologicalSpace G] [Field k] [TopologicalSpace k] [IsTopologicalRing k] [Fintype I] (d : I → ℕ),
  (∀ s : ∀ i, G →ₜ* GL (Fin (d i)) k, ∃ r : G →ₜ* GL (Fin (∑ i, d i)) k, IsBlockSum r fun i => s i) ∧
  ∀ (n : ℕ) (r : G → GL (Fin n) k) (s : ∀ i, G → GL (Fin (d i)) k), IsBlockSum r s → n = ∑ i, d i ∧ ((∀ i, Semisimple (s i)) → Semisimple r) ∧
    (∀ i, Embeds (s i) r) ∧ ∀ g, (r g).val.charpoly = ∏ i, (s i g).val.charpoly ∧ (r g).val.trace = ∑ i, (s i g).val.trace ∧ (r g = 1 ↔ ∀ i, s i g = 1)
def St_decompose : Prop := ∀ (G k : Type) [Group G] [TopologicalSpace G] [Field k] [TopologicalSpace k] [IsTopologicalRing k] (n : ℕ) (r : G →ₜ* GL (Fin n) k),
  Semisimple r → (∃ (a : ℕ) (d : Fin a → ℕ) (s : ∀ i, G →ₜ* GL (Fin (d i)) k), (∀ i, Irreducible (s i)) ∧ IsBlockSum r fun i => s i) ∧
    ∀ (m : ℕ) (t : G → GL (Fin m) k), Embeds t r → Semisimple t
def SemisimplificationExists : Prop := ∀ (G k : Type) [Group G] [TopologicalSpace G] [Field k] [TopologicalSpace k] [IsTopologicalRing k] (n : ℕ) (r : G →ₜ* GL (Fin n) k),
  ∃ r' : G →ₜ* GL (Fin n) k, Semisimple r' ∧ ∀ g, (r' g).val.charpoly = (r g).val.charpoly ∧ (r g = 1 → r' g = 1)
def St_schur : Prop := ∀ (G k : Type) [Field k] (m n : ℕ) (t : G → GL (Fin m) k) (r : G → GL (Fin n) k),
  (∀ (I : Type) [Fintype I] (d : I → ℕ) (s : ∀ i, G → GL (Fin (d i)) k), Irreducible t → Embeds t r → IsBlockSum r s → ∃ i, Embeds t (s i)) ∧
  (Irreducible t → Irreducible r → Embeds t r → Equivalent t r) ∧
  (Equivalent t r → m = n ∧ Equivalent r t ∧ (Irreducible t → Irreducible r) ∧
    ∀ g, (t g).val.charpoly = (r g).val.charpoly ∧ (t g).val.trace = (r g).val.trace ∧ (t g = 1 → r g = 1))
def St_power_sums : Prop := ∀ (E : Type) [Field E] [CharZero E] (n : ℕ) (b : ℕ → E), ∃ Q : E[X], ∀ (k : Type) [Field k] (ψ : E →+* k)
  (M : Matrix (Fin n) (Fin n) k), (∀ j, (M ^ j).trace = ψ (b j)) → M.charpoly = Q.map ψ
def St_section : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (κ : PadicAlgCl ℓ →+* ℂ) (E : Subfield ℂ), NumberField E → ∃ ψ : E →+* PadicAlgCl ℓ, κ.comp ψ = E.subtype
def St_cm : Prop := ∀ (E : Subfield ℂ) [NumberField E],
  E ≤ Subfield.closure {z : ℂ | IsIntegral ℤ z ∧ ∃ q : ℕ, ∀ z' ∈ (minpoly ℚ z).aroots ℂ, ‖z'‖ = √(q : ℝ)} → IsTotallyReal E ∨ IsCMField E

def part {E k : Type} [Field E] [Algebra ℚ E] [Field k] [CharZero k] {N : ℕ} (z : E →ₐ[ℚ] Matrix (Fin N) (Fin N) ℚ) (ψ : E →+* k) : Submodule k (Fin N → k) :=
  ⨅ a : E, Module.End.eigenspace (Matrix.toLin' ((z a).map (Rat.castHom k))) (ψ a)
def St_eigenspaces : Prop := ∀ (E k : Type) [Field E] [NumberField E] [Field k] [CharZero k] [IsAlgClosed k] (N : ℕ) (z : E →ₐ[ℚ] Matrix (Fin N) (Fin N) ℚ),
  (∀ ψ : E →+* k, Module.finrank k (part z ψ) * Module.finrank ℚ E = N) ∧
  ∃ π : (E →+* k) → Matrix (Fin N) (Fin N) k, ∑ ψ, π ψ = 1 ∧ (∀ ψ φ, π ψ * π φ = if ψ = φ then π ψ else 0) ∧ (∀ a, (z a).map (Rat.castHom k) = ∑ ψ : E →+* k, ψ a • π ψ) ∧
    ∀ ψ, π ψ ∈ Submodule.span k (Set.range fun a => (z a).map (Rat.castHom k)) ∧ ∀ y, y ∈ part z ψ ↔ π ψ *ᵥ y = y
structure CentralDivision {E : Type} [Field E] [Algebra ℚ E] {N : ℕ} (D : Subalgebra ℚ (Matrix (Fin N) (Fin N) ℚ)) (z : E →ₐ[ℚ] Matrix (Fin N) (Fin N) ℚ) (d : ℕ) : Prop where
  pos : 0 < N
  inv : ∀ x ∈ D, x ≠ 0 → ∃ y ∈ D, x * y = 1
  centre (x) : x ∈ Set.range z ↔ x ∈ D ∧ ∀ y ∈ D, x * y = y * x
  dim : Module.finrank ℚ D = d ^ 2 * Module.finrank ℚ E
def St_tensor_simple : Prop := ∀ (E k D : Type) [Field E] [Field k] [Algebra E k] [DivisionRing D] [Algebra E D] [Algebra.IsCentral E D], IsSimpleRing (TensorProduct E k D)
def St_square : Prop := ∀ (E : Type) [Field E] [NumberField E] (N : ℕ) (D : Subalgebra ℚ (Matrix (Fin N) (Fin N) ℚ)) (z : E →ₐ[ℚ] Matrix (Fin N) (Fin N) ℚ), 0 < N →
  (∀ x ∈ D, x ≠ 0 → ∃ y ∈ D, x * y = 1) → (∀ x, x ∈ Set.range z ↔ x ∈ D ∧ ∀ y ∈ D, x * y = y * x) → ∃ d, CentralDivision D z d ∧ d ^ 2 * Module.finrank ℚ E ∣ N
def St_matrix_units : Prop := ∀ (E k : Type) [Field E] [NumberField E] [Field k] [CharZero k] [IsAlgClosed k] (N d : ℕ) (D : Subalgebra ℚ (Matrix (Fin N) (Fin N) ℚ))
  (z : E →ₐ[ℚ] Matrix (Fin N) (Fin N) ℚ) (ψ : E →+* k), CentralDivision D z d → 0 < d ∧ ∃ u : Fin d → Fin d → Matrix (Fin N) (Fin N) k,
    (∀ a b c e, u a b * u c e = if b = c then u a e else 0) ∧ (∀ a b, u a b ∈ Submodule.span k {w | ∃ x ∈ D, w = x.map (Rat.castHom k)}) ∧
    (∀ y, y ∈ part z ψ ↔ (∑ a, u a a) *ᵥ y = y) ∧
    ∀ x ∈ D, (∑ a, u a a) * x.map (Rat.castHom k) ∈ Submodule.span k (Set.range fun p : Fin d × Fin d => u p.1 p.2) ∧
      (∑ a, u a a) * x.map (Rat.castHom k) = x.map (Rat.castHom k) * ∑ a, u a a
def St_isotypic : Prop := ∀ (G E k : Type) [Group G] [Field E] [NumberField E] [Field k] [CharZero k] [IsAlgClosed k] (N d : ℕ)
  (D : Subalgebra ℚ (Matrix (Fin N) (Fin N) ℚ)) (z : E →ₐ[ℚ] Matrix (Fin N) (Fin N) ℚ) (ψ : E →+* k) (ρ : G →* GL (Fin N) k), CentralDivision D z d → Semisimple ρ →
  (∀ u, (∀ g, u * (ρ g).val = (ρ g).val * u) ↔ u ∈ Submodule.span k {w | ∃ x ∈ D, w = x.map (Rat.castHom k)}) →
  ∃ (n : ℕ) (t : G →* GL (Fin n) k) (j : (Fin d → Fin n → k) →ₗ[k] (Fin N → k)), 0 < d ∧ Irreducible t ∧ Function.Injective j ∧
    (∀ g x, j (fun a => (t g).val *ᵥ x a) = (ρ g).val *ᵥ j x) ∧ LinearMap.range j = part z ψ ∧ n * d * Module.finrank ℚ E = N

section
variable {K : Type} [Field K] [NumberField K]
def PureOne {M : Type} [Field M] (P : Place K → M[X]) : Prop :=
  ∀ᶠ v in cofinite, (P v).Monic ∧ ∀ c : M →+* ℂ, ∀ z ∈ ((P v).map c).roots, IsIntegral ℤ z ∧ ‖z‖ = √(ResidueFieldCard₂ v : ℝ)
structure SmallModel {ℓ N : ℕ} [Fact ℓ.Prime] (R : GaloisGroup K →ₜ* GL (Fin N) ℚ_[ℓ]) : Prop where
  semisimple : Semisimple R
  unramified : ∀ᶠ v : Place K in cofinite, ∀ σ, IsInertiaAt v σ → R σ = 1
  trace : ∃ C : ℝ, ∀ᶠ v : Place K in cofinite, ∀ σ, IsFrobeniusAt v σ → ∃ a : ℤ, (R σ).val.trace = a ∧ |(a : ℝ)| ≤ C * √(ResidueFieldCard₂ v : ℝ)
  infinite : ∀ᶠ v : Place K in cofinite, ∀ σ, IsFrobeniusAt v σ → ∀ z ∈ (R σ).val.charpoly.aroots (PadicAlgCl ℓ), ∀ j : ℕ, 0 < j → z ^ j ≠ 1
end

def St_pure : Prop := ∀ (K : Type) [Field K] [NumberField K] (α : System K) (M : Subfield ℂ) (P : Place K → M[X]), NumberField M →
  (∀ᶠ v in cofinite, (P v).map M.subtype = polynomial α 1 v) → (IsWeil α 1 ↔ PureOne P)
def St_trace_bound : Prop := ∀ (K M k : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Field k] [CharZero k] [IsAlgClosed k] (m : ℕ) (P : Place K → M[X]),
  PureOne P → ∃ C : ℝ, ∀ᶠ v in cofinite, (P v).natDegree ≤ m → (∃ a : ℤ, ∑ ψ : M →+* k, ((P v).map ψ).roots.sum = a ∧ |(a : ℝ)| ≤ C * √(ResidueFieldCard₂ v : ℝ)) ∧
    ∀ ψ : M →+* k, ∀ z ∈ ((P v).map ψ).roots, ∀ j : ℕ, 0 < j → z ^ j ≠ 1
def St_descend : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (ℓ n : ℕ) [Fact ℓ.Prime]
  (r : G →ₜ* GL (Fin n) (PadicAlgCl ℓ)), ∃ (e N : ℕ) (s : Fin (e + 1) → PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) (R : G →ₜ* GL (Fin N) ℚ_[ℓ]), s 0 = 1 ∧
    IsBlockSum (along (algebraMap _ (PadicAlgCl ℓ)) R) (d := fun _ => n) fun i => along (s i : PadicAlgCl ℓ →+* PadicAlgCl ℓ) r
def St_model : Prop := ∀ (K : Type) [Field K] [NumberField K] (ℓ m : ℕ) [Fact ℓ.Prime] (M : Type) [Field M] [NumberField M] (P : Place K → M[X]), PureOne P →
  (∀ ψ : M →+* PadicAlgCl ℓ, ∃ r : Rep K ℓ m, ∀ᶠ v in cofinite, HasPolynomial r v ((P v).map ψ)) →
  ∃ (N : ℕ) (R : GaloisGroup K →ₜ* GL (Fin N) ℚ_[ℓ]), SmallModel R ∧ ∀ ψ : M →+* PadicAlgCl ℓ, ∃ r : Rep K ℓ m, Semisimple r ∧
    (∀ᶠ v in cofinite, HasPolynomial r v ((P v).map ψ)) ∧ Embeds r (along (algebraMap _ (PadicAlgCl ℓ)) R)
def St_hypothesis : Prop := ∀ (K : Type) [Field K] [NumberField K] (ℓ N : ℕ) [Fact ℓ.Prime] (R : GaloisGroup K →ₜ* GL (Fin N) ℚ_[ℓ]), SmallModel R →
  IsAlmostUnramifiedGaloisRep (toRep R.toMonoidHom) ∧ HasSmallIntegralTracesDensityOne (toRep R.toMonoidHom) (1 / 2)
def St_finite_part : Prop := ∀ (K : Type) [Field K] [NumberField K] (ℓ N : ℕ) [Fact ℓ.Prime] (R : GaloisGroup K →ₜ* GL (Fin N) ℚ_[ℓ]), SmallModel R →
  ∀ V₀ : Subrepresentation (toRep R.toMonoidHom), (Set.range V₀.toRepresentation).Finite → V₀ = ⊥
def St_occurs : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (R : GaloisGroup K →ₜ* GL (Fin N) ℚ_[2]), SmallModel R →
  ∃ (A : AbelianVariety K) (T : Tate 2 A), Embeds R T.ρ
def St_generation : Prop := ∀ (K : Type) [Field K] [NumberField K] (α : System K) (m : ℕ), IsWeil α 1 → IsCompatible α m 1 →
  ∃ (r : ℕ) (P : Fin r → Pair K ℂ) (β : Fin r → System K), (∀ i, MatchesSystem (P i) (β i)) ∧ ∀ᶠ v in cofinite, α v = ∑ i, β i v
def St_sums : Prop := ∀ (K : Type) [Field K] [NumberField K] (r : ℕ) (β : Fin r → System K) (m : Fin r → ℕ), (∀ i, IsWeil (β i) 1 ∧ IsCompatible (β i) (m i) 1) →
  IsWeil (fun v => ∑ i, β i v) 1 ∧ IsCompatible (fun v => ∑ i, β i v) (∑ i, m i) 1

section
variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime]
def Tate.Induces {A B : AbelianVariety K} (S : Tate ℓ A) (T : Tate ℓ B) (φ : A.X ⟶ B.X) (M : Matrix (Fin T.N) (Fin S.N) ℚ_[ℓ]) : Prop :=
  ∀ x, T.p (.ofAdd (M *ᵥ x)) = S.p (.ofAdd x) ≫ φ
abbrev Tate.bar {A : AbelianVariety K} (T : Tate ℓ A) : GaloisGroup K → GL (Fin T.N) (PadicAlgCl ℓ) := along (algebraMap ℚ_[ℓ] _) T.ρ
abbrev Pair.lam (P : Pair K ℂ) (ψ : P.E →+* PadicAlgCl ℓ) : P.A.Centre → PadicAlgCl ℓ := fun e => ψ (P.toImageField e)

structure HomologyLattice (A : AbelianVariety K) where
  g : ℕ
  r : (A.X ⟶ A.X) → Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ
  dim : topologicalKrullDim A.X.left = g
  inj (φ ψ) : IsMonHom φ → IsMonHom ψ → r φ = r ψ → φ = ψ
  add (φ ψ) : IsMonHom φ → IsMonHom ψ → r (φ * ψ) = r φ + r ψ
  comp (φ ψ) : IsMonHom φ → IsMonHom ψ → r (φ ≫ ψ) = r ψ * r φ
  one : r (𝟙 A.X) = 1
  tate (ℓ : ℕ) [Fact ℓ.Prime] : Nonempty (Tate ℓ A) ∧ ∀ T : Tate ℓ A, Continuous T.ρ ∧ ∃ e : (Fin (2 * g) → ℚ_[ℓ]) ≃ₗ[ℚ_[ℓ]] (Fin T.N → ℚ_[ℓ]),
    ∀ φ, IsMonHom φ → ∀ x, T.p (.ofAdd (e ((r φ).map Int.cast *ᵥ x))) = T.p (.ofAdd (e x)) ≫ φ
def HomologyLattice.D {A : AbelianVariety K} (Λ : HomologyLattice A) : Subalgebra ℚ (Matrix (Fin (2 * Λ.g)) (Fin (2 * Λ.g)) ℚ) :=
  Algebra.adjoin ℚ {x | ∃ φ, IsMonHom φ ∧ x = (Λ.r φ).map Int.cast}
end

def St_coordinates : Prop := ∀ (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] (A : AbelianVariety K),
  (∀ T : Tate ℓ A, ∃ S : TateModule A (toRep T.ρ), ∀ a, S.point a = T.p (.ofAdd a)) ∧
  ∀ (V : Type) [AddCommGroup V] [Module ℚ_[ℓ] V] (ρ : Representation ℚ_[ℓ] (GaloisGroup K) V) (S : TateModule A ρ),
    ∃ (T : Tate ℓ A) (e : V ≃ₗ[ℚ_[ℓ]] (Fin T.N → ℚ_[ℓ])), (∀ a, S.point a = T.p (.ofAdd (e a))) ∧ ∀ σ a, e (ρ σ a) = (T.ρ σ).val *ᵥ e a
def St_induced : Prop := ∀ (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] (A B : AbelianVariety K) (S : Tate ℓ A) (T : Tate ℓ B) (φ : A.X ⟶ B.X),
  IsMonHom φ → (∃! M, S.Induces T φ M) ∧ (∀ M, S.Induces T φ M → ∀ σ, M * (S.ρ σ).val = (T.ρ σ).val * M) ∧
    ∀ (ψ : A.X ⟶ B.X) M M', S.Induces T φ M → S.Induces T ψ M' → S.Induces T (φ * ψ) (M + M')
def St_product : Prop := ∀ (K : Type) [Field K] (A B : AbelianVariety K), ∃ (C : AbelianVariety K) (i : A.X ⟶ C.X) (j : B.X ⟶ C.X) (p : C.X ⟶ A.X) (q : C.X ⟶ B.X),
  IsMonHom i ∧ IsMonHom j ∧ IsMonHom p ∧ IsMonHom q ∧ i ≫ p = 𝟙 _ ∧ j ≫ q = 𝟙 _ ∧ i ≫ q = 1 ∧ j ≫ p = 1 ∧ (p ≫ i) * (q ≫ j) = 𝟙 C.X
def St_lattice : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K), Nonempty (HomologyLattice A)
def St_end_free : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K) (Λ : HomologyLattice A), (∀ N, A.EndRank N ↔ N = Module.finrank ℚ Λ.D) ∧
  ∀ x, x ∈ Λ.D ↔ ∃ (m : ℕ) (φ : A.X ⟶ A.X), 0 < m ∧ IsMonHom φ ∧ m • x = (Λ.r φ).map Int.cast
def St_faltings : Prop := ∀ (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] (A : AbelianVariety K) (T : Tate ℓ A), Semisimple T.bar ∧
  ∀ u, (∀ σ, u * (T.bar σ).val = (T.bar σ).val * u) → u ∈ Submodule.span (PadicAlgCl ℓ) {w | ∃ φ M, IsMonHom φ ∧ T.Induces T φ M ∧ w = Matrix.map M (algebraMap ℚ_[ℓ] _)}
def St_hom_tate : Prop := ∀ (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] (A B : AbelianVariety K) (S : Tate ℓ A) (T : Tate ℓ B)
  (u : Matrix (Fin T.N) (Fin S.N) (PadicAlgCl ℓ)), (∀ σ, u * (S.bar σ).val = (T.bar σ).val * u) →
  u ∈ Submodule.span (PadicAlgCl ℓ) {w | ∃ φ M, IsMonHom φ ∧ S.Induces T φ M ∧ w = Matrix.map M (algebraMap ℚ_[ℓ] _)}
def St_division : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K) (Λ : HomologyLattice A), A.Simple → 0 < Λ.g ∧ ∀ x ∈ Λ.D, x ≠ 0 → ∃ y ∈ Λ.D, x * y = 1
def St_centre_field : Prop := ∀ (K : Type) [Field K] [NumberField K],
  (∀ (P : Pair K ℂ) (Λ : HomologyLattice P.A), NumberField P.E ∧ ∃ z : P.E →ₐ[ℚ] Matrix (Fin (2 * Λ.g)) (Fin (2 * Λ.g)) ℚ, (∀ e, z (P.toImageField e) = (Λ.r e.1).map Int.cast) ∧
    (∀ a, ∃ (m : ℕ) (e : P.A.Centre), 0 < m ∧ m • a = P.toImageField e) ∧ ∀ x, x ∈ Set.range z ↔ x ∈ Λ.D ∧ ∀ y ∈ Λ.D, x * y = y * x) ∧
  ∀ A : AbelianVariety K, A.Simple → ∃ P : Pair K ℂ, P.A = A
def St_index : Prop := ∀ (K : Type) [Field K] [NumberField K] (P : Pair K ℂ), NumberField P.E ∧ (∃! d, P.Index d) ∧
  ∀ d, P.Index d → ∃ g : ℕ, topologicalKrullDim P.A.X.left = g ∧ d ^ 2 * Module.finrank ℚ P.E ∣ 2 * g
def St_constituent : Prop := ∀ (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] (P : Pair K ℂ) (ψ : P.E →+* PadicAlgCl ℓ) (d : ℕ), P.Index d →
  ∃ (n : ℕ) (t : Rep K ℓ n), Constituent P.A (P.lam ψ) d t ∧ ∀ g : ℕ, topologicalKrullDim P.A.X.left = g → 2 * g = n * d * Module.finrank ℚ P.E
def St_constituent_unique : Prop := ∀ (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] (A : AbelianVariety K) (lam : A.Centre → PadicAlgCl ℓ)
  (n n' d : ℕ) (t : Rep K ℓ n) (t' : Rep K ℓ n'), Constituent A lam d t → (∀ d', Constituent A lam d' t' → d' = d ∧ Equivalent t t') ∧
    (Equivalent t t' → Constituent A lam d t') ∧ ∀ T : Tate ℓ A, Embeds t T.bar
def St_distinct : Prop := ∀ (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] (A : AbelianVariety K) (lam lam' : A.Centre → PadicAlgCl ℓ)
  (n n' d d' : ℕ) (t : Rep K ℓ n) (t' : Rep K ℓ n'), Constituent A lam d t → Constituent A lam' d' t' → Equivalent t t' → lam = lam'
def St_simple_factor : Prop := ∀ (K : Type) [Field K] [NumberField K] (ℓ n : ℕ) [Fact ℓ.Prime] (A : AbelianVariety K) (T : Tate ℓ A) (t : Rep K ℓ n),
  Irreducible t → Embeds t T.bar → ∃ (B : AbelianVariety K) (S : Tate ℓ B), B.Simple ∧ Embeds t S.bar
def St_simple_part : Prop := ∀ (K : Type) [Field K] [NumberField K] (ℓ n : ℕ) [Fact ℓ.Prime] (κ : PadicAlgCl ℓ →+* ℂ) (B : AbelianVariety K) (S : Tate ℓ B) (t : Rep K ℓ n),
  B.Simple → Irreducible t → Embeds t S.bar → ∃ (P : Pair K ℂ) (ψ : P.E →+* PadicAlgCl ℓ) (d : ℕ), κ.comp ψ = P.E.subtype ∧ Constituent P.A (P.lam ψ) d t
def St_power_traces : Prop := ∀ (K : Type) [Field K] [NumberField K] (P : Pair K ℂ), ∀ᶠ v : Place K in cofinite, ∃ (b : ℕ → P.E) (W : ℤ[X]),
  (∀ z : ℂ, aeval z W = 0 → ‖z‖ ^ 2 = ResidueFieldCard₂ v) ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : 𝓞 K) ∉ v.asIdeal → ∀ (ψ : P.E →+* PadicAlgCl ℓ) (n d : ℕ) (t : Rep K ℓ n),
    Constituent P.A (P.lam ψ) d t → (∀ σ, IsInertiaAt v σ → t σ = 1) ∧ ∀ σ, IsFrobeniusAt v σ →
      W.Monic ∧ (t σ).val.charpoly ∣ W.map (Int.castRingHom _) ∧ ∀ j, ((t σ).val ^ j).trace = ψ (b j)
def St_compatible : Prop := ∀ (K : Type) [Field K] [NumberField K] (P : Pair K ℂ), ∃ Q : Place K → P.E[X], ∀ᶠ v in cofinite, ∀ (ℓ : ℕ) [Fact ℓ.Prime],
  (ℓ : 𝓞 K) ∉ v.asIdeal → ∀ (ψ : P.E →+* PadicAlgCl ℓ) (n d : ℕ) (t : Rep K ℓ n), Constituent P.A (fun e => ψ (P.toImageField e)) d t → HasPolynomial t v ((Q v).map ψ)
def St_system : Prop := ∀ (K : Type) [Field K] [NumberField K] (P : Pair K ℂ), ∃ (α : System K) (n : ℕ), MatchesSystem P α ∧ IsWeil α 1 ∧ IsCompatible α n 1
def St_system_unique : Prop := ∀ (K : Type) [Field K] [NumberField K] (P : Pair K ℂ) (α β : System K), MatchesSystem P α → (MatchesSystem P β ↔ α =ᶠ[cofinite] β)
def St_transport_pair : Prop := ∀ (K : Type) [Field K] [NumberField K] (P : Pair K ℂ) (B : AbelianVariety K) (f : P.A.X ⟶ B.X),
  B.Simple → IsMonHom f → IsFinite f.left → Surjective f.left → ∃ P' : Pair K ℂ, P'.A = B ∧ P.Isogenous P'
def St_transport_constituent : Prop := ∀ (K : Type) [Field K] [NumberField K] (P P' : Pair K ℂ), P.Isogenous P' → P.E = P'.E ∧
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ψ : P.E →+* PadicAlgCl ℓ) (ψ' : P'.E →+* PadicAlgCl ℓ) (n d : ℕ) (t : Rep K ℓ n),
    (∀ (a : P.E) (a' : P'.E), (a : ℂ) = (a' : ℂ) → ψ a = ψ' a') → Constituent P.A (P.lam ψ) d t → Constituent P'.A (P'.lam ψ') d t
def St_transport : Prop := ∀ (K : Type) [Field K] [NumberField K] (P P' : Pair K ℂ) (α : System K), P.Isogenous P' → MatchesSystem P α → MatchesSystem P' α
def St_equivalence : Prop := ∀ (K : Type) [Field K] [NumberField K], Equivalence (Pair.Isogenous (K := K) (k := ℂ))
def St_isogeny : Prop := ∀ (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] (κ : PadicAlgCl ℓ →+* ℂ) (P P' : Pair K ℂ) (ψ : P.E →+* PadicAlgCl ℓ)
  (ψ' : P'.E →+* PadicAlgCl ℓ) (n n' d d' : ℕ) (t : Rep K ℓ n) (t' : Rep K ℓ n'), κ.comp ψ = P.E.subtype → κ.comp ψ' = P'.E.subtype →
  Constituent P.A (P.lam ψ) d t → Constituent P'.A (P'.lam ψ') d' t' → Equivalent t t' → P.Isogenous P'
def St_free : Prop := ∀ (K : Type) [Field K] [NumberField K] (r r' : ℕ) (P : Fin r → Pair K ℂ) (P' : Fin r' → Pair K ℂ) (β : Fin r → System K) (β' : Fin r' → System K),
  (∀ i, MatchesSystem (P i) (β i)) → (∀ i, MatchesSystem (P' i) (β' i)) → (∀ᶠ v in cofinite, ∑ i, β i v = ∑ i, β' i v) →
  ∃ e : Fin r ≃ Fin r', ∀ i, (P i).Isogenous (P' (e i))
def St_rank : Prop := ∀ (K : Type) [Field K] [NumberField K] (P : Pair K ℂ) (α : System K) (m d : ℕ), MatchesSystem P α → IsCompatible α m 1 → P.Index d →
  (∀ (ℓ : ℕ) [Fact ℓ.Prime] (ψ : P.E →+* PadicAlgCl ℓ) (n d' : ℕ) (t : Rep K ℓ n), Constituent P.A (fun e => ψ (P.toImageField e)) d' t → n = m ∧ d' = d) ∧
  d ∣ m ∧ ∃ g : ℕ, topologicalKrullDim P.A.X.left = g ∧ 2 * g = m * d * Module.finrank ℚ P.E
def St_traces : Prop := ∀ (K : Type) [Field K] [NumberField K] (P : Pair K ℂ) (α : System K), MatchesSystem P α →
  ∀ F : Subfield ℂ, (∀ᶠ v in cofinite, (√(ResidueFieldCard₂ v : ℝ) : ℂ) * (α v).sum ∈ F) ↔ P.E ≤ F
def St_centre : Prop := ∀ (K : Type) [Field K] [NumberField K] (P : Pair K ℂ), NumberField P.E ∧ (IsTotallyReal P.E ∨ IsCMField P.E)
def St_dual : Prop := ∀ (K : Type) [Field K] [NumberField K] (P : Pair K ℂ) (α α' : System K), MatchesSystem P α → MatchesSystem P.bar α' →
  ∀ᶠ v in cofinite, α' v = (α v).map (·⁻¹)

structure CoreOver (K : Type) [Field K] [NumberField K] : Prop where
  system (P : Pair K ℂ) : ∃ (α : System K) (n : ℕ), MatchesSystem P α ∧ IsWeil α 1 ∧ IsCompatible α n 1
  unique (P : Pair K ℂ) (α β) : MatchesSystem P α → (MatchesSystem P β ↔ α =ᶠ[cofinite] β)
  equivalence : Equivalence (Pair.Isogenous (K := K) (k := ℂ))
  isogenous (P P' : Pair K ℂ) (α) : P.Isogenous P' → MatchesSystem P α → MatchesSystem P' α
  sums (r : ℕ) (β : Fin r → System K) (m : Fin r → ℕ) : (∀ i, IsWeil (β i) 1 ∧ IsCompatible (β i) (m i) 1) →
    IsWeil (fun v => ∑ i, β i v) 1 ∧ IsCompatible (fun v => ∑ i, β i v) (∑ i, m i) 1
  generation (α : System K) (m : ℕ) : IsWeil α 1 → IsCompatible α m 1 →
    ∃ (r : ℕ) (P : Fin r → Pair K ℂ) (β : Fin r → System K), (∀ i, MatchesSystem (P i) (β i)) ∧ ∀ᶠ v in cofinite, α v = ∑ i, β i v
  free (r r' : ℕ) (P : Fin r → Pair K ℂ) (P' : Fin r' → Pair K ℂ) (β : Fin r → System K) (β' : Fin r' → System K) :
    (∀ i, MatchesSystem (P i) (β i)) → (∀ i, MatchesSystem (P' i) (β' i)) → (∀ᶠ v in cofinite, ∑ i, β i v = ∑ i, β' i v) →
    ∃ e : Fin r ≃ Fin r', ∀ i, (P i).Isogenous (P' (e i))
  index (P : Pair K ℂ) : ∃ d, P.Index d
  compatible (P : Pair K ℂ) : ∃ Q : Place K → P.E[X], ∀ᶠ v in cofinite, ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : 𝓞 K) ∉ v.asIdeal →
    ∀ (ψ : P.E →+* PadicAlgCl ℓ) (n d : ℕ) (t : Rep K ℓ n), Constituent P.A (fun e => ψ (P.toImageField e)) d t → HasPolynomial t v ((Q v).map ψ)
  rank (P : Pair K ℂ) (α) (m d : ℕ) : MatchesSystem P α → IsCompatible α m 1 → P.Index d →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ψ : P.E →+* PadicAlgCl ℓ) (n d' : ℕ) (t : Rep K ℓ n), Constituent P.A (fun e => ψ (P.toImageField e)) d' t → n = m ∧ d' = d
  dimension (P : Pair K ℂ) (α) (m d : ℕ) : MatchesSystem P α → IsCompatible α m 1 → P.Index d →
    d ∣ m ∧ ∃ g : ℕ, topologicalKrullDim P.A.X.left = g ∧ 2 * g = m * d * Module.finrank ℚ P.E
  traces (P : Pair K ℂ) (α) : MatchesSystem P α → ∀ F : Subfield ℂ, (∀ᶠ v in cofinite, (√(ResidueFieldCard₂ v : ℝ) : ℂ) * (α v).sum ∈ F) ↔ P.E ≤ F
  centre (P : Pair K ℂ) : NumberField P.E ∧ (IsTotallyReal P.E ∨ IsCMField P.E)
  dual (P : Pair K ℂ) (α α') : MatchesSystem P α → MatchesSystem P.bar α' → ∀ᶠ v in cofinite, α' v = (α v).map (·⁻¹)

def Core : Prop := ∀ (K : Type) [Field K] [NumberField K], CoreOver K

def CoreFromPremises : Prop := CitedAbelianVarietyFacts → Weil → ClassicalFacts → TheoremB 2 → FrobeniusDetermines → FrobeniusDense → Core

theorem core_of (h₁ : St_system) (h₂ : St_system_unique) (h₃ : St_equivalence) (h₄ : St_transport) (h₅ : St_sums) (h₆ : St_generation) (h₇ : St_free) (h₈ : St_index)
    (h₉ : St_compatible) (h₁₀ : St_rank) (h₁₁ : St_traces) (h₁₂ : St_centre) (h₁₃ : St_dual) : Core := fun K _ _ =>
  { system := h₁ K, unique := h₂ K, equivalence := h₃ K, isogenous := h₄ K, sums := h₅ K, generation := h₆ K, free := h₇ K,
    index := fun P => (h₈ K P).2.1.exists, compatible := h₉ K, rank := fun P α m d a b c => (h₁₀ K P α m d a b c).1,
    dimension := fun P α m d a b c => (h₁₀ K P α m d a b c).2, traces := h₁₁ K, centre := h₁₂ K, dual := h₁₃ K }

end MainClauses.AbelianCuspForms
