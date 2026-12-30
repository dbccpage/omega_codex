import Gln.Results.AllFields.TensorMotives.Statement

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal TensorProduct ReciprocityAllWeights.EtaleCohomologyOfVarieties
open CharactersWithLocalConditions (Qb)

namespace MainClauses.ArithmeticGeometry.Chow.Tensor

attribute [local instance] Place.prime

def St_span : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (d e : ℕ) (W X Y : Scheme.{0}) (f : X ⟶ Spec (.of Qb)) (g : Y ⟶ Spec (.of Qb)) (a : W ⟶ X) (b : W ⟶ Y), IsPullback a b f g →
  Proper.IsSmoothProper d f → Proper.IsSmoothProper e g → Function.Surjective (TensorProduct.lift ((cupTotal ℓ W).compl₁₂ (pullTotal ℓ a) (pullTotal ℓ b)))

def St_one : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (d e : ℕ) (X Y : Scheme.{0}) (f : X ⟶ Spec (.of Qb)) (g : Y ⟶ Spec (.of Qb)), IsPrime d f → IsPrime e g → ∀ (h : Hyper ℓ Qb) x y,
  integral h (d + e) (pullback.fst f g ≫ f) (adicCupProduct _ (mul_add 2 d e).symm (pull (pullback.fst f g) _ x) (pull (pullback.snd f g) _ y)) = integral h d f x * integral h e g y

variable {k : CharactersWithLocalConditions.Fld} (E : Type) [Field E]

abbrev Fam (X Y : Variety k) : Type := ∀ v : Place E, X.Coh v →ₗ[PadicAlgCl v.ℓ] Y.Coh v

variable {E}

def Alg {X Y : Variety k} (r : ℤ) (u : Fam E X Y) : Prop := Family.IsAlgebraic (X := X) (Y := Y) r u

def proj {X : Variety k} (p : Fam E X X) : Family E X X := p

abbrev mk (X : Variety k) (p : Fam E X X) (m : ℤ) (a : Alg 0 p) (b : ∀ v, p v ∘ₗ p v = p v) : Motive k E := ⟨X, proj p, m, a, b⟩

def hom {M N : Motive k E} (u : Fam E M.X N.X) (a : Alg (M.m - N.m) u) (b : ∀ v, N.π v ∘ₗ u v ∘ₗ M.π v = u v) : M.Hom N := ⟨u, a, b⟩

def gal (X : Variety k) (v : Place E) (g : Gal(Qb/k)) : X.Coh v →ₗ[PadicAlgCl v.ℓ] X.Coh v := (X.galois v.ℓ g).baseChange (PadicAlgCl v.ℓ)

def incl (X : Variety k) (v : Place E) (i : ℕ) : PadicAlgCl v.ℓ ⊗[ℚ_[v.ℓ]] Projector.Cohomology X.f v.ℓ i →ₗ[PadicAlgCl v.ℓ] X.Coh v := X.incl v i

def χ (v : Place E) (g : Gal(Qb/k)) : PadicAlgCl v.ℓ := (ReciprocityAllWeights.LocalGlobalCompatibility.kappa v.ℓ (g.restrictScalars ℚ))⁻¹

variable (k E)

structure Basic : Prop where
  alg (M : Motive k E) : Alg 0 M.π
  idem (M : Motive k E) (v) : M.π v ∘ₗ M.π v = M.π v
  alg_app {M N : Motive k E} (u : M.Hom N) : Alg (M.m - N.m) u.app
  comp_app {M N : Motive k E} (u : M.Hom N) (v) : N.π v ∘ₗ u.app v ∘ₗ M.π v = u.app v
  ext {M N : Motive k E} (u u' : M.Hom N) : (∀ v, u.app v = u'.app v) → u = u'
  hom_app {M N : Motive k E} (u : Fam E M.X N.X) (a b v) : (hom u a b).app v = u v
  mk_π (X : Variety k) (p : Fam E X X) (m a b v) : (mk X p m a b).π v = p v
  motive_π (X : Variety k) (v) : (X.motive E).π v = .id
  twist_π (M : Motive k E) (n v) : (M.twist n).π v = M.π v
  eq_motive (M : Motive k E) : M.m = 0 → (∀ v, M.π v = .id) → M = M.X.motive E
  ρ (M : Motive k E) (v g) : M.ρ v g = χ v g ^ M.m • gal M.X v g
  χ (v : Place E) : χ v (1 : Gal(Qb/k)) = 1 ∧ ∀ g g' : Gal(Qb/k), χ v g ≠ 0 ∧ χ v (g * g') = χ v g * χ v g'
  gal (X : Variety k) (v : Place E) : gal X v 1 = .id ∧ ∀ g g', gal X v (g * g') = gal X v g ∘ₗ gal X v g'

structure Ring : Prop where
  pull_id (X : Variety k) (v : Place E) : Variety.pull (𝟙 X) v = .id
  pull_comp {W X Y : Variety k} (a : W ⟶ Y) (b : Y ⟶ X) (v : Place E) : Variety.pull (a ≫ b) v = Variety.pull a v ∘ₗ Variety.pull b v
  pull_mul {X Y : Variety k} (a : Y ⟶ X) (v : Place E) (x y) : Variety.pull a v (X.mul v x y) = Y.mul v (Variety.pull a v x) (Variety.pull a v y)
  pull_one {X Y : Variety k} (a : Y ⟶ X) (v : Place E) : Variety.pull a v (X.one v) = Y.one v
  assoc (X : Variety k) (v : Place E) (x y z) : X.mul v (X.mul v x y) z = X.mul v x (X.mul v y z)
  one_mul (X : Variety k) (v : Place E) (x) : X.mul v (X.one v) x = x
  mul_one (X : Variety k) (v : Place E) (x) : X.mul v x (X.one v) = x
  comm (X : Variety k) (v : Place E) (i j : ℕ) : ∀ x ∈ X.degree v i, ∀ y ∈ X.degree v j, X.mul v x y = (-1) ^ (i * j) • X.mul v y x
  internal (X : Variety k) (v : Place E) : DirectSum.IsInternal (X.degree v)
  degree_nat (X : Variety k) (v : Place E) (i : ℕ) : X.degree v i = LinearMap.range (incl X v i)
  degree_bot (X : Variety k) (v : Place E) (n : ℤ) : n < 0 ∨ 2 * X.d < n → X.degree v n = ⊥
  one_mem (X : Variety k) (v : Place E) : X.one v ∈ X.degree v 0
  mul_mem (X : Variety k) (v : Place E) (i j : ℤ) : ∀ x ∈ X.degree v i, ∀ y ∈ X.degree v j, X.mul v x y ∈ X.degree v (i + j)
  integral_zero (X : Variety k) (v : Place E) (i : ℤ) : i ≠ 2 * X.d → ∀ x ∈ X.degree v i, X.integral v x = 0
  finite (X : Variety k) (v : Place E) : Module.Finite (PadicAlgCl v.ℓ) (X.Coh v)
  perfect (X : Variety k) (v : Place E) (x) : ((∀ y, X.integral v (X.mul v x y) = 0) → x = 0) ∧ ((∀ y, X.integral v (X.mul v y x) = 0) → x = 0)
  galois_mul (X : Variety k) (v : Place E) (g x y) : gal X v g (X.mul v x y) = X.mul v (gal X v g x) (gal X v g y)
  galois_one (X : Variety k) (v : Place E) (g) : gal X v g (X.one v) = X.one v
  galois_mem (X : Variety k) (v : Place E) (g n) : ∀ x ∈ X.degree v n, gal X v g x ∈ X.degree v n
  galois_comm {X Y : Variety k} {r} {u : Fam E X Y} : Alg r u → ∀ v g x, gal Y v g (u v x) = χ v g ^ r • u v (gal X v g x)
  pull {X Y : Variety k} (a : Y ⟶ X) : Alg 0 (Variety.pull a : Fam E X Y)
  zero (X Y : Variety k) (r) : Alg (E := E) (X := X) (Y := Y) r fun _ => 0
  add {X Y : Variety k} {r} {u u' : Fam E X Y} (a : E) : Alg r u → Alg r u' → Alg (X := X) (Y := Y) r fun v => v.j a • u v + u' v
  comp {X Y W : Variety k} {r s t} {u : Fam E X Y} {w : Fam E Y W} : Alg r u → Alg s w → t = r + s → Alg (X := X) (Y := W) t fun v => w v ∘ₗ u v
  graded {X Y : Variety k} {r} {u : Fam E X Y} : Alg r u → ∀ v n, ∀ x ∈ X.degree v n, u v x ∈ Y.degree v (n + 2 * r)
  transpose {X Y : Variety k} {r s} {u : Fam E X Y} : Alg r u → s + Y.d = r + X.d → ∃ u' : Fam E Y X, Alg s u' ∧
    ∀ v x y, X.integral v (X.mul v (u' v y) x) = Y.integral v (Y.mul v y (u v x)) ∧ X.integral v (X.mul v x (u' v y)) = Y.integral v (Y.mul v (u v x) y)

structure Products : Prop where
  exist (X Y : Variety k) : ∃ W : Variety k, Nonempty (W.Product X Y)
  kunneth {W X Y : Variety k} (Q : W.Product X Y) (v : Place E) : Function.Bijective (TensorProduct.lift (Q.cross v))
  fubini {W X Y : Variety k} (Q : W.Product X Y) (v : Place E) (x y) : W.integral v (Q.cross v x y) = X.integral v x * Y.integral v y
  tensor {W X Y W' X' Y' : Variety k} (Q : W.Product X Y) (Q' : W'.Product X' Y') {r s t} {u : Fam E X X'} {w : Fam E Y Y'} : Alg r u → Alg s w → t = r + s →
    ∃ z : Fam E W W', Alg t z ∧ ∀ v x y, z v (Q.cross v x y) = Q'.cross v (u v x) (w v y)

structure Examples : Prop where
  point : ∃ X : Variety k, IsIso X.f ∧ X.d = 0
  scalars (X : Variety k) : IsIso X.f → X.d = 0 → (∀ v : Place E, X.integral v (X.one v) = 1 ∧ ∀ x, x = X.integral v x • X.one v) ∧
    ∀ u : Fam E X X, Alg 0 u → ∃ a : E, ∀ v, u v = v.j a • .id
  union (X Y : Variety k) : X.d = Y.d → ∃ (W : _) (a : X ⟶ W) (b : Y ⟶ W), Variety.IsUnion a b
  parts {W X Y : Variety k} (a : X ⟶ W) (b : Y ⟶ W) : Variety.IsUnion a b → ∀ v : Place E, Function.Bijective ((Variety.pull a v).prod (Variety.pull b v)) ∧
    ∀ x, W.integral v x = X.integral v (Variety.pull a v x) + Y.integral v (Variety.pull b v x)
  line : ∃ s, (∃ p : Spec (.of k) ⟶ Space k 1, p ≫ Space.π k 1 = 𝟙 _) ∧ ∀ v : Place E, Module.finrank (PadicAlgCl v.ℓ) (Variety.Coh (k := k) ⟨Space k 1, Space.π k 1, 1, s⟩ v) = 2

open ProperChow (Chart) in
structure Charts : Prop where
  exist (X : ProperChow.Variety k) : Nonempty (Chart X)
  push_pull {X : ProperChow.Variety k} (C : Chart X) (v : Place E) : C.push v ∘ₗ C.pull v = .id
  galois {X : ProperChow.Variety k} (C : Chart X) (v : Place E) (g x) : C.pull v (X.ρ v g x) = gal C.Y v g (C.pull v x)
  adjoint {X : ProperChow.Variety k} (C : Chart X) (v : Place E) (x y) : C.Y.integral v (C.Y.mul v (C.pull v (C.push v x)) y) = C.Y.integral v (C.Y.mul v x (C.pull v (C.push v y)))
  up {X X' : ProperChow.Variety k} (C : Chart X) (C' : Chart X') {r} (z : ProperChow.Roof X X' r) : Alg (E := E) (X := C.Y) (Y := C'.Y) r fun v => C'.pull v ∘ₗ z.app v ∘ₗ C.push v
  down {X X' : ProperChow.Variety k} (C : Chart X) (C' : Chart X') {r} {u : Fam E C.Y C'.Y} : Alg r u →
    ∃ p : ProperChow.Roof X X' r →₀ E, ∀ v, C'.push v ∘ₗ u v ∘ₗ C.pull v = p.sum fun z a => v.j a • z.app v
  graph {X Y : ProperChow.Variety k} {a} (w : a ≫ X.f = Y.f) : ∃ z : ProperChow.Roof X Y 0, ∀ v : Place E, z.app v = ProperChow.Variety.pull v w
  pull_id (X : ProperChow.Variety k) (v : Place E) : ProperChow.Variety.pull (X := X) (Y := X) v (Category.id_comp X.f) = .id
  smooth (X Y : ProperChow.Variety k) : Proper.IsSmoothProper (X.d + Y.d) (pullback.fst X.f Y.f ≫ X.f)
  product {W X Y : ProperChow.Variety k} {a b} (wa : a ≫ X.f = W.f) (wb : b ≫ Y.f = W.f) : IsPullback a b X.f Y.f → W.d = X.d + Y.d →
    (∀ v : Place E, Function.Surjective (TensorProduct.lift ((W.mul v).compl₁₂ (ProperChow.Variety.pull v wa) (ProperChow.Variety.pull v wb)))) ∧
    ∀ (C : Chart X) (C' : Chart Y) (T : Variety k) (P : T.Product C.Y C'.Y), ∃ π w d m, ∀ (v : Place E) x y,
      Chart.pull (X := W) ⟨T, π, w, d, m⟩ v (W.mul v (ProperChow.Variety.pull v wa x) (ProperChow.Variety.pull v wb y)) = P.cross v (C.pull v x) (C'.pull v y)

structure TensorMotiveProperties : Prop where
  basic : Basic k E
  ring : Ring k E
  products : Products k E
  examples : Examples k E

variable {k E} [Category.{0} (Motive k E)] [Preadditive (Motive k E)] [Linear E (Motive k E)] [MonoidalCategory (Motive k E)]
  (φ : ∀ M N : Motive k E, (M ⟶ N) ≃ M.Hom N) (Q : ∀ M N : Motive k E, (M ⊗ N).X.Product M.X N.X)

structure Pinned : Prop where
  id (M v) : (φ M M (𝟙 M)).app v = M.π v
  comp {M N P} (u : M ⟶ N) (w : N ⟶ P) (v) : (φ M P (u ≫ w)).app v = (φ N P w).app v ∘ₗ (φ M N u).app v
  add {M N} (u u' : M ⟶ N) (a : E) (v) : (φ M N (a • u + u')).app v = v.j a • (φ M N u).app v + (φ M N u').app v
  complete : IsIdempotentComplete (Motive k E)
  unit : IsIso (𝟙_ (Motive k E)).X.f ∧ (𝟙_ (Motive k E)).X.d = 0 ∧ (𝟙_ (Motive k E)).m = 0 ∧ ∀ v, (𝟙_ (Motive k E)).π v = .id
  tensor {M N M' N'} (u : M ⟶ M') (w : N ⟶ N') : (M ⊗ N).m = M.m + N.m ∧
    ∀ v x y, (φ _ _ (u ⊗ₘ w)).app v ((Q M N).cross v x y) = (Q M' N').cross v ((φ _ _ u).app v x) ((φ _ _ w).app v y)
  associator (M N P v x y z) : (φ _ _ (α_ M N P).hom).app v ((Q _ _).cross v ((Q _ _).cross v x y) z) = (Q _ _).cross v (M.π v x) ((Q _ _).cross v (N.π v y) (P.π v z))
  left (M v x) : (φ _ _ (λ_ M).hom).app v ((Q _ _).cross v (Variety.one _ v) x) = M.π v x
  right (M v x) : (φ _ _ (ρ_ M).hom).app v ((Q _ _).cross v x (Variety.one _ v)) = M.π v x

def Symmetry : Prop := (∃ _ : MonoidalPreadditive (Motive k E), MonoidalLinear E (Motive k E)) ∧ ∃ _ : SymmetricCategory (Motive k E), ∀ (M N v) (i j : ℕ), ∀ x ∈ M.X.degree v i, ∀ y ∈ N.X.degree v j,
  (φ _ _ (β_ M N).hom).app v ((Q M N).cross v x y) = (-1) ^ (i * j) • (Q N M).cross v (N.π v y) (M.π v x)

def Duals : Prop := ∀ M : Motive k E, ∃ q a b, let N : Motive k E := ⟨M.X, q, -M.m - M.X.d, a, b⟩
    (∀ v x y, M.X.integral v (M.X.mul v (N.π v x) y) = M.X.integral v (M.X.mul v x (M.π v y))) ∧
    ∃ _ : ExactPairing M N, ∀ v x y, (φ _ _ (ε_ M N)).app v ((Q N M).cross v x y) = M.X.integral v (M.X.mul v x (M.π v y)) • Variety.one _ v

def Twists : Prop := ((∃ X : Variety k, IsIso X.f ∧ X.d = 0 ∧ 𝟙_ _ = X.motive E) ∧ (Nonempty (Place E) → Function.Bijective fun a : E => a • 𝟙 (𝟙_ (Motive k E)))) ∧
  ∀ (M : Motive k E) (n), ∃ e : M ⊗ (𝟙_ (Motive k E)).twist n ≅ M.twist n, ∀ v x, (φ _ _ e.hom).app v ((Q _ _).cross v x (Variety.one _ v)) = M.π v x

def Sums : Prop := HasFiniteBiproducts (Motive k E) ∧ ∀ [HasBinaryBiproducts (Motive k E)],
  (∃ h : ∀ {X Y : Variety k}, (Y ⟶ X) → (X.motive E ⟶ Y.motive E), (∀ X Y (a : Y ⟶ X) v, (φ _ _ (h a)).app v = Variety.pull a v) ∧
    (∀ X, h (𝟙 X) = 𝟙 _) ∧ (∀ X Y W (a : W ⟶ Y) (b : Y ⟶ X), h (a ≫ b) = h b ≫ h a) ∧ ∀ X Y : Variety k, X.motive E ⊗ Y.motive E = (X.motive E ⊗ Y.motive E).X.motive E ∧
      (X.d = Y.d → ∃ (W : _) (a : X ⟶ W) (b : Y ⟶ W), Variety.IsUnion a b) ∧ ∀ W (a : X ⟶ W) (b : Y ⟶ W), Variety.IsUnion a b → IsIso (biprod.lift (h a) (h b))) ∧
  ∃ s, Nonempty (Variety.motive E ⟨Space k 1, Space.π k 1, 1, s⟩ ≅ 𝟙_ _ ⊞ (𝟙_ (Motive k E)).twist 1)

def Functors : Prop := ∀ v : Place E, ∃ (F : Motive k E ⥤ Rep.{0} (PadicAlgCl v.ℓ) Gal(CharactersWithLocalConditions.Qb/k)) (_ : F.Monoidal) (ι : ∀ M, (F.obj M).V →ₗ[PadicAlgCl v.ℓ] M.X.Coh v), F.Additive ∧
  (∀ M, Module.Finite (PadicAlgCl v.ℓ) (F.obj M).V ∧ Function.Injective (ι M) ∧ (ι M).range = LinearMap.range (M.π v) ∧ ∀ g x, ι M ((F.obj M).ρ g x) = M.ρ v g (ι M x)) ∧
  (∀ M N (u : M ⟶ N) x, ι N ((F.map u).hom x) = (φ M N u).app v (ι M x)) ∧ ι _ ((ε F).hom (1 : PadicAlgCl v.ℓ)) = Variety.one _ v ∧
  ∀ M N x y, ι _ ((μ F M N).hom (x ⊗ₜ y)) = (Q M N).cross v (ι M x) (ι N y)

def HasPolynomials (M : Motive k E) (v : Place E) (c : ℤ → Gal(Qb/k) → Polynomial (PadicAlgCl v.ℓ)) : Prop :=
  ∀ (w) (n : ℕ) (R : Gal(Qb/k) →* GL (Fin n) (PadicAlgCl v.ℓ)), M.IsPart v w R → ∀ g, (R g).val.charpoly = c w g

def Parts [HasBinaryBiproducts (Motive k E)] : Prop := ∀ v : Place E, ∃ c : Motive k E → ℤ → Gal(Qb/k) → Polynomial (PadicAlgCl v.ℓ), (∀ M, HasPolynomials M v (c M)) ∧ (∀ M w g, (c M w g).Monic) ∧
  (∀ M, {w | c M w ≠ 1}.Finite) ∧ (∀ M N, Nonempty (M ≅ N) → c M = c N) ∧ (∀ M N, c (M ⊞ N) = c M * c N) ∧
  (∀ M N w g, (c (M ⊗ N) w g).roots = ∑ᶠ a, (c M a g).roots.bind fun α => (c N (w - a) g).roots.map (α * ·)) ∧
  (∀ M N [ExactPairing M N] w g, c N w g = c M (-w) g⁻¹) ∧
  ∀ M (n w : ℤ) g, (c (M.twist n) (w + 2 * n) g).roots = (c M w g).roots.map (χ v g ^ n * ·)

end MainClauses.ArithmeticGeometry.Chow.Tensor
