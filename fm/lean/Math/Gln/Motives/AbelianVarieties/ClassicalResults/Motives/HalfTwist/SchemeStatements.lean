import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.Untwisting.HalfTwistStatement
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Algebraisation.Defs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open CategoryTheory AlgebraicGeometry MonObj Matrix NumberField
open ShtukaTheory.Abelian (HomologyBasisIndex intMat Same)
open MainClauses.AbelianCuspForms (AbelianScheme IsBaseChange Coord LieData Pair Tate Rep Constituent GaloisGroup specAlongRingHom part Faltings)
open VersalFamily (AV Unif sp)
open SiegelFamily (sym siegel)

def upt {Y : AV ℂ} {g : ℕ} (u : Unif Y g) (a : HomologyBasisIndex g → ℝ) : Y.Pt := u.e (.ofAdd (u.period a))

def Ind {Y Y' : AV ℂ} {g g' : ℕ} (u : Unif Y g) (u' : Unif Y' g') (φ : Y.X ⟶ Y'.X) (f : Matrix (HomologyBasisIndex g') (HomologyBasisIndex g) ℤ) : Prop :=
  IsMonHom φ ∧ ∀ a, upt u' (intMat ℝ f *ᵥ a) = upt u a ≫ φ

structure Model (Y : AV ℂ) where
  S : Type
  [ring : CommRing S]
  f : S →+* ℂ
  𝒴 : AbelianScheme S
  comm : IsCommMonObj 𝒴.X
  pr : Y.X.left ⟶ 𝒴.X.left
  base : IsBaseChange f 𝒴.X Y.X pr
  gen : ∃ c : Finset ℂ, ∀ σ ∈ fix (c : Set ℂ), ∀ x, σ (f x) = f x

attribute [instance] Model.ring

def Model.Conj {Y : AV ℂ} (M : Model Y) (σ : RingAut ℂ) (x y : Y.Pt) : Prop := y.left ≫ M.pr = sp (σ : ℂ →+* ℂ) ≫ x.left ≫ M.pr

structure Tor {n : Type} [Fintype n] [DecidableEq n] (j : Matrix n n ℝ) where
  Y : AV ℂ
  g : ℕ
  dim : SmoothOfRelativeDimension g Y.X.hom
  u : Unif Y g
  M : Model Y
  b : Matrix (HomologyBasisIndex g) n ℚ
  b' : Matrix n (HomologyBasisIndex g) ℚ
  left : b' * b = 1
  right : b * b' = 1
  cx (a) : u.period (rat ℝ b *ᵥ j *ᵥ a) = Complex.I • u.period (rat ℝ b *ᵥ a)

def Tor.Gal {n : Type} [Fintype n] [DecidableEq n] {j : Matrix n n ℝ} (T : Tor j) (σ : RingAut ℂ) (w : Matrix n n ℚ_[2]) : Prop :=
  ∀ a a' : DyadicVector T.g, ‖(rat ℚ_[2] T.b * w * rat ℚ_[2] T.b') *ᵥ vec ℚ_[2] a - vec ℚ_[2] a'‖ ≤ 1 →
    T.M.Conj σ (upt T.u (vec ℝ a)) (upt T.u (vec ℝ a'))

def LieTr {K k : Type} [Field K] [Field k] (B : AV K) (τ : K →+* k) (φ : B.X ⟶ B.X) (t : k) : Prop :=
  ∀ (g : ℕ) (𝔇 : LieData B.X (Fin g → K)) (D : Matrix (Fin g) (Fin g) K), 𝔇.Induces φ (toLin' D) → τ D.trace = t

def StRiemann : Prop := ∀ g : ℕ, ∀ τ ∈ siegel g, ∃ (Y : AV ℂ) (u : Unif Y g), SmoothOfRelativeDimension g Y.X.hom ∧
  SiegelFamily.HasPeriod u.period τ ∧ ∀ c c', ∃ (U : Y.X.left.Opens) (s : Γ(Y.X.left, U)), ∀ a,
    (AppellHumbert₂.In (upt u a).left U ↔ P τ a c' ≠ 0) ∧ (P τ a c' ≠ 0 → AppellHumbert₂.val (upt u a).left U s = P τ a c / P τ a c')

def StModel : Prop := ∀ (Y : AV ℂ) (Λ : Type) [Finite Λ] (φ : Λ → (Y.X ⟶ Y.X)), (∀ i, IsMonHom (φ i)) →
  ∃ (M : Model Y) (Φ : Λ → (M.𝒴.X ⟶ M.𝒴.X)), Algebra.FiniteType ℤ M.S ∧ ∀ i, IsMonHom (Φ i) ∧ (φ i).left ≫ M.pr = M.pr ≫ (Φ i).left

def StVal : Prop := ∀ (Y : AV ℂ) (M : Model Y) (U : Y.X.left.Opens) (s : Γ(Y.X.left, U)), ∃ c : Finset ℂ, ∀ σ ∈ fix (c : Set ℂ),
  ∀ x y, M.Conj σ x y → (AppellHumbert₂.In y.left U ↔ AppellHumbert₂.In x.left U) ∧ AppellHumbert₂.val y.left U s = σ (AppellHumbert₂.val x.left U s)

def StEquiv : Prop := ∀ (Y Y' : AV ℂ) (M : Model Y) (M' : Model Y') (φ : Y.X ⟶ Y'.X), ∃ c : Finset ℂ, ∀ σ ∈ fix (c : Set ℂ),
  ∀ x y, M.Conj σ x y → M'.Conj σ (x ≫ φ) (y ≫ φ)

def StGal : Prop := ∀ (n : Type) [Fintype n] [DecidableEq n] (j : Matrix n n ℝ) (T : Tor j),
  ∃ S : Coord 2 (T.g + T.g) T.Y.Pt, (∀ a, VersalFamily.cpt S (vec ℚ_[2] a) = upt T.u (vec ℝ a)) ∧
    (∀ σ w, T.Gal σ w ↔ ∀ x, T.M.Conj σ (VersalFamily.cpt S x) (VersalFamily.cpt S ((rat ℚ_[2] T.b * w * rat ℚ_[2] T.b') *ᵥ x))) ∧
    (∀ σ w w', T.Gal σ w → T.Gal σ w' → w = w') ∧ ∀ σ : RingAut ℂ, (∀ x, σ (T.M.f x) = T.M.f x) →
      ∃ u : GL (HomologyBasisIndex T.g) ℤ_[2], T.Gal σ (rat ℚ_[2] T.b' * up u * rat ℚ_[2] T.b)

def StHom : Prop := ∀ (n n' : Type) [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] (j : Matrix n n ℝ) (j' : Matrix n' n' ℝ)
  (T : Tor j) (T' : Tor j') (m : Matrix n' n ℚ), rat ℝ m * j = j' * rat ℝ m →
  (∃ (N : ℕ) (φ : T.Y.X ⟶ T'.Y.X) (f : Matrix (HomologyBasisIndex T'.g) (HomologyBasisIndex T.g) ℤ), 0 < N ∧ Ind T.u T'.u φ f ∧ intMat ℚ f = N • (T'.b * m * T.b')) ∧
  ∃ c : Finset ℂ, ∀ σ ∈ fix (c : Set ℂ), ∀ w w', T.Gal σ w → T'.Gal σ w' → rat ℚ_[2] m * w = w' * rat ℚ_[2] m

def StN : Prop := (∀ g : ℕ, ∀ τ ∈ siegel g, ∃ (T : Tor (cx τ)) (c : Finset ℂ), ∀ σ ∈ fix (c : Set ℂ), ∃ u, Acts (tors τ) σ u ∧ T.Gal σ (up u)) ∧
  ∀ (N : ℕ) (ψ : SquareMatrix₁₄ N ℚ) (j : SquareMatrix₁₄ N ℝ), Pol (rat ℝ ψ) j → Nonempty (Tor j)

theorem normal_of (h : StN) : Normal := fun g τ hτ =>
  let ⟨_, c, hc⟩ := h.1 g τ hτ
  ⟨c, fun σ hσ => (hc σ hσ).imp fun _ => And.left⟩

def Key : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (N : ℕ) (z : F →ₐ[ℚ] SquareMatrix₁₄ N ℚ) (ψ ψ' j j') (T : Tor j) (T' : Tor j'),
  Twisted z ψ ψ' j j' → ∃ H : Subgroup (RingAut ℂ), Large H ∧ ∀ σ ∈ H, ∃ w w', T.Gal σ w ∧ T'.Gal σ w' ∧
    (∀ a, Commute w (rat ℚ_[2] (z a))) ∧ ∃ ζ ∈ Submodule.span ℚ_[2] (Set.range fun a => rat ℚ_[2] (z a)), w' = w * ζ

def StForm : Prop := ∀ (n : Type) [Fintype n] [DecidableEq n] (j : Matrix n n ℝ), Tor j → ∃ ψ : Matrix n n ℚ, Pol (rat ℝ ψ) j

def LieAlgebraIsAnalyticRep : Prop := ∀ (n : Type) [Fintype n] [DecidableEq n] (j : Matrix n n ℝ) (T : Tor j) (φ : T.Y.X ⟶ T.Y.X) (f), Ind T.u T.u φ f →
  LieTr T.Y (RingHom.id ℂ) φ (complexTrace₂ j (T.b' * intMat ℚ f * T.b))

def StLieTr : Prop := ∀ (K : Type) [Field K] (B : AV K), ∃ t : (B.X ⟶ B.X) → K,
  (∀ φ, IsMonHom φ → ∀ (k : Type) [Field k] (τ : K →+* k) (x), LieTr B τ φ x ↔ x = τ (t φ)) ∧
  (∀ φ φ', IsMonHom φ → IsMonHom φ' → t (φ * φ') = t φ + t φ') ∧
  ∀ (B' : AV K) (p : B.X ⟶ B'.X) (i : B'.X ⟶ B.X), IsMonHom p → IsMonHom i → LieTr B' (RingHom.id K) (i ≫ p) (t (p ≫ i))

def StLieDim : Prop := ∀ (K : Type) [Field K] [NumberField K] (Q : Pair K ℂ) [NumberField Q.E] (τ : K →+* ℂ), ∃ m : (Q.E →+* ℂ) → ℕ,
  (∀ φ x, (Hodge.along Q φ).LieDim τ x ↔ x = m φ) ∧ ∀ e : Q.A.Centre, LieTr Q.A τ e.1 (∑ φ : Q.E →+* ℂ, m φ * φ (Q.toImageField e))

def StLieConst : Prop := ∀ (S O : Type) [CommRing S] [CommRing O] [IsLocalRing O] (f : S →+* O) (𝒴 : AbelianScheme S) (Φ : 𝒴.X ⟶ 𝒴.X),
  IsMonHom Φ → ∃ t : O, ∀ (K k : Type) [Field K] [Field k] (ψ : S →+* K) (τ : K →+* k) (h : O →+* k) (B : AV K) (pr) (φ : B.X ⟶ B.X),
    τ.comp ψ = h.comp f → IsBaseChange ψ 𝒴.X B.X pr → IsMonHom φ → φ.left ≫ pr = pr ≫ Φ.left → LieTr B τ φ (h t)

def StRed : Prop := ∀ (S k : Type) [CommRing S] [Field k] [IsAlgClosed k] (O : Subring ℂ) [IsLocalRing O] (f : S →+* O) (h : O →+* k)
  (𝒴 : AbelianScheme S) (n : ℕ) (C : Coord 2 n (specAlongRingHom (O.subtype.comp f) ⟶ 𝒴.X)), IsCommMonObj 𝒴.X → IsUnit (2 : O) →
  (∀ x : ℂ, IsIntegral O x → x ∈ O) → (∀ y y' : specAlongRingHom f ⟶ 𝒴.X, sp O.subtype ≫ y.left = sp O.subtype ≫ y'.left → y = y') ∧
    ∃ C' : Coord 2 n (specAlongRingHom (h.comp f) ⟶ 𝒴.X), ∀ x, ∃ y : specAlongRingHom f ⟶ 𝒴.X,
      sp O.subtype ≫ y.left = (C.p x).left ∧ sp h ≫ y.left = (C'.p x).left

section
variable {K : Type} [Field K] [NumberField K] (e : AlgebraicClosure K →+* ℂ)

def Above (σ : RingAut ℂ) (δ : GaloisGroup K) : Prop := ∀ x, σ (e x) = e (δ x)

structure Betti (A : AV K) where
  T₀ : Tate 2 A
  j : SquareMatrix₁₄ T₀.N ℝ
  T : Tor j
  r : (A.X ⟶ A.X) → SquareMatrix₁₄ T₀.N ℚ
  hom (φ) : IsMonHom φ → Commute j (rat ℝ (r φ)) ∧ T₀.Induces T₀ φ (rat ℚ_[2] (r φ)) ∧
    LieTr A (e.comp (algebraMap K _)) φ (complexTrace₂ j (r φ))
  gal (σ δ) : Above e σ δ → T.Gal σ (T₀.ρ δ).val
end

def StBetti : Prop := ∀ (K : Type) [Field K] [NumberField K] (e : AlgebraicClosure K →+* ℂ) (A : AV K), Nonempty (Betti e A)

abbrev bar {m n : Type} (w : Matrix m n ℚ_[2]) : Matrix m n (PadicAlgCl 2) := w.map (algebraMap _ _)

def StInput : Prop := ∀ (K : Type) [Field K] [NumberField K] (e : AlgebraicClosure K →+* ℂ) (Q : Pair K ℂ) [NumberField Q.E]
  (l : Q.E →+* PadicAlgCl 2) (n d : ℕ) (t : Rep K 2 n), Constituent Q.A (Q.lam l) d t →
  ∃ (M : ℕ) (y : Q.E →ₐ[ℚ] SquareMatrix₁₄ M ℚ) (ψ : SquareMatrix₁₄ M ℚ) (j : SquareMatrix₁₄ M ℝ) (T : Tor j)
    (v : (Fin d → Fin n → PadicAlgCl 2) →ₗ[PadicAlgCl 2] (Fin M → PadicAlgCl 2)), Action y ψ j ∧ M = n * d * Module.finrank ℚ Q.E ∧
    (∀ φ x, (Hodge.along Q φ).LieDim (e.comp (algebraMap K _)) x → sig y j φ = x) ∧ Function.Injective v ∧ LinearMap.range v = part y l ∧
    ∀ σ δ, Above e σ δ → ∃ w, T.Gal σ w ∧ ∀ x, v (fun a => (t δ).val *ᵥ x a) = bar w *ᵥ v x

def StDesc : Prop := ∀ (K : Type) [Field K] [NumberField K] (e : AlgebraicClosure K →+* ℂ) (N : ℕ) (j : SquareMatrix₁₄ N ℝ) (T : Tor j)
  (Λ : Type) [Finite Λ] (m : Λ → SquareMatrix₁₄ N ℚ) (H : Subgroup (RingAut ℂ)), Large H → (∀ i, Commute j (rat ℝ (m i)) ∧ complexTrace₂ j (m i) ∈ Set.range e) →
  ∃ (K₁ : IntermediateField K (AlgebraicClosure K)) (ρ : K₁.fixingSubgroup →ₜ* GL (Fin N) ℚ_[2]) (G : Subgroup K₁.fixingSubgroup),
    FiniteDimensional K K₁ ∧ G.FiniteIndex ∧ (∀ δ ∈ G, ∃ σ ∈ H, Above e σ δ.1 ∧ T.Gal σ (ρ δ).val) ∧
    ∀ (K' : IntermediateField K (AlgebraicClosure K)) [NumberField K'] (iso : AlgebraicClosure K ≃ₐ[K'] AlgebraicClosure K'), K₁ ≤ K' →
      ∃ (B : AV K') (T₀ : Tate 2 B) (β : Matrix (Fin T₀.N) (Fin N) ℚ_[2]) (β' : Matrix (Fin N) (Fin T₀.N) ℚ_[2]), β * β' = 1 ∧ β' * β = 1 ∧
        (∀ (σ' : GaloisGroup K') (δ : K₁.fixingSubgroup), (∀ x, σ' (iso x) = iso (δ.1 x)) → (T₀.ρ σ').val = β * (ρ δ).val * β') ∧
        ∀ i, ∃ (k : ℕ) (φ : B.X ⟶ B.X), 0 < k ∧ IsMonHom φ ∧ T₀.Induces T₀ φ (k • (β * rat ℚ_[2] (m i) * β')) ∧
          LieTr B (e.comp (algebraMap K' _)) φ (k * complexTrace₂ j (m i))

def StPair : Prop := Faltings → ∀ (K : Type) [Field K] [NumberField K] (τ : K →+* ℂ) (B : AV K) (T₀ : Tate 2 B) (κ : PadicAlgCl 2 →+* ℂ)
  (F : Subfield ℂ) [NumberField F] (l : F →+* PadicAlgCl 2) (z : F →+* SquareMatrix₁₄ T₀.N ℚ_[2]) (Λ : Type) (b : Λ → F) (n d : ℕ) (t : Rep K 2 n)
  (r : (F →+* ℂ) → ℕ) (v : (Fin d → Fin n → PadicAlgCl 2) →ₗ[PadicAlgCl 2] (Fin T₀.N → PadicAlgCl 2)), κ.comp l = F.subtype →
  Submodule.span ℚ (Set.range b) = ⊤ → 0 < d → MainClauses.AbelianCuspForms.Irreducible t → Function.Injective v →
  (∀ y, y ∈ Set.range v ↔ ∀ a, bar (z a) *ᵥ y = l a • y) → (∀ σ x, v (fun a => (t σ).val *ᵥ x a) = bar (T₀.ρ σ).val *ᵥ v x) →
  (∀ i, ∃ (k : ℕ) (φ : B.X ⟶ B.X), 0 < k ∧ IsMonHom φ ∧ T₀.Induces T₀ φ (k • z (b i)) ∧
    LieTr B τ φ (k * ∑ s : F →+* ℂ, (d * r s : ℕ) * s (b i))) →
  ∃ (Q : Pair K ℂ) (le : Q.E ≤ F) (l' : Q.E →+* PadicAlgCl 2) (d' : ℕ), κ.comp l' = Q.E.subtype ∧ Constituent Q.A (Q.lam l') d' t ∧
    ∀ s, (Hodge.along Q (s.comp (Subfield.inclusion le))).LieDim τ (d' * r s)

def StOpen : Prop := ∀ (K : Type) [Field K] [NumberField K] (K₁ : IntermediateField K (AlgebraicClosure K)) (N n d : ℕ) (t : Rep K 2 n)
  (ρ : K₁.fixingSubgroup →ₜ* GL (Fin N) ℚ_[2]) (G : Subgroup K₁.fixingSubgroup)
  (v : (Fin d → Fin n → PadicAlgCl 2) →ₗ[PadicAlgCl 2] (Fin N → PadicAlgCl 2)), FiniteDimensional K K₁ → G.FiniteIndex → 0 < d →
  (∀ U : OpenSubgroup (GaloisGroup K), MainClauses.AbelianCuspForms.Irreducible fun σ : U => t σ) → Function.Injective v →
  (∀ δ ∈ G, ∃ c : PadicAlgCl 2, ∀ x, bar (ρ δ).val *ᵥ v x = c • v fun a => (t δ.1).val *ᵥ x a) →
  ∃ (K' : IntermediateField K (AlgebraicClosure K)) (_ : NumberField K') (iso : AlgebraicClosure K ≃ₐ[K'] AlgebraicClosure K')
    (t' : Rep K' 2 n) (χ : GaloisGroup K' → PadicAlgCl 2), K₁ ≤ K' ∧ MainClauses.AbelianCuspForms.Irreducible t' ∧
    (∀ (σ' : GaloisGroup K') (σ : GaloisGroup K), (∀ x, σ' (iso x) = iso (σ x)) → (t' σ').val = χ σ' • (t σ).val) ∧
    ∀ σ' : GaloisGroup K', ∃ δ : K₁.fixingSubgroup, (∀ x, σ' (iso x) = iso (δ.1 x)) ∧
      ∀ x, v (fun a => (t' σ').val *ᵥ x a) = bar (ρ δ).val *ᵥ v x

def StJoin : Prop := StInput → StInduce → StAverage → StTwist → StSig → StN → StGal → StHom → StLarge → Key → StDesc → StOpen → StPair →
  Faltings → Hodge.HalfTwist 2

end AbelianMotives.ClassicalResults₂.HalfTwist₂
