import Gln.Results.Clauses.Motives.Chow.Defs
import Gln.Reciprocity.AllWeights.Schemes.Bertini.CoordinateCharts
import Gln.Reciprocity.AllWeights.Schemes.Bertini.SegreEmbedding
import Gln.Reciprocity.AllWeights.Schemes.IntegralModels.ProjectiveSpaceSmooth

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Limits Filter Matrix ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂)

namespace MainClauses.ArithmeticGeometry.Chow

section words

variable {R : Type} [CommRing R] {T S X Z Z' : Scheme.{0}} {n n' N : ℕ}

def IsPrime (d : ℕ) (z : Z ⟶ Sp R) : Prop := IsIntegral Z ∧ IsPure d z

def IsBirational (ρ : Z' ⟶ Z) : Prop := ∃ U : Z.Opens, Nonempty U ∧ IsIso (ρ ∣_ U)

def IsLinearBy (M : Matrix (Fin (N + 1)) (Fin (n + 1)) R) (f : T ⟶ Space R n) (k : T ⟶ Space R N) : Prop :=
  k ≫ Space.π R N = f ≫ Space.π R n ∧ ∀ (B : Type) [CommRing B] [IsLocalRing B] (ρ : R →+* B) (s : Sp B ⟶ T) (a : Fin (n + 1) → B),
    s ≫ f ≫ Space.π R n = spectrumMap₂ ρ → HasCoords (B := .of B) (s ≫ f) a → HasCoords (B := .of B) (s ≫ k) (M.map ρ *ᵥ a)

def IsLinear (f : T ⟶ Space R n) (k : T ⟶ Space R N) : Prop :=
  k ≫ Space.π R N = f ≫ Space.π R n ∧ ∃ M : Matrix (Fin (N + 1)) (Fin (n + 1)) R, ∀ (L : Type) [Field L] (ρ : R →+* L) (s : Sp L ⟶ T) (a : Fin (n + 1) → L),
    s ≫ f ≫ Space.π R n = spectrumMap₂ ρ → HasCoords (B := .of L) (s ≫ f) a → HasCoords (B := .of L) (s ≫ k) (M.map ρ *ᵥ a)

def IsSegre (σ : Fin (N + 1) ≃ Fin (n + 1) × Fin (n' + 1)) (f : T ⟶ Space R n) (g : T ⟶ Space R n') (k : T ⟶ Space R N) : Prop :=
  k ≫ Space.π R N = f ≫ Space.π R n ∧ g ≫ Space.π R n' = f ≫ Space.π R n ∧ ∀ (B : CommRingCat.{0}) (s : Spec B ⟶ T) a b,
    HasCoords (s ≫ f) a → HasCoords (s ≫ g) b → HasCoords (s ≫ k) fun l => a (σ l).1 * b (σ l).2

abbrev sq (n : ℕ) : ℕ := (n + 1) * n + n

def pair (n : ℕ) : Fin (sq n + 1) ≃ Fin (n + 1) × Fin (n + 1) := (finProdFinEquiv (m := n + 1) (n := n + 1)).symm

def wedge (a b : Fin (n + 1) → R) : Fin (sq n + 1) → R := fun l => a (pair n l).1 * b (pair n l).2 - b (pair n l).1 * a (pair n l).2

def IsSecant (f g : T ⟶ Space R n) (k : T ⟶ Space R (sq n)) : Prop :=
  k ≫ Space.π R _ = f ≫ Space.π R n ∧ g ≫ Space.π R n = f ≫ Space.π R n ∧ ∀ (L : Type) [Field L] (s : Sp L ⟶ T) (a b : Fin (n + 1) → L),
    HasCoords (B := .of L) (s ≫ f) a → HasCoords (B := .of L) (s ≫ g) b → HasCoords (B := .of L) (s ≫ k) (wedge a b)

def IsStandard (ι : Space R n ⟶ Space R (n + 1)) : Prop := ι ≫ Space.π R _ = Space.π R n ∧
  ∀ (B : CommRingCat.{0}) (s : Spec B ⟶ Space R n) a, HasCoords s a → HasCoords (s ≫ ι) (Fin.snoc (α := fun _ => B) a 0)

def IsVector (z : Z ⟶ S) {L : Type} [Field L] (s : Sp L ⟶ Z) (y : Sp (DualNumber L) ⟶ Z) : Prop :=
  spectrumMap₂ (TrivSqZeroExt.fstHom L L L).toRingHom ≫ y = s ∧ y ≫ z = spectrumMap₂ (algebraMap L (DualNumber L)) ≫ s ≫ z

def tangents (e : X ⟶ Space R n) (L : Type) [Field L] (s : Sp L ⟶ X) : Set (Fin (sq n + 1) → L) :=
  {w | ∃ (y : Sp (DualNumber L) ⟶ X) (c : Fin (n + 1) → DualNumber L), IsVector (e ≫ Space.π R n) s y ∧ HasCoords (B := .of (DualNumber L)) (y ≫ e) c ∧
    w = wedge (fun l => (c l).fst) fun l => (c l).snd}

def Splits (t : S ⟶ Sp R) : (r n : ℕ) → (∀ (L : Type) [Field L], (Sp L ⟶ S) → Set (Fin (n + 1) → L)) → Prop
  | 0, _, C => ∀ (L : Type) [Field L] s, C L s ⊆ {0}
  | r + 1, n, C => ∃ x : S ⟶ Space R n, x ≫ Space.π R n = t ∧
      Splits t r (sq n) fun L _ s => {w' | ∃ a w, HasCoords (B := .of L) (s ≫ x) a ∧ w ∈ C L s ∧ w' = wedge a w}

structure Cycle (d : ℕ) (t : T ⟶ Sp R) where
  I : Type
  [fin : Fintype I]
  Z : I → Scheme.{0}
  ι : ∀ i, Z i ⟶ T
  prime : ∀ i, IsPrime d (ι i ≫ t)

def Cycle.IsSheets {d : ℕ} {φ : T ⟶ Space R d} (C : Cycle d (φ ≫ Space.π R d)) : Prop := (∀ i, IsClosedImmersion (C.ι i)) ∧
  ∃ V : (Space R d).Opens, Nonempty V ∧ Etale (φ ∣_ V) ∧ (∀ i, Etale ((C.ι i ≫ φ) ∣_ V) ∧ Nonempty ((C.ι i ≫ φ) ⁻¹ᵁ V)) ∧
    ∀ x : T, φ x ∈ V → ∃! i, x ∈ Set.range (C.ι i)

end words

def St_maps : Prop := ∀ (R : Type) [CommRing R],
  (∀ (T : Scheme.{0}) (n N : ℕ) (M : Matrix (Fin (N + 1)) (Fin (n + 1)) R) (f : T ⟶ Space R n), ∃ (U : T.Opens) (k : U.toScheme ⟶ Space R N), IsLinearBy M (U.ι ≫ f) k ∧
    (∀ (L : Type) [Field L] (ρ : R →+* L) (s : Sp L ⟶ T) (a : Fin (n + 1) → L), s ≫ f ≫ Space.π R n = spectrumMap₂ ρ → HasCoords (B := .of L) (s ≫ f) a →
      (Set.range s ⊆ U ↔ M.map ρ *ᵥ a ≠ 0)) ∧ (U = ⊤ → ∃ k' : T ⟶ Space R N, IsLinearBy M f k' ∧ (IsFinite f → IsFinite k'))) ∧
  (∀ (T : Scheme.{0}) (n n' : ℕ) (f : T ⟶ Space R n) (g : T ⟶ Space R n') (h : f ≫ Space.π R n = g ≫ Space.π R n') (N : ℕ) (σ), ∃ k : T ⟶ Space R N, IsSegre σ f g k ∧
    (IsClosedImmersion (pullback.lift f g h) → IsClosedImmersion k) ∧ (IsClosedImmersion f → IsClosedImmersion k)) ∧
  (∀ (T : Scheme.{0}) (n : ℕ) (f g : T ⟶ Space R n), g ≫ Space.π R n = f ≫ Space.π R n →
    (∃ (U : T.Opens) (k : U.toScheme ⟶ Space R (sq n)), IsSecant (U.ι ≫ f) (U.ι ≫ g) k ∧
      ∀ (L : Type) [Field L] (s : Sp L ⟶ T), Set.range s ⊆ U ↔ s ≫ f ≠ s ≫ g) ∧
    ∀ k, IsSecant f g k → ∃ k', IsSegre (pair n) f g k' ∧ IsLinear k' k) ∧
  ∀ n, ∃ ι : Space R n ⟶ Space R (n + 1), IsStandard ι

def St_graph : Prop := ∀ (κ : Type) [Field κ],
  (∀ (Y : Scheme.{0}) (y : Y ⟶ Sp κ) (U : Y.Opens) (n : ℕ) (σ : U.toScheme ⟶ Space κ n), IsProper y → σ ≫ Space.π κ n = U.ι ≫ y →
    ∃ (B : Scheme.{0}) (c : B ⟶ pullback y (Space.π κ n)) (s : U.toScheme ⟶ B), IsClosedImmersion c ∧ IsOpenImmersion s ∧ DenseRange s ∧
      IsPullback s (𝟙 _) (c ≫ pullback.fst _ _) U.ι ∧ s ≫ c ≫ pullback.snd _ _ = σ ∧
      ∀ (T : Scheme.{0}) [IsIntegral T] (g : T ⟶ pullback y (Space.π κ n)) (O : T.Opens), Nonempty O →
        (∀ (L : Type) [Field L] (x : Sp L ⟶ O.toScheme), ∃ u : Sp L ⟶ U.toScheme, u ≫ s ≫ c = x ≫ O.ι ≫ g) → ∃ g' : T ⟶ B, g' ≫ c = g) ∧
  (∀ (d : ℕ) (Z : Scheme.{0}) (z : Z ⟶ Sp κ) (U : Z.Opens) (n : ℕ) (σ : U.toScheme ⟶ Space κ n), IsPrime d z → Nonempty U → σ ≫ Space.π κ n = U.ι ≫ z →
    ∃ (Z' : Scheme.{0}) (ρ : Z' ⟶ Z) (k : Z' ⟶ Space κ n) (h : ρ ≫ z = k ≫ Space.π κ n), IsPrime d (ρ ≫ z) ∧ IsIso (ρ ∣_ U) ∧
      (ρ ⁻¹ᵁ U).ι ≫ k = (ρ ∣_ U) ≫ σ ∧ IsClosedImmersion (pullback.lift ρ k h)) ∧
  ∀ (T P : Scheme.{0}) [IrreducibleSpace T] [IrreducibleSpace P] (ψ : T ⟶ P) [IsProper ψ] (V : P.Opens) (O : T.Opens), Nonempty V → Nonempty O →
    Etale (ψ ∣_ V) → ∃ V' ≤ V, Nonempty V' ∧ ψ ⁻¹ᵁ V' ≤ O

def St_etale : Prop := ∀ (K : Type) [Field K] (d : ℕ) (Z : Scheme.{0}) (φ : Z ⟶ Space K d) (U : Z.Opens), SmoothOfRelativeDimension d (U.ι ≫ φ ≫ Space.π K d) →
  ∀ (L : Type) [Field L] (s : Sp L ⟶ Z), Set.range s ⊆ U → (∀ y, IsVector φ s y → y = spectrumMap₂ (algebraMap L (DualNumber L)) ≫ s) →
    ∃ O : Z.Opens, Set.range s ⊆ O ∧ Etale (O.ι ≫ φ)

def St_degreeAt : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (d : ℕ) (Z : Scheme.{0}) (φ : Z ⟶ Space κ d) [IsProper φ],
  (∀ V : (Space κ d).Opens, Nonempty V → ∃ p : Sp κ ⟶ Space κ d, p ≫ Space.π κ d = 𝟙 _ ∧ Set.range p ⊆ V) ∧
  (∀ p : Sp κ ⟶ Space κ d, p ≫ Space.π κ d = 𝟙 _ → (∀ x : Sp κ ⟶ Z, x ≫ φ = p → ∃ O : Z.Opens, Set.range x ⊆ O ∧ Etale (O.ι ≫ φ)) →
    Finite {x : Sp κ ⟶ Z // x ≫ φ = p} ∧ HasDegree φ (Nat.card {x : Sp κ ⟶ Z // x ≫ φ = p})) ∧
  ∀ V : (Space κ d).Opens, Nonempty V → Etale (φ ∣_ V) → ∃ m, HasDegree φ m ∧ (Nonempty (φ ⁻¹ᵁ V) → 0 < m)

def St_dimension : Prop := ∀ (K : Type) [Field K] (d : ℕ) (Z : Scheme.{0}) (z : Z ⟶ Sp K), IsPure d z → topologicalKrullDim Z ≤ d

def St_forms : Prop := ∀ (K : Type) [Field K] [Infinite K] (d n : ℕ) (Z : Scheme.{0}) (e : Z ⟶ Space K n) [IsClosedImmersion e], topologicalKrullDim Z ≤ d →
  ∀ (I : Type) [Finite I] (L : I → Type) [∀ i, Field (L i)] (ρ : ∀ i, K →+* L i) (W : ∀ i, Submodule (L i) (Fin (n + 1) → L i)),
    (∀ i, Module.finrank (L i) (W i) ≤ d + 1) → ∃ M : Matrix (Fin (d + 1)) (Fin (n + 1)) K, (∀ i, ∀ w ∈ W i, M.map (ρ i) *ᵥ w = 0 → w = 0) ∧
      ∀ (F : Type) [Field F] (τ : K →+* F) (s : Sp F ⟶ Z) (a : Fin (n + 1) → F), s ≫ e ≫ Space.π K n = spectrumMap₂ τ → HasCoords (B := .of F) (s ≫ e) a → M.map τ *ᵥ a ≠ 0

def St_projection : Prop := ∀ (K : Type) [Field K] [Infinite K] (d n : ℕ) (Z : Scheme.{0}) (e : Z ⟶ Space K n) [IsClosedImmersion e], IsPure d (e ≫ Space.π K n) →
  ∀ W : Submodule K (Fin (n + 1) → K), Module.finrank K W ≤ d + 1 → ∃ (M : Matrix (Fin (d + 1)) (Fin (n + 1)) K) (φ : Z ⟶ Space K d) (V : (Space K d).Opens),
    IsLinearBy M e φ ∧ IsFinite φ ∧ Nonempty V ∧ Etale (φ ∣_ V) ∧ Dense ((φ ⁻¹ᵁ V : Z.Opens) : Set Z) ∧ ∀ w ∈ W, M *ᵥ w = 0 → w = 0

def St_secant : Prop := ∀ (κ : Type) [Field κ] (n : ℕ) (X : Scheme.{0}) (e : X ⟶ Space κ n) [IsClosedImmersion e],
  (∀ d, SmoothOfRelativeDimension d (e ≫ Space.π κ n) → ∀ (L : Type) [Field L] (s : Sp L ⟶ X), Module.finrank L (Submodule.span L (tangents e L s)) ≤ d) ∧
  ∀ (T U : Scheme.{0}) (j : U ⟶ T) (a b : T ⟶ X) (k : T ⟶ Space κ (sq n)), DenseRange j → a ≫ e ≫ Space.π κ n = b ≫ e ≫ Space.π κ n → IsSecant (j ≫ b ≫ e) (j ≫ a ≫ e) (j ≫ k) →
    ∀ (L : Type) [Field L] (s : Sp L ⟶ T), s ≫ a = s ≫ b → ∃ w ∈ tangents e L (s ≫ b), HasCoords (B := .of L) (s ≫ k) w

def St_flag : Prop := ∀ (κ : Type) [Field κ] (d n : ℕ) (X : Scheme.{0}) (e : X ⟶ Space κ n) [IsClosedImmersion e], SmoothOfRelativeDimension d (e ≫ Space.π κ n) →
  ∀ (Z : Scheme.{0}) (b : Z ⟶ X), IsPrime d (b ≫ e ≫ Space.π κ n) → ∃ (S : Scheme.{0}) (ρ : S ⟶ Z), IsPrime d (ρ ≫ b ≫ e ≫ Space.π κ n) ∧ IsBirational ρ ∧
    Splits (ρ ≫ b ≫ e ≫ Space.π κ n) d (sq n) fun L _ s => tangents e L (s ≫ ρ ≫ b)

def SheetsOfFiniteMap : Prop := ∀ (κ : Type) [Field κ] (d : ℕ) (T : Scheme.{0}),
  (∀ (φ : T ⟶ Space κ d) (V : (Space κ d).Opens), IsProjective (φ ≫ Space.π κ d) → IsFinite φ → Nonempty V → Etale (φ ∣_ V) →
    (∃ C : Cycle d (φ ≫ Space.π κ d), C.IsSheets) ∧ (Dense ((φ ⁻¹ᵁ V : T.Opens) : Set T) → ∃ (_ : Fintype (irreducibleComponents T)) (h : _),
      Cycle.IsSheets (φ := φ) { I := irreducibleComponents T, Z := _, ι := fun C => component C, prime := h })) ∧
  ∀ t : T ⟶ Sp κ, IsPure d t → Finite (irreducibleComponents T) ∧ (∀ C : irreducibleComponents T, IsPrime d (component C ≫ t)) ∧
    (SmoothOfRelativeDimension d t → ∀ C : irreducibleComponents T, IsOpenImmersion (component C)) ∧
    ∀ (L : Type) [Field L] (ρ : κ →+* L), IsPure d (pullback.snd t (spectrumMap₂ ρ))

def St_drop : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (d n : ℕ) (X : Scheme.{0}) (e : X ⟶ Space κ n) [IsClosedImmersion e], 0 < d →
  SmoothOfRelativeDimension d (e ≫ Space.π κ n) → ∀ x : Sp κ ⟶ X, x ≫ e ≫ Space.π κ n = 𝟙 _ →
    ∃ (T : Scheme.{0}) (a : T ⟶ X) (k : T ⟶ Space κ (sq n)) (O : T.Opens), IsPrime d (a ≫ e ≫ Space.π κ n) ∧ Nonempty O ∧ (∀ y : T, y ∈ O ∨ a y ∈ Set.range x) ∧
      IsSecant (O.ι ≫ (a ≫ e ≫ Space.π κ n) ≫ x ≫ e) (O.ι ≫ a ≫ e) (O.ι ≫ k) ∧ ∃ (N : ℕ) (σ : _) (u : T ⟶ Space κ (sq n)) (u' : T ⟶ Space κ N) (ψ ψ' : T ⟶ Space κ d) (m : ℕ),
        IsSegre (pair n) (a ≫ e) (a ≫ e) u ∧ IsSegre σ (a ≫ e) k u' ∧ IsLinear u ψ ∧ IsLinear u' ψ' ∧ HasDegree ψ (m + 1) ∧ HasDegree ψ' m

def St_keep : Prop := ∀ (κ : Type) [Field κ] (d : ℕ) (Z Z' : Scheme.{0}) [IrreducibleSpace Z] (ρ : Z' ⟶ Z) (φ : Z ⟶ Space κ d) [IsProper φ] (m : ℕ),
  IsBirational ρ → HasDegree φ m → HasDegree (ρ ≫ φ) m

def St_match : Prop := ∀ (κ : Type) [Field κ] (d : ℕ) (V : Scheme.{0}) (φ ψ : V ⟶ Space κ d) [Etale φ] [Etale ψ] (z : Sp κ ⟶ V),
  ψ ≫ Space.π κ d = φ ≫ Space.π κ d → z ≫ φ ≫ Space.π κ d = 𝟙 _ → ∃ g : Space κ d ⟶ Space κ d, IsIso g ∧ IsLinear (𝟙 _) g ∧
    ∀ y, IsVector (φ ≫ Space.π κ d) z y → y ≫ φ ≫ g = y ≫ ψ

def Spread (d : ℕ) {k : CharactersWithLocalConditions.Fld} {v : HeightOneSpectrum (𝓞 k)} {Z : Scheme.{0}} (g : Z ⟶ Sp (UnitarySimilitudeShimura.LocalizedIntegers v)) : Prop := IsProjective g ∧
  ∃ (φ : Z ⟶ Space (UnitarySimilitudeShimura.LocalizedIntegers v) d) (V : (Space (UnitarySimilitudeShimura.LocalizedIntegers v) d).Opens), φ ≫ Space.π _ d = g ∧ IsFinite φ ∧ Etale (φ ∣_ V) ∧
    (∃ p ∈ V, Space.π _ d p = IsLocalRing.closedPoint (UnitarySimilitudeShimura.LocalizedIntegers v)) ∧
    Dense (((pullback.fst g (spectrumMap₂ (UnitarySimilitudeShimura.LocalizedIntegers.toQ v)) ≫ φ) ⁻¹ᵁ V : (UnitarySimilitudeShimura.bc g (UnitarySimilitudeShimura.LocalizedIntegers.toQ v)).Opens) : Set (UnitarySimilitudeShimura.bc g (UnitarySimilitudeShimura.LocalizedIntegers.toQ v)))

def Extends {k : CharactersWithLocalConditions.Fld} {X : Scheme.{0}} {d : ℕ} {f : X ⟶ Spec (.of k)} (c : Correspondence d f) (v : HeightOneSpectrum (𝓞 k)) : Prop :=
  ∃ (Y Z : Scheme.{0}) (f₀ : Y ⟶ Sp (UnitarySimilitudeShimura.LocalizedIntegers v)) (g₀ : Z ⟶ Sp (UnitarySimilitudeShimura.LocalizedIntegers v)) (p : X ⟶ Y) (q : c.Z ⟶ Z) (a b : Z ⟶ Y), IsVariety d f₀ ∧ Spread d f₀ ∧ Spread d g₀ ∧
    IsPullback p f f₀ (spectrumMap₂ (UnitarySimilitudeShimura.LocalizedIntegers.toK v)) ∧ IsPullback q c.g g₀ (spectrumMap₂ (UnitarySimilitudeShimura.LocalizedIntegers.toK v)) ∧ a ≫ f₀ = g₀ ∧ b ≫ f₀ = g₀ ∧ q ≫ a = c.a ≫ p ∧ q ≫ b = c.b ≫ p

def St_model : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ) (c : Correspondence d f),
  IsVariety d f → ∀ᶠ v in cofinite, Extends c v

end MainClauses.ArithmeticGeometry.Chow
