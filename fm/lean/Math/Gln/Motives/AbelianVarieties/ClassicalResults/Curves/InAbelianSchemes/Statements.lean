import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.InAbelianSchemes.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open ShtukaTheory.Abelian Matrix Filter Topology MvPolynomial Pre
open AppellHumbert₂ (E Period Principal)
open Curves (Generic' Reduces' Poles' Analytic' RankLE HasCurves')
open scoped LaurentSeries PowerSeries Polynomial TensorProduct

structure HomogeneousNullstellensatzInFamily : Prop where
  near {R K σ ι : Type} [CommRing R] [Field K] [IsAlgClosed K] [Fintype σ] (φ : R →+* K) (F : ι → MvPolynomial σ R) :
    (∀ a, ∃ e, (F a).IsHomogeneous e) → (∀ p : σ → K, p ≠ 0 → ∃ a, eval₂ φ p (F a) ≠ 0) →
    ∃ (f : R) (m : ℕ), φ f ≠ 0 ∧ ∀ i, C f * X i ^ m ∈ Ideal.span (Set.range F)
  all {R σ ι : Type} [CommRing R] [Fintype σ] (F : ι → MvPolynomial σ R) :
    (∀ (K : Type) [Field K] (φ : R →+* K) (p : σ → K), p ≠ 0 → ∃ a, eval₂ φ p (F a) ≠ 0) →
    ∃ m : ℕ, ∀ i, X i ^ m ∈ Ideal.span (Set.range F)
  coeff {R σ ι : Type} [CommRing R] (F : ι → MvPolynomial σ R) (e : ι → ℕ) (H : MvPolynomial σ R) (m : ℕ) :
    (∀ a, (F a).IsHomogeneous (e a)) → H.IsHomogeneous m → H ∈ Ideal.span (Set.range F) →
    ∃ c : ι →₀ MvPolynomial σ R, (∀ a, (c a).IsHomogeneous (m - e a) ∧ (m < e a → c a = 0)) ∧ H = c.sum fun a x => x * F a

def IsDer {K B : Type} [Field K] [CommRing B] [Algebra K B] (χ : B →ₐ[K] K) (D : B →ₗ[K] K) : Prop :=
  ∀ a b, D (a * b) = χ a * D b + χ b * D a

def LGenericSmooth : Prop := ∀ (K B σ : Type) [Field K] [CharZero K] [CommRing B] [Algebra K B] [Algebra.Smooth K B] [Fintype σ]
  (x : σ → B), ∃ h : MvPolynomial σ K, h ≠ 0 ∧ ∀ χ : B →ₐ[K] K, eval (χ ∘ x) h ≠ 0 → ∀ w : σ → K, ∃ D, IsDer χ D ∧ D ∘ x = w

def LAffineBertini : Prop := ∀ (K B L ι : Type) [Field K] [CharZero K] [CommRing B] [Algebra K B] [Algebra.Smooth K B] [Fintype L]
  [Fintype ι] (f : L → ι → B), (∀ l, Ideal.span (Set.range (f l)) = ⊤) → ∃ h : MvPolynomial (L × ι) K, h ≠ 0 ∧
    ∀ c : L × ι → K, eval c h ≠ 0 → ∀ χ : B →ₐ[K] K, (∀ l, χ (∑ i, c (l, i) • f l i) = 0) →
      ∀ w : L → K, ∃ D, IsDer χ D ∧ ∀ l, D (∑ i, c (l, i) • f l i) = w l

def LJacobi : Prop := ∀ (S A κ : Type) [CommRing S] [CommRing A] [Algebra S A] [Algebra.Smooth S A] [Fintype κ] (t : κ → A),
  (∀ (K : Type) [Field K] [Algebra A K] [Algebra S K] [IsScalarTower S A K],
    Function.Bijective fun (D : Derivation S A K) k => D (t k)) → (aeval (R := S) t).toRingHom.Etale

def LNakayama : Prop := ∀ (K A κ : Type) [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A] [Fintype κ] (t : κ → A) (h : A),
  (aeval (R := K) t).toRingHom.Finite → h - 1 ∈ Ideal.span (Set.range t) →
  (aeval (R := K) fun k => algebraMap A (Localization.Away h) (t k)).toRingHom.Etale →
  Finite {χ : A →ₐ[K] K // ∀ k, χ (t k) = 0} ∧ ∀ u : Fin (Nat.card {χ : A →ₐ[K] K // ∀ k, χ (t k) = 0} + 1) → A,
    ∃ P : _ → MvPolynomial κ K, P ≠ 0 ∧ ∑ i, aeval t (P i) * u i = 0

structure Expansions {K A L : Type} [Field K] [CommRing A] [Algebra K A] (x : Option L → A) (D : ℕ)
    (b : Fin D → A →+* MvPowerSeries L K⸨X⸩) : Prop where
  inj : Function.Injective b
  const (i c) : b i (algebraMap K A c) = MvPowerSeries.C (HahnSeries.C c)
  t (i) : b i (x none) = MvPowerSeries.C (HahnSeries.single (-1) 1)
  u (i l) : b i (x (some l)) = MvPowerSeries.C (HahnSeries.single (-1) 1) * MvPowerSeries.X l
  bounded (i f) : ∃ k : ℤ, ∀ m, ∀ j < k, (MvPowerSeries.coeff m (b i f)).coeff j = 0
  rank (u : Fin (D + 1) → A) : ∃ P : _ → MvPolynomial (Option L) K, P ≠ 0 ∧ ∑ i, aeval x (P i) * u i = 0

def LinePreimageConnected : Prop := ∀ (K A L : Type) [Field K] [CommRing A] [IsDomain A] [Algebra K A] [Fintype L] (x : Option L → A) (D : ℕ) b,
  (aeval (R := K) x).toRingHom.Finite → 0 < D → Expansions (K := K) x D b → ∀ e : A,
  e * e - e ∈ Ideal.span (Set.range (x ∘ some)) → e ∈ Ideal.span (Set.range (x ∘ some)) ∨ e - 1 ∈ Ideal.span (Set.range (x ∘ some))

def LSmoothDomain : Prop := ∀ (K B : Type) [Field K] [CommRing B] [Nontrivial B] [Algebra K B] [Algebra.Smooth K B],
  (∀ e : B, e * e = e → e = 0 ∨ e = 1) → IsDomain B

def LValuation : Prop := ∀ p v, IsPrimeOver p v → ValuationRing (integers v) ∧ IsFractionRing (integers v) Qbar ∧
  (∀ N : ℕ, ¬ p ∣ N → IsUnit (N : integers v)) ∧ ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (ρ : integers v →+* k),
    Function.Surjective ρ ∧ IsLocalHom ρ ∧ ∀ a, ρ a = 0 ↔ v a < 1

def LExpansionPrinciple : Prop := ∀ p v, IsPrimeOver p v → ∀ (B : Type) [CommRing B] [IsDomain B] [Algebra (integers v) B]
  [Algebra.Smooth (integers v) B] (t : B) (b : B →ₐ[integers v] (integers v)⟦X⟧), b t = .X →
  (Polynomial.aeval (R := integers v) t).toRingHom.Finite →
  ((Ideal.span {a : integers v | v a < 1}).map (algebraMap _ B)).IsPrime → ∀ (f : B) (c : integers v), c ≠ 0 →
  (∀ m, c ∣ (b f).coeff m) → algebraMap _ B c ∣ f

def LCramer : Prop := ∀ (R K ι κ : Type) [CommRing R] [Field K] [Fintype κ] (a : ι → κ → R) (c : κ → R) (φ₀ : R →+* K),
  (∃ q : κ → K, (Matrix.of a).map φ₀ *ᵥ q = 0 ∧ (φ₀ ∘ c) ⬝ᵥ q ≠ 0) → ∃ (f : R) (q : κ → R), φ₀ f ≠ 0 ∧ φ₀ (c ⬝ᵥ q) ≠ 0 ∧
    ∀ φ : R →+* K, φ f ≠ 0 → Module.finrank K (LinearMap.ker ((Matrix.of a).map φ₀).mulVecLin) ≤
      Module.finrank K (LinearMap.ker ((Matrix.of a).map φ).mulVecLin) → (Matrix.of a).map φ *ᵥ (φ ∘ q) = 0

variable {R : Type} [CommRing R] {n : ℕ} (M : Pre R n) (g : ℕ)

structure RepBasic : Prop where
  nonempty {S L : Type} [CommRing S] (φ : R →+* S) (l) (μ : L → V n R) (N : ℕ) : IsUnit (N : S) → Nonempty (M.Rep φ l μ N)
  one {S L : Type} [CommRing S] {φ : R →+* S} {l} {μ : L → V n R} (B : M.Rep φ l μ 1) :
    Function.Surjective (aeval (R := S) B.p) ∧ RingHom.ker (aeval (R := S) B.p) =
      (Ideal.span (insert (linearFormPolynomial₂ l - 1) (Set.range M.G ∪ Set.range (linearFormPolynomial₂ ∘ μ)))).map (MvPolynomial.map φ)
  cover {S L : Type} [CommRing S] {φ : R →+* S} {l} {μ : L → V n R} {N N' : ℕ} (m : ℕ) (B : M.Rep φ l μ N) (B' : M.Rep φ l μ N')
    (α : B.B →ₐ[S] B'.B) : N' = N * m → IsUnit (m : S) → M.Maps α.toRingHom B.Q (m • B'.Q) →
    α.toRingHom.Finite ∧ α.toRingHom.Etale ∧ α.toRingHom.FaithfullyFlat
  base {S S' L : Type} [CommRing S] [CommRing S'] [Algebra S S'] {φ : R →+* S} {φ' : R →+* S'} {l} {μ : L → V n R} {N : ℕ}
    (B : M.Rep φ l μ N) (B' : M.Rep φ' l μ N) [Algebra B.B B'.B] [Algebra S B'.B] [IsScalarTower S S' B'.B]
    [IsScalarTower S B.B B'.B] : (algebraMap S S').comp φ = φ' → M.Maps (algebraMap B.B B'.B) B.Q B'.Q →
    Algebra.IsPushout S S' B.B B'.B
  quot {S L : Type} [CommRing S] {φ : R →+* S} {l} {μ : L → V n R} {N : ℕ} (A : M.Rep₀ φ l N) (B : M.Rep φ l μ N)
    (α : A.B →ₐ[S] B.B) : M.Maps α.toRingHom A.Q B.Q →
    Function.Surjective α ∧ RingHom.ker α = Ideal.span (Set.range fun k => A.fn (μ k))
  overlap {S L : Type} [CommRing S] {φ : R →+* S} {l l'} {μ : L → V n R} {N : ℕ} (B : M.Rep φ l μ N) (B' : M.Rep φ l' μ N) :
    ∃ (e : Localization.Away (B.fn l') ≃ₐ[S] Localization.Away (B'.fn l)) (χ : R →+* Localization.Away (B'.fn l)) (Q : M.Pt χ),
      M.Maps (e.toAlgHom.toRingHom.comp (algebraMap B.B _)) B.Q Q ∧ M.Maps (algebraMap B'.B _) B'.Q Q ∧
      ∀ a, e (algebraMap _ _ (B.fn a)) * algebraMap _ _ (B'.fn l) = algebraMap _ _ (B'.fn a)

structure RepSmooth : Prop where
  smooth {S : Type} [CommRing S] {φ : R →+* S} {l} {N : ℕ} (A : M.Rep₀ φ l N) : IsUnit (N : S) → Algebra.Smooth S A.B
  tangent {S T L : Type} [CommRing S] [CommRing T] {φ : R →+* S} {l} {μ : L → V n R} {N : ℕ} (B : M.Rep φ l μ N) [Algebra B.B T]
    [Algebra S T] [IsScalarTower S B.B T] : IsUnit (N : S) → Set.BijOn (fun (D : Derivation S B.B T) i => D (B.p i)) Set.univ
      {v | v ∈ M.tangent ((algebraMap S T).comp φ) (algebraMap B.B T ∘ B.p) ∧ lin ((algebraMap S T).comp φ) l v = 0 ∧
        ∀ k, lin ((algebraMap S T).comp φ) (μ k) v = 0}
  domain {K : Type} [Field K] [IsAlgClosed K] {φ : R →+* K} {l} {N : ℕ} (A : M.Rep₀ φ l N) : NoZeroDivisors A.B
  minors {L : Type} (a b : V n R) (υ : L → V n R) : ∃ (ι : Type) (H : ι → MvPolynomial (Fin (n + 1)) R),
    (∀ j, ∃ e, (H j).IsHomogeneous e) ∧ ∀ (K : Type) [Field K] (φ : R →+* K) p, M.Unram φ a b υ p ↔ ∃ j, eval₂ φ p (H j) ≠ 0

def Bertini : Prop := ∀ (o : V n R) (i₀) (φ : R →+* Qbar), M.Has (0 : M.Pt (RingHom.id R)) o → o i₀ = 1 →
  ∃ (σ τ : V n R) (υ : Fin (g - 1) → V n R), φ (lin (RingHom.id R) σ o) ≠ 0 ∧ lin (RingHom.id R) τ o = 0 ∧
    (∀ k, lin (RingHom.id R) (υ k) o = 0) ∧ M.PencilAt φ σ τ υ

def PencilOpen : Prop := ∀ (φ₀ : R →+* Qbar) (σ τ : V n R) (υ : Fin (g - 1) → V n R), M.PencilAt φ₀ σ τ υ →
  ∃ f, φ₀ f ≠ 0 ∧ ∀ (K : Type) [Field K] (φ : R →+* K), φ f ≠ 0 → M.PencilAt φ σ τ υ

def PencilFinite : Prop := ∀ (σ τ : V n R) (υ : Fin (g - 1) → V n R), M.Pencil σ τ υ → ∀ (S : Type) [CommRing S] (φ : R →+* S) (N : ℕ),
  IsUnit (N : S) → (∀ A : M.Rep₀ φ σ N, (aeval (R := S) (A.tu τ υ)).toRingHom.Finite) ∧
    ∀ B : M.Rep φ σ υ N, (Polynomial.aeval (R := S) (B.fn τ)).toRingHom.Finite ∧
      (aeval (R := S) fun _ : Unit => B.fn τ).toRingHom.Finite

def PencilEtale : Prop := ∀ (σ τ : V n R) (υ : Fin (g - 1) → V n R), M.Pencil σ τ υ → ∀ (S : Type) [CommRing S] (φ : R →+* S) (N : ℕ),
  IsUnit (N : S) → (∀ A : M.Rep₀ φ σ N, ∃ h : A.B, h - 1 ∈ Ideal.span (Set.range (A.tu τ υ)) ∧
      (aeval (R := S) fun k => algebraMap _ (Localization.Away h) (A.tu τ υ k)).toRingHom.Etale) ∧
    ∀ B : M.Rep φ σ υ N, Algebra.Smooth S B.B ∧ ∃ h : B.B, h - 1 ∈ Ideal.span (Set.range fun _ : Unit => B.fn τ) ∧
      (aeval (R := S) fun _ : Unit => algebraMap _ (Localization.Away h) (B.fn τ)).toRingHom.Etale

def PencilExpand : Prop := ∀ (σ τ : V n R) (υ : Fin (g - 1) → V n R), M.Pencil σ τ υ → ∀ (S : Type) [CommRing S] (φ : R →+* S) (N : ℕ),
  IsUnit (N : S) → ∀ (T : Type) [CommRing T],
    (∀ (A : M.Rep₀ φ σ N) (χ : A.B →+* T), (∀ k, χ (A.tu τ υ k) = 0) → ∃ b : A.B →+* MvPowerSeries (Option (Fin (g - 1))) T,
      MvPowerSeries.constantCoeff.comp b = χ ∧ (∀ k, b (A.tu τ υ k) = .X k) ∧ ∀ c, b (algebraMap S _ c) = .C (χ (algebraMap S _ c))) ∧
    ∀ B : M.Rep φ σ υ N, (∀ χ : B.B →+* T, χ (B.fn τ) = 0 → ∃! b : B.B →+* T⟦X⟧,
      PowerSeries.constantCoeff.comp b = χ ∧ b (B.fn τ) = .X ∧ ∀ c, b (algebraMap S _ c) = .C (χ (algebraMap S _ c))) ∧
      ∀ (k : Type) [Field k] (ρ : T →+* k) [IsLocalHom ρ] (α β : B.B →+* T), α.comp (algebraMap S _) = β.comp (algebraMap S _) →
        α (B.fn τ) = 0 → β (B.fn τ) = 0 → ρ.comp α = ρ.comp β → α = β

def PencilCount : Prop := ∀ (s : M.Setup g) (φ₀ : R →+* Qbar), ∃ (f : R) (d : ℕ), φ₀ f ≠ 0 ∧ ∀ φ : R →+* Qbar, φ f ≠ 0 → s.Count φ d

def HasExpansions : Prop := ∀ (s : M.Setup g) (K : Type) [Field K] [IsAlgClosed K] (φ : R →+* K) (N : ℕ), IsUnit (N : K) →
  ∀ A : M.Rep₀ φ s.σ N, ∃ D b, 0 < D ∧ Expansions (K := K) (A.tu s.τ s.υ) D b

def CurveDomain : Prop := ∀ (s : M.Setup g) (K : Type) [Field K] [IsAlgClosed K] (φ : R →+* K) (N : ℕ), IsUnit (N : K) →
  ∀ B : M.Rep φ s.σ s.υ N, IsDomain B.B

def CurveRank : Prop := ∀ (s : M.Setup g) (φ : R →+* Qbar) (d : ℕ), s.Count φ d → (M.poles φ s.σ s.τ s.υ).Finite ∧
  ∀ (B : M.Rep φ s.σ s.υ 1) (u : Fin (d + 1) → B.B), ∃ P : _ → Qbar[X], P ≠ 0 ∧ ∑ i, Polynomial.aeval (B.fn s.τ) (P i) * u i = 0

def HasDelta : Prop := ∀ s : M.Setup g, ∃ δ, s.Delta δ
def HasParameter : Prop := ∀ s : M.Setup g, s.Parameter
def HasRelations : Prop := ∀ s : M.Setup g, s.Relations

variable (ℓ : ℕ) [Fact ℓ.Prime]

def HasLim : Prop := ∀ (s : M.Setup g) (φ : R →+* Qbar), ∃ (A : Type) (_ : CommRing A) (_ : Algebra Qbar A)
  (Q : ℕ → M.Pt ((algebraMap Qbar A).comp φ)) (p : V n A), s.IsLim ℓ φ Q p

def HasReal : Prop := ∀ (s : M.Setup g) (φ : R →+* Qbar) (tor : (HomologyBasisIndex g → ℚ_[ℓ]) →+ M.Pt φ), M.IsTate tor →
  ∃ C : Tower ℓ g (n + 1), Nonempty (s.Real tor C)

def RealLevel : Prop := ∀ (s : M.Setup g) (φ : R →+* Qbar) (tor : (HomologyBasisIndex g → ℚ_[ℓ]) →+ M.Pt φ) C (c : s.Real tor C) (j : ℕ)
  (B : M.Rep φ s.σ s.υ (ℓ ^ j)) (α : B.B →ₐ[Qbar] C.A), M.Maps α.toRingHom B.Q (c.Q j) → α.range = C.level j

def RealGeneric : Prop := ∀ (s : M.Setup g) (φ : R →+* Qbar) (tor : (HomologyBasisIndex g → ℚ_[ℓ]) →+ M.Pt φ) C (_ : s.Real tor C) d δ,
  s.Count φ d → s.Delta δ → Generic' C d (δ.map φ)

def RealModel : Prop := ∀ (s : M.Setup g) p v (φ : R →+* integers v) (ω : R →+* Qbar) (tor : (HomologyBasisIndex g → ℚ_[ℓ]) →+ M.Pt ω) C
  (c : s.Real tor C) (j : ℕ) (B : M.Rep φ s.σ s.υ (ℓ ^ j)), IsPrimeOver p v → p ≠ ℓ → (integers v).subtype.comp φ = ω →
  ∃ α : B.B ≃ₐ[integers v] C.model v j, M.Maps ((C.model v j).val.toRingHom.comp α.toAlgHom.toRingHom) B.Q (c.Q j)

def RealReduces : Prop := ∀ (s : M.Setup g) p v (φ : R →+* integers v) (ω : R →+* Qbar) (tor : (HomologyBasisIndex g → ℚ_[ℓ]) →+ M.Pt ω) C
  (_ : s.Real tor C) (j d : ℕ), IsPrimeOver p v → p ≠ ℓ → (integers v).subtype.comp φ = ω → s.Count ω d → Reduces' C d v j

def RealCongruent : Prop := ∀ (s : M.Setup g) p v (φ φ' : R →+* integers v) (ω ω' : R →+* Qbar)
  (tor : (HomologyBasisIndex g → ℚ_[ℓ]) →+ M.Pt ω) (tor' : (HomologyBasisIndex g → ℚ_[ℓ]) →+ M.Pt ω') C C' (_ : s.Real tor C) (_ : s.Real tor' C') F (j : ℕ)
  (ϖ : integers v), IsPrimeOver p v → p ≠ ℓ → (integers v).subtype.comp φ = ω → (integers v).subtype.comp φ' = ω' →
  M.IsRed φ φ' tor tor' F → v ϖ < 1 → (∀ r, ϖ ∣ φ r - φ' r) →
  ∃ ψ : C'.model v j →ₐ[integers v] C.model v j ⧸ Ideal.span {algebraMap _ (C.model v j) ϖ},
    ∀ (f' : C'.model v j) (f : C.model v j), (f'.1 = C'.t → f.1 = C.t → ψ f' = Ideal.Quotient.mk _ f) ∧
      (ψ f' = Ideal.Quotient.mk _ f → ∀ a, v (C.value a f - C'.value (F *ᵥ a) f') ≤ v ϖ)

def HasInverse : Prop := ∀ (s : M.Setup g) (φ : R →+* ℂ) Ω (u : M.Unif φ Ω), s.Norm u → ∃ γ, s.IsInverse u γ

def Differential : Prop := ∀ (s : M.Setup g) (φ : R →+* ℂ) Ω (u : M.Unif φ Ω) δ γ, s.Delta δ → s.IsInverse u γ →
  ∃ F : Fin g → MvPolynomial (Fin (n + 1)) ℂ, ∀ᶠ t in 𝓝 0, ∀ k,
    δ.eval₂ φ t * deriv γ t k = eval (fun i => u.θ i (γ t) / lin φ s.σ (u.θ · (γ t))) (F k)

def Algebraic : Prop := ∀ (s : M.Setup g) (φ : R →+* Qbar) (tor : (HomologyBasisIndex g → ℚ_[ℓ]) →+ M.Pt φ) C (c : s.Real tor C) (e : Qbar →+* ℂ) Ω
  (u : M.Unif (e.comp φ) Ω) point, c.IsPoint e u point → u.MulAt e → ∀ (j : ℕ) ψ, IsTheta Ω (ℓ ^ j) 1 ψ →
  ∃ (m : ℕ) (a : Fin m → ℂ) (f : Fin m → C.level j), (∀ i, C.PoleLE (f i) 1) ∧
    ∀ z ∈ s.curve u, ψ z / lin (e.comp φ) s.σ (u.θ · z) = ∑ i, a i * point z (f i)

def RealAnalytic : Prop := ∀ (s : M.Setup g) (φ : R →+* Qbar) (tor : (HomologyBasisIndex g → ℚ_[ℓ]) →+ M.Pt φ) C (_ : s.Real tor C)
  (e : Qbar →+* ℂ) Ω (u : M.Unif (e.comp φ) Ω) F δ, s.Norm u → M.IsBetti tor e u F → s.Delta δ → u.MulAt e →
  ∃ T : Analytic' C (δ.map φ) e Ω F, ∀ i z, T.θ i z = s.Y (e.comp φ) (u.θ · z) i

def MulSystem : Prop := ∀ (s : M.Setup g) (φ₀ : R →+* ℂ) (N : ℕ) (κ : Type) [Fintype κ] (m : κ → MvPolynomial (Fin (n + 1)) R) (e : ℕ),
  0 < N → (∀ a, (m a).IsHomogeneous e) → ∃ (f : R) (ι : Type) (a : ι → Fin (n + 1) × κ → R), φ₀ f ≠ 0 ∧
    ∀ (φ : R →+* ℂ) (Ω : Period g) (u : M.Unif φ Ω), φ f ≠ 0 → ∀ q : Fin (n + 1) × κ → ℂ,
      let Q := fun i z => ∑ b, q (i, b) * eval₂ φ (u.θ · z) (m b)
      (Matrix.of a).map φ *ᵥ q = 0 ↔ ∀ i k z, Q i z * u.θ k (N • z) = Q k z * u.θ i (N • z)

def MulForms : Prop := ∀ (s : M.Setup g) (Ω : (R →+* ℂ) → Period g) (u : ∀ φ, M.Unif φ (Ω φ)) (φ₀ : R →+* ℂ) (N : ℕ), 0 < N →
  (∀ φ, s.Norm (u φ)) → ∃ (f : R) (Q : V n (MvPolynomial (Fin (n + 1)) R)), φ₀ f ≠ 0 ∧ (∀ i, (Q i).IsHomogeneous (N ^ 2)) ∧
    ∀ φ : R →+* ℂ, φ f ≠ 0 → ∀ i z, φ f * (u φ).θ i (N • z) = eval₂ φ ((u φ).θ · z) (Q i)

def HasDoubling : Prop := ∀ (s : M.Setup g) (Ω : (R →+* ℂ) → Period g) (u : ∀ φ, M.Unif φ (Ω φ)) (φ₀ : R →+* ℂ),
  (∀ φ, s.Norm (u φ)) → ∃ f : R, φ₀ f ≠ 0 ∧ s.Doubling u f

def All (W : ∀ {R : Type} [CommRing R] {n : ℕ}, Pre R n → ℕ → Prop) : Prop :=
  ∀ (R : Type) [CommRing R] (n g : ℕ) (M : Pre R n), M.IsModel g → W M g

def ModelBaseChange₂ : Prop := All fun {R} _ _ M g => ∀ (R' : Type) [CommRing R'] (ι : R →+* R'), (M.bc ι).IsModel g

def LShrink : Prop := ∀ (g : ℕ) (X : Family ℓ g) (k : Link X) (φ : k.R →+* Qbar),
  ∃ (k' : Ready X) (φ' : k'.R →+* Qbar), φ' ∘ k'.co ∘ some = φ ∘ k.co ∘ some

def LPatch : Prop := ∀ (g : ℕ) (X : Family ℓ g) (k : Ready X),
  ∃ P : Patch X, Curves.Standard' P ∧ P.f = MvPolynomial.map (Int.castRingHom ℚ) k.f

variable {ℓ g} in
theorem hasCurves'_of (h₁ : LShrink ℓ) (h₂ : LPatch ℓ) {X : Family ℓ g} (k : Link X) (hk : k.f = 1) : HasCurves' X := by
  intro x hx
  obtain ⟨φ, rfl⟩ := k.lifts x hx (by simp [hk])
  obtain ⟨k', φ', h⟩ := h₁ g X k φ
  obtain ⟨P, hP, hf⟩ := h₂ g X k'
  refine ⟨P, hP, hx, ?_⟩
  have := congrArg φ' k'.inv
  rw [map_mul, map_one, MvPolynomial.map_aeval] at this
  rw [hf, ← h, show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, aeval_map_algebraMap]
  intro h0
  apply right_ne_zero_of_mul_eq_one this
  rw [← h0, aeval_def, coe_eval₂Hom]
  congr 1
  exact Subsingleton.elim _ _

end AbelianMotives.ClassicalResults₂.Cv
