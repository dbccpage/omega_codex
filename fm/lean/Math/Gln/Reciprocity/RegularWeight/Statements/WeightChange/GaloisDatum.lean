import Gln.Reciprocity.RegularWeight.Statements.WeightChange.OneParameterDatum
import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.AutomorphicDatum
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.PatchedFunctors
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.LocalFamily
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight
namespace T

def GalDOf : Prop := ∀ {l : ℕ} [Fact l.Prime] (E : Cf l) (m q k : ℕ) (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ)
  (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (Dn : ℕ → Set G) (A Δ Tp : Type) [CommRing A] [IsLocalRing A]
  [Algebra (OE E) A] [Monoid Δ] [One Tp] (Wt : Type) (V : Wt → ProfiniteCoefficientModule A Δ) (J : Wt → Ideal D.R₀.R)
  (Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop) (x₀ : (ℕ → G) → Ql l) (r : ℕ)
  (W : OneParameterSetting E m q k D U ex Q Dn A Δ Tp Wt V J Ref x₀ r) (𝒜' : AutDat E m q k D U ex Q Dn A Δ Tp Wt V J Ref x₀)
  (ε₀ : ℝ),
  let α' : MvPolynomial (HeckePolynomialVariable Dn m Tp) A →+* 𝒜'.𝔇.Tr l := MvPolynomial.eval₂Hom (𝒜'.𝔇.alg l)
    (Sum.elim (fun x : {γ : ℕ → G // ∀ n, γ n ∈ Dn n} × Fin m => 𝒜'.Th x.1.1 x.2) (𝒜'.𝔇.utT l))
  W.𝒜 = { 𝔇 := 𝒜'.𝔇, t := 𝒜'.t, u := 𝒜'.u, 𝒦 := 𝒜'.𝒦, η := 𝒜'.η, X := 𝒜'.X, g := 𝒜'.g, Th := 𝒜'.Th } →
  0 < ε₀ → ε₀ < 1 → T.ConeSup → T.LatIso →
  (∀ a b c, 𝒜'.𝒦.Ses a b c ↔ ProfiniteCoefficientModule.ShortExactExists a b c) →
  (∀ (x : A) (C : ProfiniteCoefficientModule A Δ), (∀ v : C.X, x • v = 0) → ∀ j (v : 𝒜'.𝒦.K j C), 𝒜'.𝔇.alg l x • v = 0) →
  (∀ a b c, 𝒜'.𝒦₀.Ses a b c ↔ ProfiniteCoefficientModule.ShortExactExists a b c) →
  (∀ (x : A) (C : ProfiniteCoefficientModule A Δ), (∀ v : C.X, x • v = 0) → ∀ j (v : 𝒜'.𝒦₀.K j C), 𝒜'.𝔇.alg l x • v = 0) →
  (∀ e ∈ W.L.Cls, LatIn l (W.L.Vc e) (V (W.μc e))) →
  (∀ (γ : ℕ → G) (e : ℕ), m ≤ e → (∀ n, γ n ∈ Dn n) → ∀ z : 𝒜'.𝔇.Tr l →+* Ql l,
    (∀ o : OE E, z (𝒜'.𝔇.alg l (algebraMap (OE E) A o)) = (o : Ql l)) → z (𝒜'.Th γ e) = 𝒜'.th₀ γ e) →
  (∀ (s : Fin 2) (c' : ℕ) (ξ : OPt W.𝓔), W.c - W.b ≤ c' → ξ ∈ W.DiagonalGaloisPoints s c' →
    (∀ i b, ‖((ξ (W.aE (𝒜'.η i b)) : OE E) : Ql l)‖ ≤ 𝒜'.rad ε₀) ∧
    ∀ (γ : {γ : ℕ → G // ∀ n, γ n ∈ Dn n}) (e : Fin m),
      ‖((ξ (W.β (MvPolynomial.X (Sum.inl (γ, e)))) : OE E) : Ql l) - 𝒜'.th₀ γ.1 e‖ ≤ 𝒜'.rad ε₀) →
  (∀ (s : Fin 2) (c' : ℕ) (ξ : OPt W.𝓔), W.c - W.b ≤ c' → ξ ∈ W.DiagonalGaloisPoints s c' → ∃ ε₁ > (0 : ℝ),
    ∀ z : 𝒜'.𝔇.Tr l →+* Ql l, (∀ o : OE E, z (𝒜'.𝔇.alg l (algebraMap (OE E) A o)) = (o : Ql l)) →
      (∃ (M : ProfiniteCoefficientModule A Δ) (j : ℕ), ∀ f : 𝒜'.𝔇.Tr l, (∀ v : 𝒜'.𝒦₀.K j M, f • v = 0) → z f = 0) →
      (∀ p : W.PP, ‖z (α' p) - ((ξ (W.β p) : OE E) : Ql l)‖ ≤ ε₁) → ∀ μ, ∃ i, z (𝒜'.gW i μ) ≠ 0) →
  (∀ (s : Fin 2) (c' : ℕ) (ξ : OPt W.𝓔), W.c - W.b ≤ c' → ξ ∈ W.DiagonalGaloisPoints s c' → ∃ ε₃ > (0 : ℝ),
    ∀ e ∈ W.L.Cls, ∀ z : 𝒜'.𝔇.Tr l →+* Ql l, 𝒜'.𝒦.Sup (RingHom.ker z) (W.L.Vc e) →
      (∀ o : OE E, z (𝒜'.𝔇.alg l (algebraMap (OE E) A o)) = (o : Ql l)) →
      (∀ p : W.PP, ‖z (α' p) - ((ξ (W.β p) : OE E) : Ql l)‖ ≤ ε₃) →
      MvPolynomial.eval₂ (algebraMap (OE E) (Ql l)) (fun s => z (𝒜'.𝔇.utT l s)) (𝒜'.dlP (W.μc e)) ≠ 0) →
  (∀ (s : Fin 2) (c' : ℕ) (ξ : OPt W.𝓔), W.c - W.b ≤ c' → ξ ∈ W.DiagonalGaloisPoints s c' → ∃ ε₂ > (0 : ℝ),
    ∀ e ∈ W.L.Cls, ∀ (z : 𝒜'.𝔇.Tr l →+* Ql l) (y : Pt D.R₀), 𝒜'.𝒦.Sup (RingHom.ker z) (W.L.Vc e) →
      (∀ o : OE E, z (𝒜'.𝔇.alg l (algebraMap (OE E) A o)) = (o : Ql l)) →
      (∀ p : W.PP, ‖z (α' p) - ((ξ (W.β p) : OE E) : Ql l)‖ ≤ ε₂) →
      GalPtY { D with J := J (W.μc e) } U ex Q Dn ε₀ (fun i b => z (𝒜'.𝔇.alg l (𝒜'.η i b)))
        (fun γ => z (𝒜'.X γ)) (fun γ i => z (𝒜'.Th γ i)) y →
      Ref (W.μc e) y (fun t => z (𝒜'.𝔇.utT l t))) →
  ∀ (s : Fin 2) (c' : ℕ) (ξ : OPt W.𝓔), W.c - W.b ≤ c' → ξ ∈ W.DiagonalGaloisPoints s c' → ∃ ε' > (0 : ℝ),
    ∀ e ∈ W.L.Cls, ∀ z : W.𝒜.𝔇.Tr l →+* Ql l, W.𝒜.𝒦.Sup (RingHom.ker z) (W.L.Vc e) → z W.𝒜.g ≠ 0 →
      (∀ o : OE E, z (W.𝒜.𝔇.alg l (algebraMap (OE E) A o)) = (o : Ql l)) →
      (∀ p : W.PP, ‖z (W.α p) - ((ξ (W.β p) : OE E) : Ql l)‖ ≤ ε') →
      ∃ y : Pt D.R₀, GalPtY { D with J := J (W.μc e) } U ex Q Dn ε₀ (fun i b => z (W.𝒜.𝔇.alg l (W.𝒜.η i b)))
        (fun γ => z (W.𝒜.X γ)) (fun γ i => z (W.𝒜.Th γ i)) y ∧ Ref (W.μc e) y (fun t => z (W.𝒜.𝔇.utT l t))

def TestSequenceGenericNear : Prop := ∀ {l : ℕ} [Fact l.Prime] (E : Cf l) (m q k : ℕ) (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ)
  (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (Dn : ℕ → Set G) (A Δ Tp : Type) [CommRing A] [IsLocalRing A]
  [Algebra (OE E) A] [Monoid Δ] [One Tp] (Wt : Type) (V : Wt → ProfiniteCoefficientModule A Δ) (J : Wt → Ideal D.R₀.R)
  (Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop) (x₀ : (ℕ → G) → Ql l) (r : ℕ)
  (W : OneParameterSetting E m q k D U ex Q Dn A Δ Tp Wt V J Ref x₀ r) (𝒜' : AutDat E m q k D U ex Q Dn A Δ Tp Wt V J Ref x₀),
  let α' : MvPolynomial (HeckePolynomialVariable Dn m Tp) A →+* 𝒜'.𝔇.Tr l := MvPolynomial.eval₂Hom (𝒜'.𝔇.alg l)
    (Sum.elim (fun x : {γ : ℕ → G // ∀ n, γ n ∈ Dn n} × Fin m => 𝒜'.Th x.1.1 x.2) (𝒜'.𝔇.utT l))
  0 < m →
  (∀ (γ : ℕ → G) (e : ℕ), m ≤ e → (∀ n, γ n ∈ Dn n) → ∀ z : 𝒜'.𝔇.Tr l →+* Ql l,
    (∀ o : OE E, z (𝒜'.𝔇.alg l (algebraMap (OE E) A o)) = (o : Ql l)) → z (𝒜'.Th γ e) = if e = m then 1 else 0) →
  (∀ (s : Fin 2) (c' : ℕ) (ξ : OPt W.𝓔), W.c - W.b ≤ c' → ξ ∈ W.DiagonalGaloisPoints s c' →
    ∃ (i : 𝒜'.Ig) (κ : ℝ), 0 < κ ∧ 𝒜'.qL i ≠ 0 ∧ (∀ e, 1 ≤ e → e ≤ 2 * m → 𝒜'.qL i ^ e ≠ 1) ∧
      ∀ α : Fin 𝒜'.dL → Fin m → Ql l,
        (∀ c (e : Fin m), ((ξ (W.β (MvPolynomial.X (Sum.inl (⟨𝒜'.γg i c, 𝒜'.γg_mem i c⟩, e)))) : OE E) : Ql l) =
          (∏ s, (Polynomial.X - Polynomial.C (α c s))).coeff e) →
        (∀ c s, κ ≤ ‖α c s‖) ∧ (∀ c s s', κ ≤ ‖α c s - 𝒜'.qL i * α c s'‖) ∧
        ∀ c s s' (e : ℤ), κ ≤ ‖α c s * α (𝒜'.cc c) s' - 𝒜'.qL i ^ e‖) →
  ∀ (s : Fin 2) (c' : ℕ) (ξ : OPt W.𝓔), W.c - W.b ≤ c' → ξ ∈ W.DiagonalGaloisPoints s c' → ∃ ε₁ > (0 : ℝ),
    ∀ z : 𝒜'.𝔇.Tr l →+* Ql l, (∀ o : OE E, z (𝒜'.𝔇.alg l (algebraMap (OE E) A o)) = (o : Ql l)) →
      (∃ (M : ProfiniteCoefficientModule A Δ) (j : ℕ), ∀ f : 𝒜'.𝔇.Tr l, (∀ v : 𝒜'.𝒦₀.K j M, f • v = 0) → z f = 0) →
      (∀ p, ‖z (α' p) - ((ξ (W.β p) : OE E) : Ql l)‖ ≤ ε₁) → ∀ μ, ∃ i, z (𝒜'.gW i μ) ≠ 0

def FixGalOf : Prop := ∀ {l : ℕ} [Fact l.Prime] (E : Cf l) (m q k : ℕ) (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ)
  (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (Dn : ℕ → Set G) (A Δ Tp : Type) [CommRing A] [IsLocalRing A]
  [Algebra (OE E) A] [Monoid Δ] [One Tp] (Wt : Type) (V : Wt → ProfiniteCoefficientModule A Δ) (J : Wt → Ideal D.R₀.R)
  (Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop) (x₀ : (ℕ → G) → Ql l)
  (F : FixedWeightSetting E m q k D U A Δ Tp) (𝒜' : AutDat E m q k D U ex Q Dn A Δ Tp Wt V J Ref x₀) (μ₀ : Wt) (ε₀ : ℝ)
  (z₀ : 𝒜'.𝔇.Tr l →+* Ql l) (v₀ : MvPolynomial (HeckePolynomialVariable Dn m Tp) F.S.R → Ql l),
  let α'' : MvPolynomial (HeckePolynomialVariable Dn m Tp) F.S.R →+* 𝒜'.𝔇.Tr l := MvPolynomial.eval₂Hom ((𝒜'.𝔇.alg l).comp (F.sA : F.S.R →+* A))
    (Sum.elim (fun x : {γ : ℕ → G // ∀ n, γ n ∈ Dn n} × Fin m => 𝒜'.Th x.1.1 x.2) (𝒜'.𝔇.utT l))
  F.𝒜 = { 𝔇 := 𝒜'.𝔇, t := 𝒜'.t, u := 𝒜'.u, 𝒦 := 𝒜'.𝒦₀, η := 𝒜'.η, X := 𝒜'.X, g := 𝒜'.g, Th := 𝒜'.Th } →
  (∀ p, v₀ p = z₀ (α'' p)) → (∀ i b, F.sA (F.ηS i b) = 𝒜'.η i b) → 0 < ε₀ → ε₀ < 1 → T.LatIso → F.J' = J μ₀ →
  (∀ a b c, 𝒜'.𝒦₀.Ses a b c ↔ ProfiniteCoefficientModule.ShortExactExists a b c) →
  (∀ (x : A) (C : ProfiniteCoefficientModule A Δ), (∀ v : C.X, x • v = 0) → ∀ j (v : 𝒜'.𝒦₀.K j C), 𝒜'.𝔇.alg l x • v = 0) →
  LatIn l F.V (V μ₀) →
  (∀ o : OE E, z₀ (𝒜'.𝔇.alg l (algebraMap (OE E) A o)) = (o : Ql l)) →
  (∀ (γ : ℕ → G) (e : ℕ), m ≤ e → (∀ n, γ n ∈ Dn n) → ∀ z : 𝒜'.𝔇.Tr l →+* Ql l,
    (∀ o : OE E, z (𝒜'.𝔇.alg l (algebraMap (OE E) A o)) = (o : Ql l)) → z (𝒜'.Th γ e) = 𝒜'.th₀ γ e) →
  (∀ i b, ‖z₀ (𝒜'.𝔇.alg l (𝒜'.η i b))‖ ≤ 𝒜'.rad ε₀) →
  (∀ (γ : ℕ → G), (∀ n, γ n ∈ Dn n) → ∀ e < m, ‖z₀ (𝒜'.Th γ e) - 𝒜'.th₀ γ e‖ ≤ 𝒜'.rad ε₀) →
  (∃ ε₁ > (0 : ℝ), ∀ z : 𝒜'.𝔇.Tr l →+* Ql l, 𝒜'.𝒦₀.Sup (RingHom.ker z) F.V →
    (∀ o : OE E, z (𝒜'.𝔇.alg l (algebraMap (OE E) A o)) = (o : Ql l)) →
    (∀ p, ‖z (α'' p) - z₀ (α'' p)‖ ≤ ε₁) →
    (∃ i, z (𝒜'.gW i μ₀) ≠ 0) ∧
      MvPolynomial.eval₂ (algebraMap (OE E) (Ql l)) (fun s => z (𝒜'.𝔇.utT l s)) (𝒜'.dlP μ₀) ≠ 0) →
  ∃ ε' > (0 : ℝ), ∀ z : F.𝒜.𝔇.Tr l →+* Ql l, F.𝒜.𝒦.Sup (RingHom.ker z) F.V → z F.𝒜.g ≠ 0 →
    (∀ o : OE E, z (F.𝒜.𝔇.alg l (algebraMap (OE E) A o)) = (o : Ql l)) →
    (∀ p, ‖z (F.α Dn p) - v₀ p‖ ≤ ε') →
    ∃ y : Pt D.R₀, GalPtY { D with J := F.J' } U ex Q Dn ε₀ (fun i b => z (F.𝒜.𝔇.alg l (F.𝒜.η i b)))
      (fun γ => z (F.𝒜.X γ)) (fun γ i => z (F.𝒜.Th γ i)) y

def HeckeSurjectivityOfLevelwise : Prop := ∀ {l : ℕ} [Fact l.Prime] (E : Cf l) (m q k : ℕ) (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ)
  (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (Dn : ℕ → Set G) (A Δ Tp : Type) [CommRing A] [IsLocalRing A]
  [Algebra (OE E) A] [Monoid Δ] [One Tp] (Wt : Type) (V : Wt → ProfiniteCoefficientModule A Δ) (J : Wt → Ideal D.R₀.R)
  (Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop) (x₀ : (ℕ → G) → Ql l) (r : ℕ)
  (W : OneParameterSetting E m q k D U ex Q Dn A Δ Tp Wt V J Ref x₀ r) (thn : ∀ n, G → ℕ → W.𝒜.𝔇.H n),
  T.GeneratorSequencesSurject → 0 < m → IsNoetherianRing A → Finite (A ⧸ IsLocalRing.maximalIdeal A) →
  IsAdicComplete (IsLocalRing.maximalIdeal A) A → ((l : ℕ) : A) ∈ IsLocalRing.maximalIdeal A →
  W.𝒜.𝔇.I = IsLocalRing.maximalIdeal A → (∀ n, (Dn n).Nonempty) → IsAnchoredToCones W.𝒜.𝔇 W.𝒜.t W.𝒜.u l W.𝒜.𝒦 →
  (∀ (γ : ℕ → G) (e : ℕ), (∀ n, γ n ∈ Dn n) →
    W.𝒜.Th γ e = algebraMap (∀ n, W.𝒜.𝔇.H n) (W.𝒜.𝔇.Tr l) (fun n => thn n (γ n) e)) →
  (∀ n (h : W.𝒜.𝔇.H n),
    let S : Set (W.𝒜.𝔇.H n) := {x | ∃ γ ∈ Dn n, ∃ e < m, x = thn n γ e} ∪ Set.range (fun j => W.𝒜.𝔇.ut n (W.tY j))
    ∃ h' ∈ Subring.closure (Set.range (W.𝒜.𝔇.s n) ∪ S ∪ {y | ∃ x ∈ S, x * y = 1}), ∀ (a : FiniteCoefficientModule A Δ),
      (W.𝒜.𝔇.I ^ W.𝒜.𝔇.κ n • ⊤ : Submodule A a.X) = ⊥ → ∀ j (v : (W.𝒜.𝔇.D n a).X j), h • v = h' • v) →
  (∀ t, ∃ e : Fin W.nY → ℕ, ∀ n (a : FiniteCoefficientModule A Δ) j (v : (W.𝒜.𝔇.D n a).X j),
    W.𝒜.𝔇.ut n t • v = (∏ i, W.𝒜.𝔇.ut n (W.tY i) ^ e i) • v) →
  (∀ (M : ProfiniteCoefficientModule A Δ), (M = W.L.V₀ ∨ M = W.L.V₁ ∨ ∃ (j : ℕ) (a' : Fin j → A), (∀ i, a' i ∈ W.L.Adm) ∧ M = W.L.Dp j a') →
    ∀ j, ∃ (s : Finset (Pk.FiniteSlopeCohomologyLimit W.𝒜.𝔇 W.𝒜.t W.𝒜.u M j)) (c : ℕ), ∀ x, ∃ coef : Pk.FiniteSlopeCohomologyLimit W.𝒜.𝔇 W.𝒜.t W.𝒜.u M j → A,
      (((l : ℕ) : ∀ n, W.𝒜.𝔇.H n) ^ c) • x = ∑ y ∈ s, (RingHom.pi W.𝒜.𝔇.s) (coef y) • y) →
  (∀ (M₁ M₂ : ProfiniteCoefficientModule A Δ),
    (M₁ = W.L.V₀ ∨ M₁ = W.L.V₁ ∨ ∃ (j : ℕ) (a' : Fin j → A), (∀ i, a' i ∈ W.L.Adm) ∧ M₁ = W.L.Dp j a') →
    (M₂ = W.L.V₀ ∨ M₂ = W.L.V₁ ∨ ∃ (j : ℕ) (a' : Fin j → A), (∀ i, a' i ∈ W.L.Adm) ∧ M₂ = W.L.Dp j a') →
    ∀ f : W.𝒜.𝔇.Tr l, ∃ (g : W.PP) (n : ℕ), (∀ j (v : W.𝒜.𝒦.K j M₁), (((l : ℕ) : W.𝒜.𝔇.Tr l) ^ n * f - W.α g) • v = 0) ∧
      ∀ j (v : W.𝒜.𝒦.K j M₂), (((l : ℕ) : W.𝒜.𝔇.Tr l) ^ n * f - W.α g) • v = 0) ∧
  ∀ (j : ℕ) (a' : Fin j → A), (∀ i, a' i ∈ W.L.Adm) → ∃ s : Finset W.PP, ∀ g : W.PP, ∃ c : W.PP → A,
    ∀ i (v : W.𝒜.𝒦.K i (W.L.Dp j a')), W.α (g - ∑ x ∈ s, MvPolynomial.C (c x) * x) • v = 0
end T
end ChangeOfWeight
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight
def FactorsThroughGaloisLevels {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} (Z : PatchedRingCoordinates D q k) (F : ℕ → Fld) : Prop :=
  ∀ γ γ', IsSequenceInSubgroup (Gal D.F) γ → IsSequenceInSubgroup (Gal D.F) γ' → (∀ n, (γ n)⁻¹ * γ' n ∈ Gal (F n)) → Z.r γ = Z.r γ'
namespace T
def TestSequenceMargin : Prop := ∀ {l : ℕ} [Fact l.Prime] (E : Cf l) (m q k : ℕ) (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ)
  (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (Dn : ℕ → Set G) (A Δ Tp : Type) [CommRing A] [IsLocalRing A]
  [Algebra (OE E) A] [Monoid Δ] [One Tp] (Wt : Type) (V : Wt → ProfiniteCoefficientModule A Δ) (J : Wt → Ideal D.R₀.R)
  (Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop) (x₀ : (ℕ → G) → Ql l) (r : ℕ)
  (W : OneParameterSetting E m q k D U ex Q Dn A Δ Tp Wt V J Ref x₀ r) (𝒜' : AutDat E m q k D U ex Q Dn A Δ Tp Wt V J Ref x₀)
  (F : ℕ → Fld) (i : 𝒜'.Ig) (g : Fin 𝒜'.dL → G) (β : Fin 2 → Fin 𝒜'.dL → Fin m → Ql l) (κ : ℝ),
  D.Ok → W.Z.A U → W.g'.comp W.Z.f = W.f'.comp W.ιR → Gal D.L ≤ Gal D.F → (∀ n, Dn n ⊆ Gal D.L) → FactorsThroughGaloisLevels W.Z F →
  (∀ c, g c ∈ Gal D.L ∧ ∀ n, (g c)⁻¹ * 𝒜'.γg i c n ∈ Gal (F n)) →
  (∀ s c, ∃ (P : D.T) (τ : G), τ ∈ Gal D.F ∧ τ * g c * τ⁻¹ ∈ dgp D.F D.T D.c (Sum.inl P) ∧
    let M := ((D.ρ (Sum.inl P) (τ * g c * τ⁻¹)).map ((W.dg s).comp W.ιR)).map ((↑) : OE E → Ql l)
    (if τ ∈ Gal D.L then M.toBlocks₁₁ else M.toBlocks₂₂).charpoly = ∏ j, (Polynomial.X - Polynomial.C (β s c j))) →
  0 < κ → 𝒜'.qL i ≠ 0 → (∀ e, 1 ≤ e → e ≤ 2 * m → 𝒜'.qL i ^ e ≠ 1) →
  (∀ s, (∀ c j, κ ≤ ‖β s c j‖) ∧ (∀ c j j', κ ≤ ‖β s c j - 𝒜'.qL i * β s c j'‖) ∧
    ∀ c j j' (e : ℤ), κ ≤ ‖β s c j * β s (𝒜'.cc c) j' - 𝒜'.qL i ^ e‖) →
  ∀ (s : Fin 2) (c' : ℕ) (ξ : OPt W.𝓔), W.c - W.b ≤ c' → ξ ∈ W.DiagonalGaloisPoints s c' →
    ∃ (i : 𝒜'.Ig) (κ : ℝ), 0 < κ ∧ 𝒜'.qL i ≠ 0 ∧ (∀ e, 1 ≤ e → e ≤ 2 * m → 𝒜'.qL i ^ e ≠ 1) ∧
      ∀ α : Fin 𝒜'.dL → Fin m → Ql l,
        (∀ c (e : Fin m), ((ξ (W.β (MvPolynomial.X (Sum.inl (⟨𝒜'.γg i c, 𝒜'.γg_mem i c⟩, e)))) : OE E) : Ql l) =
          (∏ s, (Polynomial.X - Polynomial.C (α c s))).coeff e) →
        (∀ c s, κ ≤ ‖α c s‖) ∧ (∀ c s s', κ ≤ ‖α c s - 𝒜'.qL i * α c s'‖) ∧
        ∀ c s s' (e : ℤ), κ ≤ ‖α c s * α (𝒜'.cc c) s' - 𝒜'.qL i ^ e‖
end T
end ChangeOfWeight
end
end
