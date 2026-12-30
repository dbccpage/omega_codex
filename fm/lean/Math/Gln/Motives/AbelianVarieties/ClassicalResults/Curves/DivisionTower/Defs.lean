import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Curves
open ShtukaTheory.Abelian Matrix Polynomial Filter Topology Real
open scoped LaurentSeries

variable {ℓ : ℕ} [Fact ℓ.Prime] {g r : ℕ}

def RankLE (C : Tower ℓ g r) (j D : ℕ) : Prop :=
  ∀ u : Fin (D + 1) → C.level j, ∃ P : Fin (D + 1) → Qbar[X], P ≠ 0 ∧ ∑ i, aeval C.t (P i) * (u i : C.A) = 0

structure Generic' (C : Tower ℓ g r) (d : ℕ) (δ : Qbar[X]) : Prop where
  domain : IsDomain C.A
  taylor_t : C.taylor C.t = .X
  origin (i) : (C.taylor (C.y i)).constantCoeff = 0
  deck_add (a b) : C.deck (a + b) = C.deck a * C.deck b
  exists_level (f) : ∃ j, f ∈ C.level j
  level_zero : C.level 0 = Algebra.adjoin Qbar (Set.range C.y)
  derivation (i) : ∃ f' ∈ C.level 0, C.taylor f' = δ * PowerSeries.derivative (C.taylor (C.y i))
  rank : RankLE C 0 d

def Poles' (C : Tower ℓ g r) (D : ℕ) (v : AbsoluteValue Qbar ℝ) (j : ℕ) : Prop :=
  ∃ b : Fin D → C.A →+* Qbar⸨X⸩, (∀ i, C.IsPole (b i)) ∧ (∀ i n, ∀ f ∈ C.model v j, v ((b i f).coeff n) ≤ 1) ∧
    ∀ i i', i ≠ i' → ∃ f ∈ C.model v j, ∃ k : ℕ, C.PoleLE f k ∧ v ((b i f).coeff (-k) - (b i' f).coeff (-k)) = 1

structure Reduces' (C : Tower ℓ g r) (d : ℕ) (v : AbsoluteValue Qbar ℝ) (j : ℕ) : Prop where
  smooth : Algebra.Smooth (integers v) (C.model v j)
  poles : Poles' C (d * (ℓ ^ j) ^ (2 * g)) v j

structure Analytic' (C : Tower ℓ g r) (δ : Qbar[X]) (e : Qbar →+* ℂ)
    (period : (HomologyBasisIndex g → ℝ) ≃ₗ[ℝ] EuclideanSpace ℂ (Fin g)) (betti : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]) where
  θ : Option (Fin (r + 1)) → EuclideanSpace ℂ (Fin g) → ℂ
  curve : Set (EuclideanSpace ℂ (Fin g))
  point : EuclideanSpace ℂ (Fin g) → C.A →+* ℂ
  γ : ℂ → EuclideanSpace ℂ (Fin g)
  isTheta (i) : IsTheta period 1 1 (θ i)
  θ_zero : θ none 0 = 1
  point_const (c) : ∀ z ∈ curve, point z (algebraMap Qbar C.A c) = e c
  point_y (i) : ∀ z ∈ curve, point z (C.y i) * θ none z = θ (some i) z
  point_add (a : HomologyBasisIndex g → ℤ) : ∀ z ∈ curve, (z + period fun i => a i) ∈ curve ∧
    ∀ f, point (z + period fun i => a i) f = point z (C.deck (betti *ᵥ fun i => a i) f)
  point_zero (f) : point 0 f = e (C.taylor f).constantCoeff
  exists_point (χ : C.level 0 →+* ℂ) : (∀ c, χ (algebraMap Qbar _ c) = e c) → ∃ z ∈ curve, ∀ f, χ f = point z f
  algebraic {j φ} : IsTheta period (ℓ ^ j) 1 φ → ∃ (n : ℕ) (c : Fin n → ℂ) (f : Fin n → C.level j),
    (∀ i, C.PoleLE (f i) 1) ∧ ∀ z ∈ curve, φ z / θ none z = ∑ i, c i * point z (f i)
  γ_zero : γ 0 = 0
  analyticAt : AnalyticAt ℂ γ 0
  inverse : ∀ᶠ t in 𝓝 0, γ t ∈ curve ∧ point (γ t) C.t = t
  differential : ∃ (n : ℕ) (c : Fin n → EuclideanSpace ℂ (Fin g)) (f : Fin n → C.level 0),
    ∀ᶠ t in 𝓝 0, δ.eval₂ e t • deriv γ t = ∑ i, point (γ t) (f i) • c i

structure Standard' {X : Family ℓ g} (P : Patch X) : Prop where
  monic : P.δ.Monic
  unit {x} : P.In x → P.ev x (P.δ.coeff 0) ≠ 0
  generic {x} : P.In x → Generic' (P.tower x) P.d (P.δ.map (P.ev x))
  reduces {p v x} (j) : P.Good p v x → Reduces' (P.tower x) P.d v j
  congruent {p v x x'} (j) (ϖ : integers v) : P.Good p v x → P.Good p v x' → v ϖ < 1 → (∀ i, v (x i - x' i) ≤ v ϖ) →
    ∃ φ : (P.tower x').model v j →ₐ[integers v] (P.tower x).model v j ⧸ Ideal.span {algebraMap _ ((P.tower x).model v j) ϖ},
      ∀ (f' : (P.tower x').model v j) (f : (P.tower x).model v j),
        (f'.1 = (P.tower x').t → f.1 = (P.tower x).t → φ f' = Ideal.Quotient.mk _ f) ∧
        (φ f' = Ideal.Quotient.mk _ f → ∀ a, v ((P.tower x).value a f - (P.tower x').value (X.red v x x' *ᵥ a) f') ≤ v ϖ)
  parameter (i) : ∃ (G : MvPolynomial (Fin (P.r + 1)) _) (H : _ → _ → MvPolynomial (Fin (P.r + 1)) _), ∀ x, P.In x →
    let C := P.tower x; let ev := MvPolynomial.eval₂ ((algebraMap Qbar C.A).comp (P.ev x)) C.y
    C.y i = C.t * ev G + ∑ k, ∑ l, C.y k * C.y l * ev (H k l)
  finite : ∃ M : ℕ, ∀ i, ∃ G H : MvPolynomial (Fin (P.r + 1)) _, G.totalDegree ≤ M ∧ H.totalDegree ≤ M ∧ ∀ x, P.In x →
    let C := P.tower x; let ev := MvPolynomial.eval₂ ((algebraMap Qbar C.A).comp (P.ev x)) C.y
    C.y i ^ (M + 1) = ev G + C.t * ev H
  analytic : ∃ (M : ℕ) (Q : _ → MvPolynomial (Option (Fin (P.r + 1))) _)
      (G : _ → _ → MvPolynomial (Option (Fin (P.r + 1))) _), (∀ i, (Q i).IsHomogeneous 4) ∧
    (∀ i k, (G i k).IsHomogeneous M) ∧ ∀ x (e : Qbar →+* ℂ), P.In x →
    ∃ T : Analytic' (P.tower x) (P.δ.map (P.ev x)) e (X.period (e ∘ x)) (X.betti x e), ∀ i z,
      let ev := MvPolynomial.eval₂ (e.comp (P.ev x)) (T.θ · z)
      T.θ i (2 • z) = ev (Q i) ∧ T.θ i z ^ (M + 4) = ∑ k, ev (G i k) * T.θ k (2 • z)

def HasCurves' (X : Family ℓ g) : Prop := ∀ x : Fin X.m → Qbar, X.IsPointOfBase x → ∃ P : Patch X, Standard' P ∧ P.In x

section
variable (C : Tower ℓ g r)

def Relations : Prop := ∃ M : ℕ, ∀ i, ∃ G H : MvPolynomial (Fin (r + 1)) Qbar, G.totalDegree ≤ M ∧ H.totalDegree ≤ M ∧
  C.y i ^ (M + 1) = MvPolynomial.aeval C.y G + C.t * MvPolynomial.aeval C.y H

def Parameter : Prop := ∀ i, ∃ G ∈ C.level 0, ∃ H : _ → _ → C.level 0,
  C.y i = C.t * G + ∑ k, ∑ l, C.y k * C.y l * (H k l : C.A)

def FiniteAt (j : ℕ) : Prop :=
  ∃ (n : ℕ) (f : Fin n → C.level j), ∀ u ∈ C.level j, ∃ P : Fin n → Qbar[X], ∑ i, aeval C.t (P i) * (f i : C.A) = u

def Integral : Prop := ∀ f : C.A, (aeval (R := Qbar) C.t).toRingHom.IsIntegralElem f

def Free : Prop := ∀ (j : ℕ) (a), (∀ b, a ≠ ℓ ^ j • b) →
  ∃ (n : ℕ) (f u : Fin n → C.level j), ∑ i, (C.deck a (f i) - f i) * u i = 1

def Derivation (δ : Qbar[X]) (j : ℕ) : Prop :=
  ∀ f ∈ C.level j, ∃ f' ∈ C.level j, C.taylor f' = δ * PowerSeries.derivative (C.taylor f)

def Split (D j : ℕ) : Prop := ∃ (f : Fin D → C.level j) (e : _ → ℕ),
  (∀ u ∈ C.level j, ∃! P : _ → Qbar[X], ∑ i, aeval C.t (P i) * f i = u) ∧
  ∀ (P : _ → Qbar[X]) k, C.PoleLE (∑ i, aeval C.t (P i) * f i) k ↔ ∀ i n, (P i).coeff n ≠ 0 → e i + n ≤ k

def Span (v : AbsoluteValue Qbar ℝ) (j : ℕ) : Prop := ∀ f ∈ C.level j, ∃ c : Qbar, c ≠ 0 ∧ c • f ∈ C.model v j

def FiniteModel (v : AbsoluteValue Qbar ℝ) (j : ℕ) : Prop := ∃ (n : ℕ) (f : Fin n → C.model v j), ∀ u ∈ C.model v j,
  ∃ P : Fin n → (integers v)[X], ∑ i, aeval C.t (P i) * f i = u

def Poles (D : ℕ) (v : AbsoluteValue Qbar ℝ) (j : ℕ) : Prop :=
  ∃ (b : Fin D → C.A →+* Qbar⸨X⸩) (k : ℕ), (∀ i, C.IsPole (b i)) ∧
    (∀ i n, ∀ f ∈ C.model v j, v ((b i f).coeff n) ≤ 1) ∧
    ∀ i, ∃ f ∈ C.model v j, C.PoleLE f k ∧ ∀ i', (b i' f).coeff (-k) = if i' = i then 1 else 0

end

def Principal (period : (HomologyBasisIndex g → ℝ) ≃ₗ[ℝ] EuclideanSpace ℂ (Fin g)) : Prop := ∃ ψ : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ, ψ.det = 1 ∧
  ∀ a b, (inner ℂ (period a) (period b)).im = a ⬝ᵥ intMat ℝ ψ *ᵥ b

namespace Analytic'
variable {C : Tower ℓ g r} {δ e period betti} (T : Analytic' C δ e period betti)

def NoZero : Prop := ∀ z, ∃ i, T.θ i z ≠ 0

def ExistsPoint : Prop := ∀ (j : ℕ) (χ : C.level j →+* ℂ), (∀ c, χ (algebraMap Qbar _ c) = e c) →
  ∃ z ∈ T.curve, ∀ f, χ f = T.point z f

def ExistsTheta : Prop := ∀ j, ∀ f ∈ C.level j, ∃ k φ, IsTheta period (ℓ ^ j) k φ ∧
  ∀ z ∈ T.curve, T.point z f = φ z / T.θ none z ^ k

def Sums : Prop := ∀ f, ∀ᶠ t in 𝓝 0, T.γ t ∈ T.curve ∧
  HasSum (fun n => e ((C.taylor f).coeff n) * t ^ n) (T.point (T.γ t) f)

theorem θ_ne (h : T.NoZero) : ∀ z ∈ T.curve, T.θ none z ≠ 0 := fun z hz z0 => by
  obtain ⟨_ | i, hi⟩ := h z
  · exact hi z0
  · exact hi (by rw [← T.point_y i z hz, z0, mul_zero])

end Analytic'

variable (ℓ g r)

def LFiniteZero : Prop := ∀ (C : Tower ℓ g r) d δ, Generic' C d δ → Relations C → FiniteAt C 0

def LIntegral : Prop := ∀ (C : Tower ℓ g r) d δ, Generic' C d δ → FiniteAt C 0 → Integral C

def LInjective : Prop := ∀ (C : Tower ℓ g r) d δ, Generic' C d δ → Integral C → Function.Injective C.taylor

def LOrbit : Prop := ∀ (C : Tower ℓ g r) d δ, Generic' C d δ → ∀ (R : Type) [CommRing R] [IsDomain R] (j : ℕ)
  (α : C.level j →+* R) (β : C.A →+* R), (∀ f : C.level j, f.1 ∈ C.level 0 → α f = β f) →
  ∃ a, ∀ f : C.level j, α f = β (C.deck a f)

def LNoZero : Prop := ∀ (C : Tower ℓ g r) δ e period betti (T : Analytic' C δ e period betti) (M : ℕ),
  (∀ i z, ∃ c : _ → ℂ, T.θ i z ^ (M + 4) = ∑ k, c k * T.θ k (2 • z)) → T.NoZero

def LExistsPoint : Prop := LOrbit ℓ g r → ∀ (C : Tower ℓ g r) d δ e period betti (T : Analytic' C δ e period betti),
  Generic' C d δ → IsUnit betti → T.ExistsPoint

def LTranslate : Prop := ∀ (period : (HomologyBasisIndex g → ℝ) ≃ₗ[ℝ] EuclideanSpace ℂ (Fin g)) (ψ : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ),
  (∀ a b, (inner ℂ (period a) (period b)).im = a ⬝ᵥ intMat ℝ ψ *ᵥ b) → ∀ (N : ℕ) (b : HomologyBasisIndex g → ℤ) θ θ', N ≠ 0 →
  IsTheta period 1 1 θ → IsTheta period 1 1 θ' →
  let u := period fun i => b i / (6 * N)
  let φ := fun z => Complex.exp (-(6 * π * inner ℂ u z)) * θ (z + u)
  IsTheta period N 1 φ ∧ ∀ (a : HomologyBasisIndex g → ℤ) z, φ (z + period fun i => a i) / θ' (z + period fun i => a i) =
    Complex.exp (2 * π * Complex.I * (a ⬝ᵥ ψ *ᵥ b : ℤ) / N) * (φ z / θ' z)

def DivisionTowerFreeness : Prop := LTranslate g → ∀ (C : Tower ℓ g r) d δ e period betti (T : Analytic' C δ e period betti),
  Generic' C d δ → Integral C → Principal period → IsUnit betti → T.NoZero → T.ExistsPoint → Free C

def LFiniteAt : Prop := ∀ (C : Tower ℓ g r) d δ, Generic' C d δ → Free C → FiniteAt C 0 → ∀ j, FiniteAt C j

def ArtinFixedFieldRankBound : Prop := ∀ (C : Tower ℓ g r) d δ, Generic' C d δ → ∀ j, RankLE C j (d * (ℓ ^ j) ^ (2 * g))

def LDerivation : Prop := ∀ (C : Tower ℓ g r) d δ, Generic' C d δ → Function.Injective C.taylor → Free C →
  ∀ j, Derivation C δ j

def LSplit : Prop := ∀ (C : Tower ℓ g r) d δ, Generic' C d δ → ∀ j D, FiniteAt C j → RankLE C j D →
  ∀ b : Fin D → C.A →+* Qbar⸨X⸩, (∀ i, C.IsPole (b i)) → (∀ i i', i ≠ i' → ∃ f ∈ C.level j, b i f ≠ b i' f) → Split C D j

def LField : Prop := ∀ f : PowerSeries Qbar, (Polynomial.coeToPowerSeries.ringHom (R := Qbar)).IsIntegralElem f →
  ∃ K : IntermediateField ℚ Qbar, FiniteDimensional ℚ K ∧ ∀ n, f.coeff n ∈ K

def LEisenstein : Prop := ∀ f : PowerSeries Qbar, (Polynomial.coeToPowerSeries.ringHom (R := Qbar)).IsIntegralElem f →
  ∀ᶠ p in atTop, ∀ v n, IsPrimeOver p v → v (f.coeff n) ≤ 1

def LPoles : Prop := ∀ (C : Tower ℓ g r) d δ, C.Generic d δ → ∀ D (v : AbsoluteValue Qbar ℝ) j, IsNonarchimedean v →
  Poles' C D v j → Poles C D v j

def LFiniteModel : Prop := ∀ (C : Tower ℓ g r) d δ, C.Generic d δ → ∀ (v : AbsoluteValue Qbar ℝ) j,
  IsNonarchimedean v → Reduces' C d v j →
  FiniteModel C v j

def LDeckMem : Prop := ∀ (C : Tower ℓ g r) d δ, C.Generic d δ → ∀ (v : AbsoluteValue Qbar ℝ) j,
  IsNonarchimedean v → Span C v j →
  FiniteModel C v j → ∀ a, ∀ f ∈ C.model v j, C.deck a f ∈ C.model v j

def LConnected : Prop := ∀ (C : Tower ℓ g r) d δ, C.Generic d δ → ∀ p v j, IsPrimeOver p v →
  ((Ideal.span {a : integers v | v a < 1}).map (algebraMap _ (C.model v j))).IsPrime

def LExistsTheta : Prop := LTranslate g → ∀ (C : Tower ℓ g r) d δ e period betti (T : Analytic' C δ e period betti),
  C.Generic d δ → Principal period → IsUnit betti → T.NoZero → T.ExistsTheta

def LSums : Prop := LOrbit ℓ g r → ∀ (C : Tower ℓ g r) d δ e period betti (T : Analytic' C δ e period betti),
  Generic' C d δ → Free C → Parameter C → T.NoZero → T.ExistsTheta → T.Sums

def PatchNullstellensatz : Prop := ∀ (X : Family ℓ g) (P : Patch X) (q), (∀ x, P.In x → P.ev x q ≠ 0) → ∃ u, ∀ x, P.In x → P.ev x (u * q) = 1

def TaylorCoefficientsBoundedLargePrimes : Prop := ∀ (X : Family ℓ g) (P : Patch X), Standard' P → (∃ u, ∀ x, P.In x → P.ev x (u * P.δ.coeff 0) = 1) →
  (∀ x, P.In x → (P.tower x).Generic P.d (P.δ.map (P.ev x))) →
  ∃ q : ℕ, ∀ p v x j, q ≤ p → P.Good p v x → Span (P.tower x) v j

def LCover : Prop := ∀ X : Family ℓ g, (∀ x : Fin X.m → Qbar, X.IsPointOfBase x → ∃ P : Patch X, P.Standard ∧ P.In x) → X.HasCurves

structure Leaves : Prop where
  finiteZero (r : ℕ) : LFiniteZero ℓ g r
  integral (r : ℕ) : LIntegral ℓ g r
  injective (r : ℕ) : LInjective ℓ g r
  orbit (r : ℕ) : LOrbit ℓ g r
  noZero (r : ℕ) : LNoZero ℓ g r
  existsPoint (r : ℕ) : LExistsPoint ℓ g r
  translate : LTranslate g
  free (r : ℕ) : DivisionTowerFreeness ℓ g r
  finiteAt (r : ℕ) : LFiniteAt ℓ g r
  rank (r : ℕ) : ArtinFixedFieldRankBound ℓ g r
  derivation (r : ℕ) : LDerivation ℓ g r
  split (r : ℕ) : LSplit ℓ g r
  field : LField
  eisenstein : LEisenstein
  poles (r : ℕ) : LPoles ℓ g r
  finiteModel (r : ℕ) : LFiniteModel ℓ g r
  deckMem (r : ℕ) : LDeckMem ℓ g r
  connected (r : ℕ) : LConnected ℓ g r
  existsTheta (r : ℕ) : LExistsTheta ℓ g r
  sums (r : ℕ) : LSums ℓ g r
  unit : PatchNullstellensatz ℓ g
  span : TaylorCoefficientsBoundedLargePrimes ℓ g
  cover : LCover ℓ g

def HasCurvesOfShortList : Prop := Leaves ℓ g → ∀ X : Family ℓ g, X.Basic → HasCurves' X → X.HasCurves

def LConverse : Prop := ∀ X : Family ℓ g, X.HasCurves → HasCurves' X

variable {ℓ g r}

namespace Generic'
open Tower
variable {C : Tower ℓ g r} {j d : ℕ} {f : C.A} {δ : Qbar[X]} (G : Generic' C d δ)
include G

theorem deck_zero : C.deck 0 = 1 := by simpa using G.deck_add 0 0

theorem deck_deck (a b) (f : C.A) : C.deck a (C.deck b f) = C.deck (a + b) f := by rw [G.deck_add]; rfl

theorem deck_mem (a) (h : f ∈ C.level j) : C.deck a f ∈ C.level j := mem_level.2 fun b => by
  rw [G.deck_deck, add_comm, ← G.deck_deck, mem_level.1 h]

theorem deck_congr {a b : HomologyBasisIndex g → ℤ_[ℓ]} (h : f ∈ C.level j) (e : ∀ k, PadicInt.toZModPow j (a k) = PadicInt.toZModPow j (b k)) :
    C.deck a f = C.deck b f := by
  have (k : HomologyBasisIndex g) : (ℓ : ℤ_[ℓ]) ^ j ∣ a k - b k := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, e, sub_self]
  choose c hc using this
  rw [show a = b + ℓ ^ j • c from funext fun k => by simp [← hc], ← G.deck_deck, mem_level.1 h]

theorem y_mem (i) : C.y i ∈ C.level j := level_mono (Nat.zero_le j) (G.level_zero ▸ Algebra.subset_adjoin ⟨i, rfl⟩)

theorem t_mem : C.t ∈ C.level j := G.y_mem 0

theorem deck_t (a) : C.deck a C.t = C.t := by simpa using mem_level.1 (G.t_mem (j := 0)) a

theorem taylor_aeval (P : Qbar[X]) : C.taylor (aeval C.t P) = P := by
  rw [← aeval_algHom_apply, G.taylor_t, aeval_def]; exact P.eval₂_C_X_eq_coe

theorem deck_aeval (a) (P : Qbar[X]) : C.deck a (aeval C.t P) = aeval C.t P := by rw [← aeval_algHom_apply, G.deck_t]

end Generic'

end AbelianMotives.ClassicalResults₂.Curves
