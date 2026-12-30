import Gln.Functoriality.SmallRank.AbelianVarieties.PotentialGoodReduction.EtaleIsogeny
import Gln.Reciprocity.RegularWeight.EtaleCohomology.EichlerShimura.Statement
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.Rank
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B]
  {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w}
def IsOpenCompactConjugateInto (K J : Subgroup (UnitarySimilitudeGroupType B C)) : Prop :=
  IsOpen (J : Set (UnitarySimilitudeGroupType B C)) ∧ IsCompact (J : Set (UnitarySimilitudeGroupType B C)) ∧ ∃ g : UnitarySimilitudeGroupType B C, ∀ a ∈ J, g⁻¹ * a * g ∈ K
def IsIntegrallyClosedInGenericFibre {Z : SmallScheme₃} (f : Z ⟶ Sp (LocalizedIntegers w)) : Prop := ∀ (U : Z.Opens), IsAffineOpen U → ∀ (a : LocalizedIntegers w), a ≠ 0 →
  ∀ (R : Type) [CommRing R] [Algebra Γ(Z, U) R]
    [IsLocalization.Away (f.appLE ⊤ U le_top ((Scheme.ΓSpecIso (.of (LocalizedIntegers w))).inv a)) R], IsIntegrallyClosedIn Γ(Z, U) R
structure ITower (M : Model T E₀ K ψ) : Type 1 where
  Z : Subgroup (UnitarySimilitudeGroupType B C) → SmallScheme₃
  f : ∀ J, Z J ⟶ Sp (LocalizedIntegers w)
  flat : ∀ J, IsOpenCompactConjugateInto K J → Flat (f J)
  proj : ∀ J, IsOpenCompactConjugateInto K J → IsProj (f J)
  red : ∀ J, IsOpenCompactConjugateInto K J → IsReduced (Z J)
  norm : ∀ J, IsOpenCompactConjugateInto K J → IsIntegrallyClosedInGenericFibre (f J)
  τ : ∀ (g : UnitarySimilitudeGroupType B C) J' J, IsOpenCompactConjugateInto K J' → IsOpenCompactConjugateInto K J → (∀ a ∈ J', g⁻¹ * a * g ∈ J) → (Z J' ⟶ Z J)
  τ_over : ∀ g J' J h₁ h₂ h₃, τ g J' J h₁ h₂ h₃ ≫ f J = f J'
  τ_fin : ∀ g J' J h₁ h₂ h₃, IsFinite (τ g J' J h₁ h₂ h₃)
  transition_finiteEtale : ∀ g J' J h₁ h₂ h₃, IsFiniteEtale (bcMap (LocalizedIntegers.toK w) (τ g J' J h₁ h₂ h₃) (τ_over g J' J h₁ h₂ h₃))
  τ_comp : ∀ g h J'' J' J h₀ h₁ h₂ h₃ h₄ h₅, τ g J'' J' h₀ h₁ h₃ ≫ τ h J' J h₁ h₂ h₄ = τ (g * h) J'' J h₀ h₂ h₅
  τ_mem : ∀ g J h₁ h₃, g ∈ J → τ g J J h₁ h₁ h₃ = 𝟙 _
  e : Z K ≅ M.X
  e_over : e.hom ≫ M.f = f K
  j : ∀ J, T.sm J → IsOpenCompactConjugateInto K J → (T.S J ⟶ Z J)
  j_isPullback : ∀ J h h', IsPullback (j J h h') (T.f J) (f J) (spectrumMap₂ (LocalizedIntegers.toK w))
  j_t : ∀ g J' J s₁ s₂ h₁ h₂ h₃, j J' s₁ h₁ ≫ τ g J' J h₁ h₂ h₃ = T.t g J' J s₁ s₂ h₃ ≫ j J s₂ h₂
  j_K : ∀ s h, j K s h ≫ e.hom = M.j
  pt : ∀ J (v : Over k w), T.Pt → Pts (f J) v.toO
  pt_j : ∀ J s h v p, spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ (pt J v p).1 = (T.pt J p).1 ≫ j J s h
  pt_τ : ∀ g J' J h₁ h₂ h₃ v p, (pt J' v p).1 ≫ τ g J' J h₁ h₂ h₃ = (pt J v (T.act p g)).1
  pt_surj : ∀ J v, IsOpenCompactConjugateInto K J → Function.Surjective (pt J v)
  pt_eq : ∀ J v p p', IsOpenCompactConjugateInto K J → (pt J v p = pt J v p' ↔ ∃ a ∈ J, p' = T.act p a)
  lift : ∀ J (v : Over k w), IsOpenCompactConjugateInto K J → ∀ z : Pts (f J) v.toRes, ∃ p, spectrumMap₂ (IsLocalRing.residue _) ≫ (pt J v p).1 = z.1
  orb : ∀ J' J h₁ h₂ h₃ (v : Over k w), (∀ a ∈ J, ∀ b ∈ J', a * b * a⁻¹ ∈ J') → ∀ (z : Pts (f J') v.toRes) p,
    z.1 ≫ τ 1 J' J h₁ h₂ h₃ = spectrumMap₂ (IsLocalRing.residue _) ≫ (pt J v p).1 →
    ∃ a ∈ J, z.1 = spectrumMap₂ (IsLocalRing.residue _) ≫ (pt J' v (T.act p a)).1
  desc : ∀ J' J h₁ h₂ h₃ (v : Over k w) (U : (Z J).Opens) (s : Γ(Z J', τ 1 J' J h₁ h₂ h₃ ⁻¹ᵁ U)),
    (∀ a ∈ J, ∀ b ∈ J', a * b * a⁻¹ ∈ J') →
    (∀ p, ∀ a ∈ J, ∀ h h', (spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ (pt J' v p).1).appLE _ ⊤ h s =
      (spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ (pt J' v (T.act p a)).1).appLE _ ⊤ h' s) →
    ∃ s₀ : Γ(Z J, U), (τ 1 J' J h₁ h₂ h₃).app U s₀ = s
variable {M : Model T E₀ K ψ}
def ITower.rd (Z : ITower M) (J : Subgroup (UnitarySimilitudeGroupType B C)) (v : Over k w) (p : T.Pt) : Sp (primeResidueField v.P) ⟶ Z.Z J :=
  spectrumMap₂ (IsLocalRing.residue _) ≫ (Z.pt J v p).1
def IsIntegralVector₆ (y : Fin N → Ew k w) : Prop := ∀ i, Valued.v (y i) ≤ 1
def standardLattice (k : Fld) [NumberField k] (w : Pl k) (N : ℕ) : AddSubgroup (Fin N → Ew k w) where
  carrier := {y | IsIntegralVector₆ y}
  zero_mem' := fun i => by simp
  add_mem' := fun {a b} ha hb i => (Valued.v.map_add _ _).trans (max_le (ha i) (hb i))
  neg_mem' := fun {a} ha i => by simpa using ha i
abbrev TorsionPointQuotient (k : Fld) [NumberField k] (w : Pl k) (N : ℕ) : Type := (Fin N → Ew k w) ⧸ standardLattice k w N
def kerS (ψ : Spl B N w) (δ : UnitarySimilitudeGroupType B C) : Set (TorsionPointQuotient k w N) := {x | ∃ y, IsIntegralVector₆ y ∧ x = ((cw ψ δ *ᵥ y : Fin N → Ew k w) : TorsionPointQuotient k w N)}
def PrincipalLevelAt (K : Subgroup (UnitarySimilitudeGroupType B C)) (ψ : Spl B N w) (m : ℕ) : Set (UnitarySimilitudeGroupType B C) :=
  {a | a ∈ K ∧ ∀ i j, Valued.v ((cw ψ a - 1) i j) ≤ WithZero.exp (-(m : ℤ))}
def IsOneModOnQuotient (ψ : Spl B N w) (m : ℕ) (b : UnitarySimilitudeGroupType B C) : Prop :=
  ∀ i j, i ≠ 0 → j ≠ 0 → Valued.v ((cw ψ b - 1) i j) ≤ WithZero.exp (-(m : ℤ))
def evQ {Y : SmallScheme₃} (x : Sp Qb ⟶ Y) {U : Y.Opens} (h : ⊤ ≤ x ⁻¹ᵁ U) (s : Γ(Y, U)) : Qb :=
  (Scheme.ΓSpecIso (.of Qb)).hom (x.appLE U ⊤ h s)
structure TorsionValuationDeterminantData (M : Model T E₀ K ψ) : Type 1 where
  ν : Over k w → Qb → ℝ
  ν_mul : ∀ v a b, a ≠ 0 → b ≠ 0 → ν v (a * b) = ν v a + ν v b
  ν_int : ∀ v a, a ≠ 0 → (0 ≤ ν v a ↔ a ∈ (ClosureValuationRing.toQ v.P).range)
  ν_w : ∀ v (a : k) (n : ℤ), Valued.v (algebraMap k (Ew k w) a) = WithZero.exp (-n) → ν v (a : Qb) = n
  val : Over k w → T.Pt → TorsionPointQuotient k w N → ℝ
  val_nn : ∀ v p x, 0 ≤ val v p x
  val_zero : ∀ v p, val v p 0 = 0
  val_pos : ∀ v p x, x ≠ 0 → (0 < val v p x ↔ ∃ a ∈ M.W v p, x = (a : TorsionPointQuotient k w N))
  val_act : ∀ v p δ (y : Fin N → Ew k w), IsIntegralLocalMatrix₂ (cw ψ δ⁻¹) → ¬ IsIntegralVector₆ (cw ψ δ⁻¹ *ᵥ y) →
    val v p (y : TorsionPointQuotient k w N) ≤ val v (T.act p δ) ((cw ψ δ⁻¹ *ᵥ y : Fin N → Ew k w) : TorsionPointQuotient k w N)
  A : Type
  U : A → M.X.Opens
  aff : ∀ a, IsAffineOpen (U a)
  cov : ∀ x, ∃ a, x ∈ U a
  g : ∀ a b, Γ(M.X, U a ⊓ U b)ˣ
  θ : T.Pt → UnitarySimilitudeGroupType B C → A → A → Qb
  θ_ne : ∀ p δ a a', ⊤ ≤ ((T.pt K p).1 ≫ M.j) ⁻¹ᵁ U a → ⊤ ≤ ((T.pt K (T.act p δ)).1 ≫ M.j) ⁻¹ᵁ U a' → θ p δ a a' ≠ 0
  θ_K : ∀ p δ a a', ∀ x ∈ K, ∀ x' ∈ K, θ (T.act p x) (x⁻¹ * δ * x') a a' = θ p δ a a'
  θ_chg : ∀ p δ a b a' b' h h', θ p δ b b' * evQ ((T.pt K p).1 ≫ M.j) h (g a b : Γ(M.X, U a ⊓ U b)) =
    θ p δ a a' * evQ ((T.pt K (T.act p δ)).1 ≫ M.j) h' (g a' b' : Γ(M.X, U a' ⊓ U b'))
  θ_mul : ∀ p δ δ' a a' a'', ⊤ ≤ ((T.pt K (T.act p δ)).1 ≫ M.j) ⁻¹ᵁ U a' →
    θ p (δ * δ') a a'' = θ p δ a a' * θ (T.act p δ) δ' a' a''
  θ_reg : ∀ δ K' (s : T.sm K') (s₀ : T.sm K) h₁ h₂ a a', ∃ Θ : Γ(T.S K', (T.t 1 K' K s s₀ h₁ ≫ M.j) ⁻¹ᵁ U a ⊓
    (T.t δ K' K s s₀ h₂ ≫ M.j) ⁻¹ᵁ U a'), ∀ p h, evQ (T.pt K' p).1 h Θ = θ p δ a a'
  θ_val : ∀ v p δ a a', IsIntegralLocalMatrix₂ (cw ψ δ⁻¹) → ⊤ ≤ (M.red v p).1 ⁻¹ᵁ U a → ⊤ ≤ (M.red v (T.act p δ)).1 ⁻¹ᵁ U a' →
    ν v (θ p δ a a') = N * ∑ᶠ x ∈ kerS ψ δ, val v p x
  θ_pi : ∀ v p δ a a' (c : Ew k w) (n : ℤ), cw ψ δ⁻¹ = c • (1 : Matrix (Fin N) (Fin N) (Ew k w)) →
    Valued.v c = WithZero.exp (-n) → ⊤ ≤ (M.red v p).1 ⁻¹ᵁ U a → ⊤ ≤ (M.red v (T.act p δ)).1 ⁻¹ᵁ U a' →
    ν v (θ p δ a a') = N * n
def ReductionFrobeniusMatching (E₀ : Fld) (M : Model T E₀ K ψ) : Prop := ∀ (Z : ITower M) (m a : ℕ) (J : Subgroup (UnitarySimilitudeGroupType B C)) (v : Over k w)
  (p p' : T.Pt) (d c : UnitarySimilitudeGroupType B C) (σ : primeResidueField v.P →+* primeResidueField v.P), (J : Set (UnitarySimilitudeGroupType B C)) = PrincipalLevelAt K ψ m → M.Ig v p p → M.Ig v p' p' →
  (∀ x, σ x = x ^ Nat.card (𝓞 k ⧸ w.asIdeal) ^ a) → Z.rd J v p' = spectrumMap₂ σ ≫ Z.rd J v p → AtW w d →
  (∀ i j, i ≠ j → cw ψ d i j = 0) → (∀ i, i ≠ 0 → cw ψ d i i = 1) → Valued.v (cw ψ d 0 0) = WithZero.exp (a : ℤ) →
  IsOppositeCentral E₀ w (((qw w : ℚ) ^ a)⁻¹) c → ∃ b ∈ K, InP ψ b ∧ IsOneModOnQuotient ψ m b ∧ M.Ig v (T.act (T.act p (d * c)) b) p'
def ReductionConnectedLineMatching (M : Model T E₀ K ψ) : Prop := ∀ (Z : ITower M) (m : ℕ) (J : Subgroup (UnitarySimilitudeGroupType B C)) (v : Over k w) (p p' : T.Pt),
  (J : Set (UnitarySimilitudeGroupType B C)) = PrincipalLevelAt K ψ m → Z.rd J v p = Z.rd J v p' → ∃ j ∈ J, M.W v p' = M.W v (T.act p j)
end IwahoriModel.IwahoriLevelModel₂
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
def IntegralTowerExists : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] (N : ℕ) [NeZero N] (C : AdConj k) (I : Inf k B N) (T : Tower C I) (K : Subgroup (UnitarySimilitudeGroupType B C)) (w : Pl k)
  (ψ : Spl B N w) (M : Model T E₀ K ψ), T.sm K → Nonempty (ITower M)
def IntCrit : Prop := ∀ (k : Fld) [NumberField k] (w : Pl k) (Z Y : SmallScheme₃) (f : Z ⟶ Sp (LocalizedIntegers w)) (g : Y ⟶ Sp k) (j : Y ⟶ Z)
  (U : Z.Opens) (s : Γ(Y, j ⁻¹ᵁ U)), Flat f → LocallyOfFiniteType f → IsIntegrallyClosedInGenericFibre f → IsPullback j g f (spectrumMap₂ (LocalizedIntegers.toK w)) →
  (∀ (v : Over k w) (y : Pts f v.toO) (x : Sp Qb ⟶ Y) h, ⊤ ≤ y.1 ⁻¹ᵁ U → x ≫ j = spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ y.1 →
    evQ x h s ∈ (ClosureValuationRing.toQ v.P).range) → ∃ s₀ : Γ(Z, U), j.app U s₀ = s
def EtOne : Prop := ∀ (k : Fld) [NumberField k] (w : Pl k) (v : Over k w) (Z X : SmallScheme₃) (f : X ⟶ Sp (LocalizedIntegers w)) (q : Z ⟶ X)
  (z : Pts (q ≫ f) v.toRes) (y : Pts (q ≫ f) v.toO), Smooth f → IsFinite q → Flat (q ≫ f) →
  IsFiniteEtale (bcMap (f := q ≫ f) (f' := f) (LocalizedIntegers.toK w) q rfl) → spectrumMap₂ (IsLocalRing.residue _) ≫ y.1 = z.1 →
  (∀ y' : Pts (q ≫ f) v.toO, y'.1 ≫ q = y.1 ≫ q → spectrumMap₂ (IsLocalRing.residue _) ≫ y'.1 = z.1 → y' = y) →
  ∃ V : Z.Opens, ⊤ ≤ z.1 ⁻¹ᵁ V ∧ Etale (V.ι ≫ q)
def ShVarX : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) [NeZero N] (C : AdConj k)
  (S : Finset (Pl k)), UnitarySimilitudeShimura.Base k E₀ → UnitarySimilitudeShimura.Unr k → Odd N → 1 < N → Datum B N C S → ∃ (I : UnitarySimilitudeShimura.Inf k B N) (T : UnitarySimilitudeShimura.Tower C I),
  (∀ (w : Pl k) (ψ : Spl B N w) (K₁ : Subgroup (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)), UnitarySimilitudeShimura.SplitE E₀ w →
    IsOpen (K₁ : Set (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)) → IsCompact (K₁ : Set (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)) → UnitarySimilitudeShimura.GoodAt E₀ K₁ ψ →
    ∃ K ≤ K₁, T.sm K ∧ UnitarySimilitudeShimura.GoodAt E₀ K ψ ∧ ∃ M : UnitarySimilitudeShimura.Model T E₀ K ψ, Nonempty (TorsionValuationDeterminantData M) ∧ ReductionFrobeniusMatching E₀ M ∧ ReductionConnectedLineMatching M) ∧
  ∀ K, T.sm K → (∃ R : Finset (Pl k), ∀ w ∉ R, ∀ ψ : Spl B N w, UnitarySimilitudeShimura.SplitE E₀ w → UnitarySimilitudeShimura.GoodAt E₀ K ψ →
      Nonempty (UnitarySimilitudeShimura.Model T E₀ K ψ)) ∧
    ∀ R : Finset (Pl k), ∃ w ∉ R, ∃ ψ : Spl B N w, UnitarySimilitudeShimura.SplitE E₀ w ∧ UnitarySimilitudeShimura.GoodAt E₀ K ψ ∧
      ∃ M : UnitarySimilitudeShimura.Model T E₀ K ψ, M.Aff
end IwahoriModel.IwahoriLevelModel₂
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}
def IsIwahoriSubgroup (K KI : Subgroup (UnitarySimilitudeGroupType B C)) (ψ : Spl B N w) : Prop :=
  ∀ δ, δ ∈ KI ↔ δ ∈ K ∧ ∀ i j : Fin N, j < i → Valued.v (cw ψ δ i j) < 1
def TorsionFlagSubgroup (k : Fld) [NumberField k] (w : Pl k) (N i : ℕ) : Set (TorsionPointQuotient k w N) :=
  {x | ∃ y : Fin N → Ew k w, (∀ l : Fin N, (i ≤ l.val → y l = 0) ∧ Valued.v (y l) ≤ WithZero.exp (1 : ℤ)) ∧
    x = (y : TorsionPointQuotient k w N)}
def IsTraitValuationRing (v : Over k w) : Prop := EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb
structure IwahoriBase [∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb] (Z : ITower M) (KI : Subgroup (UnitarySimilitudeGroupType B C)) (v : Over k w) :
    Type 1 where
  X : NearbyCycles.IntegralModel₂ (ClosureValuationRing v.P) Qb
  qp : X.QP
  proj : EtaleCohomologyTheory.IsProj X.f
  sm : SmoothOfRelativeDimension (N - 1) X.fG
  e : X.M ⟶ Z.Z KI
  e_isPullback : IsPullback e X.f (Z.f KI) (spectrumMap₂ v.toO)
  K' : Subgroup (UnitarySimilitudeGroupType B C)
  smK' : T.sm K'
  le : K' ≤ KI
  nor : ∀ a ∈ KI, ∀ b ∈ K', a * b * a⁻¹ ∈ K'
  π : bc (T.f K') (algebraMap k Qb) ⟶ X.G
  ovπ : π ≫ X.fG = pullback.snd _ _
  fin : IsFinite π
  et : Etale π
  ptI : T.Pt → X.Pt
  ptI_gen : ∀ p, (ptI p).gen = pullback.lift (T.pt K' p).1 (𝟙 _) (by rw [(T.pt K' p).2]; simp) ≫ π
  ptI_e : ∀ p, (ptI p).1 ≫ e = (Z.pt KI v p).1
  ptI_surj : Function.Surjective ptI
  ptI_eq : ∀ p p', ptI p = ptI p' ↔ ∃ a ∈ KI, p' = T.act p a
variable [∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb]
def strictOperatorIndex (j : Fin (N - 1)) : Fin (N + 1) × Bool := (⟨j.val + 1, by have := j.isLt; omega⟩, false)
def ActsByHeckeFunctions {Z : ITower M} {KI : Subgroup (UnitarySimilitudeGroupType B C)} {v : Over k w} (b : IwahoriBase Z KI v) (c : UnitarySimilitudeGroupType B C)
    (U : Fin (N + 1) × Bool → NearbyCycles.ModelCorrespondence b.X b.X) : Prop :=
  (∀ g p, (U g).hk (Finsupp.single (b.ptI p) 1) =
    ∑ᶠ δ : UnitarySimilitudeGroupType B C ⧸ KI, EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c g.1 g.2 δ.out • Finsupp.single (b.ptI (T.act p δ.out)) 1) ∧
  ∀ g y' y, (U g).Rel y' y → ∃ p δ, b.ptI p = y ∧ b.ptI (T.act p δ) = y' ∧ EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c g.1 g.2 δ ≠ 0
def DegF {Z : ITower M} {KI : Subgroup (UnitarySimilitudeGroupType B C)} {v : Over k w} (D : TorsionValuationDeterminantData M) (b : IwahoriBase Z KI v)
    {ν : NearbyCycles.TraitValuation (ClosureValuationRing v.P)} (Δ : NearbyCycles.DegreeFunctions ν b.X (Fin (N - 1))) : Prop :=
  ∀ (j : Fin (N - 1)) p, Δ.deg j (b.ptI p) = ∑ᶠ x ∈ TorsionFlagSubgroup k w N (j.val + 1), D.val v p x
section
variable {Z : ITower M} {KI : Subgroup (UnitarySimilitudeGroupType B C)} {v : Over k w} (b : IwahoriBase Z KI v) {ν : NearbyCycles.TraitValuation (ClosureValuationRing v.P)}
  (Bd : ℕ) (Δ : NearbyCycles.DegreeFunctions ν b.X (Fin (N - 1))) (U : Fin (N + 1) × Bool → NearbyCycles.ModelCorrespondence b.X b.X)
  (Cl : Finset (Fin (N - 1) → ℕ)) (Y : (Fin (N - 1) → ℕ) → b.X.M.Opens)
def mkIwahoriSystem (mono : ∀ g j y' y, (U g).Rel y' y → Δ.deg j y ≤ Δ.deg j y')
    (strict : ∀ j y' y, (U (strictOperatorIndex j)).Rel y' y → Δ.deg j y' = Δ.deg j y → ∃ m : ℕ, Δ.deg j y = m)
    (comm : ∀ g g', (U g).hk ∘ₗ (U g').hk = (U g').hk ∘ₗ (U g).hk) (card : Cl.card ≤ Bd)
    (rounding₂ : ∀ (y : b.X.Pt) (d : Fin (N - 1) → ℕ), (∀ j, (d j : ℝ) - 1 / 2 < Δ.deg j y ∧ Δ.deg j y ≤ d j + 1 / 2) → d ∈ Cl)
    (lim : ∀ d ∈ Cl, Δ.Lim (N - 1) d (Y d)) (ext : ∀ d ∈ Cl, ∀ j, d j = 0 ∨ ∀ y, Δ.deg j y ≤ d j) :
    EichlerShimuraIwahori.V.ExtremeCellSystem (O := ClosureValuationRing v.P) (K := Qb) ν (N - 1) Bd where
  X := b.X
  qp := b.qp
  J := Fin (N - 1)
  Gn := Fin (N + 1) × Bool
  Δ := Δ
  U := U
  st := strictOperatorIndex
  mono := mono
  strict := strict
  comm := comm
  Cl := Cl
  card := card
  rounding₂ := rounding₂
  Y := Y
  lim := lim
  ext := ext
end
def IwahoriConjugatesAreLevels (K KI : Subgroup (UnitarySimilitudeGroupType B C)) : Prop := IsOpenCompactConjugateInto K KI ∧ ∀ g : UnitarySimilitudeGroupType B C, IsOpenCompactConjugateInto K (KI ⊓ KI.map (MulAut.conj g).toMonoidHom)
def LocalComponentSurjective (C : AdConj k) (ψ : Spl B N w) : Prop := ∀ Y : GL (Fin N) (Ew k w), ∃ δ : UnitarySimilitudeGroupType B C, AtW w δ ∧ cw ψ δ = Y.val
def IsStandardIwahoriSetup (E₀ : Fld) (T : Tower C I) (K KI : Subgroup (UnitarySimilitudeGroupType B C)) (ψ : Spl B N w) : Prop :=
  T.sm K ∧ GoodAt E₀ K ψ ∧ IsIwahoriSubgroup K KI ψ ∧ IwahoriConjugatesAreLevels K KI ∧ LocalComponentSurjective C ψ
def IsStandardIwahoriCentralSetup (E₀ : Fld) (T : Tower C I) (K KI : Subgroup (UnitarySimilitudeGroupType B C)) (ψ : Spl B N w) (c : UnitarySimilitudeGroupType B C) : Prop :=
  IsStandardIwahoriSetup E₀ T K KI ψ ∧ IsOppositeCentral E₀ w ((qw w : ℚ)⁻¹) c
def HfLe (D : TorsionValuationDeterminantData M) : Prop := ∀ (v : Over k w) p i, ∑ᶠ x ∈ TorsionFlagSubgroup k w N i, D.val v p x ≤ 1
section
variable (Z : ITower M) (KI : Subgroup (UnitarySimilitudeGroupType B C)) (v : Over k w) (c : UnitarySimilitudeGroupType B C) (D : TorsionValuationDeterminantData M)
def IwahoriBaseExists : Prop := IsStandardIwahoriSetup E₀ T K KI ψ → Nonempty (IwahoriBase Z KI v)
def OpEx : Prop := IsStandardIwahoriCentralSetup E₀ T K KI ψ c → ∀ b : IwahoriBase Z KI v, ∃ U, ActsByHeckeFunctions b c U
def IsPulledBackFromIwahoriModel {Z : ITower M} {KI : Subgroup (UnitarySimilitudeGroupType B C)} {v : Over k w} (b : IwahoriBase Z KI v) {ν : NearbyCycles.TraitValuation (ClosureValuationRing v.P)} {J : Type}
    (Δ : NearbyCycles.DegreeFunctions ν b.X J) : Prop :=
  ∀ a, ∃ (V : (Z.Z KI).Opens) (δ₀ : J → Γ(Z.Z KI, V)) (h : Δ.U a ≤ b.e ⁻¹ᵁ V), ∀ j, Δ.δ a j = b.e.appLE V (Δ.U a) h (δ₀ j) ∧
    ∃ c : LocalizedIntegers w, c ≠ 0 ∧ δ₀ j ∣ (Z.f KI).appLE ⊤ V le_top ((Scheme.ΓSpecIso (.of (LocalizedIntegers w))).inv c)
def DegreeFunctionsExist : Prop := IsStandardIwahoriSetup E₀ T K KI ψ → IntCrit → ∀ b : IwahoriBase Z KI v,
  ∃ (ν : NearbyCycles.TraitValuation (ClosureValuationRing v.P)) (Δ : NearbyCycles.DegreeFunctions ν b.X (Fin (N - 1))), DegF D b Δ ∧ IsPulledBackFromIwahoriModel b Δ
def HeckeDegreeMonotone : Prop := IsStandardIwahoriCentralSetup E₀ T K KI ψ c → ∀ (b : IwahoriBase Z KI v) U (ν : NearbyCycles.TraitValuation (ClosureValuationRing v.P)) (Δ : NearbyCycles.DegreeFunctions ν b.X (Fin (N - 1))),
  ActsByHeckeFunctions b c U → DegF D b Δ → (∀ g j y' y, (U g).Rel y' y → Δ.deg j y ≤ Δ.deg j y') ∧
    ∀ j y' y, (U (strictOperatorIndex j)).Rel y' y → Δ.deg j y' = Δ.deg j y → ∃ m : ℕ, Δ.deg j y = m
def SubgroupDegreeLeOne : Prop := LocalComponentSurjective C ψ → HfLe D
def DegreeCellsExist : Prop := IsStandardIwahoriSetup E₀ T K KI ψ → EtOne → IntCrit → ReductionFrobeniusMatching E₀ M → ReductionConnectedLineMatching M → ∀ (b : IwahoriBase Z KI v) (ν : NearbyCycles.TraitValuation (ClosureValuationRing v.P))
  (Δ : NearbyCycles.DegreeFunctions ν b.X (Fin (N - 1))) (Cl : Finset (Fin (N - 1) → ℕ)), DegF D b Δ → IsPulledBackFromIwahoriModel b Δ → (∀ d ∈ Cl, ∀ j, d j ≤ 1) →
  ∃ Y : (Fin (N - 1) → ℕ) → b.X.M.Opens, ∀ d ∈ Cl, Δ.Lim (N - 1) d (Y d)
def HeckeOperatorsCommute₂ : Prop := IsStandardIwahoriCentralSetup E₀ T K KI ψ c → ∀ (b : IwahoriBase Z KI v) U, ActsByHeckeFunctions b c U →
  ∀ g g', (U g).hk ∘ₗ (U g').hk = (U g').hk ∘ₗ (U g).hk
end
section
variable {Z : ITower M} {KI : Subgroup (UnitarySimilitudeGroupType B C)} {v : Over k w} (b : IwahoriBase Z KI v) (c : UnitarySimilitudeGroupType B C) {ν : NearbyCycles.TraitValuation (ClosureValuationRing v.P)}
  (Bd : ℕ) (Δ : NearbyCycles.DegreeFunctions ν b.X (Fin (N - 1))) (U : Fin (N + 1) × Bool → NearbyCycles.ModelCorrespondence b.X b.X)
  (Cl : Finset (Fin (N - 1) → ℕ)) (Y : (Fin (N - 1) → ℕ) → b.X.M.Opens)
variable (mono : ∀ g j y' y, (U g).Rel y' y → Δ.deg j y ≤ Δ.deg j y')
  (strict : ∀ j y' y, (U (strictOperatorIndex j)).Rel y' y → Δ.deg j y' = Δ.deg j y → ∃ m : ℕ, Δ.deg j y = m)
  (comm : ∀ g g', (U g).hk ∘ₗ (U g').hk = (U g').hk ∘ₗ (U g).hk) (card : Cl.card ≤ Bd)
  (rounding₂ : ∀ (y : b.X.Pt) (d : Fin (N - 1) → ℕ), (∀ j, (d j : ℝ) - 1 / 2 < Δ.deg j y ∧ Δ.deg j y ≤ d j + 1 / 2) → d ∈ Cl)
  (lim : ∀ d ∈ Cl, Δ.Lim (N - 1) d (Y d)) (ext : ∀ d ∈ Cl, ∀ j, d j = 0 ∨ ∀ y, Δ.deg j y ≤ d j)
def IsCompatibleGaloisTwist (tw : ∀ g : G, g ∈ loc k v.P → EichlerShimuraIwahori.V.SemilinearAutomorphism b.X) : Prop :=
  (∀ (g : G) hg a, ClosureValuationRing.toQ v.P ((tw g hg).σ a) = (g : Qb →+* Qb) (ClosureValuationRing.toQ v.P a)) ∧
  (∀ (g : G) hg, galMap (T.f b.K') (algebraMap k Qb) (g : Qb →+* Qb) ≫ b.π = b.π ≫ (tw g hg).τG) ∧
  (∀ (g : G) hg, (mkIwahoriSystem b Bd Δ U Cl Y mono strict comm card rounding₂ lim ext).Ok (tw g hg)) ∧
  ∀ (g : G) hg, g ∈ Ine v.P → (tw g hg).Fr (ringChar (IsLocalRing.ResidueField (ClosureValuationRing v.P))) 0 ∧ ∀ x, (tw g hg).IsImagePoint x x
def EichlerShimuraCellCounts (tw : ∀ g : G, g ∈ loc k v.P → EichlerShimuraIwahori.V.SemilinearAutomorphism b.X) : Prop :=
  ∀ (g : G) hg, IsFrob k v.P g⁻¹ → (∃ p r, (tw g hg).Fr p r ∧ p ^ r = qw w) ∧ ∀ d ∈ Cl, ∃ i : Fin N,
    (mkIwahoriSystem b Bd Δ U Cl Y mono strict comm card rounding₂ lim ext).CellTwistedOperatorRelation (tw g hg) d (i.succ, false) (i.castSucc, true)
      ((qw w : ℤ) ^ (N - 1 - (i : ℕ)))
end
section
variable (Z : ITower M) (KI : Subgroup (UnitarySimilitudeGroupType B C)) (v : Over k w) (c : UnitarySimilitudeGroupType B C) (D : TorsionValuationDeterminantData M)
def TwEx : Prop := IsStandardIwahoriCentralSetup E₀ T K KI ψ c → ∀ (b : IwahoriBase Z KI v) (ν : NearbyCycles.TraitValuation (ClosureValuationRing v.P)) Bd (Δ : NearbyCycles.DegreeFunctions ν b.X (Fin (N - 1))) U Cl Y mono strict comm card rounding₂
  lim ext, ActsByHeckeFunctions b c U → DegF D b Δ →
  ∃ tw, IsCompatibleGaloisTwist b Bd Δ U Cl Y mono strict comm card rounding₂ lim ext tw
def FrCnt : Prop := IsStandardIwahoriCentralSetup E₀ T K KI ψ c → ReductionFrobeniusMatching E₀ M → ReductionConnectedLineMatching M → EtOne → ∀ (b : IwahoriBase Z KI v) (ν : NearbyCycles.TraitValuation (ClosureValuationRing v.P)) Bd (Δ : NearbyCycles.DegreeFunctions ν b.X (Fin (N - 1))) U Cl Y mono
  strict comm card rounding₂ lim ext, ActsByHeckeFunctions b c U → DegF D b Δ → ∀ tw,
  IsCompatibleGaloisTwist b Bd Δ U Cl Y mono strict comm card rounding₂ lim ext tw →
  EichlerShimuraCellCounts b Bd Δ U Cl Y mono strict comm card rounding₂ lim ext tw
end

end IwahoriModel.IwahoriLevelModel₂
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
namespace IntegralTowerCharts
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}

theorem cw_mul_cw_inv (δ : UnitarySimilitudeGroupType B C) : cw ψ δ * cw ψ δ⁻¹ = 1 := by
  show (cwG ψ δ).val * (cwG ψ δ⁻¹).val = 1
  rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]

theorem chart (D : TorsionValuationDeterminantData M) {F : Type} [Field F] (x : Sp F ⟶ M.X) : ∃ a, ⊤ ≤ x ⁻¹ᵁ D.U a := by
  let s : PrimeSpectrum F := default
  obtain ⟨a, ha⟩ := D.cov (x.base s)
  refine ⟨a, fun t _ => ?_⟩
  have : (t : PrimeSpectrum F) = s := Subsingleton.elim _ _
  show x.base t ∈ D.U a
  rw [show x.base t = x.base s from congrArg _ this]
  exact ha

end IntegralTowerCharts
end IwahoriModel.IwahoriLevelModel₂
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}

def ScalEx (B : Type) [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B] (C : AdConj k) (ψ : Spl B N w) :
    Prop :=
  ∃ δ : UnitarySimilitudeGroupType B C, ∃ c : Ew k w, cw ψ δ⁻¹ = c • (1 : Matrix (Fin N) (Fin N) (Ew k w)) ∧
    Valued.v c = WithZero.exp (-1 : ℤ)

namespace IntegralTowerCharts

theorem hf_sub {δ : UnitarySimilitudeGroupType B C} {c : Ew k w} (hδ : cw ψ δ⁻¹ = c • (1 : Matrix (Fin N) (Fin N) (Ew k w)))
    (hc : Valued.v c = WithZero.exp (-1 : ℤ)) (i : ℕ) : TorsionFlagSubgroup k w N i ⊆ kerS ψ δ := by
  rintro x ⟨y, hy, rfl⟩
  refine ⟨cw ψ δ⁻¹ *ᵥ y, fun l => ?_, ?_⟩
  · rw [hδ, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, map_mul, hc]
    calc WithZero.exp (-1 : ℤ) * Valued.v (y l) ≤ WithZero.exp (-1 : ℤ) * WithZero.exp (1 : ℤ) :=
          by gcongr; exact (hy l).2
      _ = 1 := by rw [← WithZero.exp_add]; simp
  · rw [Matrix.mulVec_mulVec, cw_mul_cw_inv, Matrix.one_mulVec]

end IntegralTowerCharts
open IntegralTowerCharts

theorem hfLe_of_scal (hs : ScalEx B C ψ) (D : TorsionValuationDeterminantData M) : HfLe D := by
  obtain ⟨δ, c, hδ, hc⟩ := hs
  intro v p i
  obtain ⟨a, ha⟩ := chart D (M.red v p).1
  obtain ⟨a', ha'⟩ := chart D (M.red v (T.act p δ)).1
  have hint : IsIntegralLocalMatrix₂ (cw ψ δ⁻¹) := fun r s => by
    rw [hδ, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs
    · rw [mul_one, hc]; exact le_of_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num)
    · simp
  have e1 := D.θ_val v p δ a a' hint ha ha'
  have e2 := D.θ_pi v p δ a a' c 1 hδ hc ha ha'
  have hS : ∑ᶠ x ∈ kerS ψ δ, D.val v p x = 1 := by
    have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
    rw [e1] at e2
    exact mul_left_cancel₀ hN (by rw [e2]; simp)
  have hfin : (kerS ψ δ ∩ Function.support (D.val v p)).Finite := by
    by_contra h
    rw [finsum_mem_eq_zero_of_infinite h] at hS
    exact zero_ne_one hS
  have hsub := hf_sub hδ hc (ψ := ψ) i
  have hsplit : kerS ψ δ = TorsionFlagSubgroup k w N i ∪ (kerS ψ δ \ TorsionFlagSubgroup k w N i) := (Set.union_sdiff_cancel hsub).symm
  rw [hsplit, finsum_mem_union' Set.disjoint_sdiff_right
    (hfin.subset (Set.inter_subset_inter_left _ hsub))
    (hfin.subset (Set.inter_subset_inter_left _ Set.sdiff_subset))] at hS
  have h0 : 0 ≤ ∑ᶠ x ∈ kerS ψ δ \ TorsionFlagSubgroup k w N i, D.val v p x :=
    finsum_nonneg fun x => finsum_nonneg fun _ => D.val_nn v p x
  linarith

theorem scalar_exists_of_localComponentSurjective (h : LocalComponentSurjective C ψ) : ScalEx B C ψ := by
  obtain ⟨u, hu⟩ := w.valuation_exists_uniformizer k
  have hv : Valued.v (u : Ew k w) = WithZero.exp (-1 : ℤ) := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    simpa using hu
  have hu0 : (u : Ew k w) ≠ 0 := (Valued.v.ne_zero_iff).1 (by rw [hv]; exact WithZero.exp_ne_zero)
  let Y : GL (Fin N) (Ew k w) := ⟨(u : Ew k w)⁻¹ • 1, (u : Ew k w) • 1, by
    rw [smul_mul_smul, Matrix.one_mul, inv_mul_cancel₀ hu0, one_smul], by
    rw [smul_mul_smul, Matrix.one_mul, mul_inv_cancel₀ hu0, one_smul]⟩
  obtain ⟨δ, -, hδ⟩ := h Y
  refine ⟨δ, u, ?_, hv⟩
  have e := cw_mul_cw_inv (ψ := ψ) δ
  rw [hδ] at e
  calc cw ψ δ⁻¹ = ((u : Ew k w) • 1 * ((u : Ew k w)⁻¹ • 1)) * cw ψ δ⁻¹ := by
        rw [smul_mul_smul, Matrix.one_mul, mul_inv_cancel₀ hu0, one_smul, Matrix.one_mul]
    _ = (u : Ew k w) • 1 := by
        rw [Matrix.mul_assoc]; erw [e]; rw [Matrix.mul_one]

variable (D : TorsionValuationDeterminantData M) in
theorem hfLeP_holds : SubgroupDegreeLeOne D := fun h => hfLe_of_scal (scalar_exists_of_localComponentSurjective h) D

end IwahoriModel.IwahoriLevelModel₂
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ} [∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb]
  {Z : ITower M} {KI : Subgroup (UnitarySimilitudeGroupType B C)} {v : Over k w}
theorem deg_mem (D : TorsionValuationDeterminantData M) (b : IwahoriBase Z KI v) {ν : NearbyCycles.TraitValuation (ClosureValuationRing v.P)} (Δ : NearbyCycles.DegreeFunctions ν b.X (Fin (N - 1)))
    (h : HfLe D) (hΔ : DegF D b Δ) (j : Fin (N - 1)) (y : b.X.Pt) : 0 ≤ Δ.deg j y ∧ Δ.deg j y ≤ 1 := by
  obtain ⟨p, rfl⟩ := b.ptI_surj y
  rw [hΔ j p]
  exact ⟨finsum_nonneg fun x => finsum_nonneg fun _ => D.val_nn v p x, h v p _⟩
def zeroOneVectors (N : ℕ) : Finset (Fin (N - 1) → ℕ) := Fintype.piFinset fun _ => ({0, 1} : Finset ℕ)
theorem card_zeroOneVectors (N : ℕ) : (zeroOneVectors N).card = 2 ^ (N - 1) := by
  rw [zeroOneVectors, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl
theorem mem_zeroOneVectors {N : ℕ} {d : Fin (N - 1) → ℕ} : d ∈ zeroOneVectors N ↔ ∀ j, d j ≤ 1 := by
  rw [zeroOneVectors, Fintype.mem_piFinset]
  refine forall_congr' fun j => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega
theorem clOf (D : TorsionValuationDeterminantData M) (b : IwahoriBase Z KI v) {ν : NearbyCycles.TraitValuation (ClosureValuationRing v.P)} (Δ : NearbyCycles.DegreeFunctions ν b.X (Fin (N - 1)))
    (h : HfLe D) (hΔ : DegF D b Δ) : ∃ Cl : Finset (Fin (N - 1) → ℕ), Cl.card ≤ 2 ^ (N - 1) ∧
    (∀ (y : b.X.Pt) (d : Fin (N - 1) → ℕ), (∀ j, (d j : ℝ) - 1 / 2 < Δ.deg j y ∧ Δ.deg j y ≤ d j + 1 / 2) → d ∈ Cl) ∧
    (∀ d ∈ Cl, ∀ j, d j = 0 ∨ ∀ y, Δ.deg j y ≤ d j) ∧ ∀ d ∈ Cl, ∀ j, d j ≤ 1 := by
  refine ⟨zeroOneVectors N, (card_zeroOneVectors N).le, fun y d hd => mem_zeroOneVectors.2 fun j => ?_, fun d hd j => ?_, fun d hd => mem_zeroOneVectors.1 hd⟩
  · have h1 := (deg_mem D b Δ h hΔ j y).2
    have h2 := (hd j).1
    have h3 : (d j : ℝ) < 2 := by linarith
    have h4 : d j < 2 := by exact_mod_cast h3
    omega
  · have h1 := mem_zeroOneVectors.1 hd j
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1 with h0 | h0
    · exact Or.inl h0
    · refine Or.inr fun y => ?_
      rw [h0, Nat.cast_one]
      exact (deg_mem D b Δ h hΔ j y).2
end IwahoriModel.IwahoriLevelModel₂
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}
section
variable (KI : Subgroup (UnitarySimilitudeGroupType B C)) (c : UnitarySimilitudeGroupType B C) (D : TorsionValuationDeterminantData M)
def SumMono : Prop := IsStandardIwahoriCentralSetup E₀ T K KI ψ c → ∀ (v : Over k w) p δ (g : Fin (N + 1) × Bool) (j : ℕ), j < N →
  EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c g.1 g.2 δ ≠ 0 → ∑ᶠ x ∈ TorsionFlagSubgroup k w N (j + 1), D.val v p x ≤ ∑ᶠ x ∈ TorsionFlagSubgroup k w N (j + 1), D.val v (T.act p δ) x
def SumStr : Prop := IsStandardIwahoriCentralSetup E₀ T K KI ψ c → ∀ (v : Over k w) p δ (j : Fin (N - 1)),
  EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c (strictOperatorIndex j).1 (strictOperatorIndex j).2 δ ≠ 0 →
  ∑ᶠ x ∈ TorsionFlagSubgroup k w N (j.val + 1), D.val v (T.act p δ) x = ∑ᶠ x ∈ TorsionFlagSubgroup k w N (j.val + 1), D.val v p x →
  ∃ m : ℕ, ∑ᶠ x ∈ TorsionFlagSubgroup k w N (j.val + 1), D.val v p x = m
end
variable [∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb]
theorem heckeDegreeMonotone_of_sum_mono_of_strict (Z : ITower M) (KI : Subgroup (UnitarySimilitudeGroupType B C)) (v : Over k w) (c : UnitarySimilitudeGroupType B C) (D : TorsionValuationDeterminantData M)
    (hm : SumMono KI c D) (hs : SumStr KI c D) : HeckeDegreeMonotone Z KI v c D := by
  intro s b U ν Δ hU hΔ
  refine ⟨fun g j y' y hr => ?_, fun j y' y hr heq => ?_⟩
  · obtain ⟨p, δ, rfl, rfl, hne⟩ := hU.2 g y' y hr
    rw [hΔ j p, hΔ j (T.act p δ)]
    exact hm s v p δ g j.val (by have := j.isLt; omega) hne
  · obtain ⟨p, δ, rfl, rfl, hne⟩ := hU.2 _ y' y hr
    rw [hΔ j p, hΔ j (T.act p δ)] at heq
    rw [hΔ j p]
    exact hs s v p δ j hne heq
def towerHeckeSum (T : Tower C I) (KI : Subgroup (UnitarySimilitudeGroupType B C)) (ψ : Spl B N w) (c : UnitarySimilitudeGroupType B C) (g : Fin (N + 1) × Bool) (p : T.Pt) :
    T.Pt →₀ ℤ := ∑ᶠ δ : UnitarySimilitudeGroupType B C ⧸ KI, EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c g.1 g.2 δ.out • Finsupp.single (T.act p δ.out) 1
def HeckeSumsCommute (T : Tower C I) (KI : Subgroup (UnitarySimilitudeGroupType B C)) (ψ : Spl B N w) (c : UnitarySimilitudeGroupType B C) : Prop :=
  IsStandardIwahoriCentralSetup E₀ T K KI ψ c → ∀ (α : Type) (q : T.Pt → α), (∀ p p', q p = q p' ↔ ∃ a ∈ KI, p' = T.act p a) →
  ∀ g g' p, ((Finsupp.linearCombination ℤ (towerHeckeSum T KI ψ c g)) (towerHeckeSum T KI ψ c g' p)).mapDomain q =
    ((Finsupp.linearCombination ℤ (towerHeckeSum T KI ψ c g')) (towerHeckeSum T KI ψ c g p)).mapDomain q
theorem mapDomain_finsum {ι α β : Type} (f : α → β) (a : ι → ℤ) (x : ι → α) :
    (∑ᶠ i, a i • Finsupp.single (x i) (1 : ℤ)).mapDomain f = ∑ᶠ i, a i • Finsupp.single (f (x i)) (1 : ℤ) := by
  simp only [Finsupp.smul_single_one]
  have hs : ∀ {γ : Type} (y : ι → γ), Function.support (fun i => Finsupp.single (y i) (a i)) = Function.support a :=
    fun y => by ext i; simp [Finsupp.single_eq_zero]
  by_cases h : (Function.support a).Finite
  · rw [← Finsupp.mapDomain.addMonoidHom_apply, AddMonoidHom.map_finsum _ (by unfold Function.HasFiniteSupport; rwa [hs])]
    simp [Finsupp.mapDomain_single]
  · rw [finsum_of_infinite_support (by rwa [hs]), finsum_of_infinite_support (by rwa [hs]), Finsupp.mapDomain_zero]
theorem heckeOperator_eq_mapDomain_towerHeckeSum {Z : ITower M} {KI : Subgroup (UnitarySimilitudeGroupType B C)} {v : Over k w} (b : IwahoriBase Z KI v) (c : UnitarySimilitudeGroupType B C)
    (U : Fin (N + 1) × Bool → NearbyCycles.ModelCorrespondence b.X b.X) (hU : ActsByHeckeFunctions b c U) (g : Fin (N + 1) × Bool) (z : T.Pt →₀ ℤ) :
    (U g).hk (z.mapDomain b.ptI) = ((Finsupp.linearCombination ℤ (towerHeckeSum T KI ψ c g)) z).mapDomain b.ptI := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [Finsupp.mapDomain_add, map_add, hx, hy, map_add, Finsupp.mapDomain_add]
  | single q r =>
    rw [Finsupp.mapDomain_single, Finsupp.linearCombination_single, Finsupp.mapDomain_smul,
      ← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, hU.1 g q, towerHeckeSum, mapDomain_finsum, smul_eq_mul, mul_one]
theorem comP_of_heckeSumsCommute (Z : ITower M) (KI : Subgroup (UnitarySimilitudeGroupType B C)) (v : Over k w) (c : UnitarySimilitudeGroupType B C)
    (h : HeckeSumsCommute (E₀ := E₀) (K := K) T KI ψ c) : HeckeOperatorsCommute₂ Z KI v c := by
  intro s b U hU g g'
  refine Finsupp.lhom_ext fun y r => ?_
  obtain ⟨p, rfl⟩ := b.ptI_surj y
  rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul]
  congr 1
  have e1 : Finsupp.single (b.ptI p) (1 : ℤ) = (Finsupp.single p 1).mapDomain b.ptI := by
    rw [Finsupp.mapDomain_single]
  simp only [LinearMap.comp_apply, e1, heckeOperator_eq_mapDomain_towerHeckeSum b c U hU, Finsupp.linearCombination_single, one_smul]
  exact h s _ b.ptI b.ptI_eq g g' p
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel
namespace TorsionDegreeIdentity
open UnitarySimilitudeShimura IwahoriLevelModel₂
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}

theorem cw_map_mul (a b : UnitarySimilitudeGroupType B C) : cw ψ (a * b) = cw ψ a * cw ψ b := by
  show (cwG ψ (a * b)).val = (cwG ψ a).val * (cwG ψ b).val
  rw [map_mul, Units.val_mul]

theorem cw_inv_mul_cw (a : UnitarySimilitudeGroupType B C) : cw ψ a⁻¹ * cw ψ a = 1 := by
  rw [← cw_map_mul, inv_mul_cancel]
  show (cwG ψ (1 : UnitarySimilitudeGroupType B C)).val = 1
  rw [map_one, Units.val_one]

theorem cw_mul_cw_inv_eq_one (a : UnitarySimilitudeGroupType B C) : cw ψ a * cw ψ a⁻¹ = 1 := by
  rw [← cw_map_mul, mul_inv_cancel]
  show (cwG ψ (1 : UnitarySimilitudeGroupType B C)).val = 1
  rw [map_one, Units.val_one]

def basisTorsionSpan (k : Fld) [NumberField k] (w : Pl k) (N : ℕ) (P : Fin N → Prop) : Set (TorsionPointQuotient k w N) :=
  {x | ∃ y : Fin N → Ew k w, (∀ l, (¬ P l → y l = 0) ∧ Valued.v (y l) ≤ WithZero.exp (1 : ℤ)) ∧
    x = (y : TorsionPointQuotient k w N)}

theorem torsionFlagSubgroup_eq (i : ℕ) : TorsionFlagSubgroup k w N i = basisTorsionSpan k w N (fun l => l.val < i) := by
  ext x
  simp only [TorsionFlagSubgroup, basisTorsionSpan, Set.mem_setOf_eq, not_lt]

theorem mem_standardLattice (y : Fin N → Ew k w) : y ∈ standardLattice k w N ↔ IsIntegralVector₆ y := Iff.rfl

theorem mk_eq (a b : Fin N → Ew k w) (h : IsIntegralVector₆ (-a + b)) : (a : TorsionPointQuotient k w N) = (b : TorsionPointQuotient k w N) :=
  (QuotientAddGroup.eq).2 h

theorem basisTorsionSpan_inter_subset (P Q : Fin N → Prop) :
    basisTorsionSpan k w N P ∩ basisTorsionSpan k w N Q ⊆ basisTorsionSpan k w N (fun l => P l ∧ Q l) := by
  rintro x ⟨⟨y, hy, rfl⟩, ⟨y', hy', e⟩⟩
  refine ⟨fun l => if P l ∧ Q l then y l else 0, fun l => ⟨fun h => by simp [h], ?_⟩, ?_⟩
  · show Valued.v (if P l ∧ Q l then y l else 0) ≤ _
    split_ifs
    · exact (hy l).2
    · simp
  · have hd := (QuotientAddGroup.eq).1 e
    apply mk_eq
    intro l
    have hl := hd l
    simp only [Pi.add_apply, Pi.neg_apply] at hl ⊢
    by_cases hp : P l
    · by_cases hq : Q l
      · simp [hp, hq]
      · rw [(hy' l).1 hq] at hl
        rw [if_neg (fun h => hq h.2)]
        exact hl
    · rw [(hy l).1 hp, if_neg (fun h => hp h.1)]; simp

theorem basisTorsionSpan_mono {P Q : Fin N → Prop} (h : ∀ l, P l → Q l) : basisTorsionSpan k w N P ⊆ basisTorsionSpan k w N Q := by
  rintro x ⟨y, hy, rfl⟩
  exact ⟨y, fun l => ⟨fun hq => (hy l).1 (fun hp => hq (h l hp)), (hy l).2⟩, rfl⟩

theorem kerS_diag {u : Ew k w} (hu : Valued.v u = WithZero.exp (-1 : ℤ)) (P : Fin N → Prop) [DecidablePred P]
    {ε : UnitarySimilitudeGroupType B C}
    (h : cw ψ ε = Matrix.diagonal (fun i => if P i then u⁻¹ else 1)) : kerS ψ ε = basisTorsionSpan k w N P := by
  have hu0 : u ≠ 0 := (Valued.v.ne_zero_iff).1 (by rw [hu]; exact WithZero.exp_ne_zero)
  have hui : Valued.v u⁻¹ = WithZero.exp (1 : ℤ) := by rw [map_inv₀, hu, ← WithZero.exp_neg]; simp
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun l => if P l then u⁻¹ * y l else 0, fun l => ⟨fun h => by simp [h], ?_⟩, ?_⟩
    · show Valued.v (if P l then u⁻¹ * y l else 0) ≤ _
      split_ifs
      · rw [map_mul, hui]
        calc WithZero.exp (1 : ℤ) * Valued.v (y l) ≤ WithZero.exp (1 : ℤ) * 1 := by gcongr; exact hy l
          _ = _ := mul_one _
      · simp
    · apply mk_eq
      intro l
      simp only [Pi.add_apply, Pi.neg_apply, h, Matrix.mulVec_diagonal]
      by_cases hp : P l
      · simp [hp]
      · simpa [hp] using hy l
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun l => if P l then u * y l else 0, fun l => ?_, ?_⟩
    · show Valued.v (if P l then u * y l else 0) ≤ 1
      split_ifs
      · rw [map_mul, hu]
        calc WithZero.exp (-1 : ℤ) * Valued.v (y l) ≤ WithZero.exp (-1 : ℤ) * WithZero.exp (1 : ℤ) := by
              gcongr; exact (hy l).2
          _ = 1 := by rw [← WithZero.exp_add]; simp
      · simp
    · congr 1
      funext l
      simp only [h, Matrix.mulVec_diagonal]
      by_cases hp : P l
      · simp [hp, ← mul_assoc, inv_mul_cancel₀ hu0]
      · simp [hp, (hy l).1 hp]

end TorsionDegreeIdentity
end IwahoriModel
end
end
