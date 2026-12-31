import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.Defs
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.ArithmeticModules
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.GroupRingModules
import Gln.Reciprocity.RegularWeight.Lattices.IntegralStructures.LatticesOverPID
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField

noncomputable section
namespace FramedDeformation

def TameGen (p : ℕ) (F : Fld) (P : Ideal Zb) (τ : G) : Prop := τ ∈ Ine P ⊓ Gal F ∧
  ∀ (Δ : Type) [Group Δ] (f : G → Δ), IsHom (Ine P ⊓ Gal F) f → LocalLiftingRing.Sm (Ine P ⊓ Gal F) f →
    (∀ g ∈ Ine P ⊓ Gal F, ∃ a : ℕ, f g ^ p ^ a = 1) → ∀ g ∈ Ine P ⊓ Gal F, f g ∈ Subgroup.zpowers (f τ)

structure TaylorWilesPrimes (q : ℕ) where
  P : Fin q → Ideal Zb
  φ : Fin q → G
  τ : Fin q → G
structure TaylorWilesPrimes.Ok {q : ℕ} (Q : TaylorWilesPrimes q) (p n : ℕ) (F L : Fld) (T : Finset (Ideal Zb)) : Prop where
  max : ∀ i, (Q.P i).IsMaximal
  out : ∀ i, PolarisedDeformation.GreenbergWilesCohomology.Out F T (Q.P i)
  inj : ∀ i j, Same F (Q.P i) (Q.P j) → i = j
  split : ∀ i, AutomorphyLiftingStatement.loc F (Q.P i) ≤ Gal L ⊓ Gal (cyc (p ^ (n + 2)))
  frob : ∀ i, IsFrob F (Q.P i) (Q.φ i)
  tame : ∀ i, TameGen p F (Q.P i) (Q.τ i)

abbrev FramedPlace (F : Fld) (T : Finset (Ideal Zb)) : Type := T ⊕ InfinitePlace F
def dgp (F : Fld) (T : Finset (Ideal Zb)) (c : InfinitePlace F → Gal F) : FramedPlace F T → Subgroup G
  | Sum.inl P => AutomorphyLiftingStatement.loc F P.1
  | Sum.inr v => Subgroup.zpowers (c v : G)

section
variable {Λ ω : Type} [CommRing Λ] [Fintype ω]
def act {D : Type} [AddCommGroup D] [Module Λ D] (X : Matrix ω ω Λ) (v : ω → D) : ω → D :=
  fun i => ∑ j, X i j • v j
def Coc (F : Fld) (a : G → Matrix ω ω Λ) (T : Finset (Ideal Zb)) {q : ℕ} (Q : Fin q → Ideal Zb)
    {D : Type} [AddCommGroup D] [Module Λ D] (x : Gal F → ω → D) : Prop :=
  (∀ g h : Gal F, x (g * h) = x g + act (a g) (x h)) ∧
  (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : Gal F, (g : G) ∈ Gal N → x g = 0) ∧
  ∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out F T P → (∀ i, ¬ Same F (Q i) P) →
    ∀ g : Gal F, (g : G) ∈ Ine P → x g = 0
abbrev SelmerCoordinate (F : Fld) (T : Finset (Ideal Zb)) (ω : Type) (q k : ℕ) : Type :=
  (Gal F × ω) ⊕ (FramedPlace F T × ω) ⊕ (Fin q × Fin k)
def SelmerFunctor (F : Fld) (a : G → Matrix ω ω Λ) (T : Finset (Ideal Zb)) (c : InfinitePlace F → Gal F) {q k : ℕ}
    (Q : TaylorWilesPrimes q) (e : Fin q → Fin k → ω → Λ) (D : Type) [AddCommGroup D] [Module Λ D] :
    Set (SelmerCoordinate F T ω q k → D) :=
  {s | Coc F a T Q.P (fun g i => s (Sum.inl (g, i))) ∧
    (∀ (v : FramedPlace F T) (g : Gal F), (g : G) ∈ dgp F T c v → (fun i => s (Sum.inl (g, i))) =
      act (a g) (fun i => s (Sum.inr (Sum.inl (v, i)))) - fun i => s (Sum.inr (Sum.inl (v, i)))) ∧
    ∀ (i : Fin q) (g : Gal F), (g : G) = Q.τ i → ∀ j,
      s (Sum.inl (g, j)) = ∑ b, e i b j • s (Sum.inr (Sum.inr (i, b)))}
def twistedDualAction₂ (a : G → Matrix ω ω Λ) (ε : G → Λ) (g : G) : Matrix ω ω Λ := ε g • (a g⁻¹)ᵀ
def DualKill (F : Fld) (a : G → Matrix ω ω Λ) (ε : G → Λ) (T : Finset (Ideal Zb)) {q k : ℕ} (Q : TaylorWilesPrimes q)
    (e : Fin q → Fin k → ω → Λ) (β : Λ) : Prop :=
  ∀ (D : Type) [AddCommGroup D] [Module Λ D] [Finite D],
    (∀ m : ω → D, (∀ g ∈ Gal F, act (twistedDualAction₂ a ε g) m = m) → β • m = 0) ∧
    ∀ x : Gal F → ω → D, Coc F (twistedDualAction₂ a ε) T (Fin.elim0 : Fin 0 → Ideal Zb) x →
      (∀ (i : Fin q) (g : Gal F), (g : G) = Q.φ i → ∀ b, ∑ j, e i b j • x g j = 0) →
      ∃ m : ω → D, ∀ g : Gal F, β • x g = act (twistedDualAction₂ a ε g) m - m

structure IsUnramifiedTorsionGaloisModule (p N : ℕ) (F : Fld) [DecidableEq ω] (a : G → Matrix ω ω Λ) (ε : G → Λ)
    (T : Finset (Ideal Zb)) (c : InfinitePlace F → Gal F) : Prop where
  prime : p.Prime
  tr : TR F
  fin : Finite Λ
  loc : IsLocalRing Λ
  char : (p : Λ) ^ N = 0
  hom : IsHom (Gal F) a
  one : a 1 = 1
  sm : LocalLiftingRing.Sm (Gal F) a
  cyc : ∀ g ∈ Gal F, ∀ n : ℕ, (∀ ζ : Qb, ζ ^ p ^ N = 1 → g ζ = ζ ^ n) → ε g = n
  reps : PolarisedDeformation.GreenbergWilesCohomology.Reps F T
  ne : T.Nonempty
  ell : ∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out F T P → (p : Zb) ∉ P
  unr : ∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out F T P → ∀ g ∈ Ine P ⊓ Gal F, a g = 1
  conj : ∀ v, WeilDeligneTheory.IsConjAt F v (c v)
end

namespace T
def PoitouTateModPrimePow : Prop := ∀ (p N : ℕ) (F : Fld) (Λ ω : Type) [CommRing Λ] [Fintype ω] [DecidableEq ω]
  (a : G → Matrix ω ω Λ) (ε : G → Λ) (T : Finset (Ideal Zb)) (c : InfinitePlace F → Gal F) (q k : ℕ)
  (Q : TaylorWilesPrimes q) (e : Fin q → Fin k → ω → Λ) (β : Λ), IsUnramifiedTorsionGaloisModule p N F a ε T c → Q.Ok p N F F T →
  (∀ i b, ∀ g ∈ AutomorphyLiftingStatement.loc F (Q.P i), a g *ᵥ e i b = e i b) → DualKill F a ε T Q e β →
  QuasiProjectiveRepresenting Λ (SelmerFunctor F a T c Q e) ((2 * β) ^ 6) (Nat.card ω + q * k)
def TameEx : Prop := ∀ (p : ℕ) (F : Fld) (P : Ideal Zb), p.Prime → FiniteDimensional ℚ F → P.IsMaximal →
  (p : Zb) ∉ P → ∃ τ, TameGen p F P τ
def ExistsTaylorWilesPrimes : Prop := ∀ (p N : ℕ) (F L : Fld) (Λ ω : Type) [CommRing Λ] [Fintype ω] [DecidableEq ω]
  (a : G → Matrix ω ω Λ) (ε : G → Λ) (T : Finset (Ideal Zb)) (c : InfinitePlace F → Gal F) (u k : ℕ)
  (h : Fin u → G) (e : Fin u → Fin k → ω → Λ) (β : Λ) (σ₀ : G) (M : Fld) (K : ℕ → Fld),
  IsUnramifiedTorsionGaloisModule p N F a ε T c → PolarisedDeformation.CM F L → FiniteDimensional ℚ M → GalOver F M → L ≤ M →
  (∀ g ∈ Gal M, a g = 1) → (∀ n, FiniteDimensional ℚ (K n)) →
  (∀ n, ∀ g ∈ Gal L, ∀ g' ∈ Gal L, g * g' * g⁻¹ * g'⁻¹ ∈ Gal (K n)) →
  (∀ i, h i ∈ Gal L ∧ ∀ n, h i ∈ Gal (cyc (p ^ n))) →
  (∀ w : ω → Λ, β • w ∈ Submodule.span Λ {x | ∃ g ∈ Gal F, ∃ i b, x = a g *ᵥ e i b}) →
  σ₀ ∈ Gal L → (∀ g ∈ Gal L, σ₀ * g * σ₀⁻¹ * g⁻¹ ∈ Gal M) → a σ₀ = 1 → ε σ₀ - 1 ∣ β →
  ∃ (q : ℕ) (ι : Fin q → Fin u) (Q : ℕ → TaylorWilesPrimes q), ∀ n, (Q n).Ok p (N + n) F L T ∧
    (∀ i, Dec ((Q n).P i) ≤ Gal L ∧ (h (ι i))⁻¹ * (Q n).φ i ∈ Gal M ⊓ Gal (K n)) ∧
    DualKill F a ε T (Q n) (fun i => e (ι i)) ((2 * β) ^ 3)
end T
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation

abbrev BlockMatrix₃ (m : ℕ) (A : Type) : Type := Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) A
section
variable {m : ℕ} {A : Type} [CommRing A]
def SplitSymmetricForm (m : ℕ) (A : Type) [CommRing A] : BlockMatrix₃ m A := Matrix.fromBlocks 0 1 1 0
structure IsBlockInducedHom (pol : Prop) (L : Fld) (H : Subgroup G) (a : G → A) (r : G → BlockMatrix₃ m A) : Prop where
  hom : IsHom H r
  one : r 1 = 1
  ev : ∀ g ∈ H, g ∈ Gal L → (r g).toBlocks₁₂ = 0 ∧ (r g).toBlocks₂₁ = 0
  od : ∀ g ∈ H, g ∉ Gal L → (r g).toBlocks₁₁ = 0 ∧ (r g).toBlocks₂₂ = 0
  orth : pol → ∀ g ∈ H, r g * SplitSymmetricForm m A * (r g)ᵀ = a g • SplitSymmetricForm m A
def IsIdentityComponentMultiplierOne (pol : Prop) (α : BlockMatrix₃ m A) : Prop :=
  α.toBlocks₁₂ = 0 ∧ α.toBlocks₂₁ = 0 ∧ (pol → α * SplitSymmetricForm m A * αᵀ = SplitSymmetricForm m A)
def UnrO (F : Fld) (T : Finset (Ideal Zb)) {q : ℕ} (Q : Fin q → Ideal Zb) (r : G → BlockMatrix₃ m A) : Prop :=
  ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out F T P → (∀ i, ¬ Same F (Q i) P) → ∀ g ∈ Ine P ⊓ Gal F, r g = 1
def TaylorWilesRelation (pol : Prop) {q k : ℕ} (ex : Fin k → ℕ) (Q : TaylorWilesPrimes q) (r : G → BlockMatrix₃ m A) (η : Fin q → Fin k → A) :
    Prop := ∀ i, (r (Q.τ i)).toBlocks₁₁ = 1 + ∑ b, η i b • (r (Q.φ i)).toBlocks₁₁ ^ ex b ∧
      (¬ pol → (r (Q.τ i)).toBlocks₂₂ = 1)
abbrev Omg (m : ℕ) (pol : Prop) : Type := {x : Bool × Fin m × Fin m // pol → x.1 = true}
def blockCoordinate₂ (pol : Prop) {D : Type} (X : BlockMatrix₃ m D) (x : Omg m pol) : D :=
  if x.1.1 then X (Sum.inl x.1.2.1) (Sum.inl x.1.2.2) else X (Sum.inr x.1.2.1) (Sum.inr x.1.2.2)
def lie (pol : Prop) (X : Matrix (Fin m) (Fin m) A) : BlockMatrix₃ m A :=
  Matrix.fromBlocks X 0 0 (if pol then -Xᵀ else 0)
def bas (pol : Prop) (A : Type) [CommRing A] (x : Omg m pol) : BlockMatrix₃ m A :=
  if x.1.1 then lie pol (Matrix.single x.1.2.1 x.1.2.2 1)
  else Matrix.fromBlocks 0 0 0 (Matrix.single x.1.2.1 x.1.2.2 1)
def adW (pol : Prop) (r : G → BlockMatrix₃ m A) (g : G) : Matrix (Omg m pol) (Omg m pol) A :=
  Matrix.of fun x y => blockCoordinate₂ pol (r g * bas pol A y * r g⁻¹) x
def eW (pol : Prop) {k : ℕ} (ex : Fin k → ℕ) (r : G → BlockMatrix₃ m A) (φ : G) (b : Fin k) : Omg m pol → A :=
  blockCoordinate₂ pol (lie pol ((r φ).toBlocks₁₁ ^ ex b))
end

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}
structure IsContinuousLift (pol : Prop) (L : Fld) (a : G → OE E) (r₀ : G → BlockMatrix₃ m (OE E)) (H : Subgroup G) (A : CompleteNoetherianLocalAlgebra E)
    (r : G → BlockMatrix₃ m A.R) : Prop where
  gh : IsBlockInducedHom pol L H (fun g => algebraMap _ A.R (a g)) r
  cont : ∀ K : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ H, g ∈ Gal N → ∀ i j,
    (r g - 1) i j ∈ maximalIdeal A.R ^ K
  red : ∀ g ∈ H, ∀ i j, r g i j - algebraMap _ A.R (r₀ g i j) ∈ maximalIdeal A.R
structure IsIntegralLift (pol : Prop) (L : Fld) (a : G → OE E) (r₀ : G → BlockMatrix₃ m (OE E)) (H : Subgroup G)
    (r : G → BlockMatrix₃ m (OE E)) : Prop where
  gh : IsBlockInducedHom pol L H a r
  cont : ∀ ε > (0 : ℝ), ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ H, g ∈ Gal N → ∀ i j,
    ‖((r g - 1) i j : Ql l)‖ ≤ ε
  red : ∀ g ∈ H, ∀ i j, ‖((r g i j - r₀ g i j : OE E) : Ql l)‖ < 1
def IsLoc (pol : Prop) (L : Fld) (a : G → OE E) (r₀ : G → BlockMatrix₃ m (OE E)) {ι : Type} (D : ι → Subgroup G)
    (R₀ : CompleteNoetherianLocalAlgebra E) (ρ : ι → G → BlockMatrix₃ m R₀.R) : Prop := (∀ v, IsContinuousLift pol L a r₀ (D v) R₀ (ρ v)) ∧
  ∀ (A : CompleteNoetherianLocalAlgebra E) (σ : ι → G → BlockMatrix₃ m A.R), (∀ v, IsContinuousLift pol L a r₀ (D v) A (σ v)) →
    ∃! f : R₀.R →ₐ[OE E] A.R, ∀ v, ∀ g ∈ D v, (ρ v g).map f = σ v g
def IsFrameInvariantIdeal (pol : Prop) {ι : Type} (D : ι → Subgroup G) {R₀ : CompleteNoetherianLocalAlgebra E} (ρ : ι → G → BlockMatrix₃ m R₀.R)
    (J : Ideal R₀.R) : Prop := ∀ (y y' : Pt R₀) (α : ι → BlockMatrix₃ m (Ql l)), (∀ v, IsIdentityComponentMultiplierOne pol (α v) ∧ IsUnit (α v)) →
  (∀ v, ∀ g ∈ D v, (ρ v g).map y' * α v = α v * (ρ v g).map y) → y ∈ V R₀ J → y' ∈ V R₀ J

abbrev Trc (E' : Cf l) (K : ℕ) : Type := OE E' ⧸ Ideal.span {(l : OE E') ^ K}
def HasRepresentativeNear {E' : Cf l} {K : ℕ} (ε : ℝ) (x : Trc E' K) (w : Ql l) : Prop :=
  ∃ o : OE E', Ideal.Quotient.mk _ o = x ∧ ‖(o : Ql l) - w‖ ≤ ε

structure GlobalLiftingData (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) : Type 1 where
  pol : Prop
  F : Fld
  L : Fld
  T : Finset (Ideal Zb)
  c : InfinitePlace F → Gal F
  a : G → OE E
  R' : G → BlockMatrix₃ m (OE E)
  R₀ : CompleteNoetherianLocalAlgebra E
  ρ : FramedPlace F T → G → BlockMatrix₃ m R₀.R
  J : Ideal R₀.R
structure GlobalLiftingData.Ok (D : GlobalLiftingData l E m) : Prop where
  fd : FiniteDimensional ℚ_[l] E
  pos : 0 < m
  cm : CM D.F D.L
  reps : GreenbergWilesCohomology.Reps D.F D.T
  ne : D.T.Nonempty
  ell : ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out D.F D.T P → (l : Zb) ∉ P
  split : ∀ P ∈ D.T, AutomorphyLiftingStatement.loc D.F P ≤ Gal D.L
  conj : ∀ v, WeilDeligneTheory.IsConjAt D.F v (D.c v)
  lift : IsIntegralLift D.pol D.L D.a D.R' (Gal D.F) D.R'
  unr : UnrO D.F D.T (Fin.elim0 : Fin 0 → Ideal Zb) D.R'
  sym : D.pol → ∀ v, D.a (D.c v) = 1
  locR : IsLoc D.pol D.L D.a D.R' (dgp D.F D.T D.c) D.R₀ D.ρ
  inv : IsFrameInvariantIdeal D.pol (dgp D.F D.T D.c) D.ρ D.J
  irr : Submodule.span (Ql l) {X | ∃ g ∈ Gal D.L, X = (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l)} = ⊤
  reg : ∃ h ∈ Gal D.L, ∃ t : Fin m → OE E, Function.Injective t ∧
    (D.R' h).toBlocks₁₁.charpoly = ∏ i, (Polynomial.X - Polynomial.C (t i))

def GalPt (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ) {q k : ℕ} (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (Dn : ℕ → Set G)
    (ε : ℝ) (η : Fin q → Fin k → Ql l) (x : (ℕ → G) → Ql l) : Prop :=
  ∃ (E' : Cf l) (hE : E ≤ E') (y : Pt D.R₀), FiniteDimensional ℚ_[l] E' ∧ y ∈ V D.R₀ D.J ∧ ∀ K : ℕ,
    ∃ (r : ℕ → G → BlockMatrix₃ m (Trc E' K)) (η' : Fin q → Fin k → Trc E' K), (∀ i b, HasRepresentativeNear 0 (η' i b) (η i b)) ∧
      (∀ᶠ n in (U : Filter ℕ),
        IsBlockInducedHom D.pol D.L (Gal D.F) (fun g => Ideal.Quotient.mk _ ⟨D.a g, hE (D.a g).2.1, (D.a g).2.2⟩) (r n) ∧
        Sm (Gal D.F) (r n) ∧ UnrO D.F D.T (Q n).P (r n) ∧ TaylorWilesRelation D.pol ex (Q n) (r n) η' ∧
        (∀ g ∈ Gal D.F, ∀ i j, HasRepresentativeNear ε (r n g i j) (D.R' g i j)) ∧
        ∀ v, ∀ g ∈ dgp D.F D.T D.c v, ∀ i j, HasRepresentativeNear 0 (r n g i j) (y (D.ρ v g i j))) ∧
      ∀ γ : ℕ → G, (∀ n, γ n ∈ Dn n) →
        ∀ᶠ n in (U : Filter ℕ), HasRepresentativeNear 0 (r n (γ n)).toBlocks₁₁.trace (x γ)
def TrLim (U : Ultrafilter ℕ) (Dn : ℕ → Set G) (R : G → BlockMatrix₃ m (OE E)) (x : (ℕ → G) → OE E) : Prop :=
  ∀ γ : ℕ → G, (∀ n, γ n ∈ Dn n) → Tendsto (fun n => (((R (γ n)).toBlocks₁₁.trace : OE E) : Ql l))
    (U : Filter ℕ) (nhds (x γ : Ql l))

structure AutIn (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ) {q k : ℕ} (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q)
    (Dn : ℕ → Set G) (B : CompleteNoetherianLocalAlgebra E) (η : Fin q → Fin k → B.R) (X : (ℕ → G) → B.R) (z₀ : OPt B) (D₀ : ℕ) :
    Prop where
  free : (U : Filter ℕ) ≤ atTop
  den : ∀ n, Dn n ⊆ Gal D.L ∧ (Gal D.L : Set G) ⊆ closure (Dn n)
  dom : IsDomain B.R
  dim : (D₀ + 1 : ℕ) ≤ quotientKrullDim B ⊥
  eta : ∀ i b, z₀ (η i b) = 0
  seed : TrLim U Dn D.R' fun γ => z₀ (X γ)
  iso : ∀ P : Ideal B.R, P.IsPrime → P ≤ RingHom.ker z₀ → (∀ i b, η i b ∈ P) →
    (∀ γ, (∀ n, γ n ∈ Dn n) → X γ - algebraMap _ _ (z₀ (X γ)) ∈ P) → P = RingHom.ker z₀
  gal : ∃ g : B.R, g ≠ 0 ∧ ∀ ε > (0 : ℝ), ∃ ε' > (0 : ℝ), ∀ z : Pt B, (∀ s, z₀ s = 0 → ‖z s‖ ≤ ε') → z g ≠ 0 →
    GalPt D U ex Q Dn ε (fun i b => z (η i b)) fun γ => z (X γ)

structure FiniteRingPathData (D : GlobalLiftingData l E m) (ϖ : OE E) (N : ℕ) (R : G → BlockMatrix₃ m (OE E)) (A Λ : CompleteNoetherianLocalAlgebra E)
    (j : Λ.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R) (a₀ a₁ : OPt A) (rt : G → BlockMatrix₃ m Λ.R) : Prop where
  fin : Finite Λ.R
  liftR : IsIntegralLift D.pol D.L D.a D.R' (Gal D.F) R
  unrR : UnrO D.F D.T (Fin.elim0 : Fin 0 → Ideal Zb) R
  lift : IsContinuousLift D.pol D.L D.a D.R' (Gal D.F) Λ rt
  unr : UnrO D.F D.T (Fin.elim0 : Fin 0 → Ideal Zb) rt
  ends : ∀ g ∈ Gal D.F, ∀ i i' (s : A.R), Ideal.Quotient.mk _ s = j (rt g i i') →
    D.R' g i i' - a₀ s ∈ spanAlgebraMapPow ϖ N (OE E) ∧ R g i i' - a₁ s ∈ spanAlgebraMapPow ϖ N (OE E)

namespace T
def GaloisPointLifting : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) (ϖ : OE E)
  (b c N N₀ d q k D₀ : ℕ) (R : G → BlockMatrix₃ m (OE E)) (A Λ : CompleteNoetherianLocalAlgebra E) (u : A.R)
  (j : Λ.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R) (a₀ a₁ : OPt A) (rt : G → BlockMatrix₃ m Λ.R) (ε : G → Λ.R)
  (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (x₀ : D.R₀.R →ₐ[OE E] Λ.R) (y₀ y₁ : OPt D.R₀) (U : Ultrafilter ℕ)
  (Dn : ℕ → Set G) (B : CompleteNoetherianLocalAlgebra E) (η : Fin q → Fin k → B.R) (X : (ℕ → G) → B.R) (z₀ : OPt B)
  (β : Λ.R) (x : (ℕ → G) → OE E) (σ : PS E (q * k) →ₐ[OE E] B.R),
  D.Ok → Unif ϖ → IsDisc A u → 3 * b + 3 ≤ c → c ≤ N → 6 * b + 6 ≤ N → FiniteRingPathData D ϖ N R A Λ j a₀ a₁ rt →
  (l : Λ.R) ^ N₀ = 0 → (∀ g ∈ Gal D.F, ∀ n : ℕ, (∀ ζ : Qb, ζ ^ l ^ N₀ = 1 → g ζ = ζ ^ n) → ε g = n) →
  (∀ n, (Q n).Ok l (N₀ + n) D.F D.L D.T ∧
    DualKill D.F (adW D.pol rt) ε D.T (Q n) (fun i => eW D.pol ex rt ((Q n).φ i)) β) →
  (2 * β) ^ 6 ∣ algebraMap _ Λ.R ϖ ^ b →
  (∀ v, ∀ g ∈ dgp D.F D.T D.c v, (D.ρ v g).map x₀ = rt g ∧ (D.ρ v g).map y₀ = D.R' g ∧
    (D.ρ v g).map y₁ = R g) →
  TanLe D.J d y₀ → Chain ϖ c N D.J d (j.comp x₀) (y₀, a₀) (y₁, a₁) →
  AutIn D U ex Q Dn B η X z₀ D₀ →
  D₀ + Nat.card (Omg m D.pol) * Nat.card (FramedPlace D.F D.T) ≤ d + q * k + (if D.pol then 0 else 1) ∧
  (d + q * k + (if D.pol then 0 else 1) ≤ D₀ + Nat.card (Omg m D.pol) * Nat.card (FramedPlace D.F D.T) →
  (∀ i b, σ (MvPowerSeries.X (finProdFinEquiv (i, b))) = η i b) →
  TrLim U Dn R x → ∀ p : MvPolynomial {γ : ℕ → G // ∀ n, γ n ∈ Dn n} (PS E (q * k)),
    MvPolynomial.eval₂ (σ : PS E (q * k) →+* B.R) (fun γ => X γ.1) p = 0 →
    MvPolynomial.eval₂ MvPowerSeries.constantCoeff (fun γ => x γ.1) p = 0)
end T
end FramedDeformation
end
end
section

open scoped Classical Matrix
open PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.AbstractTraceModEll

noncomputable section
namespace FramedDeformation.GreenbergWiles₄

def evalFinsupp {Λ I D : Type} [CommRing Λ] [AddCommGroup D] [Module Λ D] (ω : I →₀ Λ) (σ : I → D) : D :=
  ω.sum fun b c => c • σ b

def CxQ : Prop := ∀ (Λ I f₁ f₂ f₃ : Type) [CommRing Λ] [Fintype f₁] [Fintype f₂] [Fintype f₃]
  (S : ∀ (D : Type) [AddCommGroup D] [Module Λ D], Set (I → D)) (β β' : Λ) (G : ℕ)
  (d₁ : Matrix f₂ f₁ Λ) (d₂ : Matrix f₃ f₂ Λ) (s₂ : Matrix f₁ f₂ Λ) (s₃ : Matrix f₂ f₃ Λ)
  (u : I → f₁ → Λ) (ω : f₁ → I →₀ Λ), d₂ * d₁ = 0 → d₁ * s₂ + s₃ * d₂ = β • (1 : Matrix f₂ f₂ Λ) →
  Nat.card f₁ + Nat.card f₃ = Nat.card f₂ + G → β ∣ β' →
  (∀ v : f₁ → Λ, d₁ *ᵥ v = 0 → (fun a => ∑ j, u a j • v j) ∈ S Λ) →
  (∀ (D : Type) [AddCommGroup D] [Module Λ D] [Finite D], ∀ σ ∈ S D,
    (∀ i, ∑ j, d₁ i j • evalFinsupp (ω j) σ = 0) ∧ ∀ a, σ a = ∑ j, u a j • evalFinsupp (ω j) σ) → QuasiProjectiveRepresenting Λ S β' G
def QTr : Prop := ∀ (Λ I I' : Type) [CommRing Λ] [Finite Λ]
  (S : ∀ (D : Type) [AddCommGroup D] [Module Λ D], Set (I → D))
  (S' : ∀ (D : Type) [AddCommGroup D] [Module Λ D], Set (I' → D)) (β : Λ) (G : ℕ) (u : I → I' →₀ Λ)
  (u' : I' → I →₀ Λ), (∀ σ' ∈ S' Λ, (fun a => evalFinsupp (u a) σ') ∈ S Λ) →
  (∀ (D : Type) [AddCommGroup D] [Module Λ D] [Finite D], ∀ σ ∈ S D,
    (fun b => evalFinsupp (u' b) σ) ∈ S' D ∧ ∀ a, σ a = evalFinsupp (u a) fun b => evalFinsupp (u' b) σ) →
  QuasiProjectiveRepresenting Λ S' β G → QuasiProjectiveRepresenting Λ S β G

section
variable {Γ Λ ω : Type} [Group Γ] [CommRing Λ] [Fintype ω] [DecidableEq ω]
def MatrixActionModule (_a : Γ →* Matrix ω ω Λ) (D : Type) : Type := ω → D
variable (a : Γ →* Matrix ω ω Λ) (D : Type) [AddCommGroup D] [Module Λ D]
instance : AddCommGroup (MatrixActionModule a D) := inferInstanceAs (AddCommGroup (ω → D))
instance : Module Λ (MatrixActionModule a D) := inferInstanceAs (Module Λ (ω → D))
def MatrixActionModule.rep : Γ →* Module.End ℤ (ω → D) where
  toFun g := (AddMonoidHom.mk' (act (a g)) fun v w => by
    ext i; simp [act, Finset.sum_add_distrib]).toIntLinearMap
  map_one' := by ext v i; simp [act, Matrix.one_apply]
  map_mul' g h := by
    refine LinearMap.ext fun v => funext fun i => ?_
    simp only [act, map_mul, Matrix.mul_apply, Finset.sum_smul, AddMonoidHom.coe_toIntLinearMap,
      AddMonoidHom.mk'_apply, Module.End.mul_apply, Finset.smul_sum, mul_smul]
    exact Finset.sum_comm
instance : Module (IntegralGroupRing₂ Γ) (MatrixActionModule a D) :=
  Module.compHom (ω → D) (MonoidAlgebra.lift ℤ (Module.End ℤ (ω → D)) Γ (MatrixActionModule.rep a D)).toRingHom
theorem MatrixActionModule.smul (g : Γ) (v : MatrixActionModule a D) : o g • v = act (a g) v := by
  change MonoidAlgebra.lift ℤ (Module.End ℤ (ω → D)) Γ (MatrixActionModule.rep a D) (MonoidAlgebra.of ℤ Γ g) v = _
  rw [MonoidAlgebra.lift_of]; rfl
end

section
variable {Γ : Type} [Group Γ] [Fintype Γ] {𝔅 Cb Kx : Type} [AddCommGroup 𝔅] [Module (IntegralGroupRing₂ Γ) 𝔅]
  [AddCommGroup Cb] [Module (IntegralGroupRing₂ Γ) Cb] [AddCommGroup Kx] [Module (IntegralGroupRing₂ Γ) Kx]
  {M H Ω : Type} [AddCommGroup M] [Module (IntegralGroupRing₂ Γ) M] [Group H] [AddCommGroup Ω] [DistribMulAction H Ω]
structure KummerData₂ (p : H →* Γ) (κ : Kx →+ Ω) : Prop where
  surj : Function.Surjective p
  inj : Function.Injective κ
  eqv : ∀ g a, κ (o (p g) • a) = g • κ a
  fix : ∀ x : Ω, (∀ g, p g = 1 → g • x = x) → x ∈ κ.range
  div : ∀ n : ℕ, n ≠ 0 → ∀ x : Ω, ∃ y : Ω, n • y = x
def IsKummerCocycle₃ (L : ℕ) (C : Submodule (IntegralGroupRing₂ Γ) Cb) (ι : Kx →ₗ[IntegralGroupRing₂ Γ] Cb) (p : H →* Γ) (κ : Kx →+ Ω)
    (Φ : H → M →+ Ω) : Prop := (∀ g h m, Φ (g * h) m = Φ g m + g • Φ h (o (p g)⁻¹ • m)) ∧
  ∀ m, ∃ (α : Ω) (a : Kx) (c : C) (y : Cb), L • α = κ a ∧ ι a = c - L • y ∧
    ∀ g, p g = 1 → Φ g m = g • α - α
def IsNormValueAtFixedVector (L : ℕ) (C : Submodule (IntegralGroupRing₂ Γ) Cb) (ι : Kx →ₗ[IntegralGroupRing₂ Γ] Cb) (p : H →* Γ) (κ : Kx →+ Ω)
    (Φ : H → M →+ Ω) (s : H) (m : M) (c' : C) : Prop :=
  ∃ (α : Ω) (a b : Kx) (y : Cb), L • α = κ a ∧ Φ s m = s • α - α + κ b ∧
    ι a = GroupRingNormElement₂ (Subgroup.zpowers (p s)) • (c' : Cb) - L • y ∧ ι b = o (p s) • y - y
end

def HomologyDegreesTwoThree : Prop := ∀ (l N : ℕ) (Γ : Type) [Group Γ] [Fintype Γ] (𝔅 Cb Kx : Type) [AddCommGroup 𝔅]
  [Module (IntegralGroupRing₂ Γ) 𝔅] [AddCommGroup Cb] [Module (IntegralGroupRing₂ Γ) Cb] [AddCommGroup Kx] [Module (IntegralGroupRing₂ Γ) Kx]
  (C : Submodule (IntegralGroupRing₂ Γ) Cb) (d : Cb →ₗ[IntegralGroupRing₂ Γ] 𝔅) (ι : Kx →ₗ[IntegralGroupRing₂ Γ] Cb) (m n : ℕ) (A : Type) [AddCommGroup A]
  [Module (IntegralGroupRing₂ Γ) A] (φ₀ : (Fin m → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] 𝔅) (c : A →ₗ[IntegralGroupRing₂ Γ] C) (φ : A →ₗ[IntegralGroupRing₂ Γ] (Fin m → IntegralGroupRing₂ Γ))
  (π : (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] A) (M : Type) [AddCommGroup M] [Module (IntegralGroupRing₂ Γ) M] [Finite M]
  (H Ω : Type) [Group H] [AddCommGroup Ω] [DistribMulAction H Ω] (p : H →* Γ) (κ : Kx →+ Ω)
  (β : M →ₗ[IntegralGroupRing₂ Γ] M), Tate l Γ C d ι → Res l C d φ₀ c φ π → KummerData₂ p κ → (∀ x : M, l ^ N • x = 0) →
  (∀ t : M →ₗ[IntegralGroupRing₂ Γ] P1 (l ^ N) π, q1 (l ^ N) π ∘ₗ t = 0 →
    (∀ μ : M →+ Ω, (∀ g x, μ (o (p g) • x) = g • μ x) → ∀ x, μ (β x) = 0) → t ∘ₗ β = 0) ∧
  ∀ z : M →ₗ[IntegralGroupRing₂ Γ] Q Γ (l ^ N) (Fin n → IntegralGroupRing₂ Γ), qm (l ^ N) (φ ∘ₗ π) ∘ₗ z = 0 →
    ∃ Φ : H → M →+ Ω, IsKummerCocycle₃ (l ^ N) C ι p κ Φ ∧
      (∀ (s : H) (x : M) (y : Fin n → IntegralGroupRing₂ Γ), o (p s) • x = x →
        z x = mq Γ (l ^ N) _ (GroupRingNormElement₂ (Subgroup.zpowers (p s)) • y) → IsNormValueAtFixedVector (l ^ N) C ι p κ Φ s x (c (π y))) ∧
      ((∃ μ : M →+ Ω, ∀ h x, Φ h (β x) = h • μ (o (p h)⁻¹ • x) - μ x) →
        ∃ t : M →ₗ[IntegralGroupRing₂ Γ] P1 (l ^ N) π, q1 (l ^ N) π ∘ₗ t = z ∘ₗ β)
def ProjectiveModPrimePow : Prop := ∀ (l N : ℕ) (Γ : Type) [Group Γ] [Fintype Γ] (n : ℕ) (A : Type) [AddCommGroup A]
  [Module (IntegralGroupRing₂ Γ) A] (π : (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] A), l.Prime → 0 < N → (∀ a, ∃ p b, a = π p + l • b) →
  SatisfiesHigmanCriterion Γ (P1 l π) → Finite (P1 l π) →
  (∃ (t : ℕ) (r : Q Γ (l ^ N) (Fin t → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] P1 (l ^ N) π)
    (i : P1 (l ^ N) π →ₗ[IntegralGroupRing₂ Γ] Q Γ (l ^ N) (Fin t → IntegralGroupRing₂ Γ)), r ∘ₗ i = LinearMap.id) ∧
  ∀ (M : Type) [AddCommGroup M] [Module (IntegralGroupRing₂ Γ) M], (∀ x : M, l • x = 0) →
    Nat.card (P1 (l ^ N) π →ₗ[IntegralGroupRing₂ Γ] M) = Nat.card (P1 l π →ₗ[IntegralGroupRing₂ Γ] M)
def Pair : Prop := ∀ (L : ℕ) (Γ : Type) [Group Γ] [Fintype Γ] (M : Type) [AddCommGroup M] [Module (IntegralGroupRing₂ Γ) M]
  [Finite M], 0 < L → (∀ x : M, L • x = 0) →
  ∃ B : ∀ n : ℕ, ((Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] M) →+ (M →ₗ[IntegralGroupRing₂ Γ] Q Γ L (Fin n → IntegralGroupRing₂ Γ)) →+ ZMod L,
    (∀ n (U : AddSubgroup ((Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] M)) f,
      (∀ z, (∀ f' ∈ U, B n f' z = 0) → B n f z = 0) → f ∈ U) ∧
    (∀ n z, (∀ f, B n f z = 0) → z = 0) ∧
    (∀ n t (g : (Fin t → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] (Fin n → IntegralGroupRing₂ Γ)) f z, B t (f ∘ₗ g) z = B n f (qm L g ∘ₗ z)) ∧
    (∀ n (β : M →ₗ[IntegralGroupRing₂ Γ] M) f z, B n (β ∘ₗ f) z = B n f (z ∘ₗ β)) ∧
    ∀ n (S : Subgroup Γ) (R : Finset Γ) (χ : (Fin n → IntegralGroupRing₂ Γ) →+ ZMod L) (e : M) f z,
      (∀ γ, ∃! r, r ∈ R ∧ r⁻¹ * γ ∈ S) → (∀ s ∈ S, o s • e = e) → (∀ s ∈ S, ∀ x, χ (o s • x) = χ x) →
      (∀ x, f x = ∑ r ∈ R, (χ (o r⁻¹ • x)).val • o r • e) →
      ∃ y, z e = mq Γ L _ (GroupRingNormElement₂ S • y) ∧ B n f z = χ y

def TateSelmerFunctor {Γ Λ ω I 𝔅 Cb : Type} [Group Γ] [CommRing Λ] [Fintype ω] [DecidableEq ω] [Fintype I]
    [AddCommGroup 𝔅] [Module (IntegralGroupRing₂ Γ) 𝔅] [AddCommGroup Cb] [Module (IntegralGroupRing₂ Γ) Cb] (a : Γ →* Matrix ω ω Λ)
    (C : Submodule (IntegralGroupRing₂ Γ) Cb) (d : Cb →ₗ[IntegralGroupRing₂ Γ] 𝔅) (Ψ : I → C → ω → Λ)
    (D : Type) [AddCommGroup D] [Module Λ D] : Set ((𝔅 × ω) ⊕ I → D) :=
  {s | ∃ x : 𝔅 →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a D, (∀ b j, s (Sum.inl (b, j)) = x b j) ∧
    ∀ (c : C) j, x (d c) j = ∑ i, Ψ i c j • s (Sum.inr i)}

def AlgebraicTateTheorem : Prop := ∀ (l N : ℕ) (Γ : Type) [Group Γ] [Fintype Γ] (𝔅 Cb Kx : Type) [AddCommGroup 𝔅]
  [Module (IntegralGroupRing₂ Γ) 𝔅] [AddCommGroup Cb] [Module (IntegralGroupRing₂ Γ) Cb] [AddCommGroup Kx] [Module (IntegralGroupRing₂ Γ) Kx]
  (C : Submodule (IntegralGroupRing₂ Γ) Cb) (d : Cb →ₗ[IntegralGroupRing₂ Γ] 𝔅) (ι : Kx →ₗ[IntegralGroupRing₂ Γ] Cb) (Λ ω I : Type) [CommRing Λ]
  [Finite Λ] [IsLocalRing Λ] [Fintype ω] [DecidableEq ω] [Fintype I] (a : Γ →* Matrix ω ω Λ)
  (H Ω : Type) [Group H] [AddCommGroup Ω] [DistribMulAction H Ω] (p : H →* Γ) (κ : Kx →+ Ω)
  (s : I → H) (R : I → Finset Γ) (χ : I → C →+ ZMod (l ^ N)) (e : I → ω → Λ) (β β' : Λ),
  Tate l Γ C d ι → KummerData₂ p κ → (l : Λ) ^ N = 0 → β ^ 2 ∣ β' →
  (∀ i γ, ∃! r, r ∈ R i ∧ r⁻¹ * γ ∈ Subgroup.zpowers (p (s i))) → (∀ i, a (p (s i)) *ᵥ e i = e i) →
  (∀ i x, χ i (o (p (s i)) • x) = χ i x) →
  (∀ μ : MatrixActionModule a Λ →+ Ω, (∀ g x, μ (o (p g) • x) = g • μ x) → ∀ x, μ (β • x) = 0) →
  (∀ Φ : H → MatrixActionModule a Λ →+ Ω, IsKummerCocycle₃ (l ^ N) C ι p κ Φ →
    (∀ i (t : Λ), ∃ c', χ i c' = 0 ∧ IsNormValueAtFixedVector (M := MatrixActionModule a Λ) (l ^ N) C ι p κ Φ (s i) (t • e i) c') →
    ∃ μ : MatrixActionModule a Λ →+ Ω, ∀ h x, Φ h (β • x) = h • μ (o (p h)⁻¹ • x) - μ x) →
  QuasiProjectiveRepresenting Λ (TateSelmerFunctor a C d fun i c => ∑ r ∈ R i, (χ i (o r⁻¹ • c)).val • (a r *ᵥ e i)) β'
    (Nat.card ω + Nat.card I)

end FramedDeformation.GreenbergWiles₄
end
end
section

open scoped Classical Matrix
open PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.AbstractTraceModEll

noncomputable section
namespace FramedDeformation.GreenbergWiles₄.SelmerAlgebraStatements

section
variable {Γ Λ ω : Type} [Group Γ] [CommRing Λ] [Fintype ω] [DecidableEq ω]
def groupRingActionMatrix (a : Γ →* Matrix ω ω Λ) (x : IntegralGroupRing₂ Γ) : Matrix ω ω Λ := MonoidAlgebra.lift ℤ (Matrix ω ω Λ) Γ a x
def homCoordinates (a : Γ →* Matrix ω ω Λ) {D : Type} [AddCommGroup D] [Module Λ D] {n : ℕ}
    (f : (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a D) : Fin n × ω → D := fun x => f (Pi.single x.1 1) x.2
def PrecompMatrix (a : Γ →* Matrix ω ω Λ) {s n : ℕ} (h : (Fin s → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] (Fin n → IntegralGroupRing₂ Γ)) :
    Matrix (Fin s × ω) (Fin n × ω) Λ := fun x y => groupRingActionMatrix a (h (Pi.single x.1 1) y.1) x.2 y.2
def dOne (a : Γ →* Matrix ω ω Λ) {C A I : Type} [AddCommGroup C] [Module (IntegralGroupRing₂ Γ) C] [AddCommGroup A]
    [Module (IntegralGroupRing₂ Γ) A] {m n : ℕ} (φ : A →ₗ[IntegralGroupRing₂ Γ] (Fin m → IntegralGroupRing₂ Γ)) (π : (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] A)
    (c : A →ₗ[IntegralGroupRing₂ Γ] C) (Ψ : I → C →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a Λ) : Matrix (Fin n × ω) ((Fin m × ω) ⊕ I) Λ :=
  fun x => Sum.elim (PrecompMatrix a (φ ∘ₗ π) x) fun i => -Ψ i (c (π (Pi.single x.1 1))) x.2
end

def matrixMulVecModule {Λ X Y D : Type} [CommRing Λ] [Fintype Y] [AddCommGroup D] [Module Λ D] (M : Matrix X Y Λ)
    (v : Y → D) : X → D := fun x => ∑ y, M x y • v y

def CoordinatesOfComposite : Prop := ∀ (Γ Λ ω : Type) [Group Γ] [CommRing Λ] [Fintype ω] [DecidableEq ω]
  (a : Γ →* Matrix ω ω Λ) (D : Type) [AddCommGroup D] [Module Λ D] (s n : ℕ)
  (h : (Fin s → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] (Fin n → IntegralGroupRing₂ Γ)) (f : (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a D),
  homCoordinates a (f ∘ₗ h) = matrixMulVecModule (PrecompMatrix a h) (homCoordinates a f)
def HomCoordinatesBijective : Prop := ∀ (Γ Λ ω : Type) [Group Γ] [CommRing Λ] [Fintype ω] [DecidableEq ω]
  (a : Γ →* Matrix ω ω Λ) (D : Type) [AddCommGroup D] [Module Λ D] (n : ℕ),
  Function.Bijective (homCoordinates a (D := D) (n := n))
def Split : Prop := ∀ (Λ T : Type) [CommRing Λ] [Finite Λ] [IsLocalRing Λ] [Fintype T] [DecidableEq T]
  (ε : Matrix T T Λ), ε * ε = ε →
  ∃ (r : ℕ) (A : Matrix T (Fin r) Λ) (B : Matrix (Fin r) T Λ), A * B = ε ∧ B * A = 1
def MatAsm : Prop := ∀ (Λ F₁ F₂ T : Type) [CommRing Λ] [Fintype F₁] [Fintype F₂] [Fintype T]
  [DecidableEq F₂] [DecidableEq T] (r : ℕ) (d₁ : Matrix F₂ F₁ Λ) (d₂ : Matrix T F₂ Λ) (ε : Matrix T T Λ)
  (A : Matrix T (Fin r) Λ) (B : Matrix (Fin r) T Λ) (β : Λ), d₂ * d₁ = 0 → ε * d₂ = d₂ → A * B = ε →
  B * A = 1 → (∀ y : T → Λ, ∃ x, d₂ *ᵥ x = β • (ε *ᵥ y)) →
  (∀ f : F₂ → Λ, d₂ *ᵥ f = 0 → ∃ v, d₁ *ᵥ v = β • f) →
  ∃ (s₂ : Matrix F₁ F₂ Λ) (s₃ : Matrix F₂ (Fin r) Λ), (B * d₂) * d₁ = 0 ∧
    d₁ * s₂ + s₃ * (B * d₂) = β ^ 2 • (1 : Matrix F₂ F₂ Λ)
def InducedCharacterLinear : Prop := ∀ (L : ℕ) (Γ Λ ω Y : Type) [Group Γ] [Fintype Γ] [CommRing Λ] [Fintype ω] [DecidableEq ω]
  [AddCommGroup Y] [Module (IntegralGroupRing₂ Γ) Y] (a : Γ →* Matrix ω ω Λ) (g : Γ) (R : Finset Γ) (χ : Y →+ ZMod L)
  (e : ω → Λ), 0 < L → (L : Λ) = 0 → (∀ γ, ∃! r, r ∈ R ∧ r⁻¹ * γ ∈ Subgroup.zpowers g) → a g *ᵥ e = e →
  (∀ y, χ (o g • y) = χ y) →
  ∃ Ψ : Y →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a Λ, ∀ y j, Ψ y j = ∑ r ∈ R, (χ (o r⁻¹ • y)).val • (a r *ᵥ e) j

def SelmerEqKerDifferential : Prop := ∀ (l N : ℕ) (Γ : Type) [Group Γ] [Fintype Γ] (𝔅 Cb : Type) [AddCommGroup 𝔅]
  [Module (IntegralGroupRing₂ Γ) 𝔅] [AddCommGroup Cb] [Module (IntegralGroupRing₂ Γ) Cb] (C : Submodule (IntegralGroupRing₂ Γ) Cb) (d : Cb →ₗ[IntegralGroupRing₂ Γ] 𝔅)
  (Λ ω I : Type) [CommRing Λ] [Fintype ω] [DecidableEq ω] [Fintype I] (a : Γ →* Matrix ω ω Λ) (m n : ℕ)
  (A : Type) [AddCommGroup A] [Module (IntegralGroupRing₂ Γ) A] (φ₀ : (Fin m → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] 𝔅) (c : A →ₗ[IntegralGroupRing₂ Γ] C)
  (φ : A →ₗ[IntegralGroupRing₂ Γ] (Fin m → IntegralGroupRing₂ Γ)) (π : (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] A) (Ψ : I → C →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a Λ),
  Res l C d φ₀ c φ π → (l : Λ) ^ N = 0 →
  ∃ (u : (𝔅 × ω) ⊕ I → (Fin m × ω) ⊕ I → Λ) (ω' : (Fin m × ω) ⊕ I → ((𝔅 × ω) ⊕ I) →₀ Λ),
    (∀ v, dOne a φ π c Ψ *ᵥ v = 0 → (fun b => ∑ j, u b j • v j) ∈ TateSelmerFunctor a C d (fun i c' j => Ψ i c' j) Λ) ∧
    ∀ (D : Type) [AddCommGroup D] [Module Λ D] [Finite D], ∀ σ ∈ TateSelmerFunctor a C d (fun i c' j => Ψ i c' j) D,
      (∀ x, ∑ j, dOne a φ π c Ψ x j • evalFinsupp (ω' j) σ = 0) ∧ ∀ b, σ b = ∑ j, u b j • evalFinsupp (ω' j) σ
def ExactnessDegreeThree : Prop := HomologyDegreesTwoThree → Pair → ∀ (l N : ℕ) (Γ : Type) [Group Γ] [Fintype Γ] (𝔅 Cb Kx : Type)
  [AddCommGroup 𝔅] [Module (IntegralGroupRing₂ Γ) 𝔅] [AddCommGroup Cb] [Module (IntegralGroupRing₂ Γ) Cb] [AddCommGroup Kx]
  [Module (IntegralGroupRing₂ Γ) Kx] (C : Submodule (IntegralGroupRing₂ Γ) Cb) (d : Cb →ₗ[IntegralGroupRing₂ Γ] 𝔅) (ι : Kx →ₗ[IntegralGroupRing₂ Γ] Cb) (Λ ω : Type)
  [CommRing Λ] [Finite Λ] [Fintype ω] [DecidableEq ω] (a : Γ →* Matrix ω ω Λ) (H Ω : Type) [Group H]
  [AddCommGroup Ω] [DistribMulAction H Ω] (p : H →* Γ) (κ : Kx →+ Ω) (m n : ℕ) (A : Type) [AddCommGroup A]
  [Module (IntegralGroupRing₂ Γ) A] (φ₀ : (Fin m → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] 𝔅) (c : A →ₗ[IntegralGroupRing₂ Γ] C) (φ : A →ₗ[IntegralGroupRing₂ Γ] (Fin m → IntegralGroupRing₂ Γ))
  (π : (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] A) (t : ℕ) (ρ : Q Γ (l ^ N) (Fin t → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] P1 (l ^ N) π)
  (ι' : P1 (l ^ N) π →ₗ[IntegralGroupRing₂ Γ] Q Γ (l ^ N) (Fin t → IntegralGroupRing₂ Γ)) (g : (Fin t → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] (Fin n → IntegralGroupRing₂ Γ))
  (j : (Fin t → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] (Fin t → IntegralGroupRing₂ Γ)) (β : Λ),
  Tate l Γ C d ι → Res l C d φ₀ c φ π → KummerData₂ p κ → (l : Λ) ^ N = 0 → 0 < N →
  (∀ μ : MatrixActionModule a Λ →+ Ω, (∀ g x, μ (o (p g) • x) = g • μ x) → ∀ x, μ (β • x) = 0) →
  ρ ∘ₗ ι' = LinearMap.id → qm (l ^ N) g = q1 (l ^ N) π ∘ₗ ρ → qm (l ^ N) j = ι' ∘ₗ ρ →
  ∀ y : (Fin t → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a Λ, ∃ x : (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a Λ, ∀ v, x (g v) = β • y (j v)
def ExactnessDegreeTwo : Prop := HomologyDegreesTwoThree → Pair → ∀ (l N : ℕ) (Γ : Type) [Group Γ] [Fintype Γ] (𝔅 Cb Kx : Type)
  [AddCommGroup 𝔅] [Module (IntegralGroupRing₂ Γ) 𝔅] [AddCommGroup Cb] [Module (IntegralGroupRing₂ Γ) Cb] [AddCommGroup Kx]
  [Module (IntegralGroupRing₂ Γ) Kx] (C : Submodule (IntegralGroupRing₂ Γ) Cb) (d : Cb →ₗ[IntegralGroupRing₂ Γ] 𝔅) (ι : Kx →ₗ[IntegralGroupRing₂ Γ] Cb) (Λ ω I : Type)
  [CommRing Λ] [Finite Λ] [Fintype ω] [DecidableEq ω] [Fintype I] (a : Γ →* Matrix ω ω Λ) (H Ω : Type)
  [Group H] [AddCommGroup Ω] [DistribMulAction H Ω] (p : H →* Γ) (κ : Kx →+ Ω) (s : I → H)
  (R : I → Finset Γ) (χ : I → C →+ ZMod (l ^ N)) (e : I → ω → Λ) (Ψ : I → C →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a Λ) (m n : ℕ)
  (A : Type) [AddCommGroup A] [Module (IntegralGroupRing₂ Γ) A] (φ₀ : (Fin m → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] 𝔅) (c : A →ₗ[IntegralGroupRing₂ Γ] C)
  (φ : A →ₗ[IntegralGroupRing₂ Γ] (Fin m → IntegralGroupRing₂ Γ)) (π : (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] A) (t : ℕ)
  (ρ : Q Γ (l ^ N) (Fin t → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] P1 (l ^ N) π) (ι' : P1 (l ^ N) π →ₗ[IntegralGroupRing₂ Γ] Q Γ (l ^ N) (Fin t → IntegralGroupRing₂ Γ))
  (g : (Fin t → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] (Fin n → IntegralGroupRing₂ Γ)) (β : Λ),
  Tate l Γ C d ι → Res l C d φ₀ c φ π → KummerData₂ p κ → (l : Λ) ^ N = 0 → 0 < N →
  (∀ i γ, ∃! r, r ∈ R i ∧ r⁻¹ * γ ∈ Subgroup.zpowers (p (s i))) → (∀ i, a (p (s i)) *ᵥ e i = e i) →
  (∀ i x, χ i (o (p (s i)) • x) = χ i x) →
  (∀ i c' j, Ψ i c' j = ∑ r ∈ R i, (χ i (o r⁻¹ • c')).val • (a r *ᵥ e i) j) →
  (∀ Φ : H → MatrixActionModule a Λ →+ Ω, IsKummerCocycle₃ (l ^ N) C ι p κ Φ →
    (∀ i (t : Λ), ∃ c', χ i c' = 0 ∧ IsNormValueAtFixedVector (M := MatrixActionModule a Λ) (l ^ N) C ι p κ Φ (s i) (t • e i) c') →
    ∃ μ : MatrixActionModule a Λ →+ Ω, ∀ h x, Φ h (β • x) = h • μ (o (p h)⁻¹ • x) - μ x) →
  ρ ∘ₗ ι' = LinearMap.id → qm (l ^ N) g = q1 (l ^ N) π ∘ₗ ρ →
  ∀ f : (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a Λ, f ∘ₗ g = 0 →
    ∃ (f' : (Fin m → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a Λ) (η : I → Λ), ∀ v, β • f v = f' (φ (π v)) - ∑ i, η i • Ψ i (c (π v))
def Glue : Prop := ∀ (l N : ℕ) (Γ : Type) [Group Γ] [Fintype Γ] (Λ ω I C : Type) [CommRing Λ] [Fintype ω]
  [DecidableEq ω] [AddCommGroup C] [Module (IntegralGroupRing₂ Γ) C] (a : Γ →* Matrix ω ω Λ) (m n : ℕ) (A : Type)
  [AddCommGroup A] [Module (IntegralGroupRing₂ Γ) A] (c : A →ₗ[IntegralGroupRing₂ Γ] C) (φ : A →ₗ[IntegralGroupRing₂ Γ] (Fin m → IntegralGroupRing₂ Γ))
  (π : (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] A) (Ψ : I → C →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a Λ) (t : ℕ)
  (ρ : Q Γ (l ^ N) (Fin t → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] P1 (l ^ N) π) (ι' : P1 (l ^ N) π →ₗ[IntegralGroupRing₂ Γ] Q Γ (l ^ N) (Fin t → IntegralGroupRing₂ Γ)),
  (l : Λ) ^ N = 0 → ρ ∘ₗ ι' = LinearMap.id →
  ∃ (g : (Fin t → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] (Fin n → IntegralGroupRing₂ Γ)) (j : (Fin t → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] (Fin t → IntegralGroupRing₂ Γ)),
    qm (l ^ N) g = q1 (l ^ N) π ∘ₗ ρ ∧ qm (l ^ N) j = ι' ∘ₗ ρ ∧ PrecompMatrix a j * PrecompMatrix a j = PrecompMatrix a j ∧
    PrecompMatrix a j * PrecompMatrix a g = PrecompMatrix a g ∧ PrecompMatrix a g * dOne a φ π c Ψ = 0
def CardEq : Prop := ∀ (l N : ℕ) (Γ : Type) [Group Γ] [Fintype Γ] (Λ ω : Type) [CommRing Λ] [Finite Λ]
  [IsLocalRing Λ] [Fintype ω] [DecidableEq ω] (a : Γ →* Matrix ω ω Λ) (m n t r : ℕ) (P P' : Type)
  [AddCommGroup P] [Module (IntegralGroupRing₂ Γ) P] [AddCommGroup P'] [Module (IntegralGroupRing₂ Γ) P']
  (ρ : Q Γ (l ^ N) (Fin t → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] P) (ι' : P →ₗ[IntegralGroupRing₂ Γ] Q Γ (l ^ N) (Fin t → IntegralGroupRing₂ Γ))
  (j : (Fin t → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] (Fin t → IntegralGroupRing₂ Γ)) (A : Matrix (Fin t × ω) (Fin r) Λ) (B : Matrix (Fin r) (Fin t × ω) Λ),
  (l : Λ) ^ N = 0 → ρ ∘ₗ ι' = LinearMap.id → qm (l ^ N) j = ι' ∘ₗ ρ → A * B = PrecompMatrix a j → B * A = 1 →
  Nat.card (P →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a (IsLocalRing.ResidueField Λ)) = Nat.card (P' →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a (IsLocalRing.ResidueField Λ)) →
  Nat.card (Q Γ l (Fin m → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a (IsLocalRing.ResidueField Λ)) *
      Nat.card (P' →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a (IsLocalRing.ResidueField Λ)) =
    Nat.card (Q Γ l (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a (IsLocalRing.ResidueField Λ)) *
      Nat.card (MatrixActionModule a (IsLocalRing.ResidueField Λ)) →
  m * Fintype.card ω + r = n * Fintype.card ω + Fintype.card ω

end FramedDeformation.GreenbergWiles₄.SelmerAlgebraStatements
end
end
section

open scoped Classical Matrix
open PolarisedDeformation.GreenbergWilesCohomology FramedDeformation.GreenbergWiles₄.SelmerAlgebraStatements

noncomputable section
namespace FramedDeformation.GreenbergWiles₄.HomCoordinateMatrices

variable {Γ Λ ω : Type} [Group Γ] [CommRing Λ] [Fintype ω] [DecidableEq ω] (a : Γ →* Matrix ω ω Λ)
  {D : Type} [AddCommGroup D] [Module Λ D]

omit [Module Λ D] in
theorem ev_sum {I : Type} (s : Finset I) (w : I → MatrixActionModule a D) (j : ω) : (∑ i ∈ s, w i) j = ∑ i ∈ s, w i j := by
  let ev : MatrixActionModule a D →+ D := { toFun := fun w => w j, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact map_sum ev w s

theorem smul_at (X : IntegralGroupRing₂ Γ) (w : MatrixActionModule a D) (j : ω) : (X • w) j = ∑ j', groupRingActionMatrix a X j j' • w j' := by
  induction X using MonoidAlgebra.induction_on with
  | of g =>
    rw [show MonoidAlgebra.of ℤ Γ g = o g from rfl, MatrixActionModule.smul]
    simp [groupRingActionMatrix, o, FramedDeformation.act]
  | add X Y hX hY =>
    rw [add_smul]
    change (X • w) j + (Y • w) j = _
    rw [hX, hY, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j' _ => ?_
    simp [groupRingActionMatrix, add_smul]
  | smul z X hX =>
    rw [smul_assoc]
    change z • (X • w) j = _
    rw [hX, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    simp only [groupRingActionMatrix, map_zsmul, Matrix.smul_apply, smul_assoc]

theorem coordinatesOfComposite_holds : CoordinatesOfComposite := by
  intro Γ Λ ω _ _ _ _ a D _ _ s n h f
  funext x
  obtain ⟨i, j⟩ := x
  have e : h (Pi.single i 1) = ∑ i', h (Pi.single i 1) i' • Pi.single i' (1 : IntegralGroupRing₂ Γ) := by
    conv_lhs => rw [← Finset.univ_sum_single (h (Pi.single i 1))]
    refine Finset.sum_congr rfl fun i' _ => ?_
    ext k; simp [Pi.single_apply]
  change f (h (Pi.single i 1)) j = _
  rw [e, map_sum, ev_sum]
  simp only [map_smul, smul_at, matrixMulVecModule, PrecompMatrix, homCoordinates, Fintype.sum_prod_type]

theorem crdBij : HomCoordinatesBijective := by
  intro Γ Λ ω _ _ _ _ a D _ _ n
  constructor
  · intro f f' hf
    refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
    funext j
    exact congrFun hf (i, j)
  · intro v
    let w : Fin n → MatrixActionModule a D := fun i j => v (i, j)
    refine ⟨∑ i, LinearMap.toSpanSingleton (IntegralGroupRing₂ Γ) (MatrixActionModule a D) (w i) ∘ₗ LinearMap.proj i, ?_⟩
    funext x
    obtain ⟨i, j⟩ := x
    change (∑ i', LinearMap.toSpanSingleton (IntegralGroupRing₂ Γ) (MatrixActionModule a D) (w i') ∘ₗ LinearMap.proj i') (Pi.single i 1) j = _
    rw [LinearMap.sum_apply, ev_sum, Finset.sum_eq_single i (fun b _ hb => by
      simp [hb]; rfl) (by simp)]
    simp [w]
    change ((1 : IntegralGroupRing₂ Γ) • w i) j = _
    rw [one_smul]

end FramedDeformation.GreenbergWiles₄.HomCoordinateMatrices
end
end
section

open scoped Classical Matrix
open PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.AbstractTraceModEll FramedDeformation.GreenbergWiles₄.SelmerAlgebraStatements

noncomputable section
namespace FramedDeformation.GreenbergWiles₄.QuotientLiftGluing

section
variable {Γ : Type} [Group Γ] {X Y Z : Type} [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X] [AddCommGroup Y]
  [Module (IntegralGroupRing₂ Γ) Y] [AddCommGroup Z] [Module (IntegralGroupRing₂ Γ) Z]

theorem quotientMap_comp₂ (L : ℕ) (f : Y →ₗ[IntegralGroupRing₂ Γ] Z) (g : X →ₗ[IntegralGroupRing₂ Γ] Y) : qm L (f ∘ₗ g) = qm L f ∘ₗ qm L g :=
  (LinearMap.cancel_right mq_surjective).1 (LinearMap.ext fun _ => rfl)

theorem lift_q (L t n : ℕ) (h : Q Γ L (Fin t → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] Q Γ L (Fin n → IntegralGroupRing₂ Γ)) :
    ∃ g : (Fin t → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] (Fin n → IntegralGroupRing₂ Γ), qm L g = h := by
  obtain ⟨g, hg⟩ := lift (mq Γ L (Fin n → IntegralGroupRing₂ Γ)) (h ∘ₗ mq Γ L (Fin t → IntegralGroupRing₂ Γ)) fun z => mq_surjective _
  exact ⟨g, (LinearMap.cancel_right mq_surjective).1 (LinearMap.ext fun z => by
    simp only [LinearMap.comp_apply, quotientMapModEll_mk]; exact hg z)⟩

theorem exists_eq_add_nsmul_of_mk_eq {L : ℕ} {x y : X} (h : mq Γ L X x = mq Γ L X y) : ∃ w, x = y + L • w := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at h
  obtain ⟨w, hw⟩ := h
  refine ⟨w, ?_⟩
  have : L • w = x - y := by simpa using hw
  rw [this, add_sub_cancel]
end

section
variable {Γ Λ ω : Type} [Group Γ] [CommRing Λ] [Fintype ω] [DecidableEq ω] (a : Γ →* Matrix ω ω Λ)

theorem single_sum {s : ℕ} (x : Fin s → IntegralGroupRing₂ Γ) : x = ∑ z, x z • Pi.single z (1 : IntegralGroupRing₂ Γ) := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  refine Finset.sum_congr rfl fun i' _ => ?_
  ext k; simp [Pi.single_apply]

theorem precompMatrix_comp {t s n : ℕ} (h : (Fin s → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] (Fin n → IntegralGroupRing₂ Γ))
    (h' : (Fin t → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] (Fin s → IntegralGroupRing₂ Γ)) : PrecompMatrix a (h ∘ₗ h') = PrecompMatrix a h' * PrecompMatrix a h := by
  ext ⟨x1, x2⟩ ⟨y1, y2⟩
  simp only [PrecompMatrix, LinearMap.comp_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [single_sum (h' (Pi.single x1 1)), map_sum, Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, groupRingActionMatrix, map_sum, map_mul, Matrix.sum_apply,
    Matrix.mul_apply]
  rw [← single_sum (h' (Pi.single x1 1))]

theorem groupRingActionMatrix_prime_pow_smul {l N : ℕ} (hl : (l : Λ) ^ N = 0) (x : IntegralGroupRing₂ Γ) : groupRingActionMatrix a ((l ^ N) • x) = 0 := by
  rw [groupRingActionMatrix, map_nsmul, ← Nat.cast_smul_eq_nsmul Λ]
  push_cast
  rw [hl, zero_smul]

theorem precompMatrix_eq_of_quotientMap_eq {l N t n : ℕ} (hl : (l : Λ) ^ N = 0) (h h' : (Fin t → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] (Fin n → IntegralGroupRing₂ Γ))
    (e : qm (l ^ N) h = qm (l ^ N) h') : PrecompMatrix a h = PrecompMatrix a h' := by
  ext ⟨x1, x2⟩ ⟨y1, y2⟩
  obtain ⟨w, hw⟩ := exists_eq_add_nsmul_of_mk_eq (congrArg (fun f => f (mq Γ (l ^ N) _ (Pi.single x1 1))) e)
  simp only [PrecompMatrix]
  have ha : ∀ x y : IntegralGroupRing₂ Γ, groupRingActionMatrix a (x + y) = groupRingActionMatrix a x + groupRingActionMatrix a y := fun x y => map_add _ x y
  rw [hw, Pi.add_apply, Pi.smul_apply, ha, groupRingActionMatrix_prime_pow_smul a hl, add_zero]
end

theorem W_kill {Γ Λ ω : Type} [Group Γ] [CommRing Λ] [Fintype ω] [DecidableEq ω] (a : Γ →* Matrix ω ω Λ)
    {l N : ℕ} (hl : (l : Λ) ^ N = 0) (w : MatrixActionModule a Λ) : (l ^ N) • w = 0 := by
  funext j
  change (l ^ N) • w j = 0
  rw [nsmul_eq_mul]; push_cast; rw [hl, zero_mul]

theorem kill_pi {Γ : Type} [Group Γ] {A : Type} [AddCommGroup A] [Module (IntegralGroupRing₂ Γ) A] {l N t n : ℕ}
    (π : (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] A) (ρ : Q Γ (l ^ N) (Fin t → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] P1 (l ^ N) π)
    (g : (Fin t → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] (Fin n → IntegralGroupRing₂ Γ)) (hg : qm (l ^ N) g = q1 (l ^ N) π ∘ₗ ρ) (v : Fin t → IntegralGroupRing₂ Γ) :
    ∃ b, π (g v) = (l ^ N) • b := by
  obtain ⟨s1, hs1⟩ := m1_surj (ρ (mq Γ (l ^ N) _ v))
  have e : mq Γ (l ^ N) _ (g v) = mq Γ (l ^ N) _ s1.1.1 := by
    have := congrArg (fun f => f (mq Γ (l ^ N) _ v)) hg
    simp only [quotientMapModEll_mk, LinearMap.comp_apply] at this
    rw [this, ← hs1, q1_mk]
  obtain ⟨w, hw⟩ := exists_eq_add_nsmul_of_mk_eq e
  refine ⟨s1.1.2 + π w, ?_⟩
  rw [hw, map_add, map_nsmul, mem_S1.1 s1.2, smul_add]

theorem glue : Glue := by
  intro l N Γ _ _ Λ ω I C _ _ _ _ _ a m n A _ _ c φ π Ψ t ρ ι' hl hρ
  have hr : ∀ y, ρ (ι' y) = y := fun y => LinearMap.congr_fun hρ y
  obtain ⟨g, hg⟩ := lift_q (l ^ N) t n (q1 (l ^ N) π ∘ₗ ρ)
  obtain ⟨j, hj⟩ := lift_q (l ^ N) t t (ι' ∘ₗ ρ)
  have hjj' : qm (l ^ N) (j ∘ₗ j) = qm (l ^ N) j := by
    rw [quotientMap_comp₂, hj]; exact LinearMap.ext fun x => by simp only [LinearMap.comp_apply, hr]
  have hgj' : qm (l ^ N) (g ∘ₗ j) = qm (l ^ N) g := by
    rw [quotientMap_comp₂, hj, hg]; exact LinearMap.ext fun x => by simp only [LinearMap.comp_apply, hr]
  refine ⟨g, j, hg, hj, ?_, ?_, ?_⟩
  · rw [← precompMatrix_comp, precompMatrix_eq_of_quotientMap_eq a hl _ _ hjj']
  · rw [← precompMatrix_comp, precompMatrix_eq_of_quotientMap_eq a hl _ _ hgj']
  · ext x y
    obtain ⟨b, hb⟩ := kill_pi π ρ g hg (Pi.single x.1 1)
    cases y with
    | inl y =>
      have := congrFun (congrFun (precompMatrix_comp a (φ ∘ₗ π) g) x) y
      rw [Matrix.mul_apply] at this ⊢
      simp only [dOne, Sum.elim_inl]
      rw [← this]
      simp only [PrecompMatrix, LinearMap.comp_apply, hb, map_nsmul, Pi.smul_apply, groupRingActionMatrix_prime_pow_smul a hl, Matrix.zero_apply]
    | inr i =>
      have key : (Ψ i (c (π (g (Pi.single x.1 1))))) x.2 = 0 := by
        rw [hb, map_nsmul, map_nsmul, W_kill a hl]; rfl
      rw [single_sum (g (Pi.single x.1 1)), map_sum, map_sum, map_sum, HomCoordinateMatrices.ev_sum] at key
      simp only [map_smul, HomCoordinateMatrices.smul_at] at key
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [dOne, Sum.elim_inr, PrecompMatrix, mul_neg, Finset.sum_neg_distrib, neg_eq_zero, smul_eq_mul,
        Matrix.zero_apply] at key ⊢
      exact key

end FramedDeformation.GreenbergWiles₄.QuotientLiftGluing
end
end
section

open scoped Matrix

namespace FramedDeformation.GreenbergWiles₄.MatrixColumnAssembly

theorem col_eq {Λ X Y Z : Type} [CommRing Λ] [Fintype Y] (M : Matrix X Y Λ) (N : Matrix Y Z Λ) (x : X)
    (z : Z) : (M * N) x z = (M *ᵥ fun y => N y z) x := by
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem matAsm : FramedDeformation.GreenbergWiles₄.SelmerAlgebraStatements.MatAsm := by
  intro Λ F₁ F₂ T _ _ _ _ _ _ r d₁ d₂ ε A B β h21 hε hAB hBA h3 h2
  classical
  choose x hx using fun y : T => h3 (Pi.single y 1)
  let s3 : Matrix F₂ T Λ := fun f y => x y f
  have hs3 : d₂ * s3 = β • ε := by
    ext t y
    rw [col_eq]
    have := congrFun (hx y) t
    simpa [s3, Matrix.mulVec, dotProduct, Pi.single_apply] using this
  let U : Matrix F₂ F₂ Λ := β • 1 - s3 * d₂
  have hU : d₂ * U = 0 := by
    simp only [U, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc, hs3,
      Matrix.smul_mul, hε, sub_self]
  choose v hv using fun w : F₂ => h2 (fun f => U f w) (by
    funext t
    have := congrFun (congrFun hU t) w
    rw [col_eq] at this
    simpa using this)
  refine ⟨Matrix.of fun f w => v w f, β • s3 * A, ?_, ?_⟩
  · rw [Matrix.mul_assoc, h21, Matrix.mul_zero]
  · have hd1 : d₁ * (Matrix.of fun f w => v w f : Matrix F₁ F₂ Λ) = β • U := by
      ext f w
      rw [col_eq]
      have := congrFun (hv w) f
      simpa using this
    have h' : β • s3 * A * (B * d₂) = β • (s3 * d₂) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, hAB, hε, Matrix.smul_mul]
    rw [hd1, h', smul_sub, sub_add_cancel, smul_smul, sq]

end FramedDeformation.GreenbergWiles₄.MatrixColumnAssembly
end
section

open scoped Classical Matrix
open PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.AbstractTraceModEll

noncomputable section
namespace FramedDeformation.GreenbergWiles₄
namespace PresentationColumns
theorem cols {Λ X Y Z : Type} [CommRing Λ] [Fintype Y] [Fintype Z] [DecidableEq Z] (d : Matrix X Y Λ)
    (M : Matrix X Z Λ) (h : ∀ z, ∃ v, d *ᵥ v = M *ᵥ Pi.single z 1) : ∃ s : Matrix Y Z Λ, d * s = M := by
  choose v hv using h
  refine ⟨Matrix.of fun y z => v z y, Matrix.ext fun x z => ?_⟩
  have := congrFun (hv z) x
  rw [Matrix.mulVec_single_one] at this
  exact this
end PresentationColumns
open PresentationColumns

theorem matAsm_holds : SelmerAlgebraStatements.MatAsm := by
  intro Λ F₁ F₂ T _ _ _ _ _ _ r d₁ d₂ ε A B β h1 h2 h3 _ h5 h6
  obtain ⟨s, hs⟩ := cols d₂ (β • ε) fun z => by
    rw [Matrix.smul_mulVec]; exact h5 _
  have hu : d₂ * (β • (1 : Matrix F₂ F₂ Λ) - s * d₂) = 0 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hs, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h2, sub_self]
  obtain ⟨s₂, hs₂⟩ := cols d₁ (β • (β • (1 : Matrix F₂ F₂ Λ) - s * d₂)) fun z => by
    rw [Matrix.smul_mulVec]
    exact h6 _ (by rw [Matrix.mulVec_mulVec, hu, Matrix.zero_mulVec])
  refine ⟨s₂, β • (s * A), by rw [Matrix.mul_assoc, h1, Matrix.mul_zero], ?_⟩
  rw [hs₂, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A, h3, h2, smul_sub, sub_add_cancel,
    smul_smul, pow_two]

theorem selmerAlgebra_statement_holds : SelmerAlgebraStatements.InducedCharacterLinear := by
  intro L Γ Λ ω Y _ _ _ _ _ _ _ a g R χ e hL hΛ hR he hχ
  have : NeZero L := ⟨hL.ne'⟩
  let c : ZMod L →+* Λ := ZMod.castHom (ringChar.dvd hΛ) Λ
  have hc : ∀ (x : ZMod L) (v : ω → Λ), x.val • v = c x • v := fun x v => by
    rw [← Nat.cast_smul_eq_nsmul Λ, ZMod.natCast_val]; rfl
  have hS : ∀ s ∈ Subgroup.zpowers g, a s *ᵥ e = e ∧ ∀ y, χ (o s • y) = χ y := fun s hs => by
    obtain ⟨n, rfl⟩ := (mem_powers_iff_mem_zpowers.2 hs)
    induction n with
    | zero => exact ⟨by simp, fun y => by simp⟩
    | succ n ih =>
      have ih := ih (Subgroup.pow_mem _ (Subgroup.mem_zpowers g) n)
      refine ⟨?_, fun y => ?_⟩
      · simp only [pow_succ, map_mul, ← Matrix.mulVec_mulVec, he] at ih ⊢; exact ih.1
      · simp only [pow_succ, map_mul, mul_smul] at ih ⊢; rw [ih.2, hχ]
  let F : Y → Γ → ω → Λ := fun y γ => c (χ (o γ⁻¹ • y)) • (a γ *ᵥ e)
  have F1 : ∀ y γ r, r⁻¹ * γ ∈ Subgroup.zpowers g → F y γ = F y r := fun y γ r h => by
    have e1 : γ = r * (r⁻¹ * γ) := by group
    have e2 : a γ *ᵥ e = a r *ᵥ e := by
      rw [e1, map_mul, ← Matrix.mulVec_mulVec, (hS _ h).1]
    have e3 : χ (o γ⁻¹ • y) = χ (o r⁻¹ • y) := by
      rw [← (hS _ h).2, oo]; congr 3; group
    simp only [F, e2, e3]
  have F2 : ∀ y h γ, F (o h • y) γ = a h *ᵥ F y (h⁻¹ * γ) := fun y h γ => by
    simp only [F]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← map_mul, oo]
    congr 4 <;> group
  choose ρ hρ uρ using hR
  have back : ∀ h r, r ∈ R → ρ (h * ρ (h⁻¹ * r)) = r := fun h r hr => by
    refine (uρ _ r ⟨hr, ?_⟩).symm
    have := Subgroup.inv_mem _ (hρ (h⁻¹ * r)).2
    convert this using 1; group
  let P : Y →+ MatrixActionModule a Λ := AddMonoidHom.mk' (fun y => (∑ r ∈ R, F y r : ω → Λ)) fun y y' => by
    change (∑ r ∈ R, F (y + y') r : ω → Λ) = ∑ r ∈ R, F y r + ∑ r ∈ R, F y' r
    simp only [F, smul_add, map_add, add_smul, Finset.sum_add_distrib]
  refine ⟨PolarisedDeformation.GreenbergWilesCohomology.mkLin P fun h y => ?_, fun y j => ?_⟩
  · rw [MatrixActionModule.smul]
    change (∑ r ∈ R, F (o h • y) r : ω → Λ) = a h *ᵥ ∑ r ∈ R, F y r
    rw [Matrix.mulVec_sum]
    refine Finset.sum_nbij' (fun r => ρ (h⁻¹ * r)) (fun r => ρ (h * r)) (fun r _ => (hρ _).1)
      (fun r _ => (hρ _).1) (fun r hr => back h r hr) (fun r hr => by simpa using back h⁻¹ r hr) fun r _ => ?_
    rw [F2, F1 y _ _ (hρ _).2]
  · change (∑ r ∈ R, F y r : ω → Λ) j = _
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun r _ => by simp only [F, ← hc]; rfl

end FramedDeformation.GreenbergWiles₄
end
end
section

open scoped Classical
open PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.AbstractTraceModEll FramedDeformation.GreenbergWiles₄.KernelFactorizationRelation
noncomputable section
namespace FramedDeformation.GreenbergWiles₄.NormCocycleValue
variable {Γ : Type} [Group Γ] [Fintype Γ] {𝔅 Cb Kx : Type} [AddCommGroup 𝔅]
  [Module (IntegralGroupRing₂ Γ) 𝔅] [AddCommGroup Cb] [Module (IntegralGroupRing₂ Γ) Cb] [AddCommGroup Kx] [Module (IntegralGroupRing₂ Γ) Kx]
  {l : ℕ} {C : Submodule (IntegralGroupRing₂ Γ) Cb} {d : Cb →ₗ[IntegralGroupRing₂ Γ] 𝔅} {ι : Kx →ₗ[IntegralGroupRing₂ Γ] Cb} {m n : ℕ} {A : Type}
  [AddCommGroup A] [Module (IntegralGroupRing₂ Γ) A] {φ₀ : (Fin m → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] 𝔅} {c : A →ₗ[IntegralGroupRing₂ Γ] C}
  {φ : A →ₗ[IntegralGroupRing₂ Γ] (Fin m → IntegralGroupRing₂ Γ)} {π : (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] A}
  {M G : Type} [AddCommGroup M] [Module (IntegralGroupRing₂ Γ) M] [AddCommGroup G] [Module (IntegralGroupRing₂ Γ) G]
  {H Ω : Type} [Group H] [AddCommGroup Ω] [DistribMulAction H Ω] {p : H →* Γ} {κ : Kx →+ Ω}
  {ε : G →ₗ[IntegralGroupRing₂ Γ] M} {z : M →ₗ[IntegralGroupRing₂ Γ] Q Γ l (Fin n → IntegralGroupRing₂ Γ)} {Φ : H → M →+ Ω}

theorem of_mul_norm_element (P : Subgroup Γ) {g : Γ} (hg : g ∈ P) : o g * GroupRingNormElement₂ P = GroupRingNormElement₂ P := by
  rw [GroupRingNormElement₂, Finset.mul_sum]
  refine Finset.sum_nbij' (fun h => g * h) (fun h => g⁻¹ * h) ?_ ?_ ?_ ?_ ?_
  · intro h hh
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, mul_mem hg (Finset.mem_filter.1 hh).2⟩
  · intro h hh
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, mul_mem (inv_mem hg) (Finset.mem_filter.1 hh).2⟩
  · intro h _; simp
  · intro h _; simp
  · intro h _; rw [map_mul]

theorem kummerValue_of_fixed (hl : l ≠ 0) (hM : ∀ x : M, l • x = 0) (hε : Function.Surjective ε)
    (hκe : ∀ g a, κ (o (p g) • a) = g • κ a) (hz : Rel d ι φ₀ c φ π p κ ε z Φ) (s : H) (x : M)
    (y₀ : Fin n → IntegralGroupRing₂ Γ) (h1 : o (p s) • x = x)
    (h2 : z x = mq Γ l _ (GroupRingNormElement₂ (Subgroup.zpowers (p s)) • y₀)) :
    IsNormValueAtFixedVector l C ι p κ Φ s x (c (π y₀)) := by
  obtain ⟨zt, f, y, lam, a1, a2, a3, a4, a5⟩ := hz
  obtain ⟨g, rfl⟩ := hε x
  obtain ⟨q, a, e1, e2, e3⟩ := a4 (l • g) (by rw [map_nsmul, hM])
  rw [map_nsmul] at e1 e2 e3
  obtain rfl := pi_groupRing_nsmul_cancel hl e1
  have hg0 : ε (o (p s)⁻¹ • g - g) = 0 := by
    rw [map_sub, map_smul, sub_eq_zero]
    calc o (p s)⁻¹ • ε g = o (p s)⁻¹ • o (p s) • ε g := by rw [h1]
      _ = ε g := io _ _
  obtain ⟨p1, b', f1, f2, f3⟩ := a4 _ hg0
  obtain ⟨p2, hp2⟩ : ∃ p2, l • p2 = zt g - GroupRingNormElement₂ (Subgroup.zpowers (p s)) • y₀ :=
    mq_eq_zero_iff.1 (by rw [map_sub, sub_eq_zero, a1, h2])
  have hN : o (p s)⁻¹ • GroupRingNormElement₂ (Subgroup.zpowers (p s)) • y₀ = GroupRingNormElement₂ (Subgroup.zpowers (p s)) • y₀ := by
    rw [← mul_smul, of_mul_norm_element _ (inv_mem (Subgroup.mem_zpowers _))]
  have hp : p1 = o (p s)⁻¹ • p2 - p2 := pi_groupRing_nsmul_cancel hl (by
    rw [← f1, map_sub, map_smul, smul_sub, smul_comm l (o (p s)⁻¹) p2, hp2, smul_sub, hN]
    abel)
  subst hp
  have ht : zt g = GroupRingNormElement₂ (Subgroup.zpowers (p s)) • y₀ + l • p2 := by rw [hp2]; abel
  refine ⟨lam g, a, o (p s) • b', y g - c (π p2), e3, ?_, ?_, ?_⟩
  · rw [a5, hκe, ← f3, map_sub, smul_sub]; abel
  · rw [e2, ht]
    simp only [map_add, map_smul, map_nsmul, Submodule.coe_add, Submodule.coe_smul_of_tower,
      smul_sub]
    abel
  · rw [map_smul, f2]
    simp only [map_sub, map_smul, Submodule.coe_sub, Submodule.coe_smul_of_tower, smul_sub, oi]
    abel

theorem rel_comp (h : Rel d ι φ₀ c φ π p κ ε z Φ) (β : M →ₗ[IntegralGroupRing₂ Γ] M) (bt : G →ₗ[IntegralGroupRing₂ Γ] G)
    (hb : ∀ g, ε (bt g) = β (ε g)) :
    Rel d ι φ₀ c φ π p κ ε (z ∘ₗ β) fun h => (Φ h).comp β.toAddMonoidHom := by
  obtain ⟨zt, f, y, lam, a1, a2, a3, a4, a5⟩ := h
  refine ⟨zt ∘ₗ bt, f ∘ₗ bt, y ∘ₗ bt, lam.comp bt.toAddMonoidHom, fun g => ?_, fun g => a2 _,
    fun g => a3 _, fun g hg => a4 _ (by rw [hb, hg, map_zero]), fun h g => ?_⟩
  · exact (a1 _).trans (by rw [hb]; rfl)
  · change Φ h (β (ε g)) = h • lam (bt (o (p h)⁻¹ • g)) - lam (bt g)
    rw [← hb, a5, ← bt.map_smul]
end FramedDeformation.GreenbergWiles₄.NormCocycleValue

open FramedDeformation.GreenbergWiles₄.NormCocycleValue in
theorem FramedDeformation.GreenbergWiles₄.homologyDegreesTwoThree_holds : FramedDeformation.GreenbergWiles₄.HomologyDegreesTwoThree := by
  intro l N Γ _ _ 𝔅 Cb Kx _ _ _ _ _ _ C d ι m n A _ _ φ₀ c φ π M _ _ _ H Ω _ _ _ p κ β hT hR hK hM
  have hL := tateDataModulo_of_tate hT N
  refine ⟨fun t ht hμ => ?_, fun z hz => ?_⟩
  · obtain ⟨u, hu⟩ := ker_fac hL hR t fun x => LinearMap.congr_fun ht x
    refine LinearMap.ext fun x => hu _ (hK.inj ?_)
    rw [map_zero]
    exact hμ (κ.comp u.toAddMonoidHom) (fun g x => by simp [hK.eqv]) x
  · let ε : (M →₀ IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] M := Finsupp.linearCombination (IntegralGroupRing₂ Γ) id
    have hε : Function.Surjective ε := fun x => ⟨Finsupp.single x 1, by simp [ε]⟩
    obtain ⟨Φ, hΦ⟩ := rel_ex' (ε := ε) (z := z) hL hR hε hK.eqv hK.div
      fun x => LinearMap.congr_fun hz x
    refine ⟨Φ, ?_, fun s x y h1 h2 => kummerValue_of_fixed hL.ne hM hε hK.eqv hΦ s x y h1 h2, ?_⟩
    · obtain ⟨e1, -, e3⟩ := hΦ.mem hL.ne hM hε
      refine ⟨e1, fun x => ?_⟩
      obtain ⟨α, a, q, y, f1, f2, f3, -⟩ := e3 x
      exact ⟨α, a, c (π q), y, f1, f2, f3⟩
    · rintro ⟨μ, hμ⟩
      obtain ⟨bt, hb⟩ := lift ε (β ∘ₗ ε) fun g => hε _
      have R0 := (rel_comp hΦ β bt hb).cob (-μ)
      have e : (fun h => (Φ h).comp β.toAddMonoidHom) + cob M Ω p (-μ) = 0 := by
        funext h
        ext x
        simp [cob_apply, hμ]
      rw [e] at R0
      obtain ⟨t, ht⟩ := rel_zero hL hR hM hε hK.surj hK.inj hK.eqv hK.fix R0
      exact ⟨t, ht⟩

end
end
section

open scoped Classical
open PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.AbstractTraceModEll

noncomputable section
namespace FramedDeformation.GreenbergWiles₄.CharactersSeparatePoints
variable {Γ : Type} [Group Γ]

theorem tr_comm (a b : IntegralGroupRing₂ Γ) : (a * b).coeff 1 = (b * a).coeff 1 := by
  rw [MonoidAlgebra.coeff_mul_apply_left, MonoidAlgebra.coeff_mul_apply_right]
  simp [mul_comm]

theorem coeff_o_mul (g h : Γ) (b : IntegralGroupRing₂ Γ) : (o g * b).coeff h = b.coeff (g⁻¹ * h) := by
  have : o g = MonoidAlgebra.single g (1 : ℤ) := rfl
  rw [this, MonoidAlgebra.coeff_single_mul_apply, one_mul]

theorem coeff_o (g h : Γ) : (o g : IntegralGroupRing₂ Γ).coeff h = if g = h then 1 else 0 := by
  have : o g = MonoidAlgebra.single g (1 : ℤ) := rfl
  rw [this, MonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem val_add_smul {L : ℕ} [NeZero L] {M : Type} [AddCommGroup M] {m : M} (hm : L • m = 0)
    (a b : ZMod L) : (a + b).val • m = a.val • m + b.val • m := by
  rw [ZMod.val_add, ← add_smul]
  conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) L]
  rw [add_smul ((a.val + b.val) % L), mul_comm, mul_smul, hm, smul_zero, add_zero]

theorem exists_zmod_character_ne_zero {L : ℕ} [NeZero L] {W : Type} [AddCommGroup W] (hW : ∀ w : W, L • w = 0) {w : W}
    (hw : w ≠ 0) : ∃ ψ : W →+ ZMod L, ψ w ≠ 0 := by
  have hL0 : (L : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne L
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hw
  let f : ℤ →+ AddCircle (1 : ℚ) := zmultiplesHom _ ((((1 : ℚ) / L : ℚ)) : AddCircle (1 : ℚ))
  have hf : ∀ k : ℤ, f k = (((k : ℚ) / L : ℚ) : AddCircle (1 : ℚ)) := fun k => by
    simp only [f, zmultiplesHom_apply]
    rw [← AddCircle.coe_zsmul]
    congr 1
    simp [div_eq_mul_inv]
  have hker : ∀ k : ℤ, f k = 0 ↔ (L : ℤ) ∣ k := fun k => by
    rw [hf, AddCircle.coe_eq_zero_iff]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have : (n : ℚ) = (k : ℚ) / L := by simpa using hn
      have h2 : (k : ℚ) = L * n := by rw [this]; field_simp
      exact_mod_cast h2
    · rintro ⟨n, rfl⟩
      exact ⟨n, by simp; field_simp⟩
  have hex : ∀ x : W, ∃ a : ℤ, f a = c x := fun x => by
    have h0 : L • c x = 0 := by rw [← map_nsmul, hW, map_zero]
    obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (c x)
    have hq' : (q : AddCircle (1 : ℚ)) = c x := hq
    rw [← hq', ← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at h0
    obtain ⟨n, hn⟩ := h0
    refine ⟨n, ?_⟩
    rw [hf, ← hq']
    congr 1
    have : (n : ℚ) = L * q := by simpa using hn
    rw [this]; field_simp
  choose a ha using hex
  let ψ : W →+ ZMod L := AddMonoidHom.mk' (fun x => ((a x : ℤ) : ZMod L)) fun x y => by
    rw [← Int.cast_add, ZMod.intCast_eq_intCast_iff_dvd_sub, ← hker]
    simp [map_sub, map_add, ha]
  refine ⟨ψ, fun h => hc ?_⟩
  have : (L : ℤ) ∣ a w := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h
  rw [← ha, (hker _).2 this]

end FramedDeformation.GreenbergWiles₄.CharactersSeparatePoints
end
end
