import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedLifting.GaloisLayerDefs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Statement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LinearPaths.DiagonalBlocks
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace GtSt
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

def DeformationPathOverField (pol : Prop) (L'' M : Fld) (a : G → Ql l) (R R' : G → BlockMatrix₃ m (Ql l)) (x : Ql l) (a₀ N N₀ : ℕ)
    (E₁ : Cf l) {u : ℕ} (h : Fin u → G) (σ₀ : G) : Prop :=
  ∀ E : Cf l, E₁ ≤ E → FiniteDimensional ℚ_[l] E → ∀ (x' ϖ : OE E) (N' : ℕ) (a' : G → OE E)
    (r r' : G → BlockMatrix₃ m (OE E)), (x' : Ql l) = x → ϖ ^ N' ∣ x' ^ N → (∀ g ∈ Gal (kp L''), (a' g : Ql l) = a g) →
    AgreesOn₂ (Gal (kp L'')) r R → AgreesOn₂ (Gal (kp L'')) r' R' →
  ∃ (A Λ : CompleteNoetherianLocalAlgebra E) (t : A.R) (j : Λ.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N' A.R) (a₀' a₁' : OPt A)
    (rt : G → BlockMatrix₃ m Λ.R) (ε : G → Λ.R), IsDisc A t ∧ a₀' t = x' ∧ a₁' t = 0 ∧ Finite Λ.R ∧
    (l : Λ.R) ^ N₀ = 0 ∧ IsContinuousLift pol L'' a' r' (Gal (kp L'')) Λ rt ∧ (∀ g ∈ Gal (kp L''), g ∈ Gal M → rt g = 1) ∧
    (∀ g ∈ Gal (kp L''), ∀ i i' (s : A.R), Ideal.Quotient.mk _ s = j (rt g i i') →
      r' g i i' - a₀' s ∈ spanAlgebraMapPow ϖ N' (OE E) ∧ r g i i' - a₁' s ∈ spanAlgebraMapPow ϖ N' (OE E)) ∧
    (∀ g ∈ Gal (kp L''), ∀ n : ℕ, (∀ ζ : Qb, ζ ^ l ^ N₀ = 1 → g ζ = ζ ^ n) → ε g = n) ∧
    (∀ w : Omg m pol → Λ.R, algebraMap _ Λ.R x' ^ a₀ • w ∈ Submodule.span Λ.R
      {y | ∃ g ∈ Gal (kp L''), ∃ i b, y = adW pol rt g *ᵥ eW pol (fun _ : Fin 1 => 1) rt (h i) b}) ∧
    adW pol rt σ₀ = 1 ∧ ε σ₀ - 1 ∣ algebraMap _ Λ.R x' ^ a₀

def LocalPropertyAtExponent (pol : Prop) (L : Fld) (a : G → Ql l) (R R' : G → BlockMatrix₃ m (Ql l)) (C : BlockLocalCondition l m) (tp : Fld → ℕ)
    (c : ℕ) (N : Fld) : Prop :=
  ∀ L' : Fld, FieldTower₃ L L' → Fd L' →
    ∃ E₁ : Cf l, FiniteDimensional ℚ_[l] E₁ ∧ ∀ E : Cf l, E₁ ≤ E → FiniteDimensional ℚ_[l] E →
    ∀ (ι : Type) [Fintype ι] (P : ι → Ideal Zb) (a₀ : G → OE E) (r r' : G → BlockMatrix₃ m (OE E)) (Rp : CompleteNoetherianLocalAlgebra E)
      (ρ : ι → G → BlockMatrix₃ m Rp.R) (y₀ y₁ : OPt Rp),
      (∀ i, (P i).IsMaximal ∧ (l : Zb) ∈ P i ∧ AutomorphyLiftingStatement.loc (kp L') (P i) ≤ Gal L' ⊓ Gal N) →
      (∀ i j, Same (kp L') (P i) (P j) → i = j) →
      (∀ P' : Ideal Zb, P'.IsMaximal → (l : Zb) ∈ P' → ∃ i, Same (kp L') (P i) P') →
      (∀ g ∈ Gal (kp L'), (a₀ g : Ql l) = a g) → AgreesOn₂ (Gal (kp L')) r R → AgreesOn₂ (Gal (kp L')) r' R' →
      IsLoc pol L' a₀ r' (fun i => AutomorphyLiftingStatement.loc L' (P i)) Rp ρ →
      (∀ i, ∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), (ρ i g).map y₀ = r' g ∧ (ρ i g).map y₁ = r g) →
      ∃ J : Ideal Rp.R, (∀ y : Pt Rp, y ∈ V Rp J ↔ ∀ i, C L' (P i) fun g => (ρ i g).map y) ∧
        TanLe J (Nat.card (Omg m pol) * Fintype.card ι + tp L') y₀ ∧
        ∃ (B : CompleteNoetherianLocalAlgebra E) (φ : Rp.R →ₐ[OE E] B.R) (b b' : OPt B), IsDomain B.R ∧ J ≤ RingHom.ker φ ∧
          (∀ i, ∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), ∀ s t, ((ρ i g).map φ - 1) s t ∈ Ideal.span {(l : B.R) ^ c}) ∧
          b.comp φ = y₀ ∧ b'.comp φ = y₁

theorem atP_iff_forall_exists_localPropertyAtExponent (pol : Prop) (L : Fld) (a : G → Ql l) (R R' : G → BlockMatrix₃ m (Ql l)) (C : BlockLocalCondition l m)
    (tp : Fld → ℕ) : LocalConditionAtPrime pol L a R R' C tp ↔ ∀ c : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ LocalPropertyAtExponent pol L a R R' C tp c N :=
  Iff.rfl

def OffC (pol : Prop) (L : Fld) (B : Finset ℕ) (a : G → Ql l) (R R' : G → BlockMatrix₃ m (Ql l)) (x : Ql l) (c : ℕ)
    (N : Fld) (E₁ : Cf l) : Prop :=
  ∀ E : Cf l, E₁ ≤ E → FiniteDimensional ℚ_[l] E → ∀ (F' L' : Fld) (P : Ideal Zb) (x' : OE E) (a' : G → OE E)
    (r r' : G → BlockMatrix₃ m (OE E)) (A : CompleteNoetherianLocalAlgebra E) (t : A.R), FiniteDimensional ℚ F' → kp L ≤ F' → L ≤ L' →
    P.IsMaximal → ¬ Off B P → (l : Zb) ∉ P → AutomorphyLiftingStatement.loc F' P ≤ Gal L' ⊓ Gal N → (x' : Ql l) = x →
    (∀ g ∈ Gal F', (a' g : Ql l) = a g) → AgreesOn₂ (Gal F') r R → AgreesOn₂ (Gal F') r' R' → t ∈ maximalIdeal A.R →
    BothBlocksGeneric pol (AutomorphyLiftingStatement.loc F' P) r' ∧ ∃ σ : G → BlockMatrix₃ m A.R, IsContinuousLift pol L' a' r' (AutomorphyLiftingStatement.loc F' P) A σ ∧
      OneMod (AutomorphyLiftingStatement.loc F' P) (Ideal.span {(l : A.R) ^ c}) σ ∧ ∀ b : OPt A,
        (b t = 0 → ∀ g ∈ AutomorphyLiftingStatement.loc F' P, (σ g).map b = r' g) ∧
        (b t = x' → BothBlocksGeneric pol (AutomorphyLiftingStatement.loc F' P) (fun g => (σ g).map b) ∧ ∀ g ∈ Ine P ⊓ Gal F', (σ g).map b = r g)

def GoodDecompositionGroups : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) (T : Finset (Ideal Zb)) (c : InfinitePlace F → Gal F)
  (v : FramedPlace F T), FiniteDimensional ℚ F → TR F → (∀ P ∈ T, P.IsMaximal) → (∀ w, WeilDeligneTheory.IsConjAt F w (c w)) →
  Good l (dgp F T c v)

structure IsAdmissibleFieldChoice (pol : Prop) (L : Fld) (B : Finset ℕ) (a : G → Ql l) (R R' : G → BlockMatrix₃ m (Ql l)) (C : BlockLocalCondition l m)
    (tp : Fld → ℕ) (Y Z L' M : Fld) {u : ℕ} (h : Fin u → G) (δ : ℝ) (x : Ql l) (a₀ s c₁ N₀ : ℕ)
    (E₀ : Cf l) (σ₀ : G) (Np No : Fld) (Eo : Cf l) (T : Finset (Ideal Zb))
    (cc : InfinitePlace (kp L') → Gal (kp L')) : Prop where
  twr : FieldTower₃ L L'
  fd : Fd L'
  disj : LinearlyDisjointFromGalois (kp L) (kp L') Y
  locZ : ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → AutomorphyLiftingStatement.loc (kp L') P ≤ Gal L' ⊓ Gal Z ⊓ Gal Np ⊓ Gal No
  fdM : FiniteDimensional ℚ M
  locM : ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → AutomorphyLiftingStatement.loc (kp L') P ≤ Gal M
  inertiaMem : ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ g ∈ Ine P ⊓ Gal (kp L'), g ∈ Gal M
  hinf : ∀ i, h i ∈ CyclotomicTowerGroup l L'
  upos : 0 < u
  del : δ = ‖x‖ ^ a₀
  spanR : Submodule.span (Ql l) ((fun g => (R g).toBlocks₁₁) '' CyclotomicTowerGroup l L') = ⊤
  spanR' : Submodule.span (Ql l) ((fun g => (R' g).toBlocks₁₁) '' CyclotomicTowerGroup l L') = ⊤
  xne : x ≠ 0
  xlt : ‖x‖ < 1
  near : ∀ g ∈ Gal (kp L), ∀ i j, ‖R g i j - R' g i j‖ ≤ ‖x‖ ^ 2
  two : ‖x‖ ^ s ≤ ‖(2 : Ql l)‖
  cl : ‖(l : Ql l)‖ ^ c₁ ≤ ‖x‖ ^ (3 * (24 * s + 18 * a₀) + 4)
  galM : GalOver (kp L') M
  LM : L' ≤ M
  fdE : FiniteDimensional ℚ_[l] E₀
  xE : x ∈ E₀
  small : ∀ g ∈ Gal M, ∀ i j, ‖(R g - 1) i j‖ ≤ ‖x‖ ^ (6 * (24 * s + 18 * a₀) + 7) ∧
    ‖(R' g - 1) i j‖ ≤ ‖x‖ ^ (6 * (24 * s + 18 * a₀) + 7)
  sig : σ₀ ∈ Gal L'
  comm : ∀ g ∈ Gal L', σ₀ * g * σ₀⁻¹ * g⁻¹ ∈ Gal M
  disc : ∀ i, ∀ g ∈ Gal M, ‖x‖ ^ a₀ ≤ ‖(R' (h i * g)).toBlocks₁₁.charpoly.discr‖
  path : DeformationPathOverField pol L' M a R R' x a₀ (6 * (24 * s + 18 * a₀) + 7) N₀ E₀ h σ₀
  finiteDimensionalRat : FiniteDimensional ℚ Np
  atp : LocalPropertyAtExponent pol L a R R' C tp c₁ Np
  fdNo : FiniteDimensional ℚ No
  finiteDimensionalPadic : FiniteDimensional ℚ_[l] Eo
  off : OffC pol L B a R R' x c₁ No Eo
  reps : GreenbergWilesCohomology.Reps (kp L') T
  ne : T.Nonempty
  max : ∀ P ∈ T, P.IsMaximal
  out : ∀ P : Ideal Zb, P.IsMaximal → (GreenbergWilesCohomology.Out (kp L') T P ↔ Off B P)
  split : ∀ P ∈ T, AutomorphyLiftingStatement.loc (kp L') P ≤ Gal L'
  conj : ∀ v, WeilDeligneTheory.IsConjAt (kp L') v (cc v)
  tr : TR (kp L')
  cm : CM (kp L') L'
  card_infinitePlace₂ : Nat.card (InfinitePlace (kp L')) = Module.finrank ℚ (kp L')

structure IsAdmissibleGlobalData (pol : Prop) (L' M : Fld) (R' : G → BlockMatrix₃ m (Ql l)) (tp : Fld → ℕ) {u : ℕ} (h : Fin u → G)
    (δ : ℝ) {E : Cf l} (D : GlobalLiftingData l E m) (r : G → BlockMatrix₃ m (OE E)) (ϖ : OE E) (b c N N₀ dp : ℕ) (A Λ : CompleteNoetherianLocalAlgebra E)
    (t : A.R) (j : Λ.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R) (a₀ a₁ : OPt A) (rt : G → BlockMatrix₃ m Λ.R) (ε : G → Λ.R)
    (x₀ : D.R₀.R →ₐ[OE E] Λ.R) (y₀ y₁ : OPt D.R₀) (β : Λ.R) (σ₀ : G) : Prop where
  ok : D.Ok
  polarization_condition : D.pol = pol
  hF : D.F = kp L'
  hL : D.L = L'
  unif : Unif ϖ
  isd : IsDisc A t
  bc : 3 * b + 3 ≤ c
  cN : c ≤ N
  bN : 6 * b + 6 ≤ N
  path : FiniteRingPathData D ϖ N r A Λ j a₀ a₁ rt
  char : (l : Λ.R) ^ N₀ = 0
  cyc : ∀ g ∈ Gal D.F, ∀ n : ℕ, (∀ ζ : Qb, ζ ^ l ^ N₀ = 1 → g ζ = ζ ^ n) → ε g = n
  dvd : (2 * (2 * β) ^ 3) ^ 6 ∣ algebraMap _ Λ.R ϖ ^ b
  pts : ∀ v, ∀ g ∈ dgp D.F D.T D.c v, (D.ρ v g).map x₀ = rt g ∧ (D.ρ v g).map y₀ = D.R' g ∧
    (D.ρ v g).map y₁ = r g
  tangentBound_eq : dp = Nat.card (Omg m D.pol) * Nat.card D.PlacesAboveResidueChar₂ + tp L'
  tan : TanLe D.J (D.dim dp) y₀
  chain : Chain ϖ c N D.J (D.dim dp) (j.comp x₀) (y₀, a₀) (y₁, a₁)
  gset : IsUnramifiedTorsionGaloisModule l N₀ D.F (adW D.pol rt) ε D.T D.c
  fdM : FiniteDimensional ℚ M
  galM : GalOver D.F M
  LM : D.L ≤ M
  rtM : ∀ g ∈ Gal M, rt g = 1
  MF : ∀ g ∈ Gal M, g ∈ Gal D.F
  LF : ∀ g ∈ Gal D.L, g ∈ Gal D.F
  span : ∀ w : Omg m D.pol → Λ.R, β • w ∈ Submodule.span Λ.R
    {y | ∃ g ∈ Gal D.F, ∃ i b, y = adW D.pol rt g *ᵥ eW D.pol (fun _ : Fin 1 => 1) rt (h i) b}
  sig : σ₀ ∈ Gal D.L
  comm : ∀ g ∈ Gal D.L, σ₀ * g * σ₀⁻¹ * g⁻¹ ∈ Gal M
  adS : adW D.pol rt σ₀ = 1
  epS : ε σ₀ - 1 ∣ β
  disc : ∀ i, ∀ g ∈ Gal M, δ ≤ ‖(R' (h i * g)).toBlocks₁₁.charpoly.discr‖
  card_infinitePlace₂ : Nat.card (InfinitePlace D.F) = Module.finrank ℚ D.F

def AuxiliaryFieldChoice₂ : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (pol : Prop) (L : Fld) (B : Finset ℕ) (a : G → Ql l)
  (R R' : G → BlockMatrix₃ m (Ql l)) (C : BlockLocalCondition l m) (tp : Fld → ℕ) (Y Z : Fld), Pair pol L B a R R' → InertiallyConjugateAwayFromEll L B R R' →
  LocalConditionAtPrime pol L a R R' C tp → FiniteDimensional ℚ Y → GalOver (kp L) Y → FiniteDimensional ℚ Z →
  ∃ (L' M : Fld) (u : ℕ) (h : Fin u → G) (δ : ℝ) (x : Ql l) (a₀ s c₁ N₀ : ℕ) (E₀ : Cf l) (σ₀ : G)
    (Np No : Fld) (Eo : Cf l) (T : Finset (Ideal Zb)) (cc : InfinitePlace (kp L') → Gal (kp L')),
    IsAdmissibleFieldChoice pol L B a R R' C tp Y Z L' M h δ x a₀ s c₁ N₀ E₀ σ₀ Np No Eo T cc

def GlobalDataConstruction₂ : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (pol : Prop) (L : Fld) (B : Finset ℕ) (a : G → Ql l)
  (R R' : G → BlockMatrix₃ m (Ql l)) (C : BlockLocalCondition l m) (tp : Fld → ℕ) (Y Z L' M : Fld) (u : ℕ) (h : Fin u → G) (δ : ℝ)
  (x : Ql l) (a₀ s c₁ N₀ : ℕ) (E₀ : Cf l) (σ₀ : G) (Np No : Fld) (Eo : Cf l) (T : Finset (Ideal Zb))
  (cc : InfinitePlace (kp L') → Gal (kp L')), Pair pol L B a R R' → InertiallyConjugateAwayFromEll L B R R' → C.Inv pol →
  IsAdmissibleFieldChoice pol L B a R R' C tp Y Z L' M h δ x a₀ s c₁ N₀ E₀ σ₀ Np No Eo T cc →
  ∀ E₁ : Cf l, FiniteDimensional ℚ_[l] E₁ → ∃ (E : Cf l) (D : GlobalLiftingData l E m) (r : G → BlockMatrix₃ m (OE E)),
    E₁ ≤ E ∧ D.pol = pol ∧ D.F = kp L' ∧ D.L = L' ∧ D.Ok ∧ (∀ g ∈ Gal (kp L'), (D.a g : Ql l) = a g) ∧
    AgreesOn₂ (Gal (kp L')) D.R' R' ∧ AgreesOn₂ (Gal (kp L')) r R ∧
    (∀ P : Ideal Zb, P.IsMaximal → (GreenbergWilesCohomology.Out D.F D.T P ↔ Off B P)) ∧
    (∀ y : Pt D.R₀, y ∈ V D.R₀ D.J ↔
      ∀ P : D.T, (l : Zb) ∈ P.1 → C L' P.1 fun g => (D.ρ (Sum.inl P) g).map y) ∧
    ∃ (ϖ : OE E) (b c N dp : ℕ) (A Λ : CompleteNoetherianLocalAlgebra E) (t : A.R) (j : Λ.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R)
      (a₀' a₁' : OPt A) (rt : G → BlockMatrix₃ m Λ.R) (ε : G → Λ.R) (x₀ : D.R₀.R →ₐ[OE E] Λ.R) (y₀ y₁ : OPt D.R₀)
      (β : Λ.R), IsAdmissibleGlobalData pol L' M R' tp h δ D r ϖ b c N N₀ dp A Λ t j a₀' a₁' rt ε x₀ y₀ y₁ β σ₀

def TaylorWilesPatchingConclusion : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (pol : Prop) (L' M : Fld) (R' : G → BlockMatrix₃ m (Ql l))
  (tp : Fld → ℕ) (u : ℕ) (h : Fin u → G) (δ : ℝ) (E : Cf l) (D : GlobalLiftingData l E m) (r : G → BlockMatrix₃ m (OE E))
  (ϖ : OE E) (b c N N₀ dp : ℕ) (A Λ : CompleteNoetherianLocalAlgebra E) (t : A.R) (j : Λ.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R) (a₀ a₁ : OPt A)
  (rt : G → BlockMatrix₃ m Λ.R) (ε : G → Λ.R) (x₀ : D.R₀.R →ₐ[OE E] Λ.R) (y₀ y₁ : OPt D.R₀) (β : Λ.R) (σ₀ : G),
  IsAdmissibleGlobalData pol L' M R' tp h δ D r ϖ b c N N₀ dp A Λ t j a₀ a₁ rt ε x₀ y₀ y₁ β σ₀ →
  ∀ (h' : Fin u → G) (K : ℕ → Fld), (∀ i, h' i ∈ CyclotomicTowerGroup l L' ∧ (h i)⁻¹ * h' i ∈ Gal M) →
    (∀ n, FiniteDimensional ℚ (K n)) →
    (∀ n, ∀ g ∈ Gal L', ∀ g' ∈ Gal L', g * g' * g⁻¹ * g'⁻¹ ∈ Gal (K n)) →
  ∃ (q : ℕ) (ι : Fin q → Fin u) (Q : ℕ → TaylorWilesPrimes q),
    (∀ n, (Q n).Ok l n D.F D.L D.T ∧ ∀ i, Dec ((Q n).P i) ≤ Gal L' ∧
      (h' (ι i))⁻¹ * (Q n).φ i ∈ Gal (K n) ∧ δ ≤ ‖(R' ((Q n).φ i)).toBlocks₁₁.charpoly.discr‖) ∧
    ∀ (U : Ultrafilter ℕ) (Dn : ℕ → Set G) (B₀ : CompleteNoetherianLocalAlgebra E) (η : Fin q → Fin 1 → B₀.R) (X : (ℕ → G) → B₀.R)
      (z₀ : OPt B₀) (D₀ : ℕ), AutIn D U (fun _ => 1) Q Dn B₀ η X z₀ D₀ →
      D₀ + Nat.card (Omg m pol) * Module.finrank ℚ (kp L') ≤
        tp L' + omR m pol * Module.finrank ℚ (kp L') + q + (if pol then 0 else 1) ∧
      (tp L' + omR m pol * Module.finrank ℚ (kp L') + q + (if pol then 0 else 1) ≤
        D₀ + Nat.card (Omg m pol) * Module.finrank ℚ (kp L') →
      ∀ (σ : PS E (q * 1) →ₐ[OE E] B₀.R) (x : (ℕ → G) → OE E),
        (∀ i b, σ (MvPowerSeries.X (finProdFinEquiv (i, b))) = η i b) → TrLim U Dn r x →
        ∀ p : MvPolynomial {γ : ℕ → G // ∀ n, γ n ∈ Dn n} (PS E (q * 1)),
          MvPolynomial.eval₂ (σ : PS E (q * 1) →+* B₀.R) (fun γ => X γ.1) p = 0 →
          MvPolynomial.eval₂ MvPowerSeries.constantCoeff (fun γ => x γ.1) p = 0)

theorem globalSetup_of_parts (h1 : AuxiliaryFieldChoice₂) (h2 : GlobalDataConstruction₂) (h3 : TaylorWilesPatchingConclusion) : T.GTop := by
  intro l _ m pol L B a R R' C tp Y Z hP hO hI hA hY hYg hZ
  obtain ⟨L', M, u, h, δ, x, a₀, s, c₁, N₀, E₀, σ₀, Np, No, Eo, T, cc, hF⟩ :=
    h1 l m pol L B a R R' C tp Y Z hP hO hA hY hYg hZ
  refine ⟨L', M, u, h, δ, hF.twr, hF.fd, hF.disj,
    fun P hP1 hP2 => (hF.locZ P hP1 hP2).trans (inf_le_left.trans inf_le_left), hF.fdM, hF.hinf, ?_,
    hF.spanR, hF.spanR', fun E₁ hE₁ => ?_⟩
  · rw [hF.del]; exact pow_pos (norm_pos_iff.2 hF.xne) _
  · obtain ⟨E, D, r, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, ϖ, b, c, N, dp, A, Λ, t, j, a₀', a₁', rt, ε,
      x₀, y₀, y₁, β, hD⟩ := h2 l m pol L B a R R' C tp Y Z L' M u h δ x a₀ s c₁ N₀ E₀ σ₀ Np No Eo T cc
        hP hO hI hF E₁ hE₁
    exact ⟨E, D, r, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10,
      h3 l m pol L' M R' tp u h δ E D r ϖ b c N N₀ dp A Λ t j a₀' a₁' rt ε x₀ y₀ y₁ β σ₀ hD⟩

end GtSt
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace GlobalSetupCyclotomicLemmas
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem cyc_le (p a n : ℕ) : AutomorphyLiftingStatement.cyc (p ^ n) ≤ AutomorphyLiftingStatement.cyc (p ^ (a + n)) := by
  unfold AutomorphyLiftingStatement.cyc
  refine IntermediateField.adjoin_le_iff.2 fun z hz => IntermediateField.subset_adjoin _ _ ?_
  simp only [Set.mem_ofPred_eq] at hz ⊢
  rw [pow_add, mul_comm, pow_mul, hz, one_pow]

theorem taylorWiles_mono_level {q : ℕ} (Q : TaylorWilesPrimes q) (p a n : ℕ) (F L : Fld) (T : Finset (Ideal Zb))
    (h : Q.Ok p (a + n) F L T) : Q.Ok p n F L T :=
  ⟨h.max, h.out, h.inj, fun i => (h.split i).trans (inf_le_inf_left _
    (IntermediateField.fixingSubgroup_le (by
      have := cyc_le p a (n + 2); rwa [← add_assoc] at this))), h.frob, h.tame⟩

theorem hom_eq {M' : Type} [Monoid M'] {H : Subgroup G} {r : G → M'} (hr : IsHom H r) {a b : G}
    (ha : a ∈ H) (hb : b ∈ H) (h1 : r b = 1) : r (a * b) = r a := by
  rw [hr a ha b hb, h1, mul_one]

theorem lieCoord_lieBasis_eq_one_apply (pol : Prop) (A : Type) [CommRing A] (x y : Omg m pol) :
    blockCoordinate₂ pol (bas pol A y) x = (1 : Matrix (Omg m pol) (Omg m pol) A) x y := by
  obtain ⟨⟨bx, ix, jx⟩, hx⟩ := x
  obtain ⟨⟨b', iy, jy⟩, hy⟩ := y
  rw [Matrix.one_apply]
  cases bx <;> cases b' <;> by_cases hp : pol <;>
    simp_all [blockCoordinate₂, bas, lie, Matrix.single_apply, Matrix.fromBlocks, Subtype.ext_iff] <;> aesop

theorem adjointMatrix_eq_one_of_eq_one (pol : Prop) {A : Type} [CommRing A] (r : G → BlockMatrix₃ m A) (g : G) (h1 : r g = 1)
    (h2 : r g⁻¹ = 1) : adW pol r g = 1 := by
  ext x y
  simp only [adW, Matrix.of_apply, h1, h2, one_mul, mul_one, lieCoord_lieBasis_eq_one_apply]

theorem mem_gal_of_mem_cyclotomicTowerGroup {L : Fld} {g : G} (hg : g ∈ CyclotomicTowerGroup l L) : g ∈ Gal L ∧ ∀ n, g ∈ Gal (AutomorphyLiftingStatement.cyc (l ^ n)) := by
  unfold CyclotomicTowerGroup at hg
  exact ⟨(Subgroup.mem_inf.1 hg).1, fun n => Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 hg).2 n⟩

def ccA (E : Cf l) (n : ℕ) (B : Type) [CommRing B] [Algebra (OE E) B] : PS E n →ₐ[OE E] B :=
  { toRingHom := (algebraMap (OE E) B).comp MvPowerSeries.constantCoeff
    commutes' := fun r => by simp [MvPowerSeries.algebraMap_apply] }

end GlobalSetupCyclotomicLemmas
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace GlobalSetupConclusion

theorem taylorWilesPatchingConclusion_holds (hTW : T.ExistsTaylorWilesPrimes) (hGP : T.GaloisPointLifting) : GtSt.TaylorWilesPatchingConclusion := by
  intro l _ m pol L' M R' tp u h δ E D r ϖ b c N N₀ dp A Λ t j a₀ a₁ rt ε x₀ y₀ y₁ β σ₀ hD h' K hh' hK hcomm
  have hhom : IsHom (Gal D.F) rt := hD.path.lift.gh.hom
  have h'L : ∀ i, h' i ∈ Gal D.L := fun i => by rw [hD.hL]; exact (GlobalSetupCyclotomicLemmas.mem_gal_of_mem_cyclotomicTowerGroup (hh' i).1).1
  have h'F : ∀ i, h' i ∈ Gal D.F := fun i => hD.LF _ (h'L i)
  have hF : ∀ i, h i ∈ Gal D.F := fun i => by
    have e : h i = h' i * ((h i)⁻¹ * h' i)⁻¹ := by group
    rw [e]; exact mul_mem (h'F i) (inv_mem (hD.MF _ (hh' i).2))
  have hrt : ∀ i, rt (h' i) = rt (h i) := fun i => by
    have e : h' i = h i * ((h i)⁻¹ * h' i) := by group
    rw [e]; exact GlobalSetupCyclotomicLemmas.hom_eq hhom (hF i) (hD.MF _ (hh' i).2) (hD.rtM _ (hh' i).2)
  have heW : ∀ i (b : Fin 1), eW D.pol (fun _ : Fin 1 => 1) rt (h' i) b =
      eW D.pol (fun _ : Fin 1 => 1) rt (h i) b := fun i b => by unfold eW; rw [hrt]
  obtain ⟨q, ι, Q, hQ⟩ := hTW l N₀ D.F D.L Λ.R (Omg m D.pol) (adW D.pol rt) ε D.T D.c u 1 h'
    (fun i b => eW D.pol (fun _ : Fin 1 => 1) rt (h' i) b) β σ₀ M K hD.gset hD.ok.cm hD.fdM hD.galM hD.LM
    (fun g hg => GlobalSetupCyclotomicLemmas.adjointMatrix_eq_one_of_eq_one _ _ _ (hD.rtM g hg) (hD.rtM _ (inv_mem hg))) hK
    (by rw [hD.hL]; exact hcomm) (fun i => ⟨h'L i, (GlobalSetupCyclotomicLemmas.mem_gal_of_mem_cyclotomicTowerGroup (hh' i).1).2⟩)
    (fun w => by simp only [heW]; exact hD.span w) hD.sig hD.comm hD.adS hD.epS
  have hφ : ∀ n i, (Q n).φ i ∈ Gal D.F ∧ (h' (ι i))⁻¹ * (Q n).φ i ∈ Gal M := fun n i => by
    have hm := (Subgroup.mem_inf.1 ((hQ n).2.1 i).2).1
    have e : (Q n).φ i = h' (ι i) * ((h' (ι i))⁻¹ * (Q n).φ i) := by group
    exact ⟨by rw [e]; exact mul_mem (h'F _) (hD.MF _ hm), hm⟩
  refine ⟨q, ι, Q, fun n => ⟨GlobalSetupCyclotomicLemmas.taylorWiles_mono_level _ l N₀ n _ _ _ (hQ n).1, fun i => ⟨?_, ?_, ?_⟩⟩, ?_⟩
  · rw [← hD.hL]; exact ((hQ n).2.1 i).1
  · exact (Subgroup.mem_inf.1 ((hQ n).2.1 i).2).2
  · have hm : ((h (ι i))⁻¹ * h' (ι i)) * ((h' (ι i))⁻¹ * (Q n).φ i) ∈ Gal M :=
      mul_mem (hh' (ι i)).2 (hφ n i).2
    have := hD.disc (ι i) _ hm
    rwa [show h (ι i) * ((h (ι i))⁻¹ * h' (ι i) * ((h' (ι i))⁻¹ * (Q n).φ i)) = (Q n).φ i by group] at this
  · intro U Dn B₀ η X z₀ D₀ hA
    have hQ' : ∀ n, (Q n).Ok l (N₀ + n) D.F D.L D.T ∧ DualKill D.F (adW D.pol rt) ε D.T (Q n)
        (fun i => eW D.pol (fun _ : Fin 1 => 1) rt ((Q n).φ i)) ((2 * β) ^ 3) := fun n => by
      refine ⟨(hQ n).1, ?_⟩
      have e : (fun i => eW D.pol (fun _ : Fin 1 => 1) rt ((Q n).φ i)) =
          fun i => (fun i b => eW D.pol (fun _ : Fin 1 => 1) rt (h' i) b) (ι i) := by
        funext i b
        have : rt ((Q n).φ i) = rt (h' (ι i)) := by
          have e2 : (Q n).φ i = h' (ι i) * ((h' (ι i))⁻¹ * (Q n).φ i) := by group
          rw [e2]; exact GlobalSetupCyclotomicLemmas.hom_eq hhom (h'F _) (hD.MF _ (hφ n i).2) (hD.rtM _ (hφ n i).2)
        simp only [eW, this]
      rw [e]; exact (hQ n).2.2
    have hG := fun (σ : PS E (q * 1) →ₐ[OE E] B₀.R) (x : (ℕ → G) → OE E) =>
      hGP l E m D ϖ b c N N₀ (D.dim dp) q 1 D₀ r A Λ t j a₀ a₁ rt ε (fun _ => 1) Q x₀ y₀ y₁ U Dn B₀ η X z₀
        ((2 * β) ^ 3) x σ hD.ok hD.unif hD.isd hD.bc hD.cN hD.bN hD.path hD.char hD.cyc hQ' hD.dvd hD.pts
        hD.tan hD.chain hA
    have : NumberField D.F := @NumberField.mk _ _ inferInstance hD.gset.tr.1
    have h1 : Nat.card D.T = Nat.card D.PlacesAboveResidueChar₂ + Nat.card {P : D.T // (l : Zb) ∉ P.1} := by
      rw [← Nat.card_sum]; exact Nat.card_congr (Equiv.sumCompl (fun P : D.T => (l : Zb) ∈ P.1)).symm
    have hP : Nat.card (FramedPlace D.F D.T) =
        Nat.card D.PlacesAboveResidueChar₂ + Nat.card {P : D.T // (l : Zb) ∉ P.1} + Module.finrank ℚ D.F := by
      show Nat.card (D.T ⊕ InfinitePlace D.F) = _
      rw [Nat.card_sum, h1, hD.card_infinitePlace₂]
    have hdim : D.dim dp = dp + Nat.card (Omg m D.pol) * Nat.card {P : D.T // (l : Zb) ∉ P.1} +
      omR m D.pol * Module.finrank ℚ D.F := rfl
    rw [← hD.polarization_condition, ← hD.hF]
    refine ⟨?_, fun hle σ x hσ hx => (hG σ x).2 ?_ hσ hx⟩
    · have := (hG (GlobalSetupCyclotomicLemmas.ccA E _ B₀.R) (fun _ => 0)).1
      rw [hP, hdim, hD.tangentBound_eq] at this
      simp only [mul_add, mul_one] at this
      omega
    · rw [hP, hdim, hD.tangentBound_eq]
      simp only [mul_add, mul_one]
      omega
end GlobalSetupConclusion
end FramedDeformation
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation NumberField

noncomputable section
namespace FramedDeformation
namespace PlacesAwayLemmas

theorem two_pow {l : ℕ} [Fact l.Prime] {x : Ql l} (hx : ‖x‖ < 1) : ∃ s : ℕ, ‖x‖ ^ s ≤ ‖(2 : Ql l)‖ := by
  have h2 : (0 : ℝ) < ‖(2 : Ql l)‖ := norm_pos_iff.2 two_ne_zero
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h2 hx
  exact ⟨n, hn.le⟩

theorem norm_l_lt (l : ℕ) [Fact l.Prime] : ‖(l : Ql l)‖ < 1 := by
  have e : ((l : ℚ_[l]) : PadicAlgCl l) = (l : Ql l) := by
    rw [map_natCast]
  rw [← e, PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one

theorem l_pow {l : ℕ} [Fact l.Prime] {x : Ql l} (hx : x ≠ 0) (K : ℕ) :
    ∃ c : ℕ, ‖(l : Ql l)‖ ^ c ≤ ‖x‖ ^ K := by
  have h : (0 : ℝ) < ‖x‖ ^ K := pow_pos (norm_pos_iff.2 hx) _
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h (norm_l_lt l)
  exact ⟨n, hn.le⟩

theorem cm_normal {F L : Fld} (h : CM F L) : ∀ g ∈ Gal F, ∀ k ∈ Gal L, g * k * g⁻¹ ∈ Gal L := by
  intro g hg k hk
  by_cases hgL : g ∈ Gal L
  · exact mul_mem (mul_mem hgL hk) (inv_mem hgL)
  · have h1 : g * k ∉ Gal L := fun e => hgL (by simpa using mul_mem e (inv_mem hk))
    have h2 : g⁻¹ ∉ Gal L := fun e => hgL (by simpa using inv_mem e)
    exact h.two _ (mul_mem hg (Gal_anti h.le hk)) _ (inv_mem hg) h1 h2

theorem disj_mono {k N X Y : Fld} (h : LinearlyDisjointFromGalois k N X) (hXY : Gal X ≤ Gal Y) : LinearlyDisjointFromGalois k N Y := fun g hg => by
  obtain ⟨h', h1, h2⟩ := h g hg
  exact ⟨h', h1, hXY h2⟩

theorem disj_trans {k N N' X Y : Fld} (h : LinearlyDisjointFromGalois k N Y) (h' : LinearlyDisjointFromGalois N N' X) (hXY : Gal X ≤ Gal Y) :
    LinearlyDisjointFromGalois k N' Y := fun g hg => by
  obtain ⟨a, ha, ea⟩ := h g hg
  obtain ⟨b, hb, eb⟩ := h' a ha
  refine ⟨b, hb, ?_⟩
  have : b⁻¹ * g = (b⁻¹ * a) * (a⁻¹ * g) := by group
  rw [this]
  exact mul_mem (hXY eb) ea

theorem galOver_sup {k k' M Y : Fld} (hM : GalOver k M) (hY : GalOver k' Y) (hk : Gal k ≤ Gal k') :
    GalOver k (M ⊔ Y) := by
  refine ⟨hM.1.trans le_sup_left, fun g hg x hx => ?_⟩
  rw [Gal_sup] at hx ⊢
  exact ⟨hM.2 g hg x hx.1, hY.2 g (hk hg) x hx.2⟩

theorem ex_over {l : ℕ} (lp : l.Prime) : ∃ P : Ideal Zb, P.IsMaximal ∧ (l : Zb) ∈ P := by
  have pr : (Ideal.span {(l : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast lp.ne_zero)).2 (Nat.prime_iff_prime_int.1 lp)
  obtain ⟨Q, -, qp, qc⟩ := CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral (Ideal.span {(l : ℤ)}) (⊥ : Ideal Zb) (by
    intro x hx
    have : (x : Zb) = 0 := by simpa using hx
    have x0 : x = 0 := by exact_mod_cast this
    simp [x0])
  have lQ : (l : Zb) ∈ Q := by
    have : (l : ℤ) ∈ Q.comap (algebraMap ℤ Zb) := qc ▸ Ideal.subset_span rfl
    simpa using this
  have mx : (Ideal.span {(l : ℤ)}).IsMaximal := pr.isMaximal (by
    simpa using (by exact_mod_cast lp.ne_zero : (l : ℤ) ≠ 0))
  exact ⟨Q, CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap Q (qc ▸ mx), lQ⟩

theorem off_smul {B : Finset ℕ} {P : Ideal Zb} (h : Off B P) (g : G) : Off B (g • P) := fun p hp pp m =>
  h p hp pp (by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem] at m
    have e : g⁻¹ • (p : Zb) = p := Subtype.ext (by
      show (g⁻¹ : G) ((p : Zb) : Qb) = ((p : Zb) : Qb)
      simp)
    rwa [e] at m)

theorem card_infinitePlace_eq_finrank {F : Fld} (h : TR F) : Nat.card (InfinitePlace F) = Module.finrank ℚ F := by
  have : NumberField F := { to_finiteDimensional := h.1 }
  have : IsTotallyReal F := h.2
  rw [Nat.card_eq_fintype_card, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyReal.nrComplexPlaces_eq_zero, add_zero, IsTotallyReal.finrank]

end PlacesAwayLemmas
end FramedDeformation
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation NumberField

noncomputable section
namespace FramedDeformation
namespace FieldAndPlacesExistence

theorem not_off_union {B B' : Finset ℕ} {P : Ideal Zb} (h : ¬ Off B P) : ¬ Off (B ∪ B') P :=
  fun h' => h fun p hp => h' p (Finset.mem_union_left _ hp)

theorem not_off_union' {B B' : Finset ℕ} {P : Ideal Zb} (h : ¬ Off B' P) : ¬ Off (B ∪ B') P :=
  fun h' => h fun p hp => h' p (Finset.mem_union_right _ hp)

theorem exL (hT : LinearPaths.Tower) {L L1 M Y N : Fld} (B : Finset ℕ) (hL : Fd L) (h1 : FieldTower₃ L L1) (hF1 : Fd L1)
    (hd : LinearlyDisjointFromGalois (kp L) (kp L1) Y) (fM : FiniteDimensional ℚ M) (gM : GalOver (kp L1) M)
    (fY : FiniteDimensional ℚ Y) (gY : GalOver (kp L) Y) (fN : FiniteDimensional ℚ N) :
    ∃ L' : Fld, FieldTower₃ L L' ∧ Fd L' ∧ L1 ≤ L' ∧ LinearlyDisjointFromGalois (kp L) (kp L') Y ∧ LinearlyDisjointFromGalois (kp L1) (kp L') M ∧
      Gal (kp L') ≤ Gal (kp L1) ∧
      (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → AutomorphyLiftingStatement.loc (kp L') P ≤ Gal L' ⊓ Gal N ⊓ Gal M) ∧
      (∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ g ∈ Ine P ⊓ Gal (kp L'), g ∈ Gal M ⊓ Gal L') := by
  obtain ⟨B', hB'⟩ := hT.2.1 M fM
  have hk : Gal (kp L1) ≤ Gal (kp L) := Gal_anti (hT.2.2.2.1 L L1 hL hF1 (hT.2.2.1 L L1 h1)).1
  obtain ⟨L', t, fd', dj, hloc⟩ := hT.1 L1 (M ⊔ Y) (N ⊔ M) (B ∪ B') hF1 inferInstance
    (PlacesAwayLemmas.galOver_sup gM gY hk) inferInstance
  have LL' : L1 ≤ L' := hT.2.2.1 _ _ t
  have k1 : kp L1 ≤ kp L' := (hT.2.2.2.1 L1 L' hF1 fd' LL').1
  have hloc' : ∀ P : Ideal Zb, P.IsMaximal → ¬ Off (B ∪ B') P →
      AutomorphyLiftingStatement.loc (kp L') P ≤ Gal L' ⊓ Gal N ⊓ Gal M := fun P hP hO g hg => by
    have := hloc P hP hO hg
    rw [Subgroup.mem_inf, Gal_sup, Subgroup.mem_inf] at this
    exact ⟨⟨this.1, this.2.1⟩, this.2.2⟩
  refine ⟨L', Relation.ReflTransGen.trans h1 t, fd', LL', PlacesAwayLemmas.disj_trans hd dj (by rw [Gal_sup]; exact inf_le_right),
    PlacesAwayLemmas.disj_mono dj (by rw [Gal_sup]; exact inf_le_left), Gal_anti k1,
    fun P hP hO => hloc' P hP (not_off_union hO), fun P hP hO g hg => ?_⟩
  have hL' : g ∈ Gal L' := fd'.1.unr P hP hg
  by_cases h' : Off B' P
  · exact ⟨hB' P hP h' hg.1, hL'⟩
  · have hD : g ∈ AutomorphyLiftingStatement.loc (kp L') P := ⟨Ideal.inertia_le_stabilizer P hg.1, hg.2⟩
    exact ⟨(hloc' P hP (not_off_union' h') hD).2, hL'⟩

theorem exT (hF : PolarisedDeformation.K.Fl) (F : Fld) (fF : FiniteDimensional ℚ F) (B : Finset ℕ) {l : ℕ} (lp : l.Prime)
    (hl : l ∈ B) : ∃ T : Finset (Ideal Zb), GreenbergWilesCohomology.Reps F T ∧ T.Nonempty ∧ (∀ P ∈ T, P.IsMaximal ∧ ¬ Off B P) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (GreenbergWilesCohomology.Out F T P ↔ Off B P) := by
  let D : Set (Ideal Zb) := {P | P.IsMaximal ∧ ¬ Off B P}
  have r0 : GreenbergWilesCohomology.Reps F ∅ := ⟨by simp, by simp⟩
  obtain ⟨T, -, hR, hTD, hout⟩ := hF.2.2.1 D F B ∅ fF (fun P hP => hP) r0 (by simp)
  have iff : ∀ P : Ideal Zb, P.IsMaximal → (GreenbergWilesCohomology.Out F T P ↔ Off B P) := by
    intro P hP
    constructor
    · intro ho
      by_contra hn
      exact hout P ⟨hP, hn⟩ ho
    · intro ho P' hP' hs
      obtain ⟨g, -, e⟩ := hs
      apply (hTD P' hP').2
      have := PlacesAwayLemmas.off_smul ho g⁻¹
      rwa [e, inv_smul_smul] at this
  refine ⟨T, hR, ?_, hTD, iff⟩
  obtain ⟨P₀, hP₀, hl₀⟩ := PlacesAwayLemmas.ex_over lp
  have hn : ¬ Off B P₀ := fun h => h l hl lp hl₀
  have : ¬ GreenbergWilesCohomology.Out F T P₀ := hout P₀ ⟨hP₀, hn⟩
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  exact this (by rw [hne]; intro P' hP'; simp at hP')

end FieldAndPlacesExistence
end FramedDeformation
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation NumberField

noncomputable section
namespace FramedDeformation
namespace PathCompositumRestriction

theorem path_sup {l : ℕ} [Fact l.Prime] {m : ℕ} {pol : Prop} {L'' M : Fld} {a : G → Ql l}
    {R R' : G → BlockMatrix₃ m (Ql l)} {x : Ql l} {a₀ N N₀ : ℕ} {E₁ : Cf l} {u : ℕ} {h : Fin u → G} {σ₀ : G}
    (K : Fld) (hp : GtSt.DeformationPathOverField pol L'' M a R R' x a₀ N N₀ E₁ h σ₀) :
    GtSt.DeformationPathOverField pol L'' (M ⊔ K) a R R' x a₀ N N₀ E₁ h σ₀ := by
  intro E hE fE x' ϖ N' a' r r' e1 e2 e3 e4 e5
  obtain ⟨A, Λ, t, j, b₀, b₁, rt, ε, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12⟩ :=
    hp E hE fE x' ϖ N' a' r r' e1 e2 e3 e4 e5
  refine ⟨A, Λ, t, j, b₀, b₁, rt, ε, i1, i2, i3, i4, i5, i6, fun g hg hM => i7 g hg ?_, i8, i9, i10, i11, i12⟩
  rw [Gal_sup] at hM
  exact hM.1

end PathCompositumRestriction

theorem GtSt.auxiliaryFieldChoice_of_tower (hP : T.PathEx) (hO : T.OffFam) (hT : LinearPaths.Tower) (hF : PolarisedDeformation.K.Fl) : GtSt.AuxiliaryFieldChoice₂ := by
  intro l _ m pol L B a R R' C tp Y Z hPa hOP hA fY gY fZ
  obtain ⟨x, a₀, xne, xlt, near, hrest⟩ := hP l m pol L B a R R' hPa
  obtain ⟨s, hs⟩ := PlacesAwayLemmas.two_pow xlt
  obtain ⟨c₁, hc⟩ := PlacesAwayLemmas.l_pow xne (3 * (24 * s + 18 * a₀) + 4)
  obtain ⟨Np, fNp, hNp⟩ := (GtSt.atP_iff_forall_exists_localPropertyAtExponent pol L a R R' C tp).1 hA c₁
  obtain ⟨No, Eo, fNo, fEo, hNo⟩ := hO l m pol L B a R R' x c₁ hPa hOP xne xlt near
  obtain ⟨L1, M, N₀, E₁, t1, fd1, dj1, fM, gM, -, fE1, xE1, small, hlast⟩ :=
    hrest (6 * (24 * s + 18 * a₀) + 7) Y fY gY
  have fN : FiniteDimensional ℚ ((Z ⊔ Np ⊔ No : Fld)) := inferInstance
  obtain ⟨L', tw, fd', LL', djY, djM, kk, hloc, hine⟩ := FieldAndPlacesExistence.exL hT B hPa.fd t1 fd1 dj1 fM gM fY gY fN
  obtain ⟨u, h, σ₀, upos, hinf, sig, comm, disc, spR, spR', path⟩ := hlast L' LL' fd' djM
  obtain ⟨T, reps, ne, hTm, out⟩ := FieldAndPlacesExistence.exT hF (kp L') fd'.1.tr.1 B (Fact.out) hPa.ell
  have hcx : ∀ v : InfinitePlace (kp L'), ∃ c : Gal (kp L'), WeilDeligneTheory.IsConjAt (kp L') v c := fun v =>
    ⟨⟨_, AutomorphicRepresentationsGL.conjAt_mem (fd'.1.tr.2.isReal v) (AutomorphicRepresentationsGL.exists_conjAt _ v).choose_spec⟩,
      (AutomorphicRepresentationsGL.exists_conjAt _ v).choose_spec⟩
  choose cc hcc using hcx
  have fL' : FiniteDimensional ℚ L' := fd'.1.fd
  refine ⟨L', M ⊔ L', u, h, ‖x‖ ^ a₀, x, a₀, s, c₁, N₀, E₁, σ₀, Np, No, Eo, T, cc, ?_⟩
  exact
  { twr := tw
    fd := fd'
    disj := djY
    locZ := fun P hP hO g hg => by
      have := hloc P hP hO hg
      simp only [Subgroup.mem_inf, Gal_sup] at this ⊢
      exact ⟨⟨⟨this.1.1, this.1.2.1.1⟩, this.1.2.1.2⟩, this.1.2.2⟩
    fdM := inferInstance
    locM := fun P hP hO g hg => by
      rw [Gal_sup]
      exact ⟨(hloc P hP hO hg).2, (hloc P hP hO hg).1.1⟩
    inertiaMem := fun P hP hO g hg => by
      rw [Gal_sup]
      exact hine P hP hO g hg
    hinf := hinf
    upos := upos
    del := rfl
    spanR := spR
    spanR' := spR'
    xne := xne
    xlt := xlt
    near := near
    two := hs
    cl := hc
    galM := ⟨fd'.1.le.trans le_sup_right, fun g hg k hk => by
      rw [Gal_sup] at hk ⊢
      exact ⟨gM.2 g (kk hg) k hk.1, PlacesAwayLemmas.cm_normal fd'.1 g hg k hk.2⟩⟩
    LM := le_sup_right
    fdE := fE1
    xE := xE1
    small := fun g hg => small g (by rw [Gal_sup] at hg; exact hg.1)
    sig := sig
    comm := fun g hg => by
      have hc : σ₀ * g * σ₀⁻¹ * g⁻¹ ∈ Gal L' := mul_mem (mul_mem (mul_mem sig hg) (inv_mem sig)) (inv_mem hg)
      rw [Gal_sup]
      exact Subgroup.mem_inf.2 ⟨comm g hg, hc⟩
    disc := fun i g hg => disc i g (by rw [Gal_sup] at hg; exact hg.1)
    path := PathCompositumRestriction.path_sup L' path
    finiteDimensionalRat := fNp
    atp := hNp
    fdNo := fNo
    finiteDimensionalPadic := fEo
    off := hNo
    reps := reps
    ne := ne
    max := fun P hP => (hTm P hP).1
    out := out
    split := fun P hP => (hloc P (hTm P hP).1 (hTm P hP).2).trans (inf_le_left.trans inf_le_left)
    conj := hcc
    tr := fd'.1.tr
    cm := fd'.1
    card_infinitePlace₂ := PlacesAwayLemmas.card_infinitePlace_eq_finrank fd'.1.tr }

end FramedDeformation

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace CoeffFieldChoiceStatements
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

def MOk (B : Finset ℕ) (L' M : Fld) : Prop :=
  (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → AutomorphyLiftingStatement.loc (kp L') P ≤ Gal M) ∧
  ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ g ∈ Ine P ⊓ Gal (kp L'), g ∈ Gal M

def AtE (pol : Prop) (L' : Fld) (a : G → Ql l) (R R' : G → BlockMatrix₃ m (Ql l)) (C : BlockLocalCondition l m) (tp : Fld → ℕ)
    (c : ℕ) (N : Fld) (E : Cf l) : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : ι → Ideal Zb) (a₀ : G → OE E) (r r' : G → BlockMatrix₃ m (OE E)) (Rp : CompleteNoetherianLocalAlgebra E)
      (ρ : ι → G → BlockMatrix₃ m Rp.R) (y₀ y₁ : OPt Rp),
      (∀ i, (P i).IsMaximal ∧ (l : Zb) ∈ P i ∧ AutomorphyLiftingStatement.loc (kp L') (P i) ≤ Gal L' ⊓ Gal N) →
      (∀ i j, Same (kp L') (P i) (P j) → i = j) →
      (∀ P' : Ideal Zb, P'.IsMaximal → (l : Zb) ∈ P' → ∃ i, Same (kp L') (P i) P') →
      (∀ g ∈ Gal (kp L'), (a₀ g : Ql l) = a g) → AgreesOn₂ (Gal (kp L')) r R → AgreesOn₂ (Gal (kp L')) r' R' →
      IsLoc pol L' a₀ r' (fun i => AutomorphyLiftingStatement.loc L' (P i)) Rp ρ →
      (∀ i, ∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), (ρ i g).map y₀ = r' g ∧ (ρ i g).map y₁ = r g) →
      ∃ J : Ideal Rp.R, (∀ y : Pt Rp, y ∈ V Rp J ↔ ∀ i, C L' (P i) fun g => (ρ i g).map y) ∧
        TanLe J (Nat.card (Omg m pol) * Fintype.card ι + tp L') y₀ ∧
        ∃ (B : CompleteNoetherianLocalAlgebra E) (φ : Rp.R →ₐ[OE E] B.R) (b b' : OPt B), IsDomain B.R ∧ J ≤ RingHom.ker φ ∧
          (∀ i, ∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), ∀ s t, ((ρ i g).map φ - 1) s t ∈ Ideal.span {(l : B.R) ^ c}) ∧
          b.comp φ = y₀ ∧ b'.comp φ = y₁

theorem exists_coeffField_forall_ge {pol : Prop} {L : Fld} {a : G → Ql l} {R R' : G → BlockMatrix₃ m (Ql l)} {C : BlockLocalCondition l m}
    {tp : Fld → ℕ} {c : ℕ} {N L' : Fld} (h : GtSt.LocalPropertyAtExponent pol L a R R' C tp c N) (h1 : FieldTower₃ L L') (h2 : Fd L') :
    ∃ E₁ : Cf l, FiniteDimensional ℚ_[l] E₁ ∧ ∀ E : Cf l, E₁ ≤ E → FiniteDimensional ℚ_[l] E →
      AtE pol L' a R R' C tp c N E :=
  h L' h1 h2

def CoefficientFieldChoice : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (pol : Prop) (L : Fld) (B : Finset ℕ) (a : G → Ql l)
  (R R' : G → BlockMatrix₃ m (Ql l)) (L' : Fld) (u : ℕ) (h : Fin u → G) (x : Ql l) (E₁ : Cf l),
  Pair pol L B a R R' → FieldTower₃ L L' → (∀ i, h i ∈ CyclotomicTowerGroup l L') → FiniteDimensional ℚ_[l] E₁ → x ∈ E₁ → x ≠ 0 →
  ‖x‖ < 1 → (∀ i, (R' (h i)).toBlocks₁₁.charpoly.discr ≠ 0) →
  ∃ (E : Cf l) (ϖ x' : OE E) (e : ℕ) (a' : G → OE E) (r r' : G → BlockMatrix₃ m (OE E)),
    E₁ ≤ E ∧ FiniteDimensional ℚ_[l] E ∧ Unif ϖ ∧ 0 < e ∧ (x' : Ql l) = x ∧ Associated x' (ϖ ^ e) ∧
    (∀ g ∈ Gal (kp L'), (a' g : Ql l) = a g) ∧ AgreesOn₂ (Gal (kp L')) r R ∧ AgreesOn₂ (Gal (kp L')) r' R' ∧
    ∀ i, ∃ t : Fin m → OE E, Function.Injective t ∧
      (r' (h i)).toBlocks₁₁.charpoly = ∏ k, (Polynomial.X - Polynomial.C (t k))

def GlobalRingsAndPointsExist : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (pol : Prop) (L : Fld) (B : Finset ℕ) (a : G → Ql l)
  (R R' : G → BlockMatrix₃ m (Ql l)) (C : BlockLocalCondition l m) (tp : Fld → ℕ) (Y Z L' M : Fld) (u : ℕ) (h : Fin u → G) (δ : ℝ)
  (x : Ql l) (a₀ s c₁ N₀ : ℕ) (E₀ : Cf l) (σ₀ : G) (Np No : Fld) (Eo : Cf l) (T : Finset (Ideal Zb))
  (cc : InfinitePlace (kp L') → Gal (kp L')) (E : Cf l) (a' : G → OE E) (r r' : G → BlockMatrix₃ m (OE E)),
  FramedDeformation.T.LocEx → GtSt.GoodDecompositionGroups → Pair pol L B a R R' → C.Inv pol →
  GtSt.IsAdmissibleFieldChoice pol L B a R R' C tp Y Z L' M h δ x a₀ s c₁ N₀ E₀ σ₀ Np No Eo T cc → MOk B L' M → 0 < u →
  FiniteDimensional ℚ_[l] E → (∀ g ∈ Gal (kp L'), (a' g : Ql l) = a g) → AgreesOn₂ (Gal (kp L')) r R →
  AgreesOn₂ (Gal (kp L')) r' R' →
  (∀ i, ∃ t : Fin m → OE E, Function.Injective t ∧
      (r' (h i)).toBlocks₁₁.charpoly = ∏ k, (Polynomial.X - Polynomial.C (t k))) →
  AtE pol L' a R R' C tp c₁ Np E →
  ∃ (D : GlobalLiftingData l E m) (y₀ y₁ : OPt D.R₀) (Rp : CompleteNoetherianLocalAlgebra E) (ρp : D.PlacesAboveResidueChar₂ → G → BlockMatrix₃ m Rp.R)
    (f : Rp.R →ₐ[OE E] D.R₀.R) (Jp : Ideal Rp.R),
    D.pol = pol ∧ D.F = kp L' ∧ D.L = L' ∧ D.T = T ∧ D.a = a' ∧ D.R' = r' ∧ D.Ok ∧
    IsIntegralLift D.pol D.L D.a D.R' (Gal D.F) r ∧ UnrO D.F D.T (Fin.elim0 : Fin 0 → Ideal Zb) r ∧
    (∀ P : Ideal Zb, P.IsMaximal → (GreenbergWilesCohomology.Out D.F D.T P ↔ Off B P)) ∧
    (∀ y : Pt D.R₀, y ∈ V D.R₀ D.J ↔
      ∀ P : D.T, (l : Zb) ∈ P.1 → C L' P.1 fun g => (D.ρ (Sum.inl P) g).map y) ∧
    (∀ v, ∀ g ∈ dgp D.F D.T D.c v, (D.ρ v g).map y₀ = D.R' g ∧ (D.ρ v g).map y₁ = r g) ∧
    D.AtL Rp ρp f ∧ D.J = Jp.map f ∧
    TanLe Jp (Nat.card (Omg m D.pol) * Nat.card D.PlacesAboveResidueChar₂ + tp L') (y₀.comp f) ∧
    ∃ (B' : CompleteNoetherianLocalAlgebra E) (φ : Rp.R →ₐ[OE E] B'.R) (b b' : OPt B'), IsDomain B'.R ∧ Jp ≤ RingHom.ker φ ∧
      (∀ P : D.PlacesAboveResidueChar₂, ∀ g ∈ AutomorphyLiftingStatement.loc D.L P.1.1, ∀ s t, ((ρp P g).map φ - 1) s t ∈ Ideal.span {(l : B'.R) ^ c₁}) ∧
      b.comp φ = y₀.comp f ∧ b'.comp φ = y₁.comp f

def PathDataStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (E : Cf l) (D : GlobalLiftingData l E m) (B : Finset ℕ) (M : Fld)
  (r : G → BlockMatrix₃ m (OE E)) (ϖ : OE E) (N N₀ : ℕ) (A Λ : CompleteNoetherianLocalAlgebra E) (j : Λ.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R)
  (a₀ a₁ : OPt A) (rt : G → BlockMatrix₃ m Λ.R) (ε : G → Λ.R) (y₀ y₁ : OPt D.R₀),
  D.Ok → TR D.F → l ∈ B → (∀ P : Ideal Zb, P.IsMaximal → (GreenbergWilesCohomology.Out D.F D.T P ↔ Off B P)) →
  (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → AutomorphyLiftingStatement.loc D.F P ≤ Gal M) →
  (∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ g ∈ Ine P ⊓ Gal D.F, g ∈ Gal M) →
  Finite Λ.R → (l : Λ.R) ^ N₀ = 0 → IsContinuousLift D.pol D.L D.a D.R' (Gal D.F) Λ rt →
  (∀ g ∈ Gal D.F, g ∈ Gal M → rt g = 1) →
  (∀ g ∈ Gal D.F, ∀ i i' (s : A.R), Ideal.Quotient.mk _ s = j (rt g i i') →
    D.R' g i i' - a₀ s ∈ spanAlgebraMapPow ϖ N (OE E) ∧ r g i i' - a₁ s ∈ spanAlgebraMapPow ϖ N (OE E)) →
  IsIntegralLift D.pol D.L D.a D.R' (Gal D.F) r → UnrO D.F D.T (Fin.elim0 : Fin 0 → Ideal Zb) r →
  (∀ g ∈ Gal D.F, ∀ n : ℕ, (∀ ζ : Qb, ζ ^ l ^ N₀ = 1 → g ζ = ζ ^ n) → ε g = n) →
  (∀ v, ∀ g ∈ dgp D.F D.T D.c v, (D.ρ v g).map y₀ = D.R' g ∧ (D.ρ v g).map y₁ = r g) →
  ∃ x₀ : D.R₀.R →ₐ[OE E] Λ.R, FiniteRingPathData D ϖ N r A Λ j a₀ a₁ rt ∧
    (∀ P : D.T, ∀ g ∈ AutomorphyLiftingStatement.loc D.F P.1, rt g = 1) ∧
    (∀ v, ∀ g ∈ dgp D.F D.T D.c v, (D.ρ v g).map x₀ = rt g ∧ (D.ρ v g).map y₀ = D.R' g ∧
      (D.ρ v g).map y₁ = r g) ∧
    IsUnramifiedTorsionGaloisModule l N₀ D.F (adW D.pol rt) ε D.T D.c

def FamiliesAwayFromL : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (pol : Prop) (L : Fld) (B : Finset ℕ) (a : G → Ql l)
  (R R' : G → BlockMatrix₃ m (Ql l)) (x : Ql l) (c₁ : ℕ) (No : Fld) (Eo E : Cf l) (D : GlobalLiftingData l E m) (ϖ x' : OE E)
  (c : ℕ) (A : CompleteNoetherianLocalAlgebra E) (t : A.R) (a₀ a₁ : OPt A) (r : G → BlockMatrix₃ m (OE E)),
  GtSt.OffC pol L B a R R' x c₁ No Eo → Eo ≤ E → FiniteDimensional ℚ_[l] E → D.Ok → D.pol = pol →
  FieldTower₃ L D.L → Fd D.L → D.F = kp D.L → (∀ P : Ideal Zb, P.IsMaximal → (GreenbergWilesCohomology.Out D.F D.T P ↔ Off B P)) →
  (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → AutomorphyLiftingStatement.loc D.F P ≤ Gal D.L ⊓ Gal No) → (x' : Ql l) = x →
  (∀ g ∈ Gal D.F, (D.a g : Ql l) = a g) → AgreesOn₂ (Gal D.F) r R → AgreesOn₂ (Gal D.F) D.R' R' → IsDisc A t →
  a₀ t = x' → a₁ t = 0 → ‖(l : Ql l)‖ ^ c₁ ≤ ‖((ϖ ^ c * x' : OE E) : Ql l)‖ →
  ∀ P : D.T, (l : Zb) ∉ P.1 → BothBlocksGeneric D.pol (AutomorphyLiftingStatement.loc D.F P.1) D.R' ∧
    ∃ σ : G → BlockMatrix₃ m A.R, IsContinuousLift D.pol D.L D.a D.R' (AutomorphyLiftingStatement.loc D.F P.1) A σ ∧
      OneMod (AutomorphyLiftingStatement.loc D.F P.1) (Ideal.span {algebraMap _ A.R (ϖ ^ c * x')}) σ ∧
      (∀ g ∈ AutomorphyLiftingStatement.loc D.F P.1, (σ g).map a₁ = D.R' g) ∧
      BothBlocksGeneric D.pol (AutomorphyLiftingStatement.loc D.F P.1) (fun g => (σ g).map a₀) ∧ ∀ g ∈ Ine P.1 ⊓ Gal D.F, (σ g).map a₀ = r g

def PrimePowMemUniformiserPow : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ϖ : OE E) (c c₁ : ℕ) (B : CompleteNoetherianLocalAlgebra E),
  Unif ϖ → ‖(l : Ql l)‖ ^ c₁ ≤ ‖(ϖ : Ql l)‖ ^ c → Ideal.span {(l : B.R) ^ c₁} ≤ spanAlgebraMapPow ϖ c B.R

def UniformiserPowDivisibility : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ϖ x' : OE E) (e s a₀ : ℕ) (Λ : CompleteNoetherianLocalAlgebra E),
  Associated x' (ϖ ^ e) → ‖(x' : Ql l)‖ ^ s ≤ ‖(2 : Ql l)‖ →
  (2 * (2 * algebraMap _ Λ.R x' ^ a₀) ^ 3) ^ 6 ∣ algebraMap _ Λ.R ϖ ^ (e * (24 * s + 18 * a₀))

def NormOfAssociatedUniformiserPow : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ϖ x' : OE E) (e : ℕ),
  Associated x' (ϖ ^ e) → ‖(x' : Ql l)‖ = ‖(ϖ : Ql l)‖ ^ e

theorem asm (hEX : CoefficientFieldChoice) (hGX : GlobalRingsAndPointsExist) (hPX : PathDataStatement) (hOX : FamiliesAwayFromL) (hLX : PrimePowMemUniformiserPow) (hAX : UniformiserPowDivisibility) (hNX : NormOfAssociatedUniformiserPow)
    (hC : FramedDeformation.T.ChainEx) (hLo : FramedDeformation.T.LocEx) (hGd : GtSt.GoodDecompositionGroups)
    {pol : Prop} {L : Fld} {B : Finset ℕ} {a : G → Ql l} {R R' : G → BlockMatrix₃ m (Ql l)} {C : BlockLocalCondition l m}
    {tp : Fld → ℕ} {Y Z L' M : Fld} {u : ℕ} {h : Fin u → G} {δ : ℝ} {x : Ql l} {a₀ s c₁ N₀ : ℕ}
    {E₀ : Cf l} {σ₀ : G} {Np No : Fld} {Eo : Cf l} {T : Finset (Ideal Zb)}
    {cc : InfinitePlace (kp L') → Gal (kp L')} (hP : Pair pol L B a R R') (hI : C.Inv pol)
    (hF : GtSt.IsAdmissibleFieldChoice pol L B a R R' C tp Y Z L' M h δ x a₀ s c₁ N₀ E₀ σ₀ Np No Eo T cc) (hM : MOk B L' M)
    (hu : 0 < u) (E₁ : Cf l) (hE₁ : FiniteDimensional ℚ_[l] E₁) :
    ∃ (E : Cf l) (D : GlobalLiftingData l E m) (r : G → BlockMatrix₃ m (OE E)),
    E₁ ≤ E ∧ D.pol = pol ∧ D.F = kp L' ∧ D.L = L' ∧ D.Ok ∧ (∀ g ∈ Gal (kp L'), (D.a g : Ql l) = a g) ∧
    AgreesOn₂ (Gal (kp L')) D.R' R' ∧ AgreesOn₂ (Gal (kp L')) r R ∧
    (∀ P : Ideal Zb, P.IsMaximal → (GreenbergWilesCohomology.Out D.F D.T P ↔ Off B P)) ∧
    (∀ y : Pt D.R₀, y ∈ V D.R₀ D.J ↔
      ∀ P : D.T, (l : Zb) ∈ P.1 → C L' P.1 fun g => (D.ρ (Sum.inl P) g).map y) ∧
    ∃ (ϖ : OE E) (b c N dp : ℕ) (A Λ : CompleteNoetherianLocalAlgebra E) (t : A.R) (j : Λ.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R)
      (a₀' a₁' : OPt A) (rt : G → BlockMatrix₃ m Λ.R) (ε : G → Λ.R) (x₀ : D.R₀.R →ₐ[OE E] Λ.R) (y₀ y₁ : OPt D.R₀)
      (β : Λ.R), GtSt.IsAdmissibleGlobalData pol L' M R' tp h δ D r ϖ b c N N₀ dp A Λ t j a₀' a₁' rt ε x₀ y₀ y₁ β σ₀ := by
  obtain ⟨E₂, hE₂, hE₂'⟩ := exists_coeffField_forall_ge hF.atp hF.twr hF.fd
  have fdo := hF.finiteDimensionalPadic
  have fd0 := hF.fdE
  obtain ⟨E₃, hE3⟩ : ∃ E₃ : Cf l, E₃ = E₁ ⊔ E₀ ⊔ Eo ⊔ E₂ := ⟨_, rfl⟩
  have fd3 : FiniteDimensional ℚ_[l] E₃ := by rw [hE3]; infer_instance
  have l0 : E₀ ≤ E₃ := by rw [hE3]; exact le_sup_right.trans (le_sup_left.trans le_sup_left)
  have lo : Eo ≤ E₃ := by rw [hE3]; exact le_sup_right.trans le_sup_left
  have l1 : E₁ ≤ E₃ := by rw [hE3]; exact le_sup_left.trans (le_sup_left.trans le_sup_left)
  have l2 : E₂ ≤ E₃ := by rw [hE3]; exact le_sup_right
  have x3 : x ∈ E₃ := l0 hF.xE
  have hdi : ∀ i, (R' (h i)).toBlocks₁₁.charpoly.discr ≠ 0 := by
    intro i h0
    have := hF.disc i 1 (one_mem _)
    rw [mul_one, h0, norm_zero] at this
    exact absurd this (not_le.2 (pow_pos (norm_pos_iff.2 hF.xne) _))
  obtain ⟨E, ϖ, x', e, a', r, r', h3E, fdE, hϖ, he, hx', hxa, ha', hr, hr', hreg⟩ :=
    hEX l m pol L B a R R' L' u h x _ hP hF.twr hF.hinf fd3 x3 hF.xne hF.xlt hdi
  have hAt := hE₂' E (l2.trans h3E) fdE
  obtain ⟨D, y₀, y₁, Rp, ρp, f, Jp, dpol, dF, dL, dT, da, dR', obj60, dliftR, dunrR, dout, dV, dpts, dAtL, dJ,
    dtan, B', φ, b, b', hB', hJφ, hφ, hb, hb'⟩ := hGX l m pol L B a R R' C tp Y Z L' M u h δ x a₀ s c₁ N₀ E₀
      σ₀ Np No Eo T cc E a' r r' hLo hGd hP hI hF hM hu fdE ha' hr hr' hreg hAt
  have E0E : E₀ ≤ E := l0.trans h3E
  have EoE : Eo ≤ E := lo.trans h3E
  have E1E : E₁ ≤ E := l1.trans h3E
  obtain ⟨A, Λ, t, j, a₀', a₁', rt, ε, hdisc, ha0, ha1, hfin, hchar, hlft, hrtM, hends, hcyc, hspan, hadS,
    hepS⟩ := hF.path E E0E fdE x' ϖ (e * (6 * (24 * s + 18 * a₀) + 7)) a' r r' hx'
      (by rw [pow_mul]; exact (hxa.pow_pow).symm.dvd) ha' hr hr'
  rcases D with ⟨pol', F', L'', T', c', a'', R'', R₀, ρ, J⟩
  dsimp only at dpol dF dL dT da dR'
  subst dpol dF dL dT da dR'
  have kpL : kp L'' ≤ L'' := inf_le_left
  have hnx : ‖x‖ = ‖(ϖ : Ql l)‖ ^ e := hx' ▸ hNX l E ϖ x' e hxa
  have hϖ1 : ‖(ϖ : Ql l)‖ ≤ 1 := hϖ.1.le
  have hcl : ‖(l : Ql l)‖ ^ c₁ ≤ ‖(ϖ : Ql l)‖ ^ (e * (3 * (24 * s + 18 * a₀) + 3)) := by
    refine hF.cl.trans ?_
    rw [hnx, ← pow_mul]
    exact pow_le_pow_of_le_one (norm_nonneg _) hϖ1 (Nat.mul_le_mul le_rfl (by omega))
  have hcl2 : ‖(l : Ql l)‖ ^ c₁ ≤
      ‖((ϖ ^ (e * (3 * (24 * s + 18 * a₀) + 3)) * x' : OE E) : Ql l)‖ := by
    refine hF.cl.trans (le_of_eq ?_)
    push_cast
    rw [norm_mul, norm_pow, ← hx', hNX l E ϖ x' e hxa, ← pow_mul, ← pow_add]
    rw [show e * (3 * (24 * s + 18 * a₀) + 3) + e = e * (3 * (24 * s + 18 * a₀) + 4) by ring]
  obtain ⟨x₀, hpath, hrtT, hpts, hgs⟩ := hPX l m E _ B M r ϖ _ N₀ A Λ j a₀' a₁' rt ε y₀ y₁ obj60 hF.tr hP.ell
    dout (fun P h1 h2 => hM.1 P h1 h2) hM.2 hfin hchar hlft hrtM hends dliftR dunrR hcyc dpts
  have hx0 : x' ≠ 0 := fun h0 => hF.xne (by rw [← hx', h0]; simp)
  have hc0 : 0 < e * (3 * (24 * s + 18 * a₀) + 3) := Nat.mul_pos he (by omega)
  have hdN : ϖ ^ (e * (3 * (24 * s + 18 * a₀) + 3)) * x' ∣ ϖ ^ (e * (6 * (24 * s + 18 * a₀) + 7)) := by
    refine (mul_dvd_mul_left _ hxa.dvd).trans ?_
    rw [← pow_add]
    exact pow_dvd_pow _ (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul le_rfl (by omega))
  have hoff := hOX l m _ L B a R R' x c₁ No Eo E _ ϖ x' _ A t a₀' a₁' r hF.off EoE fdE obj60 rfl hF.twr hF.fd
    rfl dout (fun P h1 h2 => le_inf ((hF.locZ P h1 h2).trans (inf_le_left.trans (inf_le_left.trans
      inf_le_left))) ((hF.locZ P h1 h2).trans inf_le_right)) hx' ha' hr hr' hdisc ha0 ha1 hcl2
  obtain ⟨htan, hchain⟩ := hC l E m _ ϖ x' _ _ _ r A Λ t j a₀' a₁' rt x₀ y₀ y₁ Rp ρp f Jp obj60 hϖ hc0 hx0 hdN
    hdisc ha0 ha1 hpath hrtT hpts dAtL dJ dtan
    ⟨B', φ, b, b', hB', hJφ, fun P g hg s t => hLX l E ϖ _ c₁ B' hϖ hcl (hφ P g hg s t), hb, hb'⟩ hoff
  refine ⟨E, _, r, E1E, rfl, rfl, rfl, obj60, ha', hr', hr, dout, dV, ϖ, e * (24 * s + 18 * a₀), _, _, _,
    A, Λ, t, j, a₀', a₁', rt, ε, x₀, y₀, y₁, algebraMap _ Λ.R x' ^ a₀,
    { ok := obj60, polarization_condition := rfl, hF := rfl, hL := rfl, unif := hϖ, isd := hdisc, bc := ?_, cN := ?_,
      bN := ?_, path := hpath, char := hchar, cyc := hcyc,
      dvd := hAX l E ϖ x' e s a₀ Λ hxa (by rw [hx']; exact hF.two), pts := hpts, tangentBound_eq := rfl, tan := htan,
      chain := hchain, gset := hgs, fdM := hF.fdM, galM := hF.galM, LM := hF.LM,
      rtM := fun g hg => hrtM g (Gal_anti kpL (Gal_anti hF.LM hg)) hg,
      MF := fun g hg => Gal_anti kpL (Gal_anti hF.LM hg), LF := fun g hg => Gal_anti kpL hg,
      span := hspan, sig := hF.sig, comm := hF.comm, adS := hadS, epS := hepS,
      disc := by rw [hF.del]; exact hF.disc, card_infinitePlace₂ := hF.card_infinitePlace₂ }⟩
  · have h' : e * (3 * (24 * s + 18 * a₀) + 3) = 3 * (e * (24 * s + 18 * a₀)) + 3 * e := by ring
    rw [h']; omega
  · exact Nat.mul_le_mul le_rfl (by omega)
  · have h' : e * (6 * (24 * s + 18 * a₀) + 7) = 6 * (e * (24 * s + 18 * a₀)) + 7 * e := by ring
    rw [h']; omega

end CoeffFieldChoiceStatements
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace CoeffFieldArithmetic

theorem degreeChoice_holds : CoeffFieldChoiceStatements.NormOfAssociatedUniformiserPow := by
  intro l _ E ϖ x' e h
  have h1 := LocalLiftingRing.norm_of_dvd h.dvd
  have h2 := LocalLiftingRing.norm_of_dvd h.symm.dvd
  have h3 : ‖(x' : Ql l)‖ = ‖((ϖ ^ e : OE E) : Ql l)‖ := le_antisymm h2 h1
  rw [h3]; push_cast; rw [norm_pow]

theorem ϖ_ne {l : ℕ} [Fact l.Prime] {E : Cf l} {ϖ : OE E} (hϖ : Unif ϖ) : (ϖ : Ql l) ≠ 0 := by
  intro h0
  obtain ⟨o, ho⟩ := hϖ.2 (l : OE E) LocalLiftingRing.norm_natCast_coefficientRing_lt_one
  have : ((l : OE E) : Ql l) = (ϖ : Ql l) * (o : Ql l) := by rw [ho]; push_cast; ring
  rw [h0, zero_mul] at this
  exact LocalLiftingRing.l_ne (by simpa using this)

theorem localChoice_holds : CoeffFieldChoiceStatements.PrimePowMemUniformiserPow := by
  intro l _ E ϖ c c₁ B hϖ h
  rw [Ideal.span_le, Set.singleton_subset_iff]
  have hd : ϖ ^ c ∣ (l : OE E) ^ c₁ := by
    refine LocalLiftingRing.dvd_of_norm (by push_cast; exact pow_ne_zero _ (ϖ_ne hϖ)) ?_
    push_cast; rw [norm_pow, norm_pow]; exact h
  obtain ⟨o, ho⟩ := hd
  have : (l : B.R) ^ c₁ = algebraMap (OE E) B.R ϖ ^ c * algebraMap (OE E) B.R o := by
    rw [← map_pow, ← map_mul, ← ho]; simp
  rw [SetLike.mem_coe, this]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

theorem aX_holds : CoeffFieldChoiceStatements.UniformiserPowDivisibility := by
  intro l _ E ϖ x' e s a₀ Λ hxa h2
  have h2d : (2 : OE E) ∣ x' ^ s := by
    refine LocalLiftingRing.dvd_of_norm (by exact two_ne_zero) ?_
    push_cast; rw [norm_pow]; exact h2
  have hk : (2 * (2 * x' ^ a₀) ^ 3) ^ 6 ∣ ϖ ^ (e * (24 * s + 18 * a₀)) := by
    have e1 : (2 * (2 * x' ^ a₀) ^ 3) ^ 6 = (2 : OE E) ^ 24 * x' ^ (18 * a₀) := by ring
    have e2 : (x' ^ s) ^ 24 * x' ^ (18 * a₀) = x' ^ (24 * s + 18 * a₀) := by ring
    rw [e1]
    refine (mul_dvd_mul_right (pow_dvd_pow_of_dvd h2d 24) _).trans ?_
    rw [e2, pow_mul]; exact pow_dvd_pow_of_dvd hxa.dvd _
  have := map_dvd (algebraMap (OE E) Λ.R) hk
  simpa [map_mul, map_pow, map_ofNat] using this

end CoeffFieldArithmetic
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter Polynomial

noncomputable section
namespace FramedDeformation
namespace SeparableRootField
variable {l : ℕ} [Fact l.Prime]

theorem sep_of_discr {K : Type} [Field K] [CharZero K] {f : K[X]} (hm : f.Monic) (hd : f.discr ≠ 0) :
    f.Separable := by
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | h0
  · rw [eq_one_of_monic_natDegree_zero hm h0]; exact separable_one
  have hdeg : 0 < f.degree := natDegree_pos_iff_degree_pos.1 h0
  have hr := resultant_deriv hdeg
  have hd' : f.derivative.natDegree = f.natDegree - 1 := natDegree_derivative f
  have hne : resultant f (derivative f) ≠ 0 := by
    rw [← hd'] at hr
    rw [hr, hm.leadingCoeff, mul_one]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hd
  by_contra hs
  exact hne (resultant_eq_zero_iff.2 ⟨Or.inl hm.ne_zero, hs⟩)

theorem root_le {t : Ql l} {f : (Ol l)[X]} (hm : f.Monic) (ht : aeval t f = 0) : ‖t‖ ≤ 1 := by
  have hi : IsIntegral (Ol l) t := ⟨f, hm, ht⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  exact AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 y.2

def lo (E : Cf l) (v : Ql l) : OE E := if h : v ∈ OE E then ⟨v, h⟩ else 0

theorem lo_coe {E : Cf l} {v : Ql l} (h : v ∈ OE E) : ((lo E v : OE E) : Ql l) = v := by
  simp [lo, h]

theorem eig {E : Cf l} {m : ℕ} (Q : Matrix (Fin m) (Fin m) (Ql l)) (hQ : ∀ i j, ‖Q i j‖ ≤ 1)
    (hs : Q.charpoly.discr ≠ 0) (hE : ∀ t ∈ Q.charpoly.roots, t ∈ E) :
    ∃ t : Fin m → OE E, Function.Injective t ∧ ∀ X : Matrix (Fin m) (Fin m) (OE E),
      X.map (OE E).subtype = Q → X.charpoly = ∏ k, (Polynomial.X - Polynomial.C (t k)) := by
  have sep := sep_of_discr Q.charpoly_monic hs
  have nd := nodup_roots sep
  have hcard : Multiset.card Q.charpoly.roots = m := by
    rw [splits_iff_card_roots.1 (IsAlgClosed.splits _), Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  let Q₀ : Matrix (Fin m) (Fin m) (Ol l) := fun i j => ⟨Q i j, AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.2 (hQ i j)⟩
  have hQ₀ : Q₀.map (Ol l).subtype = Q := by ext i j; rfl
  have hint : ∀ t ∈ Q.charpoly.roots, t ∈ OE E := by
    intro t ht
    refine LocalLiftingRing.mem_coefficientRing_iff.2 ⟨hE t ht, root_le (f := Q₀.charpoly) Q₀.charpoly_monic ?_⟩
    have h1 := (mem_roots (Matrix.charpoly_monic Q).ne_zero).1 ht
    rw [← hQ₀, Matrix.charpoly_map, IsRoot, eval_map] at h1
    rw [aeval_def]; exact h1
  set s := Q.charpoly.roots.toFinset with hsdef
  have hsc : s.card = m := by rw [hsdef, Multiset.toFinset_card_of_nodup nd, hcard]
  let eqv := s.equivFinOfCardEq hsc
  refine ⟨fun k => lo E (eqv.symm k), fun k k' hk => ?_, fun X hX => ?_⟩
  · have h1 := congrArg (fun o : OE E => (o : Ql l)) hk
    simp only at h1
    rw [lo_coe (hint _ (Multiset.mem_toFinset.1 (eqv.symm k).2)),
      lo_coe (hint _ (Multiset.mem_toFinset.1 (eqv.symm k').2))] at h1
    exact eqv.symm.injective (Subtype.ext h1)
  · apply Polynomial.map_injective (OE E).subtype Subtype.val_injective
    rw [← Matrix.charpoly_map, hX, Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C]
    have h2 : ∀ k, (OE E).subtype (lo E (eqv.symm k)) = (eqv.symm k : Ql l) := fun k =>
      lo_coe (hint _ (Multiset.mem_toFinset.1 (eqv.symm k).2))
    simp only [h2]
    rw [Equiv.prod_comp eqv.symm (fun a : s => Polynomial.X - Polynomial.C (a : Ql l)),
      Finset.prod_coe_sort s (fun a => Polynomial.X - Polynomial.C a), hsdef, Finset.prod_eq_multiset_prod,
      Multiset.toFinset_val, nd.dedup]
    exact (IsAlgClosed.splits _).eq_prod_roots_of_monic Q.charpoly_monic

theorem val_ex {E : Cf l} {ϖ x' : OE E} (hϖ : Unif ϖ) (hx0 : (x' : Ql l) ≠ 0) (hx1 : ‖(x' : Ql l)‖ < 1) :
    ∃ e : ℕ, 0 < e ∧ Associated x' (ϖ ^ e) := by
  have hϖ0 : (ϖ : Ql l) ≠ 0 := CoeffFieldArithmetic.ϖ_ne hϖ
  have hex : ∃ n : ℕ, ¬ ϖ ^ (n + 1) ∣ x' := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 hx0) hϖ.1
    refine ⟨n, fun hd => ?_⟩
    have := LocalLiftingRing.norm_of_dvd hd
    push_cast at this; rw [norm_pow] at this
    exact absurd (this.trans (pow_le_pow_of_le_one (norm_nonneg _) hϖ.1.le n.le_succ)) (not_le.2 hn)
  set n₀ := Nat.find hex with hn₀
  have hnot : ¬ ϖ ^ (n₀ + 1) ∣ x' := Nat.find_spec hex
  have hdv : ϖ ^ n₀ ∣ x' := by
    rcases Nat.eq_zero_or_pos n₀ with h0 | h0
    · rw [h0, pow_zero]; exact one_dvd _
    · have := Nat.find_min hex (show n₀ - 1 < n₀ by omega)
      rw [not_not, Nat.sub_add_cancel h0] at this; exact this
  obtain ⟨w, hw⟩ := hdv
  have hwu : IsUnit w := by
    rw [LocalLiftingRing.unit_iff]
    intro hw1
    obtain ⟨z, hz⟩ := hϖ.2 w hw1
    exact hnot ⟨z, by rw [hw, hz, pow_succ, mul_assoc]⟩
  have hpos : 0 < n₀ := by
    rcases Nat.eq_zero_or_pos n₀ with h0 | h0
    · exact absurd (by rw [h0, zero_add, pow_one]; exact hϖ.2 x' hx1) hnot
    · exact h0
  exact ⟨n₀, hpos, (Associated.symm ⟨hwu.unit, by rw [hw]; rfl⟩)⟩

theorem mem_integers_mono {E E' : Cf l} (h : E' ≤ E) {v : Ql l} (hv : v ∈ OE E') : v ∈ OE E :=
  LocalLiftingRing.mem_coefficientRing_iff.2 ⟨h (LocalLiftingRing.mem_coefficientRing_iff.1 hv).1, (LocalLiftingRing.mem_coefficientRing_iff.1 hv).2⟩

theorem eX_holds : CoeffFieldChoiceStatements.CoefficientFieldChoice := by
  intro l _ m pol L B a R R' L' u h x E₁ hP htw hh fd1 xE1 hx0 hx1 hdisc
  obtain ⟨E', fdE', hrat⟩ := hP.rat
  have hsub : ∀ g ∈ Gal (kp L'), g ∈ Gal (kp L) := fun g hg =>
    Gal_anti (PolarisedDeformation.hu.totally_real_subfield_mono (PolarisedDeformation.hu.le_of_fieldTower₂ htw)) hg
  have hhk : ∀ i, h i ∈ Gal (kp L) := fun i => hsub _ (Gal_anti inf_le_left (hh i).1)
  let S : Finset (Ql l) := Finset.univ.biUnion fun i => ((R' (h i)).toBlocks₁₁).charpoly.roots.toFinset
  let E : Cf l := E₁ ⊔ E' ⊔ IntermediateField.adjoin ℚ_[l] (S : Set (Ql l))
  have fdS : FiniteDimensional ℚ_[l] (IntermediateField.adjoin ℚ_[l] (S : Set (Ql l))) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have fdE : FiniteDimensional ℚ_[l] E := inferInstance
  have h1E : E₁ ≤ E := le_sup_left.trans le_sup_left
  have h'E : E' ≤ E := le_sup_right.trans le_sup_left
  have hSE : ∀ i, ∀ t ∈ ((R' (h i)).toBlocks₁₁).charpoly.roots, t ∈ E := fun i t ht =>
    (le_sup_right : IntermediateField.adjoin ℚ_[l] (S : Set (Ql l)) ≤ E)
      (IntermediateField.subset_adjoin _ _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
        Multiset.mem_toFinset.2 ht⟩))
  obtain ⟨ϖ, -, hϖ1, hϖ2⟩ := LocalLiftingRing.unif fdE
  have hxO : x ∈ OE E := LocalLiftingRing.mem_coefficientRing_iff.2 ⟨h1E xE1, hx1.le⟩
  have hx' : ((lo E x : OE E) : Ql l) = x := lo_coe hxO
  obtain ⟨e, he, hxa⟩ := val_ex (E := E) (ϖ := ϖ) (x' := lo E x) ⟨hϖ1, hϖ2⟩ (by rw [hx']; exact hx0)
    (by rw [hx']; exact hx1)
  have hR : ∀ g ∈ Gal (kp L), ∀ i j, R g i j ∈ OE E := fun g hg i j => mem_integers_mono h'E ((hrat g hg).2 i j).1
  have hR' : ∀ g ∈ Gal (kp L), ∀ i j, R' g i j ∈ OE E := fun g hg i j => mem_integers_mono h'E ((hrat g hg).2 i j).2
  refine ⟨E, ϖ, lo E x, e, fun g => lo E (a g), fun g => (R g).map (lo E), fun g => (R' g).map (lo E), h1E,
    fdE, ⟨hϖ1, hϖ2⟩, he, hx', hxa, fun g hg => lo_coe (mem_integers_mono h'E (hrat g (hsub g hg)).1), fun g hg => ?_,
    fun g hg => ?_, fun i => ?_⟩
  · ext i j; simp only [Matrix.map_apply]; exact lo_coe (hR g (hsub g hg) i j)
  · ext i j; simp only [Matrix.map_apply]; exact lo_coe (hR' g (hsub g hg) i j)
  · obtain ⟨t, ht, hch⟩ := eig (E := E) ((R' (h i)).toBlocks₁₁)
      (fun a b => (LocalLiftingRing.mem_coefficientRing_iff.1 ((hrat _ (hhk i)).2 _ _).2).2) (hdisc i) (hSE i)
    exact ⟨t, ht, hch _ (by ext a b; exact lo_coe (hR' _ (hhk i) _ _))⟩

end SeparableRootField
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace GlobalDataFieldLemmas

theorem finiteDimensional_realSubfield₄ {K : Fld} (h : FiniteDimensional ℚ K) : FiniteDimensional ℚ (kp K) :=
  Module.Finite.of_injective (IntermediateField.inclusion (inf_le_left : kp K ≤ K)).toLinearMap
    (IntermediateField.inclusion (inf_le_left : kp K ≤ K)).injective

theorem not_out {F : Fld} {T : Finset (Ideal Zb)} {P : Ideal Zb} (h : P ∈ T) : ¬ GreenbergWilesCohomology.Out F T P :=
  fun ho => ho P h (Same.refl F P)

theorem span_le {l : ℕ} [Fact l.Prime] {E : Cf l} {A : CompleteNoetherianLocalAlgebra E} {c₁ : ℕ} {z : OE E}
    (h : ‖(l : Ql l)‖ ^ c₁ ≤ ‖(z : Ql l)‖) :
    Ideal.span {(l : A.R) ^ c₁} ≤ Ideal.span {algebraMap (OE E) A.R z} := by
  have hz : (z : Ql l) ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at h
    exact absurd h (not_le.2 (pow_pos (norm_pos_iff.2 LocalLiftingRing.l_ne) _))
  obtain ⟨o, ho⟩ := LocalLiftingRing.dvd_of_norm (b := (l : OE E) ^ c₁) hz (by push_cast; rw [norm_pow]; exact h)
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
  have : (l : A.R) ^ c₁ = algebraMap (OE E) A.R z * algebraMap (OE E) A.R o := by
    rw [← map_mul, ← ho]; simp
  rw [this]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

theorem integersChoice_holds : CoeffFieldChoiceStatements.FamiliesAwayFromL := by
  intro l _ m pol L B a R R' x c₁ No Eo E D ϖ x' c A t a₀ a₁ r hoff hEo fdE obj60 dpol htw hfd hF hout hloc
    hx' ha hr hr' hdisc ha0 ha1 hcl P hP
  have hmax : P.1.IsMaximal := obj60.reps.1 P.1 P.2
  have hoffP : ¬ Off B P.1 := fun h => not_out P.2 ((hout P.1 hmax).2 h)
  have hLL := PolarisedDeformation.hu.le_of_fieldTower₂ htw
  have fdF : FiniteDimensional ℚ D.F := hF ▸ finiteDimensional_realSubfield₄ hfd.1.fd
  have hkp : kp L ≤ D.F := hF ▸ PolarisedDeformation.hu.totally_real_subfield_mono hLL
  have ht : t ∈ maximalIdeal A.R := hdisc.mem 0
  subst dpol
  obtain ⟨hgen, σ, hσ, hone, hb⟩ := hoff E hEo fdE D.F D.L P.1 x' D.a r D.R' A t fdF hkp hLL hmax hoffP hP
    (hloc P.1 hmax hoffP) hx' ha hr hr' ht
  refine ⟨hgen, σ, hσ, fun g hg s s' => span_le hcl (hone g hg s s'), fun g hg => (hb a₁).1 ha1 g hg,
    ((hb a₀).2 ha0).1, ((hb a₀).2 ha0).2⟩

end GlobalDataFieldLemmas
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace AdjointBasisExpansion
variable {m : ℕ} {A : Type} [CommRing A]

def InPolarisedBlockDiagonal (pol : Prop) (M : BlockMatrix₃ m A) : Prop :=
  (∀ a b, M (Sum.inl a) (Sum.inr b) = 0) ∧ (∀ a b, M (Sum.inr a) (Sum.inl b) = 0) ∧
    (pol → ∀ a b, M (Sum.inr a) (Sum.inr b) = -M (Sum.inl b) (Sum.inl a))

theorem lieBasis_inl_inl_eq_ite (pol : Prop) (z : Omg m pol) (a b : Fin m) :
    bas pol A z (Sum.inl a) (Sum.inl b) = if z.1.1 = true ∧ z.1.2.1 = a ∧ z.1.2.2 = b then 1 else 0 := by
  by_cases h : z.1.1 = true <;> simp [bas, lie, h, Matrix.single_apply]

theorem bas_lr (pol : Prop) (z : Omg m pol) (a b : Fin m) : bas pol A z (Sum.inl a) (Sum.inr b) = 0 := by
  by_cases h : z.1.1 = true <;> simp [bas, lie, h]

theorem lieBasis_inr_inl_eq_zero (pol : Prop) (z : Omg m pol) (a b : Fin m) : bas pol A z (Sum.inr a) (Sum.inl b) = 0 := by
  by_cases h : z.1.1 = true <;> simp [bas, lie, h]

theorem lieBasis_inr_inr (pol : Prop) (z : Omg m pol) (a b : Fin m) :
    bas pol A z (Sum.inr a) (Sum.inr b) = if z.1.1 = true then (if pol ∧ z.1.2.1 = b ∧ z.1.2.2 = a then -1 else 0)
      else (if z.1.2.1 = a ∧ z.1.2.2 = b then 1 else 0) := by
  by_cases h : z.1.1 = true <;> by_cases hp : pol <;> simp [bas, lie, h, hp, Matrix.single_apply] <;> aesop

theorem inPolarisedBlockDiagonal_lieBasis (pol : Prop) (z : Omg m pol) : InPolarisedBlockDiagonal pol (bas pol A z) := by
  refine ⟨bas_lr pol z, lieBasis_inr_inl_eq_zero pol z, fun hp a b => ?_⟩
  rw [lieBasis_inr_inr, lieBasis_inl_inl_eq_ite]
  have hz := z.2 hp
  simp only [hz, true_and, if_true]
  by_cases h : z.1.2.1 = b ∧ z.1.2.2 = a <;> simp [hp, h]

theorem sum_apply' (pol : Prop) (M : BlockMatrix₃ m A) (i j : Fin m ⊕ Fin m) :
    (∑ z : Omg m pol, blockCoordinate₂ pol M z • bas pol A z) i j = ∑ z : Omg m pol, blockCoordinate₂ pol M z * bas pol A z i j := by
  rw [Matrix.sum_apply]; rfl

theorem expand {pol : Prop} {M : BlockMatrix₃ m A} (h : InPolarisedBlockDiagonal pol M) :
    ∑ z : Omg m pol, blockCoordinate₂ pol M z • bas pol A z = M := by
  ext i j
  rw [sum_apply']
  rcases i with a | a <;> rcases j with b | b
  · simp only [lieBasis_inl_inl_eq_ite]
    rw [Finset.sum_eq_single (⟨(true, a, b), fun _ => rfl⟩ : Omg m pol)]
    · simp [blockCoordinate₂]
    · intro z _ hz
      rw [if_neg, mul_zero]
      rintro ⟨h1, h2, h3⟩
      apply hz; apply Subtype.ext; ext <;> simp_all
    · simp
  · simp [bas_lr, h.1 a b]
  · simp [lieBasis_inr_inl_eq_zero, h.2.1 a b]
  · simp only [lieBasis_inr_inr]
    by_cases hp : pol
    · rw [Finset.sum_eq_single (⟨(true, b, a), fun _ => rfl⟩ : Omg m pol)]
      · simp [blockCoordinate₂, hp, h.2.2 hp a b]
      · intro z _ hz
        have hz1 := z.2 hp
        rw [if_pos hz1, if_neg, mul_zero]
        rintro ⟨-, h2, h3⟩
        apply hz; apply Subtype.ext; ext <;> simp_all
      · simp
    · rw [Finset.sum_eq_single (⟨(false, a, b), fun h' => absurd h' hp⟩ : Omg m pol)]
      · simp [blockCoordinate₂]
      · intro z _ hz
        by_cases hz1 : z.1.1 = true
        · simp [hz1, hp]
        · rw [if_neg hz1, if_neg, mul_zero]
          rintro ⟨h2, h3⟩
          apply hz; apply Subtype.ext; ext <;> simp_all
      · simp

end AdjointBasisExpansion
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace AdjointActionConjugation
open AdjointBasisExpansion
variable {m : ℕ} {A : Type} [CommRing A]

theorem off_iff (M : BlockMatrix₃ m A) : ((∀ a b, M (Sum.inl a) (Sum.inr b) = 0) ↔ M.toBlocks₁₂ = 0) ∧
    ((∀ a b, M (Sum.inr a) (Sum.inl b) = 0) ↔ M.toBlocks₂₁ = 0) := by
  constructor <;> constructor
  · intro h; ext a b; exact h a b
  · intro h a b; exact congrFun (congrFun h a) b
  · intro h; ext a b; exact h a b
  · intro h a b; exact congrFun (congrFun h a) b

theorem conj_off {r r' M : BlockMatrix₃ m A} (hM : M.toBlocks₁₂ = 0 ∧ M.toBlocks₂₁ = 0)
    (hr : (r.toBlocks₁₂ = 0 ∧ r.toBlocks₂₁ = 0 ∧ r'.toBlocks₁₂ = 0 ∧ r'.toBlocks₂₁ = 0) ∨
      (r.toBlocks₁₁ = 0 ∧ r.toBlocks₂₂ = 0 ∧ r'.toBlocks₁₁ = 0 ∧ r'.toBlocks₂₂ = 0)) :
    (r * M * r').toBlocks₁₂ = 0 ∧ (r * M * r').toBlocks₂₁ = 0 := by
  have er := (Matrix.fromBlocks_toBlocks r).symm
  have eM := (Matrix.fromBlocks_toBlocks M).symm
  have er' := (Matrix.fromBlocks_toBlocks r').symm
  rw [er, eM, er']
  rcases hr with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
    simp [Matrix.fromBlocks_multiply, h1, h2, h3, h4, hM.1, hM.2]

theorem mul_splitSymmetricForm_add_eq_zero_of_inW {M : BlockMatrix₃ m A} (h : InPolarisedBlockDiagonal True M) : M * SplitSymmetricForm m A + SplitSymmetricForm m A * Mᵀ = 0 := by
  ext i j
  rcases i with a | a <;> rcases j with b | b <;>
    simp [SplitSymmetricForm, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.one_apply, h.1, h.2.1,
      h.2.2 trivial]

theorem inr_inr_eq_neg_of_mul_splitSymmetricForm {M : BlockMatrix₃ m A} (h1 : ∀ a b, M (Sum.inl a) (Sum.inr b) = 0)
    (h2 : ∀ a b, M (Sum.inr a) (Sum.inl b) = 0) (h : M * SplitSymmetricForm m A + SplitSymmetricForm m A * Mᵀ = 0) :
    ∀ a b, M (Sum.inr a) (Sum.inr b) = -M (Sum.inl b) (Sum.inl a) := by
  intro a b
  have := congrFun (congrFun h (Sum.inl b)) (Sum.inr a)
  simp [SplitSymmetricForm, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.one_apply] at this
  linear_combination this

theorem conj_mul_splitSymmetricForm_add_eq_zero {r r' M : BlockMatrix₃ m A} {a' : A} (h1 : r * r' = 1) (h2 : r' * SplitSymmetricForm m A * r'ᵀ = a' • SplitSymmetricForm m A)
    (hM : M * SplitSymmetricForm m A + SplitSymmetricForm m A * Mᵀ = 0) :
    (r * M * r') * SplitSymmetricForm m A + SplitSymmetricForm m A * (r * M * r')ᵀ = 0 := by
  have e1 : r' * SplitSymmetricForm m A = a' • (SplitSymmetricForm m A * rᵀ) := by
    calc r' * SplitSymmetricForm m A = r' * SplitSymmetricForm m A * (r * r')ᵀ := by rw [h1, Matrix.transpose_one, Matrix.mul_one]
      _ = (r' * SplitSymmetricForm m A * r'ᵀ) * rᵀ := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = a' • (SplitSymmetricForm m A * rᵀ) := by rw [h2, Matrix.smul_mul]
  have e2 : SplitSymmetricForm m A * r'ᵀ = a' • (r * SplitSymmetricForm m A) := by
    calc SplitSymmetricForm m A * r'ᵀ = (r * r') * SplitSymmetricForm m A * r'ᵀ := by rw [h1, Matrix.one_mul]
      _ = r * (r' * SplitSymmetricForm m A * r'ᵀ) := by simp only [Matrix.mul_assoc]
      _ = a' • (r * SplitSymmetricForm m A) := by rw [h2, Matrix.mul_smul]
  have : (r * M * r') * SplitSymmetricForm m A + SplitSymmetricForm m A * (r * M * r')ᵀ =
      a' • (r * (M * SplitSymmetricForm m A + SplitSymmetricForm m A * Mᵀ) * rᵀ) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul]
    calc r * M * r' * SplitSymmetricForm m A + SplitSymmetricForm m A * (r'ᵀ * (Mᵀ * rᵀ))
        = r * M * (r' * SplitSymmetricForm m A) + (SplitSymmetricForm m A * r'ᵀ) * (Mᵀ * rᵀ) := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [e1, e2]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, smul_add,
          Matrix.mul_assoc]
  rw [this, hM]; simp

theorem conj_mem_lieAlgebra₂ {pol : Prop} {L : Fld} {H : Subgroup G} {a : G → A} {r : G → BlockMatrix₃ m A}
    (hr : IsBlockInducedHom pol L H a r) {g : G} (hg : g ∈ H) {M : BlockMatrix₃ m A} (hM : InPolarisedBlockDiagonal pol M) :
    InPolarisedBlockDiagonal pol (r g * M * r g⁻¹) := by
  have hi : r g * r g⁻¹ = 1 := by rw [← hr.hom g hg g⁻¹ (inv_mem hg), mul_inv_cancel, hr.one]
  have hoff : M.toBlocks₁₂ = 0 ∧ M.toBlocks₂₁ = 0 := ⟨(off_iff M).1.1 hM.1, (off_iff M).2.1 hM.2.1⟩
  have hsh : ((r g).toBlocks₁₂ = 0 ∧ (r g).toBlocks₂₁ = 0 ∧ (r g⁻¹).toBlocks₁₂ = 0 ∧
      (r g⁻¹).toBlocks₂₁ = 0) ∨ ((r g).toBlocks₁₁ = 0 ∧ (r g).toBlocks₂₂ = 0 ∧
      (r g⁻¹).toBlocks₁₁ = 0 ∧ (r g⁻¹).toBlocks₂₂ = 0) := by
    by_cases hL : g ∈ Gal L
    · have h1 := hr.ev g hg hL
      have h2 := hr.ev g⁻¹ (inv_mem hg) (inv_mem hL)
      exact Or.inl ⟨h1.1, h1.2, h2.1, h2.2⟩
    · have h1 := hr.od g hg hL
      have h2 := hr.od g⁻¹ (inv_mem hg) fun h => hL (by simpa using inv_mem h)
      exact Or.inr ⟨h1.1, h1.2, h2.1, h2.2⟩
  have hc := conj_off hoff hsh
  have o1 := (off_iff (r g * M * r g⁻¹)).1.2 hc.1
  have o2 := (off_iff (r g * M * r g⁻¹)).2.2 hc.2
  refine ⟨o1, o2, fun hp => ?_⟩
  have hJ := mul_splitSymmetricForm_add_eq_zero_of_inW (M := M) ⟨hM.1, hM.2.1, fun _ => hM.2.2 hp⟩
  exact inr_inr_eq_neg_of_mul_splitSymmetricForm o1 o2 (conj_mul_splitSymmetricForm_add_eq_zero hi (hr.orth hp g⁻¹ (inv_mem hg)) hJ)

theorem lieCoord_sum (pol : Prop) (f : Omg m pol → BlockMatrix₃ m A) (x : Omg m pol) :
    blockCoordinate₂ pol (∑ z, f z) x = ∑ z, blockCoordinate₂ pol (f z) x := by
  unfold blockCoordinate₂; split_ifs <;> simp [Matrix.sum_apply]

theorem lieCoord_smul (pol : Prop) (c : A) (M : BlockMatrix₃ m A) (x : Omg m pol) : blockCoordinate₂ pol (c • M) x = c * blockCoordinate₂ pol M x := by
  unfold blockCoordinate₂; split_ifs <;> simp

theorem lieCoord_lieBasis_eq_ite (pol : Prop) (x y : Omg m pol) : blockCoordinate₂ pol (bas pol A y) x = if x = y then 1 else 0 := by
  unfold blockCoordinate₂
  by_cases hx : x.1.1 = true
  · rw [if_pos hx, lieBasis_inl_inl_eq_ite]
    have key : (y.1.1 = true ∧ y.1.2.1 = x.1.2.1 ∧ y.1.2.2 = x.1.2.2) ↔ x = y :=
      ⟨fun ⟨a, b, c⟩ => Subtype.ext (Prod.ext (hx.trans a.symm) (Prod.ext b.symm c.symm)),
        fun h => h ▸ ⟨hx, rfl, rfl⟩⟩
    exact if_congr key rfl rfl
  · have hp : ¬ pol := fun hp => hx (x.2 hp)
    rw [if_neg hx, lieBasis_inr_inr]
    by_cases hy : y.1.1 = true
    · have hne : x ≠ y := fun h => hx (h ▸ hy)
      rw [if_pos hy, if_neg (fun h => hp h.1), if_neg hne]
    · rw [if_neg hy]
      have key : (y.1.2.1 = x.1.2.1 ∧ y.1.2.2 = x.1.2.2) ↔ x = y :=
        ⟨fun ⟨b, c⟩ => Subtype.ext (Prod.ext ((Bool.eq_false_iff.mpr hx).trans (Bool.eq_false_iff.mpr hy).symm)
          (Prod.ext b.symm c.symm)), fun h => h ▸ ⟨rfl, rfl⟩⟩
      exact if_congr key rfl rfl

theorem adjointMatrix_mul {pol : Prop} {L : Fld} {H : Subgroup G} {a : G → A} {r : G → BlockMatrix₃ m A}
    (hr : IsBlockInducedHom pol L H a r) {g h : G} (hg : g ∈ H) (hh : h ∈ H) :
    adW pol r (g * h) = adW pol r g * adW pol r h := by
  ext x y
  simp only [adW, Matrix.of_apply, Matrix.mul_apply]
  have e1 : r (g * h) = r g * r h := hr.hom g hg h hh
  have e2 : r (g * h)⁻¹ = r h⁻¹ * r g⁻¹ := by
    rw [mul_inv_rev]; exact hr.hom _ (inv_mem hh) _ (inv_mem hg)
  have hW := conj_mem_lieAlgebra₂ hr hh (inPolarisedBlockDiagonal_lieBasis pol y)
  calc blockCoordinate₂ pol (r (g * h) * bas pol A y * r (g * h)⁻¹) x
      = blockCoordinate₂ pol (r g * (r h * bas pol A y * r h⁻¹) * r g⁻¹) x := by
        rw [e1, e2]; simp only [Matrix.mul_assoc]
    _ = blockCoordinate₂ pol (r g * (∑ z, blockCoordinate₂ pol (r h * bas pol A y * r h⁻¹) z • bas pol A z) * r g⁻¹) x := by
        rw [expand hW]
    _ = _ := by
        rw [Finset.mul_sum, Finset.sum_mul, lieCoord_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_mul, lieCoord_smul, mul_comm]

theorem adjointMatrix_of_eq_one {pol : Prop} {r : G → BlockMatrix₃ m A} {g : G} (h1 : r g = 1) (h2 : r g⁻¹ = 1) :
    adW pol r g = 1 := by
  ext x y
  simp [adW, h1, h2, lieCoord_lieBasis_eq_ite, Matrix.one_apply]

end AdjointActionConjugation
end FramedDeformation
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace LiftMonotoneNilpotent
open AdjointBasisExpansion AdjointActionConjugation
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem isContinuousLift_mono {pol : Prop} {L : Fld} {a : G → OE E} {r₀ : G → BlockMatrix₃ m (OE E)} {H K : Subgroup G}
    {A : CompleteNoetherianLocalAlgebra E} {r : G → BlockMatrix₃ m A.R} (h : IsContinuousLift pol L a r₀ H A r) (hK : K ≤ H) : IsContinuousLift pol L a r₀ K A r :=
  ⟨⟨h.gh.hom.mono hK, h.gh.one, fun g hg => h.gh.ev g (hK hg), fun g hg => h.gh.od g (hK hg),
    fun hp g hg => h.gh.orth hp g (hK hg)⟩,
    fun K' => by obtain ⟨N, hN, h'⟩ := h.cont K'; exact ⟨N, hN, fun g hg => h' g (hK hg)⟩,
    fun g hg => h.red g (hK hg)⟩

theorem decompositionGroup_framedPlace_le_gal (F : Fld) (T : Finset (Ideal Zb)) (c : InfinitePlace F → Gal F) (v : FramedPlace F T) :
    dgp F T c v ≤ Gal F := by
  rcases v with P | v
  · exact inf_le_right
  · exact (Subgroup.zpowers_le (H := Gal F)).2 (c v).2

theorem nil_max (A : Type) [CommRing A] [IsLocalRing A] [Finite A] : ∃ K : ℕ, maximalIdeal A ^ K = ⊥ := by
  haveI : IsArtinianRing A := isArtinian_of_finite
  obtain ⟨K, hK⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
  rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at hK
  exact ⟨K, hK⟩

theorem placeChoice_holds : CoeffFieldChoiceStatements.PathDataStatement := by
  intro l _ m E D B M r ϖ N N₀ A Λ j a₀ a₁ rt ε y₀ y₁ hOk hTR hlB hOut hloc hine hfin hchar hLft hM hends
    hIsIntegralLift hUnrO hcyc hy
  obtain ⟨x₀, hx₀, -⟩ := hOk.locR.2 Λ (fun _ => rt) fun v => isContinuousLift_mono hLft (decompositionGroup_framedPlace_le_gal _ _ _ v)
  have hine' : ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out D.F D.T P → ∀ g ∈ Ine P ⊓ Gal D.F, rt g = 1 :=
    fun P hP hO g hg => hM g hg.2 (hine P hP ((hOut P hP).1 hO) g hg)
  have hone : rt 1 = 1 := hLft.gh.one
  refine ⟨x₀, ⟨hfin, hIsIntegralLift, hUnrO, hLft, fun P hP hO _ g hg => hine' P hP hO g hg, hends⟩, ?_,
    fun v g hg => ⟨hx₀ v g hg, hy v g hg⟩, ?_⟩
  · intro P g hg
    have hmax := hOk.reps.1 P.1 P.2
    have hnOut : ¬ GreenbergWilesCohomology.Out D.F D.T P.1 := fun h => h P.1 P.2 ⟨1, one_mem _, (one_smul _ _).symm⟩
    have hnOff : ¬ Off B P.1 := fun h => hnOut ((hOut P.1 hmax).2 h)
    exact hM g hg.2 (hloc P.1 hmax hnOff hg)
  · obtain ⟨K, hK⟩ := nil_max Λ.R
    obtain ⟨NK, hNK, hc⟩ := hLft.cont K
    have hone' : ∀ g ∈ Gal D.F, g ∈ Gal NK → rt g = 1 := fun g hg hgN => by
      ext a b
      have := hc g hg hgN a b
      rw [hK, Ideal.mem_bot, Matrix.sub_apply, sub_eq_zero] at this
      exact this
    exact { prime := Fact.out
            tr := hTR
            fin := hfin
            loc := inferInstance
            char := hchar
            hom := fun g hg h hh => adjointMatrix_mul hLft.gh hg hh
            one := adjointMatrix_of_eq_one hone (by rw [inv_one]; exact hone)
            sm := ⟨NK, hNK, fun g hg hgN => adjointMatrix_of_eq_one (hone' g hg hgN)
              (hone' g⁻¹ (inv_mem hg) (inv_mem hgN))⟩
            cyc := hcyc
            reps := hOk.reps
            ne := hOk.ne
            ell := hOk.ell
            unr := fun P hP hO g hg => adjointMatrix_of_eq_one (hine' P hP hO g hg) (hine' P hP hO g⁻¹ (inv_mem hg))
            conj := hOk.conj }

end LiftMonotoneNilpotent
end FramedDeformation

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace GlobalDataDescent

theorem le_of_tower₁₁ {L L' : Fld} (h : FieldTower₃ L L') : L ≤ L' := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => obtain ⟨d, hd⟩ := hs; exact ih.trans hd.2.2.2.1

theorem plusSubfield_mono₂ {L L' : Fld} (h : L ≤ L') : kp L ≤ kp L' := inf_le_inf_right _ h

theorem conj_mem {c : G} (K : Fld) (hc : GreenbergWilesCohomology.Conj c) : c ∈ Gal (kp K) := by
  have h1 : c ∈ (IntermediateField.fixedField (Subgroup.closure {c | GreenbergWilesCohomology.Conj c})).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact (IntermediateField.mem_fixedField_iff _ _).1 hx c (Subgroup.subset_closure hc)
  exact IntermediateField.fixingSubgroup_le inf_le_right h1

theorem conj_of {K : Fld} {v : InfinitePlace (kp K)} {c : G} (h : WeilDeligneTheory.IsConjAt (kp K) v c) : GreenbergWilesCohomology.Conj c := by
  obtain ⟨φ, -, hφ⟩ := h
  exact ⟨φ, hφ⟩

theorem gal_iff {L L' : Fld} (hL : CM (kp L) L) (hL' : CM (kp L') L') (hle : L ≤ L') {c : G}
    (hc : GreenbergWilesCohomology.Conj c) {g : G} (hg : g ∈ Gal (kp L')) : g ∈ Gal L' ↔ g ∈ Gal L := by
  refine ⟨fun h => Gal_anti hle h, fun h => ?_⟩
  by_contra hn
  have hcg : c * g ∈ Gal L' := hL'.two c (conj_mem L' hc) g hg (hL'.cx c hc) hn
  have : c ∈ Gal L := by
    have e : c = (c * g) * g⁻¹ := by group
    rw [e]; exact mul_mem (Gal_anti hle hcg) (inv_mem h)
  exact hL.cx c hc this

section
variable {m : ℕ}

theorem gHom_of_mem_gal_iff {pol : Prop} {L L' : Fld} {H : Subgroup G} {A : Type} [CommRing A] {a : G → A}
    {r : G → BlockMatrix₃ m A} (h : IsBlockInducedHom pol L H a r) (hi : ∀ g ∈ H, g ∈ Gal L' ↔ g ∈ Gal L) : IsBlockInducedHom pol L' H a r :=
  ⟨h.hom, h.one, fun g hg hL => h.ev g hg ((hi g hg).1 hL), fun g hg hL => h.od g hg (fun h' => hL ((hi g hg).2 h')),
    h.orth⟩

theorem gHom_of_le {pol : Prop} {L : Fld} {H H' : Subgroup G} {A : Type} [CommRing A] {a : G → A}
    {r : G → BlockMatrix₃ m A} (h : IsBlockInducedHom pol L H a r) (hH : H' ≤ H) : IsBlockInducedHom pol L H' a r :=
  ⟨fun x hx y hy => h.hom x (hH hx) y (hH hy), h.one, fun g hg => h.ev g (hH hg), fun g hg => h.od g (hH hg),
    fun hp g hg => h.orth hp g (hH hg)⟩

theorem splitSymmetricForm_map_ringHom {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) : (SplitSymmetricForm m A).map φ = SplitSymmetricForm m B := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [SplitSymmetricForm, Matrix.one_apply]

theorem gHom_of_map_eq₂ {pol : Prop} {L : Fld} {H : Subgroup G} {A B : Type} [CommRing A] [CommRing B]
    (φ : A →+* B) (hφ : Function.Injective φ) {a : G → A} {b : G → B} {r : G → BlockMatrix₃ m A} {R : G → BlockMatrix₃ m B}
    (h : IsBlockInducedHom pol L H b R) (hr : ∀ g ∈ H, (r g).map φ = R g) (ha : ∀ g ∈ H, φ (a g) = b g) :
    IsBlockInducedHom pol L H a r := by
  have inj : Function.Injective fun M : BlockMatrix₃ m A => M.map φ := Matrix.map_injective hφ
  refine ⟨fun x hx y hy => inj ?_, inj ?_, fun g hg hL => ⟨?_, ?_⟩, fun g hg hL => ⟨?_, ?_⟩, fun hp g hg => inj ?_⟩
  · simp only [Matrix.map_mul, hr x hx, hr y hy, hr _ (mul_mem hx hy), h.hom x hx y hy]
  · simp only [hr 1 (one_mem _), h.one, Matrix.map_one φ (map_zero φ) (map_one φ)]
  · ext i j; apply hφ; have := congrFun (congrFun (hr g hg) (Sum.inl i)) (Sum.inr j)
    have h2 := congrFun (congrFun (h.ev g hg hL).1 i) j
    simp only [Matrix.map_apply, Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.zero_apply] at this h2 ⊢
    rw [this, h2, map_zero]
  · ext i j; apply hφ; have := congrFun (congrFun (hr g hg) (Sum.inr i)) (Sum.inl j)
    have h2 := congrFun (congrFun (h.ev g hg hL).2 i) j
    simp only [Matrix.map_apply, Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.zero_apply] at this h2 ⊢
    rw [this, h2, map_zero]
  · ext i j; apply hφ; have := congrFun (congrFun (hr g hg) (Sum.inl i)) (Sum.inl j)
    have h2 := congrFun (congrFun (h.od g hg hL).1 i) j
    simp only [Matrix.map_apply, Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.zero_apply] at this h2 ⊢
    rw [this, h2, map_zero]
  · ext i j; apply hφ; have := congrFun (congrFun (hr g hg) (Sum.inr i)) (Sum.inr j)
    have h2 := congrFun (congrFun (h.od g hg hL).2 i) j
    simp only [Matrix.map_apply, Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.zero_apply] at this h2 ⊢
    rw [this, h2, map_zero]
  · simp only [Matrix.map_mul, Matrix.transpose_map, hr g hg, splitSymmetricForm_map_ringHom, Matrix.map_smul' _ _ _ (map_mul φ), ha g hg]
    exact h.orth hp g hg
end

end GlobalDataDescent
end FramedDeformation
end
end
