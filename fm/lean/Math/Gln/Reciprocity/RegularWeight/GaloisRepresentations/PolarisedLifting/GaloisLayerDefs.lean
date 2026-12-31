import Gln.Reciprocity.RegularWeight.GaloisCohomology.PoitouTate.CohomologyModPrimePower
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.Defs
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

def AgreesOn₂ {E : Cf l} (H : Subgroup G) (r : G → BlockMatrix₃ m (OE E)) (R : G → BlockMatrix₃ m (Ql l)) : Prop :=
  ∀ g ∈ H, (r g).map ((↑) : OE E → Ql l) = R g
def CyclotomicTowerGroup (l : ℕ) (L : Fld) : Subgroup G := Gal L ⊓ ⨅ n : ℕ, Gal (cyc (l ^ n))
def RegSet (L : Fld) (R' : G → BlockMatrix₃ m (Ql l)) : Set G :=
  {h | h ∈ CyclotomicTowerGroup l L ∧ (R' h).toBlocks₁₁.charpoly.Separable}
structure Pair (pol : Prop) (L : Fld) (B : Finset ℕ) (a : G → Ql l) (R R' : G → BlockMatrix₃ m (Ql l)) : Prop where
  pos : 0 < m
  fd : Fd L
  ell : l ∈ B
  gh : IsBlockInducedHom pol L (Gal (kp L)) a R
  gh' : IsBlockInducedHom pol L (Gal (kp L)) a R'
  sym : pol → ∀ c, GreenbergWilesCohomology.Conj c → a c = 1
  rat : ∃ E : Cf l, FiniteDimensional ℚ_[l] E ∧ ∀ g ∈ Gal (kp L), a g ∈ OE E ∧ ∀ i j,
    R g i j ∈ OE E ∧ R' g i j ∈ OE E
  cont : ∀ ε > (0 : ℝ), ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal (kp L), g ∈ Gal N → ∀ i j,
    ‖(R g - 1) i j‖ ≤ ε ∧ ‖(R' g - 1) i j‖ ≤ ε
  cong : ∀ g ∈ Gal (kp L), ∀ i j, ‖R g i j - R' g i j‖ < 1
  unr : ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ g ∈ Ine P ⊓ Gal (kp L), R g = 1 ∧ R' g = 1
  big : Submodule.span (Ql l) ((fun h => (R h).toBlocks₁₁) '' RegSet L R') = ⊤
  big' : Submodule.span (Ql l) ((fun h => (R' h).toBlocks₁₁) '' RegSet L R') = ⊤
def InertiallyConjugateAwayFromEll (L : Fld) (B : Finset ℕ) (R R' : G → BlockMatrix₃ m (Ql l)) : Prop :=
  ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → (l : Zb) ∉ P →
    (∃ (X : GL (Fin m) (Ql l)) (N : Fld), FiniteDimensional ℚ N ∧ ∀ g ∈ Ine P ⊓ Gal L ⊓ Gal N,
      (R g).toBlocks₁₁ * X.val = X.val * (R' g).toBlocks₁₁) ∧
    ∀ N : Fld, FiniteDimensional ℚ N → ∀ X : Matrix (Fin m) (Fin m) (Ql l),
      (∀ g ∈ Dec P ⊓ Gal L ⊓ Gal N, X * (R' g).toBlocks₁₁ = eps l g • ((R' g).toBlocks₁₁ * X)) → X = 0
abbrev BlockLocalCondition (l : ℕ) [Fact l.Prime] (m : ℕ) : Type := Fld → Ideal Zb → (G → BlockMatrix₃ m (Ql l)) → Prop
def BlockLocalCondition.Inv (C : BlockLocalCondition l m) (pol : Prop) : Prop := ∀ k P (σ σ' : G → BlockMatrix₃ m (Ql l)) (α : BlockMatrix₃ m (Ql l)),
  IsIdentityComponentMultiplierOne pol α → IsUnit α → (∀ g ∈ AutomorphyLiftingStatement.loc k P, σ' g * α = α * σ g) →
  (∀ g ∈ AutomorphyLiftingStatement.loc k P, ∀ i j, ‖σ' g i j‖ ≤ 1) → C k P σ → C k P σ'
def LocalConditionAtPrime (pol : Prop) (L : Fld) (a : G → Ql l) (R R' : G → BlockMatrix₃ m (Ql l)) (C : BlockLocalCondition l m) (tp : Fld → ℕ) : Prop :=
  ∀ c : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ L' : Fld, FieldTower₃ L L' → Fd L' →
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
def omR (m : ℕ) (pol : Prop) : ℕ := if pol then m * (m + 1) / 2 else m ^ 2

namespace T
def Scal : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) (ι : Type) [Fintype ι] (n : ι → ℕ)
  (ρ : ∀ i, G → Matrix (Fin (n i)) (Fin (n i)) (Ql l)), FiniteDimensional ℚ_[l] E → FiniteDimensional ℚ L →
  (∀ i, IsHom (Gal L) (ρ i) ∧ ρ i 1 = 1 ∧ ContinuousOn (ρ i) (Gal L) ∧ (∀ g ∈ Gal L, ∀ s t, ρ i g s t ∈ OE E) ∧
    Submodule.span (Ql l) (ρ i '' Gal L) = ⊤) →
  ∃ σ ∈ Gal L, (∀ i, ∃ z : Ql l, ρ i σ = z • 1) ∧ ∀ j : ℕ, 0 < j → eps l σ ^ j ≠ 1
def Realise : Prop := ∀ (p : ℕ) (L M : Fld) (Γ₁ Γ₀ : Type) [Group Γ₁] [Group Γ₀] [Finite Γ₁]
  (π : Γ₁ →* Γ₀) (σ : G → Γ₀), p.Prime → Fd L → FiniteDimensional ℚ M → GalOver (kp L) M → L ≤ M →
  AutomorphyLiftingStatement.cyc (4 * p) ≤ M → Function.Surjective π → IsPGroup p π.ker → IsHom (Gal (kp L)) σ →
  (∀ g ∈ Gal (kp L), σ g = 1 ↔ g ∈ Gal M) → (∀ γ, ∃ g ∈ Gal (kp L), σ g = γ) →
  (∀ c, GreenbergWilesCohomology.Conj c → ∃ γ, π γ = σ c ∧ γ * γ = 1) →
  ∃ (L' : Fld) (ψ : G → Γ₁), FieldTower₃ L L' ∧ Fd L' ∧ LinearlyDisjointFromGalois (kp L) (kp L') M ∧ IsHom (Gal (kp L')) ψ ∧
    Sm (Gal (kp L')) ψ ∧ (∀ g ∈ Gal (kp L'), π (ψ g) = σ g) ∧ ∀ γ, ∃ g ∈ Gal (kp L'), ψ g = γ
def PathEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (pol : Prop) (L : Fld) (B : Finset ℕ) (a : G → Ql l)
  (R R' : G → BlockMatrix₃ m (Ql l)), Pair pol L B a R R' → ∃ (x : Ql l) (a₀ : ℕ), x ≠ 0 ∧ ‖x‖ < 1 ∧
  (∀ g ∈ Gal (kp L), ∀ i j, ‖R g i j - R' g i j‖ ≤ ‖x‖ ^ 2) ∧
  ∀ (N : ℕ) (Y : Fld), FiniteDimensional ℚ Y → GalOver (kp L) Y →
  ∃ (L' M : Fld) (N₀ : ℕ) (E₁ : Cf l), FieldTower₃ L L' ∧ Fd L' ∧ LinearlyDisjointFromGalois (kp L) (kp L') Y ∧ FiniteDimensional ℚ M ∧
    GalOver (kp L') M ∧ L' ≤ M ∧ FiniteDimensional ℚ_[l] E₁ ∧ x ∈ E₁ ∧
    (∀ g ∈ Gal M, ∀ i j, ‖(R g - 1) i j‖ ≤ ‖x‖ ^ N ∧ ‖(R' g - 1) i j‖ ≤ ‖x‖ ^ N) ∧
    ∀ L'' : Fld, L' ≤ L'' → Fd L'' → LinearlyDisjointFromGalois (kp L') (kp L'') M →
    ∃ (u : ℕ) (h : Fin u → G) (σ₀ : G), 0 < u ∧ (∀ i, h i ∈ CyclotomicTowerGroup l L'') ∧ σ₀ ∈ Gal L'' ∧
      (∀ g ∈ Gal L'', σ₀ * g * σ₀⁻¹ * g⁻¹ ∈ Gal M) ∧
      (∀ i, ∀ g ∈ Gal M, ‖x‖ ^ a₀ ≤ ‖(R' (h i * g)).toBlocks₁₁.charpoly.discr‖) ∧
      Submodule.span (Ql l) ((fun g => (R g).toBlocks₁₁) '' CyclotomicTowerGroup l L'') = ⊤ ∧
      Submodule.span (Ql l) ((fun g => (R' g).toBlocks₁₁) '' CyclotomicTowerGroup l L'') = ⊤ ∧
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

def GTop : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (pol : Prop) (L : Fld) (B : Finset ℕ) (a : G → Ql l)
  (R R' : G → BlockMatrix₃ m (Ql l)) (C : BlockLocalCondition l m) (tp : Fld → ℕ) (Y Z : Fld), Pair pol L B a R R' → InertiallyConjugateAwayFromEll L B R R' →
  C.Inv pol → LocalConditionAtPrime pol L a R R' C tp → FiniteDimensional ℚ Y → GalOver (kp L) Y → FiniteDimensional ℚ Z →
  ∃ (L' M : Fld) (u : ℕ) (h : Fin u → G) (δ : ℝ), FieldTower₃ L L' ∧ Fd L' ∧ LinearlyDisjointFromGalois (kp L) (kp L') Y ∧
    (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → AutomorphyLiftingStatement.loc (kp L') P ≤ Gal L' ⊓ Gal Z) ∧
    FiniteDimensional ℚ M ∧ (∀ i, h i ∈ CyclotomicTowerGroup l L') ∧ 0 < δ ∧
    Submodule.span (Ql l) ((fun g => (R g).toBlocks₁₁) '' CyclotomicTowerGroup l L') = ⊤ ∧
    Submodule.span (Ql l) ((fun g => (R' g).toBlocks₁₁) '' CyclotomicTowerGroup l L') = ⊤ ∧
    ∀ E₁ : Cf l, FiniteDimensional ℚ_[l] E₁ → ∃ (E : Cf l) (D : GlobalLiftingData l E m) (r : G → BlockMatrix₃ m (OE E)),
      E₁ ≤ E ∧ D.pol = pol ∧ D.F = kp L' ∧ D.L = L' ∧ D.Ok ∧ (∀ g ∈ Gal (kp L'), (D.a g : Ql l) = a g) ∧
      AgreesOn₂ (Gal (kp L')) D.R' R' ∧ AgreesOn₂ (Gal (kp L')) r R ∧
      (∀ P : Ideal Zb, P.IsMaximal → (GreenbergWilesCohomology.Out D.F D.T P ↔ Off B P)) ∧
      (∀ y : Pt D.R₀, y ∈ V D.R₀ D.J ↔
        ∀ P : D.T, (l : Zb) ∈ P.1 → C L' P.1 fun g => (D.ρ (Sum.inl P) g).map y) ∧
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
end T
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l}

def GenM (H : Subgroup G) (ρ : G → Matrix (Fin m) (Fin m) (Ql l)) : Prop :=
  ∀ X : Matrix (Fin m) (Fin m) (Ql l), (∀ g ∈ H, X * ρ g = eps l g • (ρ g * X)) → X = 0
def BothBlocksGeneric (pol : Prop) (H : Subgroup G) (σ : G → BlockMatrix₃ m (OE E)) : Prop :=
  GenM H (fun g => (σ g).toBlocks₁₁.map ((↑) : OE E → Ql l)) ∧
    (¬ pol → GenM H fun g => (σ g).toBlocks₂₂.map ((↑) : OE E → Ql l))
def OneMod {A ι : Type} [CommRing A] [Fintype ι] [DecidableEq ι] (H : Subgroup G) (𝔞 : Ideal A)
    (σ : G → Matrix ι ι A) : Prop := ∀ g ∈ H, ∀ s t, (σ g - 1) s t ∈ 𝔞
abbrev GlobalLiftingData.PlacesAboveResidueChar₂ (D : GlobalLiftingData l E m) : Type := {P : D.T // (l : Zb) ∈ P.1}
def GlobalLiftingData.AtL (D : GlobalLiftingData l E m) (Rp : CompleteNoetherianLocalAlgebra E) (ρ : D.PlacesAboveResidueChar₂ → G → BlockMatrix₃ m Rp.R) (f : Rp.R →ₐ[OE E] D.R₀.R) : Prop :=
  IsLoc D.pol D.L D.a D.R' (fun P : D.PlacesAboveResidueChar₂ => AutomorphyLiftingStatement.loc D.L P.1.1) Rp ρ ∧
    ∀ P : D.PlacesAboveResidueChar₂, ∀ g ∈ AutomorphyLiftingStatement.loc D.L P.1.1, (ρ P g).map f = D.ρ (Sum.inl P.1) g
def GlobalLiftingData.dim (D : GlobalLiftingData l E m) (dp : ℕ) : ℕ :=
  dp + Nat.card (Omg m D.pol) * Nat.card {P : D.T // (l : Zb) ∉ P.1} + omR m D.pol * Module.finrank ℚ D.F

namespace T
def LocEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (pol : Prop) (L : Fld) (a : G → OE E)
  (r₀ : G → BlockMatrix₃ m (OE E)) (ι : Type) [Fintype ι] (D : ι → Subgroup G), FiniteDimensional ℚ_[l] E →
  (∀ v, Good l (D v) ∧ IsIntegralLift pol L a r₀ (D v) r₀) → ∃ R₀ ρ, IsLoc pol L a r₀ D R₀ ρ
def TanBd : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) (Rp : CompleteNoetherianLocalAlgebra E) ρ f
  (Jp : Ideal Rp.R) (dp : ℕ) (y : OPt D.R₀), D.Ok → D.AtL Rp ρ f →
  (∀ P : D.T, (l : Zb) ∉ P.1 → OneMod (AutomorphyLiftingStatement.loc D.F P.1) (maximalIdealExtension E (OE E)) D.R' ∧
    BothBlocksGeneric D.pol (AutomorphyLiftingStatement.loc D.F P.1) fun g => (D.ρ (Sum.inl P) g).map y) →
  TanLe Jp dp (y.comp f) → TanLe (Jp.map f) (D.dim dp) y
def ElemPath : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (E : Cf l) (x : Ql l) (g : Matrix (Fin m) (Fin m) (Ql l)),
  x ≠ 0 → x ∈ E → (∀ i j, g i j ∈ E) → g.det = 1 → ∃ (e : ℕ) (u v : Matrix (Fin m) (Fin m) (Polynomial (Ql l))),
    u * v = 1 ∧ u.map (Polynomial.eval 0) = 1 ∧ u.map (Polynomial.eval x) = g ∧
    ∀ i j n, (l : Ql l) ^ e * (u i j).coeff n ∈ OE E ∧ (l : Ql l) ^ e * (v i j).coeff n ∈ OE E
def LinPath : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (E : Cf l) (k : Fld) (P : Ideal Zb) (B : CompleteNoetherianLocalAlgebra E) (t : B.R)
  (x z : OE E) (ρ ρ' : G → Matrix (Fin m) (Fin m) (OE E)), FiniteDimensional ℚ_[l] E → FiniteDimensional ℚ k →
  P.IsMaximal → ‖(x : Ql l)‖ < 1 → x ≠ 0 → t ∈ maximalIdeal B.R →
  (∀ σ ∈ ({ρ, ρ'} : Set _), IsHom (AutomorphyLiftingStatement.loc k P) σ ∧ σ 1 = 1 ∧ OneMod (AutomorphyLiftingStatement.loc k P) (Ideal.span {z * x}) σ ∧
    ∀ ε > (0 : ℝ), ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ AutomorphyLiftingStatement.loc k P, g ∈ Gal N → ∀ i j,
      ‖((σ g - 1) i j : Ql l)‖ ≤ ε) →
  (∀ g ∈ Ine P ⊓ Gal k, ρ g = ρ' g) →
  ∃ σ : G → Matrix (Fin m) (Fin m) B.R, IsHom (AutomorphyLiftingStatement.loc k P) σ ∧ σ 1 = 1 ∧
    OneMod (AutomorphyLiftingStatement.loc k P) (Ideal.span {algebraMap _ B.R z} ⊓ maximalIdeal B.R) σ ∧
    (∀ K : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ OneMod (AutomorphyLiftingStatement.loc k P ⊓ Gal N) (maximalIdeal B.R ^ K) σ) ∧
    ∀ b : OPt B, (b t = 0 → ∀ g ∈ AutomorphyLiftingStatement.loc k P, (σ g).map b = ρ' g) ∧
      (b t = x → ∀ g ∈ AutomorphyLiftingStatement.loc k P, (σ g).map b = ρ g)
def OffFam : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (pol : Prop) (L : Fld) (B : Finset ℕ) (a : G → Ql l)
  (R R' : G → BlockMatrix₃ m (Ql l)) (x : Ql l) (c : ℕ), Pair pol L B a R R' → InertiallyConjugateAwayFromEll L B R R' → x ≠ 0 → ‖x‖ < 1 →
  (∀ g ∈ Gal (kp L), ∀ i j, ‖R g i j - R' g i j‖ ≤ ‖x‖ ^ 2) →
  ∃ (N : Fld) (E₁ : Cf l), FiniteDimensional ℚ N ∧ FiniteDimensional ℚ_[l] E₁ ∧
    ∀ E : Cf l, E₁ ≤ E → FiniteDimensional ℚ_[l] E → ∀ (F' L' : Fld) (P : Ideal Zb) (x' : OE E) (a' : G → OE E)
      (r r' : G → BlockMatrix₃ m (OE E)) (A : CompleteNoetherianLocalAlgebra E) (t : A.R), FiniteDimensional ℚ F' → kp L ≤ F' → L ≤ L' →
      P.IsMaximal → ¬ Off B P → (l : Zb) ∉ P → AutomorphyLiftingStatement.loc F' P ≤ Gal L' ⊓ Gal N → (x' : Ql l) = x →
      (∀ g ∈ Gal F', (a' g : Ql l) = a g) → AgreesOn₂ (Gal F') r R → AgreesOn₂ (Gal F') r' R' → t ∈ maximalIdeal A.R →
      BothBlocksGeneric pol (AutomorphyLiftingStatement.loc F' P) r' ∧ ∃ σ : G → BlockMatrix₃ m A.R, IsContinuousLift pol L' a' r' (AutomorphyLiftingStatement.loc F' P) A σ ∧
        OneMod (AutomorphyLiftingStatement.loc F' P) (Ideal.span {(l : A.R) ^ c}) σ ∧ ∀ b : OPt A,
          (b t = 0 → ∀ g ∈ AutomorphyLiftingStatement.loc F' P, (σ g).map b = r' g) ∧
          (b t = x' → BothBlocksGeneric pol (AutomorphyLiftingStatement.loc F' P) (fun g => (σ g).map b) ∧ ∀ g ∈ Ine P ⊓ Gal F', (σ g).map b = r g)
def ChainEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) (ϖ x : OE E) (c N dp : ℕ)
  (r : G → BlockMatrix₃ m (OE E)) (A Λ : CompleteNoetherianLocalAlgebra E) (t : A.R) (j : Λ.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R) (a₀ a₁ : OPt A)
  (rt : G → BlockMatrix₃ m Λ.R) (x₀ : D.R₀.R →ₐ[OE E] Λ.R) (y₀ y₁ : OPt D.R₀) (Rp : CompleteNoetherianLocalAlgebra E) ρ f (Jp : Ideal Rp.R),
  D.Ok → Unif ϖ → 0 < c → x ≠ 0 → ϖ ^ c * x ∣ ϖ ^ N → IsDisc A t → a₀ t = x → a₁ t = 0 →
  FiniteRingPathData D ϖ N r A Λ j a₀ a₁ rt → (∀ P : D.T, ∀ g ∈ AutomorphyLiftingStatement.loc D.F P.1, rt g = 1) →
  (∀ v, ∀ g ∈ dgp D.F D.T D.c v, (D.ρ v g).map x₀ = rt g ∧ (D.ρ v g).map y₀ = D.R' g ∧
    (D.ρ v g).map y₁ = r g) →
  D.AtL Rp ρ f → D.J = Jp.map f → TanLe Jp dp (y₀.comp f) →
  (∃ (B : CompleteNoetherianLocalAlgebra E) (φ : Rp.R →ₐ[OE E] B.R) (b b' : OPt B), IsDomain B.R ∧ Jp ≤ RingHom.ker φ ∧
    (∀ P, OneMod (AutomorphyLiftingStatement.loc D.L P.1.1) (spanAlgebraMapPow ϖ c B.R) fun g => (ρ P g).map φ) ∧
    b.comp φ = y₀.comp f ∧ b'.comp φ = y₁.comp f) →
  (∀ P : D.T, (l : Zb) ∉ P.1 → BothBlocksGeneric D.pol (AutomorphyLiftingStatement.loc D.F P.1) D.R' ∧
    ∃ σ : G → BlockMatrix₃ m A.R, IsContinuousLift D.pol D.L D.a D.R' (AutomorphyLiftingStatement.loc D.F P.1) A σ ∧
      OneMod (AutomorphyLiftingStatement.loc D.F P.1) (Ideal.span {algebraMap _ A.R (ϖ ^ c * x)}) σ ∧
      (∀ g ∈ AutomorphyLiftingStatement.loc D.F P.1, (σ g).map a₁ = D.R' g) ∧
      BothBlocksGeneric D.pol (AutomorphyLiftingStatement.loc D.F P.1) (fun g => (σ g).map a₀) ∧ ∀ g ∈ Ine P.1 ⊓ Gal D.F, (σ g).map a₀ = r g) →
  TanLe D.J (D.dim dp) y₀ ∧ Chain ϖ c N D.J (D.dim dp) (j.comp x₀) (y₀, a₀) (y₁, a₁)
end T
end FramedDeformation
end
end
