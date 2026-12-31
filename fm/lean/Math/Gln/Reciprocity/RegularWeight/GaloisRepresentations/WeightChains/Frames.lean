import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeightChains.ChainFromStartPoint
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.DualBlock
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.FiniteOrbits
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.TameRelation
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.LieAlgebraBasis
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace TwWSt1

structure Frm (l : ℕ) [Fact l.Prime] (n₀ mC : ℕ) (ι : Type) (E : Cf l) (Ks : ℕ) : Type 1 where
  W : Type
  Pw : W → Ideal Zb
  j : W → Qb →+* Ql l
  H : W → Subgroup (PadicHodge.Γ l)
  C : W → Fin n₀ → PadicHodge.LRep l mC
  S : W → Fin Ks → SemistableCompatibility.WeightChangeStepData l n₀ mC
  X : W → Fin (Ks + 1) → Rep (n₀ * mC) (Ol l)
  cw : G
  w : ι → Bool → W
  δ : ι → Bool → G
  kk : ι → Bool → Fld
  β : ι → Bool → GL (Fin (n₀ * mC)) (OE E)
  β₁ : ι → Bool → GL (Fin (n₀ * mC)) (OE E)

def PointDiagonalBlocksConjugate {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {ι : Type} (L' : Fld) (P : ι → Ideal Zb) (Rp : CompleteNoetherianLocalAlgebra E)
    (ρ : ι → G → BlockMatrix₃ m Rp.R) (δ : ι → Bool → G) (β : ι → Bool → GL (Fin m) (OE E)) (X : ι → Bool → Rep m (Ol l))
    (y : OPt Rp) : Prop :=
  ∀ i, ∀ g ∈ AutomorphyLiftingStatement.loc L' (P i),
    ((ρ i g).map y).toBlocks₁₁.map ((↑) : OE E → Ql l) * (β i true).val.map ((↑) : OE E → Ql l) =
      (β i true).val.map ((↑) : OE E → Ql l) * (gen (X i true) ((δ i true)⁻¹ * g * δ i true)).val ∧
    ((ρ i g).map y).toBlocks₂₂.map ((↑) : OE E → Ql l) * (β i false).val.map ((↑) : OE E → Ql l) =
      (β i false).val.map ((↑) : OE E → Ql l) * (gen (X i false) ((δ i false)⁻¹ * g * δ i false)).val

def BlocksConjugateModel {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {ι : Type} (L' : Fld) (P : ι → Ideal Zb) (r₀ : G → BlockMatrix₃ m (OE E))
    (δ : ι → Bool → G) (β : ι → Bool → GL (Fin m) (OE E)) (σ : Rep m (Ol l)) : Prop :=
  ∀ i, ∀ g ∈ AutomorphyLiftingStatement.loc L' (P i),
    (r₀ g).toBlocks₁₁.map ((↑) : OE E → Ql l) * (β i true).val.map ((↑) : OE E → Ql l) =
      (β i true).val.map ((↑) : OE E → Ql l) * (gen σ ((δ i true)⁻¹ * g * δ i true)).val ∧
    (r₀ g).toBlocks₂₂.map ((↑) : OE E → Ql l) * (β i false).val.map ((↑) : OE E → Ql l) =
      (β i false).val.map ((↑) : OE E → Ql l) * (gen σ ((δ i false)⁻¹ * g * δ i false)).val

def FamAt {l : ℕ} [Fact l.Prime] {m : ℕ} (E : Cf l) {ι : Type} (𝒞 : LocalRepCondition l m) (kk : ι → Bool → Fld)
    (Q : ι → Bool → Ideal Zb) (c : ℕ) (σ₀ σ₁ : ι → Bool → Rep m (Ol l)) : Prop :=
  ∃ (B : CompleteNoetherianLocalAlgebra E) (b b' : OPt B) (s : ι → Bool → Rep m B.R), IsDomain B.R ∧ ∀ i t,
    IsHom (AutomorphyLiftingStatement.loc (kk i t) (Q i t)) (s i t) ∧ Cont (AutomorphyLiftingStatement.loc (kk i t) (Q i t)) (maximalIdeal B.R) (s i t) ∧
    (∀ g ∈ AutomorphyLiftingStatement.loc (kk i t) (Q i t), ∀ a a', ((s i t g).val - 1) a a' ∈ Ideal.span {(l : B.R) ^ c}) ∧
    IsPt (AutomorphyLiftingStatement.loc (kk i t) (Q i t)) (s i t) (b.pt : B.R →+* Ql l) (σ₀ i t) ∧
    IsPt (AutomorphyLiftingStatement.loc (kk i t) (Q i t)) (s i t) (b'.pt : B.R →+* Ql l) (σ₁ i t) ∧
    ∀ (z : Pt B) σ, IsPt (AutomorphyLiftingStatement.loc (kk i t) (Q i t)) (s i t) (z : B.R →+* Ql l) σ → 𝒞 (kk i t) (Q i t) σ

def blockEmbedding₂ {l : ℕ} [Fact l.Prime] {n₀ mC : ℕ} {ι : Type} {E : Cf l} {Ks : ℕ} (F : Frm l n₀ mC ι E Ks) (i : ι) (s : Bool) :
    Qb →+* Ql l :=
  (F.j (F.w i s)).comp (((if s then F.δ i s else F.cw * F.δ i s)⁻¹ : G) : Qb →+* Qb)

def plQ {l : ℕ} [Fact l.Prime] {n₀ mC : ℕ} {ι : Type} {E : Cf l} {Ks : ℕ} (F : Frm l n₀ mC ι E Ks) (P : ι → Ideal Zb)
    (i : ι) (s : Bool) : Ideal Zb :=
  if s then P i else F.cw • P i

def Ok {l : ℕ} [Fact l.Prime] {n₀ mC : ℕ} {ι : Type} [Fintype ι] {E : Cf l} {Ks : ℕ} (F : Frm l n₀ mC ι E Ks)
    (L L' : Fld) (B : Finset ℕ) (a : G → Ql l) (r r' : G → BlockMatrix₃ (n₀ * mC) (Ql l)) (R R' : Rep (n₀ * mC) (Ol l)) (ν ν' : HodgeTateWeightFamily l)
    (𝒞 : LocalRepCondition l (n₀ * mC)) (c c₁ : ℕ) (P : ι → Ideal Zb) (a₀ : G → OE E) (rE rE' : G → BlockMatrix₃ (n₀ * mC) (OE E)) (Rp : CompleteNoetherianLocalAlgebra E)
    (ρ : ι → G → BlockMatrix₃ (n₀ * mC) Rp.R) (y₀ y₁ : OPt Rp) : Prop :=
  (Pair False L B a r r' ∧ Ext L r R ∧ Ext L r' R' ∧ IsRep (Gal L) R ∧ 𝒞.Inv ∧ 𝒞.Tr ∧ 𝒞.Cut ∧
    LiftChainLocalSteps.HodgeTateGaloisInvariant L ν ∧ LiftChainLocalSteps.HodgeTateGaloisInvariant L ν' ∧ FieldTower₃ L L' ∧ Fd L' ∧ FiniteDimensional ℚ_[l] E ∧
    (∀ i, (P i).IsMaximal ∧ (l : Zb) ∈ P i ∧ AutomorphyLiftingStatement.loc (kp L') (P i) ≤ Gal L') ∧
    (∀ i j, Same (kp L') (P i) (P j) → i = j) ∧
    (∀ P' : Ideal Zb, P'.IsMaximal → (l : Zb) ∈ P' → ∃ i, Same (kp L') (P i) P') ∧
    (∀ g ∈ Gal (kp L'), (a₀ g : Ql l) = a g) ∧ AgreesOn₂ (Gal (kp L')) rE r ∧ AgreesOn₂ (Gal (kp L')) rE' r' ∧
    IsLoc False L' a₀ rE' (fun i => AutomorphyLiftingStatement.loc L' (P i)) Rp ρ ∧
    ∀ i, ∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), (ρ i g).map y₀ = rE' g ∧ (ρ i g).map y₁ = rE g) ∧
  c = c₁ + 2 ∧ F.cw ∈ Gal (kp L') ∧ F.cw ∉ Gal L' ∧
  (∀ w, (F.Pw w).IsMaximal ∧ (l : Zb) ∈ F.Pw w ∧ PadicHodge.Ind (F.j w) (F.Pw w) ∧ F.H w ≤ PadicHodge.localGaloisComap (F.j w) L (F.Pw w) ∧
    SemistableCompatibility.LocalWeightChangeData (F.H w) (F.C w) c Ks (F.S w)) ∧
  (∀ w, (∀ k : Fin Ks, k.val = 0 → SemistableCompatibility.Real (F.j w) (F.H w) (F.X w 0) ((F.S w k).pt (F.C w) 0)) ∧
    ∀ k : Fin Ks, SemistableCompatibility.Real (F.j w) (F.H w) (F.X w k.succ) ((F.S w k).pt (F.C w) 1)) ∧
  (∀ w δ, (∀ k : Fin Ks, k.val = 0 → Finset.univ.val.map ((F.S w k).wt 0 δ) = ν' ((δ : Ql l →+* Ql l).comp (F.j w))) ∧
    (∀ k : Fin Ks, k.val + 1 = Ks → Finset.univ.val.map ((F.S w k).wt 1 δ) = ν ((δ : Ql l →+* Ql l).comp (F.j w))) ∧
    ∀ (k k' : Fin Ks), k'.val = k.val + 1 →
      Finset.univ.val.map ((F.S w k').wt 0 δ) = Finset.univ.val.map ((F.S w k).wt 1 δ)) ∧
  (∀ (T : Type) [Fintype T] (v : T → F.W) (γ : T → G) (P₀ : Ideal Zb) (N : Fld), FiniteDimensional ℚ N →
    P₀.IsMaximal → (l : Zb) ∈ P₀ → (∀ t, F.Pw (v t) = γ t • P₀) → ∃ g ∈ Dec P₀ ⊓ Gal N,
      (∀ i : ℕ, 0 < i → eps l g ^ i ≠ 1) ∧ ∀ t s, ∃ lam : Fin (n₀ * mC) → Ql l,
        (gen (F.X (v t) s) (γ t * g * (γ t)⁻¹)).val.charpoly = ∏ a, (Polynomial.X - Polynomial.C (lam a)) ∧
        (∀ a b (e : ℤ), |e| ≤ 2 * (n₀ * mC) + 2 → (a ≠ b ∨ e ≠ 0) → lam a ≠ eps l g ^ e * lam b) ∧
        ∀ a t' x, (gen (F.X (v t') s) (γ t' * g * (γ t')⁻¹)).val.charpoly.IsRoot x →
          lam a * x ∉ Set.range (algebraMap ℚ_[l] (Ql l))) ∧
  (∀ i s, P i = F.δ i s • F.Pw (F.w i s) ∧ (if s then F.δ i s else F.cw * F.δ i s) ∈ Gal L ∧
    PadicHodge.localGaloisComap (blockEmbedding₂ F i s) L' (plQ F P i s) ≤ F.H (F.w i s) ∧
    PeriodModule.Big (F.H (F.w i s) ⊓ PadicHodge.localGaloisComap (blockEmbedding₂ F i s) L' (plQ F P i s)) E ∧ (∀ (k : Fin Ks) a, (F.S (F.w i s) k).bθ a ∈ E) ∧
    (∀ (k : Fin Ks) i', (F.S (F.w i s) k).β i' ∈ E) ∧
    FiniteDimensional ℚ (F.kk i s) ∧ ∀ g, g ∈ Gal (F.kk i s) ↔ F.δ i s * g * (F.δ i s)⁻¹ ∈ Gal L') ∧
  (∃ d : ℕ, ‖(l : Ql l)‖ ^ d ≤ ‖(l : Ql l)‖ ^ 2 * ‖(l : Ql l)‖ ^ c₁ ∧
    ∀ i s (k : Fin Ks), PeriodModule.StepCongruentAtDepth (F.S (F.w i s) k) (F.C (F.w i s)) (PadicHodge.localGaloisComap (blockEmbedding₂ F i s) L' (plQ F P i s)) E d) ∧
  BlocksConjugateModel L' P rE' F.δ F.β R' ∧ BlocksConjugateModel L' P rE F.δ F.β₁ R ∧
  (∀ i s a b, ((F.β₁ i s).val - (F.β i s).val) a b ∈ maximalIdeal (OE E)) ∧
  FamAt E 𝒞 F.kk (fun i s => F.Pw (F.w i s)) c (fun _ _ => R') (fun i s => F.X (F.w i s) 0) ∧
  FamAt E 𝒞 F.kk (fun i s => F.Pw (F.w i s)) c (fun i s => F.X (F.w i s) (Fin.last Ks)) (fun _ _ => R) ∧
  (∀ i s, ∀ σ ∈ insert R' (Set.range (F.X (F.w i s))), IsRep (AutomorphyLiftingStatement.loc (F.kk i s) (F.Pw (F.w i s))) σ ∧
    𝒞 (F.kk i s) (F.Pw (F.w i s)) σ ∧ 𝒞.TanAt (F.kk i s) (F.Pw (F.w i s)) σ
      (PerfectRingCohomology.deg l (F.kk i s) (F.Pw (F.w i s)) * (n₀ * mC * (n₀ * mC - 1) / 2))) ∧
  ∀ i s (k : Fin (Ks + 1)), ∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), ∃ M : Matrix (Fin (n₀ * mC)) (Fin (n₀ * mC)) (OE E),
    M.map ((↑) : OE E → Ql l) * (F.β i s).val.map ((↑) : OE E → Ql l) =
      (F.β i s).val.map ((↑) : OE E → Ql l) * (gen (F.X (F.w i s) k) ((F.δ i s)⁻¹ * g * F.δ i s)).val ∧
    ∀ a b, (M - 1) a b ∈ Ideal.span {(l : OE E) ^ (c₁ + 1)}

def StepPointsExist : Prop := ∀ (l : ℕ) [Fact l.Prime] (n₀ mC : ℕ) (ι : Type) [Fintype ι] (E : Cf l) (Ks : ℕ) (F : Frm l n₀ mC ι E Ks)
  (L L' : Fld) (B : Finset ℕ) (a : G → Ql l) (r r' : G → BlockMatrix₃ (n₀ * mC) (Ql l)) (R R' : Rep (n₀ * mC) (Ol l)) (ν ν' : HodgeTateWeightFamily l)
  (𝒞 : LocalRepCondition l (n₀ * mC)) (c c₁ : ℕ) (P : ι → Ideal Zb) (a₀ : G → OE E) (rE rE' : G → BlockMatrix₃ (n₀ * mC) (OE E)) (Rp : CompleteNoetherianLocalAlgebra E)
  (ρ : ι → G → BlockMatrix₃ (n₀ * mC) Rp.R) (y₀ y₁ : OPt Rp), Ok F L L' B a r r' R R' ν ν' 𝒞 c c₁ P a₀ rE rE' Rp ρ y₀ y₁ →
  ∀ k : Fin (Ks + 1), ∃ y : OPt Rp, PointDiagonalBlocksConjugate L' P Rp ρ F.δ F.β (fun i s => F.X (F.w i s) k) y ∧
    ∀ i, ∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), ∀ s t, ((ρ i g).map y - 1) s t ∈ Ideal.span {(l : OE E) ^ c₁}
def TangentBoundsAtStepPoints : Prop := ∀ (l : ℕ) [Fact l.Prime] (n₀ mC : ℕ) (ι : Type) [Fintype ι] (E : Cf l) (Ks : ℕ) (F : Frm l n₀ mC ι E Ks)
  (L L' : Fld) (B : Finset ℕ) (a : G → Ql l) (r r' : G → BlockMatrix₃ (n₀ * mC) (Ql l)) (R R' : Rep (n₀ * mC) (Ol l)) (ν ν' : HodgeTateWeightFamily l)
  (𝒞 : LocalRepCondition l (n₀ * mC)) (c c₁ : ℕ) (P : ι → Ideal Zb) (a₀ : G → OE E) (rE rE' : G → BlockMatrix₃ (n₀ * mC) (OE E)) (Rp : CompleteNoetherianLocalAlgebra E)
  (ρ : ι → G → BlockMatrix₃ (n₀ * mC) Rp.R) (y₀ y₁ : OPt Rp), Ok F L L' B a r r' R R' ν ν' 𝒞 c c₁ P a₀ rE rE' Rp ρ y₀ y₁ →
  TwWSt.BlkTan L' P Rp ρ 𝒞 (fun i => PerfectRingCohomology.deg l L' (P i) * (n₀ * mC * (n₀ * mC - 1) / 2)) y₀ ∧
  ∀ (k : Fin (Ks + 1)) (y : OPt Rp), PointDiagonalBlocksConjugate L' P Rp ρ F.δ F.β (fun i s => F.X (F.w i s) k) y →
    TwWSt.BlkTan L' P Rp ρ 𝒞 (fun i => PerfectRingCohomology.deg l L' (P i) * (n₀ * mC * (n₀ * mC - 1) / 2)) y
def EndFamilies : Prop := ∀ (l : ℕ) [Fact l.Prime] (n₀ mC : ℕ) (ι : Type) [Fintype ι] (E : Cf l) (Ks : ℕ) (F : Frm l n₀ mC ι E Ks)
  (L L' : Fld) (B : Finset ℕ) (a : G → Ql l) (r r' : G → BlockMatrix₃ (n₀ * mC) (Ql l)) (R R' : Rep (n₀ * mC) (Ol l)) (ν ν' : HodgeTateWeightFamily l)
  (𝒞 : LocalRepCondition l (n₀ * mC)) (c c₁ : ℕ) (P : ι → Ideal Zb) (a₀ : G → OE E) (rE rE' : G → BlockMatrix₃ (n₀ * mC) (OE E)) (Rp : CompleteNoetherianLocalAlgebra E)
  (ρ : ι → G → BlockMatrix₃ (n₀ * mC) Rp.R) (y₀ y₁ : OPt Rp), Ok F L L' B a r r' R R' ν ν' 𝒞 c c₁ P a₀ rE rE' Rp ρ y₀ y₁ →
  ∀ J : Ideal Rp.R, (∀ y : Pt Rp, y ∈ V Rp J ↔ ∀ i, 𝒞.up2 L' (P i) fun g => (ρ i g).map y) →
  (∀ y : OPt Rp, PointDiagonalBlocksConjugate L' P Rp ρ F.δ F.β (fun i s => F.X (F.w i s) 0) y →
    LiftChainLocalSteps.FamilyJoiningPoints Rp ρ (fun i => AutomorphyLiftingStatement.loc L' (P i)) J c₁ y₀ y) ∧
  ∀ y : OPt Rp, PointDiagonalBlocksConjugate L' P Rp ρ F.δ F.β (fun i s => F.X (F.w i s) (Fin.last Ks)) y →
    LiftChainLocalSteps.FamilyJoiningPoints Rp ρ (fun i => AutomorphyLiftingStatement.loc L' (P i)) J c₁ y y₁
def LocalStepsAtModelBlocks : Prop := ∀ (l : ℕ) [Fact l.Prime] (n₀ mC : ℕ) (ι : Type) [Fintype ι] (E : Cf l) (Ks : ℕ) (F : Frm l n₀ mC ι E Ks)
  (L L' : Fld) (B : Finset ℕ) (a : G → Ql l) (r r' : G → BlockMatrix₃ (n₀ * mC) (Ql l)) (R R' : Rep (n₀ * mC) (Ol l)) (ν ν' : HodgeTateWeightFamily l)
  (𝒞 : LocalRepCondition l (n₀ * mC)) (c c₁ : ℕ) (P : ι → Ideal Zb) (a₀ : G → OE E) (rE rE' : G → BlockMatrix₃ (n₀ * mC) (OE E)) (Rp : CompleteNoetherianLocalAlgebra E)
  (ρ : ι → G → BlockMatrix₃ (n₀ * mC) Rp.R) (y₀ y₁ : OPt Rp), Ok F L L' B a r r' R R' ν ν' 𝒞 c c₁ P a₀ rE rE' Rp ρ y₀ y₁ →
  ∀ yk : Fin (Ks + 1) → OPt Rp, (∀ k, PointDiagonalBlocksConjugate L' P Rp ρ F.δ F.β (fun i s => F.X (F.w i s) k) (yk k)) →
    LiftChainLocalSteps.StepsLoc L' P Rp ρ c₁ Ks yk ν ν'

def FrmEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (n₀ mC : ℕ) (L : Fld) (B : Finset ℕ) (a : G → Ql l)
  (r r' : G → BlockMatrix₃ (n₀ * mC) (Ql l)) (R R' : Rep (n₀ * mC) (Ol l)) (ν ν' : HodgeTateWeightFamily l) (𝒞 : LocalRepCondition l (n₀ * mC)),
  Pair False L B a r r' → Ext L r R → Ext L r' R' → IsRep (Gal L) R → 𝒞.Inv → 𝒞.Tr → 𝒞.Cut →
  SemistableCompatibility.WeightChangeHypothesisAtL L R' R ν' ν 𝒞 → LiftChainLocalSteps.HodgeTateGaloisInvariant L ν → LiftChainLocalSteps.HodgeTateGaloisInvariant L ν' → @PeriodModule.StepCongruentOnDeepGroups l _ →
  ∃ Ks : ℕ, ∀ (c₁ : ℕ) (N₀ : Fld), FiniteDimensional ℚ N₀ → ∃ Nf : Fld, FiniteDimensional ℚ Nf ∧
    Gal Nf ≤ Gal N₀ ∧ ∀ L' : Fld, FieldTower₃ L L' → Fd L' → ∀ E₀ : Cf l, FiniteDimensional ℚ_[l] E₀ →
    ∃ E₁ : Cf l, FiniteDimensional ℚ_[l] E₁ ∧ E₀ ≤ E₁ ∧ ∀ E : Cf l, E₁ ≤ E → FiniteDimensional ℚ_[l] E →
    ∀ (ι : Type) [Fintype ι] (P : ι → Ideal Zb) (a₀ : G → OE E) (rE rE' : G → BlockMatrix₃ (n₀ * mC) (OE E)) (Rp : CompleteNoetherianLocalAlgebra E)
      (ρ : ι → G → BlockMatrix₃ (n₀ * mC) Rp.R) (y₀ y₁ : OPt Rp),
      (∀ i, (P i).IsMaximal ∧ (l : Zb) ∈ P i ∧ AutomorphyLiftingStatement.loc (kp L') (P i) ≤ Gal L' ⊓ Gal Nf) →
      (∀ i j, Same (kp L') (P i) (P j) → i = j) →
      (∀ P' : Ideal Zb, P'.IsMaximal → (l : Zb) ∈ P' → ∃ i, Same (kp L') (P i) P') →
      (∀ g ∈ Gal (kp L'), (a₀ g : Ql l) = a g) → AgreesOn₂ (Gal (kp L')) rE r → AgreesOn₂ (Gal (kp L')) rE' r' →
      IsLoc False L' a₀ rE' (fun i => AutomorphyLiftingStatement.loc L' (P i)) Rp ρ →
      (∀ i, ∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), (ρ i g).map y₀ = rE' g ∧ (ρ i g).map y₁ = rE g) →
      ∃ F : Frm l n₀ mC ι E Ks, Ok F L L' B a r r' R R' ν ν' 𝒞 (c₁ + 2) c₁ P a₀ rE rE' Rp ρ y₀ y₁

theorem stepPointsAndFamilies_of (hRdy : ∀ (l : ℕ) [Fact l.Prime], @PeriodModule.StepCongruentOnDeepGroups l _) (hX : FrmEx) (hM : StepPointsExist) (hTn : TangentBoundsAtStepPoints) (hF : EndFamilies) (hS : LocalStepsAtModelBlocks) : TwWSt.StepPointsAndFamilies := by
  intro l _ n₀ mC L B a r r' R R' ν ν' 𝒞 hPr hE hE' hR hInv hTr hCut hAt hν hν'
  obtain ⟨Ks, hK⟩ := hX l n₀ mC L B a r r' R R' ν ν' 𝒞 hPr hE hE' hR hInv hTr hCut hAt hν hν' (hRdy l)
  refine ⟨Ks, fun c₁ N₀ fN₀ => ?_⟩
  obtain ⟨Nf, fNf, hNf, hL⟩ := hK c₁ N₀ fN₀
  refine ⟨Nf, fNf, hNf, fun L' hT hFd E₀ fE₀ => ?_⟩
  obtain ⟨E₁, fE₁, hle, hE1⟩ := hL L' hT hFd E₀ fE₀
  refine ⟨E₁, fE₁, hle, fun E hE1E fE ι _ P a₀ rE rE' Rp ρ y₀ y₁ hPi hd hcov ha hr hr' hloc hy J hJV => ?_⟩
  obtain ⟨F, hOk⟩ := hE1 E hE1E fE ι P a₀ rE rE' Rp ρ y₀ y₁ hPi hd hcov ha hr hr' hloc hy
  choose yk hyk using hM l n₀ mC ι E Ks F L L' B a r r' R R' ν ν' 𝒞 _ c₁ P a₀ rE rE' Rp ρ y₀ y₁ hOk
  have ht := hTn l n₀ mC ι E Ks F L L' B a r r' R R' ν ν' 𝒞 _ c₁ P a₀ rE rE' Rp ρ y₀ y₁ hOk
  have hf := hF l n₀ mC ι E Ks F L L' B a r r' R R' ν ν' 𝒞 _ c₁ P a₀ rE rE' Rp ρ y₀ y₁ hOk J hJV
  exact ⟨yk, ht.1, fun k => ht.2 k (yk k) (hyk k).1, hf.1 _ (hyk 0).1, hf.2 _ (hyk _).1,
    hS l n₀ mC ι E Ks F L L' B a r r' R R' ν ν' 𝒞 _ c₁ P a₀ rE rE' Rp ρ y₀ y₁ hOk yk fun k => (hyk k).1, fun k => (hyk k).2⟩

end TwWSt1
end FramedDeformation
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace ConjugateFieldTransport

theorem mem_fld {k : Fld} {x : Qb} (h : ∀ g ∈ Gal k, g x = x) : x ∈ k := by
  have e := InfiniteGalois.fixedField_fixingSubgroup k
  rw [← e]
  exact fun g => h g.1 g.2

theorem map_mem {k k' : Fld} {δ : G} (hk : ∀ g, g ∈ Gal k ↔ δ * g * δ⁻¹ ∈ Gal k') {a : Qb} (ha : a ∈ k) :
    δ a ∈ k' := by
  refine mem_fld fun h hh => ?_
  have h1 : δ⁻¹ * h * δ ∈ Gal k := (hk _).2 (by simpa [mul_assoc] using hh)
  have h2 : (δ⁻¹ * h * δ) a = a := h1 ⟨a, ha⟩
  have h3 : δ ((δ⁻¹ * h * δ) a) = h (δ a) := by simp [AlgEquiv.mul_apply]
  rw [← h3, h2]

theorem map_mem' {k k' : Fld} {δ : G} (hk : ∀ g, g ∈ Gal k ↔ δ * g * δ⁻¹ ∈ Gal k') {a : Qb} (ha : a ∈ k') :
    δ⁻¹ a ∈ k :=
  map_mem (δ := δ⁻¹) (fun g => by rw [hk]; simp [mul_assoc]) ha

theorem mem_smul {P : Ideal Zb} {δ : G} {x : Zb} : x ∈ δ • P ↔ δ⁻¹ • x ∈ P :=
  Ideal.mem_pointwise_smul_iff_inv_smul_mem

theorem induces_smul {l : ℕ} [Fact l.Prime] {P : Ideal Zb} {j : Qb →+* Ql l} (δ : G) (h : Induces j P) :
    Induces (j.comp ((δ⁻¹ : G) : Qb →+* Qb)) (δ • P) := by
  intro x
  rw [mem_smul, h]
  rfl

theorem large_mv {l : ℕ} [Fact l.Prime] {E : Cf l} {k k' : Fld} {δ : G} {P : Ideal Zb}
    (hk : ∀ g, g ∈ Gal k ↔ δ * g * δ⁻¹ ∈ Gal k') (h : Large E k' (δ • P)) : Large E k P := by
  intro j hj a ha
  have e := h _ (induces_smul δ hj) (δ a) (map_mem hk ha)
  simpa using e

def restrictToFieldHom {k k' : Fld} (δ : G) (hk : ∀ g, g ∈ Gal k ↔ δ * g * δ⁻¹ ∈ Gal k') : k →+* k' :=
  RingHom.codRestrict (((δ : Qb →+* Qb)).comp (k.val : k →+* Qb)) k' fun a => map_mem hk a.2

theorem restrictToFieldHom_val {k k' : Fld} (δ : G) (hk : ∀ g, g ∈ Gal k ↔ δ * g * δ⁻¹ ∈ Gal k') (a : k) :
    ((restrictToFieldHom δ hk a : k') : Qb) = δ a := rfl

theorem deg_mv {l : ℕ} [Fact l.Prime] {k k' : Fld} {δ : G} {P : Ideal Zb}
    (hk : ∀ g, g ∈ Gal k ↔ δ * g * δ⁻¹ ∈ Gal k') : PerfectRingCohomology.deg l k P = PerfectRingCohomology.deg l k' (δ • P) := by
  unfold PerfectRingCohomology.deg
  have hinj : Function.Injective fun τ' : k' →+* Ql l => τ'.comp (restrictToFieldHom δ hk) := by
    intro τ₁ τ₂ e
    ext b
    have hb : b = restrictToFieldHom δ hk ⟨δ⁻¹ b, map_mem' hk b.2⟩ := by
      apply Subtype.ext; rw [restrictToFieldHom_val]; simp
    rw [hb]
    exact congrArg (fun τ : k →+* Ql l => τ ⟨δ⁻¹ b, map_mem' hk b.2⟩) e
  have hset : PerfectRingCohomology.Emb l k P = (fun τ' : k' →+* Ql l => τ'.comp (restrictToFieldHom δ hk)) '' PerfectRingCohomology.Emb l k' (δ • P) := by
    ext τ
    constructor
    · rintro ⟨j, hj, hτ⟩
      refine ⟨(j.comp ((δ⁻¹ : G) : Qb →+* Qb)).comp (k'.val : k' →+* Qb),
        ⟨j.comp ((δ⁻¹ : G) : Qb →+* Qb), induces_smul δ hj, fun a => rfl⟩, ?_⟩
      ext a
      simp [restrictToFieldHom_val, hτ]
    · rintro ⟨τ', ⟨j', hj', hτ'⟩, rfl⟩
      have hj : Induces (j'.comp ((δ : G) : Qb →+* Qb)) P := by
        have e := induces_smul δ⁻¹ hj'
        simpa [inv_smul_smul] using e
      refine ⟨j'.comp ((δ : G) : Qb →+* Qb), hj, fun a => ?_⟩
      show j' (δ a) = τ' (restrictToFieldHom δ hk a)
      rw [← hτ']
      rfl
  rw [hset, Set.ncard_image_of_injective _ hinj]

end ConjugateFieldTransport
end FramedDeformation
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace UniversalLiftTransport
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l}

def gA (A : Type) [CommRing A] [Algebra (OE E) A] (X : GL (Fin m) (OE E)) : GL (Fin m) A :=
  Matrix.GeneralLinearGroup.map (algebraMap (OE E) A) X

theorem glBaseChange_inv (A : Type) [CommRing A] [Algebra (OE E) A] (X : GL (Fin m) (OE E)) :
    gA A X⁻¹ = (gA A X)⁻¹ := map_inv _ _

theorem map_gA_eq_gA {A B : Type} [CommRing A] [Algebra (OE E) A] [CommRing B] [Algebra (OE E) B] (f : A →ₐ[OE E] B)
    (X : GL (Fin m) (OE E)) : Matrix.GeneralLinearGroup.map (f : A →+* B) (gA A X) = gA B X := by
  apply Units.ext
  show ((X : Matrix (Fin m) (Fin m) (OE E)).map (algebraMap (OE E) A)).map f =
    (X : Matrix (Fin m) (Fin m) (OE E)).map (algebraMap (OE E) B)
  rw [Matrix.map_map]
  congr 1
  funext o
  exact f.commutes o

theorem ent_conj {A : Type} [CommRing A] (I : Ideal A) (X Y D : Matrix (Fin m) (Fin m) A) (h : ∀ i j, D i j ∈ I)
    (i j : Fin m) : (X * D * Y) i j ∈ I := by
  simp only [Matrix.mul_apply]
  exact Ideal.sum_mem _ fun b _ => Ideal.mul_mem_right _ _ (Ideal.sum_mem _ fun c _ => Ideal.mul_mem_left _ _ (h c b))

theorem lift_conj {A : Type} [CommRing A] [Algebra (OE E) A] {H H' : Subgroup G} {𝔞 : Ideal A} {ρ : Rep m A}
    (ε : G) (hH : ∀ g ∈ H, ε * g * ε⁻¹ ∈ H') (X : GL (Fin m) (OE E)) (h : IsLift E H' (fun _ => 1) 𝔞 ρ) :
    IsLift E H (fun _ => 1) 𝔞 (fun g => gA A X * ρ (ε * g * ε⁻¹) * (gA A X)⁻¹) := by
  refine ⟨fun a ha b hb => ?_, fun N => ?_, fun g hg i j => ?_⟩
  · have e : ε * (a * b) * ε⁻¹ = (ε * a * ε⁻¹) * (ε * b * ε⁻¹) := by group
    show gA A X * ρ (ε * (a * b) * ε⁻¹) * (gA A X)⁻¹ =
      (gA A X * ρ (ε * a * ε⁻¹) * (gA A X)⁻¹) * (gA A X * ρ (ε * b * ε⁻¹) * (gA A X)⁻¹)
    rw [e, h.hom _ (hH a ha) _ (hH b hb)]
    group
  · obtain ⟨U, hU, hU'⟩ := h.cont N
    refine ⟨(fun g => ε * g * ε⁻¹) ⁻¹' U, ?_, fun g hg hgH i j => ?_⟩
    · have hc : Continuous fun g : G => ε * g * ε⁻¹ := by fun_prop
      exact hc.continuousAt.preimage_mem_nhds (by simpa using hU)
    · have h1 := hU' _ hg (hH g hgH)
      show ((gA A X * ρ (ε * g * ε⁻¹) * (gA A X)⁻¹ : GL (Fin m) A).val - 1) i j ∈ 𝔞 ^ N
      rw [Units.val_mul, Units.val_mul]
      exact MaximalIdealLiftMaps.conj_mem (𝔞 ^ N) (gA A X) _ h1 i j
  · choose O hO using fun a b => h.red _ (hH g hg) a b
    refine ⟨((X : Matrix (Fin m) (Fin m) (OE E)) * Matrix.of O *
      ((X⁻¹ : GL (Fin m) (OE E)) : Matrix (Fin m) (Fin m) (OE E))) i j, ?_, ?_⟩
    · have hD : ∀ a b, ((ρ (ε * g * ε⁻¹)).val - (Matrix.of O).map (algebraMap (OE E) A)) a b ∈ 𝔞 :=
        fun a b => by simpa using (hO a b).1
      have key : ((gA A X * ρ (ε * g * ε⁻¹) * (gA A X)⁻¹ : GL (Fin m) A) : Matrix (Fin m) (Fin m) A) -
          ((X : Matrix (Fin m) (Fin m) (OE E)) * Matrix.of O *
            ((X⁻¹ : GL (Fin m) (OE E)) : Matrix (Fin m) (Fin m) (OE E))).map (algebraMap (OE E) A) =
          (gA A X : Matrix (Fin m) (Fin m) A) * ((ρ (ε * g * ε⁻¹)).val - (Matrix.of O).map (algebraMap (OE E) A)) *
            (((gA A X)⁻¹ : GL (Fin m) A) : Matrix (Fin m) (Fin m) A) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Units.val_mul, Units.val_mul, Matrix.map_mul, Matrix.map_mul,
          ← glBaseChange_inv]
        rfl
      have h2 := ent_conj 𝔞 (gA A X : Matrix (Fin m) (Fin m) A)
        (((gA A X)⁻¹ : GL (Fin m) A) : Matrix (Fin m) (Fin m) A) _ hD i j
      rw [← key, Matrix.sub_apply, Matrix.map_apply] at h2
      exact h2
    · have hrs : (Matrix.of O).map (rs E) = 1 := by
        ext a b
        simpa using (hO a b).2
      have h3 : ((X : Matrix (Fin m) (Fin m) (OE E)) * Matrix.of O *
          ((X⁻¹ : GL (Fin m) (OE E)) : Matrix (Fin m) (Fin m) (OE E))).map (rs E) = 1 := by
        rw [Matrix.map_mul, Matrix.map_mul, hrs, Matrix.mul_one, ← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel,
          Units.val_one]
        simp
      have e := congrFun (congrFun h3 i) j
      simpa using e

theorem loc_mv {k k' : Fld} {δ : G} {P : Ideal Zb} (hk : ∀ g, g ∈ Gal k ↔ δ * g * δ⁻¹ ∈ Gal k') {g : G}
    (hg : g ∈ AutomorphyLiftingStatement.loc k P) : δ * g * δ⁻¹ ∈ AutomorphyLiftingStatement.loc k' (δ • P) := by
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hg
  refine Subgroup.mem_inf.2 ⟨?_, (hk g).1 h2⟩
  have h3 : g • P = P := MulAction.mem_stabilizer_iff.1 h1
  show (δ * g * δ⁻¹) • δ • P = δ • P
  rw [mul_smul, mul_smul, inv_smul_smul, h3]

theorem loc_mv' {k k' : Fld} {δ : G} {P : Ideal Zb} (hk : ∀ g, g ∈ Gal k ↔ δ * g * δ⁻¹ ∈ Gal k') {g : G}
    (hg : g ∈ AutomorphyLiftingStatement.loc k' (δ • P)) : δ⁻¹ * g * δ ∈ AutomorphyLiftingStatement.loc k P :=
  ConjugationPushforward.mem_conj rfl hk hg

theorem push_conj {A B : Type} [CommRing A] [Algebra (OE E) A] [CommRing B] [Algebra (OE E) B] (f : A →ₐ[OE E] B)
    (X : GL (Fin m) (OE E)) (M : GL (Fin m) A) :
    Matrix.GeneralLinearGroup.map (f : A →+* B) (gA A X * M * (gA A X)⁻¹) =
      gA B X * Matrix.GeneralLinearGroup.map (f : A →+* B) M * (gA B X)⁻¹ := by
  rw [map_mul, map_mul, map_inv, map_gA_eq_gA]

theorem univ_mv {k k' : Fld} {δ : G} {P : Ideal Zb} (hk : ∀ g, g ∈ Gal k ↔ δ * g * δ⁻¹ ∈ Gal k')
    (β : GL (Fin m) (OE E)) {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep m R.R} (h : IsUniv E (AutomorphyLiftingStatement.loc k' (δ • P)) (fun _ => 1) R ρ) :
    IsUniv E (AutomorphyLiftingStatement.loc k P) (fun _ => 1) R (fun g => gA R.R β⁻¹ * ρ (δ * g * δ⁻¹) * (gA R.R β⁻¹)⁻¹) := by
  refine ⟨lift_conj δ (fun g hg => loc_mv hk hg) β⁻¹ h.1, fun A σ hσ => ?_⟩
  have hσ' := lift_conj (A := A.R) δ⁻¹ (fun g hg => by simpa using loc_mv' hk hg) β hσ
  obtain ⟨f, hf, huniq⟩ := h.2 A _ hσ'
  refine ⟨f, fun g hg => ?_, fun f' hf' => huniq f' fun g' hg' => ?_⟩
  · have e := hf _ (loc_mv hk hg)
    unfold push at e ⊢
    rw [push_conj, e, glBaseChange_inv]
    have hg2 : δ⁻¹ * (δ * g * δ⁻¹) * δ⁻¹⁻¹ = g := by group
    rw [hg2]
    group
  · have e := hf' _ (loc_mv' hk hg')
    unfold push at e ⊢
    rw [push_conj, glBaseChange_inv] at e
    have hg'' : δ * (δ⁻¹ * g' * δ) * δ⁻¹ = g' := by group
    rw [hg''] at e
    rw [inv_inv, ← e]
    group

theorem localSituation_mv {k k' : Fld} {δ : G} {P : Ideal Zb} (hk : ∀ g, g ∈ Gal k ↔ δ * g * δ⁻¹ ∈ Gal k')
    (fk : FiniteDimensional ℚ k) (β : GL (Fin m) (OE E)) {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep m R.R}
    (h : PerfectRingCohomology.UniversalLiftingRingData k' (δ • P) E (fun _ => 1) R ρ) :
    PerfectRingCohomology.UniversalLiftingRingData k P E (fun _ => 1) R (fun g => gA R.R β⁻¹ * ρ (δ * g * δ⁻¹) * (gA R.R β⁻¹)⁻¹) :=
  ⟨⟨fk, by simpa using AcTrA.smul_max δ⁻¹ h.at'.2.1, by simpa using AcTrA.smul_nat δ⁻¹ l h.at'.2.2⟩, h.fd,
    ConjugateFieldTransport.large_mv hk h.large, univ_mv hk β h.univ⟩

end UniversalLiftTransport
end FramedDeformation
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation.UniversalLiftTransport

noncomputable section
namespace FramedDeformation
namespace TangentTransport
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l}

def gO (β : GL (Fin m) (OE E)) : GL (Fin m) (Ol l) := Matrix.GeneralLinearGroup.map (LocalLiftingRing.coefficientRingInclusion₂ E) β

theorem map_conj_glBaseChange (β : GL (Fin m) (OE E)) (M : GL (Fin m) (Ol l)) :
    Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) (gO β * M * (gO β)⁻¹) =
      gA (Ql l) β * Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) M * (gA (Ql l) β)⁻¹ := by
  rw [map_mul, map_mul, map_inv]
  have e : Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) (gO β) = gA (Ql l) β := by
    apply Units.ext
    show ((β : Matrix (Fin m) (Fin m) (OE E)).map (LocalLiftingRing.coefficientRingInclusion₂ E)).map (algebraMap (Ol l) (Ql l)) =
      (β : Matrix (Fin m) (Fin m) (OE E)).map (algebraMap (OE E) (Ql l))
    rw [Matrix.map_map]
    rfl
  rw [e]

theorem glBaseChange_val (β : GL (Fin m) (OE E)) :
    ((gA (Ql l) β : GL (Fin m) (Ql l)) : Matrix (Fin m) (Fin m) (Ql l)) =
      (β : Matrix (Fin m) (Fin m) (OE E)).map ((↑) : OE E → Ql l) := rfl

theorem tanMv (C : LocalRepCondition l m) (hTr : C.Tr) (hInv : C.Inv) {k k' : Fld} {δ : G} {P : Ideal Zb}
    (hk : ∀ g, g ∈ Gal k ↔ δ * g * δ⁻¹ ∈ Gal k') (fk : FiniteDimensional ℚ k) (fk' : FiniteDimensional ℚ k')
    (β : GL (Fin m) (OE E)) {σ σ' : Rep m (Ol l)}
    (hσ : ∀ g ∈ AutomorphyLiftingStatement.loc k' (δ • P), (gen σ' g).val * (β : Matrix (Fin m) (Fin m) (OE E)).map ((↑) : OE E → Ql l) =
      (β : Matrix (Fin m) (Fin m) (OE E)).map ((↑) : OE E → Ql l) * (gen σ (δ⁻¹ * g * δ)).val)
    {t : ℕ} (hT : C.TanAt k P σ t) : TwWSt.TangentBoundOverField E C k' (δ • P) σ' t := by
  intro R ρ I y hS hI hy
  have hS₀ := localSituation_mv hk fk β hS
  have hσ2 : ∀ g ∈ AutomorphyLiftingStatement.loc k' (δ • P), gen σ' g = gA (Ql l) β * gen σ (δ⁻¹ * g * δ) * (gA (Ql l) β)⁻¹ := by
    intro g hg
    have e1 : gen σ' g * gA (Ql l) β = gA (Ql l) β * gen σ (δ⁻¹ * g * δ) :=
      Units.ext (by rw [Units.val_mul, Units.val_mul, glBaseChange_val]; exact hσ g hg)
    exact eq_mul_inv_of_mul_eq e1
  refine hT E R _ I y hS₀ (fun x σ₀ hx => ?_) (fun g hg => ?_)
  ·
    have hx1 : IsPt (AutomorphyLiftingStatement.loc k' (δ • P)) ρ (x : R.R →+* Ql l) (fun g => gO β * σ₀ (δ⁻¹ * g * δ) * (gO β)⁻¹) := by
      intro g hg
      have e := hx _ (loc_mv' hk hg)
      unfold push at e ⊢
      rw [push_conj, glBaseChange_inv] at e
      have hg'' : δ * (δ⁻¹ * g * δ) * δ⁻¹ = g := by group
      rw [hg''] at e
      unfold gen
      rw [map_conj_glBaseChange, ← gen, ← e]
      group
    rw [hI x _ hx1]
    constructor
    · intro hC
      have h1 := hTr δ⁻¹ k' k (δ • P) (fun g => gO β * σ₀ (δ⁻¹ * g * δ) * (gO β)⁻¹)
        (fun g => gO β * σ₀ g * (gO β)⁻¹) fk' fk (fun g => by rw [hk]; simp [mul_assoc])
        (fun g _ => by simp [mul_assoc]) hC
      rw [inv_smul_smul] at h1
      refine hInv k P _ _ ⟨(gA (Ql l) β)⁻¹, fun h _ => ?_⟩ h1
      unfold gen
      rw [map_conj_glBaseChange]
      group
    · intro hC
      have h1 := hTr δ k k' P σ₀ (fun g => σ₀ (δ⁻¹ * g * δ)) fk fk' hk
        (fun g _ => by simp [mul_assoc]) hC
      refine hInv k' (δ • P) _ _ ⟨gA (Ql l) β, fun h _ => ?_⟩ h1
      unfold gen
      rw [map_conj_glBaseChange]
  · show (Matrix.GeneralLinearGroup.map ((y : R.R →+* Ql l))
      (gA R.R β⁻¹ * ρ (δ * g * δ⁻¹) * (gA R.R β⁻¹)⁻¹)) = gen σ g
    rw [push_conj, glBaseChange_inv]
    have e := hy _ (loc_mv hk hg)
    unfold push at e
    rw [e, hσ2 _ (loc_mv hk hg)]
    have hg2 : δ⁻¹ * (δ * g * δ⁻¹) * δ = g := by group
    rw [hg2]
    group

end TangentTransport
end FramedDeformation
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation.UniversalLiftTransport

noncomputable section
namespace FramedDeformation
namespace TangentBlockPoints
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l}

theorem pt_blk₁ {Rp : CompleteNoetherianLocalAlgebra E} (M : BlockMatrix₃ m Rp.R) (y : OPt Rp) :
    (M.map y.pt).toBlocks₁₁ = (M.map y).toBlocks₁₁.map ((↑) : OE E → Ql l) := by
  ext i j; rfl

theorem pt_blk₂ {Rp : CompleteNoetherianLocalAlgebra E} (M : BlockMatrix₃ m Rp.R) (y : OPt Rp) :
    (M.map y.pt).toBlocks₂₂ = (M.map y).toBlocks₂₂.map ((↑) : OE E → Ql l) := by
  ext i j; rfl

theorem tanBlk (C : LocalRepCondition l m) (hTr : C.Tr) (hInv : C.Inv) {k L' : Fld} {δ : G} {Pw Q : Ideal Zb} (hQ : Q = δ • Pw)
    (hk : ∀ g, g ∈ Gal k ↔ δ * g * δ⁻¹ ∈ Gal L') (fk : FiniteDimensional ℚ k) (fL : FiniteDimensional ℚ L')
    (β : GL (Fin m) (OE E)) (X : Rep m (Ol l)) (M : G → Matrix (Fin m) (Fin m) (OE E))
    (hM : ∀ g ∈ AutomorphyLiftingStatement.loc L' Q, (M g).map ((↑) : OE E → Ql l) * (β : Matrix (Fin m) (Fin m) (OE E)).map ((↑) : OE E → Ql l) =
      (β : Matrix (Fin m) (Fin m) (OE E)).map ((↑) : OE E → Ql l) * (gen X (δ⁻¹ * g * δ)).val) (K : ℕ)
    (hT : C.TanAt k Pw X (PerfectRingCohomology.deg l k Pw * K)) :
    ∃ σ : Rep m (Ol l), (∀ g ∈ AutomorphyLiftingStatement.loc L' Q, (gen σ g).val = (M g).map ((↑) : OE E → Ql l)) ∧
      TwWSt.TangentBoundOverField E C L' Q σ (PerfectRingCohomology.deg l L' Q * K) := by
  subst hQ
  have hgen : ∀ g, gen (fun g => TangentTransport.gO β * X (δ⁻¹ * g * δ) * (TangentTransport.gO β)⁻¹) g =
      gA (Ql l) β * gen X (δ⁻¹ * g * δ) * (gA (Ql l) β)⁻¹ := fun g => TangentTransport.map_conj_glBaseChange β _
  have hval : ∀ g ∈ AutomorphyLiftingStatement.loc L' (δ • Pw), (gen (fun g => TangentTransport.gO β * X (δ⁻¹ * g * δ) * (TangentTransport.gO β)⁻¹) g).val *
      (β : Matrix (Fin m) (Fin m) (OE E)).map ((↑) : OE E → Ql l) =
      (β : Matrix (Fin m) (Fin m) (OE E)).map ((↑) : OE E → Ql l) * (gen X (δ⁻¹ * g * δ)).val := by
    intro g _
    rw [hgen, ← TangentTransport.glBaseChange_val, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel_right]
  refine ⟨fun g => TangentTransport.gO β * X (δ⁻¹ * g * δ) * (TangentTransport.gO β)⁻¹, fun g hg => ?_, ?_⟩
  · have e1 := hval g hg
    rw [← hM g hg] at e1
    have hu : IsUnit ((β : Matrix (Fin m) (Fin m) (OE E)).map ((↑) : OE E → Ql l)) := by
      rw [← TangentTransport.glBaseChange_val]; exact (gA (Ql l) β).isUnit
    exact (hu.mul_left_inj).1 e1
  · rw [← ConjugateFieldTransport.deg_mv hk]
    exact TangentTransport.tanMv C hTr hInv hk fk fL β hval hT

end TangentBlockPoints
end FramedDeformation
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace FrameTangentBound

theorem tangentBoundsAtStepPoints_holds : TwWSt1.TangentBoundsAtStepPoints := by
  intro l _ n₀ mC ι _ E Ks F L L' B a r r' R R' ν ν' 𝒞 c c₁ P a₀ rE rE' Rp ρ y₀ y₁ hOk
  obtain ⟨⟨-, -, -, -, hInv, hTr, -, -, -, -, hFd, -, -, -, -, -, -, -, -, hy⟩, -, -, -, -, -, -, -, hpl, -, hMR', -,
    -, -, -, htan, -⟩ := hOk
  have fL : FiniteDimensional ℚ L' := hFd.1.fd
  refine ⟨fun i => ?_, fun k y hy' i => ?_⟩
  · obtain ⟨hP1, -, -, -, -, -, f1, hk1⟩ := hpl i true
    obtain ⟨hP2, -, -, -, -, -, f2, hk2⟩ := hpl i false
    obtain ⟨σ₁, hσ₁, ht₁⟩ := TangentBlockPoints.tanBlk 𝒞 hTr hInv hP1 hk1 f1 fL (F.β i true) R'
      (fun g => (rE' g).toBlocks₁₁) (fun g hg => (hMR' i g hg).1) _ (htan i true R' (Set.mem_insert _ _)).2.2
    obtain ⟨σ₂, hσ₂, ht₂⟩ := TangentBlockPoints.tanBlk 𝒞 hTr hInv hP2 hk2 f2 fL (F.β i false) R'
      (fun g => (rE' g).toBlocks₂₂) (fun g hg => (hMR' i g hg).2) _ (htan i false R' (Set.mem_insert _ _)).2.2
    refine ⟨σ₁, σ₂, fun g hg => ⟨?_, ?_⟩, ht₁, ht₂⟩
    · rw [hσ₁ g hg, TangentBlockPoints.pt_blk₁, (hy i g hg).1]
    · rw [hσ₂ g hg, TangentBlockPoints.pt_blk₂, (hy i g hg).1]
  · obtain ⟨hP1, -, -, -, -, -, f1, hk1⟩ := hpl i true
    obtain ⟨hP2, -, -, -, -, -, f2, hk2⟩ := hpl i false
    obtain ⟨σ₁, hσ₁, ht₁⟩ := TangentBlockPoints.tanBlk 𝒞 hTr hInv hP1 hk1 f1 fL (F.β i true) (F.X (F.w i true) k)
      (fun g => ((ρ i g).map y).toBlocks₁₁) (fun g hg => (hy' i g hg).1) _
      (htan i true _ (Set.mem_insert_of_mem _ ⟨k, rfl⟩)).2.2
    obtain ⟨σ₂, hσ₂, ht₂⟩ := TangentBlockPoints.tanBlk 𝒞 hTr hInv hP2 hk2 f2 fL (F.β i false) (F.X (F.w i false) k)
      (fun g => ((ρ i g).map y).toBlocks₂₂) (fun g hg => (hy' i g hg).2) _
      (htan i false _ (Set.mem_insert_of_mem _ ⟨k, rfl⟩)).2.2
    refine ⟨σ₁, σ₂, fun g hg => ⟨?_, ?_⟩, ht₁, ht₂⟩
    · rw [hσ₁ g hg, TangentBlockPoints.pt_blk₁]
    · rw [hσ₂ g hg, TangentBlockPoints.pt_blk₂]

end FrameTangentBound
end FramedDeformation
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace IntegralMatrixConjNormBound
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem norm_integer_coe_le_one (o : OE E) : ‖(o : Ql l)‖ ≤ 1 := (LocalLiftingRing.mem_coefficientRing_iff.1 o.2).2

theorem spanNorm {c : ℕ} {x : OE E} (hx : x ∈ Ideal.span {(l : OE E) ^ c}) :
    ‖(x : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ c := by
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  have h1 : ((a * (l : OE E) ^ c : OE E) : Ql l) = (a : Ql l) * (l : Ql l) ^ c := by push_cast; rfl
  rw [h1, norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (by positivity) (norm_integer_coe_le_one a))

theorem mulSmall {A D : Matrix (Fin m) (Fin m) (Ql l)} {ε : ℝ} (h0 : 0 ≤ ε) (hA : ∀ i j, ‖A i j‖ ≤ 1)
    (hD : ∀ i j, ‖D i j‖ ≤ ε) (i j : Fin m) : ‖(A * D) i j‖ ≤ ε := by
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun k _ => ?_
  rw [norm_mul]
  exact (mul_le_mul (hA i k) (hD k j) (norm_nonneg _) zero_le_one).trans (by simp)

theorem mulSmall' {D B : Matrix (Fin m) (Fin m) (Ql l)} {ε : ℝ} (h0 : 0 ≤ ε) (hB : ∀ i j, ‖B i j‖ ≤ 1)
    (hD : ∀ i j, ‖D i j‖ ≤ ε) (i j : Fin m) : ‖(D * B) i j‖ ≤ ε := by
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun k _ => ?_
  rw [norm_mul]
  exact (mul_le_mul (hD i k) (hB k j) (norm_nonneg _) h0).trans (by simp)

theorem conjSmall {A D B : Matrix (Fin m) (Fin m) (Ql l)} {ε : ℝ} (h0 : 0 ≤ ε) (hA : ∀ i j, ‖A i j‖ ≤ 1)
    (hB : ∀ i j, ‖B i j‖ ≤ 1) (hD : ∀ i j, ‖D i j‖ ≤ ε) (i j : Fin m) : ‖(A * D * B) i j‖ ≤ ε :=
  mulSmall' h0 hB (mulSmall h0 hA hD) i j

theorem mapNorm (M : Matrix (Fin m) (Fin m) (OE E)) (i j : Fin m) :
    ‖(M.map ((↑) : OE E → Ql l)) i j‖ ≤ 1 := norm_integer_coe_le_one (M i j)

end IntegralMatrixConjNormBound
end FramedDeformation
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace FrameBlockSmall
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

def bQ (β : GL (Fin m) (OE E)) : Matrix (Fin m) (Fin m) (Ql l) := β.val.map ((↑) : OE E → Ql l)
def invMatrixOverClosure (β : GL (Fin m) (OE E)) : Matrix (Fin m) (Fin m) (Ql l) := (β⁻¹ : GL (Fin m) (OE E)).val.map ((↑) : OE E → Ql l)

theorem mapMul (M N : Matrix (Fin m) (Fin m) (OE E)) :
    (M * N).map ((↑) : OE E → Ql l) = M.map ((↑) : OE E → Ql l) * N.map ((↑) : OE E → Ql l) :=
  Matrix.map_mul (f := (OE E).subtype)

theorem mapOne : (1 : Matrix (Fin m) (Fin m) (OE E)).map ((↑) : OE E → Ql l) = 1 :=
  Matrix.map_one _ (by simp) (by simp)

theorem bQ_mul_invMatrixOverClosure (β : GL (Fin m) (OE E)) : bQ β * invMatrixOverClosure β = 1 := by
  rw [bQ, invMatrixOverClosure, ← mapMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, mapOne]

theorem invMatrixOverClosure_mul (β : GL (Fin m) (OE E)) : invMatrixOverClosure β * bQ β = 1 := by
  rw [bQ, invMatrixOverClosure, ← mapMul, ← Units.val_mul, inv_mul_cancel, Units.val_one, mapOne]

theorem mapInj {M N : Matrix (Fin m) (Fin m) (OE E)}
    (h : M.map ((↑) : OE E → Ql l) = N.map ((↑) : OE E → Ql l)) : M = N :=
  Matrix.map_injective Subtype.val_injective h

def HasIntegralConjugates (D : Subgroup G) (β : Bool → GL (Fin m) (OE E)) (X : Bool → Rep m (Ol l)) (δ : Bool → G) (e : ℕ) : Prop :=
  ∀ s, ∀ g ∈ D, ∃ M : Matrix (Fin m) (Fin m) (OE E),
    M.map ((↑) : OE E → Ql l) * bQ (β s) = bQ (β s) * (gen (X s) ((δ s)⁻¹ * g * δ s)).val ∧
    ∀ a b, (M - 1) a b ∈ Ideal.span {(l : OE E) ^ e}

def bk {D : Subgroup G} {β : Bool → GL (Fin m) (OE E)} {X : Bool → Rep m (Ol l)} {δ : Bool → G} {e : ℕ}
    (hM : HasIntegralConjugates D β X δ e) (s : Bool) (g : G) : Matrix (Fin m) (Fin m) (OE E) :=
  if h : g ∈ D then Classical.choose (hM s g h) else 1

def sg {D : Subgroup G} {β : Bool → GL (Fin m) (OE E)} {X : Bool → Rep m (Ol l)} {δ : Bool → G} {e : ℕ}
    (hM : HasIntegralConjugates D β X δ e) (g : G) : BlockMatrix₃ m (OE E) :=
  Matrix.fromBlocks (bk hM true g) 0 0 (bk hM false g)

section
variable {D : Subgroup G} {β : Bool → GL (Fin m) (OE E)} {X : Bool → Rep m (Ol l)} {δ : Bool → G} {e : ℕ}
  (hM : HasIntegralConjugates D β X δ e)

theorem bk_intertwines_and_sub_one_mem (s : Bool) {g : G} (hg : g ∈ D) :
    (bk hM s g).map ((↑) : OE E → Ql l) * bQ (β s) = bQ (β s) * (gen (X s) ((δ s)⁻¹ * g * δ s)).val ∧
    ∀ a b, (bk hM s g - 1) a b ∈ Ideal.span {(l : OE E) ^ e} := by
  rw [bk, dif_pos hg]; exact Classical.choose_spec (hM s g hg)

theorem bk_map_eq_conj (s : Bool) {g : G} (hg : g ∈ D) :
    (bk hM s g).map ((↑) : OE E → Ql l) = bQ (β s) * (gen (X s) ((δ s)⁻¹ * g * δ s)).val * invMatrixOverClosure (β s) := by
  rw [← (bk_intertwines_and_sub_one_mem hM s hg).1, Matrix.mul_assoc, bQ_mul_invMatrixOverClosure, Matrix.mul_one]

end

theorem coeSub1 (M : Matrix (Fin m) (Fin m) (OE E)) (a b : Fin m) :
    (((M - 1) a b : OE E) : Ql l) = (M.map ((↑) : OE E → Ql l) - 1) a b := by
  rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

section
variable {D : Subgroup G} {K : Bool → Subgroup G} {β : Bool → GL (Fin m) (OE E)} {X : Bool → Rep m (Ol l)}
  {δ : Bool → G} {e : ℕ} (hM : HasIntegralConjugates D β X δ e)

theorem integralConjugate_mul (hX : ∀ s, IsRep (K s) (X s)) (hK : ∀ s, ∀ g ∈ D, (δ s)⁻¹ * g * δ s ∈ K s) (s : Bool) {g h : G}
    (hg : g ∈ D) (hh : h ∈ D) : bk hM s (g * h) = bk hM s g * bk hM s h := by
  apply mapInj
  rw [mapMul, bk_map_eq_conj hM s (D.mul_mem hg hh), bk_map_eq_conj hM s hg, bk_map_eq_conj hM s hh]
  have e1 : (δ s)⁻¹ * (g * h) * δ s = ((δ s)⁻¹ * g * δ s) * ((δ s)⁻¹ * h * δ s) := by group
  rw [e1, DualBlockOrthogonality.genMul (hX s) (hK s g hg) (hK s h hh)]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (invMatrixOverClosure (β s)) (bQ (β s)), invMatrixOverClosure_mul, Matrix.one_mul]

theorem integralConjugate_one (hX : ∀ s, IsRep (K s) (X s)) (s : Bool) : bk hM s 1 = 1 := by
  apply mapInj
  rw [bk_map_eq_conj hM s D.one_mem, show (δ s)⁻¹ * 1 * δ s = 1 by group, DualBlockOrthogonality.genOne (hX s), Matrix.mul_one, bQ_mul_invMatrixOverClosure,
    mapOne]

theorem norm_integralConjugate_sub_one_le (s : Bool) {g : G} (hg : g ∈ D) {ε : ℝ} (h0 : 0 ≤ ε)
    (hε : ∀ a b, ‖((gen (X s) ((δ s)⁻¹ * g * δ s)).val - 1) a b‖ ≤ ε) (a b : Fin m) :
    ‖(((bk hM s g - 1) a b : OE E) : Ql l)‖ ≤ ε := by
  have e1 : (bk hM s g).map ((↑) : OE E → Ql l) - 1 =
      bQ (β s) * ((gen (X s) ((δ s)⁻¹ * g * δ s)).val - 1) * invMatrixOverClosure (β s) := by
    rw [bk_map_eq_conj hM s hg, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, bQ_mul_invMatrixOverClosure]
  rw [coeSub1, e1]
  exact IntegralMatrixConjNormBound.conjSmall h0 (fun i j => IntegralMatrixConjNormBound.mapNorm (β s).val i j)
    (fun i j => IntegralMatrixConjNormBound.mapNorm (β s)⁻¹.val i j) hε a b

theorem sg_sub_one_of_bk_sub_one (p : OE E → Prop) (g : G) (h0 : p 0) (hd : ∀ s a b, p ((bk hM s g - 1) a b))
    (a b : Fin m ⊕ Fin m) : p ((sg hM g - 1) a b) := by
  rcases a with a | a <;> rcases b with b | b
  · simpa [sg, Matrix.one_apply] using hd true a b
  · simpa [sg, Matrix.one_apply] using h0
  · simpa [sg, Matrix.one_apply] using h0
  · simpa [sg, Matrix.one_apply] using hd false a b

end
end FrameBlockSmall
end FramedDeformation
end
end
