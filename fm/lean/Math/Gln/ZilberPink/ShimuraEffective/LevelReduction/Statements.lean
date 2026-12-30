import Gln.ZilberPink.ShimuraEffective.Statement
import Gln.ZilberPink.Shimura.Structure.Statements
import Gln.ZilberPink.SiegelEffective.OptimalSubvarieties.Defs

set_option autoImplicit false
noncomputable section
namespace ShimuraEffective.F
open ShimuraZilberPink ShimuraZilberPink.LieLatticeDatum Matrix
open SiegelZilberPink (RkLe ent)
open SiegelZilberPink.F (fm)
open SiegelEffective (IsCutOutByForms SpecialDimensionCountBound)

section
variable (D : LieLatticeDatum) (M : ℕ) {κ : Type} (θ : CoordVector D.n ℝ → κ → ℂ)
def spM (y : CoordVector D.n ℝ) : Set (CoordVector D.n ℝ) := orb (D.lev M) (D.ws (D.mt y) y)
def CxM (S : Set (CoordVector D.n ℝ)) (N : ℕ) : Prop := ∃ U y, D.Adm U y ∧ D.Den U N ∧ S = orb (D.lev M) (D.ws U y)
abbrev SpM := Special D.L D.y₀ (D.lev M)
def ReductionAtLevel (PP : Finset (IntegralGL₃ D.n)) (c : ℝ) : Prop := ∀ y ∈ D.X, ∃ γ ∈ D.lev M, ∃ P ∈ PP, D.Red P c (act γ y)
def LemSat (P : IntegralGL₃ D.n) (c C : ℝ) : Prop := ∀ U y N, D.Red P c y → D.Nor U y → D.Den U N →
  ∃ v : SquareMatrix₁₁ D.n ℤ, (∀ i j, |(v i j : ℝ)| ≤ C * N ^ 2) ∧ ∀ a, cz (v *ᵥ a) ∈ U ∧
    ∀ x ∈ U, ((N : ℚ) • cz a - cz (v *ᵥ a)) ⬝ᵥ killingFormMatrix D.L ℚ *ᵥ x = 0
def LevelComplexityBoundAt (b : ℕ) : Prop := ∀ d, ∀ p ∈ D.X, SiegelZilberPink.F.DegLe ⊥ d (θ p) → ∃ N ≤ b * d ^ b, CxM D M (spM D M p) N
def CountBoundOn (𝔉 : CoordVector D.n ℝ → Prop) (C : ℕ → ℕ → ℕ) : Prop := ∀ (δ e : ℕ) V, 0 < e → IsCutOutByForms D.X θ Set.univ δ V →
  ∀ (T : ℝ) (S : Finset (CoordVector D.n ℝ)) (v : CoordVector D.n ℝ → SquareMatrix₁₁ D.n ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ 𝔉 p ∧ D.Keeps ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ i j, |(v p i j : ℝ)| ≤ T) →
    C δ e * T ^ (1 / (e : ℝ)) < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (y : ℂ → CoordVector D.n ℝ) (w : ℂ → SquareMatrix₁₁ D.n ℂ),
      D.Arc y ∧ SiegelZilberPink.Hol (ent w) ∧ y 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ RkLe 1 (ent w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ V ∧ D.Keeps (w t) (y t)
def Dat (b : ℕ) (C : ℕ → ℕ → ℕ) : Prop := 0 < b ∧ ∃ PP c, PP.card ≤ b ∧ ReductionAtLevel D M PP c ∧
  ∀ P ∈ PP, LemSat D P c b ∧ CountBoundOn D θ (D.Red P c) C
def BoundX (ζ : ℂ) (C : ℕ → ℕ → ℕ) (k : ℕ) : Prop := ∀ Γ, D.lev M ≤ Γ → Γ ≤ D.lev 1 → ∀ V, Closed D.L D.y₀ Γ V →
  (∃ (δ d : ℕ) (K : IntermediateField ℚ ℂ), HasDegreeLeOverPurelyTranscendental d K ∧ ζ ∈ K ∧ IsCutOutByForms D.X θ K δ V) ∧
  ∀ (δ d e : ℕ) (K : IntermediateField ℚ ℂ), 0 < e → HasDegreeLeOverPurelyTranscendental d K → ζ ∈ K → IsCutOutByForms D.X θ K δ V →
    {W | Optimal D.L D.y₀ Γ V W}.Finite ∧ ∃ ω : ℕ, (ω : ℝ) ≤ C δ e * (d : ℝ) ^ (1 / (e : ℝ)) ∧
      {W | Optimal D.L D.y₀ Γ V W}.ncard ≤ ω ∧ ∀ W, Optimal D.L D.y₀ Γ V W → (∃ Z, IsCutOutByForms D.X θ K ω Z ∧ IsIrreducibleComponentOf D.L D.y₀ Γ W Z) ∧
        ∃ S, IsLeast {S | Special D.L D.y₀ Γ S ∧ W ⊆ S} S ∧ HasComplexityAtMost D.L D.y₀ Γ ((C δ 1 * d : ℝ) ^ k) S
def CutDegreeComparison {r : ℕ} (θ' : Fin r → Fr D.L D.y₀ → ℂ) (ζ : ℂ) (a : ℕ) : Prop := ∀ K : IntermediateField ℚ ℂ, ζ ∈ K → ∀ (δ : ℕ) V,
  (IsZeroSetOfDegreeOver D.L D.y₀ θ' K δ V → IsCutOutByForms D.X θ K (a * δ) V) ∧ (IsCutOutByForms D.X θ K δ V → IsZeroSetOfDegreeOver D.L D.y₀ θ' K (a * δ : ℕ) V)
end

def T0M : Prop := ForAllBases₂ fun D M _ _ θ => (∀ S, SpM D M S ↔ ∃ U y, D.Adm U y ∧ S = orb (D.lev M) (D.ws U y)) ∧
  ∀ p ∈ D.X, IsLeast {S | SpM D M S ∧ p ∈ S} (spM D M p) ∧ SiegelZilberPink.F.dim D.X (fm θ) (spM D M p) = D.sd p ∧
    ∀ N, CxM D M (spM D M p) N ↔ ∃ U, D.Adm U p ∧ D.md U p = D.sd p ∧ D.Den U N
def T2M : Prop := ForAllBases₂ fun D M _ _ θ => ∀ V U N v (y : ℂ → CoordVector D.n ℝ) (w : ℂ → SquareMatrix₁₁ D.n ℂ),
  SiegelZilberPink.F.Closed D.X (fm θ) V → D.Arc y → SiegelZilberPink.Hol (ent w) → RkLe 1 (ent w) → w 0 = v.map (Int.cast : ℤ → ℂ) →
  D.IsProj U N v → D.Adm U (y 0) → D.md U (y 0) = D.sd (y 0) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ V ∧ D.Keeps (w t) (y t)) → SiegelZilberPink.F.Jump D.X θ (spM D M) V (y 0)
def ExistsReductionAtLevel : Prop := ∀ (D : LieLatticeDatum) M, 0 < M → ∃ c PP, 0 < c ∧ ReductionAtLevel D M PP c
def SpecAtLevel : Prop := ∀ (S : Sys) (D : LieLatticeDatum) M, 0 < M → 3 ∣ M → ∀ ζ, (S.C D).ζ M ∈ IntermediateField.adjoin ℚ {ζ} →
  SiegelZilberPink.F.Spec D.X ((S.C D).θ M) (SpM D M) (spM D M) (CxM D M) ζ
def ComplexityBoundAtLevel : Prop := ∀ S, RationalComplexityBound S → ∀ (D : LieLatticeDatum) M, 0 < M → 3 ∣ M → ∃ b₀, ∀ b ≥ b₀, LevelComplexityBoundAt D M ((S.C D).θ M) b
def UniformCountBound₂ : Prop := ForAllBases₂ fun D _ _ _ θ => ∀ P c, 0 < c → ∃ C, CountBoundOn D θ (D.Red P c) C
def OrbitBoundExplicit : Prop := ForAllBases₂ fun D M _ _ θ => ∀ b C δ n, Dat D M θ b C → 0 < n →
  SpecialDimensionCountBound D.X θ (spM D M) (CxM D M) δ n (b * C δ (2 * n) * b)
def EffectiveLevelFrame : Prop := ForAllBases₂ fun D M κ _ θ => ∀ ζ b C, IsAlgebraic ℚ ζ → SiegelZilberPink.F.Spec D.X θ (SpM D M) (spM D M) (CxM D M) ζ →
  Dat D M θ b C → LevelComplexityBoundAt D M θ b → 16 ≤ b → Fintype.card κ ≤ b →
    BoundX D M θ ζ (fun δ e => (exponentialTowerBaseTwo 3 b * (C (δ + 1) (16 * b * e) + 1)) ^ 8) (8 * b)
def MDL : Prop := ForAllBases₂ fun D M _ _ θ => SiegelZilberPink.F.DefOver θ SiegelZilberPink.F.Qb D.X → ∀ ζ, IsAlgebraic ℚ ζ →
  ∃ (R r a : ℕ) (θ' : Fin r → Fr D.L D.y₀ → ℂ) (ζ' : ℂ), ζ ∈ IntermediateField.adjoin ℚ {ζ'} ∧ Model D.L D.y₀ θ' M R ζ' ∧ CutDegreeComparison D θ θ' ζ' a

end ShimuraEffective.F
