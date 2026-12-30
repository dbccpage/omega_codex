import Gln.ZilberPink.ShimuraEffective.Defs
import Gln.ZilberPink.ShimuraEffective.LevelReduction.Statements

set_option autoImplicit false
noncomputable section
namespace ShimuraEffective
open ShimuraZilberPink ShimuraZilberPink.LieLatticeDatum Matrix

def F0 : ℕ → ℕ := ack 13
structure Gr1 (F : ℕ → ℕ) : Prop extends IsGrowthScale F where
  f0 : ∀ R, F0 R ≤ F R
def InExplicitModelSystem {D : LieLatticeDatum} (C : D.Canon) : Prop := ∃ h : EffectiveModelBound F0, C = h.choose.C D
theorem InExplicitModelSystem.sys {D D' : LieLatticeDatum} {C : D.Canon} {C' : D'.Canon} (h : InExplicitModelSystem C) (h' : InExplicitModelSystem C') : ∃ S, ExplicitSizeModels F0 S ∧ S.C D = C ∧ S.C D' = C' :=
  let ⟨m, e⟩ := h; let ⟨_, e'⟩ := h'; ⟨_, m.choose_spec, e.symm, e'.symm⟩
theorem exists_explicitSizeModels_of_bound (h : EffectiveModelBound F0) : ∃ S, ExplicitSizeModels F0 S ∧ ∀ D, InExplicitModelSystem (S.C D) := ⟨_, h.choose_spec, fun _ => ⟨h, rfl⟩⟩
def szOf (P : ℕ → Prop) : ℕ∞ := ⨅ (R : ℕ) (_ : P R), (R : ℕ∞)
theorem szOf_le {P : ℕ → Prop} {R : ℕ} (h : P R) : szOf P ≤ R := iInf₂_le R h
theorem of_szOf {P : ℕ → Prop} (m : ∀ a b, a ≤ b → P a → P b) {R : ℕ} (h : szOf P ≤ R) : P R := by
  by_contra n
  have : ((R + 1 : ℕ) : ℕ∞) ≤ szOf P := le_iInf₂ fun a p => Nat.cast_le.2 (Nat.succ_le_of_lt (lt_of_not_ge fun l => n (m _ _ l p)))
  exact absurd (Nat.cast_le.1 (this.trans h)) (Nat.not_succ_le_self R)

variable (F : ℕ → ℕ)
def OnC (P : ∀ D : LieLatticeDatum, D.Canon → ℕ → ℕ → Prop) : Prop := ∀ (D : LieLatticeDatum) (C : D.Canon) M R, IsSmallDatum D R → InExplicitModelSystem C → LevelSizeBound M R → P D C M R
def LevelReductionAndCount : Prop := OnC fun D C M R => ShimuraEffective.F.Dat D M (C.θ M) (F R) (wr D.n (F R))
def LevelDatumExplicit : Prop := ∀ (D : LieLatticeDatum) (C : D.Canon) M, 0 < M → 3 ∣ M → ∃ b₀, ∀ b ≥ b₀, ShimuraEffective.F.Dat D M (C.θ M) b (wr D.n b)
def ArithmeticEstimates : Prop := OnC fun _ C _ R => TateComplexityEstimateAt C (F R) ∧ HeightBoundAt₂ C (F R) ∧ AuxiliaryArithmeticBoundAt C (F R)
def ExplicitComplexityAtLevel : Prop := OnC fun D C M R => ShimuraEffective.F.LevelComplexityBoundAt D M (C.θ M) (F R)
def ComplexityAtLevelImplication : Prop := ∀ F, Gr1 F → ArithmeticEstimates F → ExplicitComplexityAtLevel (nx F)
def MDL : Prop := OnC fun D C M R => ∃ a ≤ F R, ∃ (r : ℕ) (θ' : Fin r → Fr D.L D.y₀ → ℂ) (ζ' : ℂ),
  C.ζ M ∈ IntermediateField.adjoin ℚ {ζ'} ∧ Model D.L D.y₀ θ' M (F R) ζ' ∧ ShimuraEffective.F.CutDegreeComparison D (C.θ M) θ' ζ' a
def BasePointIndependence : Prop := ∀ n (L : LieLat n), ∀ J ∈ pts L, ∀ J' ∈ dom L J, (∀ Γ s c, (Index L J Γ s → Index L J' Γ s) ∧
  (OptimalSubvarietyBound L J' Γ c → OptimalSubvarietyBound L J Γ c)) ∧ ∀ M R r (θ' : Fin r → Fr L J' → ℂ) ζ c k, Model L J' θ' M R ζ → Bound L J' θ' M ζ c k →
    ∃ θ : Fin r → Fr L J → ℂ, Model L J θ M R ζ ∧ Bound L J θ M ζ c k
structure LevelSystemHypotheses : Prop where
  gr : Gr1 F ∧ ∀ R, Big R → F R ≤ ack 18 R
  md : EffectiveModelBound F0
  y0 : Y0 F
  dat : LevelReductionAndCount F
  cx : ExplicitComplexityAtLevel F
def EffectiveOfLevelSystem : Prop := ShimuraEffective.F.SpecAtLevel → ShimuraEffective.F.EffectiveLevelFrame → BasePointIndependence → ∀ F, LevelSystemHypotheses F → MDL F → Effective ∧ Models
def LevelSystemImplication : Prop := ShimuraEffective.F.SpecAtLevel → ShimuraEffective.F.EffectiveLevelFrame → ShimuraEffective.F.ComplexityBoundAtLevel → ShimuraEffective.F.MDL → (∃ S, ShimuraZilberPink.RationalComplexityBound S) → LevelDatumExplicit → Written

end ShimuraEffective
