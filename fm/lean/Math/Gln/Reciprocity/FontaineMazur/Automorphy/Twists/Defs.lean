import Gln.Reciprocity.FontaineMazur.Automorphy.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalDensity.Statement

noncomputable section

open NumberField Matrix MeasureTheory
open UnitaryLift (GG OddUnitaryBorelRadical mG mat whittakerArgument)
open scoped Classical

namespace FontaineMazurTheory.Automorphy.Twists

variable {E : Type} [Field E] [NumberField E] {n r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

def IsInner (M : ℕ) (g : GL ι (Adele E)) : Prop :=
  ∀ v : Place E, ¬Divides v M → GeneralLinearGroup.map (at_ v) g = 1

structure IsOuter (M : ℕ) (g : GL ι (Adele E)) : Prop where
  infinite : GeneralLinearGroup.map (RingHom.fst _ _) g = 1
  finite : ∀ v : Place E, Divides v M → GeneralLinearGroup.map (at_ v) g = 1

def outerDegree (M : ℕ) (y : G E r) : ℝ := ∑ᶠ v : Place E, if Divides v M then 0 else -Real.log ‖at_ v y.val.det‖

structure IsUnitCell (M : ℕ) (W : G E r → ℂ) : Prop where
  one : W 1 = 1
  inner : ∀ y k, IsInner M k → W (y * k) = W y
  spherical : ∀ y k, HasLevel 1 k → W (y * k) = W y
  whittaker : ∀ x y, IsOuter M (upper x) → W (upper x * y) = psi E (superSum x) * W y
  support : ∀ y, IsOuter M y → W y ≠ 0 → ∃ x, HasLevel 1 (upper x * y)

variable (E r) in
def scale (q : ℕ) : G E r :=
  if h : q = 0 then 1 else rat E (GeneralLinearGroup.scalar (Fin r) (Units.mk0 (q : E) (Nat.cast_ne_zero.2 h)))

structure IsWeight (κ₀ : ℕ) (V : ℝ → ℂ) : Prop where
  continuous : Continuous V
  ne_zero : V 0 ≠ 0
  decay : ∀ κ ≥ κ₀, ∃ C : ℝ, ∀ t, ‖V t‖ ≤ C * Real.exp (-(κ * t))

def central {A : Type} [CommRing A] [StarRing A] (r : ℕ) : unitary A →* GG r A :=
  MonoidHom.mk' (fun ε => UnitaryLift.mkU UnitaryLift.oddFormMatrix_mul_self (ε.1 • 1) (by simp [smul_smul])) fun a b =>
    Subtype.ext (Units.ext (by simp [UnitaryLift.mkU, smul_smul, mul_comm]))

variable [IsCMField E]

def poincare (𝒲 : UnitaryLift.AdelicOddUnitary E r → ℂ) (g : UnitaryLift.AdelicOddUnitary E r) : ℂ := ∑' γ : GG r E ⧸ OddUnitaryBorelRadical r E, 𝒲 (UnitaryLift.rationalPointsToAdelic₂ γ.out⁻¹ * g)

structure IsProfile (M κ : ℕ) (b : UnitaryLift.AdelicOddUnitary E r → ℂ) : Prop where
  continuous : Continuous b
  outer : ∀ g k : UnitaryLift.AdelicOddUnitary E r, IsOuter M k.1 → b (g * k) = b g
  whittaker : ∀ u ∈ OddUnitaryBorelRadical r (Adele E), IsInner M u.1 → ∀ g, b (u * g) = psi E (whittakerArgument u) * b g
  decay : ∃ C : ℝ, ∀ g : UnitaryLift.AdelicOddUnitary E r, IsInner M g.1 → ∃ u ∈ OddUnitaryBorelRadical r (Adele E), ‖b g‖ * UnitaryWhittaker.ht (u * g).1 ^ κ ≤ C

structure InLevel (M q₁ q : ℕ) (k : UnitaryLift.AdelicOddUnitary E r) : Prop where
  integral : ∀ v : Place E, ¬Divides v M → ∀ i j, ‖at_ v (mat k i j)‖ ≤ 1
  row : ∀ v : Place E, ¬Divides v M → ∀ j, ‖at_ v (mat k (.inr ()) (.inl j))‖ ≤ ‖(q : v.adicCompletion E)‖
  column : ∀ v : Place E, ¬Divides v M → ∀ i, ‖at_ v (mat k (.inl i) (.inr ()))‖ ≤ ‖(q : v.adicCompletion E)‖
  middle : ∀ v : Place E, ¬Divides v M → ‖at_ v (mat k (.inr ()) (.inr ())) - 1‖ ≤ ‖(q₁ : v.adicCompletion E)‖

structure IsExtension (M q₁ q : ℕ) (b : UnitaryLift.AdelicOddUnitary E r → ℂ) (W : G E r → ℂ) (𝒲 : UnitaryLift.AdelicOddUnitary E r → ℂ) : Prop where
  whittaker : ∀ u ∈ OddUnitaryBorelRadical r (Adele E), ∀ g, 𝒲 (u * g) = psi E (whittakerArgument u) * 𝒲 g
  eq : ∀ y k, InLevel M q₁ q k → 𝒲 (mG y * k) = b (mG y * k) * W (scale E r q * y)
  support : ∀ g, 𝒲 g ≠ 0 → ∃ u ∈ OddUnitaryBorelRadical r (Adele E), ∃ y k, InLevel M q₁ q k ∧ g = u * mG y * k

def centralSum (M q₁ : ℕ) (b : UnitaryLift.AdelicOddUnitary E r → ℂ) (g : UnitaryLift.AdelicOddUnitary E r) : ℂ :=
  ∑' ε : unitary E, if InLevel M q₁ q₁ (UnitaryLift.rationalPointsToAdelic₂ (central r ε)) then b (UnitaryLift.rationalPointsToAdelic₂ (central r ε) * g) else 0

def SmallPoincare (a : Place E → Fin n → ℂ) (M p r ν : ℕ) : Prop :=
  ∃ (m : UnitaryLift.BorelRadicalQuotientMeasure E r) (W₀ : G E r → ℂ) (κ₀ : ℕ), IsUnitCell M W₀ ∧ ∀ A ≥ κ₀,
    ∃ (b : UnitaryLift.AdelicOddUnitary E r → ℂ) (V : ℝ → ℂ) (c₁ : ℕ) (C : ℝ), IsProfile M A b ∧ IsWeight κ₀ V ∧ centralSum M (p ^ c₁) b ≠ 0 ∧
      ∀ c ≥ c₁, ∀ x ≥ (0 : ℝ), ∃ 𝒲₀ 𝒲, IsExtension M (p ^ c₁) (p ^ c) b W₀ 𝒲₀ ∧
        IsExtension M (p ^ c₁) (p ^ c) b (fun y => V (outerDegree M y - x) * lower (off (M * p) a) W₀ y) 𝒲 ∧
        Continuous (poincare 𝒲) ∧ eLpNorm (poincare 𝒲) 2 (m.μ.restrict m.D) ≤
          ENNReal.ofReal (C * p ^ (ν * c * A) * Real.exp (-(A * x))) * eLpNorm (poincare 𝒲₀) 2 (m.μ.restrict m.D)

end FontaineMazurTheory.Automorphy.Twists
