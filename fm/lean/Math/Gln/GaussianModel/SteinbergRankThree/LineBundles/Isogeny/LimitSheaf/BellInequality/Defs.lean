import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.MixtureChain
noncomputable section
namespace SteinbergRankThree.Isogeny.Limit.Bell
variable {ι Pt : Type} [Fintype ι] [Fintype Pt] (e : Bool ↪ ι)

@[reducible] def base (T : ℕ) (y : Bool → Pt → ℂ) : Probe := ⟨fun _ => T, fun _ => T, fun _ => 5 * T, Pt, y⟩

def axes [DecidableEq ι] : Finset (ι → ℤ) := Finset.univ.image fun i => Pi.single (e i) 1

def poly (T : ℝ) (g : Bool → Matrix ι ι ℝ) : ℝ :=
  let a f := T + g f (e f) (e f)
  let c f := 5 * T + g f (e !f) (e !f)
  let h f := 2 * T + g f (e true) (e false)
  (8 * T) ^ 3 * ∑ f, c f - (8 * T) ^ 2 * (∏ f, c f + ∏ f, a f) + ∏ f, (8 * T * a f - (a f * c f - h f ^ 2))

def guess (T : ℝ) (g : Bool → Matrix ι ι ℝ) : ℝ := if size g ≤ T / 100 then poly e T g else (8 * T) ^ 4

def Exceeds (T : ℕ) (u : ℝ) (M : Bool → Matrix ι ι ℤ) (a b c : Bool → ℤ) : Prop := ∀ f,
  let w := 2 * b f - 2 * T - M f (e true) (e false)
  let v := c f - 5 * T - M f (e !f) (e !f)
  2 ≤ w ∧ w + 2 ≤ a f - T - M f (e f) (e f) ∧ w + 2 ≤ v ∧ v ≤ u
