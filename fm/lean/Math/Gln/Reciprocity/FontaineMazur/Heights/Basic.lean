import Gln.Reciprocity.FontaineMazur.Heights.Divisor
import Gln.GaussianModel.AbcAndZeta.Zeta.HeightUpperBound.Tree.FamilyFibre
import Gln.GaussianModel.AbcAndZeta.Zeta.HeightUpperBound.UniformPoints
import Gln.GaussianModel.AbcAndZeta.Zeta.ApproximateHeightBound

open Finset Filter Topology NumberField Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open scoped NNReal RealInnerProductSpace Matrix
noncomputable section
namespace FontaineMazurTheory.Heights

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ Γ Δ : Type} [Fintype ι]
  [Fintype κ] [Finite Γ] [Nonempty Γ] [Finite Δ] [Nonempty Δ]

open Classical in
def digits (a : ℝ → ℕ) : DigitProfile := if h : Measurable a then .ofCount a h else 0

theorem digits_apply {a : ℝ → ℕ} (h : Measurable a) (j μ) : digits a j μ = if j < a μ then 1 else 0 := by
  rw [digits, dif_pos h, DigitProfile.ofCount_apply]

open Classical in
def profile (f : ℕ → ℝ → ℝ) : DigitProfile :=
  if h : ∃ α : DigitProfile, ∀ j μ, (α j μ : ℝ) = f j μ then h.choose else 0

def Fits (n : ℕ) (α : DigitProfile) : Prop := HasWindowModulus 2 (2 ^ n) fun _ : Unit => α

abbrev Box (n : κ → ℕ) : Type := ∀ k, ZMod (2 ^ n k)

def Box.val {n : κ → ℕ} (x : Box n) (k : κ) : ℤ := (x k).val

variable (X) in
def zeta (α : κ → DigitProfile) (φ : Δ → κ → ℤ) : CenteredFamily X Δ :=
  .mk (fun D => X.digitPoint α fun o k => φ (D o) k) fun g _ _ => X.smul_digitPoint g

theorem zeta_apply (α : κ → DigitProfile) (φ : Δ → κ → ℤ) {D} (hD : Uniform D) :
    zeta X α φ D = X.digitPoint α fun o k => φ (D o) k := CenteredFamily.mk_apply hD

theorem zeta_comap (α : κ → DigitProfile) (φ : Δ → κ → ℤ) {f : Γ → Δ} (hf : IsBalanced f) :
    (zeta X α φ).comap f hf = zeta X α (φ ∘ f) := CenteredFamily.ext fun D hD => by
  rw [CenteredFamily.comap_apply _ _ _ hD, zeta_apply _ _ (hD.comp hf), zeta_apply _ _ hD]; rfl

variable (X) in
def Full (α : κ → DigitProfile) (φ : Δ → κ → ℤ) : Prop :=
  ∀ D : SampleSpace → Δ, Uniform D → X.HasFullNorm α fun o k => φ (D o) k

variable (X) in
def boxPoint (α : κ → DigitProfile) (n : κ → ℕ) : CenteredFamily X (Box n) := zeta X α Box.val

def cost (Λ : ℝ) (x : CenteredFamily X Γ) : ℝ :=
  sInf {c | ∃ (M : ℕ) (y : CenteredFamily X (Fin M → Γ)) (D : ℝ), 0 < M ∧
    HeightLE (y (uniformVariable _)) D ∧ c = (D + Λ * dist y (.pi fun _ => x) ^ 2) / M}

variable (X) in
def excess (Λ : ℝ) (a : κ → ℝ → ℕ) (n : κ → ℕ) : ℝ :=
  cost Λ (boxPoint X (fun k => digits (a k)) n) - ∑ k, (n k * Real.log 2 - deg (a k ·)) * wt (a k ·)

def read (L N : ℕ) (a : ℝ → ℝ) (μ : ℝ) : ℕ := if Real.exp (-L) < μ then ⌊N * a μ⌋₊ else 0

variable (X) in
def ExcessLE (a : ℝ → ℝ) (q : ℝ) : Prop := ∀ ε > 0, ∀ᶠ L : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
  excess X (Real.exp (L / 2) * N) (fun _ : Unit => read L N a) (fun _ => L ^ 2 * N) ≤ (q + ε) * N ^ 2

def Absorbs (α : κ → DigitProfile) (φ : Δ → κ → ℤ) (y : CenteredFamily X Δ) : Prop :=
  ∀ D : SampleSpace → Δ, Uniform D → X.AbsorbsTranslation α (fun o k => φ (D o) k) (X.reduce (y D))

def jets (K : ℕ) (v : Fin 4) : Matrix (Fin (K + 1)) (Fin (K + 1)) ℤ :=
  ParabolicBundle.jetMatrix (ParabolicBundle.fourMarkedPoints ℤ v) (K + 1) (K + 1)

def descentCoefficient (K c m : ℕ) : ℝ := (K - m : ℕ) - (m + 1 - c : ℕ)

def side (K l : ℕ) : ℕ := Nat.log 4 (K.choose l)

def forward (r : ℝ) (K : ℕ) (lo : ℝ) (a : ℝ → ℕ) (l : ℕ) : DigitProfile := profile fun j μ =>
  if j < a μ then 1 else if lo < μ then gap r μ / (2 * r * K) * (K + a μ - (l + j) : ℕ) else 0

def backward (r : ℝ) (K : ℕ) (a : ℝ → ℕ) (l : ℕ) : DigitProfile := profile fun j μ =>
  if j < a μ then 1 + gap r μ / (2 * r * K) * descentCoefficient K (a μ) (l + j) else 0

def flag (K : ℕ) (α β : DigitProfile) (k : Fin (K + 1)) : DigitProfile :=
  (((K - k.1 : ℕ) : ℝ≥0) / K) • β + ((k.1 : ℝ≥0) / K) • α

def gain (r : ℝ) (K : ℕ) (a c : ℝ → ℕ) (l j : ℕ) (μ : ℝ) : ℝ :=
  if j < a μ then 4 else
    if j < a μ + c μ then 2 + gap r μ / (r * K) * descentCoefficient K (c μ) (l + (j - a μ)) else 0

def sides (m K : ℕ) (l : Fin (K + 1)) : ℕ := m + side K l

end FontaineMazurTheory.Heights
