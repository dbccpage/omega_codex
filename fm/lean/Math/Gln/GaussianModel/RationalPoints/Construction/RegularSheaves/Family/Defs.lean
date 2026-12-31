import Gln.GaussianModel.RationalPoints.Construction.Family.Degree
import Gln.GaussianModel.RationalPoints.Construction.Sheaf.Defs
import Gln.GaussianModel.RationalPoints.Construction.Configurations.Defs

noncomputable section
namespace GaussianFoundations.Points.Construction
open Finset Lin.Sub
variable {k : Type} [Field k] [Ground k] [Uncountable k] {ι J σ : Type} [Finite ι] [Finite J] [Fintype σ] {L : Lin} [World L]
  [Module k L.M] [Scalars k L]

def IntForm.ch (g : (J → ℤ) → ℝ) (t v : J → ℤ) : ℝ := g t * g v - ((g (t + v) - g t - g v) / 2) ^ 2

namespace Fam
variable (k L J) in
def Plain : Class (Fam (J → M k) L) where
  Mem E := (Ordinary k L).fam _ E ∧ ∀ t, Fam.Fin t E
  top := ⟨Class.top _, fun _ => Class.top _⟩
  inf h h' := ⟨Class.inf _ h.1 h'.1, fun t => Class.inf _ (h.2 t) (h'.2 t)⟩
  map h := ⟨Class.map _ h.1, fun t => Class.map _ (h.2 t)⟩
  comap h := ⟨Class.comap _ h.1, fun t => Class.comap _ (h.2 t)⟩

structure IsTower (W : ℕ → (Fam (J → M k) L).Sub ι) (n : ℕ) (r : ℝ) (g : ℕ → (J → ℤ) → ℝ) : Prop where
  plain (j) : Plain k J L (W j)
  bot : W 0 = ⊥
  top : W n = ⊤
  le {j} : j < n → W j ≤ W (j + 1)
  rk_eq {j} : j < n → rk (W (j + 1)) = rk (W j) + r
  deg_eq {j} : j < n → ∀ t, Fam.deg t (W (j + 1)) = Fam.deg t (W j) + r * g j t
  ch (t v) : ∑ j ∈ range n, IntForm.ch (g j) t v = 0

def IsLine (E' E : (Fam (J → M k) L).Sub ι) (g : (J → ℤ) → ℝ) : Prop :=
  ∃ W n G, IsTower W n 1 G ∧ ∃ j < n, W j = E' ∧ W (j + 1) = E ∧ G j = g

variable (k J ι) in
def fixed (K : L.Sub Unit) : (Fam (J → M k) L).Sub ι := const _ (K.pow ι)

def stairs (K' K : σ → L.Sub Unit) (E' E : σ → (Fam (J → M k) L).Sub ι) : (Fam (J → M k) L).Sub ι :=
  univ.sup fun a => fixed k ι J (K' a) ⊓ E a ⊔ fixed k ι J (K a) ⊓ E' a

end Fam

variable [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral]

variable (k ι J σ) in
structure RegularFamily (V : Vars c) where
  bond : WeightedConfiguration.Bond c.spectrum
  matching : σ → WeightedConfiguration.Matching (Axis c)
  closed (a) : (matching a).Closed V.axes
  width (a) : ∀ F ∈ V.axes, (matching a).w F = V.w F
  (C' C : σ → L.Sub Unit)
  coef' (a) : V.Coef (C' a)
  coef (a) : V.Coef (C a)
  le (a) : C' a ≤ C a
  direct : rk (univ.sup C) = ∑ a, rk (C a)
  (E' E : σ → (Fam (J → M k) L).Sub ι)
  form : σ → intForms (J → ℤ)
  line (a) : Fam.IsLine (E' a) (E a) (form a).1

namespace RegularFamily
variable {V : Vars c} (R : RegularFamily k ι J σ V) (a : σ)

def gas : WeightedConfiguration c.spectrum (Axis c) := R.bond.gas (R.matching a)

def bonds : L.Sub Unit := (R.gas a).along id V.axes 0

def K' : L.Sub Unit := R.bonds a ⊓ R.C' a
def K : L.Sub Unit := R.bonds a ⊓ R.C a

def part : (Fam (J → M k) L).Sub ι := Fam.fixed k ι J (R.K a) ⊓ R.E a

def hi : (Fam (J → M k) L).Sub ι := univ.sup R.part

def lo : (Fam (J → M k) L).Sub ι := Fam.stairs R.K' R.K R.E' R.E

def weight : ℝ := rk (R.K a) - rk (R.K' a)

def chern : Form (Axis c → c.spectrum.N) := (R.gas a).chern V.axes

end RegularFamily
end GaussianFoundations.Points.Construction
