import Gln.GaussianModel.Ramanujan.Laminations.Theta.Ranks
import Gln.GaussianModel.Ramanujan.Pairing.Class

noncomputable section

namespace RamanujanBound.Variety
open Filter

variable {k : Type} [Field k] {P : Variety k} [P.Projective] {Γ : Type} [Group Γ] {π : P.Covering Γ} {p : ℕ} [Fact p.Prime] {α : Type}

def Frames.limit (F : P.Frames p π.I) (l : P.Point → P.Mod → α → ℝ) (x : P.Point) (V : P.Mod) (A : α) : ℝ :=
  limUnder (hyperfilter ℕ) fun n => l x (V.tensor (F.dual n).G) A / ((p : ℝ) ^ n) ^ P.dim

def koszulClass : List P.Form → (P.Point → P.Mod → α → ℝ) → P.Point → P.Mod → α → ℝ
  | [], l => l
  | s :: t, l => fun x V => koszulClass t l x V - koszulClass t l x (V.twist (-s.deg))

end RamanujanBound.Variety
