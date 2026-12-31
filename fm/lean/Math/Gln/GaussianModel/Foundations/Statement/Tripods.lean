import Gln.GaussianModel.Foundations.Statement.Spaces
import Gln.GaussianModel.Foundations.Lines.Flags

noncomputable section
namespace GaussianFoundations.Lines
open Galois
variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω']

variable (Ω) in
structure Flags where
  space : Space Ω
  (deg x m : ℝ → space.Sub)

namespace Flags
variable (A A' : Flags Ω)

def unit : ℝ := (A.deg 1).rank.toReal

structure IsTripod : Prop where
  mono : Monotone A.deg
  union : ⨆ t, A.deg t = ⊤
  isSpace (t) : (A.deg t).IsSpace
  flag_x : IsFlag A.x
  flag_m : IsFlag A.m
  unit_pos : 0 < A.unit
  rank (t) {a c} : 0 ≤ a → 0 ≤ c → (A.deg t ⊓ A.x a ⊓ A.m c).rank = .ofReal (A.unit * (t - a - c))

abbrev about (a b : ℝ → A.space.Sub) : Flags Ω := ⟨A.space, A.deg, a, b⟩

abbrev rescale (q : ℝ) : Flags Ω := ⟨A.space, fun t => A.deg (t / q), fun c => A.x (c / q), fun c => A.m (c / q)⟩

abbrev times (S : Space Ω) : Flags Ω := ⟨A.space.tens S, fun t => (A.deg t).tens ⊤, fun c => (A.x c).tens ⊤, fun c => (A.m c).tens ⊤⟩

abbrev map (j : SitedFieldEmbedding Ω Ω') : Flags Ω' := ⟨A.space.map j, fun t => (A.deg t).map j, fun c => (A.x c).map j, fun c => (A.m c).map j⟩

def total {E F : Space Ω} (u : ℝ → E.Sub) (v : ℝ → F.Sub) (t : ℝ) : (E.tens F).Sub := ⨆ s, (u s).tens (v (t - s))

def Box {E F : Space Ω} (L : ℝ → (E.tens F).Sub) (a : ℝ → E.Sub) (b : ℝ → F.Sub) : Prop :=
  ∀ u v, L (u + v) ≤ (a u).tens ⊤ ⊔ .tens ⊤ (b v)

structure IsGraph (L : ℝ → (A.space.tens A'.space).Sub) : Prop where
  flag : IsFlag L
  homogeneous {c} : 0 < c → Homogeneous (total A.deg A'.deg) (total A.x A'.x) (L c)
  density {c} (t) : 0 < c → (L c ⊓ total A.deg A'.deg t).rank = .ofReal (A.unit * A'.unit * (max (t - c) 0 ^ 2 / 2))
  box : Box L A.m A'.m

structure IsStraightGraph (L : ℝ → (A.space.tens A'.space).Sub) : Prop extends IsGraph A A' L where
  straight {c} : 0 < c → Homogeneous (total A.deg A'.deg) (total A.m A'.m) (L c)

def HasGraph : Prop := ∃ L, IsGraph A A' L

class IsLine : Prop where
  tripod : A.IsTripod
  diagonal : ∃ D, IsStraightGraph A A D

@[ext] structure Point where
  step : ℝ → A.space.Sub
  flag : IsFlag step
  corank {c} : 0 ≤ c → (step c).corank = .ofReal (A.unit * c)
  box {D} : IsGraph A A D → Box D step step

structure Map where
  (S S' : Space Ω)
  spectators : S.IsSpectator ∧ S'.IsSpectator
  iso : Space.Iso (A.space.tens S) (A'.space.tens S')
  deg (w) : iso.Takes ((A.deg w).tens ⊤) ((A'.deg w).tens ⊤)

variable {A A'} in
def Map.Takes (g : Map A A') (a : ℝ → A.space.Sub) (b : ℝ → A'.space.Sub) : Prop := ∀ c, g.iso.Takes ((a c).tens ⊤) ((b c).tens ⊤)

structure Iso extends Map A A' where
  x : toMap.Takes A.x A'.x
  m : toMap.Takes A.m A'.m

def Isomorphic : Prop := ∃ (Ω' : Lin) (_ : Tensor Ω') (_ : Complete Ω') (j : SitedFieldEmbedding Ω Ω'), Nonempty (Iso (A.map j) (A'.map j))

structure Symmetry extends Map A A where
  diagonal : ∃ D D', IsGraph (A.times S) (A.times S) D ∧ IsGraph (A.times S') (A.times S') D' ∧ ∀ c, iso.TensTakes iso (D c) (D' c)

end Flags
end GaussianFoundations.Lines
