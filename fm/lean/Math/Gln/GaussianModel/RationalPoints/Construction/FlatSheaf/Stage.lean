import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Defs
import Gln.GaussianModel.RationalPoints.Construction.Sheaf.Defs

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (c : Curve L Z) [c.Spectral] (U : Type) [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] {I ι : Type} [Finite ι]

structure Piece where
  vars : Vars c
  probe : ShiftEquivariantMap U (Axis c → c.spectrum.N)
  (lo hi : L.Sub Unit)
  form : Form U
  subq (x) : vars.IsFiniteDegreeSubquotient (probe x) lo hi

structure Stage where
  J : Type
  [fintype : Fintype J]
  piece : J → Piece c U
  weight : J → ℝ
  nonneg (j) : 0 ≤ weight j

attribute [instance] Stage.fintype

structure Stages (I : Type) where
  stage : I → Stage c U
  sites : Set Site
  countable : sites.Countable
  subset (n j) : ((stage n).piece j).vars.sites ⊆ sites
  on_lo (n j) : On sites ((stage n).piece j).lo
  on_hi (n j) : On sites ((stage n).piece j).hi

variable {c U}

instance : CoeFun (Stage c U) fun W => W.J → Piece c U := ⟨Stage.piece⟩
instance : CoeFun (Stages c U I) fun _ => I → Stage c U := ⟨Stages.stage⟩

namespace Piece
variable (P : Piece c U) (x : U) (X Y : L.Sub ι) (t : ℝ)

abbrev bot : L.Sub ι := P.lo.pow ι
abbrev top : L.Sub ι := P.hi.pow ι

structure Has : Prop where
  sh : P.vars.SubsheafClass X
  bot_le : P.bot ≤ X
  le_top : X ≤ P.top

structure Fin : Prop extends P.Has X where
  fin (v : U) : P.vars.Fin (P.probe v) X

def size : ℝ := rk P.hi - rk P.lo
protected def rk : ℝ := rk X - rk (P.bot : L.Sub ι)

protected def ht : ℝ := P.vars.deg (P.probe x) (P.bot : L.Sub ι) - P.vars.deg (P.probe x) X + P.form x * P.rk X
protected def h0 : ℝ := P.vars.h0 (P.probe x) X Y (t - P.form x)
protected def h1 : ℝ := P.vars.h1 (P.probe x) X Y (t - P.form x)

def price : ℝ := P.h0 x X P.top (-t) + P.h1 x P.bot X t

end Piece

namespace Stage
variable (W : Stage c U) (x : U) (X Y : W.J → L.Sub ι) (t : ℝ)

def sum (f : W.J → ℝ) : ℝ := ∑ j, W.weight j * f j
def size : ℝ := W.sum fun j => (W j).size
protected def rk : ℝ := W.sum fun j => (W j).rk (X j)
protected def exc : ℝ := W.sum fun j => exc (X j) (Y j)
protected def dist : ℝ := W.sum fun j => dist (X j) (Y j)
protected def ht : ℝ := W.sum fun j => (W j).ht x (X j)
protected def h0 : ℝ := W.sum fun j => (W j).h0 x (X j) (Y j) t
protected def h1 : ℝ := W.sum fun j => (W j).h1 x (X j) (Y j) t
def price : ℝ := W.sum fun j => (W j).price x (X j) t

def defect : ℝ := W.sum fun j => (W j).h0 x (W j).lo (W j).hi 0 + (W j).h1 x (W j).lo (W j).hi 0

end Stage

namespace Stages
variable (W : Stages c U I) (𝒰 : Ultrafilter I)

abbrev Family (ι : Type) : Type := ∀ n, (W n).J → L.Sub ι

abbrev bot : W.Family ι := fun n j => (W n j).bot
abbrev top : W.Family ι := fun n j => (W n j).top

variable (X : W.Family ι)

structure Has : Prop where
  has (n j) : (W n j).Has (X n j)
  on (n j) : On W.sites (X n j)

structure Fin : Prop extends W.Has X where
  fin (n j) (v : U) : (W n j).vars.Fin ((W n j).probe v) (X n j)

def Best (x : U) : Prop := ∀ ε > 0, ∃ t, ∀ᶠ n in 𝒰, (W n).price x (X n) t ≤ ε

def BestOn (B : Set U) : Prop := ∀ q : Form U, q.PosDef → ∃ t : ℝ, ∀ᶠ n in 𝒰, ∀ x ∈ B, (W n).price x (X n) (t * q x) ≤ q x

protected structure Neutral : Prop where
  size : Tendsto (fun n => (W n).size) 𝒰 (𝓝 1)
  defect (q : Form U) : q.PosDef → ∀ᶠ n in 𝒰, ∀ x, (W n).defect x ≤ q x

variable (k : Type) [Field k] [Module k L.M] [Scalars k L] (K : Lin) [Ranked K] [Module k K.M] [Linear k K]

structure Limit where
  To {ι : Type} [Finite ι] : W.Family ι → K.Sub ι → Prop
  has {ι : Type} [Finite ι] {X : W.Family ι} {Y} : To X Y → W.Has X
  exists_lim {ι : Type} [Finite ι] {X : W.Family ι} : W.Has X → ∃ Y, To X Y
  exists_to {ι : Type} [Finite ι] (Y : K.Sub ι) : ∃ X, To X Y
  inf {ι : Type} [Finite ι] {X X' : W.Family ι} {Y Y'} : To X Y → To X' Y' → To (fun n j => X n j ⊓ X' n j) (Y ⊓ Y')
  kmap {ι κ : Type} [Finite ι] [Finite κ] {X : W.Family ι} {Y} (f : Matrix κ ι k) : To X Y → To (fun n j => (X n j).scalarMap₂ f ⊔ (W n j).bot) (Y.scalarMap₂ f)
  kcomap {ι κ : Type} [Finite ι] [Finite κ] {X : W.Family κ} {Y} (f : Matrix κ ι k) : To X Y → To (fun n j => (X n j).scalarComap f ⊓ (W n j).top) (Y.scalarComap f)
  tendsto_rk {ι : Type} [Finite ι] {X : W.Family ι} {Y} : To X Y → Tendsto (fun n => (W n).rk (X n)) 𝒰 (𝓝 (rk Y))

variable {W 𝒰 k K}

structure Limit.Gives (Λ : W.Limit 𝒰 k K) (F : FlatSheaf k U K) : Prop where
  neutral : W.Neutral 𝒰
  ht_le {ι : Type} [Finite ι] {X : W.Family ι} {Y x C} : Λ.To X Y → W.Fin X → (∀ᶠ n in 𝒰, (W n).ht x (X n) ≤ C) → F.Fin x Y ∧ F.ht x Y ≤ C
  exists_best {ι : Type} [Finite ι] (Y : K.Sub ι) : ∃ X, Λ.To X Y ∧ W.Fin X ∧ W.BestOn 𝒰 X {x | F.Fin x Y}
  tendsto_h0 {ι : Type} [Finite ι] {X' X : W.Family ι} {Y' Y x} : Λ.To X' Y' → Λ.To X Y → W.Fin X' → W.Fin X → W.Best 𝒰 X' x → W.Best 𝒰 X x → X' ≤ X →
    ∀ t, Tendsto (fun n => (W n).h0 x (X' n) (X n) t) 𝒰 (𝓝 (F.h0 x Y' Y t))

end Stages
end GaussianFoundations.Points.Construction.Flat
