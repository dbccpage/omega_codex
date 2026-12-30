import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Stage

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (c : Curve L Z) [c.Spectral] (U : Type) [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] (ι : Type) [Finite ι]

def Fills {T α : Type*} (lo hi : T → α) (A B : α) : Prop :=
  ∃ (n : ℕ) (e : Fin n ≃ T) (s : ℕ → α), s 0 = A ∧ s n = B ∧ ∀ i, lo (e i) = s i ∧ hi (e i) = s (i + 1)

structure Member where
  vars : Vars c
  probe : ShiftEquivariantMap U (Axis c → c.spectrum.N)
  (bot top : L.Sub ι)
  T : Type
  [fintype : Fintype T]
  (lo hi : T → L.Sub ι)
  chern : T → Form U
  χ : U → U → ℝ
  fills : Fills lo hi bot top
  subq (t x) : vars.IsFiniteDegreeSubquotient (probe x) (lo t) (hi t)
  deg_eq (t x) : vars.deg (probe x) (hi t) - vars.deg (probe x) (lo t) = (rk (hi t) - rk (lo t)) * chern t x
  memLp (t x) : MemLp (fun σ => σ) 2 (vars.slopes (probe x) (lo t) (hi t))

structure Ensemble where
  M : Type
  [fintype : Fintype M]
  member : M → Member c U ι
  weight : M → ℝ
  nonneg (m) : 0 ≤ weight m

attribute [instance] Member.fintype Ensemble.fintype
variable {c U ι} [FiniteDimensional ℝ U]

instance : CoeFun (Ensemble c U ι) fun E => E.M → Member c U ι := ⟨Ensemble.member⟩

namespace Member
variable (m : Member c U ι) (x v : U)

def size (t : m.T) : ℝ := rk (m.hi t) - rk (m.lo t)

def var (t : m.T) : ℝ := ∫ σ, (σ - m.chern t x) ^ 2 ∂m.vars.slopes (m.probe x) (m.lo t) (m.hi t)

def disc : ℝ := ∑ t, m.size t * (m.chern t).ch x v - m.χ x v

protected structure IsChainOnSites (S : Set Site) : Prop where
  subset : m.vars.sites ⊆ S
  bot : On S m.bot
  top : On S m.top
  lo (t) : On S (m.lo t)
  hi (t) : On S (m.hi t)

@[simps] def piece (m : Member c U Unit) (t : m.T) (g : Form U) : Piece c U := ⟨m.vars, m.probe, m.lo t, m.hi t, g, m.subq t⟩

end Member

namespace Ensemble
variable (E : Ensemble c U ι) (x v : U)

def size : ℝ := ∑ m, E.weight m * ∑ t, (E m).size t
def var : ℝ := ∑ m, E.weight m * ∑ t, (E m).var x t
def disc : ℝ := ∑ m, E.weight m * (E m).disc x v

structure Small (q : Form U) : Prop where
  var (y) : E.var y ≤ q y ^ 2
  disc (y u) : E.disc y u ≤ q y * q u

end Ensemble

structure Stage.Cover (W : Stage c U) extends Ensemble c U Unit where
  index : W.J ↪ Σ m, (member m).T
  piece_eq (j) : W j = (member (index j).1).piece (index j).2 (W j).form
  weight_eq (j) : W.weight j = 0 ∨ W.weight j = weight (index j).1

omit [FiniteDimensional ℝ U] in
theorem Stage.Cover.weight_le {W : Stage c U} (E : W.Cover) (j) : W.weight j ≤ E.weight (E.index j).1 :=
  (E.weight_eq j).elim (fun h => h ▸ E.nonneg _) Eq.le

def Stage.Cover.chern {W : Stage c U} (E : W.Cover) (j : W.J) : Form U := (E.member (E.index j).1).chern (E.index j).2

end GaussianFoundations.Points.Construction.Flat
