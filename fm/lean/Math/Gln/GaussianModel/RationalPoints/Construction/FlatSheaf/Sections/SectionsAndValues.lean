import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Stage
import Gln.GaussianModel.RationalPoints.Construction.Peeling.SectionDegrees

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (c : Curve L Z) [c.Spectral] (U : Type) [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] {ι : Type} [Finite ι]

structure Spot where
  P : Piece c U
  x : U
  S : Set Site
  F : Axis c
  w : ℝ
  pole : Pole c
  grid : Grid c
  subset : P.vars.sites ⊆ S
  on_lo : On S P.lo
  on_hi : On S P.hi
  disjoint : Disjoint S F.sites
  notMem : F ∉ P.vars.axes
  pole_off : On Sᶜ pole.B
  pole_on : On F.sitesᶜ pole.B
  good : grid.Good
  dom : grid.y.Dom pole.B
  lt_w : grid.ε < w
  w_lt : w < F.width

variable {c U}

def _root_.GaussianFoundations.Points.Construction.Grid.odd (g : Grid c) (m : ℝ) : Z → ℝ := ∑ k ∈ .range ⌈m / g.ε⌉₊, min (m / g.ε - k) 1 • g.point (2 * k + 1)

def _root_.GaussianFoundations.Points.Construction.Grid.even (g : Grid c) (A : ℝ) : Finset ℕ := (Finset.range ⌈A / g.ε⌉₊).image (2 * ·)

namespace Spot
variable (σ : Spot c U) (s : Finset ℕ) (k : ℕ) (a : ℝ) (X : L.Sub ι)

abbrev D : Axis c → Z → ℝ := σ.P.vars.lift (σ.P.probe σ.x)

def width : ℝ := a - σ.P.form σ.x + σ.pole.order + σ.P.vars.ν σ.D

def movingSubsheaf : L.Sub ι := σ.pole.sheaf (σ.P.vars.ev σ.D σ.P.bot) (σ.P.vars.ev σ.D X)

def sec : L.Sub ι := σ.F.Γ (σ.movingSubsheaf X) ⊓ (σ.F.T σ.w).pow ι

def van : L.Sub Unit := σ.F.value σ.grid.y (σ.grid.odd (σ.w - σ.width a))

abbrev tr : PartialRankEmbedding σ.P.vars.Mov L := σ.P.vars.tr σ.grid.y (Grid.list k σ.D)

def val : L.Sub ι := σ.tr k σ.P.bot ⊔ σ.tr k X ⊓ (σ.grid.val k σ.pole.B).pow ι

def Free : Prop := ∀ k : ℕ, 2 * k + 1 ∈ s → σ.w - σ.width a ≤ k * σ.grid.ε

protected structure Has : Prop extends σ.P.Has X where
  on : On σ.S X

@[reducible] def narrow (w : ℝ) (l : σ.grid.ε < w) (l' : w < σ.F.width) : Spot c U := { σ with w := w, lt_w := l, w_lt := l' }

def probe (N : Submodule ℝ c.spectrum.N) [IsProbeSpace N] (θ : ShiftEquivariantMap U c.spectrum.N) : ShiftEquivariantMap (U × N) (Axis c → c.spectrum.N) :=
  .pi (Function.update (fun G => (ShiftEquivariantMap.proj G).comp (σ.P.probe.comp .fst)) σ.F ((ShiftEquivariantMap.subtype N).comp .snd + (-1 : ℝ) • θ.comp .fst))

theorem testMap_eq_update (N : Submodule ℝ c.spectrum.N) [IsProbeSpace N] (θ p) : σ.probe N θ p = Function.update (σ.P.probe p.1) σ.F (p.2 - θ p.1) := by
  funext G
  by_cases e : G = σ.F <;> simp [probe, e, sub_eq_add_neg]

variable [c.spectrum.Growth]

theorem lifts : σ.P.vars.Lifts (σ.P.probe σ.x) σ.D := Vars.lifts ..

abbrev wide : Vars c := σ.lifts.fits.wide

theorem new : σ.wide.New σ.F σ.w := ⟨σ.disjoint.mono_left σ.subset, σ.notMem, σ.good.pos.trans σ.lt_w, σ.w_lt⟩

abbrev vars : Vars c := σ.new.vars

def point : L.Sub ι := (σ.grid.J k σ.F ⊓ σ.vars.amb).pow ι ⊔ σ.val k X ⊓ (σ.F.T σ.w).pow ι

def values (X : ℕ → L.Sub ι) : L.Sub ι := σ.vars.amb.pow ι ⊓ s.inf fun k => σ.point k (X k)

abbrev Φ : L.Sub ι := σ.values s fun _ => X

def induce : L.Sub ι := X ⊓ σ.Φ s σ.P.top ⊔ σ.Φ s σ.P.bot

def Ψ : L.Sub ι := σ.induce s (σ.sec X ⊓ (σ.van a).pow ι)

end Spot
end GaussianFoundations.Points.Construction.Flat
