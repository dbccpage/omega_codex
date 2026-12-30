import Gln.Reciprocity.FontaineMazur.Local.Lattice.Shape.TowerRepresentation
import Gln.Reciprocity.FontaineMazur.Local.Lattice.BarycentreLaws
import Gln.Reciprocity.FontaineMazur.Local.Lipschitz.Main

noncomputable section

open Real NumberField CatZeroCone EuclideanCone FontaineMazurTheory.Fine FontaineMazurTheory.Boxes FontaineMazurTheory.Traces FontaineMazurTheory.Local.Lattice
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Local.Infinity.NoPoles

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace}
  {G : Ground Λ} [Registers G] {T : Tower K Ω G} {B : Base} {ι W A Z α : Type} [Fintype ι] [DecidableEq ι] [Fintype W]
  [Finite A] [Nonempty A] [Finite Z] [Nonempty Z]

variable (G) in
def upper {d : W → Λ} (h : Depth.Apart Finset.univ d) (s : ℕ) (κ : W → A → α) : G.points.Point A :=
  bary h fun w => (s : ℝ≥0) • G.points.info (κ w)

variable (A Z) in
def vertical (P : Points) : P.Point (A × Z) := P.sum (P.neg A) 0

def slack {P : Points} (β : P.Pairing) (y : P.Point (A × Z)) : ℝ := β.pair (vertical A Z P) y + log (Nat.card A)

variable (B) in
def nearest (σ : InfinitePlace B.E) (z : ℂ) : 𝓞 B.E := B.floor (Pi.single σ z)

variable (ι) in
def cube (h : ℕ) (r : Matrix ι ι (RealDigits (2 ^ h))) : Matrix ι ι ℂ := (2 ^ h : ℂ) • r.map realLift

variable (V : Rep T B ι) (σ : InfinitePlace B.E) (bad : Finset ℕ) (n : ℕ)

def reduced (k : K) : Matrix ι ι (Res B n) := (V.adic (T.gal k)).map (Ideal.Quotient.mk _)

def traceForm (k : K) : Matrix ι ι (Res B n) →+ Res B n := (Matrix.traceAddMonoidHom ι _).comp (.mulLeft (reduced V n k))

def reading (k : K) (a : Matrix ι ι ℂ) : Res B n := residue B n (nearest B σ (V.real k * a).trace)

def graph (C : Probe T.toSites W) (a : Z → Matrix ι ι ℂ) : G.points.Point (Matrix ι ι (Res B n) × Z) :=
  upper G C.apart (Fintype.card (ι × ι)) fun w z => traceForm V n (C.rep w).sheet z.1 - reading V σ n (C.rep w).sheet (a z.2)

structure IsWeightZero : Prop where
  weight : V.β = 0
  conductor : T.LogConductor
  traces : ∃ b, V.HasTraces σ bad b True
  tower_bad : T.bad ⊆ bad
  ramified : ∀ n, Primes.ramified (V.level n).Fixed ⊆ bad
  discr : ∃ d : ℝ, ∀ n : ℕ, logRootDiscr (V.level n).Fixed ≤ d * (n + 1)

abbrev fineGauge (c h : ℕ) : Gauge K := T.gauge (V.level (c * (h + 1))) (2 ^ h)

structure IsSpanningTraceSystem (g : Gauge K) (u l e : ℝ) (C : Probe T.toSites W) : Prop where
  mem : ∀ w, T.gal (C.rep w).sheet ∈ V.sub
  nonneg : ∀ w, 0 ≤ (C.rep w).u
  near : ∀ w, |(C.rep w).u + u - l| ≤ e
  fits : C.Fits bad g 1 u
  le_total : exp u ≤ totalSize C.depth
  total : |log (totalSize C.depth) - l| ≤ e
  spans : dist (upper G C.apart (Fintype.card (ι × ι)) fun w => ⇑(traceForm V n (C.rep w).sheet)) (G.points.whole _) ^ 2 ≤ e

variable {V bad n} {g : Gauge K} {u l e e' : ℝ} {C : Probe T.toSites W}

theorem IsSpanningTraceSystem.pos (h : IsSpanningTraceSystem V bad n g u l e C) : 0 < totalSize C.depth := (exp_pos u).trans_le h.le_total

theorem IsSpanningTraceSystem.mono (h : IsSpanningTraceSystem V bad n g u l e C) (le : e ≤ e') : IsSpanningTraceSystem V bad n g u l e' C :=
  { h with near w := (h.near w).trans le, total := h.total.trans le, spans := h.spans.trans le }

end FontaineMazurTheory.Local.Infinity.NoPoles
