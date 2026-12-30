import Gln.GaussianModel.MaassForms.Defs.Representation
import Gln.GaussianModel.RankTwo.Arithmetic.PositionBoxes

noncomputable section

namespace RankTwoForms.Arithmetic
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Integers Maass Filter Topology MeasureTheory Set
open scoped BigOperators ENNReal

variable {L : Lin} [World L] {Θ : Integers.Theta L} {ι : Type} [Finite ι]

structure Closure (Θ : Integers.Theta L) where
  field : SubField L
  le : Θ.field ≤ field
  isClosure : IsClosure Θ.field field
  G : Type
  [group : Group G]
  [space : TopologicalSpace G]
  [isGroup : IsTopologicalGroup G]
  [compact : CompactSpace G]
  [t2 : T2Space G]
  gal : GalExt Θ.field field G
  act : LogLeg → PartialFieldEmb field L
  act_mem {ι : Type} [Finite ι] (t) {X : L.Sub ι} : field X → field (act t X)
  act_zero {ι : Type} [Finite ι] {X : L.Sub ι} : field X → act 0 X = X
  act_act {ι : Type} [Finite ι] (s t : LogLeg) {X : L.Sub ι} : field X → s.2.2 = 0 ∨ t.2.2 = 0 → act t (act s X) = act (s + t) X
  continuous_act {ι : Type} [Finite ι] {X : L.Sub ι} : field X → Continuous (act · X)
  act_base {ι : Type} [Finite ι] (t) {X : L.Sub ι} : Θ.field X → act t X = Θ.tr (posn t) X
  G' : Type
  [group' : Group G']
  [space' : TopologicalSpace G']
  [isGroup' : IsTopologicalGroup G']
  [compact' : CompactSpace G']
  [t2' : T2Space G']
  ground : SubField L
  constants_le_ground : constants L ≤ ground
  gal' : GalExt ground field G'
  inc : G →ₜ* G'
  gal_inc (g) : gal' (inc g) = gal g
  cls : C(G', RayClass)
  mem_range {g} : cls g = 0 → g ∈ range inc
  gal_base {ι : Type} [Finite ι] (g) {X : L.Sub ι} : Θ.field X → gal' g X = Θ.tr (0, 0, cls g) X
  act_gal' {ι : Type} [Finite ι] (t : LogLeg) (g) {X : L.Sub ι} : field X → t.2.2 = 0 → act t (gal' g X) = gal' g (act t X)
  exists_lift (c) : ∃ g, cls g = rayClass c ∧ ∀ {ι : Type} [Finite ι] (t u) {X : L.Sub ι}, field X → act (t, u, c) X = act (t, u, 0) (gal' g X)
  old : GaussianFoundations.Integers.Theta L
  isClosure_base : IsClosure old.field field
  auxiliary_comparison : old.field ≤ Θ.field
  act_original (t s) : act t (old.A s) = old.A (s + t.1)

attribute [instance] Closure.group Closure.space Closure.isGroup Closure.compact Closure.t2
attribute [instance] Closure.group' Closure.space' Closure.isGroup' Closure.compact' Closure.t2'

theorem Closure.act_gal (C : Closure Θ) (t : LogLeg) (g) {X : L.Sub ι} (m : C.field X) (z : t.2.2 = 0) : C.act t (C.gal g X) = C.gal g (C.act t X) :=
  C.gal_inc g ▸ C.act_gal' t _ m z

def remote : Filter LogLeg := comap Prod.fst atTop

theorem tendsto_remote {α : Type*} {l : Filter α} {σ : α → LogLeg} : Tendsto σ l remote ↔ Tendsto (fun i => (σ i).1) l atTop := tendsto_comap_iff
theorem tendsto_toLogPosition : Tendsto posn remote Posn.atTop := Posn.tendsto_atTop.2 tendsto_comap
theorem eventually_remote {P : LogLeg → Prop} : (∀ᶠ t in remote, P t) ↔ ∃ a, ∀ t : LogLeg, a ≤ t.1 → P t := by
  simpa [remote] using (atTop_basis.comap (Prod.fst : LogLeg → ℝ)).eventually_iff (q := P)
instance : remote.NeBot := (tendsto_remote (σ := fun t : ℝ => (t, 0)) |>.2 tendsto_id).neBot
instance : remote.IsCountablyGenerated := comap.isCountablyGenerated ..

def infinity : Ultrafilter LogLeg := .of remote

namespace Closure
variable (C : Closure Θ) (F : SubField L)

structure IsFunction (a : LogLeg → C.G → L.Sub ι) : Prop where
  sites : ∃ S : Set Site, S.Countable ∧ ∀ t g, On S (a t g)
  near : ∀ ε > 0, ∃ (κ : Type) (_ : Finite κ) (f : Mat κ ι) (A B : L.Sub κ), C.field A ∧ F B ∧
    ∀ᶠ t in remote, ∀ g, dist (a t g) ((A ⊓ C.act t (C.gal g B)).map f) ≤ ε

def germ (a : LogLeg → C.G → L.Sub ι) : (FieldUltrapower infinity L).Sub ι := ulim infinity (a · 1)

def germs : SubField (FieldUltrapower infinity L) := sInf {E | ∀ (ι : Type) [Finite ι] (a : _ → _ → L.Sub ι), C.IsFunction F a → E (C.germ a)}

structure Test where
  {ι κ : Type}
  [finite : Finite ι]
  [finite' : Finite κ]
  f : Mat ι κ
  a : LogLeg → C.G → L.Sub ι
  θ : ℝ
  isFunction : C.IsFunction C.field a
  mem (t g) : C.field (a t g)
  pos : 0 < θ

attribute [instance] Test.finite Test.finite'

variable [Sheaves L] [Places L] (Q : Square Θ) [Q.Crossings]

variable {C} in
def Test.value (T : C.Test) (x : PrimePlace L) (t : LogLeg) (g k : C.G) : ℝ :=
  ∫ s in 0..1, Remote.rkAt x.2 (s * (T.θ * Q.unit x)) T.f (C.gal k (T.a t g))

def RecursAtPlaces (b : RayPrime → ℝ) (t : ℕ → ℝ) (Λ γ : ℝ) (K : ℕ) (B : ℕ → Set (LogLeg × PrimePlace L)) (ξ : LogLeg) : Prop :=
  ∀ 𝒲 : Ultrafilter (PrimePlace L), ↑𝒲 ≤ most Θ.primes → ∀ (s : Finset C.Test) (d : ℕ) (F : C.G → EuclideanSpace ℝ (Fin d)),
    Continuous F → (∀ g, ‖F g‖ ≤ 1) → ∀ ε > 0, ∃ c > 0, ∃ᶠ n in atTop, ∃ σ ∈ Icc (t n) (t n + 4) ×ˢ Metric.closedBall 0 turnSize,
      ∀ S, window Θ.primes 1 (t n) S ≤ c →
      ∃ (x : Fin K → PrimePlace L) (g h : Fin K → C.G) (g₀ : C.G), ‖(K : ℝ)⁻¹ • ∑ k, b (x k).1 • F (g k * g₀)‖ + γ ≤ (∑ k, b (x k).1 ^ 2) / (2 * K) ∧
        ∀ k, ‖σ - (x k).1.leg.log - ξ‖ ≤ ε ∧ x k ∉ S ∧ (σ, x k) ∉ B n ∧ |b (x k).1| ≤ Λ ∧
          ∀ T ∈ s, |T.value Q (x k) σ (g k) (h k) - limUnder 𝒲 fun y => T.value Q y (y.1.leg.log + ξ) 1 1| ≤ ε

end Closure

class Closures : Prop where
  isClosure {L : Lin} [World L] [Sheaves L] [Places L] [Large L] {Θ : Integers.Theta L} (C : Closure Θ) :
    IsClosure (C.germs Θ.field) (C.germs C.field)

end RankTwoForms.Arithmetic
