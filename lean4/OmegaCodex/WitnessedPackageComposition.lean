import OmegaCodex.Presentation
import Computation.ReachCertificate
import ProjectionObstruction.DualWitness.GeneralCertificate
import Computation.CircuitCounting
import WitnessedDifference.BehavioralQuotient
import Computation.TuringRewriting
import Computation.PolyTimeClasses

/-!
# Witnessed Package Composition and Additive Certificate Cost (HYP-A-M2 / OWE-M2)

Formalizes sequential composition of witnessed presentation compressions and
step-bounded word-rewriting packages.

Separates:
1. Formal distinction: `WitnessedPackage` carries an emission-preserving
   `Compression` mapping pointed start states, explicit lists of declared
   `admissions` and `effects`, a certified move count `certSteps`, and a
   stated `workCost` under an explicit composition overhead `kappa`.
   `compose` preserves presentation equivalence (`Same`), accumulates
   `admissions` and `effects` monotonically, and obeys
   `workCost (g ∘ f) = workCost f + workCost g + kappa`.
2. Structural obstruction (`admission_cannot_vanish`): no admission carried by
   either factor can be dropped under `compose`.
3. Chain generalization (`PkgChain.collapse`) and `ReachCertificate` sequential
   move concatenation (`ReachCertPkg.seq`) via `ReachCertificate.run_append`.
4. Concrete `swapRules` witness evaluated via `decide`.

Lean 4 core only (`propext`, `Quot.sound` ceiling; zero `Classical.choice`, zero `sorry`).
AuthorityEffect: None.
-/

namespace OmegaCodex.WitnessedPackageComposition

open OmegaCodex.Presentation
open OmegaCodex.Computation.Rewriting
open OmegaCodex.Computation.ReachCertificate

universe u v w w₁ w₂ w₃

/-! ### Part 1: Generic Witnessed Package Composition over Presentations -/

/-- A step-bounded witnessed package mapping pointed presentation `p` to pointed
presentation `q`, with explicit unpriced `admissions`, declared `effects`, a
witnessed step count `certSteps`, and an explicit stated `workCost`. -/
structure WitnessedPackage {Context : Type u} {Readout : Type v}
    (Adm Eff : Type)
    (p : Pointed.{u, v, w₁} Context Readout)
    (q : Pointed.{u, v, w₂} Context Readout) where
  comp : Compression p.pres q.pres
  maps_start : comp.map p.start = q.start
  admissions : List Adm
  effects : List Eff
  certSteps : Nat
  workCost : Nat
  cost_covers_cert : certSteps ≤ workCost

namespace WitnessedPackage

/-- Any witnessed package preserves presentation emission equivalence (`Same`). -/
theorem same {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p : Pointed.{u, v, w₁} Context Readout}
    {q : Pointed.{u, v, w₂} Context Readout}
    (pkg : WitnessedPackage Adm Eff p q) : Same p q := by
  have hs := pkg.comp.same p.start
  change Same ⟨p.pres, p.start⟩ ⟨q.pres, pkg.comp.map p.start⟩ at hs
  rw [pkg.maps_start] at hs
  exact hs

/-- Identity witnessed package on any pointed presentation. -/
def refl {Context : Type u} {Readout : Type v} (Adm Eff : Type)
    (p : Pointed.{u, v, w} Context Readout) : WitnessedPackage Adm Eff p p where
  comp := Compression.refl p.pres
  maps_start := rfl
  admissions := []
  effects := []
  certSteps := 0
  workCost := 0
  cost_covers_cert := Nat.le_refl 0

/-- Sequential composition of two witnessed packages with explicit wiring overhead
`kappa` under the declared work measure. -/
def compose {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p : Pointed.{u, v, w₁} Context Readout}
    {q : Pointed.{u, v, w₂} Context Readout}
    {r : Pointed.{u, v, w₃} Context Readout}
    (g : WitnessedPackage Adm Eff q r)
    (f : WitnessedPackage Adm Eff p q)
    (kappa : Nat) : WitnessedPackage Adm Eff p r where
  comp := Compression.comp g.comp f.comp
  maps_start := by
    change g.comp.map (f.comp.map p.start) = r.start
    rw [f.maps_start, g.maps_start]
  admissions := f.admissions ++ g.admissions
  effects := f.effects ++ g.effects
  certSteps := f.certSteps + g.certSteps
  workCost := f.workCost + g.workCost + kappa
  cost_covers_cert :=
    Nat.le_trans (Nat.add_le_add f.cost_covers_cert g.cost_covers_cert)
      (Nat.le_add_right _ kappa)

theorem compose_preserves_same {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p : Pointed.{u, v, w₁} Context Readout}
    {q : Pointed.{u, v, w₂} Context Readout}
    {r : Pointed.{u, v, w₃} Context Readout}
    (g : WitnessedPackage Adm Eff q r)
    (f : WitnessedPackage Adm Eff p q)
    (_kappa : Nat) :
    Same p r :=
  Same.trans f.same g.same

theorem compose_admissions_iff {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p : Pointed.{u, v, w₁} Context Readout}
    {q : Pointed.{u, v, w₂} Context Readout}
    {r : Pointed.{u, v, w₃} Context Readout}
    (g : WitnessedPackage Adm Eff q r)
    (f : WitnessedPackage Adm Eff p q)
    (kappa : Nat) (a : Adm) :
    a ∈ (compose g f kappa).admissions ↔ a ∈ f.admissions ∨ a ∈ g.admissions := by
  simp only [compose, List.mem_append]

theorem compose_effects_iff {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p : Pointed.{u, v, w₁} Context Readout}
    {q : Pointed.{u, v, w₂} Context Readout}
    {r : Pointed.{u, v, w₃} Context Readout}
    (g : WitnessedPackage Adm Eff q r)
    (f : WitnessedPackage Adm Eff p q)
    (kappa : Nat) (e : Eff) :
    e ∈ (compose g f kappa).effects ↔ e ∈ f.effects ∨ e ∈ g.effects := by
  simp only [compose, List.mem_append]

theorem compose_workCost {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p : Pointed.{u, v, w₁} Context Readout}
    {q : Pointed.{u, v, w₂} Context Readout}
    {r : Pointed.{u, v, w₃} Context Readout}
    (g : WitnessedPackage Adm Eff q r)
    (f : WitnessedPackage Adm Eff p q)
    (kappa : Nat) :
    (compose g f kappa).workCost = f.workCost + g.workCost + kappa := rfl

theorem compose_certSteps_le {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p : Pointed.{u, v, w₁} Context Readout}
    {q : Pointed.{u, v, w₂} Context Readout}
    {r : Pointed.{u, v, w₃} Context Readout}
    (g : WitnessedPackage Adm Eff q r)
    (f : WitnessedPackage Adm Eff p q)
    (kappa : Nat) :
    (compose g f kappa).certSteps ≤ f.workCost + g.workCost + kappa :=
  (compose g f kappa).cost_covers_cert

/-- Structural obstruction against unpriced-input laundering: any admission in
either stage persists in the composed package's admissions list. -/
theorem admission_cannot_vanish {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p : Pointed.{u, v, w₁} Context Readout}
    {q : Pointed.{u, v, w₂} Context Readout}
    {r : Pointed.{u, v, w₃} Context Readout}
    (g : WitnessedPackage Adm Eff q r)
    (f : WitnessedPackage Adm Eff p q)
    (kappa : Nat) (a : Adm)
    (ha : a ∈ f.admissions ∨ a ∈ g.admissions) :
    a ∈ (compose g f kappa).admissions :=
  (compose_admissions_iff g f kappa a).mpr ha

end WitnessedPackage

/-! ### Part 2: Finite Chain Composition of Homogeneous-Universe Packages -/

/-- A sequential chain of compatible witnessed packages sharing universe `w`. -/
inductive PkgChain {Context : Type u} {Readout : Type v} (Adm Eff : Type) :
    Pointed.{u, v, w} Context Readout → Pointed.{u, v, w} Context Readout →
    Type (max (max u v) (w + 1)) where
  | nil (p : Pointed.{u, v, w} Context Readout) : PkgChain Adm Eff p p
  | cons {p q r : Pointed.{u, v, w} Context Readout}
      (head : WitnessedPackage.{u, v, w, w} Adm Eff p q)
      (kappa : Nat)
      (tail : PkgChain Adm Eff q r) : PkgChain Adm Eff p r

namespace PkgChain

def sumCosts {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p q : Pointed.{u, v, w} Context Readout} : PkgChain Adm Eff p q → Nat
  | .nil _ => 0
  | .cons h _ t => h.workCost + t.sumCosts

def sumKappas {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p q : Pointed.{u, v, w} Context Readout} : PkgChain Adm Eff p q → Nat
  | .nil _ => 0
  | .cons _ k t => k + t.sumKappas

def totalAdmissions {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p q : Pointed.{u, v, w} Context Readout} : PkgChain Adm Eff p q → List Adm
  | .nil _ => []
  | .cons h _ t => h.admissions ++ t.totalAdmissions

def totalEffects {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p q : Pointed.{u, v, w} Context Readout} : PkgChain Adm Eff p q → List Eff
  | .nil _ => []
  | .cons h _ t => h.effects ++ t.totalEffects

def collapse {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p q : Pointed.{u, v, w} Context Readout} :
    PkgChain Adm Eff p q → WitnessedPackage.{u, v, w, w} Adm Eff p q
  | .nil p => WitnessedPackage.refl Adm Eff p
  | .cons h k t => WitnessedPackage.compose t.collapse h k

theorem collapse_same {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p q : Pointed.{u, v, w} Context Readout}
    (ch : PkgChain Adm Eff p q) : Same p q :=
  ch.collapse.same

theorem collapse_workCost {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p q : Pointed.{u, v, w} Context Readout} :
    ∀ ch : PkgChain Adm Eff p q, ch.collapse.workCost = ch.sumCosts + ch.sumKappas
  | .nil _ => rfl
  | .cons h k t => by
    have ih := collapse_workCost t
    simp only [collapse, WitnessedPackage.compose, sumCosts, sumKappas, ih]
    omega

theorem collapse_admissions {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p q : Pointed.{u, v, w} Context Readout} :
    ∀ ch : PkgChain Adm Eff p q, ch.collapse.admissions = ch.totalAdmissions
  | .nil _ => rfl
  | .cons h k t => by
    simp only [collapse, WitnessedPackage.compose, totalAdmissions, collapse_admissions t]

theorem collapse_effects {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p q : Pointed.{u, v, w} Context Readout} :
    ∀ ch : PkgChain Adm Eff p q, ch.collapse.effects = ch.totalEffects
  | .nil _ => rfl
  | .cons h k t => by
    simp only [collapse, WitnessedPackage.compose, totalEffects, collapse_effects t]

end PkgChain

/-! ### Part 3: Sequential Rewrite-Certificate Composition (`ReachCertificate`) -/

/-- A step-bounded word-rewriting certificate from `s` to `t` under `RL`
together with its explicit admissions list and work budget. -/
structure ReachCertPkg (Adm : Type) (RL : Rules) (s t : Word) where
  cert : List Move
  validRun : OmegaCodex.Computation.ReachCertificate.run RL s cert = some t
  admissions : List Adm
  workCost : Nat
  cost_covers : cert.length ≤ workCost

namespace ReachCertPkg

/-- Sequential composition of word-rewriting certificate packages using
`ReachCertificate.run_append`. -/
def seq {Adm : Type} {RL : Rules} {s u t : Word}
    (p2 : ReachCertPkg Adm RL u t)
    (p1 : ReachCertPkg Adm RL s u)
    (kappa : Nat) : ReachCertPkg Adm RL s t where
  cert := p1.cert ++ p2.cert
  validRun := by
    rw [OmegaCodex.Computation.ReachCertificate.run_append, p1.validRun]
    exact p2.validRun
  admissions := p1.admissions ++ p2.admissions
  workCost := p1.workCost + p2.workCost + kappa
  cost_covers := by
    rw [List.length_append]
    exact Nat.le_trans (Nat.add_le_add p1.cost_covers p2.cost_covers) (Nat.le_add_right _ kappa)

theorem seq_cert_length {Adm : Type} {RL : Rules} {s u t : Word}
    (p2 : ReachCertPkg Adm RL u t) (p1 : ReachCertPkg Adm RL s u) (kappa : Nat) :
    (seq p2 p1 kappa).cert.length = p1.cert.length + p2.cert.length :=
  List.length_append

theorem seq_workCost {Adm : Type} {RL : Rules} {s u t : Word}
    (p2 : ReachCertPkg Adm RL u t) (p1 : ReachCertPkg Adm RL s u) (kappa : Nat) :
    (seq p2 p1 kappa).workCost = p1.workCost + p2.workCost + kappa := rfl

end ReachCertPkg

/-! ### Part 4: Concrete Kernel Witness on `swapRules` -/

def swapStep1 : ReachCertPkg String swapRules [1, 2, 2] [2, 1, 2] where
  cert := [(0, 0)]
  validRun := by decide
  admissions := ["swap_rule_12"]
  workCost := 1
  cost_covers := Nat.le_refl 1

def swapStep2 : ReachCertPkg String swapRules [2, 1, 2] [2, 2, 1] where
  cert := [(0, 1)]
  validRun := by decide
  admissions := ["swap_rule_12_shift1"]
  workCost := 1
  cost_covers := Nat.le_refl 1

def swapComposed : ReachCertPkg String swapRules [1, 2, 2] [2, 2, 1] :=
  ReachCertPkg.seq swapStep2 swapStep1 1

theorem swapComposed_cert : swapComposed.cert = [(0, 0), (0, 1)] := rfl

theorem swapComposed_valid_check :
    OmegaCodex.Computation.ReachCertificate.check swapRules [1, 2, 2] [2, 2, 1] swapComposed.cert = true := by
  decide

theorem swapComposed_reach :
    Reach (inRules swapRules) [1, 2, 2] [2, 2, 1] :=
  OmegaCodex.Computation.ReachCertificate.check_sound swapComposed_valid_check

theorem swapComposed_cost : swapComposed.workCost = 3 ∧ swapComposed.cert.length = 2 :=
  ⟨rfl, rfl⟩

/-! ### Part 5: Cost Monotonicity and Obstruction Witness Transport -/

theorem workCost_mono_left {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p : Pointed.{u, v, w₁} Context Readout}
    {q : Pointed.{u, v, w₂} Context Readout}
    {r : Pointed.{u, v, w₃} Context Readout}
    (g : WitnessedPackage Adm Eff q r)
    (f : WitnessedPackage Adm Eff p q)
    (kappa : Nat) :
    f.workCost ≤ (WitnessedPackage.compose g f kappa).workCost := by
  rw [WitnessedPackage.compose_workCost]
  omega

theorem workCost_mono_right {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p : Pointed.{u, v, w₁} Context Readout}
    {q : Pointed.{u, v, w₂} Context Readout}
    {r : Pointed.{u, v, w₃} Context Readout}
    (g : WitnessedPackage Adm Eff q r)
    (f : WitnessedPackage Adm Eff p q)
    (kappa : Nat) :
    g.workCost ≤ (WitnessedPackage.compose g f kappa).workCost := by
  rw [WitnessedPackage.compose_workCost]
  omega

theorem total_certSteps_le_workCost {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p q : Pointed.{u, v, w} Context Readout}
    (ch : PkgChain Adm Eff p q) :
    ch.collapse.certSteps ≤ ch.collapse.workCost :=
  ch.collapse.cost_covers_cert

theorem pkgChain_bounds_collapse_workCost {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p q : Pointed.{u, v, w} Context Readout}
    (ch : PkgChain Adm Eff p q) :
    ch.sumCosts ≤ ch.collapse.workCost ∧ ch.sumKappas ≤ ch.collapse.workCost := by
  rw [PkgChain.collapse_workCost]
  exact ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩

/-- Constructive distinguishing word separating two pointed presentations. -/
structure DistinguishingWitness {Context : Type u} {Readout : Type v}
    (p : Pointed.{u, v, w₁} Context Readout)
    (q : Pointed.{u, v, w₂} Context Readout) where
  word : List Context
  separates : p.emission word ≠ q.emission word

theorem DistinguishingWitness.refutes_same {Context : Type u} {Readout : Type v}
    {p : Pointed.{u, v, w₁} Context Readout}
    {q : Pointed.{u, v, w₂} Context Readout}
    (w : DistinguishingWitness p q) : ¬ Same p q := by
  intro hsame
  exact w.separates (congrFun hsame w.word)

def DistinguishingWitness.transport {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p₁ : Pointed.{u, v, w₁} Context Readout}
    {p₂ : Pointed.{u, v, w₂} Context Readout}
    {q₁ : Pointed.{u, v, w₃} Context Readout}
    {q₂ : Pointed.{u, v, w} Context Readout}
    (pkgP : WitnessedPackage Adm Eff p₁ p₂)
    (pkgQ : WitnessedPackage Adm Eff q₁ q₂)
    (w : DistinguishingWitness p₂ q₂) :
    DistinguishingWitness p₁ q₁ where
  word := w.word
  separates := by
    have hp : p₁.emission w.word = p₂.emission w.word :=
      congrFun (WitnessedPackage.same pkgP) w.word
    have hq : q₁.emission w.word = q₂.emission w.word :=
      congrFun (WitnessedPackage.same pkgQ) w.word
    rw [hp, hq]
    exact w.separates

theorem transport_via_packages {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p₁ : Pointed.{u, v, w₁} Context Readout}
    {p₂ : Pointed.{u, v, w₂} Context Readout}
    {q₁ : Pointed.{u, v, w₃} Context Readout}
    {q₂ : Pointed.{u, v, w} Context Readout}
    (pkgP : WitnessedPackage Adm Eff p₁ p₂)
    (pkgQ : WitnessedPackage Adm Eff q₁ q₂)
    (w : DistinguishingWitness p₂ q₂) :
    (DistinguishingWitness.transport pkgP pkgQ w).word = w.word ∧ ¬ Same p₁ q₁ :=
  ⟨rfl, (DistinguishingWitness.transport pkgP pkgQ w).refutes_same⟩

theorem obstruction_of_decideSame_false
    {Context Readout : Type} [DecidableEq Readout]
    {n m : Nat}
    (A : FinPresentation Context Readout n)
    (B : FinPresentation Context Readout m)
    (cs : List Context)
    (x : Fin n) (y : Fin m)
    (hfalse : decideSame A B cs x y = false) :
    ∃ word, WordOver cs word ∧ word.length < n * m ∧
      (⟨A.toPresentation, x⟩ : Pointed Context Readout).emission word ≠
      (⟨B.toPresentation, y⟩ : Pointed Context Readout).emission word :=
  distinguishing_word_lt A B cs x y hfalse

theorem fin_package_transport_obstruction
    {Context Readout Adm Eff : Type} [DecidableEq Readout]
    {n m : Nat}
    {p : Pointed.{0, 0, 0} Context Readout}
    {q : Pointed.{0, 0, 0} Context Readout}
    (A : FinPresentation Context Readout n)
    (B : FinPresentation Context Readout m)
    (cs : List Context)
    (x : Fin n) (y : Fin m)
    (pkgP : WitnessedPackage Adm Eff p ⟨A.toPresentation, x⟩)
    (pkgQ : WitnessedPackage Adm Eff q ⟨B.toPresentation, y⟩)
    (hfalse : decideSame A B cs x y = false) :
    ¬ Same p q ∧
      ∃ word, WordOver cs word ∧ word.length < n * m ∧ p.emission word ≠ q.emission word := by
  obtain ⟨word, hover, hlt, hne⟩ := obstruction_of_decideSame_false A B cs x y hfalse
  let w : DistinguishingWitness p q := DistinguishingWitness.transport pkgP pkgQ ⟨word, hne⟩
  exact ⟨w.refutes_same, word, hover, hlt, w.separates⟩

/-! ### Part 6: Non-Unit L1 Dual Witness on the Pentachoron K5 (HYP-A-M1) -/

open ProjectionObstruction.DualWitness

/-- Ordered edges of the complete graph `K₅` (5 vertices, 10 oriented edges `(u, v)` with `u < v`). -/
def pentachoronEdges : Fin 10 → Fin 5 × Fin 5
  | ⟨0, _⟩ => (⟨0, by decide⟩, ⟨1, by decide⟩)
  | ⟨1, _⟩ => (⟨0, by decide⟩, ⟨2, by decide⟩)
  | ⟨2, _⟩ => (⟨0, by decide⟩, ⟨3, by decide⟩)
  | ⟨3, _⟩ => (⟨0, by decide⟩, ⟨4, by decide⟩)
  | ⟨4, _⟩ => (⟨1, by decide⟩, ⟨2, by decide⟩)
  | ⟨5, _⟩ => (⟨1, by decide⟩, ⟨3, by decide⟩)
  | ⟨6, _⟩ => (⟨1, by decide⟩, ⟨4, by decide⟩)
  | ⟨7, _⟩ => (⟨2, by decide⟩, ⟨3, by decide⟩)
  | ⟨8, _⟩ => (⟨2, by decide⟩, ⟨4, by decide⟩)
  | ⟨9, _⟩ => (⟨3, by decide⟩, ⟨4, by decide⟩)

/-- Discrete coboundary operator `(d₀ γ)(u, v) = γ(v) - γ(u)` on `K₅`. -/
def pentachoronCoboundary (gamma : Fin 5 → Int) (e : Fin 10) : Int :=
  let (u, v) := pentachoronEdges e
  gamma v - gamma u

/-- Non-unit positive edge weights on `K₅`: `(2, 3, 1, 4, 2, 2, 3, 2, 1, 1)`. -/
def pentachoronWeights : Fin 10 → Nat
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 4
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 2
  | ⟨6, _⟩ => 3
  | ⟨7, _⟩ => 2
  | ⟨8, _⟩ => 1
  | ⟨9, _⟩ => 1

/-- Frustrated defect curvature on `K₅`: `(2, -4, 3, 0, 1, 0, 0, 0, -2, 2)`. -/
def pentachoronCurvature : Fin 10 → Int
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => -4
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => 0
  | ⟨6, _⟩ => 0
  | ⟨7, _⟩ => 0
  | ⟨8, _⟩ => -2
  | ⟨9, _⟩ => 2

/-- Non-unit weighted L1 discrete linear system on `K₅`. -/
def pentachoronSystem : DiscreteLinearSystem 10 5 where
  applyM := pentachoronCoboundary
  curvatureK := pentachoronCurvature
  weights := pentachoronWeights

/-- Cycle cocycle `Y = 2*(0→1→2→0) + (0→3→4→2→0)` on `K₅`: `(2, -3, 1, 0, 2, 0, 0, 0, -1, 1)`. -/
def pentachoronCocycle : Fin 10 → Int
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => -3
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 0
  | ⟨6, _⟩ => 0
  | ⟨7, _⟩ => 0
  | ⟨8, _⟩ => -1
  | ⟨9, _⟩ => 1

theorem pentachoronCocycle_box :
    ∀ e : Fin 10, Int.natAbs (pentachoronCocycle e) ≤ pentachoronSystem.weights e := by
  decide

theorem pentachoronCocycle_is_cocycle (gamma : Fin 5 → Int) :
    dotProduct pentachoronCocycle (pentachoronSystem.applyM gamma) = 0 := by
  simp [dotProduct, finSum, pentachoronSystem, pentachoronCoboundary, pentachoronEdges,
    pentachoronCocycle]
  omega

/-- Dual-witness certificate for `pentachoronSystem` constructed via `ofBoxCocycle` at `γ* = 0`. -/
def pentachoronCertificate : DualWitnessCertificateCore pentachoronSystem :=
  DualWitnessCertificateCore.ofBoxCocycle pentachoronSystem
    (fun _ => 0)
    pentachoronCocycle
    pentachoronCocycle_box
    pentachoronCocycle_is_cocycle
    (by decide)

theorem pentachoron_certificate_optimal (gamma : Fin 5 → Int) :
    pentachoronSystem.primalObjective pentachoronCertificate.gammaStar ≤
      pentachoronSystem.primalObjective gamma :=
  ofBoxCocycle_optimal pentachoronSystem
    (fun _ => 0)
    pentachoronCocycle
    pentachoronCocycle_box
    pentachoronCocycle_is_cocycle
    (by decide)
    gamma

/-- Non-zero target gauge `(0, 2, -1, 3, -2)` on `K₅`. -/
def pentachoronGaugeStar : Fin 5 → Int
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => -1
  | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => -2

/-- Gauge-shifted `K₅` system whose optimal gauge is non-zero `pentachoronGaugeStar`. -/
def pentachoronShiftedSystem : DiscreteLinearSystem 10 5 where
  applyM := pentachoronCoboundary
  curvatureK := fun e => pentachoronCurvature e + pentachoronCoboundary pentachoronGaugeStar e
  weights := pentachoronWeights

theorem pentachoronShifted_residual_eq (e : Fin 10) :
    pentachoronShiftedSystem.residual pentachoronGaugeStar e = pentachoronCurvature e := by
  simp [DiscreteLinearSystem.residual, pentachoronShiftedSystem]

theorem pentachoron_shifted_cocycle (gamma : Fin 5 → Int) :
    dotProduct pentachoronCocycle (pentachoronShiftedSystem.applyM gamma) = 0 :=
  pentachoronCocycle_is_cocycle gamma

def pentachoronShiftedCertificate : DualWitnessCertificateCore pentachoronShiftedSystem :=
  DualWitnessCertificateCore.ofBoxCocycle pentachoronShiftedSystem
    pentachoronGaugeStar
    pentachoronCocycle
    pentachoronCocycle_box
    pentachoron_shifted_cocycle
    (by decide)

theorem pentachoron_shifted_certificate_optimal (gamma : Fin 5 → Int) :
    pentachoronShiftedSystem.primalObjective pentachoronGaugeStar ≤
      pentachoronShiftedSystem.primalObjective gamma :=
  ofBoxCocycle_optimal pentachoronShiftedSystem
    pentachoronGaugeStar
    pentachoronCocycle
    pentachoronCocycle_box
    pentachoron_shifted_cocycle
    (by decide)
    gamma

theorem pentachoron_zero_gauge_suboptimal :
    pentachoronShiftedSystem.primalObjective pentachoronGaugeStar <
      pentachoronShiftedSystem.primalObjective (fun _ => 0) := by
  decide

/-- Bottleneck weights shrinking edge `e₀ = (0, 1)` capacity from `2` to `1`. -/
def pentachoronBottleneckWeights : Fin 10 → Nat
  | ⟨0, _⟩ => 1
  | e => pentachoronWeights e

/-- Bottleneck `K₅` system sharing curvature `pentachoronCurvature` with tighter weight on `e₀`. -/
def pentachoronBottleneckSystem : DiscreteLinearSystem 10 5 where
  applyM := pentachoronCoboundary
  curvatureK := pentachoronCurvature
  weights := pentachoronBottleneckWeights

theorem pentachoron_bottleneck_breaks_naive_cocycle :
    ¬ (∀ e : Fin 10, Int.natAbs (pentachoronCocycle e) ≤ pentachoronBottleneckSystem.weights e) := by
  intro h
  have h0 := h ⟨0, by decide⟩
  revert h0
  decide

/-- Rerouted cocycle `(1, -3, 1, 1, 2, 0, -1, 0, -1, 1)` shifting 1 unit onto path `0 → 4 → 1`. -/
def pentachoronReroutedCocycle : Fin 10 → Int
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => -3
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 0
  | ⟨6, _⟩ => -1
  | ⟨7, _⟩ => 0
  | ⟨8, _⟩ => -1
  | ⟨9, _⟩ => 1

theorem pentachoronReroutedCocycle_box :
    ∀ e : Fin 10,
      Int.natAbs (pentachoronReroutedCocycle e) ≤ pentachoronBottleneckSystem.weights e := by
  decide

theorem pentachoronReroutedCocycle_is_cocycle (gamma : Fin 5 → Int) :
    dotProduct pentachoronReroutedCocycle (pentachoronBottleneckSystem.applyM gamma) = 0 := by
  simp [dotProduct, finSum, pentachoronBottleneckSystem, pentachoronCoboundary,
    pentachoronEdges, pentachoronReroutedCocycle]
  omega

def pentachoronReroutedCertificate :
    DualWitnessCertificateCore pentachoronBottleneckSystem :=
  DualWitnessCertificateCore.ofBoxCocycle pentachoronBottleneckSystem
    (fun _ => 0)
    pentachoronReroutedCocycle
    pentachoronReroutedCocycle_box
    pentachoronReroutedCocycle_is_cocycle
    (by decide)

theorem pentachoron_rerouted_certificate_optimal (gamma : Fin 5 → Int) :
    pentachoronBottleneckSystem.primalObjective pentachoronReroutedCertificate.gammaStar ≤
      pentachoronBottleneckSystem.primalObjective gamma :=
  ofBoxCocycle_optimal pentachoronBottleneckSystem
    (fun _ => 0)
    pentachoronReroutedCocycle
    pentachoronReroutedCocycle_box
    pentachoronReroutedCocycle_is_cocycle
    (by decide)
    gamma

/-! ### Part 7: 5-Input Circuit Counting Lower Bound and Package Obstruction (HYP-A-M3) -/

open OmegaCodex.Computation.CircuitCounting

/-- Exact circuit count at `n = 5, s = 4` (`25401600`, note `5^2 * 6^2 * 7^2 * 8^2 * 9`),
    and counting failure at `n = 5, s = 6` (`251475840000 ≥ 2^32`). -/
theorem count_5_4_and_5_6 :
    circuitCount 5 4 = 25401600 ∧ ¬ circuitCount 5 6 < 2 ^ 2 ^ 5 :=
  ⟨rfl, by decide⟩

/-- Constructive 5-input Boolean function separation against all `≤ 5`-gate 2-input NAND
    circuits, built directly from `OmegaCodex.Computation.CircuitCounting.five_input_needs_six`
    (`propext`, `Quot.sound` only). -/
theorem five_input_fn_needs_six :
    ∃ f : (Fin 5 → Bool) → Bool, ∀ s' c, s' ≤ 5 → WF 5 s' c →
      ∃ x : Fin 5 → Bool, eval c x ≠ f x := by
  obtain ⟨t, ht, hno⟩ := OmegaCodex.Computation.CircuitCounting.five_input_needs_six
  have htl : t.length = (bitLists 5).length := by
    rw [length_bitLists]
    exact (mem_bitLists _ t).1 ht
  refine ⟨fun x => lookupD (bitLists 5) t (List.ofFn x), fun s' c hs hwf => ?_⟩
  by_cases hex : ∃ l, l ∈ bitLists 5 ∧ evalL c l ≠ lookupD (bitLists 5) t l
  · obtain ⟨l, hl, hne⟩ := hex
    have hlen := (mem_bitLists 5 l).1 hl
    refine ⟨fun i => l[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm), ?_⟩
    simp only [eval, ofFn_of_length l 5 hlen]
    exact hne
  · exfalso
    apply hno s' c hs hwf
    rw [← map_lookupD (bitLists 5) t (nodup_bitLists 5) htl]
    apply List.map_congr_left
    intro l hl
    apply Decidable.byContradiction
    intro hne
    exact hex ⟨l, hl, hne⟩

/-- One-step pointed presentation evaluating a Boolean function `f : (Fin n → Bool) → Bool`
    on any singleton context `[x]`. -/
def boolFnPointed {n : Nat} (f : (Fin n → Bool) → Bool) :
    Pointed.{0, 0, 0} (Fin n → Bool) Bool where
  pres := {
    State := Bool
    act := fun x _ => f x
    observe := id
  }
  start := false

theorem boolFnPointed_emission_singleton {n : Nat} (f : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) :
    (boolFnPointed f).emission [x] = f x :=
  rfl

/-- Transport of the 5-input `≤ 5`-gate circuit separation along witnessed compression packages
    into any pair of pointed presentations `(p, q)`. -/
theorem five_input_package_obstruction :
    ∃ f : (Fin 5 → Bool) → Bool,
      ∀ (s' : Nat) (c : Circuit), s' ≤ 5 → WF 5 s' c →
        ∀ {Adm Eff : Type}
          (p : Pointed.{0, 0, 0} (Fin 5 → Bool) Bool)
          (q : Pointed.{0, 0, 0} (Fin 5 → Bool) Bool),
          WitnessedPackage Adm Eff p (boolFnPointed f) →
          WitnessedPackage Adm Eff q (boolFnPointed (fun x : Fin 5 → Bool => eval c x)) →
          ¬ Same p q ∧ ∃ x : Fin 5 → Bool, p.emission [x] ≠ q.emission [x] := by
  obtain ⟨f, hf⟩ := five_input_fn_needs_six
  refine ⟨f, fun s' c hs hwf Adm Eff p q pkgP pkgQ => ?_⟩
  obtain ⟨x, hne⟩ := hf s' c hs hwf
  have hsep : (boolFnPointed f).emission [x] ≠
      (boolFnPointed (fun y : Fin 5 → Bool => eval c y)).emission [x] := by
    rw [boolFnPointed_emission_singleton, boolFnPointed_emission_singleton]
    exact fun h => hne h.symm
  let w : DistinguishingWitness p q := DistinguishingWitness.transport pkgP pkgQ ⟨[x], hsep⟩
  exact ⟨w.refutes_same, x, w.separates⟩

/-! ### Part 8: Dynamic Behavioral Quotient Perturbation (`HYP-B1`) -/

section DynamicBehavioralQuotient

open WitnessedDifference.BehavioralQuotient

def updateTransition {State Context : Type _} [DecidableEq State] [DecidableEq Context]
    (action : Context → State → State) (u : State) (ctx0 : Context) (tgt : State) :
    Context → State → State :=
  fun ctx s => if ctx = ctx0 ∧ s = u then tgt else action ctx s

def ReachesState {State Context : Type _}
    (action : Context → State → State) (src target : State) : Prop :=
  ∃ w : List Context, run action w src = target

theorem behavioralEq_iff_obs_and_succ {State Context Readout : Type _}
    (action : Context → State → State) (observe : State → Readout) (x y : State) :
    BehavioralEq action observe x y ↔
      observe x = observe y ∧ ∀ c : Context, BehavioralEq action observe (action c x) (action c y) := by
  constructor
  · intro h
    exact ⟨h [], fun c w => h (c :: w)⟩
  · intro ⟨hobs, hsucc⟩ word
    cases word with
    | nil => exact hobs
    | cons c rest => exact hsucc c rest

theorem withinClassUpdate_run_observe_eq {State Context Readout : Type _}
    [DecidableEq State] [DecidableEq Context]
    (action : Context → State → State) (observe : State → Readout)
    (u : State) (ctx0 : Context) (tgt : State)
    (hsim : BehavioralEq action observe (action ctx0 u) tgt) :
    ∀ (w : List Context) (s : State),
      observe (run (updateTransition action u ctx0 tgt) w s) = observe (run action w s) := by
  intro w
  induction w with
  | nil =>
    intro s
    rfl
  | cons c rest ih =>
    intro s
    change observe (run (updateTransition action u ctx0 tgt) rest
        (updateTransition action u ctx0 tgt c s)) =
      observe (run action rest (action c s))
    dsimp only [updateTransition]
    by_cases hhit : c = ctx0 ∧ s = u
    · rw [if_pos hhit, ih tgt]
      rcases hhit with ⟨rfl, rfl⟩
      exact (hsim rest).symm
    · rw [if_neg hhit, ih (action c s)]

theorem withinClassUpdate_behavioralEq_iff {State Context Readout : Type _}
    [DecidableEq State] [DecidableEq Context]
    (action : Context → State → State) (observe : State → Readout)
    (u : State) (ctx0 : Context) (tgt : State)
    (hsim : BehavioralEq action observe (action ctx0 u) tgt)
    (x y : State) :
    BehavioralEq (updateTransition action u ctx0 tgt) observe x y ↔
      BehavioralEq action observe x y := by
  constructor
  · intro h w
    have hx := withinClassUpdate_run_observe_eq action observe u ctx0 tgt hsim w x
    have hy := withinClassUpdate_run_observe_eq action observe u ctx0 tgt hsim w y
    exact hx.symm.trans ((h w).trans hy)
  · intro h w
    have hx := withinClassUpdate_run_observe_eq action observe u ctx0 tgt hsim w x
    have hy := withinClassUpdate_run_observe_eq action observe u ctx0 tgt hsim w y
    exact hx.trans ((h w).trans hy.symm)

theorem outsideCone_run_eq {State Context : Type _}
    [DecidableEq State] [DecidableEq Context]
    (action : Context → State → State) (u : State) (ctx0 : Context) (tgt : State) :
    ∀ (w : List Context) (s : State), ¬ ReachesState action s u →
      run (updateTransition action u ctx0 tgt) w s = run action w s := by
  intro w
  induction w with
  | nil =>
    intro s _
    rfl
  | cons c rest ih =>
    intro s hno
    have hsu : s ≠ u := fun h => hno ⟨[], h⟩
    have hnoNext : ¬ ReachesState action (action c s) u := by
      rintro ⟨v, hv⟩
      exact hno ⟨c :: v, hv⟩
    change run (updateTransition action u ctx0 tgt) rest
        (updateTransition action u ctx0 tgt c s) =
      run action rest (action c s)
    dsimp only [updateTransition]
    have hnot : ¬ (c = ctx0 ∧ s = u) := fun ⟨_, hs⟩ => hsu hs
    rw [if_neg hnot, ih (action c s) hnoNext]

theorem outsideCone_behavioralEq_iff {State Context Readout : Type _}
    [DecidableEq State] [DecidableEq Context]
    (action : Context → State → State) (observe : State → Readout)
    (u : State) (ctx0 : Context) (tgt : State)
    (x y : State)
    (hx : ¬ ReachesState action x u) (hy : ¬ ReachesState action y u) :
    BehavioralEq (updateTransition action u ctx0 tgt) observe x y ↔
      BehavioralEq action observe x y := by
  constructor
  · intro h w
    have hrx := outsideCone_run_eq action u ctx0 tgt w x hx
    have hry := outsideCone_run_eq action u ctx0 tgt w y hy
    have hxy := h w
    rw [hrx, hry] at hxy
    exact hxy
  · intro h w
    have hrx := outsideCone_run_eq action u ctx0 tgt w x hx
    have hry := outsideCone_run_eq action u ctx0 tgt w y hy
    rw [hrx, hry]
    exact h w

private def crossObs4 (s : Fin 4) : Bool := s == 3

private def crossAct4 (_ : Unit) (s : Fin 4) : Fin 4 :=
  if s == 2 || s == 3 then 3 else 0

theorem crossClassUpdate_splits_and_merges :
    let act' := updateTransition crossAct4 (1 : Fin 4) () (3 : Fin 4)
    BehavioralEq crossAct4 crossObs4 0 1 ∧
      ¬ BehavioralEq crossAct4 crossObs4 1 2 ∧
      ¬ BehavioralEq act' crossObs4 0 1 ∧
      BehavioralEq act' crossObs4 1 2 := by
  intro act'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w
    cases w with
    | nil => rfl
    | cons u rest =>
      have h0 : crossAct4 u 0 = (0 : Fin 4) := rfl
      have h1 : crossAct4 u 1 = (0 : Fin 4) := rfl
      change crossObs4 (run crossAct4 rest (crossAct4 u 0)) =
        crossObs4 (run crossAct4 rest (crossAct4 u 1))
      rw [h0, h1]
  · intro h
    have h1 := h [()]
    have h0 : crossObs4 (WitnessedDifference.BehavioralQuotient.run crossAct4 [()] 1) = false := rfl
    have h3 : crossObs4 (WitnessedDifference.BehavioralQuotient.run crossAct4 [()] 2) = true := rfl
    rw [h0, h3] at h1
    exact Bool.noConfusion h1
  · intro h
    have h1 := h [()]
    have h0 : crossObs4 (WitnessedDifference.BehavioralQuotient.run act' [()] 0) = false := rfl
    have h3 : crossObs4 (WitnessedDifference.BehavioralQuotient.run act' [()] 1) = true := rfl
    rw [h0, h3] at h1
    exact Bool.noConfusion h1
  · intro w
    cases w with
    | nil => rfl
    | cons u rest =>
      cases u
      have h1 : act' () 1 = 3 := rfl
      have h2 : act' () 2 = 3 := rfl
      change crossObs4 (run act' rest (act' () 1)) =
        crossObs4 (run act' rest (act' () 2))
      rw [h1, h2]

end DynamicBehavioralQuotient

/-! ### Part 9: Clocked `TM0` Semantics, `CleanTM0` Composition, & `allTrue` Separation (`HYP-N1-M0` / Partial `OWE-54` Part (a)) -/

section CleanTM0CostModel

open OmegaCodex.Computation.TuringRewriting
open OmegaCodex.Computation.PolyTimeClasses

abbrev TmCell : Type := Option Bool

def encodeRight : List Bool → List TmCell
  | [] => []
  | b :: bs => some b :: encodeRight bs

def initCfg (q0 : Nat) : List Bool → Cfg TmCell Nat
  | [] => { q := q0, head := none, left := [], right := [] }
  | b :: bs => { q := q0, head := some b, left := [], right := encodeRight bs }

def readBits : List TmCell → List Bool
  | [] => []
  | none :: _ => []
  | some b :: rest => b :: readBits rest

def decodeCfg {Λ : Type} (c : Cfg TmCell Λ) : List Bool :=
  match c.head with
  | none => []
  | some b => b :: readBits c.right

private def countCell : TmCell → Nat
  | none => 0
  | some _ => 1

def countSomeList : List TmCell → Nat
  | [] => 0
  | cell :: rest => countCell cell + countSomeList rest

def countSomeCfg {Λ : Type} (c : Cfg TmCell Λ) : Nat :=
  countCell c.head + countSomeList c.left + countSomeList c.right

def runClocked {Γ Λ : Type} [Inhabited Γ] (M : Machine Γ Λ) :
    Nat → Cfg Γ Λ → Cfg Γ Λ × Nat
  | 0, c => (c, 0)
  | k + 1, c =>
    match step M c with
    | none => (c, 0)
    | some c' =>
      let res := runClocked M k c'
      (res.1, res.2 + 1)

private theorem readBits_encodeRight (w : List Bool) : readBits (encodeRight w) = w := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp only [encodeRight, readBits, ih]

theorem decodeCfg_initCfg (q0 : Nat) (w : List Bool) : decodeCfg (initCfg q0 w) = w := by
  cases w with
  | nil => rfl
  | cons b bs => simp only [initCfg, decodeCfg, readBits_encodeRight]

theorem readBits_length_le_countSome (cs : List TmCell) :
    (readBits cs).length ≤ countSomeList cs := by
  induction cs with
  | nil => exact Nat.le_refl 0
  | cons cell rest ih =>
    cases cell with
    | none =>
      dsimp only [readBits, List.length_nil]
      exact Nat.zero_le _
    | some b =>
      dsimp only [readBits, List.length_cons, countSomeList, countCell]
      omega

private theorem decodeCfg_length_le_countSome {Λ : Type} (c : Cfg TmCell Λ) :
    (decodeCfg c).length ≤ countSomeCfg c := by
  dsimp only [decodeCfg, countSomeCfg]
  cases h : c.head with
  | none => exact Nat.zero_le _
  | some b =>
    dsimp only [List.length_cons, countCell]
    have hrb := readBits_length_le_countSome c.right
    omega

private theorem countSomeList_encodeRight (w : List Bool) :
    countSomeList (encodeRight w) = w.length := by
  induction w with
  | nil => rfl
  | cons _ bs ih =>
    dsimp only [encodeRight, countSomeList, countCell, List.length_cons]
    omega

private theorem countSomeCfg_initCfg (q0 : Nat) (w : List Bool) :
    countSomeCfg (initCfg q0 w) = w.length := by
  cases w with
  | nil => rfl
  | cons _ bs =>
    dsimp only [initCfg, countSomeCfg, countSomeList, countCell, List.length_cons]
    rw [countSomeList_encodeRight]
    omega

theorem step_countSome_le {Λ : Type} (M : Machine TmCell Λ) (c c' : Cfg TmCell Λ)
    (hstep : step M c = some c') :
    countSomeCfg c' ≤ countSomeCfg c + 1 := by
  dsimp only [step] at hstep
  cases hM : M c.q c.head with
  | none => rw [hM] at hstep; cases hstep
  | some trans =>
    rcases trans with ⟨q', stmt⟩
    rw [hM] at hstep
    cases stmt with
    | write cell =>
      dsimp only at hstep
      cases hstep
      dsimp only [countSomeCfg]
      have hcell : countCell cell ≤ 1 := match cell with
        | none => Nat.zero_le 1
        | some _ => Nat.le_refl 1
      omega
    | moveLeft =>
      cases hl : c.left with
      | nil =>
        rw [hl] at hstep
        dsimp only at hstep
        cases hstep
        have hhd0 : ([] : List TmCell).headD default = none := rfl
        have htl0 : ([] : List TmCell).tail = [] := rfl
        dsimp only [countSomeCfg, countSomeList]
        rw [hhd0, htl0]
        dsimp only [countSomeList, countCell]
        omega
      | cons l ls =>
        rw [hl] at hstep
        dsimp only at hstep
        cases hstep
        have hhd1 : (l :: ls).headD default = l := rfl
        have htl1 : (l :: ls).tail = ls := rfl
        dsimp only [countSomeCfg]
        rw [hl, hhd1, htl1]
        dsimp only [countSomeList]
        omega
    | moveRight =>
      cases hr : c.right with
      | nil =>
        rw [hr] at hstep
        dsimp only at hstep
        cases hstep
        have hhd0 : ([] : List TmCell).headD default = none := rfl
        have htl0 : ([] : List TmCell).tail = [] := rfl
        dsimp only [countSomeCfg, countSomeList]
        rw [hhd0, htl0]
        dsimp only [countSomeList, countCell]
        omega
      | cons r rs =>
        rw [hr] at hstep
        dsimp only at hstep
        cases hstep
        have hhd1 : (r :: rs).headD default = r := rfl
        have htl1 : (r :: rs).tail = rs := rfl
        dsimp only [countSomeCfg]
        rw [hr, hhd1, htl1]
        dsimp only [countSomeList]
        omega

theorem runClocked_steps_le {Γ Λ : Type} [Inhabited Γ] (M : Machine Γ Λ) :
    ∀ (k : Nat) (c : Cfg Γ Λ), (runClocked M k c).2 ≤ k
  | 0, _ => Nat.le_refl 0
  | k + 1, c => by
    simp only [runClocked]
    cases step M c with
    | none => exact Nat.zero_le _
    | some c' => exact Nat.add_le_add_right (runClocked_steps_le M k c') 1

private theorem runClocked_countSome_le {Λ : Type} (M : Machine TmCell Λ) :
    ∀ (k : Nat) (c : Cfg TmCell Λ),
      countSomeCfg (runClocked M k c).1 ≤ countSomeCfg c + (runClocked M k c).2
  | 0, c => Nat.le_refl _
  | k + 1, c => by
    cases hs : step M c with
    | none =>
      have hr : runClocked M (k + 1) c = (c, 0) := by
        dsimp only [runClocked]
        rw [hs]
      rw [hr]
      exact Nat.le_refl _
    | some c' =>
      have hrfst : (runClocked M (k + 1) c).1 = (runClocked M k c').1 := by
        dsimp only [runClocked]
        rw [hs]
      have hrsnd : (runClocked M (k + 1) c).2 = (runClocked M k c').2 + 1 := by
        dsimp only [runClocked]
        rw [hs]
      rw [hrfst, hrsnd]
      have ih := runClocked_countSome_le M k c'
      have hsc := step_countSome_le M c c' hs
      omega

theorem runClocked_size_law (M : Machine TmCell Nat) (q0 : Nat) (k : Nat) (x : List Bool) :
    (decodeCfg (runClocked M k (initCfg q0 x)).1).length ≤
      (runClocked M k (initCfg q0 x)).2 + x.length := by
  have h1 := decodeCfg_length_le_countSome (runClocked M k (initCfg q0 x)).1
  have h2 := runClocked_countSome_le M k (initCfg q0 x)
  have h3 := countSomeCfg_initCfg q0 x
  omega

private theorem step_eq_none_iff {Γ Λ : Type} [Inhabited Γ]
    (M : Machine Γ Λ) (c : Cfg Γ Λ) :
    step M c = none ↔ M c.q c.head = none := by
  dsimp only [step]
  cases h : M c.q c.head with
  | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | some trans =>
    rcases trans with ⟨q', stmt⟩
    cases stmt with
    | write _ => constructor <;> intro hbad <;> cases hbad
    | moveLeft =>
      cases c.left <;> constructor <;> intro hbad <;> cases hbad
    | moveRight =>
      cases c.right <;> constructor <;> intro hbad <;> cases hbad

private theorem runClocked_halt_mono {Γ Λ : Type} [Inhabited Γ] (M : Machine Γ Λ)
    (b : Nat) :
    ∀ (c : Cfg Γ Λ),
      step M (runClocked M b c).1 = none →
      ∀ b' : Nat, (runClocked M b c).2 ≤ b' →
        runClocked M b' c = runClocked M b c := by
  induction b with
  | zero =>
    intro c hhalt b' _
    dsimp only [runClocked] at hhalt ⊢
    cases b' with
    | zero => rfl
    | succ m =>
      dsimp only [runClocked]
      rw [hhalt]
  | succ k ih =>
    intro c hhalt b' hge
    cases hs : step M c with
    | none =>
      have hr : runClocked M (k + 1) c = (c, 0) := by
        dsimp only [runClocked]
        rw [hs]
      rw [hr]
      cases b' with
      | zero => rfl
      | succ m =>
        dsimp only [runClocked]
        rw [hs]
    | some c' =>
      have hr : runClocked M (k + 1) c = ((runClocked M k c').1, (runClocked M k c').2 + 1) := by
        dsimp only [runClocked]
        rw [hs]
      rw [hr] at hhalt hge ⊢
      cases b' with
      | zero =>
        dsimp only at hge
        exact False.elim (Nat.not_succ_le_zero _ hge)
      | succ m =>
        dsimp only [runClocked]
        rw [hs]
        dsimp only at hge ⊢
        have hm : (runClocked M k c').2 ≤ m := Nat.le_of_succ_le_succ hge
        rw [ih c' hhalt m hm]

structure CleanTM0 where
  start : Nat
  mach : Machine TmCell Nat
  fuel : List Bool → Nat
  halted : ∀ x : List Bool,
    step mach (runClocked mach (fuel x) (initCfg start x)).1 = none
  clean : ∀ x : List Bool,
    let c := (runClocked mach (fuel x) (initCfg start x)).1
    c = initCfg c.q (decodeCfg c)

def seqMachine (M1 M2 : Machine TmCell Nat) (m2Start : Nat) : Machine TmCell Nat :=
  fun q hd =>
    if q % 2 == 0 then
      match M1 (q / 2) hd with
      | some (q', st) => some (2 * q', st)
      | none => some (2 * m2Start + 1, .write hd)
    else
      match M2 (q / 2) hd with
      | some (q', st) => some (2 * q' + 1, st)
      | none => none

private def liftL (c : Cfg TmCell Nat) : Cfg TmCell Nat :=
  { c with q := 2 * c.q }

private def liftR (c : Cfg TmCell Nat) : Cfg TmCell Nat :=
  { c with q := 2 * c.q + 1 }

private theorem step_seqMachine_liftR (M1 M2 : Machine TmCell Nat) (m2Start : Nat)
    (c : Cfg TmCell Nat) :
    step (seqMachine M1 M2 m2Start) (liftR c) =
      match step M2 c with
      | none => none
      | some c' => some (liftR c') := by
  have hmod1 : (2 * c.q + 1) % 2 = 1 := by omega
  have hmod : ((2 * c.q + 1) % 2 == 0) = false := by rw [hmod1]; rfl
  have hdiv : (2 * c.q + 1) / 2 = c.q := by omega
  dsimp only [step, liftR, seqMachine]
  rw [hmod, if_neg (fun h => Bool.noConfusion h), hdiv]
  cases h2 : M2 c.q c.head with
  | none => rfl
  | some trans =>
    rcases trans with ⟨q', stmt⟩
    cases stmt with
    | write _ => rfl
    | moveLeft => cases c.left <;> rfl
    | moveRight => cases c.right <;> rfl

private theorem runClocked_seqMachine_liftR (M1 M2 : Machine TmCell Nat) (m2Start : Nat) :
    ∀ (b : Nat) (c : Cfg TmCell Nat),
      runClocked (seqMachine M1 M2 m2Start) b (liftR c) =
        let res := runClocked M2 b c
        (liftR res.1, res.2)
  | 0, _ => rfl
  | b + 1, c => by
    simp only [runClocked, step_seqMachine_liftR]
    cases step M2 c with
    | none => rfl
    | some c' =>
      simp only [runClocked_seqMachine_liftR M1 M2 m2Start b c']

private theorem step_seqMachine_liftL_some (M1 M2 : Machine TmCell Nat) (m2Start : Nat)
    (c c' : Cfg TmCell Nat) (hs : step M1 c = some c') :
    step (seqMachine M1 M2 m2Start) (liftL c) = some (liftL c') := by
  have hmod0 : (2 * c.q) % 2 = 0 := by omega
  have hmod : ((2 * c.q) % 2 == 0) = true := by rw [hmod0]; rfl
  have hdiv : (2 * c.q) / 2 = c.q := by omega
  dsimp only [step, liftL, seqMachine] at hs ⊢
  rw [hmod, if_pos rfl, hdiv]
  cases h1 : M1 c.q c.head with
  | none => rw [h1] at hs; cases hs
  | some trans =>
    rw [h1] at hs
    rcases trans with ⟨q', stmt⟩
    cases stmt with
    | write _ => dsimp only at hs ⊢; cases hs; rfl
    | moveLeft => dsimp only at hs ⊢; cases hs; dsimp only [liftL]
    | moveRight => dsimp only at hs ⊢; cases hs; dsimp only [liftL]

private def withQ {Γ Λ : Type} (q' : Λ) (c : Cfg Γ Λ) : Cfg Γ Λ :=
  { q := q', head := c.head, left := c.left, right := c.right }

private theorem step_seqMachine_liftL_none (M1 M2 : Machine TmCell Nat) (m2Start : Nat)
    (c : Cfg TmCell Nat) (hs : step M1 c = none) :
    step (seqMachine M1 M2 m2Start) (liftL c) =
      some (liftR (withQ m2Start c)) := by
  have hm : M1 c.q c.head = none := (step_eq_none_iff M1 c).mp hs
  have hmod0 : (2 * c.q) % 2 = 0 := by omega
  have hmod : ((2 * c.q) % 2 == 0) = true := by rw [hmod0]; rfl
  have hdiv : (2 * c.q) / 2 = c.q := by omega
  dsimp only [step, liftL, liftR, seqMachine, withQ]
  rw [hmod, if_pos rfl, hdiv, hm]

private theorem runClocked_seqMachine_liftL (M1 M2 : Machine TmCell Nat) (m2Start : Nat)
    (k1 : Nat) :
    ∀ (c : Cfg TmCell Nat) (b k2 : Nat),
      step M1 (runClocked M1 k1 c).1 = none →
      step M2 (runClocked M2 k2 (withQ m2Start (runClocked M1 k1 c).1)).1 = none →
      (runClocked M1 k1 c).2 + 1 +
          (runClocked M2 k2 (withQ m2Start (runClocked M1 k1 c).1)).2 ≤ b →
      runClocked (seqMachine M1 M2 m2Start) b (liftL c) =
        (liftR (runClocked M2 k2 (withQ m2Start (runClocked M1 k1 c).1)).1,
          (runClocked M1 k1 c).2 + 1 +
            (runClocked M2 k2 (withQ m2Start (runClocked M1 k1 c).1)).2) := by
  induction k1 with
  | zero =>
    intro c b k2 h1 h2 hb
    have hr1fst : (runClocked M1 0 c).1 = c := rfl
    have hr1snd : (runClocked M1 0 c).2 = 0 := rfl
    rw [hr1fst] at h1 h2 hb ⊢
    rw [hr1snd] at hb ⊢
    cases b with
    | zero => exfalso; omega
    | succ b' =>
      have hsr := step_seqMachine_liftL_none M1 M2 m2Start c h1
      dsimp only [runClocked]
      rw [hsr]
      dsimp only
      rw [runClocked_seqMachine_liftR]
      have hb' : (runClocked M2 k2 (withQ m2Start c)).2 ≤ b' := by omega
      rw [runClocked_halt_mono M2 k2 (withQ m2Start c) h2 b' hb']
      dsimp only
      exact Prod.ext rfl (by omega)
  | succ m ih =>
    intro c b k2 h1 h2 hb
    cases hs1 : step M1 c with
    | none =>
      have hr1fst : (runClocked M1 (m + 1) c).1 = c := by
        dsimp only [runClocked]
        rw [hs1]
      have hr1snd : (runClocked M1 (m + 1) c).2 = 0 := by
        dsimp only [runClocked]
        rw [hs1]
      rw [hr1fst] at h2 hb ⊢
      rw [hr1snd] at hb ⊢
      cases b with
      | zero => exfalso; omega
      | succ b' =>
        have hsr := step_seqMachine_liftL_none M1 M2 m2Start c hs1
        dsimp only [runClocked]
        rw [hsr]
        dsimp only
        rw [runClocked_seqMachine_liftR]
        have hb' : (runClocked M2 k2 (withQ m2Start c)).2 ≤ b' := by omega
        rw [runClocked_halt_mono M2 k2 (withQ m2Start c) h2 b' hb']
        dsimp only
        exact Prod.ext rfl (by omega)
    | some c' =>
      have hr1fst : (runClocked M1 (m + 1) c).1 = (runClocked M1 m c').1 := by
        dsimp only [runClocked]
        rw [hs1]
      have hr1snd : (runClocked M1 (m + 1) c).2 = (runClocked M1 m c').2 + 1 := by
        dsimp only [runClocked]
        rw [hs1]
      rw [hr1fst] at h1 h2 hb ⊢
      rw [hr1snd] at hb ⊢
      cases b with
      | zero => exfalso; omega
      | succ b' =>
        have hstep := step_seqMachine_liftL_some M1 M2 m2Start c c' hs1
        dsimp only [runClocked]
        rw [hstep]
        dsimp only
        have hb' : (runClocked M1 m c').2 + 1 +
            (runClocked M2 k2 (withQ m2Start (runClocked M1 m c').1)).2 ≤ b' := by omega
        rw [ih c' b' k2 h1 h2 hb']
        dsimp only
        exact Prod.ext rfl (by omega)

private theorem cfg_with_q_eq_init {q' q0 : Nat} {c : Cfg TmCell Nat} {w : List Bool}
    (h : c = initCfg q0 w) :
    withQ q' c = initCfg q' w := by
  rw [h]
  cases w <;> rfl

private theorem liftL_initCfg (q0 : Nat) (w : List Bool) :
    liftL (initCfg q0 w) = initCfg (2 * q0) w := by
  cases w <;> rfl

private theorem liftR_initCfg (q0 : Nat) (w : List Bool) :
    liftR (initCfg q0 w) = initCfg (2 * q0 + 1) w := by
  cases w <;> rfl

private def cleanRun (p : CleanTM0) (x : List Bool) : List Bool × Nat :=
  let res := runClocked p.mach (p.fuel x) (initCfg p.start x)
  (decodeCfg res.1, res.2)

private theorem cleanTM0_handoff (q p : CleanTM0) (x : List Bool) :
    withQ q.start (runClocked p.mach (p.fuel x) (initCfg p.start x)).1 =
      initCfg q.start (cleanRun p x).1 :=
  cfg_with_q_eq_init (p.clean x)

private theorem seqCleanTM0_run_eq (q p : CleanTM0) (x : List Bool) :
    runClocked (seqMachine p.mach q.mach q.start)
        (p.fuel x + 1 + q.fuel (cleanRun p x).1)
        (initCfg (2 * p.start) x) =
      (liftR (runClocked q.mach (q.fuel (cleanRun p x).1) (initCfg q.start (cleanRun p x).1)).1,
        (runClocked p.mach (p.fuel x) (initCfg p.start x)).2 + 1 +
          (runClocked q.mach (q.fuel (cleanRun p x).1) (initCfg q.start (cleanRun p x).1)).2) := by
  have hc2 := cleanTM0_handoff q p x
  have hr1_le := runClocked_steps_le p.mach (p.fuel x) (initCfg p.start x)
  have hr2_le := runClocked_steps_le q.mach (q.fuel (cleanRun p x).1)
    (initCfg q.start (cleanRun p x).1)
  have hseq := runClocked_seqMachine_liftL p.mach q.mach q.start
    (p.fuel x) (initCfg p.start x)
    (p.fuel x + 1 + q.fuel (cleanRun p x).1) (q.fuel (cleanRun p x).1)
    (p.halted x)
    (by rw [hc2]; exact q.halted (cleanRun p x).1)
    (by rw [hc2]; omega)
  rw [liftL_initCfg] at hseq
  rw [hseq, hc2]

private theorem clean_liftR {c : Cfg TmCell Nat}
    (h : c = initCfg c.q (decodeCfg c)) :
    liftR c = initCfg (liftR c).q (decodeCfg (liftR c)) := by
  have hq : (liftR c).q = 2 * c.q + 1 := rfl
  have hd : decodeCfg (liftR c) = decodeCfg c := rfl
  rw [hq, hd]
  generalize decodeCfg c = w at h ⊢
  generalize c.q = q0 at h ⊢
  rw [h]
  exact liftR_initCfg q0 w

def seqCleanTM0 (q p : CleanTM0) : CleanTM0 where
  start := 2 * p.start
  mach := seqMachine p.mach q.mach q.start
  fuel := fun x => p.fuel x + 1 + q.fuel (cleanRun p x).1
  halted := fun x => by
    change step (seqMachine p.mach q.mach q.start)
      (runClocked (seqMachine p.mach q.mach q.start)
        (p.fuel x + 1 + q.fuel (cleanRun p x).1)
        (initCfg (2 * p.start) x)).1 = none
    rw [seqCleanTM0_run_eq q p x]
    dsimp only
    rw [step_seqMachine_liftR, q.halted (cleanRun p x).1]
  clean := fun x => by
    change (runClocked (seqMachine p.mach q.mach q.start)
        (p.fuel x + 1 + q.fuel (cleanRun p x).1)
        (initCfg (2 * p.start) x)).1 =
      initCfg (runClocked (seqMachine p.mach q.mach q.start)
        (p.fuel x + 1 + q.fuel (cleanRun p x).1)
        (initCfg (2 * p.start) x)).1.q
        (decodeCfg (runClocked (seqMachine p.mach q.mach q.start)
          (p.fuel x + 1 + q.fuel (cleanRun p x).1)
          (initCfg (2 * p.start) x)).1)
    rw [seqCleanTM0_run_eq q p x]
    dsimp only
    exact clean_liftR (q.clean (cleanRun p x).1)

theorem seqCleanTM0_out (q p : CleanTM0) (x : List Bool) :
    (cleanRun (seqCleanTM0 q p) x).1 = (cleanRun q (cleanRun p x).1).1 := by
  change decodeCfg (runClocked (seqMachine p.mach q.mach q.start)
      (p.fuel x + 1 + q.fuel (cleanRun p x).1)
      (initCfg (2 * p.start) x)).1 = (cleanRun q (cleanRun p x).1).1
  rw [seqCleanTM0_run_eq q p x]
  rfl

theorem seqCleanTM0_steps (q p : CleanTM0) (x : List Bool) :
    (cleanRun (seqCleanTM0 q p) x).2 =
      (cleanRun p x).2 + 1 + (cleanRun q (cleanRun p x).1).2 := by
  change (runClocked (seqMachine p.mach q.mach q.start)
      (p.fuel x + 1 + q.fuel (cleanRun p x).1)
      (initCfg (2 * p.start) x)).2 =
    (cleanRun p x).2 + 1 + (cleanRun q (cleanRun p x).1).2
  rw [seqCleanTM0_run_eq q p x]
  rfl

def cleanTm0CostModel : CostModel where
  Prog := CleanTM0
  run := cleanRun
  comp := seqCleanTM0
  κ := 1
  comp_out := seqCleanTM0_out
  comp_cost := fun q p x => by
    rw [seqCleanTM0_steps q p x]
    omega
  size_law := fun p x => runClocked_size_law p.mach p.start (p.fuel x) x

def idCleanTM0 : CleanTM0 where
  start := 0
  mach := fun _ _ => none
  fuel := fun _ => 0
  halted := fun _ => rfl
  clean := fun x => by
    have hq : (initCfg 0 x).q = 0 := by cases x <;> rfl
    dsimp only [runClocked]
    rw [hq, decodeCfg_initCfg]

def flipHeadCleanTM0 : CleanTM0 where
  start := 0
  mach := fun q hd =>
    if q == 0 then
      match hd with
      | some b => some (1, .write (some (!b)))
      | none => none
    else none
  fuel := fun _ => 1
  halted := fun x => by
    cases x with
    | nil => rfl
    | cons b bs => rfl
  clean := fun x => by
    cases x with
    | nil => rfl
    | cons b bs =>
      have hs : step (fun q hd => if q == 0 then match hd with
            | some b => some (1, .write (some (!b)))
            | none => none else none) (initCfg 0 (b :: bs)) =
          some (initCfg 1 ((!b) :: bs)) := by
        cases bs <;> rfl
      dsimp only [runClocked]
      rw [hs]
      dsimp only
      have hq : (initCfg 1 ((!b) :: bs)).q = 1 := rfl
      rw [hq, decodeCfg_initCfg]

def allTrue : List Bool → Prop
  | [] => True
  | b :: bs => b = true ∧ allTrue bs

private def allTrueBool : List Bool → Bool
  | [] => true
  | b :: bs => b && allTrueBool bs

private theorem allTrueBool_eq_true_iff (w : List Bool) : allTrueBool w = true ↔ allTrue w := by
  induction w with
  | nil => exact ⟨fun _ => trivial, fun _ => rfl⟩
  | cons b bs ih =>
    simp only [allTrueBool, Bool.and_eq_true, allTrue]
    exact ⟨fun ⟨hb, hrest⟩ => ⟨hb, ih.mp hrest⟩, fun ⟨hb, hrest⟩ => ⟨hb, ih.mpr hrest⟩⟩

theorem fnModel_allTrue_const_budget :
    ∃ e : fnModel.Prog,
      Decides fnModel e allTrue ∧
        ∀ x : List Bool, fnModel.steps e x = 1 := by
  refine ⟨fun x => [allTrueBool x], ?_, fun _ => rfl⟩
  intro x
  show allTrue x ↔ [allTrueBool x] = [true]
  rw [← allTrueBool_eq_true_iff x]
  constructor
  · intro h; rw [h]
  · intro h; exact (List.cons.inj h).1

private def CfgPrefixAgree {Λ : Type} (k : Nat) (c1 c2 : Cfg TmCell Λ) : Prop :=
  c1.q = c2.q ∧ c1.head = c2.head ∧ c1.left = c2.left ∧ c1.right.take k = c2.right.take k

private theorem list_take_pred {α : Type _} :
    ∀ (n : Nat) (xs ys : List α), xs.take (n + 1) = ys.take (n + 1) → xs.take n = ys.take n
  | 0, _, _, _ => rfl
  | _ + 1, [], [], _ => rfl
  | _ + 1, [], _ :: _, h => by dsimp only [List.take] at h; cases h
  | _ + 1, _ :: _, [], h => by dsimp only [List.take] at h; cases h
  | k + 1, a :: as, b :: bs, h => by
    dsimp only [List.take] at h ⊢
    injection h with hab htail
    rw [hab, list_take_pred k as bs htail]

private theorem cfgPrefixAgree_mono_add {Λ : Type} (k m : Nat) (c1 c2 : Cfg TmCell Λ)
    (h : CfgPrefixAgree (k + m) c1 c2) : CfgPrefixAgree m c1 c2 := by
  induction k generalizing m with
  | zero =>
    rw [Nat.zero_add] at h
    exact h
  | succ k' ih =>
    apply ih m
    rcases h with ⟨hq, hhd, hlft, hrgt⟩
    refine ⟨hq, hhd, hlft, list_take_pred (k' + m) c1.right c2.right ?_⟩
    have hkm : k' + 1 + m = (k' + m) + 1 := by omega
    rw [← hkm]
    exact hrgt

private theorem list_take_append_left {α : Type _} (xs ys : List α) :
    (xs ++ ys).take xs.length = xs := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [List.cons_append, List.length_cons, List.take, ih]

private theorem encodeRight_append (xs ys : List Bool) :
    encodeRight (xs ++ ys) = encodeRight xs ++ encodeRight ys := by
  induction xs with
  | nil => rfl
  | cons b bs ih => simp only [List.cons_append, encodeRight, ih]

private theorem encodeRight_length (w : List Bool) : (encodeRight w).length = w.length := by
  induction w with
  | nil => rfl
  | cons _ bs ih => simp only [encodeRight, List.length_cons, ih]

private theorem step_prefix_agree (M : Machine TmCell Nat) (n : Nat)
    (c1 c2 c1' : Cfg TmCell Nat)
    (hag : CfgPrefixAgree (n + 1) c1 c2)
    (hs1 : step M c1 = some c1') :
    ∃ c2', step M c2 = some c2' ∧ CfgPrefixAgree n c1' c2' := by
  rcases hag with ⟨hq, hhd, hlft, hrgt⟩
  dsimp only [step] at hs1 ⊢
  cases hM : M c1.q c1.head with
  | none => rw [hM] at hs1; cases hs1
  | some trans =>
    rw [hM] at hs1
    rw [← hq, ← hhd, hM]
    rcases trans with ⟨q', stmt⟩
    cases stmt with
    | write cell =>
      dsimp only at hs1 ⊢
      cases hs1
      refine ⟨{ q := q', head := cell, left := c2.left, right := c2.right }, rfl,
        rfl, rfl, hlft, list_take_pred n c1.right c2.right hrgt⟩
    | moveLeft =>
      cases hl1 : c1.left with
      | nil =>
        have hl2 : c2.left = [] := by rw [← hlft, hl1]
        rw [hl1] at hs1
        rw [hl2]
        dsimp only at hs1 ⊢
        cases hs1
        refine ⟨_, rfl, rfl, rfl, rfl, ?_⟩
        cases n with
        | zero => rfl
        | succ m =>
          dsimp only [List.take]
          rw [hhd]
          congr 1
          exact list_take_pred m c1.right c2.right
            (list_take_pred (m + 1) c1.right c2.right hrgt)
      | cons l ls =>
        have hl2 : c2.left = l :: ls := by rw [← hlft, hl1]
        rw [hl1] at hs1
        rw [hl2]
        dsimp only at hs1 ⊢
        cases hs1
        refine ⟨_, rfl, rfl, rfl, rfl, ?_⟩
        cases n with
        | zero => rfl
        | succ m =>
          dsimp only [List.take]
          rw [hhd]
          congr 1
          exact list_take_pred m c1.right c2.right
            (list_take_pred (m + 1) c1.right c2.right hrgt)
    | moveRight =>
      cases hr1 : c1.right with
      | nil =>
        rw [hr1] at hrgt
        have hr2nil : c2.right = [] := by
          cases hc2 : c2.right with
          | nil => rfl
          | cons _ _ =>
            rw [hc2] at hrgt
            dsimp only [List.take] at hrgt
            cases hrgt
        rw [hr1] at hs1
        rw [hr2nil]
        dsimp only at hs1 ⊢
        cases hs1
        refine ⟨_, rfl, rfl, rfl, ?_, rfl⟩
        rw [hhd, hlft]
      | cons r rs =>
        rw [hr1] at hrgt
        cases hr2 : c2.right with
        | nil =>
          rw [hr2] at hrgt
          dsimp only [List.take] at hrgt
          cases hrgt
        | cons r2 rs2 =>
          rw [hr2] at hrgt
          dsimp only [List.take] at hrgt
          injection hrgt with hr_eq hrs_eq
          rw [hr1] at hs1
          dsimp only at hs1 ⊢
          cases hs1
          refine ⟨_, rfl, rfl, hr_eq, ?_, hrs_eq⟩
          rw [hhd, hlft]

private theorem runClocked_prefix_agree_none (M : Machine TmCell Nat)
    (k m f1 f2 : Nat) (c1 c2 : Cfg TmCell Nat)
    (hs1 : step M c1 = none)
    (hag : CfgPrefixAgree (k + m) c1 c2) :
    CfgPrefixAgree m (runClocked M f1 c1).1 (runClocked M f2 c2).1 := by
  have hs2 : step M c2 = none := by
    rcases hag with ⟨hq, hhd, _, _⟩
    have hm1 : M c1.q c1.head = none := (step_eq_none_iff M c1).mp hs1
    exact (step_eq_none_iff M c2).mpr (by rw [← hq, ← hhd]; exact hm1)
  have r1eq : (runClocked M f1 c1).1 = c1 := by
    cases f1 with
    | zero => rfl
    | succ _ =>
      dsimp only [runClocked]
      rw [hs1]
  have r2eq : (runClocked M f2 c2).1 = c2 := by
    cases f2 with
    | zero => rfl
    | succ _ =>
      dsimp only [runClocked]
      rw [hs2]
  rw [r1eq, r2eq]
  exact cfgPrefixAgree_mono_add k m c1 c2 hag

private theorem runClocked_prefix_agree (M : Machine TmCell Nat) (k : Nat) :
    ∀ (m f1 f2 : Nat) (c1 c2 : Cfg TmCell Nat),
      CfgPrefixAgree (k + m) c1 c2 →
      step M (runClocked M f1 c1).1 = none →
      step M (runClocked M f2 c2).1 = none →
      (runClocked M f1 c1).2 ≤ k →
      CfgPrefixAgree m (runClocked M f1 c1).1 (runClocked M f2 c2).1 := by
  induction k with
  | zero =>
    intro m f1 f2 c1 c2 hag hhalt1 hhalt2 hle
    cases hs1 : step M c1 with
    | none => exact runClocked_prefix_agree_none M 0 m f1 f2 c1 c2 hs1 hag
    | some c1' =>
      cases f1 with
      | zero =>
        dsimp only [runClocked] at hhalt1
        rw [hhalt1] at hs1
        cases hs1
      | succ _ =>
        dsimp only [runClocked] at hle
        rw [hs1] at hle
        dsimp only at hle
        exact False.elim (Nat.not_succ_le_zero _ hle)
  | succ k' ih =>
    intro m f1 f2 c1 c2 hag hhalt1 hhalt2 hle
    cases hs1 : step M c1 with
    | none => exact runClocked_prefix_agree_none M (k' + 1) m f1 f2 c1 c2 hs1 hag
    | some c1' =>
      cases f1 with
      | zero =>
        dsimp only [runClocked] at hhalt1
        rw [hhalt1] at hs1
        cases hs1
      | succ f1' =>
        have hkm : k' + 1 + m = (k' + m) + 1 := by omega
        rw [hkm] at hag
        obtain ⟨c2', hs2, hag'⟩ := step_prefix_agree M (k' + m) c1 c2 c1' hag hs1
        cases f2 with
        | zero =>
          dsimp only [runClocked] at hhalt2
          rw [hhalt2] at hs2
          cases hs2
        | succ f2' =>
          have hr1' : runClocked M (f1' + 1) c1 =
              ((runClocked M f1' c1').1, (runClocked M f1' c1').2 + 1) := by
            dsimp only [runClocked]
            rw [hs1]
          have hr2' : runClocked M (f2' + 1) c2 =
              ((runClocked M f2' c2').1, (runClocked M f2' c2').2 + 1) := by
            dsimp only [runClocked]
            rw [hs2]
          rw [hr1'] at hhalt1 hle ⊢
          rw [hr2'] at hhalt2 ⊢
          dsimp only at hhalt1 hhalt2 hle ⊢
          exact ih m f1' f2' c1' c2' hag' hhalt1 hhalt2 (by omega)

private theorem allTrue_replicate (n : Nat) : allTrue (List.replicate n true) := by
  induction n with
  | zero => exact trivial
  | succ k ih => exact ⟨rfl, ih⟩

private theorem not_allTrue_append_false :
    ∀ xs : List Bool, ¬ allTrue (xs ++ [false])
  | [], h => by cases h.1
  | _ :: xs, h => not_allTrue_append_false xs h.2

theorem tm0_no_const_budget_decides_allTrue :
    ¬ ∃ (p : cleanTm0CostModel.Prog) (C : Nat),
      Decides cleanTm0CostModel p allTrue ∧
        ∀ x : List Bool, cleanTm0CostModel.steps p x ≤ C := by
  rintro ⟨p, C, hdec, hbound⟩
  let x1 : List Bool := List.replicate (C + 2) true
  let x2 : List Bool := List.replicate (C + 2) true ++ [false]
  have hx1_true : allTrue x1 := allTrue_replicate (C + 2)
  have hx2_false : ¬ allTrue x2 := not_allTrue_append_false (List.replicate (C + 2) true)
  have hout1 : cleanTm0CostModel.out p x1 = [true] := (hdec x1).mp hx1_true
  have hout2_ne : cleanTm0CostModel.out p x2 ≠ [true] := fun h => hx2_false ((hdec x2).mpr h)
  let c1 := initCfg p.start x1
  let c2 := initCfg p.start x2
  have hx1_eq : x1 = true :: List.replicate (C + 1) true := rfl
  have hx2_eq : x2 = true :: (List.replicate (C + 1) true ++ [false]) := rfl
  have hag_init : CfgPrefixAgree (C + 1) c1 c2 := by
    dsimp only [c1, c2]
    rw [hx1_eq, hx2_eq]
    refine ⟨rfl, rfl, rfl, ?_⟩
    dsimp only [initCfg]
    rw [encodeRight_append]
    have hlen : (encodeRight (List.replicate (C + 1) true)).length = C + 1 := by
      rw [encodeRight_length, List.length_replicate]
    have ht1 : (encodeRight (List.replicate (C + 1) true)).take (C + 1) =
        encodeRight (List.replicate (C + 1) true) := by
      have ht := @List.take_length TmCell (encodeRight (List.replicate (C + 1) true))
      rw [hlen] at ht
      exact ht
    have ht2 : (encodeRight (List.replicate (C + 1) true) ++ encodeRight [false]).take (C + 1) =
        encodeRight (List.replicate (C + 1) true) := by
      have ht := list_take_append_left (encodeRight (List.replicate (C + 1) true)) (encodeRight [false])
      rw [hlen] at ht
      exact ht
    exact ht1.trans ht2.symm
  let fin1 := (runClocked p.mach (p.fuel x1) c1).1
  let fin2 := (runClocked p.mach (p.fuel x2) c2).1
  have hag_fin : CfgPrefixAgree 1 fin1 fin2 :=
    runClocked_prefix_agree p.mach C 1 (p.fuel x1) (p.fuel x2) c1 c2
      hag_init (p.halted x1) (p.halted x2) (hbound x1)
  have hhd : fin1.head = fin2.head := hag_fin.2.1
  have hrgt : fin1.right.take 1 = fin2.right.take 1 := hag_fin.2.2.2
  have hclean1 : fin1 = initCfg fin1.q [true] := by
    have hc1 := p.clean x1
    change fin1 = initCfg fin1.q (decodeCfg fin1) at hc1
    have hdec1 : decodeCfg fin1 = [true] := hout1
    rw [hdec1] at hc1
    exact hc1
  have hhd1 : fin1.head = some true := by rw [hclean1]; rfl
  have hr1 : fin1.right = [] := by rw [hclean1]; rfl
  have hhd2 : fin2.head = some true := by rw [← hhd]; exact hhd1
  have hr2nil : fin2.right = [] := by
    rw [hr1] at hrgt
    cases hr2eq : fin2.right with
    | nil => rfl
    | cons cell rest =>
      rw [hr2eq] at hrgt
      dsimp only [List.take] at hrgt
      cases hrgt
  have hdec2 : decodeCfg fin2 = [true] := by
    dsimp only [decodeCfg]
    rw [hhd2, hr2nil]
    rfl
  exact hout2_ne hdec2

end CleanTM0CostModel

/-! ### Part 10: `BlankCleanTM0`, Linear-Scan `allTrue` Decider, and `CostModel` Polynomial Simulations (`OWE-54` / `OWE-62`) -/

section BlankCleanTM0Simulation

open OmegaCodex.Computation.TuringRewriting
open OmegaCodex.Computation.PolyTimeClasses

def tapeCells {Λ : Type} (c : Cfg TmCell Λ) : Nat :=
  c.left.length + c.right.length

theorem step_tapeCells_mono {Λ : Type} (M : Machine TmCell Λ) (c c' : Cfg TmCell Λ)
    (hs : step M c = some c') :
    tapeCells c ≤ tapeCells c' := by
  dsimp only [step] at hs
  cases hM : M c.q c.head with
  | none => rw [hM] at hs; cases hs
  | some trans =>
    rcases trans with ⟨q', stmt⟩
    rw [hM] at hs
    cases stmt with
    | write _ =>
      dsimp only at hs
      cases hs
      exact Nat.le_refl _
    | moveLeft =>
      cases hl : c.left with
      | nil =>
        rw [hl] at hs
        dsimp only at hs
        cases hs
        dsimp only [tapeCells]
        rw [hl]
        simp only [List.tail_nil, List.length_nil, List.length_cons]
        omega
      | cons l ls =>
        rw [hl] at hs
        dsimp only at hs
        cases hs
        dsimp only [tapeCells]
        rw [hl]
        simp only [List.tail_cons, List.length_cons]
        omega
    | moveRight =>
      cases hr : c.right with
      | nil =>
        rw [hr] at hs
        dsimp only at hs
        cases hs
        dsimp only [tapeCells]
        rw [hr]
        simp only [List.tail_nil, List.length_nil, List.length_cons]
        omega
      | cons r rs =>
        rw [hr] at hs
        dsimp only at hs
        cases hs
        dsimp only [tapeCells]
        rw [hr]
        simp only [List.tail_cons, List.length_cons]
        omega

theorem runClocked_tapeCells_mono {Λ : Type} (M : Machine TmCell Λ) :
    ∀ (k : Nat) (c : Cfg TmCell Λ), tapeCells c ≤ tapeCells (runClocked M k c).1
  | 0, _ => Nat.le_refl _
  | k + 1, c => by
    cases hs : step M c with
    | none =>
      have hr : (runClocked M (k + 1) c).1 = c := by
        dsimp only [runClocked]
        rw [hs]
      rw [hr]
      exact Nat.le_refl _
    | some c' =>
      have hr : (runClocked M (k + 1) c).1 = (runClocked M k c').1 := by
        dsimp only [runClocked]
        rw [hs]
      rw [hr]
      exact Nat.le_trans (step_tapeCells_mono M c c' hs) (runClocked_tapeCells_mono M k c')

theorem cleanTM0_cannot_decide_allTrue :
    ¬ ∃ p : CleanTM0, Decides cleanTm0CostModel p allTrue := by
  rintro ⟨p, hdec⟩
  have hx : allTrue [true, true] := ⟨rfl, rfl, trivial⟩
  have hout : cleanTm0CostModel.out p [true, true] = [true] := (hdec [true, true]).mp hx
  let fin := (runClocked p.mach (p.fuel [true, true]) (initCfg p.start [true, true])).1
  have hclean : fin = initCfg fin.q [true] := by
    have hc := p.clean [true, true]
    change fin = initCfg fin.q (decodeCfg fin) at hc
    have hd : decodeCfg fin = [true] := hout
    rw [hd] at hc
    exact hc
  have hmono : tapeCells (initCfg p.start [true, true]) ≤ tapeCells fin :=
    runClocked_tapeCells_mono p.mach (p.fuel [true, true]) (initCfg p.start [true, true])
  rw [hclean] at hmono
  have h0 : tapeCells (initCfg p.start [true, true]) = 1 := rfl
  have h1 : tapeCells (initCfg fin.q [true]) = 0 := rfl
  omega

private theorem readBits_append_replicate_none (cs : List TmCell) (n : Nat) :
    readBits (cs ++ List.replicate n (none : TmCell)) = readBits cs := by
  induction cs with
  | nil =>
    dsimp only [List.nil_append]
    cases n with
    | zero => rfl
    | succ _ => rfl
  | cons cell rest ih =>
    cases cell with
    | none => rfl
    | some b =>
      dsimp only [List.cons_append, readBits]
      rw [ih]

private theorem readBits_blankEq {r1 r2 : List TmCell} (h : BlankEq r1 r2) :
    readBits r1 = readBits r2 := by
  obtain ⟨n, m, heq⟩ := h
  have hdef : (default : TmCell) = none := rfl
  rw [hdef] at heq
  have h1 := readBits_append_replicate_none r1 n
  have h2 := readBits_append_replicate_none r2 m
  rw [← h1, heq, h2]

theorem decodeCfg_congr {Λ : Type} {c d : Cfg TmCell Λ} (h : CfgEq c d) :
    decodeCfg c = decodeCfg d := by
  rcases h with ⟨_, hhd, _, hrgt⟩
  dsimp only [decodeCfg]
  rw [hhd]
  cases d.head with
  | none => rfl
  | some b => exact congrArg (b :: ·) (readBits_blankEq hrgt)

theorem runClocked_congr {Γ Λ : Type} [Inhabited Γ] (M : Machine Γ Λ) :
    ∀ (k : Nat) {c d : Cfg Γ Λ}, CfgEq c d →
      CfgEq (runClocked M k c).1 (runClocked M k d).1 ∧
        (runClocked M k c).2 = (runClocked M k d).2
  | 0, _, _, h => ⟨h, rfl⟩
  | k + 1, c, d, h => by
    cases hs : step M c with
    | none =>
      have hsd : step M d = none := step_congr_none h hs
      have hrc : runClocked M (k + 1) c = (c, 0) := by
        dsimp only [runClocked]; rw [hs]
      have hrd : runClocked M (k + 1) d = (d, 0) := by
        dsimp only [runClocked]; rw [hsd]
      rw [hrc, hrd]
      exact ⟨h, rfl⟩
    | some c' =>
      obtain ⟨d', hsd, hcd'⟩ := step_congr h hs
      have hrc : runClocked M (k + 1) c =
          ((runClocked M k c').1, (runClocked M k c').2 + 1) := by
        dsimp only [runClocked]; rw [hs]
      have hrd : runClocked M (k + 1) d =
          ((runClocked M k d').1, (runClocked M k d').2 + 1) := by
        dsimp only [runClocked]; rw [hsd]
      rw [hrc, hrd]
      obtain ⟨ih1, ih2⟩ := runClocked_congr M k hcd'
      exact ⟨ih1, congrArg (· + 1) ih2⟩

structure BlankCleanTM0 where
  start : Nat
  mach : Machine TmCell Nat
  fuel : List Bool → Nat
  halted : ∀ x : List Bool,
    step mach (runClocked mach (fuel x) (initCfg start x)).1 = none
  clean : ∀ x : List Bool,
    let c := (runClocked mach (fuel x) (initCfg start x)).1
    CfgEq c (initCfg c.q (decodeCfg c))

def CleanTM0.toBlankClean (p : CleanTM0) : BlankCleanTM0 where
  start := p.start
  mach := p.mach
  fuel := p.fuel
  halted := p.halted
  clean := fun x => by
    dsimp only
    rw [← p.clean x]
    exact CfgEq.rfl_of _

def blankCleanRun (p : BlankCleanTM0) (x : List Bool) : List Bool × Nat :=
  let res := runClocked p.mach (p.fuel x) (initCfg p.start x)
  (decodeCfg res.1, res.2)

private theorem withQ_cfgEq {Γ Λ : Type} [Inhabited Γ] (q' : Λ) {c d : Cfg Γ Λ}
    (h : CfgEq c d) :
    CfgEq (withQ q' c) (withQ q' d) :=
  ⟨rfl, h.2.1, h.2.2.1, h.2.2.2⟩

private theorem cfg_with_q_cfgEq_init {q' q0 : Nat} {c : Cfg TmCell Nat} {w : List Bool}
    (h : CfgEq c (initCfg q0 w)) :
    CfgEq (withQ q' c) (initCfg q' w) := by
  have h1 := withQ_cfgEq q' h
  have h2 : withQ q' (initCfg q0 w) = initCfg q' w := by cases w <;> rfl
  rw [h2] at h1
  exact h1

private theorem liftR_cfgEq {c d : Cfg TmCell Nat} (h : CfgEq c d) :
    CfgEq (liftR c) (liftR d) :=
  ⟨congrArg (fun q => 2 * q + 1) h.1, h.2.1, h.2.2.1, h.2.2.2⟩

private theorem blankCleanTM0_handoff (q p : BlankCleanTM0) (x : List Bool) :
    CfgEq (withQ q.start (runClocked p.mach (p.fuel x) (initCfg p.start x)).1)
      (initCfg q.start (blankCleanRun p x).1) :=
  cfg_with_q_cfgEq_init (p.clean x)

private theorem seqBlankCleanTM0_run_eq (q p : BlankCleanTM0) (x : List Bool) :
    let mid := withQ q.start (runClocked p.mach (p.fuel x) (initCfg p.start x)).1
    let fuelQ := q.fuel (blankCleanRun p x).1
    runClocked (seqMachine p.mach q.mach q.start) (p.fuel x + 1 + fuelQ)
        (initCfg (2 * p.start) x) =
      (liftR (runClocked q.mach fuelQ mid).1,
        (runClocked p.mach (p.fuel x) (initCfg p.start x)).2 + 1 +
          (runClocked q.mach fuelQ mid).2) := by
  intro mid fuelQ
  have hmid : CfgEq mid (initCfg q.start (blankCleanRun p x).1) :=
    blankCleanTM0_handoff q p x
  have hrc := runClocked_congr q.mach fuelQ hmid
  have hhaltQ : step q.mach (runClocked q.mach fuelQ mid).1 = none :=
    step_congr_none (CfgEq.symm_of hrc.1) (q.halted (blankCleanRun p x).1)
  have hsteps := runClocked_steps_le q.mach fuelQ (initCfg q.start (blankCleanRun p x).1)
  have hr1 := runClocked_steps_le p.mach (p.fuel x) (initCfg p.start x)
  have hseq := runClocked_seqMachine_liftL p.mach q.mach q.start
    (p.fuel x) (initCfg p.start x) (p.fuel x + 1 + fuelQ) fuelQ
    (p.halted x) hhaltQ (by change _ + 1 + (runClocked q.mach fuelQ mid).2 ≤ _; rw [hrc.2]; omega)
  rw [liftL_initCfg] at hseq
  exact hseq

private theorem clean_liftR_cfgEq {c : Cfg TmCell Nat}
    (h : CfgEq c (initCfg c.q (decodeCfg c))) :
    CfgEq (liftR c) (initCfg (liftR c).q (decodeCfg (liftR c))) := by
  have hlr := liftR_cfgEq h
  have hlri : liftR (initCfg c.q (decodeCfg c)) = initCfg (liftR c).q (decodeCfg (liftR c)) :=
    liftR_initCfg c.q (decodeCfg c)
  rw [hlri] at hlr
  exact hlr

def seqBlankCleanTM0 (q p : BlankCleanTM0) : BlankCleanTM0 where
  start := 2 * p.start
  mach := seqMachine p.mach q.mach q.start
  fuel := fun x => p.fuel x + 1 + q.fuel (blankCleanRun p x).1
  halted := fun x => by
    change step (seqMachine p.mach q.mach q.start)
      (runClocked (seqMachine p.mach q.mach q.start)
        (p.fuel x + 1 + q.fuel (blankCleanRun p x).1)
        (initCfg (2 * p.start) x)).1 = none
    rw [seqBlankCleanTM0_run_eq q p x]
    dsimp only
    rw [step_seqMachine_liftR]
    have hmid := blankCleanTM0_handoff q p x
    have hrc := runClocked_congr q.mach (q.fuel (blankCleanRun p x).1) hmid
    have hhalt := step_congr_none (CfgEq.symm_of hrc.1) (q.halted (blankCleanRun p x).1)
    rw [hhalt]
  clean := fun x => by
    change let c := (runClocked (seqMachine p.mach q.mach q.start)
        (p.fuel x + 1 + q.fuel (blankCleanRun p x).1)
        (initCfg (2 * p.start) x)).1
      CfgEq c (initCfg c.q (decodeCfg c))
    rw [seqBlankCleanTM0_run_eq q p x]
    dsimp only
    apply clean_liftR_cfgEq
    have hmid := blankCleanTM0_handoff q p x
    have hrc := runClocked_congr q.mach (q.fuel (blankCleanRun p x).1) hmid
    have hdec := decodeCfg_congr hrc.1
    have hqclean := q.clean (blankCleanRun p x).1
    dsimp only at hqclean
    have hqeq :
        (runClocked q.mach (q.fuel (blankCleanRun p x).1)
          (withQ q.start (runClocked p.mach (p.fuel x) (initCfg p.start x)).1)).1.q =
        (runClocked q.mach (q.fuel (blankCleanRun p x).1)
          (initCfg q.start (blankCleanRun p x).1)).1.q := hrc.1.1
    have hfin := CfgEq.trans_of hrc.1 hqclean
    rw [← hqeq, ← hdec] at hfin
    exact hfin

theorem seqBlankCleanTM0_out (q p : BlankCleanTM0) (x : List Bool) :
    (blankCleanRun (seqBlankCleanTM0 q p) x).1 =
      (blankCleanRun q (blankCleanRun p x).1).1 := by
  change decodeCfg (runClocked (seqMachine p.mach q.mach q.start)
      (p.fuel x + 1 + q.fuel (blankCleanRun p x).1)
      (initCfg (2 * p.start) x)).1 = (blankCleanRun q (blankCleanRun p x).1).1
  rw [seqBlankCleanTM0_run_eq q p x]
  dsimp only
  have hdecR : ∀ c : Cfg TmCell Nat, decodeCfg (liftR c) = decodeCfg c := fun _ => rfl
  rw [hdecR]
  have hmid := blankCleanTM0_handoff q p x
  exact decodeCfg_congr (runClocked_congr q.mach (q.fuel (blankCleanRun p x).1) hmid).1

theorem seqBlankCleanTM0_steps (q p : BlankCleanTM0) (x : List Bool) :
    (blankCleanRun (seqBlankCleanTM0 q p) x).2 =
      (blankCleanRun p x).2 + 1 + (blankCleanRun q (blankCleanRun p x).1).2 := by
  change (runClocked (seqMachine p.mach q.mach q.start)
      (p.fuel x + 1 + q.fuel (blankCleanRun p x).1)
      (initCfg (2 * p.start) x)).2 =
    (blankCleanRun p x).2 + 1 + (blankCleanRun q (blankCleanRun p x).1).2
  rw [seqBlankCleanTM0_run_eq q p x]
  dsimp only
  have hmid := blankCleanTM0_handoff q p x
  have hsteps := (runClocked_congr q.mach (q.fuel (blankCleanRun p x).1) hmid).2
  change _ + 1 + (runClocked q.mach (q.fuel (blankCleanRun p x).1)
      (withQ q.start (runClocked p.mach (p.fuel x) (initCfg p.start x)).1)).2 = _
  rw [hsteps]
  rfl

def blankCleanTm0CostModel : CostModel where
  Prog := BlankCleanTM0
  run := blankCleanRun
  comp := seqBlankCleanTM0
  κ := 1
  comp_out := seqBlankCleanTM0_out
  comp_cost := fun q p x => by
    rw [seqBlankCleanTM0_steps q p x]
    omega
  size_law := fun p x => runClocked_size_law p.mach p.start (p.fuel x) x

theorem blankCleanTm0_no_const_budget_decides_allTrue :
    ¬ ∃ (p : blankCleanTm0CostModel.Prog) (C : Nat),
      Decides blankCleanTm0CostModel p allTrue ∧
        ∀ x : List Bool, blankCleanTm0CostModel.steps p x ≤ C := by
  rintro ⟨p, C, hdec, hbound⟩
  let x1 : List Bool := List.replicate (C + 2) true
  let x2 : List Bool := List.replicate (C + 2) true ++ [false]
  have hx1_true : allTrue x1 := allTrue_replicate (C + 2)
  have hx2_false : ¬ allTrue x2 := not_allTrue_append_false (List.replicate (C + 2) true)
  have hout1 : blankCleanTm0CostModel.out p x1 = [true] := (hdec x1).mp hx1_true
  have hout2_ne : blankCleanTm0CostModel.out p x2 ≠ [true] := fun h => hx2_false ((hdec x2).mpr h)
  let c1 := initCfg p.start x1
  let c2 := initCfg p.start x2
  have hx1_eq : x1 = true :: List.replicate (C + 1) true := rfl
  have hx2_eq : x2 = true :: (List.replicate (C + 1) true ++ [false]) := rfl
  have hag_init : CfgPrefixAgree (C + 1) c1 c2 := by
    dsimp only [c1, c2]
    rw [hx1_eq, hx2_eq]
    refine ⟨rfl, rfl, rfl, ?_⟩
    dsimp only [initCfg]
    rw [encodeRight_append]
    have hlen : (encodeRight (List.replicate (C + 1) true)).length = C + 1 := by
      rw [encodeRight_length, List.length_replicate]
    have ht1 : (encodeRight (List.replicate (C + 1) true)).take (C + 1) =
        encodeRight (List.replicate (C + 1) true) := by
      have ht := @List.take_length TmCell (encodeRight (List.replicate (C + 1) true))
      rw [hlen] at ht
      exact ht
    have ht2 : (encodeRight (List.replicate (C + 1) true) ++ encodeRight [false]).take (C + 1) =
        encodeRight (List.replicate (C + 1) true) := by
      have ht := list_take_append_left (encodeRight (List.replicate (C + 1) true)) (encodeRight [false])
      rw [hlen] at ht
      exact ht
    exact ht1.trans ht2.symm
  let fin1 := (runClocked p.mach (p.fuel x1) c1).1
  let fin2 := (runClocked p.mach (p.fuel x2) c2).1
  have hag_fin : CfgPrefixAgree 1 fin1 fin2 :=
    runClocked_prefix_agree p.mach C 1 (p.fuel x1) (p.fuel x2) c1 c2
      hag_init (p.halted x1) (p.halted x2) (hbound x1)
  have hhd : fin1.head = fin2.head := hag_fin.2.1
  have hrgt : fin1.right.take 1 = fin2.right.take 1 := hag_fin.2.2.2
  have hclean1 : CfgEq fin1 (initCfg fin1.q [true]) := by
    have hc1 := p.clean x1
    change CfgEq fin1 (initCfg fin1.q (decodeCfg fin1)) at hc1
    have hdec1 : decodeCfg fin1 = [true] := hout1
    rw [hdec1] at hc1
    exact hc1
  have hhd1 : fin1.head = some true := hclean1.2.1
  have hbr1 : BlankEq fin1.right [] := hclean1.2.2.2
  have hhdR1 : fin1.right.headD (default : TmCell) = none := by
    have hdt := hbr1.headD_tail.1
    exact hdt
  have hhd2 : fin2.head = some true := by rw [← hhd]; exact hhd1
  have hread2 : readBits fin2.right = [] := by
    cases hr2eq : fin2.right with
    | nil => rfl
    | cons c2 rest2 =>
      rw [hr2eq] at hrgt
      dsimp only [List.take] at hrgt
      cases hr1eq : fin1.right with
      | nil =>
        rw [hr1eq] at hrgt
        dsimp only [List.take] at hrgt
        cases hrgt
      | cons c1 rest1 =>
        rw [hr1eq] at hrgt hhdR1
        dsimp only [List.take] at hrgt
        have hc1none : c1 = none := hhdR1
        rw [hc1none] at hrgt
        injection hrgt with hc2
        rw [← hc2]
        rfl
  have hdec2 : decodeCfg fin2 = [true] := by
    dsimp only [decodeCfg]
    rw [hhd2, hread2]
  exact hout2_ne hdec2

def allTrueMach : Machine TmCell Nat := fun q hd =>
  match q, hd with
  | 0, none => some (9, .write (some true))
  | 0, some true => some (1, .write none)
  | 0, some false => some (3, .write none)
  | 1, _ => some (2, .moveRight)
  | 2, some true => some (1, .write (some true))
  | 2, some false => some (3, .write (some true))
  | 2, none => some (5, .moveLeft)
  | 3, _ => some (4, .moveRight)
  | 4, some _ => some (3, .write (some true))
  | 4, none => some (6, .moveLeft)
  | 5, some _ => some (7, .write none)
  | 5, none => some (9, .write (some true))
  | 7, _ => some (5, .moveLeft)
  | 6, some _ => some (8, .write none)
  | 6, none => some (9, .write (some false))
  | 8, _ => some (6, .moveLeft)
  | _, _ => none

private def crumbHead : Nat → TmCell
  | 0 => none
  | _ + 1 => some true

private def crumbLeft : Nat → List TmCell
  | 0 => []
  | k + 1 => List.replicate k (some true) ++ [none]

private theorem crumbHead_cons_crumbLeft (k : Nat) :
    crumbHead k :: crumbLeft k = crumbLeft (k + 1) := by
  cases k <;> rfl

private def scanSt (acc : Bool) : Nat :=
  if acc then 1 else 3

private def rewSt (acc : Bool) : Nat :=
  if acc then 5 else 6

private theorem allTrueMach_rewind :
    ∀ (k r : Nat) (acc : Bool) (fuel : Nat), 2 * k + 1 ≤ fuel →
      runClocked allTrueMach fuel
        { q := rewSt acc, head := crumbHead k, left := crumbLeft k,
          right := List.replicate r none } =
        ({ q := 9, head := some acc, left := [], right := List.replicate (r + k) none },
          2 * k + 1)
  | 0, r, acc, fuel, hfuel => by
    cases fuel with
    | zero => exfalso; omega
    | succ fuel' =>
      cases acc with
      | false =>
        have hs1 : step allTrueMach
            { q := rewSt false, head := crumbHead 0, left := crumbLeft 0,
              right := List.replicate r none } =
            some
              { q := 9, head := some false, left := [],
                right := List.replicate r none } := rfl
        have hhalt : step allTrueMach
            { q := 9, head := some false, left := [],
              right := List.replicate r none } = none := rfl
        dsimp only [runClocked]
        rw [hs1]
        dsimp only
        have hr0 : runClocked allTrueMach fuel'
            { q := 9, head := some false, left := [], right := List.replicate r none } =
            ({ q := 9, head := some false, left := [], right := List.replicate r none }, 0) := by
          cases fuel' with
          | zero => rfl
          | succ _ => dsimp only [runClocked]; rw [hhalt]
        rw [hr0]
        rfl
      | true =>
        have hs1 : step allTrueMach
            { q := rewSt true, head := crumbHead 0, left := crumbLeft 0,
              right := List.replicate r none } =
            some
              { q := 9, head := some true, left := [],
                right := List.replicate r none } := rfl
        have hhalt : step allTrueMach
            { q := 9, head := some true, left := [],
              right := List.replicate r none } = none := rfl
        dsimp only [runClocked]
        rw [hs1]
        dsimp only
        have hr0 : runClocked allTrueMach fuel'
            { q := 9, head := some true, left := [], right := List.replicate r none } =
            ({ q := 9, head := some true, left := [], right := List.replicate r none }, 0) := by
          cases fuel' with
          | zero => rfl
          | succ _ => dsimp only [runClocked]; rw [hhalt]
        rw [hr0]
        rfl
  | k + 1, r, acc, fuel, hfuel => by
    rcases fuel with _ | _ | fuel'
    · exfalso; omega
    · exfalso; omega
    · have hlcons : crumbLeft (k + 1) = crumbHead k :: crumbLeft k :=
        (crumbHead_cons_crumbLeft k).symm
      have hrsucc : (none : TmCell) :: List.replicate r none = List.replicate (r + 1) none :=
        (List.replicate_succ).symm
      cases acc with
      | false =>
        have hs1 : step allTrueMach
            (Cfg.mk (rewSt false) (crumbHead (k + 1)) (crumbLeft (k + 1))
              (List.replicate r none)) =
            some
              (Cfg.mk 8 none (crumbLeft (k + 1))
                (List.replicate r none)) := rfl
        have hs2 : step allTrueMach
            (Cfg.mk 8 none (crumbLeft (k + 1))
              (List.replicate r none)) =
            some
              (Cfg.mk (rewSt false) (crumbHead k) (crumbLeft k)
                (List.replicate (r + 1) none)) := by
          dsimp only [step, allTrueMach, rewSt]
          rw [hlcons]
          change some (Cfg.mk (rewSt false) (crumbHead k) (crumbLeft k)
              ((none : TmCell) :: List.replicate r none)) =
            some (Cfg.mk (rewSt false) (crumbHead k) (crumbLeft k)
              (List.replicate (r + 1) none))
          rw [hrsucc]
        dsimp only [runClocked]
        rw [hs1]
        dsimp only [runClocked]
        rw [hs2]
        dsimp only
        have ih := allTrueMach_rewind k (r + 1) false fuel' (by omega)
        rw [ih]
        dsimp only
        have hfst : Cfg.mk 9 (some false) ([] : List TmCell)
            (List.replicate (r + 1 + k) none) =
            Cfg.mk 9 (some false) ([] : List TmCell)
              (List.replicate (r + (k + 1)) none) :=
          congrArg
            (fun m => Cfg.mk 9 (some false) ([] : List TmCell) (List.replicate m none))
            (by omega)
        exact Prod.ext hfst (by omega)
      | true =>
        have hs1 : step allTrueMach
            (Cfg.mk (rewSt true) (crumbHead (k + 1)) (crumbLeft (k + 1))
              (List.replicate r none)) =
            some
              (Cfg.mk 7 none (crumbLeft (k + 1))
                (List.replicate r none)) := rfl
        have hs2 : step allTrueMach
            (Cfg.mk 7 none (crumbLeft (k + 1))
              (List.replicate r none)) =
            some
              (Cfg.mk (rewSt true) (crumbHead k) (crumbLeft k)
                (List.replicate (r + 1) none)) := by
          dsimp only [step, allTrueMach, rewSt]
          rw [hlcons]
          change some (Cfg.mk (rewSt true) (crumbHead k) (crumbLeft k)
              ((none : TmCell) :: List.replicate r none)) =
            some (Cfg.mk (rewSt true) (crumbHead k) (crumbLeft k)
              (List.replicate (r + 1) none))
          rw [hrsucc]
        dsimp only [runClocked]
        rw [hs1]
        dsimp only [runClocked]
        rw [hs2]
        dsimp only
        have ih := allTrueMach_rewind k (r + 1) true fuel' (by omega)
        rw [ih]
        dsimp only
        have hfst : Cfg.mk 9 (some true) ([] : List TmCell)
            (List.replicate (r + 1 + k) none) =
            Cfg.mk 9 (some true) ([] : List TmCell)
              (List.replicate (r + (k + 1)) none) :=
          congrArg
            (fun m => Cfg.mk 9 (some true) ([] : List TmCell) (List.replicate m none))
            (by omega)
        exact Prod.ext hfst (by omega)

private theorem allTrueMach_scan :
    ∀ (bs : List Bool) (acc : Bool) (k fuel : Nat),
      2 * bs.length + 2 + (2 * (k + bs.length) + 1) ≤ fuel →
      runClocked allTrueMach fuel
        { q := scanSt acc, head := crumbHead k, left := crumbLeft k,
          right := encodeRight bs } =
        ({ q := 9, head := some (acc && allTrueBool bs), left := [],
            right := List.replicate (1 + (k + bs.length)) none },
          2 * bs.length + 2 + (2 * (k + bs.length) + 1))
  | [], acc, k, fuel, hfuel => by
    rcases fuel with _ | _ | fuel'
    · exfalso; omega
    · exfalso; omega
    · have hlcons : crumbHead k :: crumbLeft k = crumbLeft (k + 1) :=
        crumbHead_cons_crumbLeft k
      have hlcons2 : crumbLeft (k + 1) = crumbHead k :: crumbLeft k := hlcons.symm
      cases acc with
      | false =>
        have hs1 : step allTrueMach
            { q := scanSt false, head := crumbHead k, left := crumbLeft k,
              right := encodeRight [] } =
            some { q := 4, head := none, left := crumbLeft (k + 1), right := [] } := by
          dsimp only [step, allTrueMach, scanSt, encodeRight]
          rw [hlcons]
          rfl
        have hs2 : step allTrueMach
            { q := 4, head := none, left := crumbLeft (k + 1), right := [] } =
            some
              { q := rewSt false, head := crumbHead k, left := crumbLeft k,
                right := List.replicate 1 none } := by
          dsimp only [step, allTrueMach, rewSt]
          rw [hlcons2]
          rfl
        dsimp only [runClocked]
        rw [hs1]
        dsimp only [runClocked]
        rw [hs2]
        dsimp only
        have hrew := allTrueMach_rewind k 1 false fuel' (by dsimp only [List.length_nil] at hfuel; omega)
        rw [hrew]
        dsimp only [allTrueBool, Bool.and_true, List.length_nil, Nat.add_zero]
        exact Prod.ext rfl (by omega)
      | true =>
        have hs1 : step allTrueMach
            { q := scanSt true, head := crumbHead k, left := crumbLeft k,
              right := encodeRight [] } =
            some { q := 2, head := none, left := crumbLeft (k + 1), right := [] } := by
          dsimp only [step, allTrueMach, scanSt, encodeRight]
          rw [hlcons]
          rfl
        have hs2 : step allTrueMach
            { q := 2, head := none, left := crumbLeft (k + 1), right := [] } =
            some
              { q := rewSt true, head := crumbHead k, left := crumbLeft k,
                right := List.replicate 1 none } := by
          dsimp only [step, allTrueMach, rewSt]
          rw [hlcons2]
          rfl
        dsimp only [runClocked]
        rw [hs1]
        dsimp only [runClocked]
        rw [hs2]
        dsimp only
        have hrew := allTrueMach_rewind k 1 true fuel' (by dsimp only [List.length_nil] at hfuel; omega)
        rw [hrew]
        dsimp only [allTrueBool, Bool.and_true, List.length_nil, Nat.add_zero]
        exact Prod.ext rfl (by omega)
  | b :: rest, acc, k, fuel, hfuel => by
    rcases fuel with _ | _ | fuel'
    · exfalso; dsimp only [List.length_cons] at hfuel; omega
    · exfalso; dsimp only [List.length_cons] at hfuel; omega
    · have hlcons : crumbHead k :: crumbLeft k = crumbLeft (k + 1) :=
        crumbHead_cons_crumbLeft k
      have hs_step12 : ∃ mid,
          step allTrueMach
            { q := scanSt acc, head := crumbHead k, left := crumbLeft k,
              right := encodeRight (b :: rest) } = some mid ∧
          step allTrueMach mid =
            some
              { q := scanSt (acc && b), head := crumbHead (k + 1), left := crumbLeft (k + 1),
                right := encodeRight rest } := by
        cases acc <;> cases b
        · refine ⟨({ q := 4, head := some false, left := crumbLeft (k + 1),
                      right := encodeRight rest } : Cfg TmCell Nat), ?_, rfl⟩
          dsimp only [step, allTrueMach, scanSt, encodeRight]
          rw [hlcons]
          rfl
        · refine ⟨({ q := 4, head := some true, left := crumbLeft (k + 1),
                      right := encodeRight rest } : Cfg TmCell Nat), ?_, rfl⟩
          dsimp only [step, allTrueMach, scanSt, encodeRight]
          rw [hlcons]
          rfl
        · refine ⟨({ q := 2, head := some false, left := crumbLeft (k + 1),
                      right := encodeRight rest } : Cfg TmCell Nat), ?_, rfl⟩
          dsimp only [step, allTrueMach, scanSt, encodeRight]
          rw [hlcons]
          rfl
        · refine ⟨({ q := 2, head := some true, left := crumbLeft (k + 1),
                      right := encodeRight rest } : Cfg TmCell Nat), ?_, rfl⟩
          dsimp only [step, allTrueMach, scanSt, encodeRight]
          rw [hlcons]
          rfl
      obtain ⟨mid, hs1, hs2⟩ := hs_step12
      dsimp only [runClocked]
      rw [hs1]
      dsimp only [runClocked]
      rw [hs2]
      dsimp only
      have ih := allTrueMach_scan rest (acc && b) (k + 1) fuel'
        (by dsimp only [List.length_cons] at hfuel; omega)
      rw [ih]
      dsimp only [allTrueBool, List.length_cons]
      have hbool : ((acc && b) && allTrueBool rest) = (acc && (b && allTrueBool rest)) :=
        Bool.and_assoc acc b (allTrueBool rest)
      rw [hbool]
      have hfst : Cfg.mk 9 (some (acc && (b && allTrueBool rest))) ([] : List TmCell)
          (List.replicate (1 + (k + 1 + rest.length)) none) =
          Cfg.mk 9 (some (acc && (b && allTrueBool rest))) ([] : List TmCell)
            (List.replicate (1 + (k + (rest.length + 1))) none) :=
        congrArg
          (fun m => Cfg.mk 9 (some (acc && (b && allTrueBool rest))) ([] : List TmCell)
            (List.replicate m none))
          (by omega)
      exact Prod.ext hfst (by omega)

private theorem allTrueMach_run_nil :
    runClocked allTrueMach (4 * ([] : List Bool).length + 1) (initCfg 0 []) =
      ({ q := 9, head := some true, left := [], right := [] }, 1) := rfl

private theorem allTrueMach_run_cons (b : Bool) (bs : List Bool) :
    runClocked allTrueMach (4 * (b :: bs).length + 1) (initCfg 0 (b :: bs)) =
      ({ q := 9, head := some (b && allTrueBool bs), left := [],
          right := List.replicate (1 + bs.length) none },
        4 * (b :: bs).length) := by
  have hs1 : step allTrueMach (initCfg 0 (b :: bs)) =
      some { q := scanSt b, head := crumbHead 0, left := crumbLeft 0, right := encodeRight bs } := by
    cases b <;> rfl
  dsimp only [runClocked]
  rw [hs1]
  dsimp only
  have hscan := allTrueMach_scan bs b 0 (4 * (b :: bs).length)
    (by dsimp only [List.length_cons]; omega)
  rw [hscan]
  dsimp only [List.length_cons]
  have hfst : Cfg.mk 9 (some (b && allTrueBool bs)) ([] : List TmCell)
      (List.replicate (1 + (0 + bs.length)) none) =
      Cfg.mk 9 (some (b && allTrueBool bs)) ([] : List TmCell)
        (List.replicate (1 + bs.length) none) :=
    congrArg
      (fun m => Cfg.mk 9 (some (b && allTrueBool bs)) ([] : List TmCell)
        (List.replicate m none))
      (by omega)
  exact Prod.ext hfst (by omega)

private theorem blankEq_replicate_none_nil (m : Nat) :
    BlankEq (List.replicate m (none : TmCell)) [] :=
  (blankEq_pad ([] : List TmCell) m).symm_of

private theorem decodeCfg_replicate_none (q : Nat) (res : Bool) (m : Nat) :
    decodeCfg { q := q, head := some res, left := [], right := List.replicate m (none : TmCell) } =
      [res] := by
  dsimp only [decodeCfg]
  congr 1
  cases m with
  | zero => rfl
  | succ _ => rfl

def allTrueBlankCleanTM0 : BlankCleanTM0 where
  start := 0
  mach := allTrueMach
  fuel := fun x => 4 * x.length + 1
  halted := fun x => by
    cases x with
    | nil => rfl
    | cons b bs =>
      rw [allTrueMach_run_cons]
      rfl
  clean := fun x => by
    cases x with
    | nil =>
      rw [allTrueMach_run_nil]
      exact CfgEq.rfl_of _
    | cons b bs =>
      rw [allTrueMach_run_cons]
      dsimp only
      rw [decodeCfg_replicate_none]
      exact ⟨rfl, rfl, BlankEq.rfl_of _, blankEq_replicate_none_nil (1 + bs.length)⟩

theorem allTrueBlankCleanTM0_steps_nil :
    blankCleanTm0CostModel.steps allTrueBlankCleanTM0 [] = 1 := rfl

theorem allTrueBlankCleanTM0_steps (b : Bool) (bs : List Bool) :
    blankCleanTm0CostModel.steps allTrueBlankCleanTM0 (b :: bs) = 4 * (b :: bs).length := by
  change (runClocked allTrueMach (4 * (b :: bs).length + 1) (initCfg 0 (b :: bs))).2 =
    4 * (b :: bs).length
  rw [allTrueMach_run_cons]

theorem allTrue_inP_blankCleanTm0 : InP blankCleanTm0CostModel allTrue := by
  refine ⟨allTrueBlankCleanTM0, ⟨4, 1, fun w => ?_⟩, fun w => ?_⟩
  · cases w with
    | nil =>
      rw [allTrueBlankCleanTM0_steps_nil]
      decide
    | cons b bs =>
      rw [allTrueBlankCleanTM0_steps b bs, Nat.pow_one]
      omega
  · show allTrue w ↔ (blankCleanRun allTrueBlankCleanTM0 w).1 = [true]
    rw [← allTrueBool_eq_true_iff w]
    cases w with
    | nil =>
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    | cons b bs =>
      change (b && allTrueBool bs) = true ↔
        decodeCfg (runClocked allTrueMach (4 * (b :: bs).length + 1)
          (initCfg 0 (b :: bs))).1 = [true]
      rw [allTrueMach_run_cons, decodeCfg_replicate_none]
      constructor
      · intro h; rw [h]
      · intro h; exact (List.cons.inj h).1

/-- Polynomial-time simulation between two declared cost models with input-reading allowance. -/
structure PolySimulation (M1 M2 : CostModel) where
  compile : M1.Prog → M2.Prog
  compile_out : ∀ (p : M1.Prog) (x : List Bool), M2.out (compile p) x = M1.out p x
  overhead_c : Nat
  overhead_k : Nat
  compile_steps : ∀ (p : M1.Prog) (x : List Bool),
    M2.steps (compile p) x ≤ overhead_c * (M1.steps p x + x.length + 1) ^ overhead_k

def PolySimulation.refl (M : CostModel) : PolySimulation M M where
  compile := id
  compile_out := fun _ _ => rfl
  overhead_c := 1
  overhead_k := 1
  compile_steps := fun p x => by
    rw [Nat.pow_one, Nat.one_mul]
    dsimp only [id]
    omega

def PolySimulation.trans {M1 M2 M3 : CostModel}
    (s12 : PolySimulation M1 M2) (s23 : PolySimulation M2 M3) : PolySimulation M1 M3 where
  compile := fun p => s23.compile (s12.compile p)
  compile_out := fun p x => (s23.compile_out (s12.compile p) x).trans (s12.compile_out p x)
  overhead_c := s23.overhead_c * (s12.overhead_c + 1) ^ s23.overhead_k
  overhead_k := (s12.overhead_k + 1) * s23.overhead_k
  compile_steps := fun p x => by
    let a := M1.steps p x + x.length + 1
    have hapos : 1 ≤ a := by omega
    have h1 : M2.steps (s12.compile p) x ≤ s12.overhead_c * a ^ s12.overhead_k :=
      s12.compile_steps p x
    have hpow1 : a ^ s12.overhead_k ≤ a ^ (s12.overhead_k + 1) :=
      Nat.pow_le_pow_right hapos (Nat.le_succ s12.overhead_k)
    have hxlen : x.length + 1 ≤ a ^ (s12.overhead_k + 1) := by
      have ha1 : x.length + 1 ≤ a ^ 1 := by rw [Nat.pow_one]; omega
      exact Nat.le_trans ha1 (Nat.pow_le_pow_right hapos (by omega))
    have hmid : M2.steps (s12.compile p) x + x.length + 1 ≤
        (s12.overhead_c + 1) * a ^ (s12.overhead_k + 1) := by
      have hmul : s12.overhead_c * a ^ s12.overhead_k ≤ s12.overhead_c * a ^ (s12.overhead_k + 1) :=
        Nat.mul_le_mul_left s12.overhead_c hpow1
      have hadd : (s12.overhead_c + 1) * a ^ (s12.overhead_k + 1) =
          s12.overhead_c * a ^ (s12.overhead_k + 1) + a ^ (s12.overhead_k + 1) :=
        Nat.succ_mul s12.overhead_c _
      omega
    calc M3.steps (s23.compile (s12.compile p)) x
        ≤ s23.overhead_c * (M2.steps (s12.compile p) x + x.length + 1) ^ s23.overhead_k :=
          s23.compile_steps (s12.compile p) x
      _ ≤ s23.overhead_c * ((s12.overhead_c + 1) * a ^ (s12.overhead_k + 1)) ^ s23.overhead_k :=
          Nat.mul_le_mul_left s23.overhead_c (Nat.pow_le_pow_left hmid s23.overhead_k)
      _ = s23.overhead_c * (s12.overhead_c + 1) ^ s23.overhead_k *
            a ^ ((s12.overhead_k + 1) * s23.overhead_k) := by
          rw [Nat.mul_pow, Nat.pow_mul, Nat.mul_assoc]

theorem polyProg_of_polySimulation {M1 M2 : CostModel} (sim : PolySimulation M1 M2)
    {p : M1.Prog} (hp : PolyProg M1 p) : PolyProg M2 (sim.compile p) := by
  obtain ⟨cp, kp, hbp⟩ := hp
  have hG : PolyBounded (fun n => cp * (n + 1) ^ kp + n) :=
    polyBounded_add (polyBounded_powBound cp kp) polyBounded_id
  obtain ⟨c', k', hF⟩ := polyBounded_comp
    (f := fun m => sim.overhead_c * (m + 1) ^ sim.overhead_k)
    (polyBounded_powBound sim.overhead_c sim.overhead_k) hG
  refine ⟨c', k', fun w => Nat.le_trans (sim.compile_steps p w) (Nat.le_trans ?_ (hF w.length))⟩
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have hw := hbp w
  omega

theorem inP_of_polySimulation {M1 M2 : CostModel} (sim : PolySimulation M1 M2)
    {L : List Bool → Prop} (hL : InP M1 L) : InP M2 L := by
  obtain ⟨p, hp, hdec⟩ := hL
  refine ⟨sim.compile p, polyProg_of_polySimulation sim hp, fun w => ?_⟩
  rw [hdec w, sim.compile_out p w]

theorem np_of_polySimulation {M1 M2 : CostModel} (sim : PolySimulation M1 M2)
    {pair : List Bool → List Bool → List Bool}
    {L : List Bool → Prop} (hL : NP M1 pair L) : NP M2 pair L := by
  obtain ⟨c, k, V, hV, hx⟩ := hL
  exact ⟨c, k, V, inP_of_polySimulation sim hV, hx⟩

def cleanToBlankPolySimulation : PolySimulation cleanTm0CostModel blankCleanTm0CostModel where
  compile := CleanTM0.toBlankClean
  compile_out := fun _ _ => rfl
  overhead_c := 1
  overhead_k := 1
  compile_steps := fun p x => by
    rw [Nat.pow_one, Nat.one_mul]
    change cleanTm0CostModel.steps p x ≤ cleanTm0CostModel.steps p x + x.length + 1
    omega

theorem no_polySimulation_blankClean_to_clean :
    ¬ Nonempty (PolySimulation blankCleanTm0CostModel cleanTm0CostModel) := by
  rintro ⟨sim⟩
  obtain ⟨p, _, hdec⟩ := inP_of_polySimulation sim allTrue_inP_blankCleanTm0
  exact cleanTM0_cannot_decide_allTrue ⟨p, hdec⟩

/-- Simulation with overhead bounded in source steps alone. The overhead budget has no input-length term. -/
structure StepOnlySimulation (M1 M2 : CostModel) where
  compile : M1.Prog → M2.Prog
  compile_out : ∀ (p : M1.Prog) (x : List Bool), M2.out (compile p) x = M1.out p x
  overhead_c : Nat
  overhead_k : Nat
  compile_steps : ∀ (p : M1.Prog) (x : List Bool),
    M2.steps (compile p) x ≤ overhead_c * (M1.steps p x + 1) ^ overhead_k

theorem no_stepOnlySimulation_fnModel_to_blankCleanTm0 :
    ¬ Nonempty (StepOnlySimulation fnModel blankCleanTm0CostModel) := by
  rintro ⟨sim⟩
  obtain ⟨e, hdec, hsteps⟩ := fnModel_allTrue_const_budget
  apply blankCleanTm0_no_const_budget_decides_allTrue
  refine ⟨sim.compile e, sim.overhead_c * 2 ^ sim.overhead_k, fun w => ?_, fun w => ?_⟩
  · rw [hdec w, sim.compile_out e w]
  · have hs := sim.compile_steps e w
    rw [hsteps w] at hs
    exact hs

end BlankCleanTM0Simulation

/-! ### Part 11: Batched Dynamic Behavioral Quotient Perturbations (`HYP-B1`) -/

section BatchedDynamicBehavioralQuotient

open WitnessedDifference.BehavioralQuotient

theorem batchedWithinClass_run_observe_eq {State Context Readout : Type _}
    (action action' : Context → State → State) (observe : State → Readout)
    (hsim : ∀ (c : Context) (s : State),
      BehavioralEq action observe (action' c s) (action c s)) :
    ∀ (w : List Context) (s : State),
      observe (run action' w s) = observe (run action w s) := by
  intro w
  induction w with
  | nil =>
    intro s
    rfl
  | cons c rest ih =>
    intro s
    change observe (run action' rest (action' c s)) = observe (run action rest (action c s))
    exact (ih (action' c s)).trans (hsim c s rest)

theorem batchedWithinClass_behavioralEq_iff {State Context Readout : Type _}
    (action action' : Context → State → State) (observe : State → Readout)
    (hsim : ∀ (c : Context) (s : State),
      BehavioralEq action observe (action' c s) (action c s))
    (x y : State) :
    BehavioralEq action' observe x y ↔ BehavioralEq action observe x y := by
  constructor
  · intro h w
    have hx := batchedWithinClass_run_observe_eq action action' observe hsim w x
    have hy := batchedWithinClass_run_observe_eq action action' observe hsim w y
    exact hx.symm.trans ((h w).trans hy)
  · intro h w
    have hx := batchedWithinClass_run_observe_eq action action' observe hsim w x
    have hy := batchedWithinClass_run_observe_eq action action' observe hsim w y
    exact hx.trans ((h w).trans hy.symm)

def ReachesEdited {State Context : Type _}
    (action : Context → State → State) (Edited : State → Prop) (x : State) : Prop :=
  ∃ u : State, Edited u ∧ ReachesState action x u

theorem batchedOutsideCone_run_eq {State Context : Type _}
    (action action' : Context → State → State)
    (Edited : State → Prop)
    (hagree : ∀ (c : Context) (s : State), ¬ Edited s → action' c s = action c s) :
    ∀ (w : List Context) (s : State), ¬ ReachesEdited action Edited s →
      run action' w s = run action w s := by
  intro w
  induction w with
  | nil =>
    intro s _
    rfl
  | cons c rest ih =>
    intro s hno
    have hnotEd : ¬ Edited s := fun hed => hno ⟨s, hed, ⟨[], rfl⟩⟩
    have hnoNext : ¬ ReachesEdited action Edited (action c s) := by
      rintro ⟨u, hed, v, hv⟩
      exact hno ⟨u, hed, ⟨c :: v, hv⟩⟩
    change run action' rest (action' c s) = run action rest (action c s)
    rw [hagree c s hnotEd]
    exact ih (action c s) hnoNext

theorem batchedOutsideCone_behavioralEq_iff {State Context Readout : Type _}
    (action action' : Context → State → State) (observe : State → Readout)
    (Edited : State → Prop)
    (hagree : ∀ (c : Context) (s : State), ¬ Edited s → action' c s = action c s)
    (x y : State)
    (hx : ¬ ReachesEdited action Edited x) (hy : ¬ ReachesEdited action Edited y) :
    BehavioralEq action' observe x y ↔ BehavioralEq action observe x y := by
  constructor
  · intro h w
    have hrx := batchedOutsideCone_run_eq action action' Edited hagree w x hx
    have hry := batchedOutsideCone_run_eq action action' Edited hagree w y hy
    have hxy := h w
    rw [hrx, hry] at hxy
    exact hxy
  · intro h w
    have hrx := batchedOutsideCone_run_eq action action' Edited hagree w x hx
    have hry := batchedOutsideCone_run_eq action action' Edited hagree w y hy
    rw [hrx, hry]
    exact h w

end BatchedDynamicBehavioralQuotient

end OmegaCodex.WitnessedPackageComposition

#print axioms OmegaCodex.WitnessedPackageComposition.WitnessedPackage.same
#print axioms OmegaCodex.WitnessedPackageComposition.WitnessedPackage.compose_preserves_same
#print axioms OmegaCodex.WitnessedPackageComposition.WitnessedPackage.compose_admissions_iff
#print axioms OmegaCodex.WitnessedPackageComposition.WitnessedPackage.admission_cannot_vanish
#print axioms OmegaCodex.WitnessedPackageComposition.PkgChain.collapse_same
#print axioms OmegaCodex.WitnessedPackageComposition.PkgChain.collapse_workCost
#print axioms OmegaCodex.WitnessedPackageComposition.ReachCertPkg.seq_cert_length
#print axioms OmegaCodex.WitnessedPackageComposition.swapComposed_reach
#print axioms OmegaCodex.WitnessedPackageComposition.workCost_mono_left
#print axioms OmegaCodex.WitnessedPackageComposition.workCost_mono_right
#print axioms OmegaCodex.WitnessedPackageComposition.total_certSteps_le_workCost
#print axioms OmegaCodex.WitnessedPackageComposition.pkgChain_bounds_collapse_workCost
#print axioms OmegaCodex.WitnessedPackageComposition.transport_via_packages
#print axioms OmegaCodex.WitnessedPackageComposition.obstruction_of_decideSame_false
#print axioms OmegaCodex.WitnessedPackageComposition.fin_package_transport_obstruction
#print axioms OmegaCodex.WitnessedPackageComposition.pentachoronCocycle_box
#print axioms OmegaCodex.WitnessedPackageComposition.pentachoronCocycle_is_cocycle
#print axioms OmegaCodex.WitnessedPackageComposition.pentachoron_certificate_optimal
#print axioms OmegaCodex.WitnessedPackageComposition.pentachoronShifted_residual_eq
#print axioms OmegaCodex.WitnessedPackageComposition.pentachoron_shifted_cocycle
#print axioms OmegaCodex.WitnessedPackageComposition.pentachoron_shifted_certificate_optimal
#print axioms OmegaCodex.WitnessedPackageComposition.pentachoron_zero_gauge_suboptimal
#print axioms OmegaCodex.WitnessedPackageComposition.pentachoron_bottleneck_breaks_naive_cocycle
#print axioms OmegaCodex.WitnessedPackageComposition.pentachoronReroutedCocycle_box
#print axioms OmegaCodex.WitnessedPackageComposition.pentachoronReroutedCocycle_is_cocycle
#print axioms OmegaCodex.WitnessedPackageComposition.pentachoron_rerouted_certificate_optimal
#print axioms OmegaCodex.WitnessedPackageComposition.count_5_4_and_5_6
#print axioms OmegaCodex.WitnessedPackageComposition.five_input_fn_needs_six
#print axioms OmegaCodex.WitnessedPackageComposition.boolFnPointed_emission_singleton
#print axioms OmegaCodex.WitnessedPackageComposition.five_input_package_obstruction
#print axioms OmegaCodex.WitnessedPackageComposition.behavioralEq_iff_obs_and_succ
#print axioms OmegaCodex.WitnessedPackageComposition.withinClassUpdate_run_observe_eq
#print axioms OmegaCodex.WitnessedPackageComposition.withinClassUpdate_behavioralEq_iff
#print axioms OmegaCodex.WitnessedPackageComposition.outsideCone_run_eq
#print axioms OmegaCodex.WitnessedPackageComposition.outsideCone_behavioralEq_iff
#print axioms OmegaCodex.WitnessedPackageComposition.crossClassUpdate_splits_and_merges
#print axioms OmegaCodex.WitnessedPackageComposition.decodeCfg_initCfg
#print axioms OmegaCodex.WitnessedPackageComposition.readBits_length_le_countSome
#print axioms OmegaCodex.WitnessedPackageComposition.step_countSome_le
#print axioms OmegaCodex.WitnessedPackageComposition.runClocked_steps_le
#print axioms OmegaCodex.WitnessedPackageComposition.runClocked_size_law
#print axioms OmegaCodex.WitnessedPackageComposition.seqCleanTM0_out
#print axioms OmegaCodex.WitnessedPackageComposition.seqCleanTM0_steps
#print axioms OmegaCodex.WitnessedPackageComposition.fnModel_allTrue_const_budget
#print axioms OmegaCodex.WitnessedPackageComposition.tm0_no_const_budget_decides_allTrue
#print axioms OmegaCodex.WitnessedPackageComposition.step_tapeCells_mono
#print axioms OmegaCodex.WitnessedPackageComposition.runClocked_tapeCells_mono
#print axioms OmegaCodex.WitnessedPackageComposition.cleanTM0_cannot_decide_allTrue
#print axioms OmegaCodex.WitnessedPackageComposition.decodeCfg_congr
#print axioms OmegaCodex.WitnessedPackageComposition.runClocked_congr
#print axioms OmegaCodex.WitnessedPackageComposition.seqBlankCleanTM0_out
#print axioms OmegaCodex.WitnessedPackageComposition.seqBlankCleanTM0_steps
#print axioms OmegaCodex.WitnessedPackageComposition.blankCleanTm0_no_const_budget_decides_allTrue
#print axioms OmegaCodex.WitnessedPackageComposition.allTrueBlankCleanTM0_steps_nil
#print axioms OmegaCodex.WitnessedPackageComposition.allTrueBlankCleanTM0_steps
#print axioms OmegaCodex.WitnessedPackageComposition.allTrue_inP_blankCleanTm0
#print axioms OmegaCodex.WitnessedPackageComposition.polyProg_of_polySimulation
#print axioms OmegaCodex.WitnessedPackageComposition.inP_of_polySimulation
#print axioms OmegaCodex.WitnessedPackageComposition.np_of_polySimulation
#print axioms OmegaCodex.WitnessedPackageComposition.no_polySimulation_blankClean_to_clean
#print axioms OmegaCodex.WitnessedPackageComposition.no_stepOnlySimulation_fnModel_to_blankCleanTm0
#print axioms OmegaCodex.WitnessedPackageComposition.batchedWithinClass_run_observe_eq
#print axioms OmegaCodex.WitnessedPackageComposition.batchedWithinClass_behavioralEq_iff
#print axioms OmegaCodex.WitnessedPackageComposition.batchedOutsideCone_run_eq
#print axioms OmegaCodex.WitnessedPackageComposition.batchedOutsideCone_behavioralEq_iff
