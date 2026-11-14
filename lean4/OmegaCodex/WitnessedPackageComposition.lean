import OmegaCodex.Presentation
import Computation.ReachCertificate
import ProjectionObstruction.DualWitness.GeneralCertificate
import Computation.CircuitCounting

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
