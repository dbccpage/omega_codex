import ComputationDescent

/-! A small port from the round 001 PoC, followed by its specialization to
the live report kernels. The receipt identifies the source and the checked terms. -/
namespace Eschaton.PartialObservation

universe u v w
variable {X : Sort u} {V : Sort v} {P : Sort w}

def SingleValued (Observe : X → V → Prop) : Prop :=
  ∀ {x v₁ v₂}, Observe x v₁ → Observe x v₂ → v₁ = v₂

def Recovers (Observe : X → V → Prop) (encode : X → P)
    (Decode : P → V → Prop) : Prop :=
  ∀ {x v}, Observe x v → Decode (encode x) v

theorem no_recovery_of_collision
    {Observe : X → V → Prop} {encode : X → P} {Decode : P → V → Prop}
    (single : SingleValued Decode) {x y : X} {v₁ v₂ : V}
    (same : encode x = encode y)
    (hx : Observe x v₁) (hy : Observe y v₂) (different : v₁ ≠ v₂) :
    ¬ Recovers Observe encode Decode := by
  intro recover
  have second : Decode (encode x) v₂ := by
    rw [same]
    exact recover hy
  exact different (single (recover hx) second)

def Graph (f : X → V) : X → V → Prop := fun x v => f x = v

theorem graph_singleValued (f : X → V) : SingleValued (Graph f) :=
  fun h₁ h₂ => h₁.symm.trans h₂

theorem graph_recovers_iff (encode : X → P) (readout : X → V) (decode : P → V) :
    Recovers (Graph readout) encode (Graph decode) ↔
      ∀ x, decode (encode x) = readout x := by
  constructor
  · intro h x
    exact h (x := x) (v := readout x) rfl
  · intro h x v hv
    exact (h x).trans hv

theorem no_decoder_of_collision (encode : X → P) (readout : X → V)
    {x y : X} (same : encode x = encode y) (different : readout x ≠ readout y) :
    ¬ ∃ decode : P → V, ∀ z, decode (encode z) = readout z := by
  intro h
  rcases h with ⟨decode, recovery⟩
  exact no_recovery_of_collision
    (Observe := Graph readout) (encode := encode) (Decode := Graph decode)
    (graph_singleValued decode) same
    (show Graph readout x (readout x) from rfl)
    (show Graph readout y (readout y) from rfl) different
    ((graph_recovers_iff encode readout decode).mpr recovery)

/-- The PoC observation rule yields the live kernel statement. -/
theorem kernelNoDecoder {X R A : Type} (report : X → R) (question : X → A) {x y : X}
    (same : ZeroRel (kernelObs report) x y) (split : ¬ ZeroRel (kernelObs question) x y) :
    ¬ ∃ decode : R → A, ∀ z, decode (report z) = question z :=
  no_decoder_of_collision report question ((kernel_zeroRel report x y).mp same)
    (fun eq => split ((kernel_zeroRel question x y).mpr eq))

/-- Even one input can carry incompatible output claims if the source is relational. -/
theorem oneInputBlocks (decode : Unit → Bool → Prop) (single : SingleValued decode) :
    ¬ Recovers (fun (_ : Unit) (_ : Bool) => True) id decode :=
  no_recovery_of_collision single (x := ()) (y := ()) (v₁ := false) (v₂ := true)
    rfl True.intro True.intro (by decide)

end Eschaton.PartialObservation
