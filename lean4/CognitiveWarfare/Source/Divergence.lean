/-
Institutional vs actor perception divergence: finite statements.
Dependency-free (core Lean only). AuthorityEffect: None.
Report: documentation/programme/perception_divergence.md
Executable companion: code/divergence (Rust).

Every numeric table below is a stipulated assumption (A1..A8 in the report),
not a measured historical quantity.
-/
namespace Divergence

/-! ## 1. The general divergence object -/

/-- Residual of an aggregation rule `agg` on evidence state `s`:
institutional belief minus pooled private belief (log10 units, A4). -/
def residual {S R : Type} (pooled : S → Int) (report : S → R) (agg : R → Int) (s : S) : Int :=
  agg (report s) - pooled s

/-- Zero-residual criterion. Some aggregation of reports reproduces pooled
evidence on every state iff reports never merge states with different pooled
belief (pooled belief is constant on report fibers).
Lean 4.33 port (omega_codex, 2026-11-17): the reverse direction takes an
explicit preimage selector `pick` for reports, so that the aggregation rule is
built without `Classical.choose`. -/
theorem zero_residual_iff {S R : Type} (pooled : S → Int) (report : S → R)
    (pick : R → Option S)
    (hpick : ∀ s, ∃ t, pick (report s) = some t ∧ report t = report s) :
    (∃ agg : R → Int, ∀ s, residual pooled report agg s = 0) ↔
    (∀ s t, report s = report t → pooled s = pooled t) := by
  constructor
  · intro ⟨agg, h⟩ s t hst
    have hs := h s
    have ht := h t
    simp only [residual] at hs ht
    rw [hst] at hs
    omega
  · intro h
    refine ⟨fun r => match pick r with | some t => pooled t | none => 0, ?_⟩
    intro s
    obtain ⟨t, ht, hrt⟩ := hpick s
    simp only [residual, ht]
    have := h _ _ hrt
    omega

/-- Absolute difference without Mathlib. -/
def dist (a b : Int) : Int := if a ≤ b then b - a else a - b

/-- Collision lower bound. If two states share a report, every aggregation rule
has total absolute residual on them at least their pooled-belief gap; so some
state carries at least half of it. -/
theorem collision_lower_bound {S R : Type} (pooled : S → Int) (report : S → R)
    (agg : R → Int) (s t : S) (h : report s = report t) :
    dist (pooled s) (pooled t) ≤
      dist 0 (residual pooled report agg s) + dist 0 (residual pooled report agg t) := by
  simp only [residual, h]
  generalize agg (report t) = x
  generalize pooled s = a
  generalize pooled t = b
  simp only [dist]
  split <;> split <;> split <;> omega

/-! ## 2. Minimal Challenger instance (N = 3 actors, K = 4 levels) -/

/-- Signal levels (A2): 0 none, 1 erosion, 2 blow-by, 3 cold-temperature blow-by. -/
abbrev Sig := Fin 4

-- Lean 4.33 port (omega_codex, 2026-11-17): 4.33 core has no Max (Fin n) instance.
instance : Max Sig := maxOfLe

/-- Belief map (A3): level `s` ↦ exponent `e`, failure probability `10^(-e)`.
0 ↦ 5 (1/100,000) … 3 ↦ 2 (1/100). -/
def E (s : Sig) : Int := 5 - s.val

/-- Normalization-of-deviance reclassification (A5): a level inside the
experience base (below θ) is reported upward as "no anomaly". -/
def reclass (θ : Nat) (s : Sig) : Sig := if s.val < θ then 0 else s

/-- Threshold update after a flight with observed level `o` and no failure (A6). -/
def step (θ : Nat) (o : Sig) : Nat := max θ (o.val + 1)

/-- Threshold after a flight history. -/
def theta (θ0 : Nat) (hist : List Sig) : Nat := hist.foldl step θ0

theorem step_mono (θ : Nat) (o : Sig) : θ ≤ step θ o := Nat.le_max_left _ _

/-- Normalization only moves the threshold up: no flight history can restore
an earlier, stricter classification. -/
theorem theta_mono (hist : List Sig) : ∀ θ0, θ0 ≤ theta θ0 hist := by
  induction hist with
  | nil => intro θ0; exact Nat.le_refl _
  | cons o rest ih =>
    intro θ0
    exact Nat.le_trans (step_mono θ0 o) (ih (step θ0 o))

/-- Stylized flight record (A7): STS-2 erosion, STS-41B erosion+, STS-51C blow-by. -/
def flights : List Sig := [1, 2, 3]

theorem drift : theta 1 [] = 1 ∧ theta 1 [1] = 2 ∧ theta 1 [1, 2] = 3 ∧ theta 1 flights = 4 := by
  decide

/-- Three actors' signals; evidence pooled by worst case (A1). -/
def poolMax (a b c : Sig) : Sig := max a (max b c)

/-- Report reaching the top of a chain whose institutions all apply `reclass θ`
(identity channels, A5; repeated reclassification is idempotent). -/
def topReport (θ : Nat) (a b c : Sig) : Sig := reclass θ (reclass θ (poolMax a b c))

/-- Institutional residual using the institution's own belief map. -/
def gap (θ : Nat) (a b c : Sig) : Int := E (topReport θ a b c) - E (poolMax a b c)

/-- The Challenger gap: engineers' evidence 1/100, institution 1/100,000. -/
theorem challenger_gap : gap (theta 1 flights) 3 3 0 = 3 := by decide

/-- Gap opens only once the record has absorbed the observed level. -/
theorem gap_by_prefix :
    gap (theta 1 []) 3 3 0 = 0 ∧ gap (theta 1 [1]) 3 3 0 = 0 ∧
    gap (theta 1 [1, 2]) 3 3 0 = 0 ∧ gap (theta 1 flights) 3 3 0 = 3 := by
  decide

/-- Zero condition, instance: with no normalization (θ ≤ 1) the residual vanishes everywhere. -/
theorem no_drift_no_gap : ∀ a b c : Sig, gap 1 a b c = 0 := by decide

/-- Residual is never negative here: reclassification only hides severity. -/
theorem gap_nonneg : ∀ θ : Fin 6, ∀ a b c : Sig, 0 ≤ gap θ.val a b c := by decide

/-- LGGR reading. Local green: each institution's reclassification is exactly
its own rule applied to a threshold justified by the flight record. Global red:
no aggregation of the top report reproduces pooled evidence. -/
theorem local_green :
    theta 1 flights = 4 ∧ ∀ s : Sig, reclass 4 (reclass 4 s) = reclass 4 s := by decide

theorem global_red :
    ¬ ∃ agg : Sig → Int, ∀ s : Sig, residual E (fun s => reclass 4 s) agg s = 0 := by
  rw [zero_residual_iff E (fun s => reclass 4 s) (fun r => some r)
    (fun s => ⟨reclass 4 s, rfl, by revert s; decide⟩)]
  intro h
  have := h 0 3 (by decide)
  revert this
  decide

/-! ## 3. Kuran threshold cascades -/

/-- One round: public dissent count = number of actors whose threshold is met. -/
def kstep (τ : List Nat) (d : Nat) : Nat := (τ.filter (fun t => decide (t ≤ d))).length

def kiter (τ : List Nat) : Nat → Nat → Nat
  | 0, d => d
  | n + 1, d => kiter τ n (kstep τ d)

/-- Outcome from zero public dissent after `|τ|` rounds. -/
def cascade (τ : List Nat) : Nat := kiter τ τ.length 0

theorem kstep_mono (τ : List Nat) {d d' : Nat} (h : d ≤ d') : kstep τ d ≤ kstep τ d' := by
  induction τ with
  | nil => exact Nat.le_refl _
  | cons t rest ih =>
    simp only [kstep, List.filter_cons] at ih ⊢
    by_cases h1 : t ≤ d
    · have h2 : t ≤ d' := Nat.le_trans h1 h
      simp [h1, h2]
      exact ih
    · by_cases h2 : t ≤ d'
      · simp [h1, h2]
        exact Nat.le_succ_of_le ih
      · simp [h1, h2]
        exact ih

theorem kstep_le (τ : List Nat) (d : Nat) : kstep τ d ≤ τ.length := List.length_filter_le _ _

/-- Stylized teleconference room (A8): two engineers dissent unconditionally;
the next actor needs three public dissenters. Dissent stalls at 2. -/
def room : List Nat := [0, 0, 3, 3, 4]

theorem room_stalls : cascade room = 2 ∧ kstep room 2 = 2 := by decide

/-- One additional actor with threshold 2 tips the whole room. -/
theorem room_tips : cascade (2 :: room) = 6 := by decide

/-- Preference falsification gap if all five privately doubt the launch. -/
theorem falsification_gap : room.length - cascade room = 3 := by decide

#print axioms zero_residual_iff
#print axioms collision_lower_bound
#print axioms theta_mono
#print axioms drift
#print axioms challenger_gap
#print axioms gap_by_prefix
#print axioms no_drift_no_gap
#print axioms gap_nonneg
#print axioms local_green
#print axioms global_red
#print axioms kstep_mono
#print axioms kstep_le
#print axioms room_stalls
#print axioms room_tips
#print axioms falsification_gap

end Divergence
