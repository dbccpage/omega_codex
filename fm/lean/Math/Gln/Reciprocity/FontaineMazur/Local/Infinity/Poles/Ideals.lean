import Gln.Reciprocity.FontaineMazur.Local.Lattice.RepresentationBoxes

noncomputable section

open Real Filter FontaineMazurTheory.Fine FontaineMazurTheory.Traces
open scoped RealInnerProductSpace

namespace FontaineMazurTheory.Local.Infinity.Poles

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {P : PrimeDepths Λ}

abbrev Ball (n : ℕ) := ZMod (2 ^ n)

section

variable {I : Type} (S : Scale I)

def IsLow {A : I → Type} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)] (Z : ∀ i, G.points.Point (A i)) (u : I → ℝ) : Prop :=
  ∀ {c : I → ℝ}, S.Small c → ∃ Z' : ∀ i, G.points.Point (A i), (S.Short fun i => dist (Z i) (Z' i)) ∧
    ∀ i, HtLE (Z' i).filt (exp (u i - c i))

variable (P) in
structure IsOver (p : I → ℕ) (d : I → Λ) (a l : I → ℝ) : Prop where
  prime : ∀ i, (p i).Prime
  near : S.Small fun i => |log (p i) - l i|
  pos : ∀ i, 0 < d i
  le : ∃ e, S.Small e ∧ ∀ i, d i ≤ exp (a i + e i) • P (p i)

end

variable (G P) in
structure Ideals where
  ideal : ∀ (n : ℕ) (_a _l : ℝ), G.points.Point (Ball n)
  width : ℕ
  sparse : ∀ (n _R : ℕ) (_a : ℝ), G.points.Point (Ball n × Ball (width * n))
  ideal_box : ∀ {I : Type} {S : Scale I} {n : I → ℕ} (a : I → ℝ) {l : I → ℝ}, (S.Bounded fun i => n i) →
    (∀ i, l i ∈ Set.Icc 0 (n i * log 2)) → (S.IsSharp (P := fun _ => G.points) fun i => ideal (n i) (a i) (l i)) ∧
      (S.Small fun i => G.points.mass (ideal (n i) (a i) (l i)) + (n i * log 2 - l i)) ∧
      IsLow S (fun i => ideal (n i) (a i) (l i)) fun i => a i + l i
  ideal_dvd : ∀ {I : Type} {S : Scale I} {n p : I → ℕ} [∀ i, NeZero (p i)] {d a l}, (S.Bounded fun i => n i) →
    (∀ i, l i ∈ Set.Icc 0 (n i * log 2)) → IsOver P S p d a l → ∀ E : Elements S fun i => G.pairingAt (d i),
    ∀ x ∈ E.group fun i => ideal (n i) (a i) (l i), E.inducedElementHom (fun i (k : Ball (n i)) => (k.val : ZMod (p i))) x = 0
  ideal_mul : ∀ {I : Type} {S : Scale I} {n p : I → ℕ} {d} {a l l' : I → ℝ}, (S.Bounded fun i => n i) →
    (∀ i, 0 ≤ l i) → (∀ i, 0 ≤ l' i) → (∀ i, l i + l' i ≤ n i * log 2) → IsOver P S p d (fun i => a i + l i) l' →
    (S.Small fun i => (G.pairingAt (d i)).pair (ideal (3 * n i) (a i) (l i)) (ideal (3 * n i) (a i + l i) (l' i)) -
      ⟪ideal (3 * n i) (a i) (l i), ideal (3 * n i) (a i + l i) (l' i)⟫) →
    ∀ E : Elements S fun i => G.pairingAt (d i), ∀ x ∈ E.group fun i => ideal (n i) (a i) (l i),
      E.inducedElementHom (fun i (k : Ball (n i)) => ((p i * k.val : ℕ) : Ball (3 * n i))) x ∈ E.group fun i => ideal (3 * n i) (a i) (l i + l' i)
  sparse_box : ∀ {I : Type} {S : Scale I} {n : I → ℕ} (R : I → ℕ) (a : I → ℝ), (S.Bounded fun i => n i) →
    (S.IsSharp (P := fun _ => G.points) fun i => sparse (n i) (R i) (a i)) ∧
      S.Small fun i => ⟪G.points.sum (G.points.neg _) 0, sparse (n i) (R i) (a i)⟫
  sparse_low : ∀ {I : Type} {S : Scale I} {n R : I → ℕ} (a : I → ℝ), (S.Bounded fun i => n i) →
    (S.Small fun i => log (log (R i))) → IsLow S (fun i => sparse (n i) (R i) (a i)) fun i => a i + n i * log 2
  sparse_dvd : ∀ {I : Type} {S : Scale I} {n p : I → ℕ} [∀ i, NeZero (p i)] (R : I → ℕ) {d a}, (S.Bounded fun i => n i) →
    (IsOver P S p d a fun i => n i * log 2) → ∀ E : Elements S fun i => G.pairingAt (d i),
    ∀ x ∈ E.group fun i => sparse (n i) (R i) (a i),
      E.inducedElementHom (fun i (z : Ball (n i) × Ball (width * n i)) => ((z.1.val + R i * z.2.val : ℕ) : ZMod (p i))) x = 0

def Ideals.Collapse (𝔞 : Ideals G P) (δ : Λ) : Prop :=
  ∃ C : ℝ, ∀ m : ℕ, ∃ R : ℕ → ℕ, (∀ᶠ k : ℕ in atTop, log (log (R k)) ≤ C * k) ∧ ∃ u₀ : ℕ → ℝ, ∀ u ≥ u₀,
    ∀ j < m, m ≤ 2 * j → ∀ E : Elements Lattice.levels fun k => G.pairingAt (exp (u k + (j + 1) * k * log 2) • δ),
    ∀ x ∈ E.group fun k => 𝔞.ideal (m * k) (u k) (j * k * log 2), E.pair x 0 ∈ E.group fun k => 𝔞.sparse (m * k) (R k) (u k)

end FontaineMazurTheory.Local.Infinity.Poles
