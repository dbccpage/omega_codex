import Gln.GaussianModel.Foundations.Motives.Readings.RegisterFlags
import Gln.GaussianModel.Foundations.Motives.Averages.Marks

namespace GaussianFoundations.Motives.Readings
open Set GaussianFoundations.Flag
open Integers (PrimePlace placesOver)
variable {L : Lin} [World L] [Sheaves L] [Places L] [Averages L] {ℓ : ℕ} {I : Type} (R : Readings L ℓ I) {D : PrimeDivisors L Nat.Primes}
  {l : Nat.Primes →₀ ℝ} {s : ℝ} {m m' : PrimePlace L → L.SubspaceFlag} {y y' z w : L.SubspaceFlag}

theorem from_average {S} (h : Avg D l s m) (o : ∀ ω, R.From S (m ω)) : R.From S (average D l s m) := fun t A le big σ τ U b => by
  have k ω := (in_kept (y := m ω)).1 fun t => o ω t A le big σ τ U b
  exact in_kept.2 ⟨by simp only [← average_aut h, (k _).1], average_aut h τ ▸ on_average (h.map (τ • ·)) fun ω => (k ω).2⟩ t

variable [Infinite I] {S T : Finset I} (d : Disjoint (S : Set I) T)
include d

theorem average_add (h : Avg D l s m) (k : IsMarks D m') (o : ∀ ω, R.From S (m ω)) (o' : ∀ ω, R.From T (m' ω)) :
    average D l s (fun ω => m ω + m' ω) = average D l s m + average D l s m' := by
  obtain ⟨τ, U, a, b⟩ := R.exists_apart d
  refine smul_left_cancel τ ?_
  rw [Aut.smul_add, ← average_aut h, ← average_aut (h.of_marks k), ← average_aut (h.of_marks (h.marks.map₂ k (· + ·)))]
  simp only [Aut.smul_add]
  exact average_add_apart (h.map (τ • ·)) (k.map (τ • ·)) (fun ω t => a (o ω t)) fun ω t => b (o' ω t)

theorem rampDist_add (v r) (o : R.From S y) (o' : R.From S z) (k : R.From T w) : rampDist v r (y + w) (z + w) = rampDist v r y z := by
  obtain ⟨τ, U, a, b⟩ := R.exists_apart d
  simpa only [← Aut.smul_add, rampDist_aut] using
    rampDist_add_apart v r (y := τ • y) (z := τ • z) (w := τ • w) (fun t => a (o t)) (fun t => a (o' t)) fun t => b (k t)

theorem midRampPairing_add_right (v r) (o : R.From S y) (o' : R.From S y') (u : R.From S z) (k : R.From T w) :
    midRampPairing v r y y' (z + w) = midRampPairing v r y y' z + (y.mean + y'.mean) / 2 * w.mean := by
  obtain ⟨τ, U, a, b⟩ := R.exists_apart d
  simpa only [← Aut.smul_add, midRampPairing_aut, mean_aut] using midRampPairing_add_disjoint_right v r (y := τ • y) (y' := τ • y') (z := τ • z) (w := τ • w)
    (fun t => a (o t)) (fun t => a (o' t)) (fun t => a (u t)) fun t => b (k t)

omit d in
theorem midRampPairing_add_left (D : PrimeDivisors L Nat.Primes) (p) : ∀ᵐ v ∂placesOver D p, ∀ {S T : Finset I} {y y' z w w' : L.SubspaceFlag} (r), Disjoint (S : Set I) T →
    R.From S y → R.From S y' → R.From S z → R.From T w → R.From T w' →
      midRampPairing v r (y + w) (y' + w') z = midRampPairing v r y y' z + (w.mean + w'.mean) / 2 * z.mean :=
  (midRampPairing_add_disjoint_left D p).mono fun v h S T y y' z w w' r d o o' u k k' => by
    obtain ⟨τ, U, a, b⟩ := R.exists_apart d
    simpa only [← Aut.smul_add, midRampPairing_aut, mean_aut] using h r U (τ • y) (τ • y') (τ • z) (τ • w) (τ • w')
      (fun t => a (o t)) (fun t => a (o' t)) (fun t => a (u t)) (fun t => b (k t)) fun t => b (k' t)

end GaussianFoundations.Motives.Readings
