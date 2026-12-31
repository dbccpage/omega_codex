import Gln.Motives.AbelianVarieties.Shtukas.Theta.AbelianFamily

noncomputable section
namespace ShtukaTheory.Theta
open MeasureTheory Filter Polynomial

structure Germs (A : Type) where
  D : ℕ
  f : Fin D → A → PowerSeries Qbar
  field : ∃ K : IntermediateField ℚ Qbar, FiniteDimensional ℚ K ∧ ∀ i a m, (f i a).coeff m ∈ K
  b : AlgebraicPrime → ℝ
  nonneg (v) : 0 ≤ b v
  simple : AlgebraicPrime.Simple b
  bound : ∃ M : AlgebraicPrime → ℝ, AlgebraicPrime.Simple M ∧ ∀ (v : AlgebraicPrime) i a (m : ℕ), v.abs ((f i a).coeff m) ≤ Real.exp (M v + m * b v)

namespace Germs
variable {A : Type} [Fintype A] (G : Germs A)

def taylor {K : Type} [Field K] (e : Qbar →+* K) (P : Fin G.D → K[X]) (a : A) : PowerSeries K :=
  ∑ i, (P i : PowerSeries K) * (G.f i a).map e

structure Regular (v : AlgebraicPrime) : Prop where
  prime : v.p.Prime
  b_eq : G.b v = 0
  zeros : ∃ (c : ℕ) (M : ℝ), ∀ (k : ℕ) (o : A → ℕ) (P : Fin G.D → Qbar[X]) (r : ℝ), 0 < r → G.D * k + c ≤ ∑ a, o a →
    (∀ i, (P i).natDegree ≤ k) → (∀ a, ∀ m < o a, v.abs ((G.taylor (.id _) P a).coeff m) ≤ r) →
    ∀ i j, v.abs ((P i).coeff j) ≤ M * r

def Transport (G' G : Germs A) (v : AlgebraicPrime) (π : A → A) (C δ : ℝ) : Prop :=
  ∃ (K : IntermediateField ℚ Qbar) (M : ℝ), FiniteDimensional ℚ K ∧ ∀ᶠ j : ℕ in atTop, ∃ u : A → PowerSeries Qbar,
    (∀ a, v.abs ((u a).coeff 0) = 1 ∧ ∀ m, (u a).coeff m ∈ K ∧ v.abs ((u a).coeff m) ≤ 1) ∧
    ∀ i', ∃ P : Fin G.D → Qbar[X], (∀ i, (P i).natDegree ≤ C * j ∧ ∀ m, (P i).coeff m ∈ K ∧ v.abs ((P i).coeff m) ≤ M) ∧
      ∀ a m, v.abs ((G.taylor (.id _) P (π a) - u a * G'.f i' a).coeff m) ≤ M * Real.exp (-(δ * j))

def Peaks (v : AlgebraicPrime) (dist : A → A → ℝ) (C c : ℝ) : Prop :=
  ∃ e : Qbar →+* ℂ, (∀ x, v.abs x = ‖e x‖) ∧ ∀ᶠ j : ℕ in atTop,
    ∃ (Θ : Matrix (Fin G.D) (Fin G.D) ℂ[X]) (centre : Fin G.D → A),
      (∀ z i, (Θ z i).natDegree ≤ C * j ∧ ∀ m, ‖(Θ z i).coeff m‖ ≤ Real.exp (c * j)) ∧
      (∃ m, Real.exp (-(c * j * G.D)) ≤ ‖Θ.det.coeff m‖) ∧
      ∀ z a (m : ℕ), ‖(G.taylor e (Θ z) a).coeff m‖ ≤ Real.exp (c * (j + m) - j * dist a (centre z) / c)

end Germs

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Tors (ℓ : ℕ) (ι : Type) (n : ℕ) := ι → ZMod (ℓ ^ n)

def torsDist (B : GL ι ℤ_[ℓ]) {n : ℕ} (a a' : Tors ℓ ι n) : ℝ :=
  ‖fun k => (((padicMatrixToZModPow n (B⁻¹).val).mulVec (a - a') k).valMinAbs : ℝ)‖

structure Family.Curves (X : Family ℓ ι) where
  Patch : Type
  In : Patch → X.Pt → Prop
  Int : Patch → X.Pt → AlgebraicPrime → Prop
  germs {π x} : In π x → ∀ n, Germs (Tors ℓ ι n)
  C : ℝ
  one_le : 1 ≤ C
  exists_in (x) : ∃ π, In π x
  exists_int {x v} : X.Good x v → ∃ π, Int π x v
  int_in {π x v} : Int π x v → In π x
  int_eventually {π x} : In π x → ∃ p₀, ∀ v : AlgebraicPrime, p₀ < v.p → Int π x v
  card_le {π x} (h : In π x) (n) : Fintype.card (Tors ℓ ι n) ≤ (germs h n).D
  le_card {π x} (h : In π x) (n) : (germs h n).D ≤ C * Fintype.card (Tors ℓ ι n)
  height : ∃ k : ℕ, ∀ {π x} (h : In π x) (n : ℕ), ∫ v, (germs h n).b v ≤ X.h x * (n + 2) ^ k
  regular {π x v} (h : In π x) (n) : Int π x v → (germs h n).Regular v
  transport {π x x' v e} (h : In π x) (n) : 0 < e → X.Cong v e x' x → Int π x v →
    ∃ (π' : Patch) (h' : In π' x'), Int π' x' v ∧ (germs h' n).D = (germs h n).D ∧
      (germs h' n).Transport (germs h n) v (padicMatrixToZModPow n (X.carry v x' x).val).mulVec C (e * Real.log v.p)
  peaks : ∃ c, Mild X.h c ∧ ∀ {π x} (h : In π x) (n) (v : AlgebraicPrime), v.p = 0 → c x v ≤ ℓ ^ n →
    1 ≤ c x v ∧ (germs h n).Peaks v (torsDist (X.betti x v)) C (c x v)
  near (x) : ∃ p₀, ∀ v : AlgebraicPrime, p₀ < v.p → ∃ x', X.h x' ≤ C ∧ X.Cong v C⁻¹ x' x

class Family.HasCurves (X : Family ℓ ι) : Prop where
  out : Nonempty X.Curves

end ShtukaTheory.Theta
