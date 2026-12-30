import Gln.Reciprocity.FontaineMazur.Zeros.FarGround.Defs

noncomputable section

open MeasureTheory

namespace FontaineMazurTheory.Zeros

open Cover

variable {K : Type} [Group K] [SheetGroup K] {ι : Type} [DecidableEq ι]

structure Bounded (Q : Form K) (A B : ℝ) (D : Pt K → ℝ) : Prop extends IsTestDivisor D where
  pairing_le : ∀ x, Q D x ≤ A * x.freq + B
  exists_null : ∃ a, Weil.IsSmooth a ∧ Weil.IsNull a ∧ (2 : ℝ) • D ≤ base a ∧ Weil.deg a ≤ A ∧ Weil.wt a ≤ B

structure Edges (Q : Form K) (β : ℝ) (E : ι → ι → Pt K → ℝ) : Prop where
  pos : 0 < β
  bounded : ∀ i j, Bounded Q β β (E i j)
  symm : ∀ i j, E j i = reflect (E i j)
  loop : ∀ j, E j j = 0

structure Euler (Q : Form K) (E : ι → ι → Pt K → ℝ) where
  rank : Finset ι → (ι → ℝ) → ℝ
  degree : Finset ι → (ι → ℝ) → (ι → Pt K → ℝ) → ℝ
  rank_empty : ∀ e, rank ∅ e = 1
  rank_congr : ∀ {s e e'}, (∀ j ∈ s, e j = e' j) → rank s e = rank s e'
  degree_congr : ∀ {s e e' D D'}, (∀ j ∈ s, e j = e' j ∧ D j = D' j) → degree s e D = degree s e' D'
  degree_zero : ∀ s e, degree s e 0 = 0
  rank_eq : ∀ {s j}, j ∈ s → ∀ e,
    rank s e = degree (s.erase j) e (E j) + e j * rank (s.erase j) fun l => e l - deg (E j l)
  continuous : ∀ s e j {D : ι → Pt K → ℝ}, (∀ l, IsTest (D l)) →
    Continuous fun x => degree s e fun l => D l + left x (E j l)
  degree_sub : ∀ {s j}, j ∈ s → ∀ e {D : ι → Pt K → ℝ} {Ψ}, (∀ l, IsTest (D l)) → IsTest Ψ →
    degree s e D - degree s e (D + Pi.single j Ψ) = ∫ x, Ψ x *
      (degree (s.erase j) e (fun l => D l + left x (E j l)) +
        (e j * x.freq - Q (D j) x - Q Ψ x / 2) * rank (s.erase j) fun l => e l - deg (D l) - deg (E j l))
  le_degree : ∀ s e A B, ∀ ε > 0, ∃ η > 0, ∀ D : ι → Pt K → ℝ, (∀ j, Bounded Q A B (D j) ∧ NearlyNull Q η (D j)) →
    -((∑ j ∈ s, wt (D j)) * rank s fun l => e l - deg (D l)) - ε ≤ degree s e D

end FontaineMazurTheory.Zeros
