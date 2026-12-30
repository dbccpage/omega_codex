import Gln.Reciprocity.FontaineMazur.Local.Transport.Generic
import Gln.PadicHodgeTheory.DeRham.Global.LeastDensity

noncomputable section

open MeasureTheory Set Real Filter FontaineMazurTheory FontaineMazurTheory.Local

namespace GlobalDeRham

theorem exists_situation {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {T : Sites K Λ} {q : ℕ} (hq : q.Prime)
    {Q : Situation T q → Prop} (generic : ∀ᶠ s in T.generic q, Q s) {ι : ℕ → Type} [∀ k, Countable (ι k)]
    (A : ∀ k, ι k → Set T.Place) (meas : ∀ k i, MeasurableSet (A k i))
    (big : ∀ᶠ k in atTop, volume {v | T.prime v = q ∧ ∀ i, v ∉ A k i} ≤ volume {v | T.prime v = q} / 2)
    (P : ∀ k, ι k → Set T.Place → ℝ → Prop)
    (hP : ∀ᶠ k in atTop, ∀ i 𝒱, T.IsBand q 𝒱 → 𝒱 ⊆ A k i → ∀ᶠ u in atTop, P k i 𝒱 u)
    (θ : ℕ → ℝ) (range : ∀ k : ℕ, exp (-1 - √k) ≤ θ k ∧ θ k ≤ exp (-1)) :
    ∃ s : Situation T q, Q s ∧ (∀ k, s.δ k = exp (s.u k) * θ k) ∧ ∀ᶠ k in atTop, ∃ i, P k i (s.band k) (s.u k) := by
  have hd : ∃ d : TransportConstraints T q, ∀ s : Situation T q, s.Meets d → Q s := generic
  obtain ⟨d, hd⟩ := hd
  have all : T.IsBand q {v | T.prime v = q} := T.isBand_over hq
  obtain ⟨B, u, h1, h2, h3, h4, h5⟩ := exists_choice (μ := (volume : Measure T.Place)) (S := {v | T.prime v = q})
    all.measurableSet all.ne_zero all.ne_top d.measurable_part A meas big (Band := fun B => T.IsBand q B)
    (fun B m sub ne => ⟨hq, m, sub, ne⟩) P hP d.start d.excess d.nonneg d.sum_le
  let s : Situation T q := ⟨hyperfilter ℕ, hyperfilter_le, u, fun k => exp (u k) * θ k,
    fun k => (depth_range (u k) (θ k) k (range k)).1, fun k => (depth_range (u k) (θ k) k (range k)).2, B, h1⟩
  refine ⟨s, hd s ⟨h2, h3, ?_⟩, fun _ => rfl, h4⟩
  exact s.small_iff.2 fun ε pos => (h5 ε pos).filter_mono hyperfilter_le

end GlobalDeRham
