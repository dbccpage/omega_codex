import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.SolutionBounds
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.LevelMeans

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Main.Choices
open Filter Topology Products Products.Lat
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent GaussianFoundations.Integers Powers Closed
open Grand.Limit (IsConvex majorant)
open FormsAsCovers.Tests.Mods (row)
open Fibres (polars)
open MeasureTheory (integral)
variable {G : Given} (C : Choices G) [C.HasGrids] (a : Fin 2 → signs)

omit [C.HasGrids] in
variable {C} in
theorem _root_.FormsAsCovers.Summit.Prime.Weight.pos_graph (w : Prime.Weight C.Λ) (D : LieCover C.Λ) {y : ℝ} (slab : ∀ z ∈ tsupport w.ψ, |GaussianFoundations.Flow.pos _ z| ≤ y) (v) :
    |GaussianFoundations.Flow.pos _ (D.q (w.graph v))| ≤ y := (congrArg abs (D.onto.3 _)).trans_le (slab _ (w.graph_mem (isClosed_tsupport _) (subset_tsupport _) v))

theorem _root_.FormsAsCovers.Summit.Strong.cutoff_le {ρ τ c x y ε b : ℝ} (h : |ρ| ≤ 1 ∧ |ρ - 1| ≤ τ) (near : |c * x - y| ≤ ε) (le : |y| ≤ b) : |c * (ρ * x) - y| ≤ ε + τ * b := by
  have := (abs_nonneg _).trans h.2
  grw [show c * (ρ * x) - y = ρ * (c * x - y) + (ρ - 1) * y by ring, abs_add_le, abs_mul, abs_mul, h.1, h.2, near, le, one_mul]

theorem continuous_density (k j H χ) : Continuous (C.density a k j H χ) := ((C.isRule a k j).mem H χ).1

set_option maxHeartbeats 1600000 in
theorem exists_means (k : Option (Fin 2)) (A : C.FilterPositions) {t : ℚ≥0} (t0 : 0 < t) (t1 : t ≤ 1) {K : ℝ} (K0 : 0 ≤ K) : ∃ D ≥ (0 : ℝ), ∀ Q : Fin 2 → C.T.P → ℝ,
    (∀ i, k.getD i = i → ∃ U, Fibres.Polytope.Exceeds C.total (C.fast + ∑ j, ![C.slow] j) majorant U (Q i)) →
    ∀ {𝓛} (_ : Fibres.Flight C.dim C.N G.φ C.recurrence (FilterPositions.towerLevels C (k.getD 0)) (C.factorParameters a k) (|A.y₁| + 1) 𝓛),
    ∀ᶠ H in polars C.Top, ∀ (F : C.Frame Q H) {W : Stage F.frame} (S : Products.Generic.Site W) {e o p : Point}, (∀ i, e i ≤ K * p i) → (∀ i, o i ≤ K * p i) →
    (∀ i, k.getD i = i → t ≤ p (![.two, .one] i)) → ∀ κ > 0, ∀ μ, ∀ m > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ θ > (0 : ℝ), ∀ᶠ n in F.frame.𝒰, ∀ ⦃E⦄ ⦃s : ℝ⦄ ⦃c g : Deg H⦄ ⦃x : ℚ≥0⦄, Transport.IsThick E →
      Rough.IsTame (F.frame.deg 1 n) κ (μ * W.unit n) E → (∀ j ≤ C.dim, ∀ᶠ i in atTop, row E (F.frame.deg ((S.add (o + j • p)).far i) n) ≤ s * m * S.unit n i) →
      IsConvex g.1 → IsConvex (θ • F.frame.deg 1 n - g).1 → c + F.frame.deg (Dir.slow.by x) n = F.frame.deg (S.g + e) n + g →
      ∀ {L Ω : Lin} [World L] [GaussianFoundations.Sheaves L] [Places L] [Tensor Ω] [Complete Ω] [Products Ω] {R} {𝕜 : SubField Ω} [Grand.Volume.Exact 𝕜] [Prime.Wild 𝕜] {σ}
        (hosts : Prime.ContainsCurveConstants (L := C.L) (L' := L) R 𝕜 σ) (w : Prime.Weight C.Λ) {rows shared count apart} {I : Type} [Countable I] {𝒰 : Ultrafilter I}
        (cell : ((hosts.banded w.zone).ground (rows := rows) (shared := shared) count apart).Cell 𝒰)
        {j} {ρ : C(w.zone.Space, ℝ)} {τ : ℝ}, (C.tower.towerLevels.C j).Carries w.ψ → (∀ z ∈ tsupport w.ψ, |GaussianFoundations.Flow.pos _ z| ≤ |A.y₁| + 1) →
        (∀ v, |ρ v| ≤ 1 ∧ |ρ v - 1| ≤ τ) → ∀ᶠ depth in hyperfilter ℕ, ∀ᶠ i in atTop,
        |F.area S n * F.N n ^ (C.factorParameters a k).lines.length *
            integral ((hosts.banded w.zone).length (cell.slow depth)) (fun v => ρ v * C.density a k i H (Rough.shift c E.obj.chi) ((C.tower.towerLevels.C i).q (w.graph v))) -
          w.mean hosts (F.solution a (S.add e) k j n E ∘ (C.tower.towerLevels.C j).q) cell.slow| ≤
            m * (w.gapAt hosts C.tower.towerLevels.C (D * s + 1) j cell.slow + 3 * ε + τ * (D * s + 1)) := by
  obtain ⟨D, D0, bound⟩ := C.exists_solutions_le a k (|A.y₁| + 1) t0 t1 K0
  refine ⟨D, D0, fun Q exceeds 𝓛 Φ => ?_⟩
  filter_upwards [bound Q exceeds, C.eventually_corner a k (|A.y₁| + 1) exceeds, eventually_label k Φ] with H bound corner label F W S e o p de near large κ κ0 μ m m0 ε ε0
  obtain ⟨θ, θ0, corner⟩ := corner F (S.add e) κ κ0 μ _ (mul_pos m0 ε0)
  refine ⟨θ, θ0, ?_⟩
  filter_upwards [bound F S de near large κ κ0 μ m m0, corner] with n bound corner
  intro E s c g x thick tame sizes cv tiny eq L Ω _ _ _ _ _ _ R 𝕜 _ _ σ hosts w rows shared count apart I _ 𝒰 cell j ρ τ on slab cutoff
  have inside (i v) : |GaussianFoundations.Flow.pos _ ((C.tower.towerLevels.C i).q (w.graph v))| ≤ |A.y₁| + 1 := w.pos_graph _ slab v
  have cont (i) : Continuous (F.solution a (S.add e) k i n E) := (F.holds a (S.add e) k i n E).1
  filter_upwards [w.eventually_mean hosts C.tower.nested cell (g := fun i z => F.solution a (S.add e) k i n E z / m) (D := D * s + 1) (cont · |>.div_const m)
    (fun i v => by rw [abs_div, abs_of_pos m0, div_le_iff₀ m0]; exact (bound thick tame sizes i _ (inside i v)).trans_eq (by ring)) (fun i j ψ x y pos total le => by
      have l (i) (x : (C.tower.towerLevels.C i).Carries ψ) := label (j := i) (ψ := ⟨ψ, ⟨j, y⟩, pos, total, fun z o => slab z (subset_tsupport _ (le z o))⟩) x F (S.add e) thick
      simp only [← mul_div_assoc, MeasureTheory.integral_div]; exact congrArg (· / m) ((l i x).symm.trans (l j y))) on ε0] with depth near
  filter_upwards [near] with i near
  have c₁ := (C.continuous_density a k i H (Rough.shift c E.obj.chi)).comp ((C.tower.towerLevels.C i).q.2.comp w.graph.2)
  have c₂ := (cont i).comp ((C.tower.towerLevels.C i).q.2.comp w.graph.2)
  have close := MeasureTheory.norm_integral_le_of_norm_le_const (μ := (hosts.banded w.zone).length (cell.slow depth))
    (.of_forall fun v => (Real.norm_eq_abs _).trans_le 
      (Strong.cutoff_le (cutoff v) (corner thick tame cv tiny eq i _ (inside i v)) (bound thick tame sizes i _ (inside i v))))
  erw [MeasureTheory.integral_sub (Prime.integrable ((ρ.continuous.mul c₁).const_mul _)) (Prime.integrable c₂), MeasureTheory.integral_const_mul, MeasureTheory.probReal_univ, mul_one] at close
  have top (v) := bound thick tame sizes j _ (inside j v)
  have scale : w.mean hosts ((fun z => F.solution a (S.add e) k j n E z / m) ∘ (C.tower.towerLevels.C j).q) cell.slow =
      w.mean hosts (F.solution a (S.add e) k j n E ∘ (C.tower.towerLevels.C j).q) cell.slow / m :=
    ((((hosts.banded w.zone).tendsto_mean top cell.slow).div_const m).congr fun _ => (MeasureTheory.integral_div ..).symm).limUnder_eq
  rw [MeasureTheory.integral_div, scale, ← sub_div, abs_div, abs_of_pos m0, div_le_iff₀ m0] at near
  exact (abs_sub_le ..).trans ((add_le_add close near).trans_eq (by ring))

end FormsAsCovers.Summit.Main.Choices
