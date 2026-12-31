import Gln.GaussianModel.RankTwo.Leaf.Columns.Slopes

noncomputable section
namespace RankTwoForms.Leaf.Column.Setting
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Topology Finset Congruence Rows MeasureTheory
open Lattices hiding move Lat

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} {T : Setting K 𝓛} {A A' : G × Pt → K.Sub Unit}
  {L L' M : K.Mod Unit} {r n μ : ℝ} {t : ℚ} {f : G → ℝ} {U : Set Lattices.Lat}

theorem neighbour_lower (p : RayPrime) (g : G) : neighbour p (g * slide p.inv) = neighbour p g := by simpa using neighbour_mul_lower p g 1

variable (T)

def ind (U : Set Lattices.Lat) (g : G) : ℝ := U.indicator 1 (neighbour T.V.p g)

structure Mixed (U : Set Lattices.Lat) (μ : ℝ) : Prop where
  measurable : MeasurableSet U
  le : (mean T.𝒰 fun g => |avg (T.V.p ^ 2) (T.ind U) g - volume.real U|) ≤ μ

theorem tame_ind (m : MeasurableSet U) : Tame (T.ind U) := .neighbour T.V.p (measurable_one.indicator m) ((Bdd.const 1).indicator U)

theorem above_eq (U f) : T.above U f = mean T.𝒰 fun g => T.ind U g * f g := rfl

theorem above_add_compl (U f) : T.above U f + T.above Uᶜ f = mean T.𝒰 f := by
  simp only [Weight.restrict_apply, ← Weight.map_add, Set.preimage_compl, Set.indicator_self_add_compl_apply]

theorem mass_above (m : MeasurableSet U) : (T.above U).mass = volume.real U := by
  rw [← integral_indicator_one m, ← mean_neighbour T.le T.V.p _ (measurable_one.indicator m) ((Bdd.const 1).indicator U)]
  exact Weight.mass_restrict ..

theorem above_le (U) (p : ∀ g, 0 ≤ f g) (b : Bdd f := by fun_prop) : T.above U f ≤ mean T.𝒰 f := by
  linarith [T.above_add_compl U f, (T.above Uᶜ).nonneg p]

theorem above_abs_le (U) (f : G → ℝ) (b : Tame f := by fun_prop) : (T.above U fun g => |f g|) ≤ mean T.𝒰 fun g => |f g| :=
  T.above_le U (fun _ => abs_nonneg _) b.abs.2

theorem above_avg (m : MeasurableSet U) (f : G → ℝ) (a : Tame f := by fun_prop) : (T.above U fun g => avg T.V.p f g) = T.above U f := by
  simp only [above_eq, mean_mul_avg a (T.tame_ind m), avg_invariant (k := T.V.p) (h := T.ind U) fun g => by simp only [ind, neighbour_lower]]

variable {T}

theorem System.green_zero (h : T.System A r n) (l : T.Level t 1) {k} (M L : Fin k → K.Mod Unit) {N} (w : N ≋ ball 0)
    (w' : ∀ i, M i ≋ ball 0 ∧ L i ≋ ball 0) (φ ψ : G → ℝ) (a : Tame φ) (b : Tame ψ)
    (le : ∀ g, ∃ i, (neighbour T.V.p g ∈ U → φ g ≤ avg T.V.p (T.rise t A (L i) (M i)) g - T.Δ t 1 (tubeExp (T.S.point t) A (M i) N) g) ∧
      (neighbour T.V.p g ∉ U → ψ g ≤ avg T.V.p (T.rise t A (L i) (M i)) g - T.Δ t 1 (tubeExp (T.S.point t) A (M i) N) g)) :
    T.above U φ + T.above Uᶜ ψ ≤ r * n := by
  simp only [Weight.restrict_apply, ← Weight.map_add]
  refine (h.green l M L _ w (w' · |>.1) (fun i => .zero (w' i).2) ((a.2.indicator _).add (b.2.indicator _)) fun g => (le g).imp fun i k => ?_).trans (by simp)
  by_cases c : neighbour T.V.p g ∈ U <;> simpa [c] using k

theorem System.green_two (h : T.System A r n) (l : T.Level t 1) (m : MeasurableSet U) (w : M ≋ ball 0) (v : L ≋ ball 0) (v' : L' ≋ ball 0) :
    T.above U (tubeExp (T.S.point t) A L M) - T.above U (tubeExp (T.S.point T.ρ) A L M) +
      (T.above Uᶜ (tubeExp (T.S.point t) A L' M) - T.above Uᶜ (tubeExp (T.S.point T.ρ) A L' M)) ≤ r * n * (T.ρ - t) := by
  have a := h.tame_rise t L M
  have b := h.tame_rise t L' M
  have := h.green_zero (U := U) l (fun _ => M) ![L, L'] w (Fin.forall_fin_two.2 ⟨⟨w, v⟩, w, v'⟩) _ _ (a.avg T.V.p) (b.avg T.V.p)
    fun g => by simp [Fin.exists_fin_two]; tauto
  rw [T.above_avg m _ a, T.above_avg m.compl _ b] at this
  unfold rise at this
  simpa only [Weight.div_const, Weight.map_sub, ← add_div, div_le_iff₀ (sub_pos.2 l.lt)] using this

end RankTwoForms.Leaf.Column.Setting
