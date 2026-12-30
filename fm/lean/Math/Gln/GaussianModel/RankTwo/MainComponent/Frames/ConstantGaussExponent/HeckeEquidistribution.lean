import Gln.GaussianModel.RankTwo.Points.Rows.RandomRowLaw
import Gln.GaussianModel.RankTwo.Lattices.NeighbourEquidistribution
import Gln.GaussianModel.RankTwo.Foundations.Weights.Inequalities

noncomputable section
namespace RankTwoForms.Component.Steady
open GaussianFoundations Maass Lattices Planes Filter Topology MeasureTheory Points Points.Rows Finset

variable {ψ : Lattices.Lat → ℝ} {C c : ℝ}

theorem tendsto_of_sq {P : Type*} {w : Weight P} {f : P → ℝ} (h : (w fun z => (f z - c) ^ 2) = 0) (b : Bdd f) : Tendsto f w.ae (𝓝 c) :=
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p =>
    ((w.eq_zero_iff (fun _ => sq_nonneg _)).1 h _ (pow_pos p 2)).mono fun _ l => abs_le_of_sq_le_sq l p.le

def rowMean (p : RayPrime) (ψ : Lattices.Lat → ℝ) (Λ : Lattices.Lat) : ℝ := slopes p fun y => ψ (farLine p (rowBasis Λ y))

theorem rowMean_eq (p : RayPrime) (ψ) : rowMean p ψ = fun Λ => (∑ b, ψ (neighbourLattice₂ p Λ (some b))) / (p : ℕ) := funext fun Λ => by
  simp only [rowMean, farLine_rowBasis]; exact slopes_mod p fun b => ψ (neighbourLattice₂ p Λ (some b))

section
variable (m : Measurable ψ) (b : ∀ Λ, |ψ Λ| ≤ C)
include m b

theorem integral_rowMean (p : RayPrime) :
    ∫ Λ, (rowMean p ψ Λ - ∫ x, ψ x) ^ 2 ≤ 2 * (2 * C / ((p : ℕ) + 1)) ^ 2 + 2 * (4 * (p : ℕ) ^ (-1 / 20 : ℝ) * ∫ x, ψ x ^ 2) := by
  have l : MemLp ψ 2 := .of_bound m.aestronglyMeasurable C (.of_forall b)
  have i : Integrable fun Λ => (hecke p ψ Λ / ((p : ℕ) + 1) - ∫ x, ψ x) ^ 2 := (((memLp_hecke p l).mul_const _).sub (memLp_const _)).integrable_sq
  have near (Λ) : (rowMean p ψ Λ - hecke p ψ Λ / ((p : ℕ) + 1)) ^ 2 ≤ (2 * C / ((p : ℕ) + 1)) ^ 2 := by
    have := p.2.pos
    have e : rowMean p ψ Λ - hecke p ψ Λ / ((p : ℕ) + 1) = (rowMean p ψ Λ - ψ (neighbourLattice₂ p Λ none)) / ((p : ℕ) + 1) := by
      rw [rowMean_eq, hecke, Fintype.sum_option]; field_simp; ring
    have k : |rowMean p ψ Λ| ≤ C := Weight.abs_le_const _ fun _ => b _
    rw [e, div_pow, div_pow, ← sq_abs]; gcongr; linarith [abs_sub (rowMean p ψ Λ) (ψ (neighbourLattice₂ p Λ none)), b (neighbourLattice₂ p Λ none)]
  grw [← hecke_sq p l]
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((integrable_const (2 * (2 * C / ((p : ℕ) + 1)) ^ 2)).add (i.const_mul 2))
    (.of_forall fun Λ => ?_)).trans (by rw [integral_add' (integrable_const _) (i.const_mul 2)]; simp [integral_const_mul])
  dsimp; nlinarith [near Λ, sq_nonneg (rowMean p ψ Λ + (∫ x, ψ x) - 2 * (hecke p ψ Λ / ((p : ℕ) + 1)))]

end

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (F : Far W)

abbrev line (l : F.I → Lattices.Lat) (y : F.I → ℕ) (i : F.I) : Lattices.Lat := farLine (F.p i) (rowBasis (l i) (y i))

theorem tendsto_rowMean (m : Measurable ψ) (b : ∀ Λ, |ψ Λ| ≤ C) :
    Tendsto (fun l => F.slope fun y => ultrafilterLimitMean F.𝒰 fun i => ψ (line F l y i)) F.lattice.ae (𝓝 (∫ x, ψ x)) := by
  have d (l y) : |ultrafilterLimitMean F.𝒰 fun i => ψ (line F l y i)| ≤ C := Weight.abs_le_const _ fun _ => b _
  have e : Bdd fun l => F.slope fun y => ultrafilterLimitMean F.𝒰 fun i => ψ (line F l y i) := ⟨C, fun l => Weight.abs_le_const _ (d l)⟩
  have t (l : F.I → Lattices.Lat) := Weight.tendsto_ultralimit₃ (𝒰 := F.𝒰) (fun i => slopes (F.p i)) (f := fun i y => ψ (farLine (F.p i) (rowBasis (l i) y)))
    (fun _ => tendsto_ultrafilterLimitMean_of_le (.of_forall fun _ => b _)) ⟨C, d l⟩
  have p := (tendsto_natCast_atTop_atTop (R := ℝ)).comp F.tendsto
  refine tendsto_of_sq (tendsto_nhds_unique (Weight.tendsto_loeb (f := fun i Λ => (rowMean (F.p i) ψ Λ - ∫ x, ψ x) ^ 2)
    (.of_forall fun i => Measurable.aestronglyMeasurable (by rw [rowMean_eq]; fun_prop)) (fun l => ((t l).sub_const _).pow 2) (by fun_prop)) ?_) e
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun _ => integral_rowMean m b _) ?_
  simpa [neg_div] using ((((tendsto_atTop_add_const_right _ 1 p).const_div_atTop (2 * C)).pow 2).const_mul 2).add
    (((((tendsto_rpow_neg_atTop (y := 1 / 20) (by simp)).comp p).const_mul 4).mul_const (∫ x, ψ x ^ 2)).const_mul 2)

def Uniform (Φ : (F.I → G) → ℝ) : Prop := ∀ ε > 0, ∃ δ > 0, ∀ v g : F.I → G, (∀ᶠ i in F.𝒰, move (v i) ≤ δ) → |Φ (v * g) - Φ g| ≤ ε

variable {F} {Φ : (F.I → G) → ℝ} (u : Uniform F Φ)
include u

theorem Uniform.near (g : G) {ε} (p : 0 < ε) : ∃ U ∈ 𝓝 g, ∀ h : F.I → G, (∀ᶠ i in F.𝒰, h i ∈ U) → |Φ h - Φ fun _ => g| ≤ ε := by
  obtain ⟨δ, q, k⟩ := u ε p
  refine ⟨_, ((continuous_move.comp (continuous_id.mul_const g⁻¹)).tendsto g).eventually (ge_mem_nhds (a := δ) (by simpa)), fun h m => ?_⟩
  simpa [Pi.mul_def] using k (fun i => h i * g⁻¹) (fun _ => g) m

theorem Uniform.continuous : Continuous fun g => Φ fun _ => g := continuous_iff_continuousAt.2 fun g =>
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun _ p => let ⟨_, m, k⟩ := u.near g p; mem_of_superset m fun _ h => k _ (.of_forall fun _ => h)

theorem Uniform.eq_ultrafilterLimitMean {g : F.I → G} (h : ∀ᶠ i in F.𝒰, size (g i) ≤ C) : (ultrafilterLimitMean F.𝒰 fun i => Φ fun _ => g i) = Φ g := by
  obtain ⟨a, -, t⟩ := (isCompact_size_le C).ultrafilter_le_nhds' (F.𝒰.map g) h
  exact (ultrafilterLimitMean_eq ((u.continuous.tendsto a).comp t)).trans (eq_of_forall_dist_le fun _ p => let ⟨_, m, k⟩ := u.near a p; k g (t m)).symm

theorem Uniform.exists_tendsto (b : ∀ g, |Φ g| ≤ C) : ∃ c, Tendsto (fun l => F.slope fun y => Φ fun i => basis (line F l y i)) F.lattice.ae (𝓝 c) := by
  have t := tendsto_rowMean F (u.continuous.measurable.comp measurable_basis) fun _ => b _
  refine ⟨_, t.congr_dist <| tendsto_order.2 ⟨fun _ h => .of_forall fun _ => h.trans_le dist_nonneg, fun ε p => ?_⟩⟩
  let χ (n : ℕ) (Λ : Lattices.Lat) : ℝ := if size (basis Λ) ≤ n then 0 else C + C
  have m (n) : Measurable (χ n) := .ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)
  have d (n Λ) : |χ n Λ| ≤ |C + C| := by unfold χ; split <;> simp
  have z : Tendsto (fun n => ∫ Λ, χ n Λ) atTop (𝓝 (∫ _ : Lattices.Lat, (0 : ℝ))) :=
    tendsto_integral_of_dominated_convergence _ (fun n => (m n).aestronglyMeasurable) (integrable_const _) (fun n => .of_forall (d n)) <| .of_forall fun Λ =>
      tendsto_const_nhds.congr' ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (size (basis Λ))).mono fun n h => by simp [χ, h])
  obtain ⟨n, small⟩ := (z.eventually_lt_const (u := ε) (by simpa)).exists
  refine ((tendsto_rowMean F (m n) (d n)).eventually_lt_const small).mono fun l => lt_of_le_of_lt ?_
  have a (y) : |ultrafilterLimitMean F.𝒰 fun i => Φ fun _ => basis (line F l y i)| ≤ C := Weight.abs_le_const _ fun _ => b _
  refine (F.slope.abs_sub_le ⟨C, a⟩ ⟨C, fun _ => b _⟩).trans <|
    F.slope.mono (fun y => ?_) (Bdd.abs (.sub ⟨C, a⟩ ⟨C, fun _ => b _⟩)) ⟨_, fun _ => Weight.abs_le_const _ fun _ => d ..⟩
  rcases F.𝒰.em fun i => size (basis (line F l y i)) ≤ n with h | h
  · simp [u.eq_ultrafilterLimitMean h, ultrafilterLimitMean_congr (f := fun i => χ n (line F l y i)) (g := fun _ => 0) (h.mono fun _ h => by simp [χ, h])]
  · rw [ultrafilterLimitMean_congr (f := fun i => χ n (line F l y i)) (g := fun _ => C + C) (h.mono fun _ h => by simp [χ, h]), Weight.const]
    simpa using (abs_sub _ _).trans (add_le_add (a y) (b _))

end RankTwoForms.Component.Steady
