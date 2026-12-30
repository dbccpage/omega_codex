import Gln.GaussianModel.RankTwo.Congruence.Rows.MarkedPoints.SlopeClasses
import Gln.GaussianModel.RankTwo.Lattices.NeighbourEquidistribution

noncomputable section
namespace RankTwoForms.Congruence.Rows
open Lattices Filter Topology MeasureTheory Finset

variable {p : RayPrime} {ε C : ℝ} {𝒰 : Ultrafilter ℝ} {φ : Lat → ℝ}

theorem eventually_lattice (e : 0 < ε) : ∀ᶠ R in atTop, ∀ (φ : Lat → ℝ) C, Measurable φ → (∀ Λ, |φ Λ| ≤ C) → |∫ g, φ g ∂marked R - ∫ Λ, φ Λ| ≤ ε * C := by
  filter_upwards [random_marked e] with R h φ C m b
  obtain rfl | p := ((abs_nonneg _).trans (b (1 : G))).eq_or_lt
  · simp [abs_nonpos_iff.1 (b _)]
  have := h.near (m.div_const C)
    fun x => by grw [abs_div, b, abs_of_pos p, div_self p.ne']
  rwa [integral_div, integral_div, ← sub_div, abs_div, abs_of_pos p, div_le_iff₀ p] at this

theorem abs_hecke_le (b : ∀ Λ, |φ Λ| ≤ C) (p Λ) : |hecke p φ Λ / (p + 1)| ≤ C := by simpa [hecke] using abs_sum_div_le (fun i => b (neighbourLattice₂ p Λ i)) univ

theorem eventually_near_hecke (p : RayPrime) (e : 0 < ε) : ∀ᶠ R in atTop, ∃ β, Small R ε β ∧ ∀ (φ : Lat → ℝ) C, (∀ Λ, |φ Λ| ≤ C) → ∀ g : G,
    |lineMean R (fun h => φ (neighbour p h)) g - hecke p φ g / (p + 1)| ≤ C * β g := by
  obtain ⟨s, a⟩ := exists_altitude (η := ε / 4) (by positivity)
  filter_upwards [eventually_lineMean p s (half_pos e), eventually_ge_atTop 1] with R h r
  refine ⟨_, (((a R r).const_mul two_pos.le).add (.const R (half_pos e).le)).mono (by linarith), fun φ C b g => ?_⟩
  have z := mul_nonneg ((abs_nonneg _).trans (b g)) e.le
  split_ifs with l
  · linarith [h g l φ C b]
  · grw [abs_sub, abs_hecke_le b, abs_lineMean_le fun _ => b _]; linarith

theorem eventually_edge (p : RayPrime) (e : 0 < ε) : ∀ᶠ R in atTop, ∀ (F : Lat → Lat → ℝ) C, (Measurable fun z : Lat × Lat => F z.1 z.2) →
    (∀ Λ Λ', |F Λ Λ'| ≤ C) → |∫ g, F g (neighbour p g) ∂marked R - ∫ Λ, hecke p (F Λ) Λ / (p + 1)| ≤ ε * C := by
  filter_upwards [eventually_near_hecke p (half_pos e), eventually_lattice (half_pos e)] with R ⟨β, s, h⟩ l F C m b
  have a : Measurable fun g : G => F g (neighbour p g) := m.comp (measurable_mk.prodMk (measurable_neighbour p))
  have k : Measurable fun Λ => hecke p (F Λ) Λ / (p + 1) := (measurable_sum _ fun i _ => m.comp (measurable_id.prodMk (measurable_neighbour₃ p i))).div_const _
  have c Λ := abs_hecke_le (b Λ) p Λ
  have d : Bdd fun g : G => F g (neighbour p g) := ⟨C, fun _ => b ..⟩
  have t : Small R _ fun g => |lineMean R (fun g => F g (neighbour p g)) g - hecke p (F g) g / (p + 1)| :=
    (s.const_mul ((abs_nonneg _).trans (c (1 : G)))).of_le (by simp)
      (fun g => by rw [lineMean, sum_congr rfl fun h m => congrArg (F · _) (mem_line.1 m).2]; exact h _ C (b g) g)
      (((measurable_lineMean a).sub k).abs.comp measurable_mk)
  grw [← integral_lineMean a d, abs_sub_le, t.abs_integral_sub (integrable_marked _ _ (by fun_prop) ((bdd_lineMean d).comp _))
    (integrable_marked _ _ (k.comp measurable_mk) ⟨C, fun _ => c _⟩), l _ C k c]
  linarith

theorem eventually_neighbour (p : RayPrime) (e : 0 < ε) : ∀ᶠ R in atTop, ∀ (φ : Lat → ℝ) C, Measurable φ → (∀ Λ, |φ Λ| ≤ C) →
    |∫ g, φ (neighbour p g) ∂marked R - ∫ Λ, φ Λ| ≤ ε * C :=
  (eventually_edge p e).mono fun R h φ C m b => by
    simpa [integral_div, integral_hecke p (Bdd.integrable ⟨C, b⟩ m.aestronglyMeasurable), Nat.cast_add_one_ne_zero] using
      h (fun _ => φ) C (by fun_prop) fun _ => b

theorem mean_eq_of_near (u : (𝒰 : Filter ℝ) ≤ atTop) {f : G → ℝ} {a : ℝ} (z : 0 < C) (h : ∀ ε > 0, ∀ᶠ R in atTop, |∫ g, f g ∂marked R - a| ≤ ε * C)
    (m : Measurable f := by fun_prop) (b : Bdd f := by fun_prop) : mean 𝒰 f = a :=
  tendsto_nhds_unique (tendsto_mean u f) <| .mono_left
    (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun _ e => by simpa [z.ne', Real.dist_eq] using h _ (div_pos e z)) u

theorem mean_lattice (u : (𝒰 : Filter ℝ) ≤ atTop) (φ : Lat → ℝ) (m : Measurable φ := by fun_prop) (b : Bdd φ := by fun_prop) :
    (mean 𝒰 fun g => φ g) = ∫ Λ, φ Λ :=
  have ⟨C, z, l⟩ := b.exists_pos
  mean_eq_of_near u z fun _ e => (eventually_lattice e).mono fun _ h => h φ C m l

theorem mean_neighbour (u : (𝒰 : Filter ℝ) ≤ atTop) (p : RayPrime) (φ : Lat → ℝ) (m : Measurable φ := by fun_prop) (b : Bdd φ := by fun_prop) :
    (mean 𝒰 fun g => φ (neighbour p g)) = ∫ Λ, φ Λ :=
  have ⟨C, z, l⟩ := b.exists_pos
  mean_eq_of_near u z fun _ e => (eventually_neighbour p e).mono fun _ h => h φ C m l

theorem eventually_hecke (e : 0 < ε) : ∀ᶠ p : RayPrime in cofinite, ∀ R (π : G → Lat), Measurable π →
    (∀ (φ : Lat → ℝ) C, Measurable φ → (∀ Λ, |φ Λ| ≤ C) → |∫ g, φ (π g) ∂marked R - ∫ Λ, φ Λ| ≤ ε * C) →
    ∀ (φ : Lat → ℝ) C, Measurable φ → (∀ Λ, |φ Λ| ≤ C) → Small R (4 * ε * C) fun g => |hecke p φ (π g) / (p + 1) - ∫ Λ, φ Λ| := by
  filter_upwards [RayPrime.tendsto_val.eventually ((tendsto_rpow_neg_atTop (y := 1 / 40) (by simp)).eventually_le_const e).natCast_atTop] with p l R π n h φ C m b
  have z := (abs_nonneg _).trans (b (1 : G))
  let ψ Λ := hecke p φ Λ / (p + 1) - ∫ Λ, φ Λ
  have a : Measurable ψ := by fun_prop
  have c Λ : |(|ψ Λ|)| ≤ C + C := by grw [abs_abs, abs_sub, abs_hecke_le b, abs_mean_le _ (.of_forall b)]
  have k := le_of_abs_le <| hecke_mixing p (φ := φ) (ψ := fun Λ => if 0 ≤ ψ Λ then 1 else -1) (.of_bound (by fun_prop) C (.of_forall b))
    (.of_bound (Measurable.ite (a measurableSet_Ici) (by fun_prop) (by fun_prop)).aestronglyMeasurable 1 (by simp [apply_ite]))
  have s : √(∫ Λ, φ Λ ^ 2) ≤ C := Real.sqrt_le_iff.2 ⟨z, le_of_abs_le (abs_mean_le _ (.of_forall fun _ => by grw [abs_pow, b]))⟩
  change ∫ Λ, ψ Λ * _ ≤ _ at k
  grw [s, neg_div, l] at k
  have e (x : ℝ) : x * (if 0 ≤ x then 1 else -1) = |x| := by clear * -; rw [mul_ite]; grind
  simp only [e] at k
  simp at k
  exact ⟨a.abs.comp n, ⟨_, fun _ => c _⟩, by simp, by linarith [le_of_abs_le (h _ _ a.abs c)]⟩

theorem eventually_equidistributed (e : 0 < ε) : ∀ᶠ p : RayPrime in cofinite, ∀ᶠ R in atTop, ∀ (φ : Lat → ℝ) C, Measurable φ → (∀ Λ, |φ Λ| ≤ C) →
    Small R (ε * C) fun g => |lineMean R (fun h => φ (neighbour p h)) g - ∫ Λ, φ Λ| := by
  have d : 0 < ε / 5 := by positivity
  filter_upwards [eventually_hecke d] with p h
  filter_upwards [eventually_near_hecke p d, eventually_lattice d] with R ⟨β, s, k⟩ l φ C m b
  exact (((s.const_mul ((abs_nonneg _).trans (b (1 : G)))).add (h R _ measurable_mk l φ C m b)).mono (by linarith)).of_le (by simp)
    fun g => by grw [← k φ C b]; apply abs_sub_le

theorem eventually_columns (e : 0 < ε) : ∀ᶠ p : RayPrime in cofinite, ∀ᶠ R in atTop, ∀ (φ : Lat → ℝ) C, Measurable φ → (∀ Λ, |φ Λ| ≤ C) →
    Small R (ε * C) fun g => |(∑ b ∈ range p, φ (g * slide (b * p.inv) : G)) / p - ∫ Λ, φ Λ| := by
  have d : 0 < ε / 6 := by positivity
  filter_upwards [eventually_hecke d, RayPrime.tendsto_val.eventually (tendsto_inv_atTop_nhds_zero_nat.eventually_le_const d)] with p h i
  filter_upwards [eventually_neighbour p d] with R l φ C m b
  have z := (abs_nonneg _).trans (b (1 : G)); have := p.2.pos
  refine (((Small.const R (η := (C + C) * (ε / 6)) (by positivity)).add (h R _ (by fun_prop) l φ C m b)).mono (by linarith)).of_le (by simp)
    fun g => (abs_sub_le ..).trans (add_le_add ?_ le_rfl)
  rw [show _ - _ = (hecke p φ (neighbour p g) / (p + 1) - φ (g * hop (p.leg * p.leg) : G)) * (p : ℝ)⁻¹ by rw [neighbour, hecke_lower p]; field_simp; ring]
  grw [abs_mul, abs_sub, abs_hecke_le b, b, abs_inv, Nat.abs_cast, i]

end RankTwoForms.Congruence.Rows
