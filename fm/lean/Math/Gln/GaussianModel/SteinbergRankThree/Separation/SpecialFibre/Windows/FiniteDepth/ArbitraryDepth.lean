import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Windows.FiniteDepth.Excess
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Windows.UniformRank

noncomputable section
namespace SteinbergRankThree.Separation
open GaussianFoundations Lin.Sub Filter Topology MeasureTheory RankTwoForms RankTwoForms.ValuedField

variable [Datum] {K : Lin} [Tensor K] {𝒞 : Coords K} {J : Type} [Finite J] {N : ℕ} {ε κ : ℝ}

theorem tendsto_mean_boundedElementaryDivisorRank {L : Lin} [Tensor L] [ValuedField L] {X Y : Addr → L.Sub J} {l : Filter ℝ} [l.IsCountablyGenerated] {g : Addr → ℝ} (R)
    (h : ∀ t, Tendsto (boundedElementaryDivisorRank · (X t) (Y t)) l (𝓝 (g t))) (x : Continuous X := by fun_prop) (y : Continuous Y := by fun_prop) :
    Tendsto (fun a => mean R fun t => boundedElementaryDivisorRank a (X t) (Y t)) l (𝓝 (mean R g)) := by
  simp only [mean_eq_integral]
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => Nat.card J) (.of_forall fun _ => Continuous.aestronglyMeasurable (by fun_prop))
    (.of_forall fun _ => .of_forall fun _ => abs_boundedElementaryDivisorRank_le ..) (integrable_const _) (.of_forall fun _ => h _)

namespace Coords
variable (P : Val K) (y : CMPoint) (l : J → 𝒞.Letter Unit)

@[fun_prop] theorem continuous_letterSum {T : Type} [TopologicalSpace T] {u v : T → Addr} (a : Continuous u) (b : Continuous v) :
    Continuous fun t => letterSum P y l (u t) (v t) := by
  unfold letterSum; fun_prop

def deepMean (Y : P.L.Sub (J × Unit)) (b R : ℝ) (u : Addr) : ℝ := mean R fun t => boundedElementaryDivisorRank b (letterSum P y l (u + t) 0) Y

def movedLetters (w : Addr) (j : J) : 𝒞.Letter Unit := { l j with shift := w * (l j).isogeny.1.1 + (l j).shift }

@[simp] theorem letterSum_moved (w u v) : letterSum P y (movedLetters l w) u v = letterSum P y l (w + u) v := by
  simp only [letterSum, Letter.val, movedLetters, add_comm w, add_mul, add_assoc]

@[simp] theorem deepMean_moved (w Y b R u) : deepMean P y (movedLetters l w) Y b R u = deepMean P y l Y b R (w + u) := by simp [deepMean, add_assoc]

def OfLevel (N : ℕ) : Prop := ∀ j, ∀ v ∈ Addr.lattice N, v * (l j).isogeny.1.1 ∈ 𝒞.periods (l j).coord

def DegreeExpScaleBoundCost (κ : ℝ) : Prop := 0 ≤ κ ∧ ∀ i j, (l i).degree ≤ κ * Real.exp (l j).scale

theorem exists_ofLevel : ∃ N ≠ 0, OfLevel l N := by
  have := Fintype.ofFinite J
  choose N p h using fun j => 𝒞.periodic (l j).coord
  choose M q k using fun j => exists_lattice_mul (p j) 1 (l j).isogeny.1.1
  exact ⟨∏ j, M j, Finset.prod_ne_zero_iff.2 fun j _ => q j, fun j v m =>
    h j _ (by simpa using k j v (lattice_le (Finset.dvd_prod_of_mem M (Finset.mem_univ j)) m))⟩

theorem exists_degreeExpScaleBoundCost : ∃ κ, DegreeExpScaleBoundCost l κ := ((eventually_ge_atTop 0).and <| eventually_all.2 fun _ => eventually_all.2 fun _ =>
  (tendsto_id.atTop_mul_const (Real.exp_pos _)).eventually_ge_atTop _).exists

variable {l}

theorem OfLevel.deepMean (h : OfLevel l N) {w} (m : w ∈ Addr.lattice N) (Y b R u) : deepMean P y l Y b R (u + w) = deepMean P y l Y b R u := by
  simp only [Coords.deepMean, letterSum, Letter.val]
  congr! 6 with t j
  rw [← h j w m _ _ ((u + t) * _ + _ + _)]
  congr 1
  noncomm_ring

variable {P y}

theorem OfLevel.suits (h : OfLevel l N) (c : DegreeExpScaleBoundCost l κ) {R ρ η V} (e : Gauge.Even ⟨l, R, ρ⟩ (fun _ => y) η) (v : V ∈ 𝓝 0) :
    ∀ᶠ r in 𝓝[>] 0, Gauge.Suits ⟨l, R, ρ⟩ (fun j => (l j).coord) y η κ V (levelCell N r) :=
  (eventually_all.2 fun j => eventually_levelCell_mul v (l j).isogeny.1.1).mono fun _ k => ⟨e, c.1, fun j => ⟨rfl, k j _ _ (h j)⟩, c.2⟩

theorem IsAlgebraic.eventually_even_outer (al : 𝒞.IsAlgebraic) (a : J → 𝒞.A) (g : J → Gt) {η : ℝ} (e : 0 < η) :
    ∀ᶠ ρ in atTop, ∀ (l : J → 𝒞.Letter Unit) y, (∀ j, (l j).coord = a j ∧ (l j).isogeny = g j) → Gauge.Even ⟨l, 0, ρ⟩ y η := by
  choose R h using fun j => (al.eventually_rk (a j) (half_pos e)).exists
  filter_upwards [eventually_all.2 fun j => eventually_mean_units 1 (g j).1 1 (R j) (half_pos e)] with ρ k l y c j
  refine ⟨mean (R j) fun v => rk (𝒞.val (a j) ((g j)⁻¹ • y ()) (l j).scale (0 + v)), fun u => ?_⟩
  have := k j (fun t => rk (𝒞.val (a j) ((g j)⁻¹ • y ()) (l j).scale (u () * (g j).1.1 + (l j).shift + t))) (by fun_prop)
    (fun _ => by simpa using abs_excess_le_natCard (κ := Unit) (L := K) _ ⊥) _ (η / 2) fun v => by
      simp only [← add_assoc, abs_sub_le_iff, sub_le_iff_le_add']
      exact ⟨h j _ _ _ 0, h j _ _ 0 _⟩
  simpa [Letter.val, c, add_mul, add_right_comm] using this

variable {ch : 𝒞.Charts Unit} {good : Val K → CMPoint → Prop} (al : 𝒞.IsAlgebraic) (W : RealWindows ch good) (De : Denominators ch)
include al W De

theorem exists_deepMean (l : J → 𝒞.Letter Unit) (e : 0 < ε) : ∃ R₀, ∀ P y, good P y → ∀ (s : J → Addr) Y w, ∀ b ≥ 0,
    ∃ m, ∀ R ≥ R₀, ∀ u, |deepMean P y (fun j => { l j with shift := s j }) Y b R (w + re u) - m| ≤ ε := by
  obtain ⟨N, n, lv⟩ := exists_ofLevel l
  obtain ⟨κ, c⟩ := exists_degreeExpScaleBoundCost l
  obtain ⟨d, p, h⟩ := W.flat n e
  obtain ⟨η, q, C, -, V, v, t⟩ := De.apart (fun j => (l j).coord) p
  obtain ⟨ρ, ⟨R₀, h⟩, ev⟩ := ((h (C * κ) (Nat.card (J × Unit))).and (al.eventually_even_outer (fun j => (l j).coord) (fun j => (l j).isogeny) q)).exists
  refine ⟨R₀, fun P y g s Y w b b0 => ?_⟩
  let l' := movedLetters (fun j => { l j with shift := s j }) w
  obtain ⟨r, k, r0⟩ := ((OfLevel.suits (l := l') (y := y) lv c (ev _ _ fun _ => ⟨rfl, rfl⟩) v).and self_mem_nhdsWithin).exists
  simp only [← deepMean_moved]
  exact h P y g r r0 (fun u => boundedElementaryDivisorRank b (letterSum P y l' u 0) Y) (by fun_prop) (fun _ => abs_boundedElementaryDivisorRank_le ..) (t P y _ κ l' ρ k b b0 Y)

theorem exists_tendsto_deepMean (g : good P y) (l : J → 𝒞.Letter Unit) (Y w) : ∃ m, ∀ u, Tendsto (deepMean P y l Y 0 · (w + re u)) atTop (𝓝 m) := by
  have k {ε : ℝ} (e : 0 < ε) : ∃ R₀, ∀ R ≥ R₀, ∀ R' ≥ R₀, ∀ u u', dist (deepMean P y l Y 0 R (w + re u)) (deepMean P y l Y 0 R' (w + re u')) < ε := by
    obtain ⟨R₀, h⟩ := exists_deepMean al W De l (ε := ε / 3) (by positivity)
    obtain ⟨m, h⟩ := h P y g (fun j => (l j).shift) Y w 0 le_rfl
    exact ⟨R₀, fun R a R' b u u' => ((dist_triangle_right _ _ m).trans (add_le_add (h R a u) (h R' b u'))).trans_lt (by linarith)⟩
  obtain ⟨m, t⟩ := cauchySeq_tendsto_of_complete (u := (deepMean P y l Y 0 · (w + re 0))) <|
    Metric.cauchySeq_iff.2 fun _ e => (k e).imp fun _ h R a R' b => h R a R' b 0 0
  refine ⟨m, fun u => t.congr_dist (Metric.tendsto_atTop.2 fun _ e => (k e).imp fun _ h R a => ?_)⟩
  simpa using h R a R a 0 u

end Coords
end SteinbergRankThree.Separation
