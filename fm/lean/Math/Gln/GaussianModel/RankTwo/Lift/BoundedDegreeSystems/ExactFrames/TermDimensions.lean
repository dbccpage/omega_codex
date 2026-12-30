import Gln.GaussianModel.RankTwo.MainComponent.Basic
import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.ExactFrames.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace RankTwoForms.Lift.Exact
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Component Set Filter Topology MeasureTheory

variable {K : Lin} [Tensor K] [ValuedField K] {P I : Type} {𝓢 : Surface K P} {𝒰 : Ultrafilter I} {N : Fam K P I} {S : I → Set Site} {κ : I → ℝ}
  {a b k θ δ ε : ℝ} {U : Set Lattices.Lat}

theorem eventually_worst {α : Type*} {l : Filter I} {p q : I → α → Prop} (n : ∀ i, ∃ x, p i x)
    (h : ∀ x : I → α, (∀ i, p i (x i)) → ∀ᶠ i in l, q i (x i)) : ∀ᶠ i in l, ∀ x, p i x → q i x := by
  have : ∀ i, ∃ x, p i x ∧ (q i x → ∀ x, p i x → q i x) := fun i => by have := n i; grind
  choose x a b using this
  exact (h x a).mono b

theorem eventually_le_add {l : Filter I} {f g : I → ℝ} (p : Tendsto f l (𝓝 a)) (q : Tendsto g l (𝓝 b)) (h : a ≤ b) (e : 0 < ε) :
    ∀ᶠ i in l, f i ≤ g i + ε := (p.eventually_lt (q.add_const ε) (by linarith)).mono fun _ => le_of_lt

theorem eventually_net {α : Type*} [MetricSpace α] [ProperSpace α] {l : Filter I} {C : Set α} {c : ℝ} (p : I → α → ℝ → Prop) (b : Bornology.IsBounded C)
    (h : ∀ x ∈ C, ∀ᶠ i in l, p i x (ε / 2)) (k : ∀ i s, ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ s → p i x (ε / 2) → p i y (ε / 2 + c * s)) (e : 0 < ε) (o : 0 < c) :
    ∀ᶠ i in l, ∀ x ∈ C, p i x ε := by
  obtain ⟨t, s, f, u⟩ := Metric.finite_approx_of_totallyBounded (b.isCompact_closure.totallyBounded.subset subset_closure) (ε / 2 / c) (by positivity)
  filter_upwards [f.eventually_all.2 fun x m => h x (s m)] with i h y m
  obtain ⟨x, n, d⟩ := mem_iUnion₂.1 (u m)
  simpa [mul_div_cancel₀ _ o.ne'] using k i _ x (s n) y m (Metric.mem_ball'.1 d).le (h x n)

theorem integral_density (o : k ≤ min a b) (t : θ ∈ Icc 0 k) : ∫ τ in θ..k, density a b k τ = a * b * (k - θ) - diagonal a b (k - θ) := by
  have e : EqOn (density a b k) (fun τ => a * b - (a + b) * (k - τ) + (k - τ) ^ 2) (uIcc θ k) := fun τ h => by
    rw [uIcc_of_le t.2] at h
    rw [density, posPart_eq_self.2 (by grind), posPart_eq_self.2 (by grind)]; ring
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_comp_sub_left fun x => a * b - (a + b) * x + x ^ 2,
    intervalIntegral.integral_add, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul (a + b)]
  · simp [diagonal]; ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) ..

def level (u : MeasurableSet U) (θ : ℝ) : Level := .piecewise U u (.const _ θ) 0

theorem level_mem (u : MeasurableSet U) (t : θ ∈ Icc 0 k) (Λ) : level u θ Λ ∈ Icc 0 k := by
  by_cases h : Λ ∈ U <;> simp [level, h, t.1, t.2, t.1.trans t.2]

theorem integral_level (𝓢 : Surface K P) (u : MeasurableSet U) (θ) (φ : ℝ → ℝ) :
    ∫ Λ, φ (level u θ Λ) = φ 0 + 𝓢.w.prob (𝓢.plane ⁻¹' U) * (φ θ - φ 0) := by
  have e (Λ) : φ (level u θ Λ) = φ 0 + U.indicator (fun _ => φ θ - φ 0) Λ := by by_cases h : Λ ∈ U <;> simp [level, h]
  rw [funext e, integral_add (integrable_const _) ((integrable_const (φ θ - φ 0)).indicator u)]
  simp [u, 𝓢.prob_plane u]

variable (𝓢 N S) in
def term (i : I) : Heights.Space K P := ⟨S i, N.source i, N.kernel i, 𝓢.w (N.familySample i).rank⟩

theorem valid_term (e : 𝓢.Even N.familySample) (o : N.IsSupportedOn S) (c : ∀ i, (S i).Countable) (i) : (term 𝓢 N S i).Valid :=
  ⟨c i, o.source i, o.kernel i, e.excess_kernel_eq_weight_rank i, e.rank_pos i⟩

theorem tendsto_level (e : 𝓢.Even N.familySample) {Y} (l : Y ≤ N.lat) (u : MeasurableSet U) (S θ) :
    Tendsto (fun i => (term 𝓢 N S i).amb.share (𝓢.w.restrict (𝓢.plane ⁻¹' U)) θ (Y i)) 𝒰 (𝓝 (𝓢.share 𝒰 N Y (level u θ))) := by
  refine (e.tendsto_share l _).congr fun i => congrArg (· / _) ((𝓢.w.congr fun z => ?_).trans (𝓢.w.restrict_apply ..).symm)
  by_cases h : 𝓢.plane z ∈ U
  · rw [indicator_of_mem (by exact h)]; simp [vanish, level, h, term, Fam.lat]
  · rw [indicator_of_notMem (by exact h)]; exact len_of_le ((l i).trans (le_vanish (by simp [level, h])))

variable (h : 𝓢.IsFrame 𝒰 N.familySample κ a b)
include h

section
variable [Component.Exact 𝓢 𝒰]

theorem dim_level {m : Level} (o : k ≤ min a b) (t : ∀ Λ, m Λ ∈ Icc 0 k) :
    𝓢.dim 𝒰 κ N N.lat m k = a * b * k - ∫ Λ, (a * b * (k - m Λ) - diagonal a b (k - m Λ)) := by
  simp only [Component.Exact.dim_eq h o t, integral_density o (t _)]

theorem dim_gauss (p : 0 ≤ k) (o : k ≤ min a b) : 𝓢.dim 𝒰 κ N N.lat 0 k = diagonal a b k := by
  simpa using dim_level h (m := 0) o fun _ => ⟨le_rfl, p⟩

end

variable [Unbounded (𝒰 : Filter I)] [Maximum 𝓢 𝒰]

theorem gauss_le [Lines 𝓢 𝒰] (S) (p : 0 ≤ k) (e : 0 < ε) : ∀ᶠ i in 𝒰, ∀ X ≤ N.lat i,
    len X (h.sized.largest 0 k i) / (κ i * 𝓢.w (N.familySample i).rank) ≤ (a + b) * k * (term 𝓢 N S i).amb.share 𝓢.g k X + ε :=
  eventually_worst (fun _ => ⟨_, le_rfl⟩) fun X l => eventually_le_add (h.sized.tendsto_dim l 0 k) ((h.flat.tendsto_gaussShare l k).const_mul _)
    (by simpa using Lines.dim_le (k := k) h (Surface.has_zero l) le_rfl (by simp [h.flat.snd_nonneg]) (by simpa)) e

variable [Component.Exact 𝓢 𝒰]

theorem le_gauss (p : 0 ≤ k) (o : k ≤ min a b) (e : 0 < ε) :
    ∀ᶠ i in 𝒰, diagonal a b k ≤ len (N.lat i) (h.sized.largest 0 k i) / (κ i * 𝓢.w (N.familySample i).rank) + ε :=
  eventually_le_add tendsto_const_nhds (h.sized.tendsto_dim le_rfl 0 k) (dim_gauss h p o).ge e

theorem thin [OppositeSectionBounds 𝓢 𝒰] (S) (p : 0 ≤ k) (o : k ≤ min a b) (d : 0 ≤ δ) (t : 0 < k → δ ≤ k) (e : 0 < ε) :
    ∀ᶠ i in 𝒰, ∀ Y ≤ h.sized.largest 0 k i, h.sized.largest 0 k i ≲ Y → (a - k) * (b - k) * (δ - (term 𝓢 N S i).amb.share 𝓢.w δ Y) ≤
      len (h.sized.largest 0 k i) Y / (κ i * 𝓢.w (N.familySample i).rank) + (δ ^ 2 * (δ + (a - k) + (b - k)) + ε) := by
  refine eventually_worst (fun _ => ⟨_, le_rfl⟩) fun Y l => ?_
  have z := h.sized
  have y := (z.has_largest 0 k).of_le z.toEven l
  have a₀ : 0 ≤ a - k := by grind
  have b₀ : 0 ≤ b - k := by grind
  have lo : (a - k) * (b - k) * δ ≤ 𝓢.dim 𝒰 κ N (z.largest 0 k) δ k := by
    rw [z.dim_largest (m := 0) (m' := δ) (fun _ => d) le_rfl, dim_gauss h p o]
    obtain rfl | p := p.eq_or_lt
    · simp [h.flat.dim_const d d, diagonal]
    have : 0 ≤ δ ^ 2 * ((a - k + (b - k)) / 2 + δ / 3) := by positivity
    simp [dim_level h (m := δ) o fun _ => ⟨d, t p⟩, diagonal]; linarith
  have hi := OppositeSectionBounds.dim_le (m := δ) (c := (δ + (a - k)) * (δ + (b - k))) h y p (fun _ => d) (by positivity) fun _ _ => by
    simp [density, add_sub_assoc, posPart_eq_self.2 (add_nonneg d a₀), posPart_eq_self.2 (add_nonneg d b₀)]
  have s : δ * (δ + (a - k) + (b - k)) * 𝓢.share 𝒰 N Y δ ≤ δ * (δ + (a - k) + (b - k)) * δ := by
    gcongr; simpa using z.share_le_integral (𝒰 := 𝒰) (m := δ) y.le fun _ => d
  filter_upwards [eventually_le_add (((z.tendsto_share y.le δ).const_sub δ).const_mul ((a - k) * (b - k)))
    (((z.tendsto_dim (z.largest_le 0 k) δ k).sub (z.tendsto_dim y.le δ k)).add_const (δ ^ 2 * (δ + (a - k) + (b - k)))) (by linarith) e] with i x w
  have := z.pos i
  refine x.trans ?_
  grw [len_triangle _ (Y i) (z.largest δ k i) w ((y.le i).trans_within (z.within_largest ..)), add_div]
  linarith

end RankTwoForms.Lift.Exact
