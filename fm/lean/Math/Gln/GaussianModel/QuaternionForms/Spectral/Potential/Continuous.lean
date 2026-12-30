import Gln.GaussianModel.QuaternionForms.Spectral.Points.Main

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal

variable {R R' : Type} [NRing R] [NRing R'] {K K' : Set (Pt R)} {x : Pt R} {a : R} {s c ε : ℝ} {α : Type*} {μ ν : Measure (Pt R)}
  {u w : Pt R → ℝ}

namespace IsBasicPotential

theorem continuous (h : IsBasicPotential u) : Continuous u := by induction h <;> fun_prop

theorem nonneg (h : IsBasicPotential u) (x) : 0 ≤ u x := by
  induction h with
  | lenTo s a => simp
  | add _ _ i j => exact add_nonneg i j
  | min _ _ i j => exact le_min i j
  | const_mul p _ i => exact mul_nonneg p i

theorem isContinuousPotential₂ (h : IsBasicPotential u) : IsContinuousPotential K u := fun _ p => ⟨u, h, by simp [p.le]⟩

end IsBasicPotential

namespace Potential

theorem basic_const (p : 0 ≤ c) : IsBasicPotential fun _ : Pt R => c := by simpa only [Pt.lenTo_zero _ p] using IsBasicPotential.lenTo c (0 : R)

theorem basic_comp (h : IsBasicPotential u) {f : Pt R' → Pt R} (k : ∀ s a, IsBasicPotential fun x => (f x).lenTo s a) : IsBasicPotential fun x => u (f x) := by
  induction h with
  | lenTo s a => exact k s a
  | add _ _ i j => exact i.add j
  | min _ _ i j => exact i.min j
  | const_mul p _ i => exact i.const_mul p

theorem isContinuousPotential_comp (h : IsContinuousPotential K u) {f : Pt R' → Pt R} {K'} (m : MapsTo f K' K) (k : ∀ s a, IsBasicPotential fun x => (f x).lenTo s a) :
    IsContinuousPotential K' fun x => u (f x) := fun ε p => let ⟨_, b, l⟩ := h ε p; ⟨_, basic_comp b k, fun _ i => l _ (m i)⟩

theorem exists_basic (h : IsContinuousPotential K u) (p : 0 < ε) : ∃ w, IsBasicPotential w ∧ ∀ x ∈ K, u x ≤ w x ∧ w x ≤ u x + ε := by
  obtain ⟨w, b, l⟩ := h _ (half_pos p)
  exact ⟨_, b.add (basic_const (half_pos p).le), fun x m => by have := abs_le.1 (l x m); constructor <;> linarith⟩

end Potential

namespace IsContinuousPotential
open Potential

theorem nonneg (h : IsContinuousPotential K u) (m : x ∈ K) : 0 ≤ u x := le_of_forall_pos_le_add fun _ p =>
  let ⟨_, b, l⟩ := exists_basic h p; (b.nonneg x).trans (l x m).2

theorem bounded (h : IsContinuousPotential K u) : ∃ C, ∀ x ∈ K, u x ≤ C :=
  let ⟨_, b, l⟩ := exists_basic h one_pos
  let ⟨C, k⟩ := (isCompact_range b.continuous).bddAbove
  ⟨C, fun x m => (l x m).1.trans (k (mem_range_self x))⟩

theorem continuousOn (h : IsContinuousPotential K u) : ContinuousOn u K := continuousOn_of_uniform_approx_of_continuousOn fun _ m =>
  let ⟨ε, p, k⟩ := Metric.uniformity_basis_dist_le.mem_iff.1 m
  let ⟨w, b, l⟩ := h ε p
  ⟨w, b.continuous.continuousOn, fun x i => k (l x i)⟩

theorem continuous (h : IsContinuousPotential univ u) : Continuous u := continuousOn_univ.1 h.continuousOn

theorem congr (h : IsContinuousPotential K u) (e : EqOn u w K) : IsContinuousPotential K w := fun ε p => let ⟨q, b, l⟩ := h ε p; ⟨q, b, fun x m => e m ▸ l x m⟩

theorem exists_continuous (h : IsContinuousPotential K u) : ∃ w, Continuous w ∧ 0 ≤ w ∧ IsContinuousPotential (closure K) w ∧ EqOn u w K := by
  choose q b l using fun ε : Ioi (0 : ℝ) => exists_basic h ε.2
  have below (x ε) : ⨅ δ, q δ x ≤ q ε x := ciInf_le ⟨0, forall_mem_range.2 fun δ => (b δ).nonneg x⟩ ε
  have k : IsContinuousPotential (closure K) fun x => ⨅ δ, q δ x := fun ε p => ⟨_, b ⟨ε, p⟩, fun x m => by
    have : q ⟨ε, p⟩ x - ε ≤ ⨅ δ, q δ x := le_ciInf fun δ => le_on_closure (f := fun x => q ⟨ε, p⟩ x - ε)
      (fun x m => by linarith [(l δ x m).1, (l ⟨ε, p⟩ x m).2]) ((b _).continuous.sub continuous_const).continuousOn (b δ).continuous.continuousOn m
    exact abs_le.2 ⟨by linarith, by linarith [below x ⟨ε, p⟩]⟩⟩
  obtain ⟨w, p, e⟩ := ContinuousMap.exists_restrict_eq_forall_mem_of_closed ⟨_, k.continuousOn.domRestrict⟩ (t := Ici 0) (fun x => k.nonneg x.2)
    nonempty_Ici isClosed_closure
  have e : EqOn (fun x => ⨅ δ, q δ x) w (closure K) := fun x m => (DFunLike.congr_fun e ⟨x, m⟩).symm
  exact ⟨w, w.continuous, p, k.congr e, fun x m => (le_antisymm (le_ciInf fun δ => (l δ x m).1)
    (le_of_forall_pos_le_add fun ε p => (below x _).trans (l ⟨ε, p⟩ x m).2)).trans (e (subset_closure m))⟩

theorem integrable (h : IsContinuousPotential K u) [IsFiniteMeasure μ] (k : ∀ᵐ x ∂μ, x ∈ K) : Integrable u μ :=
  let ⟨w, c, _, _, e⟩ := h.exists_continuous
  (c.integrable_of_hasCompactSupport (.of_compactSpace w)).congr (k.mono fun _ m => (e m).symm)

theorem mono (h : IsContinuousPotential K u) (l : K' ⊆ K) : IsContinuousPotential K' u := isContinuousPotential_comp (f := id) h l .lenTo

theorem comap (h : IsContinuousPotential K u) (φ : R →ᵣ R') {K' : Set (Pt R')} (m : MapsTo (Pt.comap φ) K' K) : IsContinuousPotential K' fun x => u (x.comap φ) :=
  isContinuousPotential_comp h m fun s a => .lenTo s (φ a)

theorem scale (h : IsContinuousPotential K u) (p : 0 < c) (m : MapsTo (Pt.scale c) K' K) : IsContinuousPotential K' fun x => u (x.scale c) :=
  isContinuousPotential_comp h m fun s a => by simpa only [Pt.lenTo_scale p] using (IsBasicPotential.lenTo (s / c) a).const_mul p.le

protected theorem lenTo (s : ℝ) (a : R) : IsContinuousPotential K fun x => x.lenTo s a := (IsBasicPotential.lenTo s a).isContinuousPotential₂
protected theorem const (p : 0 ≤ c) : IsContinuousPotential K fun _ => c := (basic_const p).isContinuousPotential₂

theorem add (h : IsContinuousPotential K u) (k : IsContinuousPotential K w) : IsContinuousPotential K fun x => u x + w x := fun ε p => by
  obtain ⟨f, b, l⟩ := h _ (half_pos p)
  obtain ⟨g, c, n⟩ := k _ (half_pos p)
  exact ⟨_, b.add c, fun x m => by have := abs_le.1 (l x m); have := abs_le.1 (n x m); rw [abs_le]; constructor <;> linarith⟩

protected theorem min (h : IsContinuousPotential K u) (k : IsContinuousPotential K w) : IsContinuousPotential K fun x => min (u x) (w x) := fun ε p =>
  let ⟨_, b, l⟩ := h ε p
  let ⟨_, c, n⟩ := k ε p
  ⟨_, b.min c, fun x m => (abs_min_sub_min_le_max ..).trans (max_le (l x m) (n x m))⟩

theorem const_mul (h : IsContinuousPotential K u) (p : 0 ≤ c) : IsContinuousPotential K fun x => c * u x := fun ε q => by
  obtain ⟨δ, q, k⟩ := exists_pos_mul_lt q c
  obtain ⟨f, b, l⟩ := h δ q
  exact ⟨_, b.const_mul p, fun x m => by rw [← mul_sub, abs_mul, abs_of_nonneg p]; grw [l x m, k]⟩

theorem sum {S : Finset α} {u : α → Pt R → ℝ} (h : ∀ i ∈ S, IsContinuousPotential K (u i)) : IsContinuousPotential K fun x => ∑ i ∈ S, u i x := by
  simpa only [← Finset.sum_apply] using Finset.sum_induction u (IsContinuousPotential K) (fun _ _ => add) (.const le_rfl) h

theorem inf' {S : Finset α} (n : S.Nonempty) {u : α → Pt R → ℝ} (h : ∀ i ∈ S, IsContinuousPotential K (u i)) : IsContinuousPotential K fun x => S.inf' n (u · x) := by
  simpa only [← Finset.inf'_apply] using Finset.inf'_induction n u (p := IsContinuousPotential K) (fun _ h _ k => h.min k) h

theorem of_approx (h : ∀ ε > 0, ∃ w, IsContinuousPotential K w ∧ ∀ x ∈ K, |u x - w x| ≤ ε) : IsContinuousPotential K u := fun ε p => by
  obtain ⟨w, k, l⟩ := h _ (half_pos p)
  obtain ⟨f, b, n⟩ := k _ (half_pos p)
  exact ⟨f, b, fun x m => by linarith [abs_sub_le (u x) (w x) (f x), l x m, n x m]⟩

end IsContinuousPotential

open Potential in
theorem Pt.exists_sub_near (h : Continuous u) (p : 0 < ε) : ∃ f g, IsBasicPotential f ∧ IsBasicPotential g ∧ ∀ x, |u x - (f x - g x)| ≤ ε := by
  let L : Set C(Pt R, ℝ) := {w | ∃ f g, IsBasicPotential f ∧ IsBasicPotential g ∧ ∀ x, w x = f x - g x}
  have affine (c d s : ℝ) (a : R) : ∃ w ∈ L, ∀ x, w x = c * x.lenTo s a + d := by
    refine ⟨⟨fun x => c * x.lenTo s a + d, by fun_prop⟩, ⟨_, _, ((IsBasicPotential.lenTo s a).const_mul (add_abs_nonneg c)).add
      (basic_const (add_abs_nonneg d)), ((IsBasicPotential.lenTo s a).const_mul (abs_nonneg c)).add (basic_const (abs_nonneg d)), fun x => ?_⟩, fun _ => rfl⟩
    dsimp; ring
  have : closure L = ⊤ := by
    refine ContinuousMap.sublattice_closure_eq_top L ((affine 0 0 0 0).imp fun _ h => h.1) ?_ ?_ fun t x y => ?_
    · rintro w ⟨f, g, b, c, e⟩ w' ⟨f', g', b', c', e'⟩
      exact ⟨_, _, (b.add c').min (b'.add c), c.add c', fun x => by simp only [ContinuousMap.inf_apply, e, e', ← min_sub_sub_right]; ring_nf⟩
    · rintro w ⟨f, g, b, c, e⟩ w' ⟨f', g', b', c', e'⟩
      exact ⟨_, _, b.add b', (b'.add c).min (b.add c'), fun x => by simp only [ContinuousMap.sup_apply, e, e', ← max_sub_sub_left]; ring_nf⟩
    by_cases! e : ∀ s a, x.lenTo s a = y.lenTo s a
    · obtain rfl : x = y := by ext; apply e
      simpa using (affine 0 (t x) 0 0).imp fun _ h => And.intro h.1 (h.2 x)
    obtain ⟨s, a, n⟩ := e
    obtain ⟨c, k⟩ : ∃ c, c * (x.lenTo s a - y.lenTo s a) = t x - t y := ⟨_, div_mul_cancel₀ _ (sub_ne_zero.2 n)⟩
    obtain ⟨w, m, e⟩ := affine c (t x - c * x.lenTo s a) s a
    exact ⟨w, m, by linarith [e x], by linarith [e y]⟩
  obtain ⟨w, ⟨f, g, b, c, e⟩, l⟩ := Metric.mem_closure_iff.1 (this ▸ trivial : ⟨u, h⟩ ∈ closure L) ε p
  exact ⟨f, g, b, c, fun x => e x ▸ (ContinuousMap.dist_le p.le).1 l.le x⟩

end QuaternionForms
