import Gln.GaussianModel.QuaternionForms.Walls.Concave.Variety

noncomputable section
namespace QuaternionForms
open Walls Walls.Concave Walls.Brackets Variety Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace Walls.Concave
variable {X κ : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] {H : Set (X → ℝ≥0∞)} [Boxed H] {φ : X → ℝ} {K : Set X}

theorem pair_add_affine {d μ} (W : IsWalls H d μ) (t : TestOn (inside H K) φ) {f l : κ → X → ℝ} (a : ∀ i, PolyhedralLimitOn H (f i) K)
    (b : ∀ i, AffineOn H (l i) K) (s : Multiset κ) (c) (k : inside H K ⊆ concaveSet H c) :
    pair μ φ (s.map (f + l) + c) = pair μ φ (s.map f + c) := by
  induction s using Multiset.induction generalizing c with
  | empty => rfl
  | cons i s ih =>
    have m : inside H K ⊆ concaveSet H (s.map f + c) := fun x m g n =>
      (Multiset.mem_add.1 n).elim (Multiset.forall_mem_map_iff (p := (ConcaveAt H · x)).2 (fun i _ => ⟨K, m, a i⟩) g) (k m g)
    have z := bracket_eq W (m := l i ::ₘ (s.map f + c)) (t.mono fun x n => mem_concaveSet_cons.2 ⟨⟨K, n, (b i).concOn⟩, m n⟩)
    rw [Multiset.map_cons, bracket_affine W (f := -l i) t (fits_concave m) fun x n => AffineAt.neg ⟨K, n, b i⟩] at z
    simp only [Multiset.map_cons, Multiset.cons_add]
    rw [← Multiset.add_cons, ih ((f + l) i ::ₘ c) fun x n => mem_concaveSet_cons.2 ⟨⟨K, n, (a i).add (b i).concOn⟩, k n⟩, Multiset.add_cons]
    exact (pair_add W t m (fun x n => ⟨K, n, a i⟩) fun x n => ⟨K, n, (b i).concOn⟩).trans (by rw [← z, add_zero])

theorem hess_squares {I} (C : IsCurrent H I) {f : κ → X → ℝ} (a : ∀ i, ∀ x ∈ tsupport φ, AffineAt H (f i) x) (s : Multiset κ) {c} (t : Tests H φ c) :
    I φ (s.map (fun i => .hess (f i * f i)) + c) = 2 ^ s.card * I φ (s.map (fun i => .sq (f i)) + c) := by
  have b (i x m) := (a i x m).smoothAt
  induction s using Multiset.induction generalizing c with
  | empty => simp
  | cons i s ih =>
    simp only [Multiset.map_cons, Multiset.cons_add, Multiset.card_cons]
    rw [← Multiset.add_cons, ih (c := .hess (f i * f i) ::ₘ c) (tests_cons_iff.2 ⟨fun x m => (b i x m).mul (b i x m), t⟩), Multiset.add_cons,
      hess_sq C (tests_add_iff.2 ⟨⟨t.1, Multiset.forall_mem_map_iff.2 fun i _ x m => by exact ⟨b i x m, b i x m⟩⟩, t⟩) (a i)]
    ring

end Walls.Concave

variable {B R ι : Type} [NRing B] [NRing R] [Fintype ι] (Z : Variety B R ι) (y : Pt B) [y.IsAnchored]

variable {Z y} in
theorem Walls.Concave.isInter_of_brackets {μ I} (h : Z.HasWalls y μ) (b : IsBrackets (Z.coords y) (Fintype.card ι) μ I) : Z.IsInter y I := by
  refine ⟨b.1, b.card, fun {K φ f ψ δ} c k s d F => ?_⟩
  choose l lin near using fun n i => (F n i).near
  have t : IsCompactlySupportedIn (inside (Z.coords y) K) φ := ⟨c, k, fun x m => (s x m).1⟩
  have p (n i) := (F n i).polyhedral.concOn
  have a (n i) := affineOn_linear (neg_mem (lin n i))
  have u (i) : TendstoUniformlyOn (fun n (x : Z.space y) => (ψ n i x).toReal + (-l n i) x) (f i) atTop K := Metric.tendstoUniformlyOn_iff.2 fun ε p =>
    (d.eventually_lt_const p).mono fun n l x m => (dist_comm ..).trans_lt ((near n i x m).trans_lt l)
  have conc (i) : PolyhedralLimitOn (Z.coords y) (f i) K := .of_approx fun ε q =>
    let ⟨n, h⟩ := (Metric.tendstoUniformlyOn_iff.1 (u i) ε q).exists; ⟨_, (p n i).add (a n i).concOn, fun x m => (h x m).le⟩
  have e := b.eq (c := Finset.univ.val.map f) (.of_continuous c k) (Multiset.forall_mem_map_iff.2 fun i _ x m => ⟨(s x m).2 i, K, (s x m).1, conc i⟩)
  convert h.tendsto (c := 0) (fun n i => (p n i).add (a n i).concOn) u c k fun x m => ⟨(s x m).1, by simp [concaveSet]⟩ using 2 with n
  · refine .symm ((pair_add_affine h.1 ⟨.of_continuous c k, t.3⟩ (p n) (a n) _ 0 (by simp [concaveSet])).trans (t.integral_congr ?_))
    rw [add_zero, Measure.restrict_congr_meas isOpen_inside.measurableSet]
    exact fun A s m => h.zeros (fun i => ⟨(F n i).1, (F n i).2⟩) m s
  · rwa [Multiset.map_map, ← add_zero (Finset.univ.val.map f)] at e

namespace Variety

theorem isInter : Z.IsInter y (Z.inter y) := by
  obtain ⟨μ, h⟩ := Z.exists_walls y
  unfold inter
  exact Classical.epsilon_spec (h.1.exists_brackets.imp fun _ => isInter_of_brackets h)

variable {Z y}

theorem IsInter.unique {I φ c} (h : Z.IsInter y I) (t : Tests (Z.coords y) φ c) : I φ c = Z.inter y φ c := by
  have h' := Z.isInter y
  refine h.1.ext h'.1 t fun _ _ => ⟨univ, univ_mem, fun K _ k ψ c _ cont _ s a => ?_⟩
  obtain n | e := ne_or_eq c.card (Fintype.card ι)
  · rw [h.card (by simpa), h'.card (by simpa)]
  obtain ⟨f, rfl⟩ : ∃ f : ι → _, Finset.univ.val.map f = c := by
    obtain ⟨κ, _, g, rfl⟩ := exists_tuple c
    exact ⟨_, map_equiv (Fintype.equivOfCardEq (by simpa using e.symm)) g⟩
  have a (i) := a (f i) (by simp)
  have b (i x m) : AffineAt (Z.coords y) (f i) x := ⟨K, s x m, a i⟩
  have comp : HasCompactSupport ψ := k.of_isClosed_subset isClosed_closure fun x m => mem_of_mem_boxes (s x m)
  have (n : ℕ) (i) : ∃ χ, Z.IsForm y K (1 / (n + 1)) i (-(f i * f i)) χ := by
    have := concOn_comp (t := fun _ : Unit => f i) k (fun _ => a i) isOpen_univ ((even_two.convexOn_pow (𝕜 := ℝ)).comp_linearMap (.proj ())).neg (by simp)
    obtain ⟨p, a, l⟩ := this (1 / (n + 1)) (by positivity)
    exact exists_isForm k a (by simpa [sq] using l) i
  choose χ F using this
  have T {I} (h : Z.IsInter y I) := h.zeros cont comp (fun x m => ⟨s x m, fun i => ((b i x m).smoothAt.mul (b i x m).smoothAt).neg⟩)
    tendsto_one_div_add_atTop_nhds_zero_nat (f := fun i => -(f i * f i)) F
  have E {I} (h : Z.IsInter y I) := hess_squares h.1 b Finset.univ.val (tests_zero_iff_isTest.2 (.of_continuous cont comp))
  simp only [add_zero] at E
  simpa [E h, E h'] using tendsto_nhds_unique (T h) (T h')

theorem HasWalls.isBrackets {μ} (h : Z.HasWalls y μ) : IsBrackets (Z.coords y) (Fintype.card ι) μ (Z.inter y) :=
  let ⟨_, b⟩ := h.1.exists_brackets
  ⟨(Z.isInter y).1, (Z.isInter y).card, fun t a =>
    ((isInter_of_brackets h b).unique ⟨t, Multiset.forall_mem_map_iff.2 fun f m x n => by exact (a f m x n).1.neg⟩).symm.trans (b.eq t a)⟩

variable (Z y) in
theorem rules : Rules (Z.coords y) (Z.inter y) := let ⟨_, h⟩ := Z.exists_walls y; h.isBrackets.rules h.1

end Variety
end QuaternionForms
