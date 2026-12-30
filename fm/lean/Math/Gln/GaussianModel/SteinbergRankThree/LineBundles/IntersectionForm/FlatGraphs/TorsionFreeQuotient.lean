import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.FlatGraphs.Basic
import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.Powers

noncomputable section

namespace SteinbergRankThree.Bundles

open GaussianFoundations Maass RankTwoForms Half Lam MeasureTheory Function Set Filter Flat
open scoped NNReal

variable [Datum] {σ : Scale} {P Δ H : Type} [Leaf P] [Group Δ] [MulAction Δ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Δ H]
  {a b : Map P Δ H Hs Γ G} {ψ : Gt → ℝ} {α β γ : Type*}

namespace Map.Slide.Radial

variable {m : b.Slide} {f : P → α} {f' : P → β}

protected theorem const (c : α) : m.Radial fun _ => c := fun _ _ _ => rfl

protected theorem map (h : m.Radial f) (F : α → β) : m.Radial fun z => F (f z) := fun z y l => congrArg F (h z y l)

protected theorem map₂ (h : m.Radial f) (k : m.Radial f') (F : α → β → γ) : m.Radial fun z => F (f z) (f' z) :=
  fun z y l => congrArg₂ F (h z y l) (k z y l)

protected theorem mul [Mul α] {f'} (h : m.Radial f) (k : m.Radial f') : m.Radial (f * f') := h.map₂ k (· * ·)

protected theorem logWeight {c d : Map P Δ H Hs Γ G} (h : m.Radial c.leaf) (k : m.Radial d.leaf) (ψ) (i : σ) (g) : m.Radial (logWeight c d ψ i g) :=
  fun z y l => by simp only [logWeight, graphProd, h z y l, k z y l]

end Map.Slide.Radial

theorem Map.Slide.exists_isFn (m : b.Slide) {𝕜} {f : P → Cl} (h : IsFn 𝕜 f) (z) : ∃ 𝕜, IsFn 𝕜 fun y => f (m.toFun z y) :=
  ((Coef.eventually_has z).and (eventually_ge_atTop 𝕜)).exists.imp fun _ k =>
    (h.mono k.2).comp ((m.isFn.mono bot_le).comp ((isFn_point k.1).prodMk isFn_id))

theorem IsTrop.radial {f : P → ℝ} (h : IsTrop f) (m : b.Slide) : m.Radial f := fun z y l => by
  obtain ⟨R, r⟩ := exists_region (z, m.toFun z y)
  obtain ⟨φ, k, e⟩ := h R
  rw [e (mem_region_prod.1 r).1, e (mem_region_prod.1 r).2]; clear e
  induction k with
  | unit k =>
    obtain ⟨u, k, rfl⟩ := k
    obtain ⟨_, c⟩ := m.exists_isFn k.1 z
    simpa [m.self, lg] using congrArg (fun r : ℝ≥0 => Real.logb ℓ r) (nnnorm_eq_of_logGap c (fun _ => k.3 _) l).symm
  | sub _ _ x y => exact congrArg₂ (· - ·) x y
  | sup _ _ x y => exact congrArg₂ (· ⊔ ·) x y

theorem Line.radial (ν : Line P Δ H) (m : b.Slide) (w) (i : σ) (g) : m.Radial (ν.weight w i g) :=
  ((ν.trop g).radial m).map fun t => ((ℓ : ℝ≥0) ^ t) ^ expo w i

theorem IsLogEdge.schwarz (h : IsLogEdge ψ) (m : b.Slide) (e : m.Radial a.leaf) {𝕜} {f : P → Cl} (c : IsFn 𝕜 f) {i : σ} {g z B B'}
    (k : ∀ y, logGap (b.leaf z) y < 1 → ‖f (m.toFun z y)‖₊ ≤ B ⊓ B' * logWeight a b ψ i g (m.toFun z y)) : ‖f z‖₊ ≤ B * logWeight a b ψ i g z := by
  by_cases t : (g, z) ∈ graphTube a b (support ψ); swap
  · simpa [logWeight_eq_one t, m.self] using (k (b.leaf z) (by simp)).trans inf_le_left
  obtain ⟨δ, n, l⟩ := t
  obtain ⟨_, c⟩ := m.exists_isFn c z
  have k (y) (x : logGap (unitMat δ • a.leaf z) y < 1) := le_inf_iff.1 (k y ((logGap_triangle ..).trans_lt (max_lt ((logGap_comm ..).trans_lt l) x)))
  rw [h.logWeight_eq n l]
  refine le_of_eq_of_le (by rw [m.self]) (schwarz_logGap (B' := B') c l (fun y x => (k y x).1) fun y x => (k y x).2.trans_eq ?_)
  have e := e z y ((logGap_triangle ..).trans_lt (max_lt ((logGap_comm ..).trans_lt l) x))
  rw [h.logWeight_eq n (by rwa [e, m.leaf]), e, m.leaf]

variable {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {μ μ' ρ : σ → H → P → ℝ≥0} {t : ℝ}

theorem IsLogEdge.T_eq [IsFoliation P Δ H] (h : IsLogEdge ψ) (a b : Map P Δ H Hs Γ G) (L : Label K P Δ H) (j μ) :
    L.T j (μ * logWeight a b ψ) = L.T j (μ * gapWeight a b ψ) := by
  have := (IsFoliation.transversal (P := P) (Γ := Δ) (H := H)).borel
  refine congrArg (L.sections j ⊓ ·) (le_antisymm (Submodule.span_le.2 fun s l => Cuts.mem_span_le.2 ?_)
    (Submodule.span_mono fun s l => Cuts.Le.trans l fun i g z => mul_le_mul_right (h.gapWeight_le ..) _))
  exact (h.le_gapWeight a b).imp fun C e => Cuts.Le.mono l fun _ => e.mono fun i e g _ z _ => (mul_le_mul_right (e g z) _).trans_eq (mul_left_comm ..)

variable [OpensMeasurableSpace H] {L : Cuts K P H} {s : L.Fun}

theorem IsLogEdge.le_inf (h : IsLogEdge ψ) (m : b.Slide) (e : m.Radial a.leaf) (r : ∀ i g, m.Radial (μ i g)) (r' : ∀ i g, m.Radial (μ' i g))
    (w : IsWeight ρ) (l : L.Le s ρ) (k : ρ ≤ μ) (k' : ρ ≤ μ' * logWeight a b ψ) : L.Le s (ρ ⊓ μ * logWeight a b ψ) := by
  refine l.of_sec w (.of_forall fun 𝕜 R ε p => ?_)
  obtain ⟨A, x⟩ := (isFn_id.prodMk b.isFn).exists_mapsTo R
  refine (m.isFn.exists_mapsTo A).imp fun B into => .of_forall fun i g _ f c z n => le_mul_of_one_le_of_le (one_le_size.2 p.le) ?_
  obtain ⟨u, v⟩ := mem_region_prod.1 (x n)
  have le (y) (l : logGap (b.leaf z) y < 1) : ‖f (m.toFun z y)‖₊ ≤ ρ i g (m.toFun z y) := c.2 _ (@into (z, y) (mem_region_prod.2
    ⟨u, mem_region_iff_height.2 ((height_congr (spread_of_logGap l)).ge.trans (mem_region_iff_height.1 v))⟩))
  refine le_min (by simpa [m.self] using le (b.leaf z) (by simp)) (h.schwarz m e c.1 (B' := μ' i g z) fun y l => ?_)
  rw [← r i g z y l, ← r' i g z y l]; exact (le y l).trans (le_min (k ..) (k' ..))

theorem IsLogEdge.saturated (h : IsLogEdge ψ) (m : b.Slide) (e : m.Radial a.leaf) (w : IsMetric μ) (r : ∀ i g, m.Radial (μ i g)) (l : L.Le s μ)
    (k : L.Le s fun i g z => size t i * (μ i g z * logWeight a b ψ i g z)) : L.Le s (μ * logWeight a b ψ) :=
  have v := (IsMetric.size t).toIsWeight.mul (w.toIsWeight.mul (isWeight_logWeight h.1 a b))
  (h.le_inf m e r (fun i g => (r i g).map (size t i * ·)) (v.inf w.toIsWeight) (k.inf l v w) (fun _ _ _ => inf_le_right)
    fun _ _ _ => inf_le_left.trans (mul_assoc ..).ge).trans inf_le_right

theorem saturated_prod {F : Finset α} {a b : α → Map P Δ H Hs Γ G} {ψ : α → Gt → ℝ} (h : ∀ c ∈ F, IsLogEdge (ψ c)) (m : ∀ c, (b c).Slide)
    (e : ∀ c ∈ F, ∀ d ∈ F, (m c).Radial (a d).leaf ∧ (d ≠ c → (m c).Radial (b d).leaf)) (w : IsMetric μ) (r : ∀ c ∈ F, ∀ i g, (m c).Radial (μ i g))
    (l : L.Le s μ) (k : L.Le s fun i g z => size t i * (μ i g z * ∏ c ∈ F, logWeight (a c) (b c) (ψ c) i g z)) :
    L.Le s (μ * ∏ c ∈ F, logWeight (a c) (b c) (ψ c)) := by
  let W (E : Finset α) (i g z) := μ i g z * ∏ c ∈ E, logWeight (a c) (b c) (ψ c) i g z
  have v {E} (s : E ⊆ F) : IsWeight (W E) := w.toIsWeight.mul (.prod fun c n => isWeight_logWeight (h c (s n)).1 ..)
  have u := (IsMetric.size t).toIsWeight.mul (v le_rfl)
  suffices ∀ E ⊆ F, L.Le s fun i g z => size t i * W F i g z ⊓ W E i g z from (this F le_rfl).trans fun i g z => inf_le_right.trans (by simp [W])
  intro E n
  induction E using Finset.cons_induction with
  | empty => exact (k.inf l u w).trans fun i g z => inf_le_inf_left _ (by simp [W])
  | cons c E o i =>
    obtain ⟨p, q⟩ := Finset.cons_subset.1 n
    have r (i g) : (m c).Radial (W E i g) := (r c p i g).mul fun z y l => Finset.prod_congr rfl fun d x =>
      (e c p d (q x)).1.logWeight ((e c p d (q x)).2 (ne_of_mem_of_not_mem x o)) _ i g z y l
    have x (i g z) : W (E.cons c o) i g z = W E i g z * logWeight (a c) (b c) (ψ c) i g z := by simp only [W, Finset.prod_cons]; ring
    simp only [x]
    refine ((h c p).le_inf (m c) (e c p c p).1 r (fun i g => (r i g).map (size t i * ·)) (u.inf (v q)) (i q) (fun _ _ _ => inf_le_right)
      fun i g z => inf_le_left.trans ?_).trans fun _ _ _ => inf_le_inf_right _ inf_le_left
    simp only [Pi.mul_apply, mul_assoc, ← x]
    exact mul_le_mul_right (mul_le_mul_right (Finset.prod_le_prod_of_subset_of_le_one n fun _ _ _ => logWeight_le_one ..) _) _

end SteinbergRankThree.Bundles
