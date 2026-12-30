import Gln.GaussianModel.SteinbergRankThree.Lamination.Forests.Components
import Gln.GaussianModel.SteinbergRankThree.Lamination.Forests.LocalMembership

namespace SteinbergRankThree.Lam.Forest

open GaussianFoundations Maass RankTwoForms Half Finset Function Filter Topology
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V κ : Type} (F : Forest V)

theorem bears_of_sparse {U} (m : MeasurableSet U) (c : IsCompact (closure U)) (s : Sparse graphSpread U) (v) : F.Bears v U 1 :=
  ⟨m, c, ⟨[U], by simp [*]⟩, fun _ _ a ε b n => ⟨1, one_pos, fun z => Eq.ge (by_contra fun h =>
    n (s.subsingleton _ _ _ (F.base v ε z) ⟨a, h⟩ ⟨b, by simp [base, gap_eq_zero.2]⟩))⟩⟩

def EdgeWidthBoundCost (v : V) (c : κ → Gt → ℝ) (w : ℝ) : Prop := ∃ U m, ∃ p ≥ 0, F.Bears v U m ∧ m * p = w ∧ (∀ k u, c k u ≤ p) ∧
  ∀ k δ g, 0 < c k (F.addr v δ g) → ∃ ε, F.base v ε = F.base v δ ∧ F.addr v ε g ∈ U ∧ c k (F.addr v δ g) ≤ c k (F.addr v ε g)

theorem cost_forest_order_bound_of_sparse {ψ : Gt → ℝ} (m : Measurable ψ) (b : HasCompactSupport ψ) (s : Sparse graphSpread (support ψ)) {p} (o : 0 ≤ p) (a : ∀ u, ψ u ≤ p)
    {c : κ → Gt → ℝ} (l : ∀ k u, c k u ≤ ψ u) (v) : F.EdgeWidthBoundCost v c p :=
  ⟨_, 1, p, o, F.bears_of_sparse (measurableSet_support m) b s v, by simp, fun k u => (l k u).trans (a u), fun k δ _ p => ⟨δ, rfl, (p.trans_le (l k _)).ne', le_rfl⟩⟩

variable [Fintype V]

def Fits (T : DisjointFramings K V) (c : κ → V → Gt → ℝ) : Prop := ∃ w : V → ℝ, ∀ v, F.EdgeWidthBoundCost v (c · v) (w v) ∧ graphCostWidth * F.load w v < (T v).w

def Within (ψ : V → Gt → ℝ) (ρ : σ → (V → G) → (V → Hs) → ℝ≥0) : Prop := IsWeight ρ ∧
  ∀ t : V → ℝ, ∀ᶠ i in σ.𝒰, ∀ g z (δ : V → Dˣ), (∀ v, 0 < t v → t v ≤ ψ v (F.addr v (δ v) g)) → ρ i g z ≤ ∏ v, F.dist v (δ v) z ^ expo (t v) i

variable [DecidableEq V] {F} {T : DisjointFramings K V} {c : κ → V → Gt → ℝ} {ε : ℝ}

theorem Within.ideal_le {ψ ρ} (h : F.Within ψ ρ) (v) : T.ideal ρ ≤ F.ker T.label.toCuts v (ψ v) := fun s a => mem_ker.2 fun δ t Z m l => by
  have w : IsWeight T.metric := .pi fun _ => (isMetric_metric _).1
  obtain ⟨-, c, a⟩ := (Label.mem_T (w.mul h.1)).1 a
  refine Cuts.Vanishes.along_eq_zero ⟨_, (IsMetric.size c).1.mul w, a.only m fun _ => ?_⟩ (F.exists_isGraph v δ).choose_spec
  filter_upwards [h.2 (Pi.single v t)] with i h g o z _
  grw [h g z (fun _ => δ) (by have := l g o.1; grind), mul_assoc, Fintype.prod_eq_single v (by simp +contextual)]; simp [dist]

variable [Fintype κ] [Nonempty κ]

theorem Fits.exists_crossing (h : F.Fits T c) (meas : ∀ k v, Measurable (c k v)) (o : 0 < ε) :
    ∃ (ι : Type) (_ : Fintype ι) (X : Crossing σ (V → Hs) (V → Γ) (V → G) ι Dˣ) (top : _) (a : κ → ι → ℝ),
      X.Room (.pi fun _ => polarisation) T.metric top ∧ (∀ k, 0 ≤ a k) ∧ (∀ k, a k ≤ top) ∧
      (∀ s ∈ T.label.sections T.cocycle, F.Locally T.label.toCuts c s → X.Locally T.label a s) ∧ ∀ k, F.Within (c k · · - 2 * ε) (X.weight (a k · - ε)) := by
  classical
  obtain ⟨w, h⟩ := h
  choose U m p p₀ bears e le rep using fun v => (h v).1
  let C : F.Classes (Σ v, κ → Fin (⌊p v / ε⌋₊ + 1)) :=
    { U, m, bears, tip := (·.1), set n := {u ∈ U n.1 | ∀ k, ⌊c k n.1 u / ε⌋₊ = n.2 k}, subset _ _ := And.left
      measurable n := (bears _).measurable.inter (Measurable.forall fun k => ((meas k _).div_const ε).nat_floor.eq_const _).setOf
      eq := by rintro ⟨v, a⟩ ⟨_, b⟩ u (rfl : v = _) x y; congr; ext k; exact (x.2 k).symm.trans (y.2 k) }
  refine ⟨_, inferInstance, _, _, fun k n => n.2 k * ε, C.room p₀ fun v => by simpa only [C, e] using (h v).2, fun _ _ => by dsimp; positivity,
    fun k n => (le_div_iff₀ o).1 ((Nat.le_floor_iff (div_nonneg (p₀ _) o.le)).1 (Fin.is_le _)), fun s a h => ?_, fun k => ⟨Crossing.isWeight_weight .., fun t => ?_⟩⟩
  · refine C.locally (c := c ⊔ 0) (fun k n u m => ?_) (Label.mem_sections.1 a).1 fun S δ β Z m p l => h S δ β Z m p fun g z k =>
      (l g z k).imp fun v h => ⟨h.1, (le_max_iff.1 h.2).resolve_right (p v h.1).not_ge⟩
    rw [← m.2, ← le_div_iff₀ o]
    exact le_trans (by gcongr; exact le_max_left ..) (Nat.floor_le (div_nonneg (le_max_right ..) o.le))
  filter_upwards [eventually_all.2 fun v => eventually_all.2 fun a : Fin (⌊p v / ε⌋₊ + 1) =>
    eventually_imp_distrib_left.2 (scaledExponent_mono (σ := σ) (s := t v) (t := a * ε - ε))] with i x g z δ l
  rw [Crossing.weight, Fintype.prod_sigma]
  refine prod_le_prod fun v _ => ?_
  obtain q | q := le_or_gt (t v) 0
  · rw [exponent_eq_zero_of_nonpos q, pow_zero]; exact prod_le_one fun _ _ => pow_le_one' (Crossing.le_one ..) _
  obtain ⟨δ', a, b, d⟩ := rep v k (δ v) g (by linarith [l v q])
  let n k : Fin (⌊p v / ε⌋₊ + 1) := ⟨⌊c k v (F.addr v δ' g) / ε⌋₊, Nat.lt_succ_of_le (by gcongr; apply le)⟩
  refine (prod_le_prod_of_subset_of_le_one (subset_univ {n}) fun _ _ _ => pow_le_one' (Crossing.le_one ..) _).trans ?_
  grw [prod_singleton, pow_le_pow_right_of_le_one' (Crossing.le_one ..) (x v (n k) ?_), Crossing.le _ _ δ']
  · simp [Classes.θ, C, b, n, dist, a]
  · have := (div_lt_iff₀ o).1 (Nat.lt_floor_add_one (c k v (F.addr v δ' g) / ε)); dsimp only [n]; linarith [l v q]

theorem Fits.dim_le (h : F.Fits T c) (m : ∀ k v, Measurable (c k v)) (o : 0 < ε) {N} (a : N ≤ T.label.sections T.cocycle)
    (b : ∀ s ∈ N, F.Locally T.label.toCuts c s) : dim N ≤ dim (⨆ k, T.label.sections T.cocycle ⊓ ⨅ v, F.ker T.label.toCuts v (c k v · - ε)) := by
  obtain ⟨ι, _, X, top, c, r, x, y, l, w⟩ := h.exists_crossing m (half_pos o)
  rw [mul_div_cancel₀ _ two_ne_zero] at w
  exact (r.dim_le (.pi fun _ => isMetric_metric _) (.pi fun _ => keeps_metric _) (Label.dim_sections_ne_top _ _)
    x y a (fun s m => l s (a m) (b s m)) (half_pos o)).trans (dim_mono (iSup_mono fun k => le_inf inf_le_left (le_iInf (w k).ideal_le)))

theorem Fits.exists_within {ψ : V → Gt → ℝ} (h : F.Fits T fun _ : Unit => ψ) (m : ∀ v, Measurable (ψ v)) (o : 0 < ε) :
    ∃ ρ, F.Within (ψ · · - ε) ρ ∧ T.label.sections T.cocycle ⊓ ⨅ v, F.ker T.label.toCuts v (ψ v) ≤ T.ideal ρ := by
  obtain ⟨ι, _, X, top, c, r, x, y, l, w⟩ := h.exists_crossing (fun _ => m) (half_pos o)
  rw [mul_div_cancel₀ _ two_ne_zero] at w
  refine ⟨_, w (), fun s ⟨a, b⟩ => SetLike.le_def.1 (iSup₂_le fun a h => Forests.T_mono ?_) (r.mem_hull (.pi fun _ => isMetric_metric _)
    (.pi fun _ => keeps_metric _) x y a (l s a (.of_mem () m ((Submodule.mem_iInf _).1 b))) (F := .pi .univ fun n => .Ioi (c () n - ε / 2))
    (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi) (convex_pi fun _ _ => convex_Ioi _) fun _ _ _ => sub_lt_self _ (half_pos o))⟩
  exact (X.weight_anti fun n => (h n trivial).le).mono fun _ l g z => mul_le_mul_right (l g z) _

end SteinbergRankThree.Lam.Forest
