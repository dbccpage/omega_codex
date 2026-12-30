import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Stars.ForestCrossings
import Gln.GaussianModel.SteinbergRankThree.Lamination.Forests.ContinuousProfiles

noncomputable section

namespace SteinbergRankThree.Lam.Forest

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass RankTwoForms Half Function Filter Topology Finset
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V κ : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  (F : Forest V) (T : DisjointFramings K V) (α : V → Profile 𝔾) (ρ : σ → (V → G) → (V → Hs) → ℝ≥0)

structure Hangs : Prop where
  rooted {v} : α v ≠ 0 → ∀ i g z y, ρ i g (update z v y) = ρ i g z
  wide : ∃ w, Needs w ρ ∧ ∀ v, w v + graphCostWidth * F.load (fun v => (α v).peak) v < (T v).w

variable {T α ρ} {ε : ℝ}

theorem edge_zero (v) : F.edge T v 0 = T.source.space := inf_eq_left.2 <| by
  have l (v) : T.source.space ≤ (T v).frame.space := (Label.Source.space_pi ..).trans_le (iInf_le _ v)
  cases F.up v <;> simp only [Sum.elim, Frame.D_zero, Frame.K_zero, le_inf_iff, l, and_self]

variable {F} in
theorem Classes.needs {ι : Type} [Fintype ι] (C : F.Classes ι) {p : V → ℝ} (o : 0 ≤ p) (q : 0 < ε) (a : ι → ℕ) (l : ∀ n, a n ≤ ⌊p (C.tip n) / ε⌋₊) :
    Needs (fun v => graphCostWidth * F.load (fun v => C.m v * p v) v) ((C.crossing σ).weight (a · * ε)) := by
  let N := F.load fun v => graphCostWidth * C.m v * ⌊p v / ε⌋₊
  refine Needs.mono (v := (N · * ε)) ⟨fun _ => by positivity, .of_invariant (by simp [Crossing.weight, edgeGap_smul]),
    ((C.isNef a (M := fun v => ⌊p v / ε⌋₊) l).power (.expo ε)).congr
      ((IsMetric.pi fun _ => isMetric_metric _).1.mul (Crossing.isWeight_weight ..)) fun R g => ?_⟩ fun v => ?_
  · filter_upwards [eventually_all.2 fun n => eventually_exponent_nat_mul (a n) ε, eventually_all.2 fun v => eventually_exponent_nat_mul (N v) ε] with i a b z _
    simp only [prod_twist]; simp only [piWeight, metric, Crossing.weight, a, b, pow_mul, prod_pow, mul_pow]; rfl
  have this (v) := (le_div_iff₀ q).1 (Nat.floor_le (div_nonneg (o v) q.le))
  simp only [N, load, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, add_mul, mul_add, sum_mul, mul_sum, mul_assoc]; gcongr <;> apply this

variable (sparse : ∀ v, Sparse graphSpread (support (α v)))
include sparse

section

variable [Fintype κ] [Nonempty κ] {c : κ → V → Profile 𝔾} (le : ∀ k, c k ≤ α)
include le

variable (K) in
theorem exists_weights (o : 0 < ε) : ∃ τ : κ → σ → (V → G) → (V → Hs) → ℝ≥0,
    (∀ k, Needs (fun v => graphCostWidth * F.load (fun v => (α v).peak) v) (τ k) ∧ F.Within (c k · · - 2 * ε) (τ k)) ∧ ∀ (T : DisjointFramings K V) ρ, F.Hangs T α ρ →
      dim (T.ideal ρ ⊓ ⨆ k, T.label.sections T.cocycle ⊓ ⨅ v, F.ker T.label.toCuts v (c k v)) ≤ dim (⨆ k, T.ideal (ρ * τ k)) := by
  classical
  let p v := (α v).peak
  have p₀ : 0 ≤ p := fun _ => Divisor.peak_nonneg _
  have bears v := F.bears_of_sparse (measurableSet_support (α v).continuous.measurable) (α v).hasCompactSupport (sparse v) v
  let C : F.Classes (Σ v, κ → Fin (⌊p v / ε⌋₊ + 1)) :=
    { U := _, m := _, bears, tip := (·.1), set n := {u ∈ support (α n.1) | ∀ k, ⌊c k n.1 u / ε⌋₊ = n.2 k}, subset _ _ := And.left
      measurable n := (bears _).measurable.inter (Measurable.forall fun k => ((c k _).continuous.measurable.div_const ε).nat_floor.eq_const _).setOf
      eq := by rintro ⟨v, a⟩ ⟨_, b⟩ u (rfl : v = _) x y; congr; ext k; exact (x.2 k).symm.trans (y.2 k) }
  refine ⟨fun k => (C.crossing σ).weight fun n => n.2 k * ε - ε, fun k => ⟨?_, Crossing.isWeight_weight .., fun t => ?_⟩, fun T ρ ⟨same, w, h, l⟩ => ?_⟩
  · convert C.needs (σ := σ) p₀ o (·.2 k - 1) fun n => (Nat.sub_le ..).trans (Fin.is_le _) using 1
    · simp [C, p]
    unfold Crossing.weight; congr! 5 with i g z n
    dsimp only; cases (n.2 k).1 <;> simp [exponent_eq_zero_of_nonpos, o.le, add_mul]
  · filter_upwards [eventually_all.2 fun v => eventually_all.2 fun a : Fin (⌊p v / ε⌋₊ + 1) =>
      eventually_imp_distrib_left.2 (scaledExponent_mono (σ := σ) (s := t v) (t := a * ε - ε))] with i x g z δ l
    rw [Crossing.weight, Fintype.prod_sigma]
    refine prod_le_prod fun v _ => ?_
    obtain q | q := le_or_gt (t v) 0
    · rw [exponent_eq_zero_of_nonpos q, pow_zero]; exact prod_le_one fun _ _ => pow_le_one' (Crossing.le_one ..) _
    have b : α v (F.addr v (δ v) g) ≠ 0 := ((le k v _).trans_lt' (show 0 < c k v _ by linarith [l v q])).ne'
    let n k : Fin (⌊p v / ε⌋₊ + 1) := ⟨⌊c k v (F.addr v (δ v) g) / ε⌋₊, Nat.lt_succ_of_le (by gcongr; exact (le k v _).trans (Divisor.le_peak ..))⟩
    refine (prod_le_prod_of_subset_of_le_one (subset_univ {n}) fun _ _ _ => pow_le_one' (Crossing.le_one ..) _).trans ?_
    grw [prod_singleton, pow_le_pow_right_of_le_one' (Crossing.le_one ..) (x v (n k) ?_), Crossing.le _ _ (δ v)]
    · simp [Classes.θ, C, b, n, dist]
    · have := (div_lt_iff₀ o).1 (Nat.lt_floor_add_one (c k v (F.addr v (δ v) g) / ε)); dsimp only [n]; linarith [l v q]
  have m : IsMetric T.metric := .pi fun _ => isMetric_metric _
  have r : C.Rooted ρ := fun n ⟨u, m, _⟩ => same fun e : α n.1 = 0 => m (by simp [e])
  refine (r.across.dim_le (p := .pi fun _ => polarisation) (top := fun n => p n.1) (c := fun k n => n.2 k * ε)
    (.of_mul h.isNef.isSchwarz (.pi fun _ => isMetric_metric _) h.isWeight) m (h.keeps_mul _) (fun t q => ?_) (Label.dim_sections_ne_top _ _)
    (fun _ _ => by dsimp; positivity) (fun k n => (le_div_iff₀ o).1 ((Nat.le_floor_iff (div_nonneg (p₀ _) o.le)).1 (Fin.is_le _))) inf_le_left
    (fun s a => r.mem_beside h.isWeight (fun k n u m => ?_) (Label.mem_inIdeal a.1 m.1 h.isWeight) a.2) o).trans (by simp only [mul_assoc]; rfl)
  · obtain ⟨θ, τ, a, e, n⟩ := C.room (σ := σ) (W := fun v => (T v).w - w v) p₀ (fun v => by simpa [C, lt_sub_iff_add_lt'] using l v) t q
    have this (v) : w v ≤ (T v).w := le_of_add_le_of_nonneg_left (l v).le (mul_nonneg (by simp) (add_nonneg (p₀ v) (sum_nonneg fun v _ => p₀ v)))
    refine ⟨θ, _, a.mul_left h.isNef, ?_, n⟩
    filter_upwards [e, eventually_all.2 fun v => eventually_exponent_eq_add_sub (h.nonneg v) (this v)] with i e a g z
    rw [mul_assoc, ← e, mul_right_comm]; simp only [DisjointFramings.metric, piWeight, metric, a, pow_add, prod_mul_distrib]
  · rw [← m.2, ← le_div_iff₀ o]; exact Nat.floor_le (div_nonneg (Divisor.nonneg ..) o.le)

variable (K) in
theorem exists_rk_inf_iSup_edge_le (o : 0 < ε) : ∃ τ : κ → σ → (V → G) → (V → Hs) → ℝ≥0,
    (∀ k, Needs (fun v => graphCostWidth * F.load (fun v => (α v).peak) v) (τ k)) ∧ ∀ (T : DisjointFramings K V) ρ, F.Hangs T α ρ →
      (∀ k, T.source.sub (T.ideal (ρ * τ k)) ≤ T.source.sub (T.ideal ρ) ⊓ ⨅ v, F.edge T v ((c k v).lower ε)) ∧
        rk (T.source.sub (T.ideal ρ) ⊓ ⨆ k, ⨅ v, F.edge T v (c k v)) ≤ rk (⨆ k, T.source.sub (T.ideal (ρ * τ k))) := by
  have q : 0 < ε / 3 := by positivity
  obtain ⟨τ, a, b⟩ := F.exists_weights K sparse (c := fun k v => (c k v).lower (ε / 3)) (fun k v u => (Divisor.lower_le_self ..).trans (le k v u)) q
  refine ⟨τ, fun k => (a k).1, fun T ρ h => ⟨fun k => le_inf (T.source.sub_mono (Forests.T_mono ?_)) (le_iInf fun v => ?_), ?_⟩⟩
  · exact ((a k).2.2 0).mono fun i l g z => mul_le_mul_right (mul_le_of_le_one_right' (by simpa using l g z 1)) _
  · refine le_trans (T.source.sub_mono fun s m => ker_anti (φ := ((c k v).lower (ε / 3) · - 2 * (ε / 3))) (fun u => by simp only [Divisor.lower_apply]; grind)
      (mem_ker.2 fun δ t Z z l => ?_)) (F.sub_ker_le ..)
    obtain ⟨_, n, -⟩ := h.wide
    simp only [DisjointFramings.ideal, Pi.mul_apply, ← mul_assoc] at m
    obtain ⟨_, w, m⟩ := Label.mem_inIdeal m ((IsMetric.pi fun _ => isMetric_metric _).1.mul n.isWeight) (a k).2.1
    refine Cuts.Vanishes.along_eq_zero ⟨_, w, m.only z fun _ => ?_⟩ (F.exists_isGraph v δ).choose_spec
    filter_upwards [(a k).2.2 (Pi.single v t)] with i h g o z _
    grw [h g z (fun _ => δ) (by have := l g o.1; clear * - this; grind), Fintype.prod_eq_single v (by simp +contextual)]; simp [dist]
  rw [← T.source.sub_iSup (A := fun k => T.ideal (ρ * τ k)) fun _ => inf_le_left]
  grw [iSup_mono fun k => (F.iInf_edge_le T q (c k)).trans (T.source.sub_sections_inf _).ge]
  rw [← T.source.sub_iSup fun _ => inf_le_left, ← T.source.sub_inf, ← ENNReal.ofReal_le_ofReal_iff (rk_nonneg _), T.source.ofReal_rk_sub, T.source.ofReal_rk_sub]
  exact (dim_mono inf_le_right).trans ((b T ρ h).trans (dim_mono (le_inf (iSup_le fun _ => inf_le_left) le_rfl)))

omit le sparse in
theorem tendsto_iInf_edge (ψ : V → Profile 𝔾) :
    Tendsto (fun n : ℕ => ⨅ v, F.edge T v ((ψ v).lower (1 / (n + 1)))) atTop (𝓝 (⨅ v, F.edge T v (ψ v))) := by
  simp only [← inf_univ_eq_iInf]
  exact .finset_inf_nhds_apply fun _ _ => (F.tendsto_edge ..).comp tendsto_one_div_add_atTop_nhds_zero_nat

variable {F} in
theorem Hangs.inf_iSup (h : F.Hangs T α ρ) :
    T.source.sub (T.ideal ρ) ⊓ ⨆ k, ⨅ v, F.edge T v (c k v) = ⨆ k, T.source.sub (T.ideal ρ) ⊓ ⨅ v, F.edge T v (c k v) := by
  have := Tendsto.finset_sup_nhds_apply (s := univ) fun k _ => (tendsto_const_nhds (x := T.source.sub (T.ideal ρ))).inf_nhds (F.tendsto_iInf_edge (T := T) (c k))
  simp only [sup_univ_eq_iSup] at this
  refine (eq_of_le_of_rk_le (iSup_le fun k => inf_le_inf_left _ (le_iSup (fun k => ⨅ v, F.edge T v (c k v)) k))
    (ge_of_tendsto' ((continuous_rk.tendsto _).comp this) fun n => ?_)).symm
  obtain ⟨τ, -, a⟩ := F.exists_rk_inf_iSup_edge_le K sparse le (Nat.one_div_pos_of_nat (n := n))
  exact (a T ρ h).2.trans (rk_mono (iSup_mono (a T ρ h).1))

end

variable (K) in
theorem exists_tendsto {ψ : V → Profile 𝔾} (l : ψ ≤ α) : ∃ τ : ℕ → σ → (V → G) → (V → Hs) → ℝ≥0,
    (∀ n, Needs (fun v => graphCostWidth * F.load (fun v => (α v).peak) v) (τ n)) ∧ ∀ (T : DisjointFramings K V) ρ, F.Hangs T α ρ →
      Tendsto (fun n => T.source.sub (T.ideal (ρ * τ n))) atTop (𝓝 (T.source.sub (T.ideal ρ) ⊓ ⨅ v, F.edge T v (ψ v))) := by
  choose τ a b using fun n => F.exists_rk_inf_iSup_edge_le K sparse (fun _ : Unit => l) (Nat.one_div_pos_of_nat (n := n))
  refine ⟨(τ · ()), (a · ()), fun T ρ h => ?_⟩
  have t := (tendsto_const_nhds (x := T.source.sub (T.ideal ρ))).inf_nhds (F.tendsto_iInf_edge (T := T) ψ)
  refine t.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (tendsto_sub_nhds_zero_iff.2 ((continuous_rk.tendsto _).comp t)))
  obtain ⟨x, y⟩ := b n T ρ h
  rw [dist_comm, dist_of_le (x ())]; exact sub_le_sub_left (by simpa only [iSup_unique] using y) _

variable {F}

theorem Hangs.inf_sup (h : F.Hangs T α ρ) (A B : Finset V) :
    letI D v := F.edge T v (α v); letI X := T.source.sub (T.ideal ρ) ⊓ B.inf D; X ⊓ A.sup D = A.sup (X ⊓ D ·) := by
  obtain rfl | n := A.eq_empty_or_nonempty
  · simp
  have := n.to_subtype
  let m (B : Finset V) v := if v ∈ B then α v else 0
  have le B : m B ≤ α := fun v => by dsimp only [m]; split <;> simp
  have e B : ⨅ v, F.edge T v (m B v) = T.source.space ⊓ B.inf fun v => F.edge T v (α v) := by
    refine le_antisymm (le_inf (iInf_le_of_le Classical.ofNonempty inf_le_left) (Finset.le_inf fun v b => iInf_le_of_le v (by simp [m, b]))) (le_iInf fun v => ?_)
    dsimp only [m]; split
    exacts [inf_le_of_right_le (inf_le ‹_›), inf_le_of_left_le (F.edge_zero v).ge]
  obtain ⟨w, o, wide⟩ := h.wide
  have fits : F.Fits T fun (a : A) v => m (insert a.1 B) v := ⟨fun v => (α v).peak, fun v => ⟨F.cost_forest_order_bound_of_sparse (α v).continuous.measurable
    (α v).hasCompactSupport (sparse v) (α v).peak_nonneg (α v).le_peak (fun _ => le _ v) v, by linarith [wide v, o.nonneg v]⟩⟩
  have key := fits.le_iSup (Y := (⨆ _ : Unit, ⨅ v, F.edge T v (m B v)) ⊓ ⨆ a : A, ⨅ v, F.edge T v (m {a.1} v)) fun ε p => by
    obtain ⟨M, a, x⟩ := F.exists_locally T p fun _ : Unit => m B
    obtain ⟨N, b, y⟩ := F.exists_locally T p fun a : A => m {a.1}
    refine ⟨M ⊓ N, (inf_le_inf a b).trans (T.source.sub_inf ..).ge, fun s k =>
      ((x s k.1).inf (y s k.2) fun _ _ => (Divisor.continuous _).measurable).mono fun u k => ⟨k.2, fun v => ?_⟩⟩
    by_cases b : v ∈ B; exacts [le_sup_of_le_left (by simp [m, b]), le_sup_of_le_right (by simp [m, b])]
  replace key := (inf_le_inf_left _ key).trans (h.inf_iSup sparse fun _ => le _).le
  have l := inf_eq_left.2 (T.source.sub_le (T.ideal ρ))
  have k (v) : T.source.space ⊓ F.edge T v (α v) = _ := inf_eq_right.2 inf_le_left
  refine le_antisymm ?_ (Finset.sup_le fun v m => inf_le_inf_left _ (le_sup_of_le m le_rfl))
  simp only [e, iSup_const, inf_singleton, k, inf_insert, inf_comm (F.edge ..)] at key
  simpa only [Finset.sup_eq_iSup, iSup_subtype', ← inf_assoc, l] using key

end SteinbergRankThree.Lam.Forest
