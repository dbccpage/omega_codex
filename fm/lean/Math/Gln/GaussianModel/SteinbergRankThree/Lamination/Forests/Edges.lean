import Gln.GaussianModel.SteinbergRankThree.Lamination.Forests.Defs
import Gln.GaussianModel.SteinbergRankThree.Lamination.Forests.VanishingOrder

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Finset Function Filter Topology Forests
open scoped NNReal

variable [Datum] {σ : Scale} {V ι : Type}

theorem Forests.exists_polydiscMap_through (R) : ∃ η < 1, ∃ ε > 0, ∀ z ∈ region Hs R, ∀ t₀ ∈ cube ι, ∀ n ψ, IsAnalyticPolydiscMap ψ → (∀ t ∈ cube ι, gap (ψ t) (ψ t₀) ≤ η) →
    gap (ψ t₀) z ≤ ε * ‖t₀ n‖₊ → ∃ φ, IsAnalyticPolydiscMap φ ∧ φ t₀ = z ∧ ∀ t ∈ cube ι, gap (φ t) z ≤ η ∧ gap (ψ t) (φ t) ≤ ‖t n‖₊ := by
  obtain ⟨R', RR, reg⟩ := exists_region_of_gap R
  obtain ⟨C, cmp⟩ := exists_gap_le R'
  simp only [← nnnorm_coord_sub_eq, pi_nnnorm_le_iff, Pi.sub_apply] at cmp
  have small {r : ℝ≥0} (p : 0 < r) (C : ℝ≥0) : ∃ η > 0, η < r ∧ C * η < r :=
    (exists_pos_mul_lt p (1 ⊔ C)).imp fun _ h => by simpa [max_mul] using h
  obtain ⟨r, r₀, r₁, r₂⟩ := small one_pos (ℓ ^ R')
  obtain ⟨η, η₀, η₁, η₂⟩ := small r₀ C
  obtain ⟨ε, ε₀, ε₁, ε₂⟩ := small η₀ C
  refine ⟨η, η₁.trans r₁, ε ^ 2, by positivity, fun z m t₀ c n ψ pr near l => ?_⟩
  have near (t) (k : t ∈ cube ι) : gap (ψ t) z ≤ η :=
    (gap_triangle ..).trans (max_le (near t k) (by grw [l, c n, mul_one, sq]; exact mul_le_of_le_of_le_one ε₁.le (by order)))
  have reg (t) (k : t ∈ cube ι) := reg (ψ t) z m ((near t k).trans_lt (η₁.trans r₁)).ne
  replace m := region_mono RR m
  have rad := mul_height_lt (r := r) m (by rwa [mul_comm])
  have this (i) : ∃ d : Cl, ‖d‖₊ ≤ ε ∧ t₀ n * d = coord (ψ t₀) i - coord z i := by
    have : ‖coord (ψ t₀) i - coord z i‖₊ ≤ ε * ‖t₀ n‖₊ := by
      grw [(cmp _ (reg _ c) z m).2, l, sq, mul_assoc, ← mul_assoc]; exact mul_le_of_le_one_left' (by order)
    exact ⟨_ / t₀ n, (nnnorm_div ..).trans_le (NNReal.div_le_of_le_mul this), mul_div_cancel_of_imp' fun e => by simpa [e] using this⟩
  choose d b e using this
  have this (t) (k : t ∈ cube ι) := exists_mem_disc rad (x := fun i => coord (ψ t) i - coord z i - t n * d i) fun i =>
    nnnorm_sub_le_of_le (by grw [(cmp _ (reg t k) z m).2, near t k, η₂.le]) (by grw [nnnorm_mul, k n, b, one_mul]; order)
  have : Nonempty Hs := ⟨z⟩
  choose! φ mem eq using ‹∀ t, _ → ∃ y ∈ disc z r, _›
  have eq (t) (k : t ∈ cube ι) (i) : coord (φ t) i = coord (ψ t) i + t n * -d i := by linear_combination eq t k i
  refine ⟨φ, .of_disc (fun i => ((pr (isFn_coord (𝕜 := ⊥) i)).add ((IsSeries.apply n).mul (.const _))).congr (eq · · i)) rad mem,
    coord_injective (funext fun i => by linear_combination eq _ c i - e i), fun t k => ?_⟩
  have : gap (ψ t) (φ t) ≤ η * ‖t n‖₊ := by
    grw [(cmp _ (reg t k) _ (disc_subset_region m rad (mem t k))).1, ← ε₂.le, mul_assoc]
    exact mul_le_mul_right (pi_nnnorm_le_iff.2 fun i => by grw [← b i]; simp [eq t k, mul_comm]) _
  exact ⟨(gap_triangle ..).trans (max_le (by grw [gap_comm, this, k n, mul_one]) (near t k)), this.trans (mul_le_of_le_one_left' (by order))⟩

namespace Forest

variable (F : Forest V) {u v : V} {A B U : Set Gt} {m : ℕ}

theorem base_update [DecidableEq V] (l : F.depth v ≤ F.depth u) (δ z y) : F.base v δ (update z u y) = F.base v δ z := by
  unfold base
  rcases e : F.up v with a | _
  · simp [show a ≠ u by rintro rfl; exact l.not_gt (F.depth_lt e)]
  · rfl

def edgeGap (v : V) (A : Set Gt) (g : V → G) (z : V → Hs) : ℝ≥0 := ∏ᶠ δ ∈ (F.addr v · g) ⁻¹' A, F.dist v δ z

theorem edgeGap_eq (v A g z) :
    F.edgeGap v A g z = graphGap 0 1 A ![(F.up v).elim g Prod.fst, g v] ![(F.up v).elim z Prod.snd, z v] := rfl

theorem edgeGap_smul (v A) (γ : V → Γ) (g z) : F.edgeGap v A (γ • g) (γ • z) = F.edgeGap v A g z := by
  rw [edgeGap_eq, edgeGap_eq, eq_comm, ← graphGap_smul 0 1 A ![(F.up v).elim γ 1, γ v]]
  congr 1 <;> funext a <;> fin_cases a <;> cases F.up v <;> simp

variable [Fintype V]

theorem exists_isFn (v) : ∃ 𝕜, IsFn 𝕜 fun z : V → Hs => (F.up v).elim z Prod.snd := by
  rcases F.up v with u | x
  exacts [⟨⊥, isFn_apply u⟩, (Coef.eventually_has x.2).exists.imp fun _ => isFn_point]

theorem exists_isGraph [DecidableEq V] (v δ) : ∃ 𝕜, IsGraph 𝕜 v (F.base v δ) :=
  (F.exists_isFn v).imp fun _ h => ⟨Hs.isFn_smul h _, F.base_update le_rfl δ⟩

theorem isFn_ends (v) : ∃ 𝕜, IsFn 𝕜 fun z : V → Hs => ![(F.up v).elim z Prod.snd, z v] :=
  (F.exists_isFn v).imp fun _ h => isFn_pi (Fin.forall_fin_two.2 ⟨h, isFn_apply v⟩)

omit [Fintype V] in
theorem continuous_ends (v) : Continuous fun g : V → G => ![(F.up v).elim g Prod.fst, g v] := by cases F.up v <;> dsimp <;> fun_prop

omit [Fintype V] in
theorem continuous_addr (v δ) : Continuous (F.addr v δ) := by unfold addr; cases F.up v <;> dsimp <;> fun_prop

theorem measurable_addr (v δ) : Measurable (F.addr v δ) := (F.continuous_addr v δ).measurable

theorem finite_dist (v) (c : IsCompact (closure U)) {Z} (k : IsCompact Z) (R) :
    ∃ E : Finset Dˣ, ∀ g ∈ Z, ∀ z ∈ region _ R, ∀ δ, F.addr v δ g ∈ U → F.dist v δ z ≠ 1 → δ ∈ E :=
  let ⟨R', h⟩ := (F.isFn_ends v).choose_spec.exists_mapsTo R
  (finite_graphs 0 1 c (k.image (F.continuous_ends v)) R').imp fun _ e g m _ r δ a => e _ ⟨g, m, rfl⟩ _ (h r) δ (subset_closure a)

theorem isWeight_edgeGap (v) (m : MeasurableSet A) (c : IsCompact (closure A)) : IsWeight fun _ : σ => F.edgeGap v A :=
  ((isWeight_graphGap (σ := σ) 0 1 m c).comp (F.continuous_ends v) (F.continuous_ends v).measurable (F.isFn_ends v).choose_spec :)

theorem finite_mulSupport (v) (c : IsCompact (closure A)) (g z) : ((F.addr v · g) ⁻¹' A ∩ mulSupport (F.dist v · z)).Finite :=
  let ⟨R, m⟩ := exists_region z; let ⟨E, h⟩ := F.finite_dist v c (isCompact_singleton (x := g)) R
  E.finite_toSet.subset fun δ k => h g rfl z m δ k.1 k.2

variable {F}

omit [Fintype V] in
theorem Bears.isCompact (h : F.Bears v U m) (l : A ⊆ U) : IsCompact (closure A) := h.bounded.closure_of_subset (l.trans subset_closure)

theorem Bears.edgeGap_union (h : F.Bears v U m) (a : A ⊆ U) (b : B ⊆ U) (d : Disjoint A B) (g z) :
    F.edgeGap v (A ∪ B) g z = F.edgeGap v A g z * F.edgeGap v B g z :=
  finprod_mem_union' (d.preimage _) (F.finite_mulSupport v (h.isCompact a) g z) (F.finite_mulSupport v (h.isCompact b) g z)

variable (F) in
def twist (v : V) (z : V → Hs) : ℝ≥0 := canon (z v) * (F.up v).elim (fun u => canon (z u)) 1

theorem Bears.isNef (h : F.Bears v U m) (a : MeasurableSet A) (s : A ⊆ U) :
    IsNef fun (_ : σ) g z => F.twist v z ^ (graphCostWidth * m) * F.edgeGap v A g z := by
  obtain ⟨l, e, b, c⟩ := h.cover
  replace c (u) (m : u ∈ A) := c u (s m)
  rw [← e]; clear e
  induction l generalizing A with
  | nil => simpa [show A = ∅ by simpa [Set.ext_iff] using c, edgeGap] using IsNef.one
  | cons B l ih =>
    obtain ⟨⟨x, y⟩, b⟩ := List.forall_mem_cons.1 b
    have n := (isNef_graphGap (σ := σ) 0 1 (a.inter x) (h.isCompact (Set.inter_subset_left.trans s)) (y.mono le_rfl Set.inter_subset_right)).comp
      (F.continuous_ends v) (F.continuous_ends v).measurable (F.isFn_ends v).choose_spec
    have k : IsNef fun (_ : σ) (_ : V → G) (_ : V → Hs) => (F.up v).elim 1 fun x => (canon x.2)⁻¹ := by
      rcases F.up v with _ | ⟨_, z⟩; exact .one
      obtain ⟨R, m⟩ := exists_region z
      obtain ⟨S, -, e⟩ := nef_canon ⊥ R
      obtain ⟨f, -, k⟩ := S.exists_mem_eq_sup (nonempty_iff_ne_empty.2 fun h => (canon_pos z).ne (by simpa [h, maxNorm] using e m)) (‖· z‖₊)
      obtain ⟨𝕜, c⟩ := (Coef.eventually_mem (f z)⁻¹).exists
      simpa [← e m, maxNorm, k] using (isFn_const (P := V → Hs) c).nef.isNef (σ := σ) (H := V → G)
    convert ((k.pow graphCostWidth).mul n).mul (ih (a.diff x) (Set.sdiff_subset.trans s) b fun u m => by simpa [m.2] using c u m.1) using 4 with _ g z
    conv_lhs => rw [← A.inter_union_sdiff B, h.edgeGap_union (by grind) (by grind) (by grind)]
    rw [← edgeGap_eq, List.length_cons, mul_add_one, pow_add, mul_comm (_ ^ _), mul_mul_mul_comm, ← mul_assoc (_ ^ _) (_ ^ _), ← mul_pow]
    congr 3; unfold twist; cases F.up v <;> simp [mul_comm, (canon_pos _).ne']

variable (F) in
theorem prod_twist (e : V → ℕ) (z) : ∏ v, F.twist v z ^ e v = ∏ v, canon (z v) ^ F.load e v := by
  classical
  simp only [twist, load, mul_pow, pow_add, prod_mul_distrib, ← prod_pow_eq_pow_sum, prod_filter]
  rw [Finset.prod_comm]; congr 2 with v; cases F.up v <;> simp

variable (F) in
theorem exists_polydiscMap_forest (tip : ι → V) (R) : ∃ R', ∃ ε > 0, ∀ z ∈ region _ R, ∀ t₀ ∈ cube ι, ∀ (δ : ι → Dˣ) (S : Finset ι), Set.InjOn tip S →
    (∀ n ∈ S, F.dist (tip n) (δ n) z ≤ ε * ‖t₀ n‖₊) →
      ∃ φ, IsAnalyticPolydiscMap φ ∧ φ t₀ = z ∧ ∀ t ∈ cube ι, φ t ∈ region _ R' ∧ ∀ n ∈ S, F.dist (tip n) (δ n) (φ t) ≤ ‖t n‖₊ := by
  classical
  obtain ⟨R', -, reg⟩ := exists_region_of_gap R
  obtain ⟨η, l, ε, p, step⟩ := Forests.exists_polydiscMap_through (ι := ι) R
  refine ⟨R', ε, p, fun z m t₀ c δ S inj near => ?_⟩
  suffices ∃ φ : _ → V → Hs, (∀ v, IsAnalyticPolydiscMap (φ · v) ∧ φ t₀ v = z v ∧ ∀ t ∈ cube ι, gap (φ t v) (z v) ≤ η) ∧
      ∀ n ∈ S, ∀ t ∈ cube ι, F.dist (tip n) (δ n) (φ t) ≤ ‖t n‖₊ from this.imp fun φ ⟨a, b⟩ => ⟨.pi fun v => (a v).1, funext fun v => (a v).2.1,
    fun t k => ⟨mem_region_pi.2 fun v => reg _ _ (mem_region_pi.1 m v) (((a v).2.2 t k).trans_lt l).ne, fun n m => b n m t k⟩⟩
  induction S using induction_on_max_value (fun n => F.depth (tip n)) with
  | empty => exact ⟨fun _ => z, fun v => ⟨.const _, rfl, by simp [gap_eq_zero.2]⟩, by simp⟩
  | insert n S new max ih =>
    obtain ⟨φ, a, b⟩ := ih (inj.mono (by simp)) fun k m => near k (by simp [m])
    have e : φ t₀ = z := funext fun v => (a v).2.1
    obtain ⟨ψ, x, y, w⟩ := step _ (mem_region_pi.1 m (tip n)) t₀ c n (fun t => F.base (tip n) (δ n) (φ t))
      (IsAnalyticPolydiscMap.comp (φ := fun t => (F.up (tip n)).elim (φ t) Prod.snd) (ψ := fun z : Hs => unitMat (δ n) • z)
        (by cases F.up (tip n); exacts [(a _).1, .const _]) (Hs.isFn_smul isFn_id _))
      (fun t k => by simp only [e, base, gap_smul]; cases F.up (tip n); exacts [(a _).2.2 t k, by simp [gap_eq_zero.2]]) (by rw [e]; exact near n (by simp))
    refine ⟨fun t => update (φ t) (tip n) (ψ t), fun v => ?_, forall_mem_insert _ _ _ |>.2 ⟨fun t k => ?_, fun j m t k => ?_⟩⟩
    · obtain rfl | h := eq_or_ne v (tip n)
      · simpa using ⟨x, y, fun t k => (w t k).1⟩
      · simpa [h] using a v
    · simpa [dist, base_update] using (w t k).2
    · simpa [dist, F.base_update (max j m), inj.ne (x := j) (y := n) (by simp [m]) (by simp) (by grind)] using b j m t k

end Forest

end SteinbergRankThree.Lam
