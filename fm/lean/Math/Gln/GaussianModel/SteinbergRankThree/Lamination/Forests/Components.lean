import Gln.GaussianModel.SteinbergRankThree.Lamination.Forests.Edges
import Gln.GaussianModel.SteinbergRankThree.Lamination.Forests.MonomialIdealSums

noncomputable section

namespace SteinbergRankThree.Lam.Forest

open GaussianFoundations Maass RankTwoForms Half Finset Function Filter Topology Forests
open scoped NNReal

variable [Datum] {σ : Scale} {V ι κ : Type} {F : Forest V}

variable (F ι) in
structure Classes where
  U : V → Set Gt
  m : V → ℕ
  bears (v) : F.Bears v (U v) (m v)
  tip : ι → V
  set : ι → Set Gt
  measurable (n) : MeasurableSet (set n)
  subset (n) : set n ⊆ U (tip n)
  eq {n n' u} : tip n = tip n' → u ∈ set n → u ∈ set n' → n = n'

namespace Classes

variable (C : F.Classes ι)

open Classical in
def θ (n : ι) (δ : Dˣ) (g : V → G) (z : V → Hs) : ℝ≥0 := if F.addr (C.tip n) δ g ∈ C.set n then F.dist (C.tip n) δ z else 1

theorem θ_le_one (n δ g z) : C.θ n δ g z ≤ 1 := by unfold θ; split_ifs <;> simp [dist]

theorem dist_le (n δ g z) : F.dist (C.tip n) δ z ≤ C.θ n δ g z := by unfold θ; split_ifs <;> simp [dist]

theorem edgeGap_eq {n g z} {E : Finset Dˣ} (h : ∀ δ, F.addr (C.tip n) δ g ∈ C.U (C.tip n) → F.dist (C.tip n) δ z ≠ 1 → δ ∈ E) :
    F.edgeGap (C.tip n) (C.set n) g z = ∏ δ ∈ E, C.θ n δ g z := by
  rw [edgeGap, finprod_mem_def, finprod_eq_prod_of_mulSupport_subset (s := E)]; rfl
  rw [Set.mulSupport_mulIndicator]; exact fun δ m => h δ (C.subset n m.1) m.2

variable [Fintype V] [Fintype ι]

variable (σ) in
@[simps] def crossing : Crossing σ (V → Hs) (V → Γ) (V → G) ι Dˣ where
  r n := F.edgeGap (C.tip n) (C.set n)
  θ := C.θ
  meets n n' := C.tip n ≠ C.tip n'
  isWeight n := F.isWeight_edgeGap _ (C.measurable n) ((C.bears _).isCompact (C.subset n))
  isWeight_θ n δ := by classical exact .ite (F.measurable_addr _ δ (C.measurable n)) (Cuts.isWeight_gaps ..) (.const 1)
  invariant _ := F.edgeGap_smul _ _
  le n δ g z := by
    classical
    rw [C.edgeGap_eq (E := insert δ (F.finite_mulSupport _ (C.bears (C.tip n)).bounded g z).toFinset) fun _ a b =>
      mem_insert_of_mem ((Set.Finite.mem_toFinset _).2 ⟨a, b⟩)]
    exact (prod_le_prod_of_subset_of_le_one (s := {δ}) (by simp) fun _ _ _ => C.θ_le_one ..).trans (by simp)
  le_one _ _ _ := (F.edgeGap_eq ..).trans_le (graphGap_le_one ..)
  probe R Z c := by
    classical
    obtain ⟨E, ⟨δ₀⟩, e⟩ : ∃ E : Finset Dˣ, Nonempty E ∧ ∀ g ∈ Z, ∀ z ∈ region _ R, ∀ n, F.edgeGap (C.tip n) (C.set n) g z = ∏ δ : E, C.θ n δ g z := by
      choose E h using fun v => F.finite_dist v (C.bears v).bounded c R
      exact ⟨insert 1 (univ.biUnion E), ⟨1, by simp⟩, fun g a z b n => (C.edgeGap_eq fun δ x y =>
        mem_insert_of_mem (mem_biUnion.2 ⟨_, mem_univ _, h _ g a z b δ x y⟩)).trans (prod_coe_sort ..).symm⟩
    obtain ⟨R', ε, p, probe⟩ := F.exists_polydiscMap_forest C.tip R
    have : ∀ᶠ η in 𝓝[>] 0, ∀ v (δ δ' : E), ∀ g z, F.addr v δ g ∈ C.U v → F.addr v δ' g ∈ C.U v → F.dist v δ z < η → F.dist v δ' z < η → δ = δ' := by
      simp only [eventually_all]; intro v δ δ'
      by_cases! h : ∀ g, F.addr v δ g ∈ C.U v → F.addr v δ' g ∈ C.U v → δ = δ'
      · exact .of_forall fun _ g _ a b _ _ => h g a b
      obtain ⟨g, a, b, n⟩ := h
      obtain ⟨η, p, l⟩ := (C.bears v).apart g a b (Subtype.coe_ne_coe.2 n)
      filter_upwards [Ioo_mem_nhdsGT p] with x m _ z _ _ a b
      exact (((l z).trans (gap_triangle _ (z v) _)).not_gt ((max_lt a (by rwa [gap_comm])).trans m.2)).elim
    obtain ⟨η, sep, η₀, η₁⟩ := (this.and (Ioo_mem_nhdsGT (lt_min p one_pos))).exists
    obtain ⟨η₁, η₂⟩ := lt_min_iff.1 η₁
    refine ⟨R', (η ^ (#E + 1))⁻¹, E, fun g a z b => ?_⟩
    have act {n δ} (l : C.θ n δ g z < η) : F.addr (C.tip n) δ g ∈ C.set n := by_contra fun h => l.not_gt (by simpa [θ, h])
    have uniq {n n'} {δ δ' : E} (e : C.tip n = C.tip n') (l : C.θ n δ g z < η) (k : C.θ n' δ' g z < η) : δ = δ' :=
      sep _ δ δ' g z (C.subset _ (act l)) (e ▸ C.subset _ (act k)) ((C.dist_le ..).trans_lt l) (e ▸ (C.dist_le ..).trans_lt k)
    have : Nonempty E := ⟨δ₀⟩
    choose δ min using fun n => Finite.exists_min fun δ : E => C.θ n δ g z
    have this (x : ℝ≥0) : ∃ t : Cl, ‖t‖₊ ≤ 1 ∧ η * ‖t‖₊ ≤ x ∧ (x < η → x ≤ ε * ‖t‖₊) ∧ (η ≤ x → t = 1) := by
      obtain l | l := le_or_gt η x; exact ⟨1, by simp [l, l.not_gt]⟩
      obtain rfl | q := eq_zero_or_pos x; exact ⟨0, by simp [η₀.ne']⟩
      obtain ⟨t, a, b⟩ := exists_nnnorm_between (div_lt_div_of_pos_left q η₀ η₁)
      exact ⟨t, b.le.trans ((div_le_one η₀).2 l.le), (le_div_iff₀' η₀).1 b.le, fun _ => (div_le_iff₀' p).1 a.le, by simp [l.not_ge]⟩
    choose t t₀ t₁ t₂ t₃ using fun n => this (C.θ n (δ n) g z)
    have inj : Set.InjOn C.tip ({n | C.θ n (δ n) g z < η} : Finset ι) := by
      simp only [coe_filter_univ]; exact fun n l n' k e => C.eq e (act l) (by rw [uniq e l k, e]; exact act k)
    obtain ⟨φ, pr, φz, lie⟩ := probe z b t t₀ (δ ·) _ inj fun n m => (C.dist_le ..).trans (t₂ n (mem_filter.1 m).2)
    refine ⟨_, δ, φ, inj.pairwise_ne, pr, fun t m => ⟨(lie t m).1, fun n k => ?_⟩, t, t₀, φz, fun n => ?_, by simpa⟩
    · simpa [θ, act (mem_filter.1 k).2] using (lie t m).2 n k
    grw [le_inv_mul_iff₀ (by positivity), e g a z b, ← prod_erase_mul _ _ (mem_univ (δ n)), ← t₁, pow_succ, mul_assoc,
      ← pow_card_le_prod _ _ η fun x m => not_lt.1 fun l => ne_of_mem_erase m (uniq rfl l ((min n x).trans_lt l))]
    exact mul_le_mul_left (pow_le_pow_right_of_le_one' η₂.le (by simp)) _

theorem isNef (a : ι → ℕ) {M : V → ℕ} (l : ∀ n, a n ≤ M (C.tip n)) :
    IsNef fun (_ : σ) g z => (∏ v, F.twist v z ^ (graphCostWidth * C.m v * M v)) * ∏ n, F.edgeGap (C.tip n) (C.set n) g z ^ a n := by
  classical
  have sub {v} {S : Finset ι} (h : ∀ n ∈ S, C.tip n = v) : ⋃ n ∈ S, C.set n ⊆ C.U v := Set.iUnion₂_subset fun n m => h n m ▸ C.subset n
  have e {v} {S : Finset ι} (h : ∀ n ∈ S, C.tip n = v) (g z) : F.edgeGap v (⋃ n ∈ S, C.set n) g z = ∏ n ∈ S, F.edgeGap (C.tip n) (C.set n) g z := by
    induction S using Finset.induction with
    | empty => simp [edgeGap]
    | insert n S m ih =>
      obtain ⟨rfl, h⟩ := (forall_mem_insert ..).1 h
      rw [set_biUnion_insert, prod_insert m, (C.bears _).edgeGap_union (C.subset n) (sub h), ih h]
      exact Set.disjoint_iUnion₂_right.2 fun k o => Set.disjoint_left.2 fun u a b => m (C.eq (h k o) b a ▸ o)
  convert IsNef.prod (s := univ) fun v _ => IsNef.prod (s := range (M v)) fun k _ => (C.bears v).isNef (σ := σ)
    (measurableSet_biUnion {n | C.tip n = v ∧ k < a n} fun n _ => C.measurable n) (sub (by grind)) using 4 with _ g z
  rw [← prod_fiberwise (ι := ι) univ C.tip, ← prod_mul_distrib]
  refine prod_congr rfl fun v _ => ?_
  simp (disch := grind) only [e, prod_mul_distrib]
  rw [prod_comm' (t' := {n | C.tip n = v}) (s' := fun n => range (a n)) (by grind)]; simp [pow_mul]

theorem room {p W : V → ℝ} (o : 0 ≤ p) (h : ∀ v, graphCostWidth * F.load (fun v => C.m v * p v) v < W v) :
    (C.crossing σ).Room (.pi fun _ => polarisation) (piWeight fun v => metric (W v)) fun n => p (C.tip n) := fun w q => by
  let N := F.load fun v => graphCostWidth * C.m v * ⌊p v / w⌋₊
  have l (v) : N v * w < W v := (h v).trans_le' (by
    have this (v) := (le_div_iff₀ q).1 (Nat.floor_le (div_nonneg (o v) q.le))
    simp only [N, load, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, add_mul, mul_add, sum_mul, mul_sum, mul_assoc]; gcongr <;> apply this)
  refine ⟨_, _, .pi fun v => isWide_metric (sub_pos.2 (l v)), ?_, fun a l => C.isNef a (M := fun v => ⌊p v / w⌋₊) l⟩
  filter_upwards [eventually_all.2 fun v => eventually_exponent_eq_add_sub (by positivity) (l v).le, eventually_all.2 fun v => eventually_exponent_nat_mul (N v) w] with i a b g z
  simp only [prod_twist, piWeight, metric, a, b, ← prod_pow, ← prod_mul_distrib]; exact prod_congr rfl fun _ _ => by ring

variable {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {L : Label K (V → Hs) (V → Γ) (V → G)} {s : L.Fun}

theorem locally [Nonempty κ] {c : κ → V → Gt → ℝ} {a : κ → ι → ℝ} (l : ∀ k n, ∀ u ∈ C.set n, a k n ≤ c k (C.tip n) u) (e : L.only .univ s = s)
    (h : F.Locally L.toCuts c s) : (C.crossing σ).Locally L a s := by
  classical
  intro S δ β inj pos b
  replace inj : Set.InjOn C.tip S := Set.injOn_iff_pairwise_ne.2 inj
  obtain ⟨n₀, m₀, -⟩ := b Classical.ofNonempty
  have : Nonempty ι := ⟨n₀⟩
  obtain ⟨inv, left⟩ : ∃ f : V → ι, ∀ n ∈ S, f (C.tip n) = n := ⟨_, inj.leftInvOn_invFunOn⟩
  let Z := ⋂ n ∈ S, F.addr (C.tip n) (δ n) ⁻¹' C.set n
  have m : MeasurableSet Z := S.measurableSet_biInter fun n _ => F.measurable_addr _ _ (C.measurable n)
  rw [← e, ← Z.union_compl_self, Cuts.only_union m m.compl disjoint_compl_right, LinearMap.add_apply]
  apply add_mem
  · refine AddSubmonoid.closure_mono ?_ (h (S.image C.tip) (δ ∘ inv) (β ∘ inv) Z m (by simpa +contextual [left]) fun g z k =>
      let ⟨n, m, b⟩ := b k; ⟨_, mem_image_of_mem _ m, by simpa [left n m] using b.trans (l k n _ (Set.mem_iInter₂.1 z n m))⟩)
    rintro s ⟨_, im, ne, h⟩
    obtain ⟨U, sub, rfl⟩ := subset_image_iff.1 im
    rw [sum_image (inj.mono sub), sum_congr rfl (f := fun n => (β ∘ inv) (C.tip n)) (g := β) fun n m => congrArg β (left n (sub m))] at h
    refine ⟨U, sub, by simpa using ne, h.mono fun g z => ?_⟩
    simp only [sup_image]; exact sup_mono_fun fun n m => by simpa [left n (sub m)] using C.dist_le ..
  obtain ⟨b, l⟩ := Cuts.exists_le e
  refine AddSubmonoid.subset_closure ⟨S, le_rfl, ⟨n₀, m₀⟩, _, (isMetric_stair b).1, l.only m.compl fun _ => .of_forall fun i g h z _ => ?_⟩
  obtain ⟨n, m, h⟩ : ∃ n ∈ S, F.addr (C.tip n) (δ n) g ∉ C.set n := by simpa [Z] using h.1
  exact le_mul_of_one_le_right' (one_le_pow₀ (le_sup_of_le m (by simp [θ, h])))

end Classes

end SteinbergRankThree.Lam.Forest
