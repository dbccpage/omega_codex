import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Stars.NormalCrossings
import Gln.GaussianModel.SteinbergRankThree.Lamination.Forests.Main

noncomputable section

namespace SteinbergRankThree.Lam.Forest

open GaussianFoundations Maass RankTwoForms Half Forests Function Finset Filter Topology
open scoped NNReal

variable [Datum] {σ : Scale} {V ι κ : Type} [Fintype V] [DecidableEq V] {F : Forest V} {ρ τ : σ → (V → G) → (V → Hs) → ℝ≥0}

variable (F) in
theorem exists_cube_map_fixing {α : Type*} (f : (V → Hs) → α) (tip : ι → V) (R) : ∃ R', ∃ ε > 0, ∀ z ∈ region _ R, ∀ t₀ ∈ cube ι, ∀ (δ : ι → Dˣ) (S : Finset ι),
    Set.InjOn tip S → (∀ n ∈ S, F.dist (tip n) (δ n) z ≤ ε * ‖t₀ n‖₊) → (∀ n ∈ S, ∀ z y, f (update z (tip n) y) = f z) →
      ∃ φ, (∀ t, f (φ t) = f z) ∧ IsAnalyticPolydiscMap φ ∧ φ t₀ = z ∧ ∀ t ∈ cube ι, φ t ∈ region _ R' ∧ ∀ n ∈ S, F.dist (tip n) (δ n) (φ t) ≤ ‖t n‖₊ := by
  classical
  obtain ⟨R', -, reg⟩ := exists_region_of_gap R
  obtain ⟨η, l, ε, p, step⟩ := Forests.exists_polydiscMap_through (ι := ι) R
  refine ⟨R', ε, p, fun z m t₀ c δ S inj near same => ?_⟩
  suffices ∃ φ : _ → V → Hs, (∀ t, f (φ t) = f z) ∧ (∀ v, IsAnalyticPolydiscMap (φ · v) ∧ φ t₀ v = z v ∧ ∀ t ∈ cube ι, gap (φ t v) (z v) ≤ η) ∧
      ∀ n ∈ S, ∀ t ∈ cube ι, F.dist (tip n) (δ n) (φ t) ≤ ‖t n‖₊ from this.imp fun φ ⟨s, a, b⟩ => ⟨s, .pi fun v => (a v).1, funext fun v => (a v).2.1,
    fun t k => ⟨mem_region_pi.2 fun v => reg _ _ (mem_region_pi.1 m v) (((a v).2.2 t k).trans_lt l).ne, fun n m => b n m t k⟩⟩
  induction S using induction_on_max_value (fun n => F.depth (tip n)) with
  | empty => exact ⟨fun _ => z, fun _ => rfl, fun v => ⟨.const _, rfl, by simp [gap_eq_zero.2]⟩, by simp⟩
  | insert n S new max ih =>
    obtain ⟨φ, s, a, b⟩ := ih (inj.mono (by simp)) (fun k m => near k (by simp [m])) fun k m => same k (by simp [m])
    have e : φ t₀ = z := funext fun v => (a v).2.1
    obtain ⟨ψ, x, y, w⟩ := step _ (mem_region_pi.1 m (tip n)) t₀ c n (fun t => F.base (tip n) (δ n) (φ t))
      (IsAnalyticPolydiscMap.comp (φ := fun t => (F.up (tip n)).elim (φ t) Prod.snd) (ψ := fun z : Hs => unitMat (δ n) • z)
        (by cases F.up (tip n); exacts [(a _).1, .const _]) (Hs.isFn_smul isFn_id _))
      (fun t k => by simp only [e, base, gap_smul]; cases F.up (tip n); exacts [(a _).2.2 t k, by simp [gap_eq_zero.2]]) (by rw [e]; exact near n (by simp))
    refine ⟨fun t => update (φ t) (tip n) (ψ t), fun t => (same n (by simp) ..).trans (s t), fun v => ?_,
      forall_mem_insert _ _ _ |>.2 ⟨fun t k => ?_, fun j m t k => ?_⟩⟩
    · obtain rfl | h := eq_or_ne v (tip n)
      · simpa using ⟨x, y, fun t k => (w t k).1⟩
      · simpa [h] using a v
    · simpa [dist, base_update] using (w t k).2
    · simpa [dist, F.base_update (max j m), inj.ne (x := j) (y := n) (by simp [m]) (by simp) (by grind)] using b j m t k

namespace Classes

variable (C : F.Classes ι)

def Rooted (ρ : σ → (V → G) → (V → Hs) → ℝ≥0) : Prop := ∀ n, (C.set n).Nonempty → ∀ i g z y, ρ i g (update z (C.tip n) y) = ρ i g z

variable [Fintype ι]

variable {C} in
theorem Rooted.across (same : C.Rooted ρ) : (C.crossing σ).Across ρ := fun R Z c => by
  classical
  obtain ⟨E, ⟨δ₀⟩, e⟩ : ∃ E : Finset Dˣ, Nonempty E ∧ ∀ g ∈ Z, ∀ z ∈ region _ R, ∀ n, F.edgeGap (C.tip n) (C.set n) g z = ∏ δ : E, C.θ n δ g z := by
    choose E h using fun v => F.finite_dist v (C.bears v).bounded c R
    exact ⟨insert 1 (univ.biUnion E), ⟨1, by simp⟩, fun g a z b n => (C.edgeGap_eq fun δ x y =>
      mem_insert_of_mem (mem_biUnion.2 ⟨_, mem_univ _, h _ g a z b δ x y⟩)).trans (prod_coe_sort ..).symm⟩
  obtain ⟨R', ε, p, probe⟩ := F.exists_cube_map_fixing (fun z i g => ρ i g z) C.tip R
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
  obtain ⟨φ, s, pr, φz, lie⟩ := probe z b t t₀ (δ ·) _ inj (fun n m => (C.dist_le ..).trans (t₂ n (mem_filter.1 m).2))
    fun n m z y => funext₂ fun i g => same n ⟨_, act (mem_filter.1 m).2⟩ i g z y
  refine ⟨_, δ, φ, fun i t => congrFun₂ (s t) i g, inj.pairwise_ne, pr, fun t m => ⟨(lie t m).1, fun n k => ?_⟩, t, t₀, φz, fun n => ?_, by simpa⟩
  · simpa [θ, act (mem_filter.1 k).2] using (lie t m).2 n k
  change _ ≤ _ * F.edgeGap _ _ g z
  grw [le_inv_mul_iff₀ (by positivity), e g a z b, ← prod_erase_mul _ _ (mem_univ (δ n)), ← t₁, pow_succ, mul_assoc,
    ← pow_card_le_prod _ _ η fun x m => not_lt.1 fun l => ne_of_mem_erase m (uniq rfl l ((min n x).trans_lt l))]
  exact mul_le_mul_left (pow_le_pow_right_of_le_one' η₂.le (by simp)) _

variable {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] (L : Label K (V → Hs) (V → Γ) (V → G))

def jet (n : ι) (δ : Dˣ) (t : ℝ) : L.End := L.only (F.addr (C.tip n) δ ⁻¹' C.set n) * L.along (C.tip n) (F.base (C.tip n) δ) t

variable {L} {s : L.Fun} {n : ι} {δ : Dˣ} {t : ℝ}

theorem jet_apply : C.jet L n δ t s = L.along (C.tip n) (F.base (C.tip n) δ) t (L.only (F.addr (C.tip n) δ ⁻¹' C.set n) s) :=
  Cuts.only_app _ (isOper_taylorAlong (.expo _) (F.exists_isGraph _ _).choose_spec.isFn) _

theorem sub_jet_mem (m : s ∈ L.inIdeal ρ) (w : IsWeight ρ) (e : (C.set n).Nonempty → ∀ i g z y, ρ i g (update z (C.tip n) y) = ρ i g z) (δ t) :
    s - C.jet L n δ t s ∈ L.inIdeal fun i g z => ρ i g z * C.θ n δ g z ^ expo t i := by
  obtain ⟨τ, a, l⟩ := m
  have k := F.measurable_addr (C.tip n) δ (C.measurable n)
  rw [jet, Module.End.mul_apply]; nth_rw 1 [← l.1]
  rw [← Set.compl_union_self, Cuts.only_union k.compl k disjoint_compl_left, LinearMap.add_apply, add_sub_assoc, ← map_sub]
  refine add_mem ⟨τ, a, l.only k.compl fun _ => .of_forall fun i g (m : _ ∉ C.set n ∧ _) z _ => by simp [θ, m.1]⟩ ?_
  obtain h | h := (C.set n).eq_empty_or_nonempty
  · simp [h]
  obtain ⟨τ, a, l⟩ := l.sub_along a w (e h) (F.exists_isGraph (C.tip n) δ).choose_spec.isFn t
  exact ⟨τ, a, l.only k fun _ => .of_forall fun i g (m : _ ∈ C.set n ∧ _) z _ => by simp [θ, m.1, dist]⟩

theorem jet_mem (m : s ∈ L.inIdeal ρ) (w : IsWeight ρ) (e : (C.set n).Nonempty → ∀ i g z y, ρ i g (update z (C.tip n) y) = ρ i g z) (δ t) :
    C.jet L n δ t s ∈ L.inIdeal ρ := (Submodule.sub_mem_iff_right _ m).1 <|
  L.inIdeal_mono (.of_forall fun _ _ _ => mul_le_of_le_one_right' (pow_le_one' (C.θ_le_one ..) _)) (C.sub_jet_mem m w e δ t)

theorem jet_eq_zero (m : s ∈ L.inIdeal fun i g z => C.θ n δ g z ^ expo t i) : C.jet L n δ t s = 0 :=
  let ⟨τ, a, l⟩ := m
  C.jet_apply.trans <| Cuts.Vanishes.along_eq_zero ⟨τ, a, l.only (F.measurable_addr _ δ (C.measurable n)) fun _ =>
    .of_forall fun i g (m : _ ∈ C.set n ∧ _) z _ => by simp [θ, m.1, dist]⟩ (F.exists_isGraph ..).choose_spec

theorem mem_of_ker {ψ} (e : L.only .univ s = s) (m : s ∈ F.ker L.toCuts (C.tip n) ψ) (l : ∀ u ∈ C.set n, t ≤ ψ u) :
    s ∈ L.inIdeal fun i g z => C.θ n δ g z ^ expo t i := by
  obtain ⟨b, k⟩ := Cuts.exists_le e
  simpa [jet_apply, mem_ker.1 m δ t _ (F.measurable_addr _ δ (C.measurable n)) fun _ => l _] using
    C.sub_jet_mem (s := s) (n := n) ⟨_, (isMetric_stair b).1, by simpa⟩ (.const 1) (by simp) δ t

variable {C}

theorem Rooted.mem_iSup (h : C.Rooted ρ) (w : IsWeight ρ) {S : Finset ι} (inj : Set.InjOn C.tip S) {δ : ι → Dˣ} {β : ι → ℝ} (a : s ∈ L.inIdeal ρ)
    (b : s ∈ ⨆ n ∈ S, L.inIdeal fun i g z => C.θ n (δ n) g z ^ expo (β n) i) :
    s ∈ ⨆ n ∈ S, L.inIdeal fun i g z => ρ i g z * C.θ n (δ n) g z ^ expo (β n) i := by
  classical
  induction S using induction_on_max_value (fun n => F.depth (C.tip n)) generalizing s with
  | empty => simpa using b
  | insert n S new max ih =>
    rw [Finset.iSup_insert] at b ⊢
    rw [← sub_add_cancel s (C.jet L n (δ n) (β n) s)]
    refine Submodule.add_mem_sup (C.sub_jet_mem a w (h n) ..) (ih (inj.mono (by simp)) (C.jet_mem a w (h n) ..) ?_)
    obtain ⟨x, u, y, v, rfl⟩ := Submodule.mem_sup.1 b
    obtain ⟨y, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum ..).1 v
    rw [map_add, C.jet_eq_zero u, zero_add, map_sum]
    refine Submodule.sum_mem_biSup fun k m => C.jet_mem (y k).2 (((C.crossing σ).isWeight_θ ..).power (.expo _)) (fun _ i g z y => ?_) _ _
    simp [θ, dist, F.base_update (max k m), inj.ne (x := k) (y := n) (by simp [m]) (by simp) (by grind)]

theorem Rooted.mem_beside (h : C.Rooted ρ) (w : IsWeight ρ) {j} {c : κ → V → Gt → ℝ} {a : κ → ι → ℝ} (l : ∀ k n, ∀ u ∈ C.set n, a k n ≤ c k (C.tip n) u)
    (m : s ∈ L.inIdeal ρ) (o : s ∈ ⨆ k, L.sections j ⊓ ⨅ v, F.ker L.toCuts v (c k v)) : s ∈ (C.crossing σ).beside L ρ a := by
  refine Crossing.mem_beside.2 fun S δ β inj b => h.mem_iSup w (Set.injOn_iff_pairwise_ne.2 inj) m ?_
  clear m
  induction o using Submodule.iSup_induction' with
  | zero => exact zero_mem _
  | add _ _ _ _ x y => exact add_mem x y
  | mem k s m =>
    obtain ⟨n, u, v⟩ := b k
    exact Submodule.mem_iSup_of_mem n <| Submodule.mem_iSup_of_mem u <|
      C.mem_of_ker (Label.mem_sections.1 m.1).1 ((Submodule.mem_iInf _).1 m.2 _) fun u x => v.trans (l k n u x)

end Classes

end SteinbergRankThree.Lam.Forest
