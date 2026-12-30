import Gln.GaussianModel.SteinbergRankThree.Labels.Approximate.LeafField
import Gln.GaussianModel.SteinbergRankThree.Labels.Approximate.Copies
import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.MeromorphicAction

namespace SteinbergRankThree.Near
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Filter Topology

variable [Datum] {σ : Scale} {κ P : Type} [Finite κ] [Leaf P] {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]
  {Γ : Type} [Group Γ] [MulAction Γ P] [LeafAction P Γ] {S : Set Site} {ε : ℝ}

theorem exists_formula (Y : (field P K).lin.Sub κ) (γ : Γ) (c : S.Countable) (p : 0 < ε) : ∃ F : Formula κ P K, Disjoint S F.chart.sites ∧
    dist (germ F) ((field P K).incl Y) < ε ∧ dist (germ (F.comp (isProjection P γ))) ((field P K).incl (shift P K γ Y)) < ε := by
  obtain ⟨A, a, l⟩ := exists_element Y (half_pos p)
  obtain ⟨ρ, r⟩ := exists_region_point P
  obtain ⟨ρ', m⟩ := exists_mapsTo_region (LeafAction.isFn (P := P) γ) ρ
  obtain ⟨F, d, h⟩ := a S c (ρ ⊔ ρ') _ (half_pos p)
  have key {F : Formula κ P K} {A Y} (a : IsSlow A) (l : dist (element A) Y < ε / 2) (h : ∀ z ∈ region P ρ, dist (F.value z) (A z) ≤ ε / 2) :
      dist (germ F) ((field P K).incl Y) < ε := by
    have := hasLim a
    rw [← (field P K).incl.dist_eq, incl_element a] at l
    linarith [dist_ultralimit_le (r.mono h), dist_triangle (germ F) (ulim (point P) A) ((field P K).incl Y)]
  exact ⟨F, d, key a l fun z k => h z (region_mono le_sup_left k), key (a.comp (isProjection P γ)) (by rwa [← shift_element γ a, Emb.dist_eq])
    fun z k => by simpa using h _ (region_mono le_sup_right (m z k))⟩

def Acts (c : (field P K).lin.Map Unit Unit) (a : Thick σ P → K.Map Unit Unit) : Prop := Rep ((field P K).incl c.graph) fun p => (a p).graph

variable (Γ) in
include Γ in
theorem exists_acts (c : (field P K).lin.Map Unit Unit) : ∃ a, Acts c a ∧ ∀ᶠ S in Site.large, ∀ p, On (S ∪ p.R.sites) (a p).graph := by
  obtain ⟨X, x, S, s, o⟩ := exists_rep fun S s ε p => (exists_formula c.graph (1 : Γ) s p).imp fun _ h => ⟨h.1, h.2.1⟩
  obtain ⟨u, i, n⟩ := Site.exists_new ℕ s
  have (p : Thick σ P) : ∃ a : K.Map Unit Unit, On (S ∪ p.R.sites ∪ Set.range u) a.graph ∧ exc a.graph (X p) ≤ exc ⊤ ((X p).map .fst) := by
    obtain ⟨a, -, l⟩ := rich_top.exists_map_near_rel (R := X p) trivial
    obtain ⟨U, c, k⟩ := exists_on a.graph
    obtain ⟨g, f, m⟩ := exists_perm_into (T := Set.range u) (s.union p.R.sites.countable_toSet) c
      (((Set.infinite_range_of_injective i).sdiff p.R.sites.finite_toSet).mono (by grind))
    refine ⟨(perm g).onMap a, by simpa using On.mono (On.image k g) m, ?_⟩
    rwa [← (perm g).excess_hom_eq, On.fixed (o p) f, Hom.map_graph] at l
  choose a k l using this
  refine ⟨a, x.congr (squeeze_zero (g := fun p => 2 * (1 - rk ((X p).map .fst)) + rk (X p) - 1) (fun _ => dist_nonneg) (fun p => ?_) ?_),
    (Site.eventually_subset (s.union (Set.countable_range u))).mono fun T t p => On.mono (k p) (by grind)⟩
  · simpa [dist_eq_two_mul_excess, excess_of_ge₂ le_top] using l p
  · simpa using ((((x.map .fst).tendsto_rk.const_sub 1).const_mul 2).add x.tendsto_rk).sub_const 1

namespace Acts
variable {c d : (field P K).lin.Map Unit Unit} {a b : Thick σ P → K.Map Unit Unit}

theorem const (a : K.Map Unit Unit) : Acts ((constants P K).onMap a) fun _ => a := by
  rw [Acts, ← Hom.map_graph, incl_constants]; exact .const _

theorem one : Acts (1 : (field P K).lin.Map Unit Unit) fun _ => 1 := by simpa using const (P := P) (1 : K.Map Unit Unit)

theorem mul (h : Acts c a) (k : Acts d b) : Acts (c * d) fun p => a p * b p := by
  simpa only [Acts, Lin.Map.mul_eq_comp, Lin.Map.graph_comp, Hom.map_relComp] using Rep.relComp h k

theorem eventually (h : Acts c a) (k : Acts d b) (l : rk (c - d).range < ε) : ∀ᶠ p in thick P K, rk (a p - b p).range ≤ ε :=
  ((Rep.tendsto_dist h k).eventually_le_const (u := 2 * ε) (by rw [Emb.dist_eq, Lin.Map.dist_graph]; linarith)).mono fun p l => by
    simpa [Lin.Map.dist_graph] using l

theorem shift (h : Acts c a) (γ : Γ) : Acts ((shift P K γ).onMap c) fun p => p.pull K γ * a (p.shift γ) * (p.shift γ).pull K γ⁻¹ := by
  intro S s ε pos
  obtain ⟨T, t, o⟩ := exists_on ((field P K).incl c.graph)
  obtain ⟨F, d, l, l'⟩ := exists_formula (ε := ε / 5) c.graph γ (s.union t) (by positivity)
  obtain ⟨G, g, k, e⟩ := h T t (ε / 5) (by positivity)
  rw [Set.disjoint_union_left] at d
  refine ⟨F.comp (isProjection P γ), by simpa using d.1, by rw [← Hom.map_graph]; linarith, ?_⟩
  filter_upwards [(tendsto_shift γ).eventually (e.and (eventually_near t o d.2 g l k)), eventually_pull γ, eventually_chart_one, eventually_within F]
    with p ⟨e, n⟩ ⟨u, v⟩ one w
  have i : IsUnit (p.pull K γ) := ⟨⟨_, _, u, v⟩, rfl⟩
  rw [Formula.jets_comp _ one w (LeafAction.isFn γ) (LeafAction.isFn γ⁻¹) (by simp), ← Thick.pull,
    ← Formula.turn_graph (f := a (p.shift γ)) (f' := _ * _ * _) u (by rw [mul_assoc, v, mul_one]), dist_turn (Formula.isPacking_of_isUnit i)]
  exact ((dist_triangle ..).trans_lt (add_lt_add n e)).trans_eq (by ring)

theorem tame (h : Acts c a) {n : ℕ} (p : 0 < n) : ∀ᶠ S : Set Site in Site.large, ∀ᶠ t in atTop, ∀ R : Chart fun i => Jet P (t * σ.N i),
    ordMap K R (fun _ => 1) = 1 → Disjoint S R.sites → NearTame n (1 / n) R S fun z => a ⟨t, R, z⟩ := by
  obtain ⟨δ, pos, k⟩ := Formula.eventually_tame (P := P) (K := K) p
  obtain ⟨F, -, l, e⟩ := h ∅ (by simp) δ pos
  obtain ⟨T, t, w⟩ := F.exists_within
  have r : 1 - δ < rk (germ (F.map .fst)) := by
    have := (dist_map_le .fst (germ F) ((field P K).incl c.graph)).trans_lt l
    rw [Hom.map_graph, Lin.Map.graph_total, dist_of_le le_top] at this
    rw [germ, funext fun z => F.value_map (z := z) .fst, ultralimit_map₂, sub_lt_comm]; simpa using this
  filter_upwards [Site.eventually_subset t, eventually_thick.1 e] with S s e
  filter_upwards [k F (((tendsto_value (F.map .fst)).eventually_const_le r).mono fun _ h => by rwa [Formula.value_map] at h), e n] with t k e R o d
  exact @k R S (fun z => a ⟨t, R, z⟩) o (w.mono s) d fun z m => (dist_comm ..).trans_le (e R o d z m).le

end Acts
end SteinbergRankThree.Near
