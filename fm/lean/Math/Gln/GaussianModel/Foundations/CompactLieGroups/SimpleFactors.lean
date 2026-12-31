import Gln.GaussianModel.Foundations.CompactLieGroups.SubgroupChains

noncomputable section
namespace GaussianFoundations.Lie
open Filter Topology Function Subgroup
open scoped RealInnerProductSpace
variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

instance isClosed_center [IsTopologicalGroup G] [T2Space G] : IsClosed (center G : Set G) :=
  centralizer_univ (G := G) ▸ Set.isClosed_centralizer _

def equivOfBijective [CompactSpace G] [T2Space H] (f : G →* H) (c : Continuous f) (b : Bijective f) : G ≃ₜ* H :=
  .mk' (c.homeoOfEquivCompactToT2 (f := .ofBijective f b)) f.map_mul

variable [IsTopologicalGroup G]

instance normal_component : (connectedComponentOfOne G).Normal := ⟨fun n m g => by
  have := (IsTopologicalGroup.continuous_conj g).mapsTo_connectedComponent 1 m
  rwa [mul_one, mul_inv_cancel] at this⟩

theorem component_eq_top : connectedComponentOfOne G = ⊤ ↔ ConnectedSpace G :=
  coe_eq_univ.symm.trans ⟨fun h => connectedSpace_iff_connectedComponent.2 ⟨1, h⟩, fun _ => PreconnectedSpace.connectedComponent_eq_univ 1⟩

theorem isSemisimple_iff [ConnectedSpace G] : IsSemisimple G ↔ Finite (center G) :=
  (centerCongr ((MulEquiv.subgroupCongr (component_eq_top.2 ‹_›)).trans topEquiv)).toEquiv.finite_iff

theorem isSemisimple_of_center [ConnectedSpace G] (h : center G = ⊥) : IsSemisimple G := isSemisimple_iff.2 (h ▸ inferInstance)
theorem isSemisimple_of_finite [Finite G] : IsSemisimple G := Subtype.finite

variable [T2Space G]

theorem IsSimple.center_eq_bot (h : IsSimple G) : center G = ⊥ := (h.normal _ inferInstance inferInstance).resolve_right fun e =>
  have ⟨a, b, n⟩ := h.noncomm
  n (mem_center_iff.1 (e ▸ mem_top b) a)

variable [CompactSpace G] [IsLie G]

theorem IsSimple.finite_or_connected (h : IsSimple G) : Finite G ∨ ConnectedSpace G :=
  (h.normal _ normal_component isClosed_connectedComponent).imp
    (fun e => QuotientGroup.quotientBot.toEquiv.finite_iff.1 (e ▸ finite_components)) component_eq_top.1

theorem IsSimple.isSemisimple (h : IsSimple G) : IsSemisimple G :=
  h.finite_or_connected.elim (fun _ => isSemisimple_of_finite) fun _ => isSemisimple_of_center h.center_eq_bot

theorem Ad_eq_of_orthogonal {N : Subgroup G} [h : N.Normal] (k : IsClosed (N : Set G)) {n : G} (m : n ∈ N) {X : Alg G}
    (x : X ∈ (subAlg N).toSubmoduleᗮ) : Ad n X = X := by
  have c : Continuous (QuotientGroup.mk' N) := QuotientGroup.continuous_mk
  have : dmap _ c (Ad n X - X) = 0 := by simp [differential_Ad, (QuotientGroup.eq_one_iff n).2 m]
  have y : Ad n X - X ∈ subAlg N := (mem_subAlg k).2 (by simpa using (differential_eq_iff _ c).1 this)
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), inner_sub_right, x _ y, ← inner_Ad n⁻¹, Ad_inv_Ad,
    x _ (Ad_mem_subAlg k (fun s m => h.conj_mem s m _) y), sub_zero]

variable [ConnectedSpace G]

theorem mem_center_iff_Ad {g : G} : g ∈ center G ↔ ∀ X, Ad g X = X := by
  refine ⟨fun h X => Ad_eq_iff.2 fun _ => h.comm _, fun h => centralizer_eq_top_iff_subset.1 (eq_top_of_Exp_mem fun X => ?_) (Set.mem_singleton g)⟩
  simpa [mem_centralizer_singleton_iff] using (Ad_eq_iff.1 (h X) 1).eq.symm

theorem Ad_eq_of_lie {Y : Alg G} (h : ∀ X : Alg G, ⁅Y, X⁆ = 0) (g : G) : Ad g Y = Y :=
  Ad_eq_iff.2 fun t => mem_center_iff.1 (mem_center_iff_Ad.2 fun X => lie_eq_zero_iff.1 (h X) t) g

variable (G) in
theorem center_quotient_center : center (G ⧸ center G) = ⊥ := by
  refine (eq_bot_iff_forall _).2 (QuotientGroup.forall_mk.2 fun g h => (QuotientGroup.eq_one_iff g).2 (mem_center_iff_Ad.2 fun X => ?_))
  have e (a : G) (Z : Alg G) : Ad (g * a * g⁻¹) Z = Ad a Z := by
    have : (a : G ⧸ center G) = (g * a * g⁻¹ : G) := by simp [← mem_center_iff.1 h a]
    simpa only [← Ad_mul, mul_inv_cancel_left] using congr(Ad a $(mem_center_iff_Ad.1 (QuotientGroup.eq.1 this) Z))
  have (Z : Alg G) : ⁅Ad g X - X, Z⁆ = 0 := by
    rw [sub_lie, sub_eq_zero]
    exact (hasDerivAt_Ad _ Z).unique (by simpa only [← map_smul, Exp_Ad, e] using hasDerivAt_Ad X Z)
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), inner_sub_right, ← inner_Ad g _ X, Ad_eq_of_lie this, sub_self]

theorem sup_centralizer (N : Subgroup G) [N.Normal] (k : IsClosed (N : Set G)) : N ⊔ centralizer N = ⊤ := eq_top_of_Exp_mem fun Z => by
  obtain ⟨X, x, Y, y, rfl⟩ := (subAlg N).toSubmodule.exists_add_mem_mem_orthogonal Z
  rw [Exp_add (lie_eq_zero_iff.2 fun t => Ad_eq_of_orthogonal k ((mem_subAlg k).1 x t) y)]
  exact mul_mem_sup (Exp_mem k x) fun n m => by simpa using (Ad_eq_iff.1 (Ad_eq_of_orthogonal k m y) 1).eq

theorem exists_split (z : center G = ⊥) (N : Subgroup G) [N.Normal] (k : IsClosed (N : Set G)) :
    ∃ e : N × centralizer (N : Set G) ≃ₜ* G, ∀ x, e x = x.1 * x.2 := by
  have : CompactSpace N := isCompact_iff_compactSpace.1 k.isCompact
  have : CompactSpace (centralizer (N : Set G)) := isCompact_iff_compactSpace.1 (Set.isClosed_centralizer _).isCompact
  refine ⟨equivOfBijective (N.subtype.noncommCoprod (centralizer (N : Set G)).subtype fun n c => c.2 n n.2)
    (continuous_fst.subtype_val.mul continuous_snd.subtype_val) ⟨mul_injective_of_disjoint (disjoint_def.2 fun {g} n c => ?_), fun g => ?_⟩, fun _ => rfl⟩
  · refine z.le (centralizer_eq_top_iff_subset.1 (top_unique ((sup_centralizer N k).ge.trans (sup_le ?_ ?_))) (Set.mem_singleton g))
    · exact fun a m => mem_centralizer_singleton_iff.2 (c a m)
    · exact centralizer_le (Set.singleton_subset_iff.2 n)
  · obtain ⟨a, x, b, y, e⟩ := mem_sup_of_normal_left.1 ((sup_centralizer N k).ge (mem_top g))
    exact ⟨(⟨a, x⟩, ⟨b, y⟩), e⟩

theorem finrank_Alg_lt (N : Subgroup G) [CompactSpace N] (n : N ≠ ⊤) : Module.finrank ℝ (Alg N) < Module.finrank ℝ (Alg G) := by
  have c : Continuous N.subtype := continuous_subtype_val
  rw [← LinearMap.finrank_range_of_inj (f := (dmap _ c).toLinearMap) (differential_injective _ c N.subtype_injective)]
  refine Submodule.finrank_lt fun h => n (eq_top_of_Exp_mem fun X => ?_)
  obtain ⟨Y, rfl : dmap _ c Y = X⟩ := LinearMap.range_eq_top.1 h X
  rw [Exp_differential]; exact (Exp Y).2

structure SimpleGrp where
  G : Type
  [group : Group G]
  [top : TopologicalSpace G]
  [cont : IsTopologicalGroup G]
  [compact : CompactSpace G]
  [t2 : T2Space G]
  [lie : IsLie G]
  simple : IsSimple G
attribute [instance] SimpleGrp.group SimpleGrp.top SimpleGrp.cont SimpleGrp.compact SimpleGrp.t2 SimpleGrp.lie

theorem exists_prod_simple (z : center G = ⊥) : ∃ (ι : Type) (_ : Finite ι) (S : ι → SimpleGrp), Nonempty (G ≃ₜ* ∀ i, (S i).G) := by
  induction d : Module.finrank ℝ (Alg G) using Nat.strong_induction_on generalizing G with | _ n ih
  by_cases s : IsSimple G
  · exact ⟨Unit, inferInstance, fun _ => ⟨G, s⟩, ⟨.mk' (Homeomorph.funUnique Unit G).symm fun _ _ => rfl⟩⟩
  by_cases! a : ∀ a b : G, a * b = b * a
  · have : Unique G := ⟨⟨1⟩, fun g => z.le (mem_center_iff.2 (a · g))⟩
    exact ⟨Empty, inferInstance, Empty.elim, ⟨.ofUnique⟩⟩
  obtain ⟨N, _, k, b, t⟩ : ∃ N : Subgroup G, N.Normal ∧ IsClosed (N : Set G) ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
    by_contra! h; exact s ⟨a, fun N n k => or_iff_not_imp_left.2 (h N n k)⟩
  obtain ⟨e, -⟩ := exists_split z N k
  have t' : centralizer (N : Set G) ≠ ⊤ := fun h => b (bot_unique (z ▸ centralizer_eq_top_iff_subset.1 h))
  have k' : IsClosed (centralizer (N : Set G) : Set G) := Set.isClosed_centralizer _
  generalize centralizer (N : Set G) = C at e t' k'
  have : CompactSpace N := isCompact_iff_compactSpace.1 k.isCompact
  have : CompactSpace C := isCompact_iff_compactSpace.1 k'.isCompact
  have : ConnectedSpace N := (Prod.fst_surjective.comp e.symm.surjective).connectedSpace e.symm.continuous.fst
  have : ConnectedSpace C := (Prod.snd_surjective.comp e.symm.surjective).connectedSpace e.symm.continuous.snd
  have z' : center (N × C) = ⊥ := by rw [← card_eq_one] at z ⊢; exact (Nat.card_congr (centerCongr e.toMulEquiv).toEquiv).trans z
  rw [Subgroup.center_prod, prod_eq_bot_iff] at z'
  obtain ⟨ι, _, S, ⟨f⟩⟩ := ih _ (d ▸ finrank_Alg_lt N t) z'.1 rfl
  obtain ⟨κ, _, T, ⟨g⟩⟩ := ih _ (d ▸ finrank_Alg_lt C t') z'.2 rfl
  let p : N × C ≃ₜ* (∀ i, (S i).G) × ∀ i, (T i).G := .mk' (f.toHomeomorph.prodCongr g.toHomeomorph) (f.toMulEquiv.prodCongr g.toMulEquiv).map_mul
  exact ⟨ι ⊕ κ, inferInstance, Sum.elim S T,
    ⟨(e.symm.trans p).trans (.symm (.mk' (Homeomorph.sumPiEquivProdPi ι κ fun i => (Sum.elim S T i).G) fun _ _ => rfl))⟩⟩

variable (G)

instance connected_quotient {G : Type*} [Group G] [TopologicalSpace G] [ConnectedSpace G] (N : Subgroup G) : ConnectedSpace (G ⧸ N) :=
  QuotientGroup.mk_surjective.connectedSpace QuotientGroup.continuous_mk

theorem isSemisimple_quotient_center : IsSemisimple (G ⧸ center G) := isSemisimple_of_center (center_quotient_center G)

theorem quotient_center_prod_simple : ∃ (ι : Type) (_ : Finite ι) (S : ι → SimpleGrp), Nonempty (G ⧸ center G ≃ₜ* ∀ i, (S i).G) :=
  exists_prod_simple (center_quotient_center G)

end GaussianFoundations.Lie
