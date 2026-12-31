import Gln.GaussianModel.FormsAsCovers.RankModules.WildModules.LimitField.Defs
import Gln.GaussianModel.Foundations.Nullstellensatz.Spectral.Packings

noncomputable section
namespace FormsAsCovers.Labels.Degen
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub Filter Topology
open GaussianFoundations.Galois (SitedFieldEmbedding Free Good turn IsShift expressions)
open GaussianFoundations.Laurent.Op (mem_turn_graph isPacking_graph exists_unit turnEmb)
open GaussianFoundations.Nullstellensatz.Spectrum (Scalars rk_pow_of_free rk_free_pow)

variable {k N : Lin} [Sited N] {ι κ : Type} [Finite ι] [Finite κ] {R S : Set Site} {X : N.Sub ι}

theorem exists_conj {Z : N.Sub κ} {g} (i : Indep X Z) (i' : Indep (perm g X) Z) : ∃ h, perm h X = perm g X ∧ perm h Z = Z := by
  obtain ⟨S, x, z⟩ := i; obtain ⟨S', x', z'⟩ := i'
  obtain ⟨T, l, t, x⟩ := On.exists_countable (On.inter x (on_perm.1 x'))
  obtain ⟨U, m, u, z⟩ := On.exists_countable (On.inter z z')
  exact (Site.exists_glue₂ t u g 1 (by grind) (by simp; grind)).imp fun _ e => ⟨On.congr x e.1, On.fixed z e.2⟩

theorem turn_le {a : Op N} (h : Free a.graph) (i : Indep a.graph X) : turn a.graph X ≤ X := by
  let f : Mat ((Unit ⊕ Unit) × ι) ι := .pull (.inl (), ·)
  have e : (a.graph.tens X).map f = X := eq_of_le_of_rk_le (map_le_iff.2 fun x m => by simpa [f] using (mem_tens.1 m).2 _) <| by
    rw [rk_map_eq, h i, Op.rk_graph, one_mul]
    intro x m z
    simp [f, funext_iff, Tuples.mem_graph] at m z
    ext ⟨_ | _, i⟩ <;> simp [← m.1, z]
  intro w m
  obtain ⟨v, n, rfl⟩ := mem_turn_graph.1 m
  obtain ⟨x, k, rfl⟩ := Lin.Sub.mem_map.1 (e.ge n)
  simp [Tuples.mem_graph] at k
  simpa [f, k.1] using k.2.2 ()

omit [Sited N] in
theorem turn_unit (a : Op N) (X : N.Sub Unit) : turn a.graph X = img a X := by
  ext v; simp only [mem_turn_graph, mem_img]
  exact ⟨fun ⟨x, m, e⟩ => ⟨x (), m, congrFun e ()⟩, fun ⟨x, m, e⟩ => ⟨_, m, funext fun _ => e⟩⟩

theorem continuous_turn (Θ : N.Sub (Unit ⊕ Unit)) : Continuous (turn (ι := ι) Θ) := by unfold turn; fun_prop

theorem free_of_even [Sited k] {j : SitedFieldEmbedding k N} (h : Scalars j) (c : S.Countable) (even : ∀ Z : N.Sub Unit, On Sᶜ Z → rk (X ⊓ Z.pow ι) = rk X * rk Z) :
    Free X := by
  have unit {Z : N.Sub Unit} (i : Indep Z X) : rk (X ⊓ Z.pow ι) = rk X * rk Z := by
    obtain ⟨T, t, x⟩ := exists_on X
    obtain ⟨g, o⟩ := exists_on_compl (c.union t) Z
    obtain ⟨h, a, b⟩ := exists_conj i (On.indep o x (by grind))
    rw [← (perm h).rk_eq, Hom.map_inf, Lax.map_pow, a, b, even _ (On.mono o (by grind)), Emb.rk_eq]
  intro κ _ Y i
  cases isEmpty_or_nonempty κ
  · rw [le_antisymm (by simpa using rk_le_card Y) (rk_nonneg Y), mul_zero]; exact le_antisymm (by simpa using rk_le_card (X.tens Y)) (rk_nonneg _)
  obtain ⟨Φ, p, x, y⟩ := h.exists_packing κ X Y
  have f := h.freePacking p
  generalize j Φ = Ψ at f x y
  have e := f.rk_pack Y x.symm
  rw [← tens_comm, rk_reindex, ← rk_reindex (.prodPUnit ι), tens_unit, unit ((GaussianFoundations.Apart X).pack x.symm i.symm), ← f.packs.rk_unpack,
    f.packs.unpack_pack, rk_free_pow f.base y.base, ← tens_comm, rk_reindex,
    show X.tens (Y ⊓ (packBase Ψ).pow κ) = X.tens Y ⊓ (packBase Ψ).pow _ by ext; simp [forall_and]; tauto,
    rk_free_pow f.base ((GaussianFoundations.Apart _).tens x.base y.base), ← mul_assoc] at e
  exact (mul_right_cancel₀ (rk_eq_zero.not.2 f.base_ne_bot) e).symm

variable [Tensor k] [Complete k] [Products k] {j : SitedFieldEmbedding k N}

omit [Complete k] in
theorem scalars (h : Acts j) : Scalars j := ⟨Products.out.packings, fun X => h X⟩

omit [Complete k] [Products k] in
theorem turn_le_of_lies (h : Acts j) {a : Op k} (o : On S X) (l : Lies Sᶜ a) : turn (a.map j.toHom).graph X ≤ X :=
  turn_le (by simpa using h a.graph) (by simpa using (On.indep_compl o (j.on (Op.lies_iff.1 l))).symm)

theorem exists_swap (h : Acts j) (swaps : j.range.Swaps ⊤) {α : Type} [Countable α] {ι : α → Type} [∀ a, Finite (ι a)] (X : ∀ a, N.Sub (ι a))
    (c : R.Countable) {g : Laurent.Sym} (fix : ∀ s ∈ R, g s = s) :
    ∃ θ : Op k, IsUnit θ ∧ Lies Rᶜ θ ∧ ∀ a, turn (j θ.graph) (X a) ≤ perm g (X a) := by
  obtain ⟨S, s, o⟩ := exists_on_family X
  obtain ⟨f, d⟩ := Site.exists_disjoint s ((s.union c).union ((s.union c).image g))
  obtain ⟨g', e, far⟩ := Site.exists_glue₂ (s.union c) (s.image f) g 1 (d.mono_left Set.subset_union_left)
    (by simpa only [Equiv.Perm.coe_one, Set.image_id] using d.mono_left Set.subset_union_right)
  have (a : α) (n : ℕ) : ∃ u : Op k, dist (turn (u.map j.toHom).graph (perm f (X a))) (X a) < 1 / (n + 1) := by
    obtain ⟨_, m, -, p, l⟩ := swaps f⁻¹ ∅ Set.countable_empty (by simp) (X := perm f (X a)) trivial _ (Nat.one_div_pos_of_nat (n := n))
    obtain ⟨Θ, rfl⟩ := j.range_apply.1 m
    obtain ⟨u, -, rfl⟩ := exists_unit (Galois.SubField.isPacking_of_emb j p)
    exact ⟨u, by simpa using l⟩
  choose u near using this
  obtain ⟨x, all⟩ := Set.countable_iff_exists_subset_range.1 (Set.countable_range (Function.uncurry u))
  obtain ⟨θ, unit, l, conj⟩ := OpField.swaps g' (R ∪ f '' S) x (c.union (s.image f)) fun t m => m.elim (fun m => (e t (.inr m)).trans (fix t m)) (far t)
  refine ⟨θ, unit, l.mono (by grind), fun a => ?_⟩
  have lim := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (near a · |>.le) tendsto_one_div_add_atTop_nhds_zero_nat)
  rw [← On.congr (o a) fun t m => e t (.inl m)]
  refine le_of_tendsto_of_tendsto' (((continuous_turn _).tendsto _).comp lim) (((perm g').continuous.tendsto _).comp lim) fun n w m => ?_
  obtain ⟨i, q : _ = u a n⟩ := all ⟨(a, n), rfl⟩
  rw [Function.comp_apply, ← Op.graph_map] at m
  obtain ⟨_, m₁, rfl⟩ := mem_turn_graph.1 m
  obtain ⟨v, m₂, rfl⟩ := mem_turn_graph.1 m₁
  rw [Function.comp_apply, Galois.map_turn, On.fixed (On.image (o a) f) far, Op.graph_map, ← j.map_perm, ← Op.graph_smul, ← Op.graph_map]
  refine mem_turn_graph.2 ⟨_, turn_le_of_lies h (On.image (o a) f) (l.mono (by grind)) (mem_turn_graph.2 ⟨v, m₂, rfl⟩), funext fun b => ?_⟩
  have := congrArg (Op.mapHom j.toHom) (q ▸ conj i)
  rw [map_mul, map_mul] at this
  exact congr($this.symm (v b))

end FormsAsCovers.Labels.Degen
