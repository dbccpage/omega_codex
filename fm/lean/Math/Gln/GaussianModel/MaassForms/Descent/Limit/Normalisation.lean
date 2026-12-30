import Gln.GaussianModel.MaassForms.Curve.IsomorphicFrames
import Gln.GaussianModel.MaassForms.RichFields.SubfieldConstants
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

namespace Maass.Descent.Limit
open GaussianFoundations GaussianFoundations.Galois Lin.Sub

variable {L L' : Lin} {ι κ μ I J : Type} [Finite ι] [Finite κ] [Finite μ] {E : L.Sub ι} {F : L.Sub κ} {Φ : L.Sub (ι ⊕ κ)}
  {Θ : L.Sub (Unit ⊕ Unit)} {N N' Q Q' Z : L.Sub Unit} {X X' : I → L.Sub Unit} {δ δ' : ℝ} {S : Set Site}

theorem turn_unit (Θ) (Z : L.Sub Unit) : turn Θ Z = Θ.relImage Z := by ext; simp [mem_turn, Unique.forall_iff, Lin.Sub.Rel]

theorem iso_comp {H : L.Sub μ} {Ψ} (h : GraphIso Φ ⊥ E ⊥ F) (h' : GraphIso Ψ ⊥ F ⊥ H) : GraphIso (Ψ.relComp Φ) ⊥ E ⊥ H := by
  constructor <;> ext <;> simp only [mem_map_fst, mem_map_snd, mem_comap_inl, mem_comap_inr, rel_relComp]
  · rw [exists_comm, h.mem_source]; exact exists_congr fun y => by simpa using fun r => h'.mem_source.1 (h.mem_target.2 ⟨_, r⟩)
  · simp [← h'.mem_kernel, ← h.mem_kernel]
  · rw [exists_comm, h'.mem_target]; exact exists_congr fun y => by simpa using fun r => h.mem_target.1 (h'.mem_source.2 ⟨_, r⟩)
  · simp [← h'.mem_slack, ← h.mem_slack]

variable [Tensor L] [Tensor L']

theorem isPacking_iff : IsPacking Θ ↔ GraphIso Θ ⊥ ⊤ ⊥ ⊤ := by
  refine ⟨fun p => ?_, fun h => ⟨⟨⊤, by simp [h.source]⟩, h.target, ?_, ?_⟩⟩
  · have b : packBase Θ = ⊤ := rk_eq_card.1 (by simp [p.rk_base])
    refine ⟨top_unique fun x _ => mem_map_fst.2 ((p.packs.source x).2 (by simp [b])), bot_unique fun x m => ?_, p.target, bot_unique fun x m => ?_⟩
    exacts [mem_bot.2 ((p.packs.zero_iff (mem_comap_inl.1 m)).2 rfl), mem_bot.2 ((p.packs.zero_iff (mem_comap_inr.1 m)).1 rfl)]
  · refine bot_unique (rel_le_iff.2 fun x y ⟨r, k⟩ => ?_)
    obtain rfl : x = 0 := by simpa using k
    obtain rfl := mem_bot.1 (h.mem_slack.2 r); exact .zero
  · refine bot_unique (rel_le_iff.2 fun x y ⟨r, k⟩ => ?_)
    obtain rfl : y = 0 := by simpa using k
    obtain rfl := mem_bot.1 (h.mem_kernel.2 r); exact .zero

theorem mem_pow_iff (h : GraphIso Φ ⊥ E ⊥ F) (i : Indep Φ Z) {x y} (r : Φ.Rel x y) : x ∈ Z.pow ι ↔ y ∈ Z.pow κ := by
  constructor <;> intro m
  · obtain ⟨y', r', z⟩ := mem_map_fst.1 ((map_inf_pow i .fst).ge ⟨mem_map_fst.2 ⟨y, r⟩, m⟩)
    obtain rfl : y = y' := sub_eq_zero.1 (mem_bot.1 (h.mem_slack.2 (by simpa using r.sub r')))
    exact mem_pow.2 fun k => mem_pow.1 z (.inr k)
  · obtain ⟨x', r', z⟩ := mem_map_snd.1 ((map_inf_pow i .snd).ge ⟨mem_map_snd.2 ⟨x, r⟩, m⟩)
    obtain rfl : x = x' := sub_eq_zero.1 (mem_bot.1 (h.mem_kernel.2 (by simpa using r.sub r')))
    exact mem_pow.2 fun k => mem_pow.1 z (.inl k)

theorem relImage_indep (h : GraphIso Θ ⊥ Q ⊥ Q') (i : Indep Θ Z) : Θ.relImage (Z ⊓ Q) = Z ⊓ Q' := by
  have := @mem_pow_iff _ _ _ _ _ _ _ _ _ _ h i
  ext; simp only [mem_relImage, Lin.Sub.mem_inf, h.mem_source, h.mem_target, pow_unit] at *; grind

theorem near_comp (h : NearIso ⊤ δ N X N' X') (f : J → I) (l : δ ≤ δ') : NearIso ⊤ δ' N (fun i => X (f i)) N' fun i => X' (f i) := fun R c => by
  obtain ⟨Q, Q', Θ, -, -, -, o, o', n, n', t, d⟩ := h R c
  exact ⟨Q, Q', Θ, trivial, trivial, trivial, o, o', n, n', t, fun i => (d _).trans (by gcongr; simp)⟩

theorem _root_.Maass.Descent.NearIso.map (h : NearIso ⊤ δ N X N' X') (j : SitedFieldEmbedding L L') :
    NearIso ⊤ δ (j N) (fun i => j (X i)) (j N') fun i => j (X' i) := fun R c => by
  obtain ⟨Q, Q', Θ, -, -, -, o, o', n, n', t, d⟩ := h R c
  refine ⟨j Q, j Q', j Θ, trivial, trivial, trivial, j.on o, j.on o', ?_, ?_, by simpa using t.hom j.toHom, fun i => ?_⟩
  · rwa [Ne, ← rk_eq_zero, Emb.rk_eq, rk_eq_zero]
  · rwa [Ne, ← rk_eq_zero, Emb.rk_eq, rk_eq_zero]
  · simpa only [← Hom.map_inf, ← Hom.map_relImage, Emb.dist_eq, Emb.rk_eq] using d i

theorem near_of_turn (p : IsPacking Θ) (h : ∀ i, dist (turn Θ (X i)) (X' i) ≤ δ) : NearIso ⊤ δ ⊤ X ⊤ X' := fun _ _ =>
  have n : (⊤ : L.Sub Unit) ≠ ⊥ := fun e => by simpa using congr(rk $e = 1)
  ⟨⊤, ⊤, Θ, trivial, trivial, trivial, by simp, by simp, n, n, by simpa using isPacking_iff.1 p, by simpa [turn_unit] using h⟩

theorem rk_pos (h : N ≠ ⊥) : 0 < rk N := (rk_nonneg N).lt_of_ne' (by simpa)

theorem exists_sites [Finite I] (N N' : L.Sub Unit) (X X' : I → L.Sub Unit) :
    ∃ S : Set Site, S.Countable ∧ On S N ∧ On S N' ∧ (∀ i, On S (X i)) ∧ ∀ i, On S (X' i) :=
  Site.exists_large (by simp [Filter.eventually_and, eventually_on])

theorem near_rk [Finite I] (h : NearIso ⊤ δ N X N' X') (z : N' ≠ ⊥) (l : ∀ i, X i ≤ N) :
    N ≠ ⊥ ∧ ∀ a b, |rk (X a ⊓ X b) / rk N - rk (X' a ⊓ X' b) / rk N'| ≤ 2 * δ := by
  obtain ⟨R, c, oN, oN', oX, oX'⟩ := exists_sites N N' X X'
  obtain ⟨Q, Q', Θ, -, -, -, o, o', n, n', t, d⟩ := h R c
  have f {Z Q : L.Sub Unit} (a : On R Z) (b : On Rᶜ Q) := (On.indep_compl a b).rk_inf
  have e : rk N * rk Q = rk N' * rk Q' := by simpa [f oN o, f oN' o'] using t.rk_sub
  have p : 0 < rk N * rk Q := e ▸ mul_pos (rk_pos z) (rk_pos n')
  refine ⟨by rintro rfl; simp at p, fun a b => ?_⟩
  have := (abs_rk_sub_le ..).trans ((dist_inf_inf ..).trans (add_le_add (d a) (d b)))
  rw [← t.relImage_inf bot_le, t.rk_relImage, ← inf_inf_distrib_right, ← inf_inf_distrib_right (X' a),
    inf_eq_left.2 (inf_le_inf_right Q (inf_le_left.trans (l a))), excess_bot₂, rk_bot, add_zero, f oN o, f ((On R).inf (oX a) (oX b)) o,
    f ((On R).inf (oX' a) (oX' b)) o'] at this
  rw [← mul_div_mul_right _ (rk N) (rk_pos n).ne', ← mul_div_mul_right _ (rk N') (rk_pos n').ne', ← e, ← sub_div, abs_div, abs_of_pos p, div_le_iff₀ p]
  linarith

variable [Complete L] [IsRich L]

theorem exists_iso_off (c : S.Countable) (o : On Sᶜ E) (o' : On Sᶜ F) (r : rk E = rk F) : ∃ Φ, GraphIso Φ ⊥ E ⊥ F ∧ On Sᶜ Φ := by
  obtain ⟨Φ, -, h⟩ := rich_top.exists_graphIso (E := E) (F := F) trivial trivial trivial trivial bot_le bot_le (by simpa)
  obtain ⟨g, e, f⟩ := exists_perm_off c (X := E.prod F) (by sites) Φ
  have a : perm g E = E := by simpa using congr(($e).comap .inl)
  have b : perm g F = F := by simpa using congr(($e).comap .inr)
  exact ⟨_, by simpa [a, b] using h.hom (perm g).toHom, f⟩

theorem near_perm [Finite I] (X : I → L.Sub Unit) (g) (p : 0 < δ) : NearIso ⊤ δ ⊤ X ⊤ fun i => perm g (X i) := by
  obtain ⟨Θ, -, -, t, d⟩ := rich_top.exists_swap_family (X := X) (fun _ => auxiliaryOperator_top) g Set.countable_empty (by simp) p
  exact near_of_turn t fun i => (d i).le

theorem near_down (c : Cancel S ⊥ N) (s : S.Countable) (o : ∀ i, On S (X i)) : NearIso ⊤ 0 N X ⊤ fun i => c.down (X i) := fun R r => by
  obtain ⟨g, f⟩ := exists_on_compl ((s.union c.countable).union r) N
  have oN := c.on_top; have oQ := c.on_Q; have d := c.disjoint
  obtain ⟨Φ, h, k⟩ := exists_iso_off (E := (⊤ : L.Sub Unit)) (F := (c.Q ⊓ perm g N).pow (Fin c.n)) s (by simp) (by sites)
    (by rw [rk_pow, Indep.rk_inf (by sites)]; simpa [mul_assoc] using c.scale.symm)
  have inj (y) : c.ψ y = 0 ↔ y = 0 := by simpa using congr(y ∈ $c.injective)
  have ran (z) : (∃ y, c.ψ y = z) ↔ z ∈ N.pow _ ∧ z ∈ c.Q.pow _ := by simpa [-mem_pow, pow_inf] using congr(z ∈ $c.range)
  have down (Z : L.Sub Unit) (y) : y ∈ c.down Z ↔ c.ψ y ∈ Z.pow _ := by simp [c.mem_down]
  have tar (z) : (∃ x, Φ.Rel x z) ↔ z ∈ c.Q.pow _ ∧ z ∈ (perm g N).pow _ := by rw [← h.mem_target, pow_inf]; rfl
  have off (y) : y ∈ perm g N ↔ c.ψ y ∈ (perm g N).pow _ := by rw [← down, c.down_off (by sites)]
  have fix {Z : L.Sub Unit} (z : On S Z) (x y) (r : Φ.Rel x y) : x ∈ Z ↔ y ∈ Z.pow _ := by rw [← mem_pow_iff h (by sites) r, pow_unit]
  have src (x) : ∃ z, Φ.Rel x z := h.mem_source.1 mem_top
  refine ⟨⊤, perm g N, c.ψ.graph.relSymm.relComp Φ, trivial, trivial, trivial, by simp, by sites, fun e => by simpa using congr(rk $e = 1),
    fun e => c.pos.ne' (by simpa [-rk_eq_zero] using congr(rk $e)), ⟨?_, ?_, ?_, ?_⟩, fun i => dist_le_zero.2 ?_ |>.trans (by simp)⟩ <;> ext x <;>
    simp only [mem_map_fst, mem_map_snd, mem_comap_inl, mem_comap_inr, mem_relImage, rel_relComp, rel_relSymm, Lin.Map.rel_graph, inf_top_eq, top_inf_eq]
  · exact ⟨fun ⟨y, z, r, e⟩ => (fix oN _ _ r).2 ((ran z).1 ⟨y, e⟩).1, fun m => (src x).elim fun z r =>
      ((ran z).2 ⟨(fix oN _ _ r).1 m, ((tar z).1 ⟨x, r⟩).1⟩).imp fun y e => ⟨z, r, e⟩⟩
  · simpa using (h.mem_kernel (x := x)).symm
  · simp only [exists_eq_right', tar, off, ((ran _).1 ⟨x, rfl⟩).2, true_and]
  · simp only [exists_eq_right', ← h.mem_slack, mem_bot, inj]
  · simp only [exists_eq_right', Lin.Sub.mem_inf, down, off]
    exact ⟨fun ⟨y, m, r⟩ => ⟨(fix (o i) _ _ r).1 m, ((tar _).1 ⟨y, r⟩).2⟩, fun ⟨a, b⟩ =>
      ((tar _).2 ⟨((ran _).1 ⟨x, rfl⟩).2, b⟩).imp fun y r => ⟨(fix (o i) _ _ r).2 a, r⟩⟩

theorem exists_turn [Finite I] (h : NearIso ⊤ δ ⊤ X ⊤ X') : ∃ Θ, IsPacking Θ ∧ ∀ i, dist (turn Θ (X i)) (X' i) ≤ δ := by
  obtain ⟨R, r, -, -, oX, oX'⟩ := exists_sites ⊤ ⊤ X X'
  obtain ⟨Q, Θ, o, n, t, d⟩ : ∃ Q Θ, On Rᶜ Q ∧ Q ≠ ⊥ ∧ GraphIso Θ ⊥ Q ⊥ Q ∧ ∀ i, dist (Θ.relImage (X i ⊓ Q)) (X' i ⊓ Q) ≤ δ * rk Q := by
    obtain ⟨Q, Q', Θ, -, -, -, o, o', n, -, t, d⟩ := h R r
    simp only [top_inf_eq] at t d
    obtain ⟨Φ, f, k⟩ := exists_iso_off r o' o (by simpa using t.rk_sub.symm)
    refine ⟨Q, _, o, n, iso_comp t f, fun i => ?_⟩
    rw [relImage_relComp, ← relImage_indep f (Z := X' i) (by sites)]
    exact (GaussianFoundations.dist_relImage ..).trans (by simpa using d i)
  obtain ⟨S, l, s, oQ⟩ := On.exists_countable o
  obtain ⟨A, a, oΘ⟩ := exists_on Θ
  obtain ⟨c, k⟩ := exists_cancel n.bot_lt s (by simp) oQ (a.union r)
  have u : c.down Q = ⊤ := by simpa using c.down_source (κ := Unit)
  have le : Θ ≤ Q.pow _ := rel_le_iff.2 fun x y r => by simpa [pow_sum] using ⟨t.mem_source.2 ⟨y, r⟩, t.mem_target.2 ⟨x, r⟩⟩
  have f {Z} (z : On R Z) : c.down (Z ⊓ Q) = Z := by rw [c.down_inf (by simp), u, inf_top_eq, c.down_off (by sites)]
  refine ⟨c.down Θ, isPacking_iff.2 ⟨?_, ?_, ?_, ?_⟩, fun i => ?_⟩
  · rw [← c.down_map (by sites) le, t.source, u]
  · rw [← c.down_comap (by simp), t.kernel, c.down_bot]
  · rw [← c.down_map (by sites) le, t.target, u]
  · rw [← c.down_comap (by simp), t.slack, c.down_bot]
  rw [turn_unit, ← f (oX i), ← f (oX' i), relImage, ← c.down_comap (by simp), ← c.down_inf (by simp), ← c.down_map (by sites) (inf_le_right.trans le)]
  exact (c.dist_down_le (by sites) (by sites)).trans ((div_le_iff₀ c.pos).2 (by simpa [relImage] using d i))

end Maass.Descent.Limit
