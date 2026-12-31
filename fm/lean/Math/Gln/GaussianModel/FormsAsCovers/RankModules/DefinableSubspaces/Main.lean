import Gln.GaussianModel.FormsAsCovers.RankModules.DefinableSubspaces.HallLemma
import Gln.GaussianModel.FormsAsCovers.RankModules.DefinableSubspaces.Shadow
import Gln.GaussianModel.FormsAsCovers.RankModules.DefinableSubspaces.SemistableOperators
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.Main

noncomputable section
namespace FormsAsCovers.Labels
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub Filter Topology
open GaussianFoundations.Galois (SitedFieldEmbedding)
open GaussianFoundations.Nullstellensatz (SeparablyClosed)

variable {k L : Lin} [Tensor k] [Complete k] [Products k] [Tensor L] [Complete L] [Products L] {ι : Type} {M : Kron k ι} {j : SitedFieldEmbedding k L}
  {P : L.Sub Unit} {Y : k.Sub Unit} {W : Set Site} {γ η : ℝ}

theorem shades_of_solved {M N : Mod k} (c : W.Countable) (d : Disjoint M.sites W) (r : rk Y = rk P)
    (le : ∀ {C}, Definable (off M.ring W) C → rk (P ⊓ j C) ≤ rk (Y ⊓ C)) (h : ∀ u ∈ N.ring, Solved M (.id _) u ∧ Lies Wᶜ u) :
    N.DominatesIntersectionRanks j P (j Y) := by
  have l {C} (x : Definable M.ring C) (o : On Wᶜ C) : rk (P ⊓ j C) ≤ rk (j Y ⊓ j C) := by
    rw [← Hom.map_inf, Emb.rk_eq]; exact le ((shared_ring M).avoid M.countable c d x o)
  have o {u} (m : u ∈ N.ring) : On Wᶜ u.graph := Op.lies_iff.1 (h u m).2
  refine ⟨by simpa using r, fun {u} m => ?_, fun {u} m => ?_⟩
  · have : Definable M.ring u.ker := by simpa using ((h u m).1.definable (A := M.ring) (fun _ => id) .bot).2
    simpa [Op.ker] using l this (Class.comap (f := .inl) _ (o m))
  · have : Definable M.ring u.range := by simpa using ((h u m).1.definable (A := M.ring) (fun _ => id) .top).1
    simpa [Op.range] using l this (Class.map (f := .snd) _ (o m))

theorem Kron.exists_shadow (h : M.IsSub j P) (c : W.Countable) (i : W.Infinite) (d : Disjoint (M.sites ∪ M.spare) W) :
    ∃ Y, M.IsShadow j W P Y := by
  have d' := d.mono_left Set.subset_union_left
  have t := M.disjoint
  obtain ⟨Y, y, o, r, le⟩ := exists_definable_shadow j h.lies i d'
  have le {C} (x : Definable (off M.ring W) C) := le C (x.mono off_subset) (definable_on x fun _ m => m.2)
  have s := shades_of_solved (N := M.pad c) c d' r le fun u m => ⟨.of_mem m.1, Lies.mono m.2 (by grind)⟩
  have mem {a} (m : a ∈ own M.toMod) : a ∈ (M.pad c).ring := ⟨m.1, Lies.mono m.2 Set.subset_union_left⟩
  have eq {a} (m : a ∈ own M.toMod) (i : a * a = a) : rk (img (up j a) (j Y)) = rk (img (up j a) P) := by
    have r := s.rk_le (h.pad c) (mem m)
    simp only [defect, i, sub_self, add_zero] at r
    exact r.1.antisymm (r.2.trans (rk_mono (img_mono inf_le_left)))
  exact ⟨Y, ⟨(shared_ring M.toMod).avoid M.countable M.spare_countable t y (On.mono o (by grind)),
    fun m => keeps_up.1 ((s.isSub (h.pad c) (by simpa using o)).keeps (mem m))⟩, c, d, o, r,
    by simp only [Kron.tilt, eq M.p_mem M.p_idem, eq M.q_mem M.q_idem], le⟩

theorem Kron.matched (pos : 0 < γ) (semi : ∀ X, M.Rational X → -γ ≤ M.tilt j (j X)) (top : M.tilt j ⊤ ≤ γ) : M.Matched γ := by
  obtain ⟨e, ie, le, ne⟩ := exists_fraction k (r := M.l / 4) (by linarith [M.l_mem.1]) (by linarith [M.l_mem.2]) M.countable
  obtain ⟨f, jf, lf, nf⟩ := exists_fraction k (r := 1 / 4) (by norm_num) (by norm_num) M.countable
  rw [Kron.tilt_eq_sub (Class.top _) le_rfl le lf ne nf] at top
  simp only [img_top, Op.rk_range, OpHom.rank_map] at top
  suffices ∃ x ∈ M.ring, ‖M.p * e‖ - γ / 2 < ‖M.q * f * x * (M.p * e)‖ from
    let ⟨x, m, h⟩ := this; ⟨e, f, x, ie, jf, le, lf, ne, nf, m, by linarith, by linarith⟩
  by_contra! h
  obtain ⟨mp, ip⟩ := mul_mem_ring_and_idempotent M.p_mem M.p_idem le ie
  obtain ⟨Z, z, b⟩ := exists_obstruction (ε := γ / 8) mp (mul_mem_ring_and_idempotent M.q_mem M.q_idem lf jf).1 ip h (by positivity)
  have := semi Z ⟨(shared_ring M.toMod).avoid M.countable M.spare_countable M.disjoint z.1 (On.mono z.lies M.disjoint.subset_compl_right),
    fun m => z.2 _ m.1⟩
  rw [Kron.tilt_eq_sub (by simpa using z.lies) le_rfl le lf ne nf, img_up, img_up, Emb.rk_eq, Emb.rk_eq] at this
  linarith

theorem Kron.Shadows.exists_haveIsomorphicGradings_of_semistable [Fintype ι] [RamanujanBound.IsHard k] (closed : SeparablyClosed k) (s : M.Shadows j W P Y) (h : M.IsSub j P)
    (m : M.Matched 0) (tight : M.tilt j P ≤ 0) (pos : 0 < η) : ∃ n, M.HaveIsomorphicGradings j η 0 n P (j Y) := by
  obtain ⟨B, sub, good, semi⟩ := m.exists_ring h tight
  have d := s.apart; have d' := M.disjoint
  let N := Mod.pad ⟨M.sites ∪ M.spare, M.countable.union M.spare_countable, B, fun l => sub (M.mem_of_lies (l.mono (by grind)))⟩ s.countable
  have sites : N.sites = M.sites ∪ M.spare ∪ W := rfl
  have shades := shades_of_solved (N := N) s.countable (d.mono_left Set.subset_union_left) s.rk_eq s.le fun u m =>
    ⟨(good u m.1).2.1, Lies.mono m.2 (by grind)⟩
  obtain ⟨T, c, G, G', -, x, y, iso⟩ := shades.sameFactors (M := N) (a := M.letter) closed (show N.IsSub j P from
    ⟨On.mono h.lies (by grind), fun m => (good _ m.1).1⟩)
    (fun i => ⟨⟨sub (M.letter_mem i), (M.letter_lies i).mono Set.subset_union_left⟩, (M.letter_lies i).mono Set.subset_union_left⟩) pos
    (On.mono (S := M.sites ∪ W) (by simpa using s.lies) (by grind))
  have tools {D} (d : Definable (N.naturalOrOffSiteOperators j) D) : Definable (M.naturalOrOffSiteOperators j) D := by
    have step {a X} (m : a ∈ N.naturalOrOffSiteOperators j) (d : Definable (M.naturalOrOffSiteOperators j) X) : Definable (M.naturalOrOffSiteOperators j) (img a X) ∧ Definable (M.naturalOrOffSiteOperators j) (pre a X) := by
      obtain ⟨u, m, rfl⟩ | l := m
      · exact (good u m.1).2.2.definable (fun a m => .inl ⟨a, m, rfl⟩) d
      · have : a ∈ M.naturalOrOffSiteOperators j := .inr (Lies.mono l (by grind))
        exact ⟨d.img this, d.pre this⟩
    exact d.rec .bot .top (fun m _ h => (step m h).1) (fun m _ h => (step m h).2) (fun _ _ => .sup) (fun _ _ => .inf) fun _ t h => .lim h t
  have key {Q X} (o : On (M.sites ∪ W) Q) (keeps : ∀ a ∈ up j '' (N.pad c).ring, Keeps a X) (x : ∃ D, Definable (N.naturalOrOffSiteOperators j) D ∧ X = Q ⊓ D) :
      M.Tight j Q 0 X := by
    obtain ⟨D, x, rfl⟩ := x
    have cR := s.countable.union (c.mono (Set.sdiff_subset (t := M.spare)))
    have keeps u (m : u ∈ B) (l : Lies (M.sites ∪ (W ∪ T \ M.spare)ᶜ) u) :=
      keeps _ ⟨u, ⟨⟨m, l.mono (by grind)⟩, l.mono (by grind)⟩, rfl⟩
    obtain ⟨g, f, o, e⟩ := exists_avoiding (T := M.spare) x (On.mono o (by grind)) (M.countable.union cR) (by grind) (by grind) fun θ l =>
      keeps θ (sub (M.mem_of_lies (l.mono (by grind)))) (l.mono (by grind))
    exact ⟨⟨_, (shared_natural_matrices_sites M.toMod j).avoid M.countable M.spare_countable d'
      (definable_copy (tools x) (shared_natural_matrices_sites M.toMod j fun s m => f s (.inl m))) o, dist_le_zero.2 e⟩,
      fun m => (excess_eq_zero₂.2 (keeps _ (sub m.1) (Lies.mono m.2 Set.subset_union_left))).le, semi _ _ cR keeps⟩
  exact ⟨max G.n G'.n, _, _, G.mono (Set.empty_subset _), G'.mono (Set.empty_subset _), le_max_left .., le_max_right .., (dist_self _).le,
    (dist_self _).le, fun l => key (On.inl h.lies) (G.keeps l) (x l), fun l => key (by simpa using s.lies) (G'.keeps l) (y l), iso⟩

end FormsAsCovers.Labels
