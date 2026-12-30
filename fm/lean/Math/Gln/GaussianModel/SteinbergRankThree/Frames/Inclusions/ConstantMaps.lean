import Gln.GaussianModel.MaassForms.Variety.Hull.CoveringsInclusions
import Gln.GaussianModel.MaassForms.Curve.IsomorphicFrames.ExactIsomorphism
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

namespace SteinbergRankThree.Including
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Maass.Hulls Finset

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {N A N' A' N'' A'' M B Q Q' : Ω.Sub Unit} {e e' : ℝ} {f : Ω.Map Unit Unit} {R S : Set Site}
  {Δ : Ω.Sub (Unit ⊕ Unit)}

theorem le_preimage (i : Indep f.graph B) : B ≤ f.preimage B := fun x m => by
  have : x ∈ (f.graph ⊓ B.pow _).map .fst := by rw [map_inf_pow i]; simpa using m
  obtain ⟨y, r⟩ := mem_map_fst.1 this
  obtain ⟨e, b⟩ := rel_inf.1 r
  rw [Lin.Map.mem_preimage, Lin.Map.rel_graph.1 e]; exact mem_pow.1 b (.inr ())

theorem preimage_sup (i : Indep f.graph B) (j : Indep A B) : f.preimage (A ⊔ B) = f.preimage A ⊔ B := by
  refine le_antisymm (fun x m => ?_) (sup_le (f.preimage_mono le_sup_left) ((le_preimage i).trans (f.preimage_mono le_sup_right)))
  obtain ⟨y, hy, b, hb, e⟩ := Lin.Sub.mem_sup.1 (Lin.Map.mem_preimage.1 m)
  have : Sum.elim x y ∈ A.comap .snd ⊓ f.graph ⊔ B.pow _ := by
    rw [inf_sup_pow (by sites) i]
    exact ⟨Lin.Sub.mem_sup.2 ⟨_, by simpa using hy, 0, zero_mem _, add_zero _⟩, Lin.Sub.mem_sup.2 ⟨Sum.elim x (f x), Lin.Map.rel_graph.2 rfl,
      Sum.elim 0 (-b), Lin.Sub.mem_pow.2 (Sum.forall.2 ⟨by simp, fun _ => neg_mem hb⟩), by ext (_ | _) <;> simp [← e]⟩⟩
  obtain ⟨a, ha, c, hc, e⟩ := Lin.Sub.mem_sup.1 this
  exact Lin.Sub.mem_sup.2 ⟨_, Lin.Sub.mem_map.2 ⟨a, ha, rfl⟩, _, Lin.Sub.mem_pow.1 hc (.inl ()), by ext i; simpa using congr($e (.inl i))⟩

theorem excess_image_eq_excess_preimage₄ (f : Ω.Map Unit Unit) (N A : Ω.Sub Unit) : exc (f.image N) A = exc N (f.preimage A) :=
  le_antisymm ((excess_mono₃ le_rfl (f.gc.l_u_le A)).trans (f.excess_image_le₄ ..)) ((excess_mono₃ (f.gc.le_u_l N) le_rfl).trans (f.excess_preimage_le₄ ..))

theorem excess_preimage_le₆ (l : f.image N ≤ N') (A : Ω.Sub Unit) : exc N (f.preimage A) ≤ exc N' A := excess_image_eq_excess_preimage₄ f N A ▸ excess_mono₃ l le_rfl

theorem dist_kernel (N A B : Ω.Sub Unit) : dist (N ⊓ A) (N ⊓ B) = 2 * exc (N ⊓ B) A + (exc N B - exc N A) := by
  rw [dist_comm, dist_eq_two_mul_excess, excess_inf_right_of_le₂ inf_le_left, excess_eq_rank_sub_rank_inf₂ N, excess_eq_rank_sub_rank_inf₂ N]; ring

theorem abs_excess_sub_le_dist₃ (N A B : Ω.Sub Unit) : |exc N B - exc N A| ≤ dist (N ⊓ A) (N ⊓ B) := by
  simpa [excess_eq_rank_sub_rank_inf₂ N] using abs_rk_sub_le (N ⊓ A) (N ⊓ B)

theorem exists_move (h : k f.graph) (l : f.image N ≤ N') (c : R.Countable) (o : On Rᶜ N ∧ On Rᶜ A ∧ On Rᶜ N' ∧ On Rᶜ A') :
    ∃ g : Ω.Map Unit Unit, k g.graph ∧ On Rᶜ g.graph ∧ g.image N ≤ N' ∧ exc N (g.preimage A') = exc N (f.preimage A') ∧
      dist (N ⊓ A) (N ⊓ g.preimage A') = dist (N ⊓ A) (N ⊓ f.preimage A') := by
  obtain ⟨g, e, off⟩ := exists_perm_off_family (X := ![N, A, N', A']) c (by simpa [Fin.forall_fin_succ] using o) fun _ : Unit => f.graph
  obtain ⟨n, a, n', a'⟩ : perm g N = N ∧ perm g A = A ∧ perm g N' = N' ∧ perm g A' = A' := ⟨e 0, e 1, e 2, e 3⟩
  refine ⟨(perm g).onMap f, (perm g).map_graph (f := f) ▸ k.perm_mem g h, (perm g).map_graph (f := f) ▸ off (), ?_, ?_, ?_⟩
  · simpa only [Hom.map_image, n, n'] using (perm g).le_iff.2 l
  · simpa only [Hom.map_preimage, n, a'] using (perm g).excess_hom_eq N (f.preimage A')
  · simpa only [Hom.map_preimage, Hom.map_inf, n, a, a'] using (perm g).dist_eq (N ⊓ A) (N ⊓ f.preimage A')

def Maps (k : SubField Ω) (e : ℝ) (N A N' A' : Ω.Sub Unit) : Prop :=
  ∃ f : Ω.Map Unit Unit, k f.graph ∧ f.image N ≤ N' ∧ dist (N ⊓ A) (N ⊓ f.preimage A') ≤ e

namespace Maps

theorem of_le (l : N ≤ N') (d : dist (N ⊓ A) (N ⊓ A') ≤ e) : Maps k e N A N' A' := ⟨1, Class.HasMap.one, by simpa, by simpa⟩
theorem zero : Maps k (exc N A) N A N' A' := ⟨0, Class.HasMap.zero, by simp, by
  rw [show Lin.Map.preimage (0 : Ω.Map Unit Unit) A' = ⊤ by ext; simp, inf_top_eq, dist_of_le inf_le_left, excess_eq_rank_sub_rank_inf₂]⟩

theorem mono (h : Maps k e N A N' A') (l : e ≤ e') : Maps k e' N A N' A' := let ⟨f, c, i, d⟩ := h; ⟨f, c, i, d.trans l⟩
theorem nonneg : Maps k e N A N' A' → 0 ≤ e := fun ⟨_, _, _, d⟩ => dist_nonneg.trans d

theorem trans : Maps k e N A N' A' → Maps k e' N' A' N'' A'' → Maps k (e + e') N A N'' A'' := fun ⟨f, c, l, d⟩ ⟨g, c', l', d'⟩ => by
  refine ⟨g.comp f, Class.HasMap.comp c' c, by simpa using (g.image_mono l).trans l', (dist_triangle ..).trans (add_le_add d ?_)⟩
  have s (B) : N ⊓ f.preimage (N' ⊓ B) = N ⊓ f.preimage B := by rw [f.preimage_inf, ← inf_assoc, inf_eq_left.2 (f.gc.le_u l)]
  rw [Lin.Map.preimage_comp, ← s, ← s (g.preimage _)]
  exact (dist_inf_inf ..).trans (by simpa using (f.dist_preimage_le ..).trans d')

protected theorem perm (h : Maps k e N A N' A') (g) : Maps k e (perm g N) (perm g A) (perm g N') (perm g A') := by
  obtain ⟨f, c, l, d⟩ := h
  refine ⟨(perm g).onMap f, (perm g).map_graph (f := f) ▸ k.perm_mem g c, by simpa only [Hom.map_image] using (perm g).le_iff.2 l, ?_⟩
  rwa [← Hom.map_preimage, ← Hom.map_inf, ← Hom.map_inf, Emb.dist_eq]

theorem times (h : Maps k e N A N' A') (n : On S N) (a : On S A) (n' : On S N') (a' : On S A') (m : On Sᶜ M) (b : On Sᶜ B) :
    Maps k (e * exc M B) (N ⊓ M) (A ⊔ B) (N' ⊓ M) (A' ⊔ B) := by
  obtain ⟨R, s, c, o⟩ := On.exists_countable_family (X := fun i : Bool => cond i M B) (Bool.forall_bool.2 ⟨b, m⟩)
  have t := Set.subset_compl_comm.1 s
  replace m : On Rᶜᶜ M := by simpa using o true
  replace b : On Rᶜᶜ B := by simpa using o false
  obtain ⟨g, hg, l, d⟩ := h
  obtain ⟨f, hf, off, l, -, eq⟩ := exists_move hg l c ⟨On.mono n t, On.mono a t, On.mono n' t, On.mono a' t⟩
  refine ⟨f, hf, le_inf ((f.image_mono inf_le_left).trans l) (f.gc.l_le (inf_le_right.trans (le_preimage (On.indep_compl off m)))), ?_⟩
  rw [preimage_sup (On.indep_compl off b) (On.indep_compl (On.mono a' t) b),
    dist_kernel_inf_sup (On.mono n t) (On.mono a t) (Class.HasMap.preimage off (On.mono a' t)) m b, eq]
  exact mul_le_mul_of_nonneg_right d (exc_nonneg ..)

theorem mix {I : Type*} [Fintype I] {Q Q' : Partition Ω I} {N A N' A' : I → Ω.Sub Unit} {e : I → ℝ} (q : Q.In k.toClass)
    (h : ∀ i, Maps k (e i) (N i ⊓ Q i) (A i) (N' i ⊓ Q' i) (A' i)) : Maps k (∑ i, e i) (Q.mix N) (Q.mix A) (Q'.mix N') (Q'.mix A') := by
  classical
  choose f c l d using h
  have split (i) : IsCompl (Q i) (({i}ᶜ : Finset I).sup Q) := ⟨by simpa using Q.disjoint_sup (disjoint_compl_right (a := {i})),
    codisjoint_iff.2 (by rw [← sup_insert, insert_compl_self]; exact Q.sup_eq)⟩
  obtain ⟨g, hg, eq⟩ : ∃ g : Ω.Map Unit Unit, k g.graph ∧ ∀ i, ∀ x ∈ Q i, g x = f i x := by
    refine ⟨∑ i, (f i).comp (projAlong (split i)), Class.HasMap.sum fun i _ => Class.HasMap.comp (c i)
      (hasMap_projAlong _ (q i) (Class.finsetSup _ fun j _ => q j)), fun i x m => ?_⟩
    rw [Lin.Map.sum_apply, Fintype.sum_eq_single i fun j n => ?_, Lin.Map.comp_apply, (projAlong_eq_self _).2 m]
    rw [Lin.Map.comp_apply, (projAlong_eq_zero _).2 (le_sup (f := Q) (b := i) (by simpa using n.symm) m), map_zero]
  have key {y : I → Unit → Ω.M} (m : ∀ i, y i ∈ (Q i).pow Unit) (n : ∀ i, y i ∈ N i) (Z : I → Ω.Sub Unit) :
      g (∑ i, y i) ∈ Q'.mix Z ↔ ∀ i, f i (y i) ∈ Z i := by
    simp only [Copying.pow_unit] at m
    rw [map_sum, sum_congr rfl fun i _ => eq i _ (m i)]
    exact Q'.sum_mem_mix fun i => by rw [Copying.pow_unit]; exact (l i (Lin.Map.mem_image.2 ⟨_, ⟨n i, m i⟩, rfl⟩)).2
  refine ⟨g, hg, g.gc.l_le fun x n => ?_, ?_⟩
  · obtain ⟨y, m, rfl⟩ := Q.exists_sum x
    rw [Q.sum_mem_mix m] at n
    exact Lin.Map.mem_preimage.2 ((key m n _).2 fun i => (l i (Lin.Map.mem_image.2 ⟨_, ⟨n i, by simpa using m i⟩, rfl⟩)).1)
  have : Q.mix N ⊓ g.preimage (Q'.mix A') = Q.mix fun i => N i ⊓ (f i).preimage (A' i) := by
    ext x
    obtain ⟨y, m, rfl⟩ := Q.exists_sum x
    simp only [Lin.Sub.mem_inf, Q.sum_mem_mix m, Lin.Map.mem_preimage, forall_and]
    exact and_congr_right fun n => key m n _
  rw [this, ← Q.mix_inf, Q.mix_unit, Q.mix_unit]
  exact (dist_finsetSup ..).trans (sum_le_sum fun i _ => by simpa only [inf_right_comm _ (Q i)] using d i)

end Maps

variable [Complete Ω] (r : k.Rich)
include r

theorem exists_section (c : k Δ) (n : k N') : ∃ f : Ω.Map Unit Unit, k f.graph ∧ (∀ x, f x ∈ N') ∧ ∀ x ∈ Δ.relPreimage N', Δ.Rel x (f x) := by
  obtain ⟨C, m, l, z, s, -⟩ := r.exists_compl_in (X := Δ.comap .inr) (le_baseConstantPart (k.comap c)) n
  obtain ⟨f, h, le, range⟩ := r.exists_extension (R := Δ ⊓ C.comap .snd) (k.inf c (k.comap m)) (by
    rw [← z]; ext; simp only [mem_comap_inr, Lin.Sub.mem_inf, rel_inf, rel_comap_snd])
  refine ⟨f, h, fun x => ?_, fun x d => ?_⟩
  · obtain ⟨_, h⟩ := mem_map_snd.1 (range.le (Lin.Map.mem_image.2 ⟨x, mem_top, rfl⟩))
    exact l (rel_comap_snd.1 (rel_inf.1 h).2)
  obtain ⟨y, n, rel⟩ := mem_relPreimage.1 d
  obtain ⟨a, ha, b, hb, rfl⟩ := Lin.Sub.mem_sup.1 (s.ge n)
  have t : Δ.Rel x b := by simpa using rel.sub (mem_comap_inr.1 ha.1)
  rwa [Lin.Map.rel_graph.1 (rel_le_iff.1 le x b (by simp [t, hb]))]

namespace Maps

theorem of_rel (c : k Δ) (n : k N') :
    Maps k (2 * (exc N (Δ.relPreimage N') + exc (N ⊓ Δ.relPreimage (N' ⊓ A')) A) + (exc N' A' - exc N A)) N A N' A' := by
  obtain ⟨f, h, m, rel⟩ := exists_section r c n
  have l : f.image N ≤ N' := f.gc.l_le fun x _ => by simpa using m x
  refine ⟨f, h, l, ?_⟩
  have a : exc (N ⊓ f.preimage A') (N ⊓ Δ.relPreimage (N' ⊓ A')) ≤ exc N (Δ.relPreimage N') := by
    rw [← excess_self_inf₃ N (Δ.relPreimage N')]
    refine (excess_mono₃ le_rfl fun x h => ?_).trans (excess_inf_right_le _ _ (f.preimage A'))
    exact ⟨h.1.1, mem_relPreimage.2 ⟨_, ⟨m x, Lin.Map.mem_preimage.1 h.2⟩, rel x h.1.2⟩⟩
  linarith [dist_kernel N A (f.preimage A'), excess_preimage_le₆ l A', excess_triangle₄ (N ⊓ f.preimage A') (N ⊓ Δ.relPreimage (N' ⊓ A')) A]

theorem of_perm (n : k N) (a : old k A) (g) (p : 0 < e) : Maps k e (perm g N) (perm g A) N A := by
  obtain ⟨Δ, c, d⟩ := Copying.Sends.perm (X := fun i : Bool => cond i N (N ⊓ A)) (e := e / 4) r
    (Bool.forall_bool.2 ⟨(old k).inf (le_baseConstantPart n) a, le_baseConstantPart n⟩) g (by positivity)
  refine (of_rel r (Class.relSymm _ c) n).mono ?_
  have u := (excess_le_dist₂ ..).trans ((dist_comm ..).trans_le (d true))
  have v := (excess_le_dist₂ ..).trans (d false)
  simp only [relPreimage_relSymm, Emb.excess_hom_eq, Bool.cond_true, Bool.cond_false, Hom.map_inf] at u v ⊢
  linarith [excess_mono₃ (inf_le_right (a := perm g N) (b := Δ.relImage (N ⊓ A))) (inf_le_right (a := perm g N) (b := perm g A))]

theorem const (q : k Q) (q' : k Q') (l : rk Q' ≤ rk Q) : Maps k (rk Q - rk Q') Q ⊥ Q' ⊥ := by
  obtain ⟨f, c, range, h⟩ := r.exists_general_map (Y := fun _ : Unit => Q) (fun _ => le_baseConstantPart q) q'
  refine ⟨f, c, (f.image_mono le_top).trans range, ?_⟩
  rw [inf_bot_eq, dist_of_le bot_le, rk_bot]
  linarith [f.rk_exact Q, (h ()).trans (min_eq_right l)]

theorem exists_onto (h : Maps k e N A N' A') (n : k N) (n' : k N') (a' : old k A') (eq : exc N A = exc N' A') :
    ∃ f : Ω.Map Unit Unit, k f.graph ∧ f.image N ≤ N' ∧ exc N (f.preimage A') = exc N A ∧ dist (N ⊓ A) (N ⊓ f.preimage A') ≤ 2 * e := by
  obtain ⟨f, c, l, d⟩ := h
  obtain ⟨C, m, le, z, -, rank⟩ := r.exists_compl_in (X := A' ⊔ f.image N) (Class.sup _ a' (le_baseConstantPart (Class.HasMap.image c n))) n'
  obtain ⟨g, c', range, gen⟩ := r.exists_general_map (Y := fun _ : Unit => N ⊓ f.preimage A')
    (fun _ => (old k).inf (le_baseConstantPart n) (Class.HasMap.preimage (le_baseConstantPart c) a')) m
  have mem (x) : g x ∈ C := range (Lin.Map.mem_image.2 ⟨x, mem_top, rfl⟩)
  have ker : N ⊓ (f + g).preimage A' = N ⊓ f.preimage A' ⊓ g.ker := by
    ext x
    simp only [Lin.Sub.mem_inf, Lin.Map.mem_preimage, Lin.Map.add_apply, Lin.Sub.mem_bot]
    refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => by rwa [b, add_zero]⟩
    have : g x = 0 := mem_bot.1 (z.le ⟨Lin.Sub.mem_sup.2 ⟨_, b, _, neg_mem (Lin.Map.mem_image.2 ⟨x, a, rfl⟩), by simp⟩, mem x⟩)
    simp_all only [add_zero, and_self]
  have full : exc N ((f + g).preimage A') = exc N A := by
    rw [exc_sup_eq_sub_of_le l, excess_image_eq_excess_preimage₄, ← eq, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂] at rank
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ker]
    linarith [g.rk_exact (N ⊓ f.preimage A'), (gen ()).trans (min_eq_right (by linarith [rk_nonneg (N ⊓ A)]))]
  refine ⟨f + g, Class.HasMap.add c c', (f.image_add_le ..).trans (sup_le l ((g.image_mono le_top).trans (range.trans le))), full, ?_⟩
  rw [dist_kernel, full, ker]
  rw [dist_inf_eq] at d
  linarith [excess_mono₃ (inf_le_left (a := N ⊓ f.preimage A') (b := g.ker)) (le_refl A), exc_nonneg (N ⊓ A) (f.preimage A')]

end Maps
end SteinbergRankThree.Including
