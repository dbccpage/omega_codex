import Gln.GaussianModel.SteinbergForms.Descent.Transport.Curve.Square
import Gln.GaussianModel.SteinbergForms.Descent.Transport.SharedFunctions
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Points
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Curve.ThinKernels

noncomputable section

namespace SteinbergForms.Descent.Transport
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Maass Filter Topology Finset
open SteinbergRankThree.Constants (Enlargement)

variable {L k K : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : GaussianFoundations.Flow} (N : Integers.Cover Θ Z) {ι : Type} [Finite ι] {ε : ℝ}

abbrev ofCover : Setting L Z := ⟨Neutral, N.field.toClass, fun z X => N.act z X⟩

theorem copious_cover : (ofCover N).HasCurveCopies := fun g X => ⟨trivial, fun o => On.image o g, (constants L).perm_mem g,
  fun a => ⟨N.field.perm_mem g a, fun z => ⟨trivial, ((N.act z).map_perm g a).symm⟩⟩⟩

theorem exists_cover_pad (s : Finset (L.Sub Unit)) (h : ∀ A ∈ s, N.field A ∧ Bdl A) {S : Set Site} (c : S.Countable) (pos : 0 < ε) :
    ∃ B, (ofCover N).Tiles B ∧ (ofCover N).Framed B ∧ On Sᶜ B ∧ ∀ A ∈ s, ∃ Γ, Neutral Γ ∧ rk A - ε ≤ rk Γ ∧ exc Γ (A ⊔ B) ≤ ε * (1 - rk B) := by
  classical
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  have := R.ext.neBot_copies R.keeps R.swaps
  have r (X) : ∀ᶠ c : Copy L' L in R.ext.copies, (ofSquare R.curve.square).Respects (ofCover N) c.emb 1 X := by
    have dom := R.ext.eventually_forall_dom (R.curve.continuous_tr X)
    have tr (a : R.curve.Alg X) : ∀ᶠ c : Copy L' L in R.ext.copies, N.field (c X) ∧ ∀ u, c (R.curve.tr u X) = N.act u (c X) :=
      have mem := R.ext.above_iff.1 (R.alg_le_above a)
      mem.and (eventually_closed ((dom.and mem).mono fun c h => isClosed_eq (c.emb.continuous h.1 (R.curve.continuous_tr X)) (N.act.continuous h.2))
        (R.eventually_tr a))
    filter_upwards [R.ext.eventually_dom X, dom, eventually_imp_distrib_left.2 tr] with c d dom tr
    exact ⟨d, fun o => by simpa using! (Absolute.copyEmb c).on d o, fun h => c.neutral d (R.curve.C.neutral h), fun a => (tr a).imp_right fun h z => ⟨dom z, h z⟩⟩
  obtain ⟨B, t, f, o, k⟩ := exists_pad (C := R.curve.square) (s.image fun A => R.ext A)
    (forall_mem_image.2 fun A m => ⟨R.alg (h A m).1, R.ext.bdl_iff.2 (h A m).2⟩) c pos
  choose! Γ const big near using fun A (m : A ∈ s) => k _ (mem_image_of_mem _ m)
  obtain ⟨c, b, f, g⟩ := ((r B).and ((f.eventually r).and (s.eventually_all.2 fun A _ => (r (Γ A)).and ((r (R.ext A)).and (R.ext.eventually_fix A))))).exists
  refine ⟨_, t.map b, f, by simpa using b.on o, fun A m => ?_⟩
  obtain ⟨g, a, e⟩ := g A m
  refine ⟨_, g.const (const A m), by simpa [c.emb.rk_eq g.dom] using big A m, ?_⟩
  have := near A m
  rwa [← c.emb.exc_apply_apply g.dom (c.dom.sup a.dom b.dom), c.emb.map_sup a.dom b.dom, e, ← c.emb.rk_eq b.dom] at this

variable {N} [Tensor k] [Complete k] [IsRich k] [Tensor K] [Complete K] (𝓔 : Enlargement N k K) {A B : L.Sub Unit}

theorem excess_finsetInf_le₁₀ {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] (a : α) (s : Finset β) (f : β → α) :
    exc a (s.inf f) ≤ ∑ b ∈ s, exc a (f b) := by
  induction s using Finset.cons_induction with
  | empty => exact (excess_eq_zero₂.2 le_top).le
  | cons b s _ h => grw [inf_cons, sum_cons, excess_inf_le₂, h]

omit [Integers.Large L] [IsRich k] [Complete K] in
theorem semistable_const_of_tiles (t : (ofCover N).Tiles B) : Semistable 𝓔.const (𝓔.old B) := by
  obtain ⟨b, n, z, e, bot⟩ := t
  have pos := pos_of_mul_pos_right (e.symm ▸ one_pos) n.cast_nonneg
  refine ⟨by rwa [𝓔.old.rk_eq b], fun {ι _} C => ?_⟩
  have h : (range n).inf (fun i => 𝓔.act (z i) ((𝓔.old B).pow ι)) = ⊥ := by
    have := congr(Lin.Sub.pow ι (𝓔.old $bot))
    rw [𝓔.old.map_finsetInf fun _ _ => N.act.mem _ b] at this
    simp only [Lax.map_pow, 𝓔.act_original _ b]; convert this using 1 <;> ext <;> simp [funext_iff]; tauto
  have := excess_finsetInf_le₁₀ (𝓔.const C) (range n) fun i => 𝓔.act (z i) ((𝓔.old B).pow ι)
  rw [h, sum_congr rfl fun i _ => by rw [← 𝓔.act_const (z i), Emb.excess_hom_eq]] at this
  simp at this; rw [𝓔.old.rk_eq b]; linear_combination (1 - rk B) * this + exc (𝓔.const C) ((𝓔.old B).pow ι) * e

section
variable {𝓔} {ξ : PartialFieldEmb N.field k} (point : 𝓔.Over ξ)
include point

theorem tendsto_far (a : N.field A) (b : N.field B) : Tendsto (fun z => exc (N.act z A) B) (cocompact Z) (𝓝 (exc (𝓔.old A) (𝓔.const (ξ B)))) := by
  rw [excess_eq_rank_sub_rank_inf₂]; refine ((point.tendsto a (ξ B)).const_sub _).congr fun z => ?_
  rw [excess_eq_rank_sub_rank_inf₂, ← ξ.map_inf (N.act.mem z a) b, ξ.rk_eq (N.field.inf (N.act.mem z a) b), 𝓔.old.rk_eq a, (N.act z).rk_eq a]

theorem sup_eq_top_of_far (a : N.field A) (b : N.field B) (h : ∀ᶠ z in cocompact Z, N.act z A ⊔ B = ⊤) : 𝓔.old A ⊔ 𝓔.const (ξ B) = ⊤ := by
  have := ge_of_tendsto (b := 1 - rk B) (tendsto_far point a b) (h.mono fun z e => by simp [exc, e])
  exact eq_of_le_of_rk_le le_top (by simpa [exc, ξ.rk_eq b] using this)

theorem one_sub_rk_mul_le_quotRank_of_tiles (a : N.field A) (t : (ofCover N).Tiles B) : (1 - rk B) * rk (𝓔.old A) ≤ exc (𝓔.old A) (𝓔.const (ξ B)) := by
  obtain ⟨b, n, z, e, bot⟩ := t
  have pos := sub_nonneg.2 (rk_le_one B)
  have lim (u) : Tendsto (fun y => exc (N.act y A) (N.act u B)) (cocompact Z) (𝓝 (exc (𝓔.old A) (𝓔.const (ξ B)))) :=
    ((tendsto_far point a b).comp (Homeomorph.mulRight u⁻¹).isClosedEmbedding.tendsto_cocompact).congr fun y =>
      ((N.act u).exc_apply_apply (N.act.mem _ a) b).symm.trans (by rw [← N.act.mul_apply _ _ a]; simp)
  have := ge_of_tendsto' (b := rk A) (tendsto_finsetSum (range n) fun i _ => lim (z i)) fun y =>
    le_trans (by rw [bot, excess_bot₂, (N.act y).rk_eq a]) (excess_finsetInf_le₁₀ ..)
  simp at this; rw [𝓔.old.rk_eq a]; linear_combination (1 - rk B) * this + exc (𝓔.old A) (𝓔.const (ξ B)) * e

end

theorem exists_absorbs (X : K.Sub ι) (pos : 0 < ε) : ∃ B, (ofCover N).Tiles B ∧ (ofCover N).Framed B ∧ Indep X (𝓔.old B) ∧ Absorbs 𝓔.const (𝓔.old B) ε X := by
  classical
  choose B t f o h using fun w : (Finset (L.Sub Unit) × Finset {S : Set Site // S.Countable}) × ℕ =>
    exists_cover_pad N {A ∈ w.1.1 | N.field A ∧ Bdl A} (by simp) (w.1.2.countable_toSet.biUnion fun S _ => S.2) (Nat.one_div_pos_of_nat (n := w.2))
  have stable : ∀ᶠ N in atTop.map fun w => 𝓔.old (B w), Semistable 𝓔.const N := eventually_map.2 (.of_forall fun w => semistable_const_of_tiles 𝓔 (t w))
  have indep {ι : Type} [Finite ι] (X : K.Sub ι) : ∀ᶠ N in atTop.map fun w => 𝓔.old (B w), Indep X N := let ⟨S, c, x⟩ := exists_on X
    (eventually_ge_atTop ((∅, {⟨S, c⟩}), 0)).mono fun w l => On.indep_compl x (𝓔.old.on (t w).1 (On.mono (o w)
      (Set.compl_subset_compl.2 (Set.subset_biUnion_of_mem (u := Subtype.val) (x := ⟨S, c⟩) (l.1.2 (mem_singleton_self _))))))
  have closed := closed_absorbed stable @indep
  have unit {A : L.Sub Unit} (a : N.field A) : absorbed stable @indep (𝓔.old A) := closed.of_dist fun δ pos => by
    obtain ⟨A', a', b, d⟩ := SteinbergRankThree.Constants.Small.exists_bdl_dist_lt₂ N a pos
    refine ⟨𝓔.old A', fun ε pos => ?_, by rwa [𝓔.old.dist_eq a a']⟩
    obtain ⟨n, small⟩ := exists_nat_one_div_lt pos
    filter_upwards [show ∀ᶠ N in atTop.map fun w => 𝓔.old (B w), ∃ m ≥ n, Absorbs 𝓔.const N (1 / (m + 1)) (𝓔.old A') from
      (eventually_ge_atTop (({A'}, ∅), n)).mono fun w l => by
        obtain ⟨Γ, c, k⟩ := h w A' (mem_filter.2 ⟨l.1.1 (mem_singleton_self _), a', b⟩)
        refine ⟨w.2, l.2, 𝓔.base Γ, ?_⟩
        simp only [show ∀ X : K.Sub Unit, X.pow Unit = X from fun _ => by ext; simp]
        rwa [← 𝓔.eq_const_base c, ← 𝓔.old.map_sup a' (t w).1, 𝓔.old.exc_apply_apply (N.act.constants_le c) (N.field.sup a' (t w).1), 𝓔.old.rk_eq a', 𝓔.old.rk_eq (t w).1,
          𝓔.base.rk_eq c], indep (𝓔.old A')] with N ⟨m, l, h⟩ i
    exact h.near i i (by grw [dist_self, add_zero, l, small])
  let F : SubField K := ⟨⨅ g, (absorbed stable @indep).preimage (perm g).toHom, Class.closed_iInf fun g => closed.preimage (perm g), fun g _ h =>
    Class.iInf_apply.2 fun f => by simpa [Class.preimage, perm_mul] using Class.iInf_apply.1 h (f * g)⟩
  have const {ι : Type} [Finite ι] (C : k.Sub ι) : F (𝓔.const C) :=
    Class.iInf_apply.2 fun g => show absorbed _ _ (perm g _) from 𝓔.const.map_perm g C ▸ absorbed_const stable @indep _
  have old {A : L.Sub Unit} (a : N.field A) : F (𝓔.old A) :=
    Class.iInf_apply.2 fun g => show absorbed _ _ (perm g _) from 𝓔.old.map_perm g a ▸ unit (N.field.perm_mem g a)
  have le : 𝓔.const.range ≤ F := fun _ _ _ h => by obtain ⟨C, rfl⟩ := (SitedFieldEmbedding.range_apply _).1 h; exact const C
  have all : ⊤ ≤ F := 𝓔.generate ▸ sup_le le fun ι _ _ h => by
    obtain ⟨A, a, rfl⟩ := (PartialFieldEmb.range_apply _).1 h
    obtain _ | _ := isEmpty_or_nonempty ι
    · convert F.top; exact top_unique fun v _ => Subsingleton.elim 0 v ▸ zero_mem _
    obtain ⟨S, c, o⟩ := exists_on A
    obtain ⟨Φ, p, b, z, off⟩ := exists_fresh_packing L ι c
    have n : Neutral Φ := ⟨b, z⟩
    obtain ⟨Q, packs⟩ : ∃ Q, Packs Φ Q := ⟨_, p.packs⟩
    have e := packs.map_fst
    have mem {P : Class L} (h : P Φ) : P Q := by convert P.comap (f := .pull fun _ : ι => ()) (P.map (f := .fst) h); ext; simp [e]
    have φ := N.act.constants_le n
    have q := mem φ
    refine (𝓔.const.rich_range.hasPackingsAndSwaps_of_le_of_le le (le_top.trans (le_baseConstants_of_swaps 𝓔.swaps))).ample.of_inf_pow (On.indep_compl (𝓔.old.on a o) (𝓔.old.on q (mem off))) (fun h => ?_) ?_
    · have z : Q = ⊥ := rk_eq_zero.1 ((𝓔.old.rk_eq q).symm.trans (rk_eq_zero.2 h))
      have a := rk_exact .fst Φ; have b := rk_map_le .snd Φ
      rw [p.functional, e, z] at a; rw [p.target, ← a] at b; norm_num at b
    have := F.unpack (const (𝓔.base Φ)) (old (N.field.pack φ a))
    have m := N.field.pack φ a
    rw [← 𝓔.old.map_pow q, ← 𝓔.old.map_inf a (N.field.pow q), ← packs.unpack_pack, unpack]
    generalize pack Φ A = Y at this m
    simpa (disch := in_class) [← 𝓔.eq_const_base n, unpack] using this
  have x : absorbed stable @indep (perm 1 X) := Class.iInf_apply.1 (all (X := X) trivial) 1
  obtain ⟨w, k⟩ := (eventually_map.1 ((indep X).and (x ε pos))).exists
  exact ⟨_, t w, f w, by simpa using k⟩

end SteinbergForms.Descent.Transport
