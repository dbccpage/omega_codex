import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Sections.Factor.CommonSystem
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.Sections.Factor.CommonSystem

noncomputable section
namespace RankTwoForms.Hybrid.Factor₃
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Nagata SubsystemClass Varieties Lin.Sub
variable {K L : Ground} {O : Origin₃ K} {B B₀ : Ball} {u : ℕ → ℕ} {α : Type} {z : α → Centre K L} {l : α → ℕ} {R C k m : ℕ} {M : ℝ} {S S' : Set Site} {F G : ℕ → Sys (Fun K.k)}

theorem hasTerms_up (f : K.Hom L) {ξ} (r : (fam K u).Rational G) (top : Tendsto u 𝒩 atTop) (h : HasTerms ((fam K u).cls G) fun _ => ξ) :
    HasTerms ((fam L u).cls (up f G)) fun _ => f.cl ξ := by
  obtain ⟨Y, y, a, b⟩ := exists_converges r
  rw [((incl_up f a).cls_le (over_up _ r.over) (rational_up _ y.1)).antisymm ((incl_up f b).cls_le (over_up _ y.1.over) (rational_up _ r))]
  rw [(a.cls_le r.over y.1).antisymm (b.cls_le y.1.over r)] at h
  refine (HasTerms.up f y).limit (f.cl.continuous.continuousAt.tendsto.comp (tendsto_sub_nhds_zero_iff.1 ?_))
  have t := sub_self ((fam K u).cls Y) ▸ (HasTerms.cls y).sub h
  generalize (fun n => old u Y n - ξ) = d at t
  have fst (i) : Tendsto (fun n => (d n).1 i) 𝒩 (𝓝 0) := by simpa using t.fst top i
  refine (tendsto_pi_nhds.2 fst).prodMk_nhds (tendsto_zero_iff_norm_tendsto_zero.2 ?_)
  convert (((fst 0).mul (fst 1)).sub ((t.dot top t).div_const 2)).sqrt using 2
  · rw [Surf.dot_self]; ring_nf; simp
  · simp

theorem move {lam} (h : Factor₃ O z B l R u lam M C k m S) (c : S.Countable) (i : S'.Infinite) : Nonempty (Factor₃ O z B l R u lam M C k m S') := by
  have := c.to_subtype
  obtain ⟨f, inj⟩ := Countable.exists_injective_nat S
  obtain ⟨g, e⟩ := Site.exists_perm (u := fun x : S => x.1) (v := fun x => (i.natEmbedding _ (f x)).1)
    (by simp only [Subtype.val_inj, EmbeddingLike.apply_eq_iff_eq, inj.eq_iff, implies_true])
  have sub : g '' S ⊆ S' := Set.image_subset_iff.2 fun x m => Set.mem_preimage.2 (e ⟨x, m⟩ ▸ Subtype.prop _)
  have on {n} {X : (Fun L.k).Sub Unit} (o : On (S \ h.probe n) X) : On (S' \ g '' h.probe n) (perm g X) :=
    On.mono (On.image o g) (Set.image_sdiff g.injective .. ▸ Set.sdiff_subset_sdiff_left sub)
  refine ⟨{ h with
    N n := perm g (h.N n), A n := perm g (h.A n), J n := perm g (h.J n), Q n := perm g (h.Q n), A' n := perm g (h.A' n), Z a t n := perm g (h.Z a t n)
    probe n := g '' h.probe n, testSites_subset n := (Set.image_mono (h.testSites_subset n)).trans sub
    on_N n := on (h.on_N n), on_A n := on (h.on_A n), on_J n := on (h.on_J n), on_Z a t n := on (h.on_Z a t n)
    on_Q n := On.image (h.on_Q n) g, on_A' n := On.mono (On.image (h.on_A' n) g) sub
    const_N := h.const_N.mono fun _ => L.S.V.const.perm_mem g, const_J := h.const_J.mono fun _ => L.S.V.const.perm_mem g
    const_Z := h.const_Z.mono fun _ h a t => L.S.V.const.perm_mem g (h a t), const_Q n := L.S.V.const.perm_mem g (h.const_Q n)
    J_le n := (perm g).mono (h.J_le n), Z_le a t n := (perm g).mono (h.Z_le a t n), anti a n _ _ l := (perm g).mono (h.anti a n l)
    before := by simpa only [sys_perm] using h.before
    padded := by simpa only [sys_perm] using h.padded
    after := by simpa only [← Hom.map_inf, sys_perm] using h.after
    entropy := by simpa only [← Hom.map_inf, sys_perm] using h.entropy
    based := by simpa only [subsystemClassMk_perm] using h.based
    based' := by simpa only [← Hom.map_inf, subsystemClassMk_perm] using h.based'
    null := by simpa only [subsystemClassMk_perm] using h.null
    few := by simpa only [subsystemClassMk_perm] using h.few
    count := by simpa only [subsystemClassMk_perm] using h.count
    vanishes := by simpa only [subsystemClassMk_perm] using h.vanishes
    null' := by simpa only [← Hom.map_inf, subsystemClassMk_perm] using h.null'
    vanishes' := by simpa only [← Hom.map_inf, subsystemClassMk_perm] using h.vanishes'
    survives {L'} σ Y D E x := ?_ }⟩
  have off {X : (Fun L'.k).Sub Unit} (o : On S'ᶜ X) : On Sᶜ (perm g⁻¹ X) := by
    rw [← on_image_perm (g := g), perm_perm_inv, g.image_compl]; exact On.mono o (Set.compl_subset_compl.2 sub)
  refine (h.survives σ (perm g⁻¹ <| Y ·) (perm g⁻¹ <| D ·) (perm g⁻¹ <| E ·) (x.mono fun n ⟨y, d, e, oy, od, oe, l, p⟩ =>
    ⟨SubField.perm_mem _ _ y, SubField.perm_mem _ _ d, SubField.perm_mem _ _ e, ?_, off od, off oe, ?_, by rwa [Emb.excess_hom_eq]⟩)).mono fun n h => ?_
  · rwa [← on_image_perm (g := g), perm_perm_inv, g.image_compl]
  · simpa only [Hom.map_inf, SitedFieldEmbedding.map_perm, perm_inv_perm] using (perm g⁻¹).mono l
  rw [← subsystemClassMk_perm g, ← subsystemClassMk_perm g (_ ⊓ _)] at h
  simpa only [Hom.map_inf, Hom.map_sup, SitedFieldEmbedding.map_perm, perm_perm_inv] using h

theorem hull_up_const (f : K.Hom L) {X W : Sys (Fun K.k)} {Λ} (x : X.Over K.S.V.const K.S.V.field) (w : W.Over K.S.V.const K.S.V.const) (l : 0 ≤ Λ) :
    ((Fun.map f.emb).sysMap (X * W)).hull L.S.V.const Λ = X.hull K.S.V.const Λ := by
  rw [Jets.hull_map f (x.mul (w.mono le_rfl K.S.V.le)) l, Sys.hull_mul_const K.S.V.rich x.source w l]

theorem based_of {f g : K.Hom L} {Z N A : ℕ → (Fun L.k).Sub Unit} (e : f = g) (r : (fam K u).Rational G) (s : ∀ n, sys (N n) (A n) = up g G n)
    (h : ∀ᶠ n in 𝒩, L.S.V.const (Z n) ∧ Z n ≤ N n) : f.Based u fun n => subsystemClassMk (Z n) (N n) (A n) :=
  ⟨(h.and (over_up g r.over)).mono fun n h => over_subsystemClassMk.2 ⟨h.1.1, h.1.2, Sys.over_sys.1 (s n ▸ h.2)⟩, G, r, .of_forall fun n => by rw [whole_subsystemClassMk, s, e]; rfl⟩

theorem nonempty [Finite α] {g : K.Hom L} {lam} {X : (fam K u).Pad} {T : MovingFatPoint O B₀ u} (small : O.Small (rung B 0 1)) (mem : B₀.members = B.members)
    (radius : B₀.radius ≤ B.radius / (R + 1)) (lines : ∀ j : ℕ, T.Line (O.power B₀.members u ^ j * (X.sys * F))) (r : (fam K u).Rational G) (rf : (fam K u).Rational F)
    (b : ∀ a, (z a).toHom = g) (pos : ∀ a, 0 < l a) (lt : R < k) (two : 2 ≤ k) (nef : Surf.Nef lam)
    (inf : S.Infinite) (big : letI V := K.S.cls (O.prod B.members); Surf.dot V V ≤ C)
    (norm : (fam L u).NormLe (up g G) (C * M / m)) (terms : HasTerms ((fam L u).cls (up g G)) fun _ => (M / m) • lam)
    (pad : (fam L u).IsPad (up g X.sys) X.κ X.width) (swallows : (fam K u).Swallows X.sys X.κ) (var : O.variation B₀ u (G ^ m) < 1 / k ^ 2 / 3)
    (imposes : ∀ a (t : Fin (R + 1)), Imposes O (z a) (rung B R (t + 1)) (l a * u ·) (X.sys * F * G ^ m) ((O.weight (rung B R (t + 1)) * l a ^ 2 + M ^ 2 / k) * X.κ ·))
    (thin : ∀ i, (fam K u).deg (X.sys * F) i ≤ M / k ∧ (fam K u).deg (T.jets (X.sys * F)) i ≤ M / k)
    (full : letI v := M ^ 2 * Surf.dot lam lam / 2; v - M ^ 2 / k ≤ (fam L u).hull (up g (F * G ^ m)) v)
    (few : ∀ Λ ≥ 0, (fam K u).hullIn (X.sys * F * G ^ m) X.κ Λ < M ^ 2 * Surf.dot lam lam / 2 + M ^ 2 / k)
    (entropy : ∀ᶠ n in 𝒩, ((T.jets (X.sys * F) n * G n ^ m) ^ k).hull K.S.V.const (k ^ C) ≤ k ^ C / k) : Nonempty (Factor₃ O z B l R u lam M C k m S) := by
  have := Fintype.ofFinite α
  have k1 : (1 : ℝ) ≤ k := by norm_cast; omega
  obtain ⟨q, W, X', w, jets, before, after, h⟩ := exists_pair (B' := fun i : α × Fin (R + 1) => rung B R (i.2 + 1))
    lines (r.pow m) var (b ·.1) (pos ·.1) (fun _ => mem.symm) fun i => imposes i.1 i.2
  choose Y y count van using h
  have line : T.Line (X.sys * F) := by simpa only [pow_zero, one_mul] using lines 0
  have null := null_const (u := u) (.of_forall w)
  have r' := line.rational_jets.congr jets
  have o := (line.rational.mul (r.pow m)).over
  have o' : (fam L u).Over fun n => sys (q.N n) (q.A n) := funext before ▸ over_up g (line.rational.mul ((r.pow m).mul null.1)).over
  obtain ⟨J, j, zero, rel⟩ := exists_relations (c := M ^ 2 * Surf.dot lam lam / 2 + M ^ 2 / k) o' X.κ_pos fun j => by
    filter_upwards [Stable.eventually_hull_le o X.κ_pos j.cast_nonneg (few _ j.cast_nonneg), o] with n h o
    rw [before, ← mul_assoc]; exact (hull_up_const g o (w n) (mul_nonneg j.cast_nonneg (X.κ_pos n).le)).trans_le h
  obtain ⟨U, c, on⟩ := exists_on_family (Sum.elim (fun p : Fin 3 × ℕ => ![q.N, q.A, q.A'] p.1 p.2) fun p : _ × ℕ => Y p.1 p.2)
  have both {n} {X : (Fun L.k).Sub Unit} (x : On U X) (o : On (q.probe n)ᶜ X) : On ((q.sites ∪ U) \ q.probe n) X := On.inter (On.inr x) o
  have oN (n) := both (on (.inl (0, n))) (q.on_N n)
  have oA (n) := both (on (.inl (1, n))) (q.on_A n)
  let s (t : ℕ) : Finset (Fin (R + 1)) := {i | t ≤ i}
  have vanishes (a t) (le : t ≤ R) (i) (m : i ∈ s t) := van (a, i) (rung B R t) (small.mono ⟨le_rfl, by have := B.pos; simp only [rung]; field_simp; norm_cast; omega⟩) mem.symm <| by
    have := B.pos
    have : (t : ℝ) ≤ i.1 := by simpa [s] using m
    grw [radius]; simp only [rung]; field_simp; push_cast; linarith
  have self {t} (l : t ≤ R) : ⟨t, by omega⟩ ∈ s t := by simp [s]
  have const_Z : ∀ᶠ n in 𝒩, ∀ a t, L.S.V.const ((s t).sup fun i => Y (a, i) n) :=
    (eventually_all.2 fun i : α × _ => (vanishes i.1 0 R.zero_le i.2 (by simp [s])).1.1).mono fun n h a t => Class.finsetSup _ fun i _ => (over_subsystemClassMk.1 (h (a, i))).1
  have spread (a t n) : q.Q n ⊓ (s t).sup (fun i => Y (a, i) n) = (s t).sup fun i => q.Q n ⊓ Y (a, i) n := by
    simpa [inf_comm] using finsetSup_inf_pow (s := s t) fun i _ => (On.indep_compl (q.on_Q n) (y (a, i) n).2).symm
  refine move (S := q.sites ∪ U) { q with
    J, Z a t n := (s t).sup fun i => Y (a, i) n
    testSites_subset n := (q.testSites_subset n).trans Set.subset_union_left
    on_N := oN, on_A := oA, on_J n := (j n).2 _ (oN n) (oA n), on_A' n := On.inr (on (.inl (2, n)))
    on_Z a t n := Class.finsetSup _ fun i _ => both (on (.inr ((a, i), n))) (y _ n).2
    const_N := o'.mono fun _ o => (Sys.over_sys.1 o).1, const_J := rel.mono fun _ => And.left
    const_Z, based a t := based_of (b a) (line.rational.mul ((r.pow m).mul null.1)) before (const_Z.mono fun n h => ⟨h a t, Finset.sup_le fun i _ => (y _ n).1⟩)
    based' a t := based_of (b a) (r'.mul ((r.pow m).mul null.1)) after
      (const_Z.mono fun n h => ⟨Class.inf _ (q.const_Q n) (h a t), inf_le_inf_left _ (Finset.sup_le fun i _ => (y _ n).1)⟩)
    J_le n := (j n).1, Z_le a t n := Finset.sup_le fun i _ => (y _ n).1, anti a n _ _ l := Finset.sup_mono fun _ => by simpa [s] using l.trans
    G := up g G, T := up g X.sys, X := up g (F * G ^ m * W), U := up g (X.sys * F * W), U' := up g (X' * W), κ := X.κ, width := X.width, terms, norm, pad
    before n := by simp only [before, map_mul, map_pow, Pi.mul_apply, Pi.pow_apply]; ac_rfl
    after n := by simp only [after, map_mul, map_pow, Pi.mul_apply, Pi.pow_apply]; ac_rfl
    padded n := by simp only [before, map_mul, map_pow, Pi.mul_apply, Pi.pow_apply]; ac_rfl
    rational := rational_up g (line.rational.mul null.1), rational' := rational_up g (r'.mul null.1)
    thin i := by rw [deg_up g (line.rational.mul null.1).over, deg_mul line.rational null.1, null.deg, add_zero]; exact (thin i).1
    thin' i := by rw [deg_up g (r'.mul null.1).over, deg_mul r' null.1, null.deg, add_zero, ← deg_congr (𝓕 := fam K u) jets]; exact (thin i).2
    swallows := (Jets.changes g u).absorbs_baseChange X.over X.κ_pos swallows
    isOver := over_up g ((rf.mul (r.pow m)).mul null.1).over
    full := full.trans ?_, null := zero, null' := ?_, few := rel.mono fun _ => And.right
    count a t le := (count (a, ⟨t, by omega⟩)).mono fun n h => le_trans ?_ (h.trans ?_)
    vanishes a t le := (Vanishing.sup (fun i m => (vanishes a t le i m).1) ⟨_, self le⟩).2.trans (by simp)
    vanishes' a t le := ?_
    survives σ Y D E h := (q.survives σ Y D E (h.mono fun n ⟨y, d, e, oy, od, oe, l⟩ => ⟨y, d, e, oy, On.mono od (by simp), On.mono oe (by simp), l⟩)).mono fun n h => ?_
    entropy := ?_ } (q.countable.union c) inf
  all_goals have err : 3 * (1 / k ^ 2 / 3 : ℝ) ≤ 1 / k := by field_simp; exact k1
  · have o := over_up g (rf.mul (r.pow m)).over
    rw [map_mul _ _ W]
    refine (covers_mul o (null.up g).1.over).hull_le (o.mul (null.up g).1.over) o ?_
    have := nef.dot_nonneg nef; positivity
  · filter_upwards [q.survives L.id J ⊤ ⊥ (rel.mono fun n h => ⟨h.1, Class.top _, Class.bot _, (j n).2 _ (q.on_N n) (q.on_A n), Class.top _, Class.bot _,
      by simpa using (j n).1, by simp⟩), zero.eventually_le_const (u := (1 / k ^ 2 : ℝ)) (by positivity)] with n h zero
    have e (X : (Fun L.k).Sub Unit) : Fun.map L.id.emb X = X := by simp
    simp only [e, Pi.top_apply, Pi.bot_apply, inf_top_eq, sup_bot_eq] at h
    linarith [(abs_le.1 h).2, show 2 * (1 / k ^ 2 : ℝ) ≤ 1 / k by field_simp; exact_mod_cast two]
  · simp only [colength_subsystemClassMk]
    exact div_le_div_of_nonneg_right (sub_le_sub_left (rk_mono (Finset.le_sup (f := fun i => Y (a, i) n) (self le))) _) (exc_nonneg ..)
  · have := X.κ_pos n
    grw [weight_le small le, big]
  · simp only [spread]
    refine (Vanishing.sup (fun i m => (vanishes a t le i m).2) ⟨_, self le⟩).2.trans ?_
    grw [show (s t).card ≤ k from (Finset.card_le_univ _).trans (by simpa)]; field_simp; rfl
  · linarith [(abs_le.1 h).1]
  · filter_upwards [entropy, jets, (r'.mul (r.pow m)).over] with n h e o
    rw [after, ← mul_assoc, up_apply, ← map_pow, Pi.mul_apply, mul_pow, hull_up_const g (o.pow k) ((w n).pow k) (by positivity)]
    rwa [e] at h

end RankTwoForms.Hybrid.Factor₃
