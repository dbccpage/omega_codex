import Gln.GaussianModel.Foundations.Galois.Roots.AbsorbingFactor
import Gln.GaussianModel.MaassForms.RichFields.SubspaceComparison

noncomputable section
namespace RankTwoForms.Eigen
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Function Set

variable {L N : Lin} [Sited L] [Complete L] [Sited N] {R : Set Site}

theorem exists_hidden (c : R.Countable) (x : Galois.Point L N) :
    ∃ (L' N' : Lin) (_ : Sited L') (_ : Sited N') (_ : Complete L') (y : Galois.Point L' N') (a : Emb L' L) (a' : Emb N' N) (b : Emb L L'),
      (∀ {ι : Type} [Finite ι] (X : L'.Sub ι), a' (y X) = x (a X) ∧ ∀ g, ∃ k : Perm Site, (∀ s ∈ R, k s = s) ∧ a (perm g X) = perm k (a X)) ∧
      (∀ {ι κ : Type} [Finite ι] [Finite κ] {X : L'.Sub ι} {Y : L'.Sub κ}, Indep X Y → IndepOver R (a X) (a Y)) ∧
      ∀ {ι : Type} [Finite ι] (X : L.Sub ι), (∃ k : Perm Site, (∀ s ∈ R, k s = s) ∧ a (b X) = perm k X) ∧
        (∀ g : Perm Site, (∀ s ∈ R, g s = s) → b (perm g X) = perm g (b X)) ∧ ∀ S, On (R ∪ S) X → On S (b X) := by
  classical
  obtain ⟨e⟩ : Nonempty (Site ≃ {s // s ∉ R}) := Cardinal.eq.1 (Cardinal.mk_compl_of_infinite R (c.le_aleph0.trans_lt (by simp))).symm
  have fix (g : Perm Site) {t} (m : t ∈ R) : g.extendDomain e t = t := g.extendDomain_apply_not_subtype e (not_not.2 m)
  have split t : t ∈ R ∨ ∃ s, e s = t := (em _).imp_right fun m => ⟨e.symm ⟨t, m⟩, by simp⟩
  have inj : Injective fun s => (e s).1 := Subtype.val_injective.comp e.injective
  obtain ⟨L', N', _, _, _, y, a, a', b, inv, val, q⟩ : ∃ (L' N' : Lin) (_ : Sited L') (_ : Sited N') (_ : Complete L') (y : Galois.Point L' N') (a : Emb L' L)
      (a' : Emb N' N) (b : Emb L L'), (∀ {ι : Type} [Finite ι] (X : L.Sub ι), a (b X) = X) ∧ (∀ {ι : Type} [Finite ι] (X : L'.Sub ι), a' (y X) = x (a X)) ∧
      ∀ {ι : Type} [Finite ι] (g : Perm Site) (X : L'.Sub ι), a (perm g X) = perm (g.extendDomain e) (a X) := by
    let hide (L : Lin) (_ : Sited L) : id (Sited L) := ⟨fun g => perm (g.extendDomain e), by simp, by simp [← perm_mul], fun X => by
      obtain ⟨S, c, o⟩ := exists_on X
      refine ⟨_, c.preimage inj, fun g f => On.fixed o fun t m => ?_⟩
      obtain r | ⟨s, rfl⟩ := split t
      exacts [fix g r, by simp [f s m]]⟩
    exact ⟨L, N, hide L ‹_›, hide N ‹_›, ‹Complete L›, @Galois.Point.mk _ _ (hide L ‹_›) (hide N ‹_›) x.toSpec fun _ X => x.map_perm _ X,
      Emb.id L, Emb.id N, Emb.id L, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  let j t := if t ∈ R then t else e t
  obtain ⟨s, h⟩ := exists_shift L (j := j) fun x y => by have := (e x).2; have := (e y).2; have := @inj x y; grind
  have lies {ι : Type} [Finite ι] {X : L'.Sub ι} {S : Set Site} (s : S.Countable) (o : On S X) : On (R ∪ (fun s => (e s).1) '' S) (a X) := by
    refine (on_iff (c.union (s.image _))).2 fun g f => ?_
    have p t : g t ∉ R ↔ t ∉ R := by have := g.injective.eq_iff (a := g t) (b := t); grind
    have := q (e.symm.permCongr (g.subtypePerm p)) X
    rw [On.fixed o fun t m => by simp [f _ (.inr ⟨t, m, rfl⟩)]] at this
    refine (On.congr (on_univ _) fun t _ => ?_).trans this.symm
    obtain r | ⟨t, rfl⟩ := split t
    exacts [by rw [fix _ r, f t (.inl r)], by simp]
  refine ⟨L', N', ‹_›, ‹_›, ‹_›, y, a, a', b.comp s, fun X => ⟨val X, fun g => ⟨_, fun _ => fix g, q g X⟩⟩, fun i => ?_, fun X => ⟨?_, fun g f => ?_, fun S o => ?_⟩⟩
  · obtain ⟨S, T, s, t, d, p, q⟩ := i.exists_countable
    have := (disjoint_image_iff inj).2 d
    exact On.indepOver (lies s p) (lies t q) (by rw [← union_inter_distrib_left, this.inter_eq, union_empty])
  · obtain ⟨S, t, o⟩ := exists_on X
    obtain ⟨g, k⟩ := Site.exists_extend (c.union t) h.injective.injOn
    exact ⟨g, by grind, (inv _).trans (h.eq o fun t m => k t (.inr m))⟩
  · rw [← a.eq_iff, q, Emb.comp_apply, Emb.comp_apply, inv, inv]
    refine (h.comp (isShift_perm g)).congr ((isShift_perm _).comp h) (on_univ X) fun t _ => ?_
    by_cases m : t ∈ R
    · simp [j, m, f, fix]
    · simp [j, m, show g t ∉ R from fun k => m (g.injective (f _ k) ▸ k)]
  · obtain ⟨T, l, n, o⟩ := On.exists_countable o
    refine ⟨T ∩ S, inter_subset_right, n.mono inter_subset_left, fun g f => ?_⟩
    rw [← a.eq_iff, q, Emb.comp_apply, inv]
    refine ((isShift_perm _).comp h).congr h o fun t k => ?_
    by_cases m : t ∈ R
    · simp [j, m, fix]
    · simp [j, m, f t ⟨k, (l k).resolve_left m⟩]

theorem exists_hidden_field (c : R.Countable) (x : Galois.Point L N) (P : Class L)
    (st : ∀ {ι : Type} [Finite ι] {X : L.Sub ι} {g : Perm Site}, (∀ s ∈ R, g s = s) → P X → P (perm g X))
    (h : ∀ {ι κ : Type} [Finite ι] [Finite κ] {X : L.Sub ι} {Y : L.Sub κ}, P X → P Y → IndepOver R X Y →
      rk ((x X).tens (x Y)) = rk X * rk Y ∧ rk (X.tens Y) = rk X * rk Y) :
    ∃ (F N' : Lin) (_ : Tensor F) (_ : Complete F) (_ : Sited N') (y : Galois.Point F N') (b : PartialRankEmbedding P F),
      (∀ {ι κ : Type} [Finite ι] [Finite κ] {X : F.Sub ι} {Y : F.Sub κ}, Indep X Y → rk ((y X).tens (y Y)) = rk X * rk Y) ∧
      (∀ {ι κ : Type} [Finite ι] [Finite κ] {X : L.Sub ι} (f : Mat κ ι), P X → rk ((y (b X)).comap f) = rk ((x X).comap f)) ∧
      (∀ {ι : Type} [Finite ι] {X : L.Sub ι} {g : Perm Site}, P X → (∀ s ∈ R, g s = s) → b (perm g X) = perm g (b X)) ∧
      ∀ {ι : Type} [Finite ι] {X : L.Sub ι} {S}, P X → On (R ∪ S) X → On S (b X) := by
  obtain ⟨L', N', _, _, _, y, a, a', b, ha, indep, hb⟩ := exists_hidden c x
  let Q := (P.preimage a.toHom).closure
  have stable {ι : Type} [Finite ι] (g) {X : L'.Sub ι} (m : Q X) : Q (perm g X) := map_mem_closure (perm g).continuous m fun X m =>
    let ⟨k, f, e⟩ := (ha X).2 g; show P (a _) from e ▸ st f m
  have key {ι κ : Type} [Finite ι] [Finite κ] {X : L'.Sub ι} {Y : L'.Sub κ} (p : Q X) (q : Q Y) (i : Indep X Y) :
      rk ((y X).tens (y Y)) = rk X * rk Y ∧ rk (X.tens Y) = rk X * rk Y := by
    have approx {ι : Type} [Finite ι] {X : L'.Sub ι} {S T : Set Site} (m : Q X) (s : S.Countable) (t : T.Countable) (o : On S X) (d : Disjoint T S) :
        ∃ (A : ℕ → L'.Sub ι) (U : Set Site), Filter.Tendsto A .atTop (nhds X) ∧ (S ∪ U).Countable ∧ Disjoint (S ∪ U) T ∧ ∀ n, P (a (A n)) ∧ On (S ∪ U) (A n) := by
      obtain ⟨A, m, lim⟩ := Class.closure_iff_seq.1 m
      obtain ⟨U, u, p⟩ := exists_on_family A
      obtain ⟨g, f, k⟩ := exists_copy s (u.mono sdiff_le) t (disjoint_sdiff_right (t := U))
      refine ⟨fun n => perm g (A n), _, On.fixed o f ▸ ((perm g).continuous.tendsto _).comp lim, s.union ((u.mono sdiff_le).image g), (d.union_right k).symm,
        fun n => ⟨?_, On.copy (On.mono (p n) (by grind)) f⟩⟩
      obtain ⟨k, f, e⟩ := (ha (A n)).2 g; exact e ▸ st f (m n)
    obtain ⟨S, T, s, t, d, oX, oY⟩ := i.exists_countable
    obtain ⟨A, U, l, u, d, p⟩ := approx p s t oX d.symm
    obtain ⟨B, V, l', -, d, q⟩ := approx q t u oY d
    have lim {M : Lin} [Ranked M] (z : Spec L' M) (e : ∀ n, rk ((z (A n)).tens (z (B n))) = rk (A n) * rk (B n)) : rk ((z X).tens (z Y)) = rk X * rk Y := by
      have c : Continuous fun v : L'.Sub ι × L'.Sub κ => rk ((z v.1).tens (z v.2)) - rk v.1 * rk v.2 := by fun_prop
      have := (c.tendsto (X, Y)).comp (l.prodMk_nhds l')
      simp only [comp_def, e, sub_self, tendsto_const_nhds_iff] at this; linarith
    have e n := h (p n).1 (q n).1 (indep (On.indep (p n).2 (q n).2 d.symm))
    exact ⟨lim y.toSpec fun n => by rw [← a'.rk_eq]; simpa [tens, (ha _).1] using (e n).1,
      by simpa using lim (Emb.id L').toSpec fun n => by rw [← a.rk_eq]; simpa [tens] using (e n).2⟩
  let tensor : Tensor Q.lin := { toSited := Q.stableClassSited stable, rk_tens := fun {_ _ _ _ S X Y} p q => by
                                   rw [← Q.rk_incl]; simpa [tens] using (key (Q.incl_mem X) (Q.incl_mem Y) ⟨S, (Q.on_incl @stable).2 p, (Q.on_incl @stable).2 q⟩).2 }
  have mem ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄ (m : P X) : Q (b X) := subset_closure (let ⟨k, f, e⟩ := (hb X).1; show P (a _) from e ▸ st f m)
  obtain ⟨β, e⟩ : ∃ β : PartialRankEmbedding P Q.lin, ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, P X → Q.incl (β X) = b X :=
    ⟨Q.retractEmb.comp (b.toPartialRankEmbedding P) mem, fun m => congrArg (Q.incl ·) (Q.retract_apply (mem m))⟩
  refine ⟨Q.lin, N', tensor, Q.complete_lin (Class.closed_closure _), inferInstance, ⟨⟨y.toLax.comp Q.emb.toLax, fun X => y.rk_eq _⟩, fun g X => y.map_perm g (Q.incl X)⟩, β,
    fun {_ _ _ _ X Y} ⟨S, p, q⟩ => (key (Q.incl_mem X) (Q.incl_mem Y) ⟨S, (Q.on_incl @stable).2 p, (Q.on_incl @stable).2 q⟩).1, fun {_ _ _ _ X} f m => ?_,
    fun m f => Q.incl_eq_iff.1 ?_, fun m o => (Q.on_incl @stable).1 (e m ▸ (hb _).2.2 _ o)⟩
  · obtain ⟨k, -, r⟩ := (hb X).1
    show rk ((y (Q.incl _)).comap f) = _
    rw [e m, ← a'.rk_eq, Hom.map_comap, (ha _).1, r, x.map_perm, ← Hom.map_comap, Emb.rk_eq]
  · rw [Q.incl_perm @stable, e m, e (st f m), (hb _).2.1 _ f]

end RankTwoForms.Eigen
