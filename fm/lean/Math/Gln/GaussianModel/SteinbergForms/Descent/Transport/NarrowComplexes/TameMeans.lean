import Gln.GaussianModel.SteinbergForms.Descent.Transport.NarrowComplexes.TwistedCone

noncomputable section

namespace SteinbergForms.Descent.Transport
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Cx Filter Topology Finset
open GaussianFoundations.Laurent (Op)

variable {k K F : Lin} [Tensor k] [Tensor K] [Tensor F] {J W : Type} [Preorder J] {G : Cx F J} {l : Filter W}

variable (K G) in
structure Like where
  sub : ℤ → J → K.Sub G.ι
  mono (n) : Monotone (sub n)
  d_mem {n j x} : x ∈ sub n j → G.d.app x ∈ sub (n + 1) j
  bounded : ∀ᶠ n in cofinite, ∀ j, sub n j = ⊥

namespace Like
variable (M N : Like K G)

abbrev cx : Cx K J := { ι := G.ι, d := G.d, sub := M.sub, dd := G.dd, mono := M.mono, d_mem := M.d_mem, bounded := M.bounded }

abbrev inf : Like K G := ⟨fun n j => M.sub n j ⊓ N.sub n j, fun n => (M.mono n).inf (N.mono n), fun h => ⟨M.d_mem h.1, N.d_mem h.2⟩,
  M.bounded.mono fun _ h _ => by simp [h]⟩

abbrev sup : Like K G := ⟨fun n j => M.sub n j ⊔ N.sub n j, fun n => (M.mono n).sup (N.mono n), fun h => by
  obtain ⟨a, p, b, q, rfl⟩ := Lin.Sub.mem_sup.1 h; exact Lin.Sub.mem_sup.2 ⟨_, M.d_mem p, _, N.d_mem q, (map_add ..).symm⟩,
  (M.bounded.and N.bounded).mono fun _ h _ => by simp [h]⟩

abbrev cut (X : F.Sub Unit) (x : K.Sub Unit) : Like K (G.cut X) := ⟨(M.cx.cut x).sub, (M.cx.cut x).mono, (M.cx.cut x).d_mem, (M.cx.cut x).bounded⟩

@[simps] def incl : (M.inf N).cx.Hom (M.sup N).cx := ⟨1, by simp, fun {n j _} h => by rw [Mat.one_app]; exact le_sup_left (a := M.sub n j) h.1⟩

end Like

structure Tracking.Follows (t : Tracking K F l) (M : W → Like K G) : Prop where
  confined : Confined fun w => (M w).cx
  rel (n j) : t.rel (G.sub n j) fun w => (M w).sub n j

namespace Tracking
variable {t : Tracking K F l} {M N : W → Like K G}

theorem Follows.inf (p : t.Follows M) (q : t.Follows N) : t.Follows fun w => (M w).inf (N w) :=
  ⟨p.confined.mono fun _ h w j => le_bot_iff.1 (inf_le_left.trans (h w j).le), fun n j => inf_idem (G.sub n j) ▸ t.inf (p.rel n j) (q.rel n j)⟩

theorem Follows.sup (p : t.Follows M) (q : t.Follows N) : t.Follows fun w => (M w).sup (N w) :=
  ⟨(Eventually.and p.confined q.confined).mono fun _ h w j => _root_.sup_eq_bot_iff.2 ⟨h.1 w j, h.2 w j⟩,
    fun n j => sup_idem (G.sub n j) ▸ t.sup (p.rel n j) (q.rel n j)⟩

theorem Follows.cut (p : t.Follows M) {X x} (r : t.rel X x) : t.Follows fun w => (M w).cut X (x w) := ⟨p.confined.cut x, fun n j => t.inf (p.rel n j) (t.pow r)⟩

theorem within_of_eventually {ι : Type} [Finite ι] {X : F.Sub ι} {x} {R : W → Class K} (r : t.rel X x) (h : ∀ᶠ w in l, R w (x w)) : t.within R X := by
  classical
  exact ⟨fun w => if R w (x w) then x w else ⊥, t.near fun ε pos => ⟨X, x, r, by simp [pos.le], h.mono fun _ h => by simp [h, pos.le]⟩,
    fun w => by dsimp only; split; exacts [‹_›, Class.bot _]⟩

theorem exists_follows [Fintype J] {R : W → J → Class K} (mono : ∀ w, Monotone (R w)) (h : ∀ n j, t.within (R · j) (G.sub n j)) :
    ∃ M : W → Like K G, t.Follows M ∧ ∀ w, (M w).cx.In (R w) := by
  classical
  have h (n j) : ∃ x, t.rel (G.sub n j) x ∧ (∀ w, R w j (x w)) ∧ (G.sub n j = ⊥ → x = ⊥) := by
    by_cases e : G.sub n j = ⊥; exacts [⟨⊥, e ▸ t.bot, fun _ => Class.bot _, fun _ => rfl⟩, (h n j).imp fun _ h => ⟨h.1, h.2, (e.elim ·)⟩]
  choose x r m z using h
  let y (w n j) := ({i | i ≤ j} : Finset J).sup fun i => x n i w
  have up (w n) : Monotone (y w n) := fun _ _ l => sup_mono (monotone_filter_right _ fun _ _ h => h.trans l)
  have zero : ∀ᶠ n in cofinite, ∀ w j, y w n j ⊓ (y w (n + 1) j).comap G.d = ⊥ := G.bounded.mono fun n h _ _ => by simp [y, z n _ (h _)]
  have rel (n j) : t.rel (G.sub n j) (y · n j) := by
    convert t.finsetSup (s := {i | i ≤ j}) (r n); exact le_antisymm (le_sup (by simp)) (Finset.sup_le fun _ h => G.mono n (mem_filter.1 h).2)
  have mem (w n j) : R w j (y w n j) := Class.finsetSup _ fun i h => mono w (mem_filter.1 h).2 (m n i w)
  refine ⟨fun w => ⟨fun n j => y w n j ⊓ (y w (n + 1) j).comap G.d, fun n => (up w n).inf fun _ _ l => comap_mono _ (up w _ l),
    fun h => Lin.Sub.mem_inf.2 ⟨h.2, by simp⟩, zero.mono fun _ h => h w⟩, ⟨zero, fun n j => ?_⟩, fun w n j => Class.inf _ (mem ..) (Class.comap _ (mem ..))⟩
  convert t.inf (rel n j) (t.comap G.d (rel (n + 1) j)); exact left_eq_inf.2 fun _ => G.d_mem

end Tracking

def kept (δ : Op K) : Class K where
  Mem X := ∀ v ∈ X, (fun a => δ (v a)) ∈ X
  top := by simp
  inf p q v h := ⟨p v h.1, q v h.2⟩
  map p := by rintro _ ⟨v, h, rfl⟩; exact ⟨_, p v h, funext (app_op δ _ v)⟩
  comap {_ _ _ _ f _} p v h := Lin.Sub.mem_comap.2 (funext (app_op δ f v) ▸ p _ h)

theorem Mixing.exists_follows [Fintype J] {i : SitedFieldEmbedding k K} {e : SitedFieldEmbedding K F} {B S P Z} (m : Mixing i e B S P) {Q : J → Class K} (mono : Monotone Q)
    (c : Set.Countable Z) (d : Disjoint Z P) (mem : ∀ j, (On Zᶜ : Class K) ≤ Q j) (g : G.In fun j => plain (e.comp i) ((Q j).preimage i.toHom ⊓ On Pᶜ) P) (b) :
    ∃ M : m.W → Like K G, m.track.Follows M ∧ ∀ w, (M w).cx.In fun j => Q j ⊓ (On (m.stage w).sitesᶜ ⊓ kept ((m.stage w).rem b)) := by
  refine Tracking.exists_follows (fun _ => mono.inf monotone_const) fun n j => plain_le
    (fun _ _ => closure_subset_iff_isClosed.1 fun X h => (m.dom X).elim fun _ r => m.track.within_of_closure r h) (fun _ _ X o => ?_) (fun _ _ X o => ?_) (g n j)
  · obtain ⟨x, r, h⟩ := m.priv b o
    refine Tracking.within_of_eventually r ((m.large.eventually (p := (Z ⊆ ·)) ⟨Z, d.subset_compl_right, c, fun _ => id⟩).mono fun w l => ?_)
    exact ⟨mem j (On.mono (h w).1 (Set.compl_subset_compl.2 (l.trans Set.subset_union_right))), On.mono (h w).1 (by simp), (h w).2⟩
  · exact Tracking.within_of_eventually (m.const o.2) ((m.large.eventually (shared_on (i.on o.2))).mono fun w z =>
      ⟨o.1, On.mono z (m.stage w).disjoint.subset_compl_left, fun _ => Op.apply_mem (On.indep_compl z ((m.stage w).on_rem b))⟩)

end SteinbergForms.Descent.Transport
