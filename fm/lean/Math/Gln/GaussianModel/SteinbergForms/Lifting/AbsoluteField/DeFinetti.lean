import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.Criterion
import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.LimitSystem

noncomputable section

namespace SteinbergForms.Lifting.Field
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Equiv SteinbergRankThree.Bundles SteinbergRankThree.Bundles.DeFinettiTheory
open GaussianFoundations.Laurent (Op Products)
open RamanujanBound (moveOp)

variable {k K M N : Lin} {ι I : Type} [Finite ι]

theorem stable_iff_le {r : Op N} {X : N.Sub ι} :
    stable r X ↔ (X.comap .fst ⊓ .inter fun i : ι => r.graph.comap (.pull (Sum.map (fun _ => i) fun _ => i))) ≤ X.comap .snd :=
  ⟨fun h x ⟨a, b⟩ => by simp [mem_graph] at b; simpa [b] using h _ a, fun h x m => by simpa using @h (Sum.elim x fun i => r (x i)) (by simpa [mem_graph])⟩

def stabiliser (X : N.Sub ι) : Subring (Op N) where
  carrier := {r | stable r X}
  zero_mem' _ _ := zero_mem X
  one_mem' _ := id
  neg_mem' h x m := neg_mem (h x m)
  add_mem' h k x m := add_mem (h x m) (k x m)
  mul_mem' h k x m := h _ (k x m)

variable [Ranked N]

theorem stable_lim {𝒰 : Ultrafilter I} {L : I → Lin} [∀ i, Ranked (L i)] (Λ : Ultra 𝒰 L N) {r : ∀ i, Op (L i)} {s : Op N} {X : ∀ i, (L i).Sub ι}
    (e : s.graph = Λ.lim fun i => (r i).graph) (h : ∀ᶠ i in 𝒰, stable (r i) (X i)) : stable s (Λ.lim X) := by
  simpa [stable_iff_le, e] using Λ.lim_mono (h.mono fun _ => stable_iff_le.1)

variable [Tensor k] [Sited M] {γ : Op k → M.Sub (Unit ⊕ Unit)}

variable (γ) in
def JoinableValues (φ : ∀ {ι : Type} [Finite ι], M.Sub ι → N.Sub ι) : Prop :=
  SolvesCountableSystems (fun b (r : Op N) => r.graph = φ (γ b)) fun T r => ∀ ⦃ι : Type⦄ [Finite ι] (X : M.Sub ι), On Tᶜ X → stable r (φ X)

theorem JoinableValues.lim {𝒰 : Ultrafilter I} {L : I → Lin} [∀ i, Ranked (L i)] (Λ : Ultra 𝒰 L N) {φ : ∀ i {ι : Type} [Finite ι], M.Sub ι → (L i).Sub ι}
    (h : ∀ i, JoinableValues γ (@φ i)) : JoinableValues γ fun X => Λ.lim (φ · X) :=
  let ⟨f, e⟩ := exists_limOp Λ
  (SolvesCountableSystems.pi h).map f (fun _ _ h => by simp [e, h]) fun _ _ _ h _ _ X o => stable_lim Λ (e _) (.of_forall (h · X o))

theorem JoinableValues.cut {s : State M} (h : JoinableValues γ (s.φ ·)) (copy : ∀ (g : Perm Site) b, γ (g • b) = perm g (γ b)) (c : s.Cut) (b) : JoinableValues γ ((c.state b).φ ·) := by
  obtain ⟨p, e⟩ := exists_inducedHom (piece c.proper b) (stabiliser (c.B.eval s.φ)).subtype (fun a => by cases b; exacts [Class.top _, a.2])
    fun a => by cases b; exacts [a.2, Class.bot _]
  refine (SolvesCountableSystems.move h c.e).restrict p (fun T r _ h => (stable _).map ((stable _).comap (h _ (On.mono c.off (by simp))))) (fun a r h => ?_)
    fun T r _ h _ _ X o => (e r).2 (h _ (On.mono (on_move_image c.e o) (Set.image_compl_subset c.e.injective)))
  obtain ⟨S, t, o, o'⟩ := Site.exists_large ((eventually_on a.graph).and (eventually_on (γ a)))
  obtain ⟨g, q⟩ := Site.exists_extend t c.e.injective.injOn
  exact (e r).1.trans (congrArg _ (h.trans (congrArg _ (by rw [moveOp_eq o q, copy]; exact (TestsBoundedBy.move_eq o' q).symm))))

variable [Complete k] [IsRich k] (q : ℚ →+* Op k)
include q

theorem absolute_of_closure {F E : Lin} [Sited F] [Sited E] {φ : Lax M F} {h : ∀ {ι : Type} [Finite ι] (g) (X : M.Sub ι), φ (perm g X) = perm g (φ X)}
    (m : .of φ @h ∈ closure {s : State M | JoinableValues γ (s.φ ·)}) (j : SitedFieldEmbedding k E) (i : SitedFieldEmbedding E F)
    (le : ∀ {ι : Type} [Finite ι] (X : E.Sub ι), (State.of φ h).values.closure (i X)) (const : ∀ b, φ (γ b) = i (j b.graph)) : Absolute j := by
  obtain ⟨I, l, _, t, R, p, r⟩ := State.exists_net m
  obtain ⟨N₀, _, ⟨Λ⟩⟩ := Ultra.exists (.of l) fun i => (t i).N
  obtain ⟨N, _, ⟨Γ⟩⟩ := Ultra.exists (hyperfilter ℕ) fun _ => N₀
  have := Γ.complete
  let V : Class F := (State.of φ h).values
  obtain ⟨ψ, e⟩ := Matching.exists_pEmb (P := V) ⟨fun X Y => ∃ Z, R.Rel X Z ∧ Y = Γ.lim fun _ => Λ.lim Z, ⟨_, R.top, by simp⟩,
    fun ⟨_, a, e⟩ ⟨_, b, d⟩ => ⟨_, R.inf a b, by simp [e, d]⟩, fun f _ _ ⟨_, a, e⟩ => ⟨_, R.map f a, by simp [e]⟩,
    fun f _ _ ⟨_, a, e⟩ => ⟨_, R.comap f a, by simp [e]⟩, fun ⟨Z, a, e⟩ => e ▸ (tendsto_nhds_unique (Γ.tendsto_rk _) tendsto_const_nhds).trans
      (tendsto_nhds_unique (Λ.tendsto_rk Z) ((R.tendsto a).mono_left (Ultrafilter.of_le l)))⟩
    fun _ _ X ⟨A, e⟩ => ⟨_, _, (show A.eval φ = X from e ()) ▸ (show R.Rel (A.eval φ) _ from R.map A.p (R.comap A.f (r A.X))), rfl⟩
  have v {ι : Type} [Finite ι] (X : M.Sub ι) : V (φ X) := formulas_value _ X
  replace le {ι : Type} [Finite ι] (X : E.Sub ι) : V.closure (i X) := le X
  let σ : Emb E N := ⟨.mk' (fun X => ψ.closure (i X)) (by simp [ψ.closure.map_inf, le]) (by simp [ψ.closure.map_map, le]) (by simp [ψ.closure.map_comap, le]),
    fun X => (ψ.closure.rk_eq (le X)).trans (i.rk_eq X)⟩
  have s {ι : Type} [Finite ι] (X : E.Sub ι) : σ X = ψ.closure (i X) := rfl
  refine SolvesCountableSystems.absolute q j (Op.mapHom σ.toHom) (by simp [Norm.norm, Op.range, ← Hom.map_map])
    (SolvesCountableSystems.map (JoinableValues.lim Γ fun _ => JoinableValues.lim Λ p) (.id _) (fun b x g => Op.graph_inj.1 ?_) fun T x c w a ⟨U, sub, u, fix⟩ => stable_graph.1 ?_)
  · simpa only [Op.mapHom_apply, Op.graph_map, s, ← const, ψ.closure_apply (v _), e ⟨_, r _, rfl⟩]
  obtain ⟨Z, z, lim⟩ := mem_closure_iff_seq_limit.1 (le a.graph)
  choose A z using z
  obtain ⟨S, d, o⟩ := Site.exists_large (eventually_countable_forall.2 fun n => eventually_on (A n).X)
  obtain ⟨g, f, d⟩ := Site.exists_move_off u d c (Set.subset_compl_iff_disjoint_right.1 sub)
  have y n : perm g (Z n) = ((φ (perm g (A n).X)).comap (A n).f).map (A n).p := by rw [← show _ = Z n from z n ()]; simp [Formula.eval, h]
  have mem n : V (perm g (Z n)) := y n ▸ V.map (V.comap (v _))
  rw [Op.mapHom_apply, Op.graph_map, ← fix g f, s]
  refine IsClosed.mem_of_tendsto (s := {X | stable x X}) (b := atTop) (f := fun n => ψ.closure (perm g (Z n))) ?_ ?_ (.of_forall fun n => ?_)
  · simp only [stable_iff_le]; exact isClosed_le (by fun_prop) (by fun_prop)
  · refine tendsto_iff_dist_tendsto_zero.2 ((tendsto_iff_dist_tendsto_zero.1 lim).congr fun n => ?_)
    rw [ψ.closure.dist_eq (subset_closure (mem n)) (le _)]; simp
  rw [ψ.closure_apply (mem n), y, ψ.map_map _ (V.comap (v _)), ψ.map_comap _ (v _), e ⟨_, r _, rfl⟩]
  exact (stable _).map ((stable _).comap (w _ (On.compl (On.image (o n) g) d)))

variable [Tensor K] [Complete K] [IsRich K] [Products K]

theorem exists_field (Y : Symmetric N) (j : SitedFieldEmbedding k K) (κ : Op K →+* Op N) (mem : ∀ a, ∃ S, S.Countable ∧ (fun g : Perm Site => κ (g • a)) ∈ Y.gen S)
    (hosts : SolvesCountableSystems (fun b r => r = κ (b.map j.toHom)) fun T r => ∀ S, Disjoint T S → (∀ x ∈ Y.gen S, Commute r (x 1)) ∧ ∀ P ∈ Y.test S, stable r (P 1)) :
    ∃ (F : Lin) (_ : Tensor F) (_ : Complete F) (_ : IsRich F) (e : SitedFieldEmbedding K F) (Φ : N.Sub Unit → F.Sub Unit) (good : N.Sub Unit → Prop), Absolute (e.comp j) ∧
      (∀ S, S.Countable → ∀ P ∈ Y.test S, good (P 1) ∧ ∀ g, Φ (P g) = perm g (Φ (P 1))) ∧ ∀ P, good P → rk (Φ P) = rk P ∧
        (∀ a, a * a = a → (κ a).range = P → Φ P = e a.range) ∧ ∀ Q, good Q → good (P ⊓ Q) → good (P ⊔ Q) → Φ (P ⊓ Q) = Φ P ⊓ Φ Q ∧ Φ (P ⊔ Q) = Φ P ⊔ Φ Q := by
  obtain ⟨M, _, i, onto⟩ := Y.isOrbits.exists_sited
  replace onto : Y.Onto i := @onto
  obtain ⟨u, copy, r⟩ : ∃ u : Op K →+* (Y.system i).ring, (∀ (g : Perm Site) a, (u (g • a)).1 = g • (u a).1) ∧ ∀ a, (u a).1.map i.toHom = κ a := by
    choose u e using fun a => (mem a).elim fun _ o => onto.gen o.1 o.2
    have r a : Op.mapHom i.toHom (u a).1 = κ a := by simpa using e a 1
    have ext {x y : Op M} (h : Op.mapHom i.toHom x = Op.mapHom i.toHom y) : x = y := map_injective i h
    exact ⟨.mk' ⟨⟨u, Subtype.ext (ext (by simp [-Op.mapHom_apply, r]))⟩, fun _ _ => Subtype.ext (ext (by simp [-Op.mapHom_apply, r]))⟩
      fun _ _ => Subtype.ext (ext (by simp [-Op.mapHom_apply, r])), fun g a => ext ((r _).trans (e a g).symm), r⟩
  let γ (b : Op k) := (u (b.map j.toHom)).1.graph
  have start : JoinableValues γ (i ·) := hosts.map (.id _) (by simp +contextual [γ, ← r]) fun U x c h _ _ X ⟨T, l, t, e⟩ => by
    obtain ⟨S, s, k⟩ := Site.exists_large ((onto _).2 ⟨X, fun _ => rfl⟩).eventually
    obtain ⟨g, f, d⟩ := Site.exists_move_off t s c (Set.subset_compl_iff_disjoint_right.1 l)
    rw [← e g f]
    exact k ⟨fun Y => stable x (Y g), Class.top _, Class.inf _, Class.map _, Class.comap _⟩
      (fun r m => stable_graph.2 (by simpa using (h _ d).1 _ (Y.gen_copy g r m))) fun P m => by simpa using (h _ d).2 _ (Y.test_copy g P m)
  obtain ⟨F, _, _, φ, h, w, m⟩ := (Y.system i).exact.exists_field (P := closure {s | JoinableValues γ (s.φ ·)}) isClosed_closure
    (by rw [State.inducing.closure_eq_preimage_closure_image]
        exact subset_closure ⟨⟨N, i.toLax, by simp [← Hom.map_comap]⟩, start, by ext; simp [State.type, ← Hom.map_comap]⟩)
    (State.cut_closure fun s t => JoinableValues.cut t fun g b => by
      simp [γ, show (g • b).map j.toHom = g • b.map j.toHom from Op.graph_inj.1 (by simp [-Op.graph_inj]), copy])
  obtain ⟨σ, e⟩ := exists_fEmb_of_dense (a := .id (Op K)) (b := w.hom.comp u) denseRange_id (fun _ => (RamanujanBound.norm_action ..).le)
    fun g a => ⟨g • a, rfl, Op.graph_inj.1 (by simp [-Op.graph_inj, w.graph_op, copy, h])⟩
  replace e (a : Op K) : σ a.graph = (w.hom (u a)).graph := e a
  obtain ⟨E, swaps, op, test, le⟩ := w.exists_swaps h onto.inner
  have sub {ι : Type} [Finite ι] (X : K.Sub ι) : E (σ X) :=
    Laurent.mem_of_graphs (P := E.toClass.preimage σ.toHom) (fun x => by rw [Class.preimage_apply, e]; exact op _) X
  have rich : E.Rich := ⟨σ.rich_range.packings.mono (by rintro _ _ _ ⟨X, -, rfl⟩; exact sub X), swaps⟩
  obtain ⟨d, inv⟩ := Function.Injective.hasLeftInverse (f := fun X : M.Sub Unit => i X) fun _ _ => i.eq_iff.1
  replace inv (X) : d (i X) = X := inv X
  refine ⟨E.lin, inferInstance, inferInstance, rich.isRich_lin, σ.codRestrict E @sub, fun P => E.toLin (φ (d P)), fun P => ∃ X, (Y.system i).exact X ∧ i X = P,
    absolute_of_closure q m _ E.incl (fun X => le (E.incl_mem X)) fun b => ?_, fun S c P p => ?_, ?_⟩
  · rw [SitedFieldEmbedding.comp_apply, σ.incl_codRestrict, ← Op.graph_map j.toHom, e]; simp [γ, w.graph_op]
  · obtain ⟨X, x, e⟩ := onto.test c p
    refine ⟨⟨X, x, by simp [← e]⟩, fun g => E.incl.eq_iff.1 ?_⟩
    simp only [← e, inv, perm_one, E.incl.map_perm]
    rw [E.incl_toLin (test _ x), E.incl_toLin (test _ (Exact.copy _ g x)), h]
  rintro _ ⟨P, p, rfl⟩
  simp only [inv, ← E.incl.eq_iff, ← E.incl.rk_eq, Hom.map_inf, Hom.map_sup, E.incl_toLin (test P p), σ.incl_codRestrict]
  refine ⟨by simp [w.rk_eq p], fun a v z => ?_, ?_⟩; swap
  · rintro _ ⟨Q, q, rfl⟩
    simp only [← i.map_inf, ← i.map_sup, i.eq_iff, exists_eq_right, inv]
    intro a b
    rw [E.incl_toLin (test _ a), E.incl_toLin (test _ b), E.incl_toLin (test _ q)]; exact ⟨w.inf p q a b, w.sup p q a b⟩
  obtain rfl : (u a).1.range = P := i.eq_iff.1 (by simp [← z, ← r, Op.range])
  rw [show σ a.range = (w.hom (u a)).range by simp only [Op.range, Hom.map_map, e]]
  refine le_antisymm (fun x m => ?_) (le_trans (fun _ => by simp [Laurent.unit_fun_eq, Laurent.exists_unit_fun])
    (w.image_le (u a) (Exact.top _) (Q := (u a).1.range) fun _ => by aesop))
  have := w.image_le (1 - u a) p (Q := ⊥) (Lin.Map.image_le_iff.2 fun x m => by
    simp [(Op.mem_range_idem (by simp [← Subring.coe_mul, ← map_mul, v])).1 m, funext_iff]) (Lin.Map.mem_image.2 ⟨x, m, rfl⟩)
  rw [map_sub, w.hom.map_one] at this
  exact (Op.mem_range_idem (by simp only [← map_mul, v])).2 (by simpa [Laurent.unit_fun_eq, sub_eq_zero, eq_comm (a := x ())] using this)

end SteinbergForms.Lifting.Field
