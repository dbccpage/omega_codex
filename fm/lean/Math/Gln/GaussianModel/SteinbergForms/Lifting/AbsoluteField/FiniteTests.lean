import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.Multiplicativity

noncomputable section

namespace SteinbergForms.Lifting.Field
open Topology Finset Nets IntegralOperators Function GaussianFoundations Scheme
open Filter hiding curry
open RankTwoForms (ValuedField)

variable {n : ℕ} [NeZero n] {K K' : Lin} [Tensor K] [ValuedField K] [Tensor K'] [ValuedField K'] {ι κ κ' I : Type} {S T : Set Site} {l : Filter I} {x y z : ℝ}

variable (K K') in
structure Transport where
  emb : Emb K K'
  site : Site ↪ Site
  hom : IntegralOperators K →+* IntegralOperators K'
  val_hom (a : IntegralOperators K) : val (hom a) = emb.onMap (val a)
  on_emb {ι : Type} [Finite ι] {S : Set Site} {X : K.Sub ι} : On S X → On (site '' S) (emb X)
  lattice_power (t : ℝ) : (hom (power K t)).lattice = (power K' t).lattice

variable (K) in
@[simps] def Transport.move (e : Site ↪ Site) : Transport K K :=
  ⟨TestsBoundedBy.move e, e, IntegralOperators.move e, fun _ => Lin.Map.graph_injective (by simp [graph_move]), SteinbergRankThree.Bundles.DeFinettiTheory.on_move_image e, by simp⟩

abbrev Factor.map (X : Factor n K) (τ : Transport K K') : Factor n K' :=
  { X with
    sites := τ.site '' X.sites
    act a b x y := τ.hom.toAddMonoidHom.comp (X.act a b x y)
    countable := X.countable.image _
    act_mem a b x y s := by simpa [mem_onSites, τ.val_hom] using τ.on_emb (X.act_mem a b x y s)
    act_mul h k x z := by simp [← X.act_mul h k]
    small t := (X.small t).mono fun _ h a x y => (dvd_iff.2 (τ.lattice_power t).le).trans (map_dvd τ.hom (h a x y)) }

theorem move_move {ι : Type} [Finite ι] {e f g : Site ↪ Site} {X : K.Sub ι} (o : On S X) (h : ∀ s ∈ S, f (e s) = g s) :
    TestsBoundedBy.move f (TestsBoundedBy.move e X) = TestsBoundedBy.move g X := by
  obtain ⟨T, l, c, o⟩ := On.exists_countable o
  obtain ⟨u, p⟩ := Site.exists_extend c e.injective.injOn
  obtain ⟨v, q⟩ := Site.exists_extend (c.image u) f.injective.injOn
  rw [TestsBoundedBy.move_eq o p, TestsBoundedBy.move_eq (On.image o u) q, ← perm_mul]
  exact (TestsBoundedBy.move_eq o fun s m => (q _ ⟨s, m, rfl⟩).trans (p s m ▸ h s (l m))).symm

theorem Factor.move_move (X : Factor n K) {e f g : Site ↪ Site} (h : ∀ s ∈ X.sites, f (e s) = g s) : (X.map (.move K e)).map (.move K f) = X.map (.move K g) := by
  dsimp only [map]; congr 1
  · rw [Set.image_image]; exact Set.image_congr h
  funext a b x y; exact AddMonoidHom.ext fun s => graph_inj (by simpa [graph_move, -Hom.map_graph] using Field.move_move (X.act_mem a b x y s) h)

namespace Factors

abbrev map (R : Factors n K ι) (τ : Transport K K') : Factors n K' ι :=
  ⟨fun i => (R.get i).map τ, fun _ _ z => Set.disjoint_image_of_injective τ.site.injective (R.disjoint z), R.rat.map τ.hom.comp⟩

section
variable [Fintype ι] [DecidableEq ι] {R : Factors n K ι} {P Q : I → Family K ι}

theorem entry_map (τ : Transport K K') (a b x y) (s : R.nets.B) : (R.map τ).entry a b x y s = τ.hom (R.entry a b x y s) := by
  let _ := Amalgam.ratAlgebra R.rat.some
  let _ := Amalgam.ratAlgebra (R.map τ).rat.some
  refine PiTensorProduct.induction_on s (fun c s => ?_) fun (s t : R.nets.B) h k => ((R.map τ).entry a b x y |>.map_add s t).trans
    (by rw [h, k]; exact ((τ.hom.toAddMonoidHom.comp (R.entry a b x y)).map_add s t).symm)
  change (R.map τ).entry a b x y (c • pi.pure (fun i => (R.get i).Y.nets) s) = τ.hom (R.entry a b x y (c • pi.pure (fun i => (R.get i).Y.nets) s))
  simp only [map_rat_smul]; congr 1
  rw [(R.map τ).entry_pure, entry_pure]; exact (map_noncommProd _ _ (fun i _ j _ z => commute_of_disjoint (Factor.act_mem ..) (Factor.act_mem ..) (R.disjoint z)) τ.hom).symm

theorem Has.map (h : R.Has l P x) (τ : Transport K K') : (R.map τ).Has l (fun i d => τ.emb (P i d)) x := by
  have st i : (R.map τ).Stable fun d => τ.emb (P i d) := fun c a b e s m x y => by simpa [τ.val_hom] using τ.emb.mono (h.stable i c a b e s m x y)
  obtain ⟨q⟩ := (R.map τ).rat
  have idem (X) : τ.hom (proj X) * τ.hom (proj X) = τ.hom (proj X) := by rw [← map_mul, proj_idem]
  have r (X) : (val (τ.hom (proj X))).range = τ.emb X := by conv_rhs => rw [← range_proj (X := X)]
                                                            simp [τ.val_hom, -range_proj]
  refine ⟨st, (Action.has_restrict q (isLong_total _) (small _) (st · |>.action) (fun _ _ => idem _) fun _ _ => r _).1 ?_⟩
  obtain ⟨D, E, deep, -⟩ := exists_deep R.nets (R.coords ·) q
  have p θ t : ((E θ).comap τ.hom).rk (power K t) = (E θ).rk (power K' t) := (E θ).isRank.congr (τ.lattice_power t)
  have k := (Action.has_iff R.rat.some (isLong_total _) (E := fun θ => (E θ).comap τ.hom) ⟨by simpa only [Coef.Torsion, p] using! deep.1, deep.2,
    by simpa only [p] using deep.3⟩ fun _ => R.small.restrict _).1 h.out
  have e i θ : (((R.map τ).action.restrict fun d => τ.hom (proj (P i d))).on (E θ)).ranks = ((R.action.part (P i)).on ((E θ).comap τ.hom)).ranks := funext fun m => by
    rw [Action.ranks_on, Action.ranks_on]
    simp only [((st i).action.cuts_of (fun _ => idem _) fun _ => r _).act, (h.stable i).action.cuts.act, action_act, entry_map, ← map_mul]; rfl
  rw [Action.has_iff q (isLong_total _) deep fun _ => (small _).restrict _]
  exact ⟨fun _ => ((small _).restrict _).tors (deep.torsion _), by simpa only [← defectOf_ranks, e] using k.2, by simpa only [e] using k.3⟩

theorem Has.inf_iff_sup (a : R.Has l P x) (b : R.Has l Q y) : R.Has l (P ⊓ Q) z ↔ R.Has l (P ⊔ Q) (x + y - z) :=
  have e := a.out.inf_iff_sup (z := z) R.rat.some (isLong_total _) R.small (a.stable · |>.action) (b.stable · |>.action) b.out
  ⟨fun h => ⟨fun i => (a.stable i).sup (b.stable i), e.1 h.out⟩, fun h => ⟨fun i => (a.stable i).inf (b.stable i), e.2 h.out⟩⟩

theorem has_congr (p : ∀ i, R.Stable (P i)) (q : ∀ i, R.Stable (Q i)) (le : P ≤ Q) (near : ∀ a, Tendsto (fun i => exc (Q i a) (P i a)) l (𝓝 0)) :
    R.Has l P x ↔ R.Has l Q x :=
  have e := Action.has_congr (x := x) R.rat.some (isLong_total R.cuts) R.small (p · |>.action) (q · |>.action) le near
  ⟨fun h => ⟨q, e.1 h.out⟩, fun h => ⟨p, e.2 h.out⟩⟩

open CategoryTheory RamanujanBound in
theorem Has.mem_Icc [l.NeBot] (h : R.Has l P x) (k : R.Has l (fun _ => ⊤) y) : x ∈ Set.Icc 0 y := by
  obtain ⟨D, E, deep, -⟩ := exists_deep R.nets (R.coords ·) R.rat.some
  obtain ⟨V, near⟩ := tower_len n fun i => (R.get i).q
  have pos {N : ∀ i : I × ℝ, R.nets.Mod (D i.2)} {x} (t : Tends (total R.cuts) (l.curry atTop) N x) : 0 ≤ x :=
    le_of_le_of_eq (b := x + V * 0) (ge_of_tendsto' (t.3.add ((t.2 V).const_mul (V : ℝ))) fun i => le_of_forall_pos_le_add fun δ p =>
      (near R.cuts ⟨_, t.1 i⟩ δ p).exists.elim fun s h => by linarith [le_of_abs_le h, len_nonneg ((tower R.cuts s _).obj ⟨_, t.1 i⟩)]) (by simp)
  have lim {P x} (h : R.Has l P x) := (Action.has_iff R.rat.some (isLong_total _) deep fun _ => R.small.restrict _).1 h.out
  have := ((Tends.ext (x := x) (y := y - x) (fun i : I × ℝ => (Degrees.Mod.isShort_of (shortExact_cokernel ((h.stable i.1).action.incl .top (E i.2) le_top))).ext) (lim k).1).2
    ((add_sub_cancel x y).symm ▸ lim k)).1 (lim h)
  exact ⟨pos (lim h), sub_nonneg.1 (pos this)⟩

theorem Has.eq_zero [l.NeBot] (h : R.Has l P x) (k : R.Has l (fun _ => ⊤) 0) : x = 0 := (h.mem_Icc k).elim ge_antisymm

open CategoryTheory RamanujanBound in
variable (R) in
theorem has_empty [IsEmpty ι] {X : I → K.Sub Unit} (h : Tendsto (fun i => rk (X i)) l (𝓝 x)) : R.Has l (fun i _ => X i) x := by
  have st i : R.Stable fun _ => X i := isEmptyElim
  obtain ⟨D, E, deep, -⟩ := exists_deep R.nets (R.coords ·) R.rat.some
  refine ⟨st, (Action.has_iff R.rat.some (isLong_total _) deep fun _ => R.small.restrict _).2 ⟨fun _ => (R.small.restrict _).tors (deep.torsion _),
    by simp [defect, tendsto_const_nhds], ((tendsto_curry_iff (f := fun i => (E i.2).rk (proj (X i.1))) fun i => deep.tendsto_rk (proj (X i))).2
      (by simpa only [rk_generic, range_proj])).congr fun i => ?_⟩⟩
  have : Unique (R.coords 0) := ⟨⟨⟨0, by simp [coords, eq_iff_true_of_subsingleton]⟩⟩, fun _ => Subsingleton.elim ..⟩
  have p := (R.action.part fun _ => X i.1).frame (E i.2)
  have e := (Fintype.sum_unique _).symm.trans (p.total 0)
  have := mono_of_mono_fac e; have := epi_of_epi_fac e
  rw [total_empty, ← rank_eq_len _ _ (p.π_ι (a := 0) default default), (st _).action.cuts.act, action_act, ← (pi.pure _).map_one, entry_pure,
    (fun u => Subsingleton.elim 1 u ▸ map_one _ : ∀ u, R.mul u = 1), one_mul]; rfl

end

variable (R : Factors n K κ) (l) (w : κ → ℝ)

structure Regular : Prop where
  nonempty (c : κ) : (R.get c).sites.Nonempty
  has (c : κ) : (R.comap (fun _ : Unit => c) (injective_of_subsingleton _)).Has l (fun _ => ⊤) (w c)

inductive Test (S : Set Site) : (I → Family K κ) → ℝ → Prop
  | mk {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → κ) (inj : Injective u) {P : I → Family K ι} {x : ℝ} (has : (R.comap u inj).Has l P (x * ∏ i, w (u i)))
    (countable : S.Countable) (sub : ∀ i, (R.get (u i)).sites ⊆ S) (off : ∀ c ∉ Set.range u, Disjoint S (R.get c).sites) (lies : ∀ i a, On S (P i a)) :
    Test S (fun i d => P i (d ∘ Prod.map u id)) x

variable {R l w} {P Q : I → Family K κ}

theorem Has.idle {ι₁ : Type} [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁] {R : Factors n K ι} {f : ι₁ → ι} {inj : Injective f} {P} (w : ι → ℝ)
    (h : (R.comap f inj).Has l P (x * ∏ i, w (f i))) (c : S.Countable) (sub : ∀ i, (R.get (f i)).sites ⊆ S) (off : ∀ c ∉ Set.range f, Disjoint S (R.get c).sites)
    (o : ∀ i a, On S (P i a)) (top : (R.comap (Subtype.val : {i // i ∉ Set.range f} → ι) Subtype.val_injective).Has l (fun _ => ⊤) (∏ i : {i // i ∉ Set.range f}, w i)) :
    R.Has l (fun i d => P i (d ∘ Prod.map f id)) (x * ∏ i, w i) := by
  have b : Bijective (Sum.elim f (Subtype.val : {i // i ∉ Set.range f} → ι)) := ⟨inj.sumElim Subtype.val_injective fun a b e => b.2 ⟨a, e⟩, fun i => by
    by_cases m : i ∈ Set.range f; exacts [⟨.inl _, m.choose_spec⟩, ⟨.inr ⟨i, m⟩, rfl⟩]⟩
  rw [← b.prod_comp, Fintype.prod_sum_type, ← mul_assoc]
  simpa only [Pi.top_apply, inf_top_eq] using! Has.mul b h top c (Set.countable_iUnion fun i : {i // i ∉ Set.range f} => (R.get i).countable)
    (Set.disjoint_iUnion_right.2 fun i => off _ i.2) sub (Set.subset_iUnion _) o fun _ _ => Class.top _

theorem Regular.top (r : R.Regular l w) [Fintype ι] [DecidableEq ι] (u : ι → κ) (inj : Injective u) : (R.comap u inj).Has l (fun _ => ⊤) (∏ i, w (u i)) := by
  induction e : Fintype.card ι using Nat.strong_induction_on generalizing ι with | _ m ih
  obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty ι
  · exact has_empty _ (X := fun _ => ⊤) (by simp [tendsto_const_nhds])
  simpa only [one_mul] using! Has.idle (R := R.comap u inj) (f := fun _ : Unit => i) (inj := injective_of_subsingleton _) (P := fun _ => ⊤) (x := 1) (l := l) (w <| u ·)
    (by simpa using! r.has (u i)) (R.get (u i)).countable (fun _ => le_rfl) (fun c z => R.disjoint (inj.ne fun e => z ⟨(), e⟩)) (fun _ _ => Class.top _)
      (ih _ (e ▸ Fintype.card_subtype_lt (x := i) (by simp)) (u ∘ Subtype.val) (inj.comp Subtype.val_injective) rfl)

theorem test_const {X : I → K.Sub Unit} (h : Tendsto (fun i => rk (X i)) l (𝓝 x)) (c : S.Countable) (off : ∀ c, Disjoint S (R.get c).sites) (o : ∀ i, On S (X i)) :
    R.Test l w S (fun i _ => X i) x :=
  Test.mk (ι := Empty) isEmptyElim (injective_of_subsingleton _) (P := fun i _ => X i) (has_empty _ (by simpa)) c isEmptyElim (fun c _ => off c) fun i _ => o i

def _root_.SteinbergForms.Lifting.Field.Family.res (P : Family K κ) (s : Finset κ) : Family K s := fun a => P (extend (Prod.map Subtype.val id) a 0)

variable (R l w) in
def Lately [DecidableEq κ] (P : I → Family K κ) (x : ℝ) : Prop :=
  ∀ᶠ s : Finset κ in atTop, (R.comap (Subtype.val : s → κ) Subtype.val_injective).Has l (fun i => (P i).res s) (x * ∏ c : s, w c)

theorem Test.lately [DecidableEq κ] (h : R.Test l w S P x) (r : R.Regular l w) : R.Lately l w P x := by
  obtain @⟨ι, _, _, u, inj, P, x, has, c, sub, off, o⟩ := h
  refine (eventually_ge_atTop (univ.image u)).mono fun s le => ?_
  let f (i) : s := ⟨u i, le (by simp)⟩
  convert Has.idle (R := R.comap (Subtype.val : s → κ) Subtype.val_injective) (f := f) (inj := fun _ _ e => inj congr($e.1)) (w ·) has c sub
    (fun c z => off c fun ⟨i, e⟩ => z ⟨i, Subtype.ext e⟩) o (r.top (Subtype.val ∘ Subtype.val) (Subtype.val_injective.comp Subtype.val_injective)) using 3
  exact congrArg (P _) (funext fun p : ι × Fin 2 => (Subtype.val_injective.prodMap injective_id).extend_apply _ _ (f p.1, p.2))

theorem Test.apart (h : R.Test l w S P x) (k : R.Test l w T Q y) (r : R.Regular l w) (d : Disjoint S T) :
    R.Test l w (S ∪ T) (P ⊓ Q) (x * y) ∧ R.Test l w (S ∪ T) (P ⊔ Q) (x + y - x * y) := by
  obtain @⟨ι, _, _, u, p, P, x, h, s, sub, off, o⟩ := h
  obtain @⟨ι', _, _, v, q, Q, y, k, t, sub', off', o'⟩ := k
  have inj := p.sumElim q fun i j e => (r.nonempty _).ne_empty (disjoint_self.1 (d.mono (sub i) (e ▸ sub' j)))
  have mul {P Q x y} a b := Has.mul (R := R.comap _ inj) (f := Sum.inl) (g := Sum.inr) (l := l) (P := P) (Q := Q) (x := x) (y := y) (by simp) a b s t d sub sub'
  have inf := mul h k o o'
  have sup := ((mul h (r.top v q) o fun _ _ => Class.top _).inf_iff_sup (mul (r.top u p) k (fun _ _ => Class.top _) o')).1
    (by simpa only [Pi.top_apply, inf_top_eq, top_inf_eq] using! inf)
  have mk {P x} has := Test.mk (R := R) (l := l) (w := w) (P := P) (x := x) _ inj has (s.union t)
    (Sum.forall.2 ⟨fun i => (sub i).trans le_sup_left, fun i => (sub' i).trans le_sup_right⟩)
      fun c z => (off c fun ⟨i, e⟩ => z ⟨.inl i, e⟩).union_left (off' c fun ⟨i, e⟩ => z ⟨.inr i, e⟩)
  simp only [Pi.top_apply, inf_top_eq, top_inf_eq] at sup
  exact ⟨mk (P := fun i d => P i (d ∘ Prod.map .inl id) ⊓ Q i (d ∘ Prod.map .inr id)) (by convert inf using 1; simp; ring)
    fun _ _ => Class.inf _ (On.inl (o ..)) (On.inr (o' ..)), mk (P := fun i d => P i (d ∘ Prod.map .inl id) ⊔ Q i (d ∘ Prod.map .inr id))
      (by convert! sup using 1; simp; ring) fun _ _ => Class.sup _ (On.inl (o ..)) (On.inr (o' ..))⟩

theorem Test.lies (h : R.Test l w S P x) (i d) : On S (P i d) := by obtain ⟨_, _, _, _, _, _, o⟩ := h; apply o
theorem Test.subset (h : R.Test l w S P x) {c s} (m : s ∈ S) (k : s ∈ (R.get c).sites) : (R.get c).sites ⊆ S := by
  obtain ⟨u, _, _, _, sub, off, _⟩ := h
  obtain ⟨i, rfl⟩ : c ∈ Set.range u := by_contra fun z => Set.disjoint_left.1 (off c z) m k
  exact sub i

theorem Test.countable_range (h : R.Test l w S P x) : (Set.range (Function.swap P)).Countable := by
  obtain @⟨_, _, _, _, _, P⟩ := h; exact (Set.countable_range fun d i => P i d).mono (by rintro _ ⟨d, rfl⟩; exact ⟨_, rfl⟩)

theorem Test.countable (h : R.Test l w S P x) : S.Countable := by cases h; assumption

def _root_.SteinbergForms.Lifting.Field.Family.move (P : Family K κ) (e : Site ↪ Site) (t : κ → κ') : Family K κ' := fun d => TestsBoundedBy.move e (P (d ∘ Prod.map t id))

theorem Test.map (h : R.Test l w S P x) {R' : Factors n K' κ'} {w' : κ' → ℝ} (τ : Transport K K') {t : κ → κ'} (inj : Injective t) (size : ∀ c, w' (t c) = w c)
    (get : ∀ c, R'.get (t c) = (R.get c).map τ) (new : ∀ c ∉ Set.range t, Disjoint (Set.range τ.site) (R'.get c).sites) :
    R'.Test l w' (τ.site '' S) (fun i d => τ.emb (P i (d ∘ Prod.map t id))) x := by
  obtain @⟨ι, _, _, u, p, P, x, h, s, sub, off, o⟩ := h
  refine Test.mk (t ∘ u) (inj.comp p) (P := fun i d => τ.emb (P i d)) ?_ (s.image _) (fun i => get (u i) ▸ Set.image_mono (sub i)) (fun c z => ?_)
    fun _ _ => τ.on_emb (o ..)
  · rw [show R'.comap (t ∘ u) (inj.comp p) = (R.comap u p).map τ from Factors.ext (funext fun _ => get _)]
    simpa only [comp, size] using! h.map τ
  by_cases m : c ∈ Set.range t; swap; exact (new c m).mono_left (by simp)
  obtain ⟨c, rfl⟩ := m
  exact get c ▸ Set.disjoint_image_of_injective τ.site.injective (off c fun ⟨i, e⟩ => z ⟨i, congrArg t e⟩)

theorem Test.move (h : R.Test l w S P x) {R' : Factors n K κ'} {w' : κ' → ℝ} (e : Site ↪ Site) {t : κ → κ'} (inj : Injective t) (size : ∀ c, w' (t c) = w c)
    (get : ∀ c, R'.get (t c) = (R.get c).map (.move K e)) (new : ∀ c ∉ Set.range t, Disjoint (Set.range e) (R'.get c).sites) :
    R'.Test l w' (e '' S) (fun i => (P i).move e t) x := h.map (.move K e) inj size get new

end Factors
end SteinbergForms.Lifting.Field
