import Gln.GaussianModel.SteinbergForms.Lifting.Amalgam.RankRings
import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.Basic
import Gln.GaussianModel.Ramanujan.Field.DeFinetti.OverField
import Gln.GaussianModel.SteinbergForms.ConstantLabels.Limit
import Gln.GaussianModel.MaassForms.RichFields.Complement
import Mathlib.Algebra.FreeAlgebra.Cardinality

noncomputable section

namespace SteinbergForms.Lifting.Field
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Amalgam
open Absolute (Rep)
open GaussianFoundations.Laurent (Op)
open RamanujanBound (moveOp)

variable {k N : Lin} [Ranked N] {I R R' : Type} [Ring R] [Ring R'] {S T : Set Site}

theorem norm_mul_le_left (x y : Op N) : ‖x * y‖ ≤ ‖x‖ := rk_mono Op.range_mul_le
theorem norm_mul_le_right (x y : Op N) : ‖x * y‖ ≤ ‖y‖ := by
  simpa only [Op.rk_ker, sub_le_sub_iff_left] using rk_mono (show y.ker ≤ (x * y).ker by intro _; simp +contextual)

theorem exists_lim (l : Filter I) [l.NeBot] (N : I → Lin) [∀ i, Ranked (N i)] : ∃ (M : Lin) (_ : Ranked M) (f : (∀ i, Op (N i)) →+* Op M),
    (∀ x y, (∀ᶠ i in l, x i = y i) → f x = f y) ∧ ∀ x c, (∀ᶠ i in l, ‖x i‖ = c) → ‖f x‖ = c := by
  obtain ⟨M, _, f, t⟩ := Absolute.exists_limOp (.of l) N
  have n (x : ∀ i, Op (N i)) c (h : ∀ᶠ i in l, ‖x i‖ = c) : ‖f x‖ = c := tendsto_nhds_unique (t x) (tendsto_nhds_of_eventually_eq (Ultrafilter.of_le l h))
  exact ⟨M, ‹_›, f, fun x y h => Absolute.norm_sub_eq_zero.1 (map_sub f x y ▸ n _ _ (h.mono fun _ => Absolute.norm_sub_eq_zero.2)), n⟩

theorem exists_limHom {l : Filter I} {B : I → Type} [∀ i, Ring (B i)] (f : (∀ i, B i) →+* R') (e : ∀ x y, (∀ᶠ i in l, x i = y i) → f x = f y)
    {A : I → Subring R} (g : ∀ i, A i →+* B i) (m : ∀ r, ∀ᶠ i in l, r ∈ A i) :
    ∃ (φ : R →+* R') (G : R → ∀ i, B i), (∀ r, φ r = f (G r)) ∧ ∀ i r m, G r i = g i ⟨r, m⟩ := by
  classical
  obtain ⟨G, v⟩ : ∃ G : R → ∀ i, B i, ∀ i (a : A i), g i a = G a i := ⟨fun r i => if m : r ∈ A i then g i ⟨r, m⟩ else 0, by simp⟩
  exact ⟨.mk' ⟨⟨fun r => f (G r), .trans (e _ _ (.of_forall fun i => (v i 1).symm.trans (map_one _))) f.map_one⟩,
    fun a b => .trans (e _ _ (((m a).and (m b)).mono fun i ⟨x, y⟩ => by simpa only [v] using! (g i).map_mul ⟨a, x⟩ ⟨b, y⟩)) (f.map_mul ..)⟩
    fun a b => .trans (e _ _ (((m a).and (m b)).mono fun i ⟨x, y⟩ => by simpa only [v] using! (g i).map_add ⟨a, x⟩ ⟨b, y⟩)) (f.map_add ..),
    G, fun _ => rfl, fun i r m => (v i ⟨r, m⟩).symm⟩

theorem exists_isUnits {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : k.Sub (ι ⊕ Unit)} (p : IsPacking Φ) : ∃ u : ι → ι → Op k, IsUnits u := by
  obtain ⟨Q, s⟩ := p.source
  have onto (x) : ∃ v, Φ.Rel v x := Lin.Sub.mem_map_snd.1 (p.target.ge trivial)
  have fn {x} (h : Φ.Rel 0 x) : x = 0 := funext fun i => congrFun (Lin.Sub.mem_bot.1 (p.functional.le ⟨h, by simp⟩)) (.inr i)
  have inj {v} (h : Φ.Rel v 0) : v = 0 := funext fun i => congrFun (Lin.Sub.mem_bot.1 (p.injective.le ⟨h, by simp⟩)) (.inl i)
  have zero : Φ.Rel 0 fun _ => 0 := (by simp : Φ.Rel 0 0)
  have eq {v x y} (h : Φ.Rel v fun _ => x) (k : Φ.Rel v fun _ => y) : x = y := sub_eq_zero.1 (congrFun (fn (sub_self v ▸ h.sub k)) ())
  have ex (i j : ι) : ∃ u : Op k, ∀ v x, (Φ.Rel v fun _ => x) → Φ.Rel (Pi.single i (v j)) fun _ => u x := by
    obtain ⟨m, e⟩ : ∃ m : Mat ι ι, ∀ v : ι → k.M, m.app v = Pi.single i (v j) :=
      ⟨.of fun v l => if l = i then v j else 0, fun v => by ext; simp [Pi.single_apply]⟩
    have tot {v x} (h : Φ.Rel v x) : ∃ y, Φ.Rel (m.app v) y := Lin.Sub.mem_map_fst.1 (s.ge (Lin.Sub.mem_pow.2 fun l => by
      have := Lin.Sub.mem_pow.1 (s.le (Lin.Sub.mem_map_fst.2 ⟨_, h⟩)) j
      by_cases l = i <;> simp [*]))
    obtain ⟨u, g⟩ := (Op.exists_graph (Γ := Φ.relComp ((Lin.Sub.relOfMat m).relComp Φ.relSymm))).2
      ⟨top_unique fun x _ => let ⟨v, h⟩ := onto x; let ⟨y, k⟩ := tot h; Lin.Sub.mem_map_fst.2 ⟨y, by simpa using ⟨v, h, k⟩⟩, le_bot_iff.1 fun y h => by
        replace h : (Φ.relComp ((Lin.Sub.relOfMat m).relComp Φ.relSymm)).Rel 0 y := by simpa [Lin.Sub.Rel] using h
        obtain ⟨v, a, b⟩ : ∃ v, Φ.Rel v 0 ∧ Φ.Rel (m.app v) y := by simpa using h
        exact fn (by simpa [inj a] using b)⟩
    refine ⟨u, fun v x h => (tot h).elim fun y k => ?_⟩
    rwa [← e, Op.rel_graph.1 (show u.graph.Rel (fun _ => x) y by rw [g]; simpa using ⟨v, h, k⟩)]
  choose u h using ex
  refine ⟨u, fun i j a b => Op.ext fun x => ?_, Op.ext fun x => ?_⟩ <;> obtain ⟨v, r⟩ := onto fun _ => x
  · refine eq (h i j _ _ (h a b _ _ r)) ?_
    split_ifs with e
    exacts [by simpa [e] using h i b _ _ r, by simpa [e]]
  have (s : Finset ι) : Φ.Rel (∑ i ∈ s, Pi.single i (v i)) fun _ => (∑ i ∈ s, u i i) x := by
    induction s using Finset.induction with
    | empty => exact zero
    | insert i s n k => simpa [n] using! (h i i _ _ r).add k
  exact eq (Finset.univ_sum_single v ▸ this _) r

theorem exists_range_compl (c : S.Countable) : ∃ e : Site ↪ Site, Set.range e = Sᶜ := by
  obtain ⟨e⟩ := Cardinal.eq.1 (Cardinal.mk_compl_of_infinite S (c.le_aleph0.trans_lt Cardinal.aleph0_lt_mk)).symm
  exact ⟨e.toEmbedding.trans (.subtype _), (e.surjective.range_comp _).trans Subtype.range_coe⟩

theorem moveOp_eq [Sited k] {b : Op k} {e : Site ↪ Site} {g : Equiv.Perm Site} (o : On S b.graph) (h : ∀ s ∈ S, g s = e s) : moveOp e b = g • b :=
  Op.graph_inj.1 (by simp [moveOp, TestsBoundedBy.move_eq o h])

theorem exists_moveOp [Sited k] {b : Op k} {e : Site ↪ Site} (o : On (Set.range e) b.graph) : ∃ a, moveOp e a = b := by
  obtain ⟨T, l, c, o⟩ := On.exists_countable o
  obtain ⟨g, h⟩ := Site.exists_extend (c.preimage e.injective) e.injective.injOn
  refine ⟨g⁻¹ • b, (moveOp_eq ?_ h).trans (smul_inv_smul ..)⟩
  refine On.mono (by simpa using On.image o g⁻¹) (show ⇑g⁻¹ '' T ⊆ _ from ?_)
  rintro _ ⟨_, m, rfl⟩; obtain ⟨s, rfl⟩ := l m
  rw [← h s m]; simpa

variable [Tensor k] {Q Q' Q'' : Rep k} {C : Op k → R → Prop} {P : Set Site → R → Prop}

def SolvesCountableSystems (C : Op k → R → Prop) (P : Set Site → R → Prop) : Prop :=
  ∀ (Q : Rep k) (A : Type) [Ring A] [Countable A] (f : A →+* Op Q.N) (S : Set Site), S.Countable → (∀ a, Q.Within S (f a)) →
    ∃ g : A →+* R, (∀ a b, f a = Q.act b → C b (g a)) ∧ ∀ a, ∀ T ⊆ S, Q.Within T (f a) → P T (g a)

namespace SolvesCountableSystems

theorem move (h : SolvesCountableSystems C P) (e : Site ↪ Site) : SolvesCountableSystems (fun b => C (moveOp e b)) fun T => P (e '' T) := fun Q A _ _ f S c w => by
  have inj : Function.Injective Q.act := fun a b e => by rwa [← Absolute.norm_sub_eq_zero, ← Q.norm_act, map_sub, Absolute.norm_sub_eq_zero]
  have ev a : ∀ᶠ U in Site.large, ∀ b, f a = Q.act b → On U b.graph :=
    (eventually_all_finite (I := {b | f a = Q.act b}) (Set.Subsingleton.finite fun _ p _ q => inj (p.symm.trans q))).2 fun _ _ => eventually_on _
  obtain ⟨U, u, l, o⟩ := Site.exists_large ((Site.eventually_subset c).and (eventually_countable_forall.2 ev))
  obtain ⟨g, q⟩ := Site.exists_extend u e.injective.injOn
  let Q' : Rep k := ⟨Q.N, Q.act.comp (MulSemiringAction.toRingHom _ _ g⁻¹), fun b => (Q.norm_act _).trans (by simp [Norm.norm, Op.range, ← Hom.map_map])⟩
  have up {T r} (s : T ⊆ S) (w : Q.Within T r) : Q'.Within (e '' T) r := fun b o => w (g⁻¹ • b) (by
    rw [← Set.image_congr fun x m => q x (l (s m))] at o
    simpa [Set.image_compl_eq, Equiv.image_compl] using On.image o g⁻¹)
  obtain ⟨f', x, y⟩ := h Q' A f _ (c.image e) fun a => up le_rfl (w a)
  exact ⟨f', fun a b z => x a _ (by simpa [Q', moveOp_eq (o a b z) q]), fun a T s w => y a _ (Set.image_mono s) (up s w)⟩

theorem restrict (h : SolvesCountableSystems C P) {B : Subring R} (τ : B →+* R') {C' : Op k → R' → Prop} {P' : Set Site → R' → Prop} (mem : ∀ T r, T.Countable → P T r → r ∈ B)
    (c : ∀ b r, C b r.1 → C' b (τ r)) (p : ∀ T r, T.Countable → P T r.1 → P' T (τ r)) : SolvesCountableSystems C' P' := fun Q A _ _ f S s w =>
  let ⟨g, x, y⟩ := h Q A f S s w
  ⟨τ.comp (g.codRestrict B fun a => mem S _ s (y a S le_rfl (w a))), fun a b e => c b _ (x a b e), fun a T l w => p T _ (s.mono l) (y a T l w)⟩

theorem map (h : SolvesCountableSystems C P) (τ : R →+* R') {C' : Op k → R' → Prop} {P' : Set Site → R' → Prop} (c : ∀ b r, C b r → C' b (τ r))
    (p : ∀ T r, T.Countable → P T r → P' T (τ r)) : SolvesCountableSystems C' P' :=
  h.restrict (τ.comp (Subring.subtype ⊤)) (by simp) (fun b r => c b r) fun T r => p T r

theorem pi {R : I → Type} [∀ i, Ring (R i)] {C : ∀ i, Op k → R i → Prop} {P : ∀ i, Set Site → R i → Prop} (h : ∀ i, SolvesCountableSystems (C i) (P i)) :
    SolvesCountableSystems (fun b (r : ∀ i, R i) => ∀ i, C i b (r i)) fun T r => ∀ i, P i T (r i) := fun Q A _ _ f S s w => by
  choose g x y using fun i => h i Q A f S s w
  exact ⟨RingHom.pi g, fun a b e i => x i a b e, fun a T l w i => y i a T l w⟩

end SolvesCountableSystems

structure RepHom (Q Q' : Rep k) where
  hom : Op Q.N →+* Op Q'.N
  norm (r) : ‖hom r‖ = ‖r‖
  act (b) : hom (Q.act b) = Q'.act b

def RepHom.id (Q : Rep k) : RepHom Q Q := ⟨.id _, fun _ => rfl, fun _ => rfl⟩
def RepHom.trans (f : RepHom Q Q') (g : RepHom Q' Q'') : RepHom Q Q'' := ⟨g.hom.comp f.hom, by simp [f.norm, g.norm], by simp [f.act, g.act]⟩

theorem RepHom.within (f : RepHom Q Q') {r} (w : Q.Within S r) : Q'.Within S (f.hom r) := fun b o => f.act b ▸ (w b o).map f.hom

theorem within_mono {r} (w : Q.Within S r) (l : S ⊆ T) : Q.Within T r := fun b o => w b (On.mono o (Set.compl_subset_compl.2 l))

variable (Q) in
def loc : Subring (Op Q.N) where
  carrier := {r | ∃ S : Set Site, S.Countable ∧ Q.Within S r}
  zero_mem' := ⟨∅, by simp, fun _ _ => .zero_left _⟩
  one_mem' := ⟨∅, by simp, fun _ _ => .one_left _⟩
  neg_mem' := fun ⟨S, c, h⟩ => ⟨S, c, fun b o => (h b o).neg_left⟩
  add_mem' := fun ⟨_, c, h⟩ ⟨_, d, k⟩ => ⟨_, c.union d, fun b o => (within_mono h le_sup_left b o).add_left (within_mono k le_sup_right b o)⟩
  mul_mem' := fun ⟨_, c, h⟩ ⟨_, d, k⟩ => ⟨_, c.union d, fun b o => (within_mono h le_sup_left b o).mul_left (within_mono k le_sup_right b o)⟩

theorem mem_loc {r} (c : S.Countable) (w : Q.Within S r) : r ∈ loc Q := ⟨S, c, w⟩
theorem eventually_within {r} : r ∈ loc Q → ∀ᶠ S in Site.large, Q.Within S r := fun ⟨_, c, w⟩ => (Site.eventually_subset c).mono fun _ => within_mono w
theorem RepHom.mem (f : RepHom Q Q') {r} : r ∈ loc Q → f.hom r ∈ loc Q' := fun ⟨S, c, w⟩ => ⟨S, c, f.within w⟩
theorem act_mem (b) : Q.act b ∈ loc Q := (exists_on b.graph).imp fun _ o => ⟨o.1, fun _ p => (Absolute.commute_of_on o.2 p).map _⟩

variable [IsRich k] (q : ℚ →+* Op k)

theorem exists_units_off (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (c : S.Countable) :
    ∃ u : ι → ι → Op k, IsUnits u ∧ ∀ i j, On Sᶜ (u i j).graph := by
  obtain ⟨_, p, -⟩ := (IsRich.out (k := k)).packings ι
  obtain ⟨u, h⟩ := exists_isUnits p
  obtain ⟨T, t, o⟩ := Site.exists_large (eventually_all.2 fun i => eventually_all.2 fun j => eventually_on (u i j).graph)
  obtain ⟨g, d⟩ := Site.exists_disjoint t c
  exact ⟨_, h.map (MulSemiringAction.toRingHom _ _ g), fun i j => by simpa using On.compl (On.image (o i j) g) d⟩

include q

theorem big_op : Big (Op k) := ⟨⟨q⟩, fun ι _ _ _ _ _ a =>
  let ⟨_, c, o⟩ := Site.exists_large (eventually_all.2 fun x => eventually_on (a x).graph)
  (exists_units_off ι c).imp fun _ h => ⟨h.1, fun x i j => Absolute.commute_of_on (o x) (h.2 i j)⟩⟩

theorem big_loc (Q : Rep k) : Big (loc Q) := ⟨⟨(Q.act.codRestrict _ act_mem).comp q⟩, fun ι _ _ _ _ _ a =>
  let ⟨_, c, o⟩ := Site.exists_large (eventually_all.2 fun x => eventually_within (a x).2)
  let ⟨_, h, p⟩ := exists_units_off (k := k) ι c; ⟨_, h.map (Q.act.codRestrict _ act_mem), fun x i j => Subtype.ext (o x _ (p i j))⟩⟩

theorem exists_upper (Q : I → Rep k) : ∃ U : Rep k, ∀ i, Nonempty (RepHom (Q i) U) := by
  classical
  have fin (s : Finset I) : ∃ U : Rep k, ∀ i ∈ s, Nonempty (RepHom (Q i) U) := by
    induction s using Finset.induction with
    | empty => exact ⟨⟨k, .id _, fun _ => rfl⟩, by simp⟩
    | insert i s _ h =>
      obtain ⟨U, h⟩ := h
      obtain ⟨M, _, u, v, a, b, e⟩ := (big_op q).exists_amalgam (Q i).act U.act (by simp [Rep.norm_act])
      exact ⟨⟨M, v.comp U.act, by simp [b, U.norm_act]⟩, Finset.forall_mem_insert .. |>.2 ⟨⟨u, a, e⟩, fun i m => ⟨(h i m).some.trans ⟨v, b, fun _ => rfl⟩⟩⟩⟩
  choose U h using fin
  obtain ⟨M, _, f, e, n⟩ := exists_lim atTop fun s => (U s).N
  refine ⟨⟨M, f.comp (RingHom.pi fun s => (U s).act), fun b => n _ _ (.of_forall fun s => (U s).norm_act b)⟩, fun i => ?_⟩
  have m : ∀ᶠ s : Finset I in atTop, i ∈ s := (eventually_ge_atTop {i}).mono (by simp)
  refine ⟨.mk' ⟨⟨fun r => f fun s => if m : i ∈ s then (h s i m).some.hom r else 0, .trans (e _ _ ?_) f.map_one⟩, fun _ _ => .trans (e _ _ ?_) (f.map_mul ..)⟩
    fun _ _ => .trans (e _ _ ?_) (f.map_add ..), fun _ => n _ _ ?_, fun _ => e _ _ ?_⟩ <;> exact m.mono fun s m => by simp [m, RepHom.norm, RepHom.act]

theorem exists_universal : ∃ U : Rep k, SolvesCountableSystems (fun b r => r = U.act b) U.Within := by
  let type (Q : Rep k) (r : ℕ → Op Q.N) := (fun i j l => r l = r i + r j, fun i j l => r l = r i * r j, fun i b => r i = Q.act b, fun i b => Commute (r i) (Q.act b))
  choose V r e using fun t : {t // ∃ Q r, type Q r = t} => t.2
  obtain ⟨U, h⟩ := exists_upper q V
  refine ⟨U, fun Q A _ _ f _ _ _ => ?_⟩
  obtain ⟨σ, s⟩ := exists_surjective_nat A
  choose n s using s
  let t : {t // ∃ Q r, type Q r = t} := ⟨_, Q, f ∘ σ, rfl⟩
  have e : type (V t) (r t) = type Q (f ∘ σ) := e t
  simp only [type, Prod.mk.injEq, funext_iff, eq_iff_iff, Function.comp] at e
  obtain ⟨add, mul, const, comm⟩ := e
  obtain ⟨h⟩ := h t
  exact ⟨h.hom.comp (.mk' ⟨⟨fun a => r t (n a), ((const _ 1).2 (by simp [s])).trans (map_one _)⟩, fun _ _ => (mul ..).2 (by simp [s])⟩
    fun _ _ => (add ..).2 (by simp [s])), fun a b e => (congrArg _ ((const _ b).2 (by rwa [s]))).trans (h.act b),
      fun a T _ w => h.within fun b o => (comm ..).2 (by rw [s]; exact w b o)⟩

variable [Complete k]

variable (Q) in
def Through (r s : Op Q.N) : Prop := ∃ u ∈ loc Q, ∃ v ∈ loc Q, r = u * s * v

omit q [IsRich k] [Complete k] in
theorem Through.map {r s} (h : Through Q r s) (f : RepHom Q Q') : Through Q' (f.hom r) (f.hom s) :=
  let ⟨_, a, _, b, e⟩ := h; ⟨_, f.mem a, _, f.mem b, by simp [e]⟩

theorem exists_through {r s} (a : r ∈ loc Q) (b : s ∈ loc Q) (n : ‖r‖ = ‖s‖) : ∃ (Q' : Rep k) (f : RepHom Q Q'), Through Q' (f.hom r) (f.hom s) := by
  obtain ⟨S, c, a, b⟩ := Site.exists_large ((eventually_within a).and (eventually_within b))
  obtain ⟨e, z⟩ := exists_range_compl c
  obtain ⟨J⟩ := Absolute.upow k (hyperfilter ℕ) Q
  have w {r} (a : Q.Within S r) x : Commute (J.old r) (J.act.comp (moveOp e) x) := J.commute c a (z ▸ Op.lies_iff.1 (RamanujanBound.lies_moveOp e x))
  obtain ⟨M, _, h, i, u, v, x, y, t⟩ := (big_op ((Op.mapHom (udiag _ k).toHom).comp q)).exists_factor _ (w a) (w b) (by simp [J.norm_baseMap, n])
  let Q' : Rep k := ⟨M, (h.comp J.old).comp Q.act, by simp [i, J.norm_baseMap, Q.norm_act]⟩
  have m {u} (x : ∀ a, Commute u (h (J.act.comp (moveOp e) a))) : u ∈ loc Q' := mem_loc (Q := Q') c fun b o => by
    obtain ⟨a, p⟩ := exists_moveOp (b := b.map (udiag (hyperfilter ℕ) k).toHom) (e := e) (by simpa [z])
    simpa [p, J.act_const (Op.graph_map ..)] using! x a
  exact ⟨Q', ⟨h.comp J.old, by simp [Q', i, J.norm_baseMap], fun _ => rfl⟩, u, m x, v, m y, t⟩

theorem exists_equivalent (Q : Rep k) (s : Finset (loc Q × loc Q)) :
    ∃ (Q' : Rep k) (f : RepHom Q Q'), ∀ p ∈ s, ‖p.1.1‖ = ‖p.2.1‖ → Through Q' (f.hom p.1) (f.hom p.2) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨Q, .id Q, by simp⟩
  | insert p s _ h =>
    obtain ⟨Q', f, h⟩ := h
    by_cases e : ‖p.1.1‖ = ‖p.2.1‖; swap; · exact ⟨Q', f, Finset.forall_mem_insert .. |>.2 ⟨(absurd · e), h⟩⟩
    obtain ⟨Q'', g, t⟩ := exists_through q (Q := Q') (f.mem p.1.2) (f.mem p.2.2) (by simpa [f.norm])
    exact ⟨Q'', f.trans g, Finset.forall_mem_insert .. |>.2 ⟨fun _ => t, fun p m e => (h p m e).map g⟩⟩

omit q in
theorem exists_norm_eq (r : Op N) : ∃ b : Op k, ‖b‖ = ‖r‖ := by
  obtain ⟨X, -, -, -, e⟩ := (IsRich.out (k := k)).exists_between (N' := (⊥ : k.Sub Unit)) (N := ⊤) trivial trivial bot_le (t := rk r.range) (rk_bot.trans_le (rk_nonneg _)) ((rk_le_one _).trans (by simp))
  obtain ⟨Y, -, c⟩ := (IsRich.out (k := k)).exists_isCompl (X := X) (le_baseConstantPart (k := (⊤ : SubField k)) trivial)
  obtain ⟨b, -, rfl, -⟩ := Op.exists_proj c
  exact ⟨b, e⟩

theorem SolvesCountableSystems.exists_isometric {c : Op k → Op N} {P : Set Site → Op N → Prop} (h : SolvesCountableSystems (fun b r => r = c b) P) (n : ∀ b, ‖c b‖ = ‖b‖) (Q : Rep k)
    (s : Finset (loc Q)) (t : S.Countable) : ∃ (A : Subring (loc Q)) (g : A →+* Op N), (∀ r ∈ s, ∃ m : r ∈ A, ‖g ⟨r, m⟩‖ = ‖r.1‖) ∧
      (∀ a b, a.1.1 = Q.act b → g a = c b) ∧ ∀ a, ∀ T ⊆ S, Q.Within T a.1.1 → P T (g a) := by
  classical
  choose b e using fun r : loc Q => exists_norm_eq (k := k) r.1
  obtain ⟨Q', f, z⟩ := exists_equivalent q Q (s.image (fun r => (r, ⟨_, act_mem (b r)⟩)) ∪ s.image fun r => (⟨_, act_mem (b r)⟩, r))
  choose u hu v hv x using fun r : s => z _ (Finset.mem_union_left _ (s.mem_image_of_mem _ r.2)) (by simp [Q.norm_act, e])
  choose u' hu' v' hv' y using fun r : s => z _ (Finset.mem_union_right _ (s.mem_image_of_mem _ r.2)) (by simp [Q.norm_act, e])
  let w (p : s × Fin 6) : loc Q' := ![⟨_, f.mem p.1.1.2⟩, ⟨_, act_mem (b p.1)⟩, ⟨_, hu p.1⟩, ⟨_, hv p.1⟩, ⟨_, hu' p.1⟩, ⟨_, hv' p.1⟩] p.2
  let A := (Algebra.adjoin ℤ (.range w)).toSubring
  have : Countable A := Cardinal.mk_le_aleph0_iff.1 ((Algebra.cardinalMk_adjoin_le ℤ (.range w)).trans (by simp))
  obtain ⟨U, t, l, o⟩ := Site.exists_large ((Site.eventually_subset t).and (eventually_countable_forall.2 fun a : A => eventually_within a.1.2))
  obtain ⟨g, const, off⟩ := h Q' A ((loc Q').subtype.comp A.subtype) U t o
  let F := f.hom.restrict (loc Q) (loc Q') fun _ => f.mem
  refine ⟨A.comap F, g.comp (F.restrict _ _ fun _ => id), fun r m => ?_, fun a b e => const _ b ((congrArg f.hom e).trans (f.act b)),
    fun a T s w => off _ T (s.trans l) (f.within w)⟩
  let a (i) : A := ⟨w (⟨r, m⟩, i), Algebra.subset_adjoin (R := ℤ) (Set.mem_range_self _)⟩
  have le {x u y v : A} (e : x.1.1 = u.1.1 * y.1.1 * v.1.1) : ‖g x‖ ≤ ‖g y‖ := by
    rw [show x = u * y * v from Subtype.ext (Subtype.ext e), map_mul, map_mul]; exact (norm_mul_le_left ..).trans (norm_mul_le_right ..)
  refine ⟨(a 0).2, (le_antisymm (@le (a 0) (a 2) (a 1) (a 3) ((x ⟨r, m⟩).trans (congrArg (_ * · * _) (f.act _)))) (@le (a 1) (a 4) (a 0) (a 5) ((f.act _).symm.trans (y ⟨r, m⟩)))).trans ?_⟩
  rw [const (a 1) (b r) rfl, n, e]

theorem SolvesCountableSystems.absolute {F : Lin} [Sited F] (j : SitedFieldEmbedding k F) (act : Op F →+* Op N) (norm : ∀ a, ‖act a‖ = ‖a‖)
    (h : SolvesCountableSystems (fun b r => r = act (b.map j.toHom)) fun T r => ∀ a, On Tᶜ a.graph → Commute r (act a)) : Absolute j := fun Q => by
  classical
  choose A g iso const off using fun i : Finset (loc Q) × Finset {S : Set Site // S.Countable} =>
    h.exists_isometric q (by simp [norm]) Q i.1 (i.2.countable_toSet.biUnion fun S _ => S.2)
  have m r : ∀ᶠ i in atTop, ∃ m : r ∈ A i, ‖g i ⟨r, m⟩‖ = ‖r.1‖ := (eventually_ge_atTop ({r}, ∅)).mono fun i l => iso i r (l.1 (by simp))
  obtain ⟨M, _, f, e, n⟩ := exists_lim (I := Finset (loc Q) × Finset {S : Set Site // S.Countable}) atTop fun _ => N
  obtain ⟨old, G, o, v⟩ := exists_limHom f e g fun r => (m r).mono fun _ h => h.1
  obtain ⟨L, _, x, y, nx, ny, z⟩ := (big_loc q Q).exists_amalgam (loc Q).subtype old fun r => by
    rw [o]; exact (n _ _ ((m r).mono fun i ⟨x, e⟩ => by rwa [v i r x])).symm
  replace z r m : x r = y (f (G ⟨r, m⟩)) := o _ ▸ z ⟨r, m⟩
  refine ⟨L, x, y.comp (f.comp ((Pi.constRingHom _ _).comp act)), nx, fun a => (ny _).trans (n _ _ (.of_forall fun _ => norm a)), fun {a b} p => ?_,
    fun {S r a} c w o => ?_⟩ <;> simp only [RingHom.comp_apply]
  · obtain rfl : a = b.map j.toHom := Op.graph_inj.1 (by simpa)
    rw [z _ (act_mem b)]
    exact congrArg y (e _ _ ((m ⟨_, act_mem b⟩).mono fun i ⟨x, _⟩ => by rw [v i _ x, const i _ b rfl]; rfl))
  rw [z r (mem_loc c w)]
  refine Commute.map ?_ y
  rw [commute_iff_eq, ← map_mul, ← map_mul]; apply e
  filter_upwards [m ⟨r, mem_loc c w⟩, eventually_ge_atTop (∅, {⟨S, c⟩})] with i ⟨x, _⟩ l
  rw [Pi.mul_apply, Pi.mul_apply, v i _ x]
  exact off i _ S (Set.subset_iUnion₂ (s := fun (S : {S : Set Site // S.Countable}) _ => S.1) ⟨S, c⟩ (l.2 (by simp))) w a o

end SteinbergForms.Lifting.Field
