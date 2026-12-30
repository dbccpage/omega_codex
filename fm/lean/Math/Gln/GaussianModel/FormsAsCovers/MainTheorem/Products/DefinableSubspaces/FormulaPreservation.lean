import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.ApproximateSections
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.SubspaceTransfer

noncomputable section

namespace FormsAsCovers.Summit.Products.Bridges

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Products.Lat Products.Lat.Stage Products.Union

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {s : ℚ≥0} {E D : Stage F} {m m' : Mult ι} {e g : Point}

theorem finite_row (W : Stage F) (n a) : Module.Finite (W.Y n).Cᵐᵒᵖ ((W.M n).obj a) := inferInstance

structure Node (F : Frame ι X H) (s : ℚ≥0) where
  g : Point
  a : ι → Deg H
  pos : g.Pos
  slow : g .slow = s
  near : F.Near g a

abbrev Node.add (x : Node F s) {δ} (h : e .slow = 0 ∧ F.Near e δ) : Node F s := ⟨x.g + e, fun n => x.a n + δ n, x.pos.add e, by simp [h.1, x.slow], x.near.near_add h.2⟩

abbrev Node.of (p : g.Pos) (h : g .slow = s) : Node F s := ⟨g, _, p, h, F.near_deg g⟩

structure EndomorphismTwistData (E : Stage F) (s : ℚ≥0) where
  (src tgt : Node F s)
  t : Point
  flat : ∀ i, i ≠ .one → i ≠ .two → t i = 0
  shift : ι → Deg H
  u (n : ι) : Shifted (E.M n) (shift n)
  eq (n : ι) : src.a n + F.deg t n + shift n = tgt.a n

abbrev Maps (D : Stage F) (s : ℚ≥0) := ∀ (x : Node F s) n, Module.End (D.Y n).Cᵐᵒᵖ ((D.M n).obj (x.a n))

def EndomorphismTwistData.NearlyCommutes (r : EndomorphismTwistData E s) (c : Lat.Copy E D) (S : Maps D s) (δ : ℝ) : Prop := ∀ᶠ n in F.𝒰, ∀ b u, r.src.a n + F.deg r.t n = b →
  (c.level n).Takes b (r.tgt.a n) ((r.u n).app ..) u → Commute (S r.src n) (S r.tgt n) (fun x => u ∘ₗ ((D.M n).act _ b x).hom) (δ * D.unit n)

def strict (E : Stage F) (s : ℚ≥0) : Filter (Finset (EndomorphismTwistData E s) × ℝ) := atTop ×ˢ 𝓝[>] 0

abbrev StageWithCopy (E : Stage F) := Σ D, Lat.Copy E D

structure Probe (E : Stage F) (s : ℚ≥0) where
  p : StageWithCopy E
  S : Maps p.1 s
  n : ι

def commutingMapsFilter (E : Stage F) (s : ℚ≥0) : Filter (Probe E s) :=
  (strict E s).bind fun x => ⨆ (p : StageWithCopy E) (S : Maps p.1 s) (_ : ∀ r ∈ x.1, r.NearlyCommutes p.2 S x.2), Filter.map (Probe.mk p S) F.𝒰

theorem eventually_commutingMapsFilter_iff {f : Probe E s → Prop} : (∀ᶠ q in commutingMapsFilter E s, f q) ↔
    ∀ᶠ x in strict E s, ∀ (p : StageWithCopy E) (S : Maps p.1 s), (∀ r ∈ x.1, r.NearlyCommutes p.2 S x.2) → ∀ᶠ n in F.𝒰, f ⟨p, S, n⟩ := by
  simp only [commutingMapsFilter, eventually_bind, eventually_iSup, eventually_map]

variable (m m') in
abbrev Maps.lift (S : Maps D s) (x : Node F s) (n) : Module.End (D.Y n).Cᵐᵒᵖ ((((D.pow m').pow m).M n).obj (x.a n)) := ((S x n).compLeft _).compLeft _

variable (m m') in
def Small (f : Probe E s → ℝ) : Prop := ∀ η > 0, ∀ᶠ q in commutingMapsFilter E s, f q ≤ η * ((q.p.1.pow m').pow m).unit q.n

namespace Small

variable {f f' : Probe E s → ℝ}

theorem zero : Small (E := E) (s := s) m m' fun _ => 0 := fun _ p => .of_forall fun _ => (mul_pos p (Stage.pos ..)).le

theorem mono (h : Small m m' f) (l : ∀ q, f' q ≤ f q) : Small m m' f' := fun η p => (h η p).mono fun q => (l q).trans

theorem add (h : Small m m' f) (k : Small m m' f') : Small m m' fun q => f q + f' q :=
  fun _ p => ((h _ (half_pos p)).and (k _ (half_pos p))).mono fun _ l => by linarith [l.1, l.2]

theorem sum {κ : Type} [Fintype κ] {f : κ → Probe E s → ℝ} (h : ∀ k, Small m m' (f k)) : Small m m' fun q => ∑ k, f k q := by
  simpa only [← Finset.sum_apply] using Finset.sum_induction f (Small m m') (fun _ _ => add) zero fun k _ => h k

end Small

structure IsKind (s : ℚ≥0) (u : ((E.pow m').pow m).Endo e) (u' : ∀ p : StageWithCopy E, ((p.1.pow m').pow m).Endo e) : Prop where
  takes (p : StageWithCopy E) : ((p.2.pow m').pow m).Takes u (u' p)
  small (x y : Node F s) : (∀ n, x.a n + u.shift n = y.a n) → Small m m' fun q : Probe E s => skew (q.S.lift m m' x q.n) (q.S.lift m m' y q.n) (((u' q.p).u q.n).app ..)

theorem EndomorphismTwistData.small (r : EndomorphismTwistData E s) {f : Probe E s → ℝ} (h : ∀ p S δ, r.NearlyCommutes p.2 S δ → ∀ᶠ n in F.𝒰,
    f ⟨p, S, n⟩ ≤ Fintype.card (Fin (m.q n)) * (Fintype.card (Fin (m'.q n)) * (δ * p.1.unit n))) : Small m m' f := fun η z => by
  obtain ⟨A, a⟩ := m.le
  obtain ⟨B, b⟩ := m'.le
  refine eventually_commutingMapsFilter_iff.2 <| ((eventually_ge_atTop ({r} : Finset _)).prod_mk (eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds
    ((continuous_const_mul (A * B)).tendsto' 0 0 (mul_zero _) (eventually_le_nhds z))))).mono fun x ⟨i, j, k⟩ p S met => ?_
  refine (h p S _ (met r (by simpa using i))).mono fun n l => l.trans ?_
  have := m.pos n; have := m'.pos n; have := p.1.pos n; have : 0 < x.2 := j
  have := (Nat.cast_nonneg _).trans (a n)
  simp only [Fintype.card_fin]
  grw [a n, b n, ← show A * B * x.2 ≤ η from k]; linarith

theorem isKind_pow (v : E.Endo e) : IsKind s ((v.pow m').pow m) fun p => ((p.2.endo v).pow _).pow _ :=
  ⟨fun p => ((p.2.takes_endo v).pow _).pow _, fun x y e => EndomorphismTwistData.small ⟨x, y, 0, fun _ _ _ => rfl, _, v.u, by simpa using! e⟩ fun p S δ h => by
    filter_upwards [h, (x.near.above x.pos).isConvex, (y.near.above y.pos).isConvex] with n h a b
    simpa only [GrMod.act_one] using! (((h (x.a n) _ (by simp) ((p.2.takes_endo v).out a b (e n))).pow (Fin (m'.q n))).pow (Fin (m.q n))).skew_le 1⟩

theorem exists_endomorphismTwistData (x y : Node F s) (flat : ∀ i, i ≠ .one → i ≠ .two → e i = 0) (h : ∀ n, x.a n + F.deg e n = y.a n) : ∃ r : EndomorphismTwistData E s, ∀ {D c S δ},
    r.NearlyCommutes (D := D) c S δ → ∀ᶠ n in F.𝒰, Commute (S x n) (S y n) (fun z => ((D.M n).act _ _ z).hom) (δ * D.unit n) :=
  ⟨⟨x, y, e, flat, 0, fun _ => .central _ _ 1, by simpa⟩, fun {_ c _ _} k => (k.and (y.near.above y.pos).isConvex).mono fun n k =>
    k.1 (y.a n) .id (h n) ⟨k.2, k.2, by simp, by simp⟩⟩

set_option maxHeartbeats 1000000 in
theorem isKind_first (K : Rounding F.first) (l) : IsKind s (K.endo (E.pow m') l) fun _ => K.endo _ l := ⟨fun p => (p.2.pow _).takes_round K l, fun x y e =>
  let ⟨r, h⟩ := exists_endomorphismTwistData (E := E) x y (fun _ a _ => Pi.single_eq_of_ne a _) e
  r.small fun p _ _ k => (h k).mono fun n k => by
    have := finite_row (K.on (p.1.pow m')) n
    refine Commute.skew_le (f := fun _ : Unit => ((K.endo (p.1.pow m') l).u n).app (x.a n) (y.a n)) ((k.pow (Fin (m'.q n))).pi (Fin (K.q n)) fun _ i => ?_) ()
    refine ⟨.univ, fun j => (p.1.Y n).all.cen (F.deg (F.first.i.by K.e) n) ⟨_, (F.first.Q.forms_mem _ (K.mem l n i j)).1⟩, fun v => ?_⟩
    exact (Shifted.matrix_apply (M := (p.1.pow m').M n) _ v i).trans (Finset.sum_congr rfl fun _ _ => rfl)⟩

theorem isKind_second (K : Rounding F.second) (l) : IsKind s ((K.endo E l).pow m) fun _ => (K.endo _ l).pow m := ⟨fun p => (p.2.takes_round K l).pow _, fun x y e =>
  let ⟨r, h⟩ := exists_endomorphismTwistData (E := E) x y (fun _ _ a => Pi.single_eq_of_ne a _) e
  r.small fun _ _ _ k => (h k).mono fun n k => ((k.pi (Fin (K.q n)) (g := fun _ : Unit => _) fun _ i => ⟨_, _, (Shifted.matrix_apply _ · i)⟩).pow _).skew_le ()⟩

structure IsKept (s : ℚ≥0) (g : Point) (N : ((E.pow m').pow m).Sub) (N' : ∀ p : StageWithCopy E, ((p.1.pow m').pow m).Sub) : Prop where
  holds (p : StageWithCopy E) : ((p.2.pow m').pow m).Holds g N (N' p)
  small (x : Node F s) : x.g = g → Small m m' fun q : Probe E s => stray (q.S.lift m m' x q.n) ((N' q.p q.n).1 _)

namespace IsKept

variable {N A : ((E.pow m').pow m).Sub} {N' A' : ∀ p : StageWithCopy E, ((p.1.pow m').pow m).Sub} {u : ((E.pow m').pow m).Endo e} {u' : ∀ p : StageWithCopy E, ((p.1.pow m').pow m).Endo e}

theorem top (p : g.Pos) : IsKept (E := E) (m := m) (m' := m') s g ⊤ fun _ => ⊤ := ⟨fun _ => .top p, fun _ _ => Small.zero.mono fun _ => stray_top.le⟩

theorem bot (p : g.Pos) : IsKept (E := E) (m := m) (m' := m') s g ⊥ fun _ => ⊥ := ⟨fun _ => .bot p, fun _ _ => Small.zero.mono fun _ => stray_bot.le⟩

theorem sup (h : IsKept s g N N') (k : IsKept s g A A') : IsKept s g (N ⊔ A) fun p => N' p ⊔ A' p :=
  ⟨fun p => (h.holds p).sup (k.holds p), fun x e => ((h.small x e).add (k.small x e)).mono fun _ => stray_sup ..⟩

theorem inf (h : IsKept s g N N') (k : IsKept s g A A') : IsKept s g (N ⊓ A) fun p => N' p ⊓ A' p :=
  ⟨fun p => (h.holds p).inf (k.holds p), fun x e => ((h.small x e).add (k.small x e)).mono fun _ => stray_inf ..⟩

theorem push (h : IsKept s g N N') (k : IsKind s u u') (p : g.Pos) (z : e .slow = 0) : IsKept s (g + e) (u.push N) fun p => (u' p).push (N' p) :=
  ⟨fun p => (h.holds p).push (k.takes p), fun y e => by
    let x : Node F s := ⟨g, y.a - u.shift, p, by simpa [e, z] using y.slow, ((e ▸ y.near).add u.near.neg).congr⟩
    have e n : x.a n + u.shift n = y.a n := sub_add_cancel ..
    refine ((h.small x rfl).add (k.small x y e)).mono fun q => ?_
    rw [Endo.push, Shifted.map_apply _ ((k.takes q.p).shift.symm ▸ e _ : x.a q.n + (u' q.p).shift q.n = _)]; exact stray_map ..⟩

theorem pull (h : IsKept s (g + e) N N') (k : IsKind s u u') (p : g.Pos) (z : e .slow = 0) : IsKept s g (u.pull N) fun p => (u' p).pull (N' p) :=
  ⟨fun q => (h.holds q).pull (k.takes q) p, fun x e => ((h.small (x.add ⟨z, u.near⟩) (e ▸ rfl)).add (k.small x (x.add ⟨z, u.near⟩) fun _ => rfl)).mono fun q => by
    rw [Endo.pull, Shifted.comap_apply _ (congrArg (x.a q.n + ·) (congrFun (k.takes q.p).shift q.n))]; exact stray_comap ..⟩

theorem image {κ : Type} [Fintype κ] {u : κ → ((E.pow m').pow m).Endo e} {u' : κ → _} (k : ∀ l, IsKind s (u l) (u' l)) (z : e .slow = 0)
    (p : ∃ g₀ : Point, g₀.Pos ∧ g₀ + e = g) : IsKept s g (Finset.univ.sup fun l => (u l).push ⊤) fun p => Finset.univ.sup fun l => (u' l p).push ⊤ := by
  obtain ⟨g, p, rfl⟩ := p
  induction Finset.univ (α := κ) using Finset.cons_induction with
  | empty => exact bot (p.add e)
  | cons l _ _ h => simp only [Finset.sup_cons]; exact ((top p).push (k l) p z).sup h

end IsKept

variable (s E m m') in
abbrev kind : Family ((E.pow m').pow m) := ⟨⊥, 0, fun _ u => ∃ u', IsKind s u u', ⊥⟩

def nil (W : Stage F) (n t) : Shifted (W.M n) t := ⟨0, by simp⟩

theorem takes_nil (c : Lat.Copy E D) {n} {a b t : Deg H} {u : Shifted (E.M n) t} (z : u.app = 0) (p : IsConvex a.1) (q : IsConvex b.1) :
    (c.level n).Takes a b (u.app a b) ((nil D n t).app a b) := z ▸ c.takes_zero p q

set_option maxHeartbeats 500000 in
theorem exists_kept {N} (h : (kind s E m m').Formula g N) : ∃ N', IsKept s g N N' := by
  induction h with
  | top p => exact ⟨_, .top p⟩
  | base p => exact ⟨_, .bot p⟩
  | sup _ _ h k => exact let ⟨_, h⟩ := h; let ⟨_, k⟩ := k; ⟨_, h.sup k⟩
  | inf _ _ h k => exact let ⟨_, h⟩ := h; let ⟨_, k⟩ := k; ⟨_, h.inf k⟩
  | push z o p h => exact let ⟨_, h⟩ := h; let ⟨_, k⟩ := o; ⟨_, (h.push k p.isDef.has z).sup (.bot (p.isDef.has.add _))⟩
  | pull z o p _ h => exact let ⟨_, h⟩ := h; let ⟨_, k⟩ := o; ⟨_, h.pull k p z⟩
  | @solve α β _ _ g t i₀ N A a b y p q h k =>
    choose N' h using h
    choose A' k using k
    have key j i : ∃ u : ∀ (p : StageWithCopy E) n, Shifted (((p.1.pow m').pow m).M n) ((t n).b j - (t n).a i),
        (∀ (p : StageWithCopy E) {n} {a b : Deg H}, IsConvex a.1 → IsConvex b.1 → a + ((t n).b j - (t n).a i) = b → (((p.2.pow m').pow m).level n).Takes a b (((t n).u j i).app a b) ((u p n).app a b)) ∧
        ∀ x : Node F s, Small m m' fun q : Probe E s => skew (q.S.lift m m' (x.add (y.left i)) q.n) (q.S.lift m m' (x.add (y.right j)) q.n) ((u q.p q.n).app ..) := by
      obtain z | ⟨e, v, ⟨w, o⟩, z⟩ := y.op j i
      · exact ⟨fun _ _ => nil .., fun _ n _ _ p q _ => takes_nil _ (z n) p q, fun _ => Small.zero.mono fun _ => skew_zero.le⟩
      · exact ⟨fun p n => ((w p).u n).cast ((congrFun (o.takes p).shift n).trans (z n).1), fun c _ _ _ p q e => (z _).2 ▸ (o.takes c).out p q ((z _).1.symm ▸ e),
          fun x => o.small (x.add (y.left i)) (x.add (y.right j)) fun n => by simp [(z n).1]⟩
    choose u takes small using key
    refine ⟨_, .sup ⟨fun c => .solve y (h · |>.holds c) (k · |>.holds c) (takes · · c), fun x e => ?_⟩ (.bot (Family.Formula.solve y p q).isDef.has)⟩
    refine (((Small.sum fun i => (h i).small (x.add (y.left i)) (e ▸ rfl)).add (.sum fun j => (k j).small (x.add (y.right j)) (e ▸ rfl))).add
      (.sum fun j => .sum fun i => small j i x)).mono fun q => le_trans (le_of_eq ?_) (stray_solve _ _ _ _ _ i₀)
    have same (z) (e : z = x) (V) : stray (q.S.lift m m' x q.n) (Submodule.map ((((q.p.1.pow m').pow m).M q.n).act (z.a q.n) _ 1).hom V) = stray (q.S.lift m m' z q.n) V := by
      subst e; rw [GrMod.act_one]; exact congrArg _ V.map_id
    refine .trans (congrArg _ ((Submodule.map_comp ..).trans (congrArg _ (congrArg _ ?_)))) (same (x.add (y.left i₀)) (by simp [Node.add, y.zero]) _)
    exact Submodule.ext fun w => and_congr Set.mem_univ_pi.symm (.trans (forall_congr' fun j => by rw [LinearMap.pi_apply, LinearMap.sum_apply]; rfl) Set.mem_univ_pi.symm)

variable (K : Rounding F.first) (K' : Rounding F.second)

theorem isKept_base (p : (K.both K' E).Has g) : IsKept s g (K.both K' E).base fun p => (K.both K' p.1).base :=
  .sup (.image (isKind_first K) (by simp) (p.exists_add (le_add_right (Pi.single_le_single.2 K.e_le)))) <| by
    simp only [Rounding.pow_rel]; exact .image (isKind_second K') (by simp) (p.exists_add (le_add_left (Pi.single_le_single.2 K'.e_le)))

variable {K K'} in
theorem eventually_kept {I η} (h : (K.both K' E).Def g I) (k : (kind s E _ _).Def g I) (e : g .slow = s) (pos : 0 < η) : ∀ᶠ x in strict E s, ∀ (D) (c : Lat.Copy E D), ∃ A,
    letI N := ((c.corner.pow _).pow _).push A
    gap g ((c.both K K').map g I) (.principal N ⊔ (K.both K' D).bot) ≤ η ∧ ∀ S, (∀ r ∈ x.1, r.NearlyCommutes c S x.2) → ∀ᶠ n in F.𝒰,
      letI T := S.lift _ _ (.of h.has.pos e) n
      stray T ((N n).1 _) ≤ η * (K.on (K'.on D)).unit n ∧ stray T (((K.both K' D).base n).1 _) ≤ η * (K.on (K'.on D)).unit n := by
  obtain ⟨N, f, m, l⟩ := (k.frequently.and_eventually ((eventually_mem I).and (eventually_excess_lt₂ g I pos))).exists
  obtain ⟨N', f⟩ := exists_kept f
  refine Eventually.mono (eventually_commutingMapsFilter_iff.1 <| ((f.push (isKind_pow (Scalar.one E).endo) h.has.pos rfl).small (.of h.has.pos e) (add_zero g).symm η pos).and
    ((isKept_base K K' h.has).small (.of h.has.pos e) rfl η pos)) fun x small D c => ⟨N' ⟨D, c⟩, ?_, small ⟨D, c⟩⟩
  rw [← Endo.map_principal]
  refine ((c.maps_both K K').gap_corner h (.principal (f.holds ⟨D, c⟩))).trans_le ?_
  rw [gap, excess_eq_zero_of_le (sup_le (Order.Ideal.principal_le_iff.2 m) (h.bot_le (K.isFine_both K' E))), add_zero]
  exact (excess_mono₂ le_rfl le_sup_left g).trans l.le

end FormsAsCovers.Summit.Products.Bridges
