import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Sums.SummandTwists

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Prime.Pairs

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Summit.Prime.Strong
open Robustness.Compare (hit sectionAction_sectionAction map_sectionAction IsNearIsoToQuotients)
open Robustness.Link (gauge_le kos)
open Robustness.Covers (Cvx)
open Summit.Model.Over (mem_step)

variable {P ι J F : Type} [Limit.Divisors P] {d n : ℕ} {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {𝕋 : Summit.Near.EvenSiteBaseChange 𝕐} {χ : Change 𝕐.C 𝕐.Fn 𝕋.base.C 𝕋.base.Fn} {a b c o : Deg H}

set_option maxHeartbeats 600000 in
theorem kos_equiv {K : Type} [OpField K] {A B : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {u : Deg H} (φ : ∀ a, Cvx a → (A.twist u).obj a →ₗ[Kᵐᵒᵖ] B.obj a) (bij : ∀ a p, Function.Bijective (φ a p))
    (comm : ∀ a b p q s v, φ b q (hit A (a + u) (b + u) s v) = hit B a b s (φ a p v)) (p : Cvx a) (q : Cvx o) (x : Fin n → Subring.center 𝕐.Ring) :
    kos Rk B (𝕐.all.cen o <| x ·) o a ≤ kos Rk A (𝕐.all.cen o <| x ·) o (a + u) := by
  have row (U : Finset (Fin n)) : Cvx (a + U.card • o) := p.add (Products.Rough.convex_nsmul q _)
  let F := LinearEquiv.piCongrRight fun U => .ofBijective _ (bij _ (row U))
  have eq v : F (Robustness.Link.differential (A.twist u) (𝕐.all.cen o <| x ·) o a v) = Robustness.Link.differential B (𝕐.all.cen o <| x ·) o a (F v) := funext fun V => by
    change φ _ _ _ = _
    simp only [Robustness.Compare.differential_eq, Generic.matrix, LinearMap.pi_apply, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun U _ => ?_
    obtain ⟨s, -, k⟩ := Tests.Filtration.exists_of (Robustness.Compare.coef_mem (a := a) (x := (𝕐.all.cen o <| x ·)) (fun _ => Tests.Filtration.of_mem ..) U V)
    have := comm _ _ (row U) (row V) s (v U)
    simp only [hit] at this; rwa [add_sub_add_right_eq_sub, k] at this
  refine le_trans (gauge_le Rk F.symm.toLinearMap (F.surjective.forall.2 fun v z => ?_)) Robustness.Compare.koszul_twist_eq_add.le
  rw [LinearEquiv.coe_coe, F.symm_apply_apply]
  exact ⟨F.map_eq_zero_iff.1 ((eq v).trans z), fun ⟨w, k⟩ => ⟨_, (eq w).symm.trans (congrArg F k)⟩⟩

structure Shift (T T' : Leaf H 𝕋 χ) (u : Deg H) where
  cv : Cvx u
  {N : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)}
  f : N ⟶ T.V.twist u
  g : N ⟶ T'.V
  left {a : Deg H} : Cvx a → Function.Bijective (f.app a).hom
  right {a : Deg H} : Cvx a → Function.Bijective (g.app a).hom
  parts {a : Deg H} : Cvx a → ∀ v, ((f.app a).hom v ∈ T.Y.row (a + u) ↔ (g.app a).hom v ∈ T'.Y.row a) ∧ ((f.app a).hom v ∈ T.X.row (a + u) ↔ (g.app a).hom v ∈ T'.X.row a)

namespace Shift

variable {T T' : Leaf H 𝕋 χ} {u : Deg H} (e : Shift T T' u) (p : Cvx a)

include e in
theorem twin : StrongRankDescent.Twin u T.Y T.X T'.Y T'.X := StrongRankDescent.twin_of e.f e.g fun _ p => ⟨(e.left p).2, (e.right p).2, e.parts p⟩

noncomputable def map : T.V.obj (a + u) ≃ₗ[𝕋.base.Cᵐᵒᵖ] T'.V.obj a := (LinearEquiv.ofBijective (e.f.app a).hom (e.left p)).symm ≪≫ₗ .ofBijective (e.g.app a).hom (e.right p)

theorem map_app (v) : e.map p ((e.f.app a).hom v) = (e.g.app a).hom v := congrArg (e.g.app a).hom ((LinearEquiv.ofBijective (e.f.app a).hom (e.left p)).symm_apply_apply v)

theorem mem : ∀ v, (v ∈ T.Y.row (a + u) ↔ e.map p v ∈ T'.Y.row a) ∧ (v ∈ T.X.row (a + u) ↔ e.map p v ∈ T'.X.row a) := (e.left p).2.forall.2 fun v => e.map_app p v ▸ e.parts p v

theorem comm (q : Cvx b) (s) : ∀ v, e.map q (hit T.V (a + u) (b + u) s v) = hit T'.V a b s (e.map p v) := (e.left p).2.forall.2 fun v => by
  rw [map_app, ← map_sectionAction e.g, ← e.map_app q, map_sectionAction e.f]; simp only [hit, add_sub_add_right_eq_sub]

noncomputable abbrev clean {𝒯 : Set (Deg H)} (late : ∀ t ∈ 𝒯, Weak.ample H (t - u)) : Shift (T.clean 𝒯) (T'.clean ((· + u) ⁻¹' 𝒯)) u := { e with
  parts := fun {a} p v => ⟨(e.parts p v).1, (Leaf.mem_torsion (T := T)).trans (.trans (and_congr (e.parts p v).1 (by
    have key {b} (q : Weak.ample H b) s : hit T.V (a + u) (b + u) s ((e.f.app a).hom v) ∈ T.X.row _ ↔ hit T'.V a b s ((e.g.app a).hom v) ∈ T'.X.row b := by
      rw [(e.mem (Weak.isConvex_of_ample q) _).2, e.comm p, map_app]
    refine ⟨fun k b m q s i => (key q s).1 (k _ m ((Weak.ample H).add q e.cv) s (by rwa [add_sub_add_right_eq_sub])), fun k => (add_right_surjective u).forall.2 fun b m _ s i => ?_⟩
    have q := add_sub_cancel_right b u ▸ late _ m
    exact (key q s).2 (k b m q s (by rwa [add_sub_add_right_eq_sub] at i)))) (Leaf.mem_torsion (T := T')).symm)⟩ }

open Classical in
noncomputable def lift (a : Deg H) (s : 𝕐.Ring) : T.Y.row 0 →ₗ[𝕋.base.Cᵐᵒᵖ] T'.Y.row a :=
  if p : Cvx a then ((e.map p).toLinearMap ∘ₗ hit T.V 0 (a + u) s).restrict fun _ m => (e.mem p _).1.1 (T.Y.keeps (Tests.Filtration.of_mem ..) m) else 0

theorem val_lift (s v) : (e.lift a s v).1 = e.map p (hit T.V 0 (a + u) s v) := by simp only [lift, p, ↓reduceDIte]; rfl

noncomputable def back : T'.Y.row a →ₗ[𝕋.base.Cᵐᵒᵖ] T.Y.row (a + u) := (e.map p).symm.toLinearMap.restrict fun v m => (e.mem p _).1.2 (by simpa using m)

include e in
theorem exists_quot : ∃ φ : ∀ a, Cvx a → ((T.Y.mod T.X).twist u).obj a →ₗ[𝕋.base.Cᵐᵒᵖ] (T'.Y.mod T'.X).obj a, (∀ a p, Function.Bijective (φ a p)) ∧
    ∀ a b p q s v, φ b q (hit (T.Y.mod T.X) (a + u) (b + u) s v) = hit _ a b s (φ a p v) := by
  obtain ⟨φ, val⟩ : ∃ φ : ∀ a, Cvx a → (T.Y.mod T.X).obj (a + u) →ₗ[𝕋.base.Cᵐᵒᵖ] (T'.Y.mod T'.X).obj a, ∀ a p v, φ a p (toMod _ _ v) = toMod _ _ ⟨_, (e.mem p _).1.1 v.2⟩ :=
    ⟨fun a p => (Generic.Part.step (ModuleCat.ofHom (e.map p).toLinearMap) (fun v => (e.mem p v).1.1) fun v => (e.mem p v).2.1).hom, fun _ _ _ => rfl⟩
  refine ⟨φ, fun a p => ⟨(injective_iff_map_eq_zero _).2 ((toMod_onto T.Y T.X).forall.2 fun v z => (toMod_zero _ _).2 ((e.mem p _).2.2 ((toMod_zero _ _).1 ((val a p v).symm.trans z)))),
    (toMod_onto _ _).forall.2 fun v => ⟨_, (val a p (e.back p v)).trans (congrArg _ (Subtype.ext ((e.map p).apply_symm_apply _)))⟩⟩, fun a b p q s => (toMod_onto T.Y T.X).forall.2 fun v => ?_⟩
  rw [act_toMod, val, val, act_toMod]; exact congrArg _ (Subtype.ext (e.comm p q s _))

include e

theorem inverted {y} (k : IsInverted o (T.Y.mod T.X) y) : IsInverted o (T'.Y.mod T'.X) y := ⟨k.1, k.2.1, by
  rintro a _ p rfl
  obtain ⟨⟨φ, bij, comm⟩, ker, onto⟩ := And.intro e.exists_quot (add_eq_zero.1 (k.2.2 (p.add e.cv) (add_right_comm ..)))
  refine le_zero_iff.1 (add_nonpos ((Rk.mono ?_ ?_).trans ((Rk.map_le (φ a p) ..).trans ker.le)) ((Rk.mono ?_ ?_).trans ((Rk.map_le (φ _ (p.add k.1)) ..).trans onto.le)))
  · exact (bij a p).2.forall.2 fun v z => ⟨v, (bij _ (p.add k.1)).1 ((comm _ _ p _ _ v).trans (Eq.trans z (map_zero _).symm)), rfl⟩
  · exact (Submodule.map_bot _).le
  · exact (bij _ (p.add k.1)).2.forall.2 fun v _ => ⟨v, trivial, rfl⟩
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨_, (comm _ _ p _ _ v).symm⟩⟩

include p in
theorem size : Rk (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ ((T'.Y.mod T'.X).obj a)) ⊥ ≤ Rk (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ ((T.Y.mod T.X).obj (a + u))) ⊥ := let ⟨φ, bij, _⟩ := e.exists_quot
  (Rk.mono ((Submodule.map_top _).trans (LinearMap.range_eq_top.2 (bij a p).2)).ge (Submodule.map_bot _).le).trans (Rk.map_le (φ a p) ⊤ ⊥)

include p in
set_option maxHeartbeats 600000 in
theorem koszul_length_twist_le (q : Cvx o) (x : Fin n → Subring.center 𝕐.Ring) : kos Rk (T'.Y.mod T'.X) (𝕐.all.cen o <| x ·) o a ≤ kos Rk (T.Y.mod T.X) (𝕐.all.cen o <| x ·) o (a + u) := by
  obtain ⟨φ, bij, comm⟩ := e.exists_quot
  exact kos_equiv (A := T.Y.mod T.X) (B := T'.Y.mod T'.X) φ bij comm p q x

end FormsAsCovers.Summit.Prime.Pairs.Shift

namespace FormsAsCovers.Summit.Prime.Inner.Folding.Term

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Finset Maass Matrix Summit.Prime.Strong Summit.Weak.Cone Pairs
open Robustness.Compare (hit table Mimics IsGuided)
open Robustness.Covers (Cvx)
open Robustness.Exact (off)
open Summit.Model.Over (mem_step)

variable {B : Ground} {P ν : Type} [Limit.Divisors P] {d N W m : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} [Fintype ν] [DecidableEq ν]
  {𝔸 : ν → Window 𝕐 H d} {R Q : Inner 𝕐 H A} {h : B.SplitsAt tripleUltrafilter} {g : ν → Deg H} {F : Q.Folding fun l : Finset (Fin (d + 1)) × ν => g l.2 + #l.1 • (𝔸 l.2).h} {p : Q.Poles h}
  {f : 𝕐.C →ₒ B.E} {Θ : Ray 𝕐 H N} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {c : B.Cell tripleUltrafilter} {X Y : c.Sub} {a : Deg H} {η : ℝ}
  {S : F.Term p R f Θ W} (O : CellChoice f c) {b u : Deg H}

variable (S) in
abbrev beyond (cv : Cvx u) : F.Term p R f Θ 0 := { S with o := u + S.o, cv := cv.add S.cv, rows := by simp }

variable (S m) in
set_option maxHeartbeats 1600000 in
theorem exists_shift (cv : Cvx u) (le : X ≤ Y) : ∃ e : Shift (S.leaf m O le) ((S.beyond cv).leaf m O le) u, ∀ a (q : Cvx a) v, HEq ((S.beyond cv).val' m O a (e.map q v)) (S.val' m O (a + u) v) := by
  have cones {K : Type} [OpField K] {r : Deg H → ℕ} (C : Weak.Cone K 𝕐 r) : ∃ (N : _) (f : N ⟶ (C.twist S.cv).module.twist u) (g : N ⟶ (C.twist (S.beyond cv).cv).module), ∀ a (q : Cvx a),
      Function.Bijective (f.app a).hom ∧ Function.Bijective (g.app a).hom ∧ ∀ v, HEq ((C.twist (S.beyond cv).cv).val q ((g.app a).hom v)) ((C.twist S.cv).val (q.add cv) ((f.app a).hom v)) := by
    obtain ⟨⟨f, k⟩, ⟨g, l⟩, t, m⟩ := And.intro (StrongRankDescent.exists_restrict C S.cv) (And.intro (StrongRankDescent.exists_restrict C (S.beyond cv).cv) (StrongRankDescent.exists_twice (u := u) (e := S.o) C.module rfl))
    refine ⟨_, (RamanujanBound.GrMod.twistF _ _ u).map f, CategoryTheory.CategoryStruct.comp t g, fun a q => ?_⟩
    have same v : HEq (C.val (q.add (S.beyond cv).cv) ((t.app a).hom v)) (C.val ((q.add cv).add S.cv) v) :=
      ((m a).2 (fun b w => ∀ c : Cvx b, HEq (C.val c w) (C.val ((q.add cv).add S.cv) v)) v).2 (fun _ => .rfl) _
    replace same v := (heq_of_eq ((l a q).2 _)).trans (same v)
    exact ⟨⟨fun v w e => C.val_injective ((q.add cv).add S.cv) (((k _ (q.add cv)).2 v).symm.trans ((congrArg _ e).trans ((k _ _).2 w))), (k _ (q.add cv)).1⟩,
      ⟨fun v w e => C.val_injective ((q.add cv).add S.cv) (eq_of_heq ((same v).symm.trans ((heq_of_eq (congrArg _ e)).trans (same w)))), (l a q).1.comp (m a).1⟩,
      fun v => (same v).trans (heq_of_eq ((k _ _).2 v).symm)⟩
  obtain ⟨N, i, j, k⟩ := cones ((R.cone h c m).map (O.φ m))
  have key {W} (S : F.Term p R f Θ W) (X : c.Sub) (a : Deg H) (q : Cvx a) v : v ∈ (S.sub O X m).row a ↔
      Mx.lin (look m R O (S.π.app (a + S.o))) ((((R.cone h c m).map (O.φ m)).twist S.cv).val q v) ∈ Robustness.Values.grow (O.φ m) (Rk.closure (rowOf (a := a + S.o) (F.parts p X m) (q.add S.cv))) :=
    SetLike.ext_iff.1 (((S.onto O m).row_pull (X := S.lower O X m) q).trans (congrArg _ (S.rowOf_lower O X m q))) v
  have move (X : c.Sub) {a b : Deg H} (x : Cvx a) (y : Cvx b) (e : b = a) {v : Fin (R.n a) → (O.𝕋 m).base.C} {w : Fin (R.n b) → (O.𝕋 m).base.C}
      (k : HEq w v) : Mx.lin (look m R O (S.π.app a)) v ∈ Robustness.Values.grow (O.φ m) (Rk.closure (rowOf (F.parts p X m) x)) ↔
      Mx.lin (look m R O (S.π.app b)) w ∈ Robustness.Values.grow (O.φ m) (Rk.closure (rowOf (F.parts p X m) y)) := by subst e k; rfl
  have part (X : c.Sub) {a} (q : Cvx a) v := (key S X _ (q.add cv) ((i.app a).hom v)).trans
    ((move X ((q.add cv).add S.cv) (q.add (S.beyond cv).cv) (add_assoc ..).symm ((k a q).2.2 v)).trans (key (S.beyond cv) X a q ((j.app a).hom v)).symm)
  let e : Shift (S.leaf m O le) ((S.beyond cv).leaf m O le) u := ⟨cv, i, j, fun q => (k _ q).1, fun q => (k _ q).2.1, fun q v => ⟨part Y q v, part X q v⟩⟩
  refine ⟨e, fun a q => (e.left q).2.forall.2 fun v => ?_⟩
  rw [e.map_app, (S.beyond cv).val'_eq m O q, S.val'_eq m O (q.add cv)]; exact (k a q).2.2 v

end FormsAsCovers.Summit.Prime.Inner.Folding.Term
