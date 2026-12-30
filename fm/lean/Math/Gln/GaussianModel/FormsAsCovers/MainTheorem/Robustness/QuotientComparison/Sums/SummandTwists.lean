import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Sums.AlmostIsomorphismReadings

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.StrongRankDescent

open CategoryTheory RamanujanBound QuaternionForms
open Robustness.Covers (Cvx)
open Robustness.Compare (hit HasSmallDefect)
open Robustness.Link (gauge_le)
open Robustness.Exact (off)
open Products.Rough (hom_act)

variable {P K : Type} [Grand.Limit.Divisors P] [GaussianFoundations.Laurent.OpField K] {d n : ℕ} {𝕏 : Summit.Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {S : Set (Deg H)} {a b e h o u : Deg H} {η : ℝ}
  {M N V W : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)}

def kerOf (f : N ⟶ M) : Generic.Part N := ⟨fun a => (f.app a).hom.ker, fun _ _ x _ v (z : _ = _) => (hom_act f x v).trans ((congrArg _ z).trans (map_zero _))⟩

theorem joins_of_covers (f : N ⟶ M) (g : N ⟶ V) (k : ∀ a ∈ S, (Function.Surjective (f.app a).hom ∧ Rk (f.app a).hom.ker (g.app a).hom.ker ≤ .ofReal η) ∧
    Function.Surjective (g.app a).hom ∧ Rk (g.app a).hom.ker (f.app a).hom.ker ≤ .ofReal η) : Joins M V S η := by
  let Z : Generic.Part N := ⟨fun a => (f.app a).hom.ker ⊓ (g.app a).hom.ker, fun _ _ _ m => inf_le_inf ((kerOf f).keeps m) ((kerOf g).keeps m)⟩
  have key {M} (f : N ⟶ M) (le : ∀ a, Z.row a ≤ (f.app a).hom.ker) : ∃ F : Z.quot ⟶ M, ∀ a, Function.Surjective (f.app a).hom → off Rk (F.app a).hom ≤ Rk (f.app a).hom.ker (Z.row a) := by
    refine ⟨GrMod.homMk (fun a => ModuleCat.ofHom (Submodule.liftQ _ _ (le a))) fun a b x m => ?_, fun a s => add_le_of_le_of_nonpos ?_ (Rk.eq_zero fun v _ => ?_).le⟩
    · rw [show Z.quot.act a b x = ModuleCat.ofHom ((Z.row a).mapQ _ (N.act a b x).hom (Z.keeps m)) from GrMod.mk'_act m]
      exact ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext (hom_act f x)))
    · exact (Rk.mono (Submodule.ker_liftQ _ _ (le a)).le (Z.row a).mkQ_map_self.le).trans (Rk.map_le ..)
    obtain ⟨v, rfl⟩ := s v; exact ⟨(Z.row a).mkQ v, rfl⟩
  obtain ⟨⟨F, x⟩, G, y⟩ := And.intro (key f fun _ => inf_le_left) (key g fun _ => inf_le_right)
  exact ⟨_, F, G, fun a m => ⟨(x a (k a m).1.1).trans ((Rk.self_inf ..).trans_le (k a m).1.2),
    (y a (k a m).2.1).trans ((Rk.inf_self ..).trans_le (k a m).2.2)⟩⟩

def Twin (u : Deg H) (Y X : Generic.Part V) (Y' X' : Generic.Part W) : Prop := ∃ (N : _) (f : N ⟶ Y.sub.twist u) (g : N ⟶ Y'.sub), ∀ a, Cvx a →
  Function.Surjective (f.app a).hom ∧ Function.Surjective (g.app a).hom ∧ ∀ v, Subtype.val ((f.app a).hom v) ∈ X.row (a + u) ↔ Subtype.val ((g.app a).hom v) ∈ X'.row a

variable {X Y T : Generic.Part V} {X' Y' T' : Generic.Part W}

set_option maxHeartbeats 800000 in
theorem twin_of (f : N ⟶ V.twist u) (g : N ⟶ W) (k : ∀ a, Cvx a → Function.Surjective (f.app a).hom ∧ Function.Surjective (g.app a).hom ∧ ∀ v,
    ((f.app a).hom v ∈ Y.row (a + u) ↔ (g.app a).hom v ∈ Y'.row a) ∧ ((f.app a).hom v ∈ X.row (a + u) ↔ (g.app a).hom v ∈ X'.row a)) : Twin u Y X Y' X' := by
  have up {a b x} (m : x ∈ 𝕐.all.deg H (b - a)) : x ∈ 𝕐.all.deg H (b + u - (a + u)) := by rwa [add_sub_add_right_eq_sub]
  let Z : Generic.Part N := ⟨fun a => (Y.row (a + u)).comap (f.app a).hom ⊓ (Y'.row a).comap (g.app a).hom, fun a b x m v l =>
    ⟨(congrArg (· ∈ Y.row (b + u)) (hom_act f x v)).mpr (Y.keeps (up m) l.1), (congrArg (· ∈ Y'.row b) (hom_act g x v)).mpr (Y'.keeps m l.2)⟩⟩
  refine ⟨Z.sub, GrMod.homMk (fun a => ModuleCat.ofHom ((f.app a).hom.restrict (p := Z.row a) (q := Y.row (a + u)) fun _ => And.left)) fun a b x m => ?_,
    GrMod.homMk (fun a => ModuleCat.ofHom ((g.app a).hom.restrict (p := Z.row a) (q := Y'.row a) fun _ => And.right)) fun _ _ _ m => by rw [Z.act_sub m, Y'.act_sub m]; exact ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext (hom_act g _ v.1)),
    fun a c => ⟨fun ⟨w, m⟩ => ?_, fun ⟨w, m⟩ => ?_, fun v => ((k a c).2.2 v.1).2⟩⟩
  · change _ = _ ≫ Y.sub.act (a + u) (b + u) x
    exact (congrArg (· ≫ _) (Z.act_sub m)).trans (.trans (by exact ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext (hom_act f x v.1))) (congrArg (_ ≫ ·) (Y.act_sub (up m))).symm)
  · obtain ⟨v, rfl⟩ := (k a c).1 w; exact ⟨⟨v, m, ((k a c).2.2 v).1.1 m⟩, rfl⟩
  obtain ⟨v, rfl⟩ := (k a c).2.1 w; exact ⟨⟨v, ((k a c).2.2 v).1.2 m, m⟩, rfl⟩

theorem Twin.exists_covers (k : Twin u Y X Y' X') (p : X ≤ T) (q : X' ≤ T') : ∃ (N : _) (f : N ⟶ (Y.mod T).twist u) (g : N ⟶ Y'.mod T'), ∀ a, Cvx a →
    (Function.Surjective (f.app a).hom ∧ Rk (f.app a).hom.ker (g.app a).hom.ker ≤ Rk (T.row (a + u)) (X.row _)) ∧
      Function.Surjective (g.app a).hom ∧ Rk (g.app a).hom.ker (f.app a).hom.ker ≤ Rk (T'.row a) (X'.row a) := by
  have key {V : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} (Y X : Generic.Part V) : ∃ π : Y.sub ⟶ Y.mod X, ∀ a, Function.Surjective (π.app a).hom ∧ ∀ v : Y.row a, (π.app a).hom v = 0 ↔ v.1 ∈ X.row a :=
    ⟨GrMod.homMk (fun a => ModuleCat.ofHom ((X.row a).mkQ.submoduleMap _)) fun _ _ _ m => by rw [Generic.Part.act_mod m, Y.act_sub m]; rfl,
      fun a => ⟨LinearMap.submoduleMap_surjective _ _, fun _ => Subtype.ext_iff.trans (Submodule.Quotient.mk_eq_zero (X.row a))⟩⟩
  obtain ⟨⟨N, f, g, k⟩, ⟨π, x⟩, ρ, y⟩ := And.intro k (And.intro (key Y T) (key Y' T'))
  refine ⟨N, f ≫ (GrMod.twistF _ _ u).map π, g ≫ ρ, fun a c => ⟨⟨(x (a + u)).1.comp (k a c).1, ?_⟩, (y a).1.comp (k a c).2.1, ?_⟩⟩
  · exact gauge_le Rk ((Y.row (a + u)).subtype ∘ₗ (f.app a).hom) fun v z => ⟨((x (a + u)).2 _).1 z, fun m => ((y a).2 _).2 (q a (((k a c).2.2 v).1 m))⟩
  exact gauge_le Rk ((Y'.row a).subtype ∘ₗ (g.app a).hom) fun v z => ⟨((y a).2 _).1 z, fun m => ((x (a + u)).2 _).2 (p _ (((k a c).2.2 v).2 m))⟩

theorem Twin.joins_ray (k : Twin u Y X Y' X') (p : X ≤ T) (few : ∀ a ∈ S, Cvx a ∧ Rk (T.row (a + u)) (X.row _) ≤ .ofReal η) : Joins ((Y.mod T).twist u) (Y'.mod X') S η :=
  let ⟨_, f, g, k⟩ := k.exists_covers p le_rfl
  joins_of_covers f g fun a m => (k a (few a m).1).imp (.imp_right (le_trans · (few a m).2)) (.imp_right (le_trans · ((Rk.self _).trans_le zero_le)))

variable {r : Deg H → ℕ} (C : Weak.Cone K 𝕐 r)

theorem exists_restrict (cv : Grand.Limit.IsConvex o.1) : ∃ f : C.module.twist o ⟶ (C.twist cv).module, ∀ a (q : Cvx a), Function.Surjective (f.app a).hom ∧
    ∀ v, (C.twist cv).val q ((f.app a).hom v) = C.val (q.add cv) v := by
  let f a : C.Row (a + o) →ₗ[Kᵐᵒᵖ] (C.twist cv).Row a := ⟨⟨fun v => ⟨fun b s p m => v.1 (b + o) s (Cvx.add p cv) (Summit.Model.Over.mem_shift m o), fun _ _ _ _ _ _ => v.2.1 ..,
    fun _ _ _ _ _ _ _ k => v.2.2 _ _ _ _ _ _ _ (Summit.Model.Over.mem_shift k o)⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine ⟨GrMod.homMk (ModuleCat.ofHom <| f ·) fun a b x m => ?_, fun a q => ⟨fun w => ?_, fun _ => rfl⟩⟩
  · change C.module.act (a + o) (b + o) x ≫ _ = _
    rw [C.act_eq (by rwa [add_sub_add_right_eq_sub]), (C.twist cv).act_eq m]; rfl
  exact ((C.range_val (q.add cv)).ge (((C.twist cv).range_val q).le ⟨w, rfl⟩)).imp fun _ e => (C.twist cv).val_injective q e

theorem exists_twice (M : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)) (eq : u + e = o) : ∃ f : (M.twist e).twist u ⟶ M.twist o, ∀ a, Function.Surjective (f.app a).hom ∧
    ∀ (p : ∀ b, M.obj b → Prop) v, p (a + o) ((f.app a).hom v) ↔ p (a + u + e) v := by
  have same a : a + u + e = a + o := by rw [add_assoc, eq]
  have comm {a b c k} (p : a = c) (q : b = k) x : M.act a b x ≫ eqToHom (congrArg M.obj q) = eqToHom (congrArg M.obj p) ≫ M.act c k x := by subst p q; rfl
  have key {a b} (q : a = b) : Function.Surjective (eqToHom (congrArg M.obj q)).hom ∧ ∀ (p : ∀ b, M.obj b → Prop) v, p b ((eqToHom (congrArg M.obj q)).hom v) ↔ p a v := by
    subst q; exact ⟨Function.surjective_id, fun _ _ => .rfl⟩
  exact ⟨⟨fun a => eqToHom (congrArg M.obj (same a)), fun a b => comm (same a) (same b)⟩, (key <| same ·)⟩

theorem twin_cones (p : Grand.Limit.IsConvex e.1) (q : Grand.Limit.IsConvex o.1) (cv : Cvx u) (eq : u + e = o) {ι : Type} (Z : ι → ∀ b : Deg H, Cvx b → Submodule Kᵐᵒᵖ (Fin (r b) → K))
    {X : ι → Generic.Part (C.twist p).module} {Y : ι → Generic.Part (C.twist q).module} (x : ∀ i a (c : Cvx a) v, v ∈ (X i).row a ↔ (C.twist p).val c v ∈ Z i _ (c.add p))
    (y : ∀ i a (c : Cvx a) v, v ∈ (Y i).row a ↔ (C.twist q).val c v ∈ Z i _ (c.add q)) (i j) : Twin u (X i) (X j) (Y i) (Y j) := by
  obtain ⟨⟨f, k⟩, ⟨g, l⟩, t, m⟩ := And.intro (exists_restrict C p) (And.intro (exists_restrict C q) (exists_twice C.module eq))
  refine twin_of ((GrMod.twistF _ _ u).map f) (t ≫ g) fun a c => ⟨(k _ (c.add cv)).1, (l a c).1.comp (m a).1, fun v => ?_⟩
  suffices ∀ i, (f.app (a + u)).hom v ∈ (X i).row _ ↔ (g.app a).hom ((t.app a).hom v) ∈ (Y i).row a from ⟨this i, this j⟩
  intro i
  rw [x i _ (c.add cv), y i a c, (k _ _).2, (l _ _).2]
  have := (m a).2 (fun b v => ∀ c : Cvx b, C.val c v ∈ Z i b c) v
  exact ⟨fun k => this.2 (fun _ => k) _, fun k => this.1 (fun _ => k) _⟩

end FormsAsCovers.Summit.Prime.StrongRankDescent

namespace FormsAsCovers.Summit.Prime.Inner.Folding.Term

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Finset Maass Summit.Prime.Strong

variable {B : Ground} {P ν : Type} [Limit.Divisors P] {d N W : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} [Fintype ν] [DecidableEq ν]
  {𝔸 : ν → Window 𝕐 H d} {R Q : Inner 𝕐 H A} {h : B.SplitsAt tripleUltrafilter} {g : ν → Deg H} {F : Q.Folding fun l : Finset (Fin (d + 1)) × ν => g l.2 + #l.1 • (𝔸 l.2).h} {p : Q.Poles h}
  {f : 𝕐.C →ₒ B.E} {Θ : Ray 𝕐 H N} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {c : B.Cell tripleUltrafilter}

set_option maxHeartbeats 800000 in
theorem twin (S : F.Term p R f Θ W) (O : CellChoice f c) (Y X : c.Sub) (m s t : ℕ) :
    StrongRankDescent.Twin (t • Θ.𝔹.h) ((S.termFromRow s).sub O Y m) ((S.termFromRow s).sub O X m) ((S.termFromRow (s + t)).sub O Y m) ((S.termFromRow (s + t)).sub O X m) := by
  have key (s) (X : c.Sub) (a : Deg H) (q : Robustness.Covers.Cvx a) v := SetLike.ext_iff.1 ((((S.termFromRow s).onto O m).row_pull (X := (S.termFromRow s).lower O X m) q).trans
    (congrArg _ ((S.termFromRow s).rowOf_lower O X m q))) v
  exact StrongRankDescent.twin_cones ((R.cone h c m).map (O.φ m)) (S.termFromRow s).cv (S.termFromRow (s + t)).cv (nef Θ t) (by module)
    (fun (X : c.Sub) b q => (Robustness.Values.grow (O.φ m) (Rk.closure (Weak.Cone.rowOf (F.parts p X m) q))).comap (Mx.lin (look m R O (S.π.app b))))
    (X := ((S.termFromRow s).sub O · m)) (Y := ((S.termFromRow (s + t)).sub O · m)) (key s) (key (s + t)) Y X

end FormsAsCovers.Summit.Prime.Inner.Folding.Term
