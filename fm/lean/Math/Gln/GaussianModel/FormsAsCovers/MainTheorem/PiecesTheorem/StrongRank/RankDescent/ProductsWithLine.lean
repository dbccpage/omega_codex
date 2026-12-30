import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.WideProduct
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.RankFromLine

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.StrongRankDescent

open CategoryTheory QuaternionForms RamanujanBound Ram Robustness Robustness.Link Robustness.Link.Wide Matrix
open GaussianFoundations.Laurent (OpField)
open Products.Rough (Finite' HasLengths)
open Robustness.Values (fwd mem_fwd push regroupRingHom)
open Robustness.Covers (Cvx)
open Weak (Rows ample)
open Grand.Limit (Divisors)
open Diagonal.PartialClassEmbedding (groundMap ground_mem)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {𝕋 : Summit.Near.EvenSiteBaseChange Y} {H : (convex P).Convex} {n : Deg H → ℕ} {u : Deg H} (g : ample H u) {η : ℝ}

open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Summit.Model in
theorem exists_onto {L : Type} [OpField L] (W : Rows L (ample H) n Y.wideSec) {φ : L →+* L} (onto : Function.Surjective φ) : letI V := (Cone.of Y.wide (W.map φ) g).module
    ∃ β : ∀ a, (Fin (n (a + u)) → L) →ₛₗ[φ.op] V.obj a, ∀ ⦃a : Deg H⦄, Cvx a → (∀ y, y ∈ β a '' Mx.img (W.act (a + u) (a + u) 1)) ∧
      (∀ ⦃b : Deg H⦄ ⦃s⦄, Cvx b → s ∈ Y.wideSec ↑(b - a) → ∀ y, β b (W.act (a + u) (b + u) s *ᵥ y) = wideOn V a b s (β a y)) ∧ ∀ y, W.act (a + u) (a + u) 1 *ᵥ y = y → β a y = 0 → y = 0 := by
  let R := Cone.of Y.wide (W.map φ) g
  have each a : ∃ β : (Fin (n (a + u)) → L) →ₗ[Lᵐᵒᵖ] R.Row a, ∀ (c : Cvx a) y, R.val c (β y) = R.act a a 1 *ᵥ y := by
    by_cases c : Cvx a; swap; exact ⟨0, (c · |>.elim)⟩
    exact ⟨(LinearEquiv.ofInjective _ (R.val_injective c)).symm ∘ₗ (Mx.lin (R.act a a 1)).codRestrict _ fun y => (R.range_val c).ge ⟨y, rfl⟩, fun _ _ => LinearEquiv.ofInjective_symm_apply (h := R.val_injective c) ..⟩
  choose β val using each
  have eq {a} (c : Cvx a) y : R.val c (β a (push φ y)) = push φ (W.act (a + u) (a + u) 1 *ᵥ y) := (val a c _).trans (Values.push_mulVec φ _ y).symm
  refine ⟨fun a => (β a).comp (push φ), fun a c => ⟨fun y => ?_, fun b s k m y => R.val_injective k ?_, fun y e z => funext fun j => (AddMonoidHomClass.isometry_of_norm φ (norm_hom φ)).injective ?_⟩⟩
  · obtain ⟨x, e⟩ := (R.range_val c).le ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := onto.comp_left x
    exact ⟨_, ⟨x, rfl⟩, R.val_injective c ((eq c _).trans (.trans (congrArg _ (by simp [W.mul_one (W.one _)])) ((Values.push_mulVec φ _ x).trans e)))⟩
  swap; exact e ▸ (congrFun ((eq c y).symm.trans ((congrArg (R.val c) z).trans (map_zero _))) j).trans φ.map_zero.symm
  rw [wideOn, Cone.mul_eq _ m]
  exact (eq k _).trans (.symm ((R.val_step c k m _).trans ((congrArg _ (eq c y)).trans ((Values.push_mulVec φ ..).symm.trans
    (by rw [mulVec_mulVec, mulVec_mulVec, W.mul_one (mem_shift (F := Y.wide) m u), W.one_mul (mem_shift (F := Y.wide) m u)])))))

namespace Tied

variable [Fact (X.IsBig H)] {F : 𝕋.base.flat.Mod H} [fin : HasLengths F] {W : Rows 𝕋.base.flat.C (ample H) n Y.wideSec} (Ω : Tied F W)

omit fin in
theorem le (a) : fwd (Ω.row a) ⊤ ≤ Mx.img (W.act a a 1) := fun y m => ⟨y, Ω.one (mem_fwd.1 m).choose_spec.2⟩

set_option maxHeartbeats 800000 in
theorem joins {S : Set (Deg H)} (tight : ∀ a ∈ S, Cvx a ∧ Tight (Ω.row (a + u)) (Mx.img (W.act (a + u) _ 1)) η) :
    Joins ((groundMap 𝕋.base.flat H).res (F.twist u)) (byTerms (Cone.of Y.wide (W.map (.id _)) g).module) S (4 * η) := by
  have up {a} (c : Cvx a) : ample H (a + u) := add_comm u a ▸ (ample H).add g c
  obtain ⟨β, spec⟩ := exists_onto g W (φ := .id _) Function.surjective_id
  refine joins_of_image (φ := .id _) Function.surjective_id (Δ := {a | Cvx a}) (fun a => Ω.row (a + u)) (fun _ => ⟨.id _, fun _ _ => rfl⟩) β (fun a p b q s m v i => ?_) fun a m =>
    ⟨⟨(tight a m).1, fin _, ⟨Rk_ne_top (Cone.isLat (Cone.of Y.wide (W.map (.id _)) g) (tight a m).1).fg_top _⟩⟩, fun v i => ⟨v, i, ⟨rfl, rfl⟩, id, ?_⟩, _, (tight a m).2, Ω.le _,
      Function.surjective_id, (spec (tight a m).1).1⟩
  · refine ⟨_, Ω.mem (up p) (up q) (twins_spread_ev_termwise (ground_mem Y (mem_shift m u))) i, ?_, ?_⟩
    · rw [(groundMap _ H).res_act _ m, ← Summit.Model.Over.mul, Summit.Model.Over.Sheaf.mul_twist]
      refine congrArg (Summit.Model.Over.mul F (a + u) (b + u) · v.1) (funext fun n => ?_)
      obtain ⟨x, e⟩ := GaussianFoundations.Laurent.UltraPower.mk_surjective _ (s n)
      change GaussianFoundations.Laurent.UltraPower.map _ _ (GaussianFoundations.Laurent.UltraPower.map _ _ (s n)) = GaussianFoundations.Laurent.UltraPower.map _ _ (s n)
      simp only [← e, GaussianFoundations.Laurent.UltraPower.map_mk]; exact congrArg _ (funext fun _ => Compare.extend_eq _)
    rw [byTerms_act _ m, Weak.termwise, RingHom.comp_apply, fn_spread, Diagonal.PartialClassEmbedding.fn_ground, twice_ground _ fun _ => rfl, ← Diagonal.PartialClassEmbedding.fn_ground]
    exact (spec p).2.1 q (Weak.ev_mem_wide (Summit.Model.Over.fn_mem_wideSec (ground_mem Y.flat m))) _
  exact (spec (tight a m).1).2.2 _ (Ω.one i)

set_option maxHeartbeats 1600000 in
theorem joins_long {H'} {T : PolarisedCircleProduct 𝕋.base.flat H H'} (w : Wheel T.toShiftRepresentation) (t : ∀ a, tame (F.twist u) a = ⊤) {S : Set (Deg H')}
    (tight : ∀ a ∈ S, Cvx a ∧ Tight (Ω.row (T.mid a + u)) (Mx.img (W.act (T.mid a + u) _ 1)) η) :
    Joins ((lined T).obj (F.twist u)) (w.long (Cone.of Y.wide (W.map regroupRingHom) g).module) S (4 * η) := by
  have cv {a} (c : Cvx a) : Cvx (T.mid a) := Summit.Line.isConvex_middle c
  have up {a} (c : Cvx a) : ample H (T.mid a + u) := add_comm u _ ▸ (ample H).add g (cv c)
  have onto : Function.Surjective (regroupRingHom (K := 𝕋.base.flat.C)) := MulAction.surjective _
  suffices ∀ (V : GrMod (Y.wide.deg H) (ModuleCat.{0} 𝕋.base.flat.Cᵐᵒᵖ)) (β : ∀ a, (Fin (n (a + u)) → 𝕋.base.flat.C) →ₛₗ[(regroupRingHom (K := 𝕋.base.flat.C)).op] V.obj a),
      (∀ ⦃a : Deg H⦄, Cvx a → (∀ y, y ∈ β a '' Mx.img (W.act (a + u) (a + u) 1)) ∧ (∀ ⦃b : Deg H⦄ ⦃s⦄, Cvx b → s ∈ Y.wideSec ↑(b - a) → ∀ y, β b (W.act (a + u) (b + u) s *ᵥ y) = wideOn V a b s (β a y)) ∧
        ∀ y, W.act (a + u) (a + u) 1 *ᵥ y = y → β a y = 0 → y = 0) → (∀ {a}, Cvx a → IsLat 𝕋.base.flat.C (V.obj (T.mid a))) → Joins ((lined T).obj (F.twist u)) (w.long V) S (4 * η) from
    (exists_onto g W onto).elim fun β k => this _ β k fun c => Cone.isLat (Cone.of Y.wide (W.map regroupRingHom) g) (cv c)
  intro V β spec lat
  have mul {a b c : Deg H} {s s'} m k v := Summit.Model.Over.mul_mul (M := F.twist u) (a := a) (b := b) (c := c) (s := s) (t := s') m k v
  have keep {a b s x v} (p : Cvx a) (q : Cvx b) (k : ActsAsWideSection (T.mid a + u) (T.mid b + u) 𝕋 s x) (i : v ∈ Ω.row (T.mid a + u)) :
      (Summit.Model.Over.mul (F.twist u) (T.mid a) (T.mid b) s v.1, W.act _ _ x *ᵥ v.2) ∈ Ω.row (T.mid b + u) := by
    rw [Summit.Model.Over.Sheaf.mul_twist]; exact Ω.mem (up p) (up q) k i
  obtain ⟨α, val⟩ : ∃ α : ∀ a, F.obj (T.mid a + u) →ₛₗ[regroupRingHom.op] ((lined T).obj (F.twist u)).obj a,
      ∀ a v, T.incl (F.twist u) a (α a v) = Summit.Model.Over.mul (F.twist u) (T.mid a) (T.mid a) (𝕋.base.flat.const (T.share a)) v :=
    ⟨fun a => ⟨⟨fun v => ⟨_, (T.row (F.twist u) a).range_subtype.le ((T.range_incl (t _)).ge ⟨v, rfl⟩)⟩, fun _ _ => Subtype.ext (map_add ..)⟩,
      fun c v => Subtype.ext ((LinearMap.map_smul ..).trans (congrArg (MulOpposite.op · • _) (inv_smul_smul _ c.unop).symm))⟩, fun _ _ => rfl⟩
  have fix a (v : ((lined T).obj (F.twist u)).obj a) : α a (T.incl (F.twist u) a v) = v := T.incl_injective ((val ..).trans ((T.mem_row (t _)).1 v.2))
  let γ a := (wideOn V (T.mid a) (T.mid a) (w.proj a)).rangeRestrict.comp (β (T.mid a))
  have cut {a v} (p : Cvx a) (i : v ∈ Ω.row (T.mid a + u)) : ∃ y, (T.incl (F.twist u) a (α a v.1), y) ∈ Ω.row (T.mid a + u) ∧ β _ y = γ a v.2 :=
    ⟨_, (val ..).symm ▸ keep p p (w.share _ _) i, (spec (cv p)).2.1 (cv p) (w.proj_mem _) _⟩
  have back {a y} {v : w.row V a} (e : β _ y = v) : γ a y = v := Subtype.ext ((congrArg _ e).trans (w.fix V v))
  refine joins_of_image (M := (lined T).obj (F.twist u)) (V := w.long V) onto (Δ := {a | Cvx a}) (fun a => Ω.row (T.mid a + u)) α γ (fun a p b q s m v i => ?_) fun a m => ?_
  · obtain ⟨y, i, e⟩ := cut p i
    obtain ⟨x, twins, fn⟩ := w.twin (a := T.mid a + u) (b := T.mid b + u) m (by rw [add_sub_add_right_eq_sub]; rfl)
    refine ⟨_, keep p q twins i, ?_, ?_⟩
    · exact (congrArg (α b) (T.incl_mul (ground_mem _ m) (add_sub_add_right_eq_sub _ _ u ▸ twins.1) fn _).symm).trans
        ((fix b _).trans congr($(((groundMap 𝕋.base.flat.line H').res_act (T.times (F.twist u)) m).symm) (α a v.1)))
    rw [w.long_act V m]; exact back (((spec (cv p)).2.1 (cv q) (w.mem m) y).trans (congrArg _ e))
  have p := (tight a m).1
  have := lat p
  refine ⟨⟨p, @hasLengths_lined _ _ _ _ _ _ _ T (F.twist u) (fun _ => fin _) a, ⟨Rk_ne_top (isLat_range (wideOn V (T.mid a) (T.mid a) (w.proj a))).fg_top _⟩⟩, fun v i => ?_, _, (tight a m).2, Ω.le _,
    fun v => ⟨_, fix a v⟩, fun v => ((spec (cv p)).1 v.1).imp fun _ => .imp_right back⟩
  obtain ⟨y, i, e⟩ := cut p i
  exact ⟨_, i, ⟨fix .., back e⟩, fun z => (congrArg _ z).trans (T.incl (F.twist u) a).map_zero, fun z => (spec (cv p)).2.2 _ (Ω.one i) (e.trans (congrArg Subtype.val z))⟩

end Tied

end FormsAsCovers.Summit.Prime.StrongRankDescent
