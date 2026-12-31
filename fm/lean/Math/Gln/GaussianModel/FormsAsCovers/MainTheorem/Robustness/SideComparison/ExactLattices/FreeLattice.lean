import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ExactLattices.Lattices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.SiteRenumbering
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.FineSheaves.FreeThickening
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.SubquotientRank

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost)
open scoped ENNReal
open GaussianFoundations.TestsBoundedBy (spare)
open Diagonal (flatGroundFieldEmbedding)

section
variable {G B 𝒮 R V : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike 𝒮 B] [AddSubgroupClass 𝒮 B] {𝒜 : G → 𝒮} [GradedRing 𝒜] [Ring R] [AddCommGroup V] [Module R V]
  {φ : B →+* Module.End R V} (A : Sub 𝒜 φ)

abbrev _root_.FormsAsCovers.Summit.Robustness.Sub.itself : GrMod 𝒜 (ModuleCat.{0} R) := .mk' (fun a => .of _ (A.row a)) (fun _ _ x m => ModuleCat.ofHom ((φ x).restrict (A.stable m)))
  (fun _ _ _ _ _ _ => by ext; simp [LinearMap.restrict_apply]) (fun _ _ => by ext; simp [LinearMap.restrict_apply]) fun _ _ _ _ _ _ _ _ => by ext; simp [LinearMap.restrict_apply]

theorem _root_.FormsAsCovers.Summit.Robustness.Sub.val_act {a b x} (m : x ∈ 𝒜 (b - a)) (v : A.row a) : (A.itself.act a b x v).1 = φ x v := by
  unfold Sub.itself; rw [GrMod.mk'_act m]; rfl

def _root_.FormsAsCovers.Summit.Robustness.Sub.toMod (C) : A.itself ⟶ A.mod C := GrMod.homMk (fun a => ModuleCat.ofHom (Sub.cls a)) fun _ _ _ m => by
  unfold Sub.mod Sub.itself; rw [GrMod.mk'_act m, GrMod.mk'_act m]; rfl
end

variable {P V : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} [AddCommGroup V] (J : Site ↪ Site) (γ : 𝔖)

section
variable {Y : X.Over} [Module Y.Cᵐᵒᵖ V] (ρ : Y.Fn →+* Module.End Y.Cᵐᵒᵖ V)

def reading : X.self.Fn →+* Module.End Y.Cᵐᵒᵖ (Sited γ V) := (siteEnd γ).comp (ρ.comp (pullFn Y J))

variable {ρ} (N : Part H ρ)

theorem reading_fn_eq_siteEnd (s) : reading J γ ρ (X.self.fn s) = siteEnd γ (ρ (Y.fn (pullRing Y J s))) := by rw [fn_pullRing]; rfl

def Part.read : Sub (X.self.all.deg H) ((reading J γ ρ).comp (X.self.fn.comp X.self.all.value)) := ⟨fun a => site γ (N.row a), fun a b x m => by
  change _ ≤ Submodule.comap (reading J γ ρ (X.self.fn _)) _
  rw [reading_fn_eq_siteEnd]; exact N.maps (pull_mem Y J (value_mem m))⟩

variable {N} in
theorem Part.IsClosedPlainImage.spans (h : N.IsClosedPlainImage) (a) : Rk (N.row a) (.span _ {ξ ∈ N.row a | ∀ c, ρ (emb Y.C _ c) ξ = op (ev c) • ξ}) = 0 := by
  obtain ⟨M, e, b, plain, k⟩ := h
  have _ (a) := plain.space a
  let Z : FormsAsCovers.Summit.Products.GradedSubmodules M := ⟨fun a => (N.row (a - b)).comap (e.val a), fun u v x ξ m => by
    obtain ⟨s, i, eq⟩ := exists_of (DirectSum.decompose (Y.all.deg H) x (v - u)).2
    rw [Submodule.mem_comap, Submodule.mem_comap, ← M.act_decompose, ← eq]
    exact Set.mem_of_eq_of_mem (s := N.row _) (e.comm i ξ) (N.maps (by rwa [sub_sub_sub_cancel_right]) m)⟩
  have sub : IsPlain (FormsAsCovers.Summit.Products.GradedSubmodules.mod Z) := ⟨fun a => saturated_bot.isLat_of_fg (Saturated.fg ((k _).1.comap (e.val a))),
    fun a => (plain.isOver a).sub (FormsAsCovers.Summit.Products.GradedSubmodules.incl Z) (Rk.eq_zero (Submodule.ker_subtype _).le)⟩
  obtain ⟨_, u, odd, top⟩ := sub.exists_odd (a + b)
  let f := e.val (a + b) ∘ₗ (Z.1 (a + b)).subtype
  refine Rk.zero_trans ((Rk.self_inf _ _).trans (Rk.le_closure_iff.1 (k a).2)) (Rk.eq_zero (le_trans (b := Submodule.map f ⊤) ?_ ?_))
  · rintro _ ⟨m, v, rfl⟩; exact ⟨⟨v, show _ ∈ N.row _ by rwa [add_sub_cancel_right]⟩, trivial, rfl⟩
  refine (Submodule.map_mono top.ge).trans ((Submodule.map_span_le ..).2 (Set.forall_mem_range.2 fun j => Submodule.subset_span
    ⟨(congrArg N.row (add_sub_cancel_right a b)).le (u j).2, (UltraPower.mk_surjective late).forall.2 fun s => ?_⟩))
  rw [← fn_const]
  exact (e.comm (const_mem_sub s _) _).symm.trans ((congrArg f (odd j s)).trans (f.map_smul ..))
end

def exchangedPairs {K F : Type} [OpField K] [OpField F] [Consts K F] [Module Kᵐᵒᵖ V] (σ : F →+* Module.End Kᵐᵒᵖ V) (g : 𝔖) : AddSubgroup (V × V) where
  carrier := {v | ∀ᶠ L : Finset (F × K) in atTop, ∀ θ, letI Θ := emb K F (moveHom J θ)
    (∀ x ∈ L, Θ * x.1 = g.viaEmbedding J • x.1 * Θ ∧ ev θ * x.2 = spare g • x.2 * ev θ) → σ Θ v.1 = op (ev θ) • v.2}
  zero_mem' := by simp
  add_mem' a b := (a.and b).mono fun _ k θ e => by simp only [Prod.fst_add, Prod.snd_add, map_add, smul_add, k.1 θ e, k.2 θ e]
  neg_mem' a := a.mono fun _ k θ e => by simp only [Prod.fst_neg, Prod.snd_neg, map_neg, smul_neg, k θ e]

structure RenumbersToEven : Prop where
  room : Robustness.Bridge.HasRoom (Set.range J)
  eq {K : Type} [OpField K] (c : K) : γ • ev c = ev (moveHom J c)

variable {J γ} {Y : X.Over} [Module Y.flat.Cᵐᵒᵖ V] {ρ : Y.flat.Fn →+* Module.End Y.flat.Cᵐᵒᵖ V} {N : Part H ρ}

set_option maxHeartbeats 800000 in
theorem Part.IsClosedPlainImage.exists_freeCoverSubspace_of_lattice [NeZero d] (h : N.IsClosedPlainImage) (k : RenumbersToEven J γ) (closed : Saturated (⊥ : Submodule Y.flat.Cᵐᵒᵖ V)) (big : 0 ≤ H.1) :
    ∃ (Γ : Values.Bed H (flatGroundFieldEmbedding Y)) (ι : _), (Γ.G = ⊤ ∧ Γ.R.IsRowMatrixModel (N.read J γ).itself ι ∧ ∀ a v ω, 0 ≤ v.1 ∨ IsConvex v.1 → 0 ≤ ω → Values.Hall Γ.R a v ω) ∧
      ∀ a (c : Y.flat.C) v w, Subtype.val w = ρ (emb _ _ (moveHom J c)) (Subtype.val v) → ι a w = Variety.ev c • ι a v := by
  let σ := (siteEnd γ).comp ρ
  have act {a b : Deg H} {s} (m : s ∈ X.self.all.sec ↑(b - a)) (v) :
      ((N.read J γ).itself.act a b (X.self.all.of (b - a) s) v).1 = σ (moveHom J ((flatGroundFieldEmbedding Y).change.hom (X.self.fn s))) v.1 :=
    ((N.read J γ).val_act (of_mem ..) v).trans (congrArg (fun s => reading J γ ρ (X.self.fn s) v.1) (value_of m))
  have const (c : Y.flat.C) : moveHom J (emb _ Y.flat.Fn c) = emb _ _ (moveHom J c) := (Transport.hom_move ..).symm
  let O (a) : Set ((N.read J γ).itself.obj a) := {v | ∀ c, σ (emb Y.flat.C _ (moveHom J c)) v.1 = op (ev c) • v.1}
  have dense (a) : Rk ⊤ (.span Y.flat.Cᵐᵒᵖ (O a)) = 0 := by
    rw [← Rk.map_eq ((N.read J γ).row a).injective_subtype, Submodule.map_subtype_top]
    refine bot_unique ((Rk.anti_right ((site γ).le_symm_apply.1 (Submodule.span_le.2 ?_))).trans ((Rk_site γ _ _).trans (h.spans a)).le)
    exact fun ξ x => ⟨⟨ξ, x.1⟩, Submodule.subset_span fun c => (x.2 _).trans (congrArg (op · • ξ) (k.eq c).symm), rfl⟩
  refine .imp (fun Γ => .imp fun ι (l : (∀ a, ∀ v ∈ O a, ∀ c : Y.flat.C, op (ev c) • ι a v = ev c • ι a v) ∧ _) => ⟨l.2, fun a c v w e => ?_⟩) <| 
    Far.Halves.exists_hall_of_free_odd_vectors (flatGroundFieldEmbedding Y) big (N.read J γ).itself O
    (fun a _ null v m => Subtype.ext ((closed_sited γ closed).comap ((N.read J γ).row a).subtype (bot_unique ((Rk.anti_right bot_le).trans null.le)) m))
    (fun a => ((Rk.top_bot_subtype _).trans (Rk_site γ _ ⊥)).trans_ne (N.ne_top a ⊥)) dense (fun a c v o => Subtype.ext ?_)
    (fun b g => (exchangedPairs J σ g).comap (((N.read J γ).row b).subtype.prodMap ((N.read J γ).row b).subtype).toAddMonoidHom) (fun b g v m => Subtype.ext ?_)
    (fun {a b s} m v o g c => ?_) fun a b ι I _ _ s c v ξ m unit zero => Subtype.ext ?_
  · obtain ⟨s, eq⟩ := UltraPower.mk_surjective late (moveHom J c)
    let f : Module.End Y.flat.Cᵐᵒᵖ ((N.read J γ).row a) := (σ (emb _ _ (moveHom J c))).restrict (by rw [← eq, ← fn_const]; exact N.maps (const_mem_sub s a))
    obtain rfl : w = f v := Subtype.ext e
    exact sub_eq_zero.1 (eq_zero_of_null (f := ι a ∘ₗ f - Variety.ev c • ι a) (dense a) (Submodule.span_le.2 fun v m => sub_eq_zero.2
      ((congrArg (ι a) (Subtype.ext (m c) : f v = op (ev c) • v)).trans (((ι a).map_smul ..).trans (l.1 a v m c)))) trivial)
  · rw [act (const_mem_sub c _) v, fn_const, (flatGroundFieldEmbedding Y).change.const, const]; exact o _
  · obtain ⟨L, e⟩ := Filter.Eventually.exists m
    obtain ⟨θ, unit, swap⟩ := Far.Halves.Loom.exists_exchange Y.flat.C k.room (g.viaEmbedding_apply J) (g.viaEmbedding_apply_of_notMem J) (fun x : L => x.1.1) (·.1.2)
    exact (unit.map Variety.ev).op.smul_eq_zero.1 ((e θ fun x m => swap ⟨x, m⟩).symm.trans (LinearMap.map_zero _))
  · refine (eventually_ge_atTop {(moveHom J ((flatGroundFieldEmbedding Y).change.hom (X.self.fn s)), c)}).mono fun L l θ swap => ?_
    replace swap := swap _ (l (Finset.mem_singleton_self _))
    simp only [LinearMap.toAddMonoidHom_coe, LinearMap.prodMap_apply, Submodule.subtype_apply, Submodule.coe_smul]
    rw [act m v, act (X.self.hasSwaps.copy g m) v, LinearMap.map_smul, ← Module.End.mul_apply, ← σ.map_mul, swap.1, σ.map_mul, Module.End.mul_apply, o, LinearMap.map_smul,
      smul_smul (op _), smul_smul (op _), ← MulOpposite.op_mul, ← MulOpposite.op_mul, swap.2, Far.Halves.Loom.smul_moveHom (g.viaEmbedding_apply J), ← map_smul (flatGroundFieldEmbedding Y).change.hom,
      show g • X.self.fn s = X.self.fn (g • s) from UltraPower.smul_mk ..]
  replace zero := congrArg ((N.read J γ).row b).subtype zero
  refine ((Module.End.isUnit_iff _).1 ((unit.map (moveHom J)).map σ)).1 (.trans ?_ (zero.trans (LinearMap.map_zero _).symm))
  change σ _ (((N.read J γ).row a).subtype _) = _
  simp only [map_sum, LinearMap.map_smul, Submodule.subtype_apply, act (m _), LinearMap.sum_apply, map_mul, Module.End.mul_apply, const, (v _).2 _, Finset.smul_sum]

end FormsAsCovers.Summit.Robustness.Covers
