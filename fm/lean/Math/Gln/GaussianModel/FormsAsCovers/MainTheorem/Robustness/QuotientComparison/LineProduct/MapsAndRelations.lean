import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Modules.HallConvexRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.LineProduct.GroundFieldShifts

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Link

open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter RamanujanBound Covers Set
open Summit.Model Summit.Model.Over
open Summit.Transport (ground)

theorem homology_near {Λ V W : Type} [Ring Λ] (ℓ : Gauge Λ) [AddCommGroup V] [Module Λ V] [AddCommGroup W] [Module Λ W] {D : V →ₗ[Λ] V} {E : W →ₗ[Λ] W} (f : V →ₗ[Λ] W)
    (comm : ∀ v, f (D v) = E (f v)) : ℓ E.ker E.range ≤ ℓ ⊤ f.range + (ℓ f.ker ⊥ + ℓ D.ker D.range) := by
  refine (ℓ.triangle _ ((f.ker.comap D).map f) _).trans (add_le_add (gauge_le ℓ .id fun w z => ⟨trivial, .imp fun v (e : f v = w) => ⟨(comm v).trans (e ▸ z), e⟩⟩) ?_)
  grw [ℓ.anti_right (Y' := D.range.map f) (Y := E.range) (by rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨_, (comm v).symm⟩), ℓ.map_le, ℓ.triangle _ D.ker]
  exact add_le_add (ℓ.comap_le D _ ⊥) le_rfl

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {H' : (convex (P × ℝ)).Convex} (T : PolarisedCircleProduct Y H H') {a p Z : Deg H'}

theorem PolarisedCircleProduct.fn_coord (t : ℚ) : Y.fn (Y.const (oddConst Y (T.op t))) = T.fn (Y.line.fn (Y.line.coord t)) := by
  have : Y.line.fn (Y.line.coord t) = Y.line.embed ((Line.rational Y.K Y.F ℚ).x t) := congrArg (UltraPower.mk late) <| funext fun n => (Y.line.coord_rat t n).trans <|
    congrArg (UltraPower.diag late) (show ((Line.rational X.k X.F ℚ).lift _ Y.change).hom (Line.Rational.x _ t * emb X.F _ ((X.chart n).x 0)) = _ by simp)
  rw [this, T.fn_embed, T.new]
  exact congrArg (UltraPower.mk late) (funext fun _ => (emb_mk _).trans (congrArg _ (funext fun _ => map_oddEmbedding ..)))

section

variable {M N : Y.Mod H} (u : M ⟶ N)

theorem map_tame {a v} (h : v ∈ tame M a) : u.app a v ∈ tame N a := mem_tame.2 fun b s m z => by rw [← map_mul_apply, mem_tame.1 h b s m z, map_zero]

theorem tame_of_onto {a} (h : tame M a = ⊤) (s : Function.Surjective (u.app a)) : tame N a = ⊤ := eq_top_iff.2 (s.forall.2 fun _ _ => map_tame u (h.ge trivial))

noncomputable def PolarisedCircleProduct.map : T.times M ⟶ T.times N := (GrMod.mapCoefficientsFunctor _ (ModuleCat.restrictScalars _)).map (X := T.long M) (Y := T.long N) <| GrMod.homMk
  (fun a => ModuleCat.ofHom ((u.app (T.mid a)).hom.restrict (p := T.row M a) (q := T.row N a) fun v m => ⟨map_tame u m.1, (map_mul_apply u v).symm.trans (congrArg (u.app _) m.2)⟩))
  fun a b x m => by rw [GrMod.mk'_act m, GrMod.mk'_act m]; exact ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext (map_mul_apply u v.1))

theorem PolarisedCircleProduct.map_onto (t : tame M (T.mid a) = ⊤) (s : Function.Surjective (u.app (T.mid a))) : Function.Surjective ((T.map u).app a) := fun w => by
  obtain ⟨v, e⟩ := s (T.incl N a w)
  obtain ⟨x, k⟩ := (T.range_incl t).ge ⟨v, rfl⟩
  exact ⟨x, Subtype.ext ((congrArg (u.app _) k).trans ((map_mul_apply u v).trans ((congrArg _ e).trans ((T.mem_row (tame_of_onto u t s)).1 w.2))))⟩

end

variable {M : ι → Y.Mod H} {R : ∀ a, Submodule Y.Cᵐᵒᵖ ((total M).obj a)} {𝓑 : Set ℝ} {ε : ℝ}

variable (Y) in
noncomputable def nearIn (S : Set X.F) (D : P → ℝ) : Filter Y.Fn := Y.nearby D ⊓ 𝓟 (ground Y '' S)

theorem Tied.rel {S S'} (h : Tied R (T.mid p) (T.mid Z) (nearIn Y S <| · • (T.mid Z).1) 𝓑 ε (T.mid a)) (sub : ∀ f ∈ S', T.ψ (Y.line.change.hom f) ∈ Y.change.hom '' S)
    (t : ∀ b ∈ 𝓑, letI c := T.mid (a + b • Z); (∀ j, tame (M j) c = ⊤) ∧ ∀ k, ∀ v ∈ R c, Over.mul (total M) c c (Y.const (oddConst Y k)) v ∈ R c) :
    Tied (T.rel R) p Z (nearIn Y.line S' <| · • Z.1) 𝓑 ε a := by
  have lim (e : ℝ) : Tendsto T.fn (nearIn Y.line S' (e • Z.1)) (nearIn Y S (e • (T.mid Z).1)) := (T.tendsto_fn _).inf <| tendsto_principal_principal.2 <|
    forall_mem_image.2 fun f m => (sub f m).imp fun _ => .imp_right fun e => (congrArg Y.embed e).trans (T.fn_embed _).symm
  exact ⟨fun b m j => (T.rift_restrict_relation (t b m).1 ((t b m).2 _) j).trans (h.1 b m j),
    fun b m b' m' l δ z => (h.2 b m b' m' l δ z).imp fun _ => .imp_right fun k => ((lim _).eventually k).mono fun _ => T.obeys_rel⟩

theorem PolarisedCircleProduct.const_rel {c} (h : ∀ v ∈ R (T.mid a), Over.mul (total M) _ _ (Y.const (ev <| c ·)) v ∈ R (T.mid a)) : ∀ v ∈ T.rel R a, Over.mul _ a a (Y.line.const c) v ∈ T.rel R a :=
  fun v m => mem_of_eq_of_mem (s := R (T.mid a)) (T.into_mul (const_mem_sub (Y := Y.line) c a) (const_mem_sub (Y := Y) (ev <| c ·) _)
    (by rw [T.fn_const, ← fn_toEven]; exact congrArg _ (funext fun _ => map_ev ..)) v) (h _ m)

end FormsAsCovers.Summit.Robustness.Link
