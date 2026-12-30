import Gln.GaussianModel.Ramanujan.Cycles.Pushforward.DivisorRestriction
import Gln.GaussianModel.Ramanujan.Cycles.Tor.AcyclicResolutionKey
import Gln.GaussianModel.Ramanujan.Cycles.Devissage
import Gln.GaussianModel.Ramanujan.Variety.Dimension.FlatMaps

noncomputable section
namespace RamanujanBound.Lift.Special
open Variety Function CategoryTheory Variety.Tor RightExact
variable {k : Type} [Field k] {X Y W : Variety k} {g : Map W Y} {t : Y.A} {V : Y.Mod} {S : Set Y.Point} {M : Type*} [AddCommGroup M] {l : W.Mod → M}

def pullCyclic (f : Map Y X) {J : Ideal X.A} {I : Ideal Y.A} [X.Homog J] [Y.Homog I] (e : J.map f.ring = I) : f.pull (X.O.quot J) ≅ Y.O.quot I :=
  have one (a) : f.ring a • f.toPull (X.A ⧸ J) (J.mkQ 1) = f.toPull _ (J.mkQ a) := by rw [← map_smulₛₗ, ← map_smul, smul_eq_mul, mul_one]
  f.pullIsoOf (X.O.quot J) (Y.O.quot I) (J.mapQ I f.ring.toSemilinearMap fun _ m => e.le (Ideal.mem_map_of_mem f.ring m))
    (by rintro _ _ ⟨m, hm, rfl⟩; exact ⟨_, f.map_mem hm, rfl⟩)
    (fun U h => I.mkQ_surjective.forall.2 fun b => by
      have : I.mkQ (b * f.ring 1) ∈ U := U.smul_mem b (h (J.mkQ 1))
      rwa [map_one, mul_one] at this)
    ⟨I.liftQ (.toSpanSingleton Y.A _ (f.toPull (X.A ⧸ J) (J.mkQ 1))) (e.ge.trans <| Ideal.map_le_iff_le_comap.2 fun a m =>
      (one a).trans ((congrArg _ ((Submodule.Quotient.mk_eq_zero J).2 m)).trans (map_zero _))), J.mkQ_surjective.forall.2 one⟩

structure IsFibre (g : Map W Y) (t : Y.A) : Prop extends g.Onto where
  mem : t ∈ Y.deg 0
  ker : RingHom.ker g.ring = .span {t}
  regular : Y.InjOn .univ (LinearMap.lsmul Y.A Y.A t)

namespace IsFibre
variable (h : IsFibre g t)
include h

theorem toPull_eq_zero {m : V} : g.toPull V m = 0 ↔ ∃ n, t • n = m := by
  have := h.toOnto
  refine ⟨fun e => ?_, ?_⟩
  · simpa [h.ker, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] using Map.Onto.mem_of_toPull g e
  · rintro ⟨n, rfl⟩
    rw [map_smulₛₗ, show g.ring t = 0 from h.ker.ge (Ideal.mem_span_singleton_self t), zero_smul]

theorem isDivisor : ((Covering.trivial Y Unit ⊥ : Y.Covering Unit).hom g).IsDivisor ⟨0, t, h.mem⟩ :=
  have := h.toOnto
  .of_ker h.ker (h.regular.mono (Set.subset_univ _))

variable [IsNoetherianRing Y.A]

theorem injOn_sub {F : Y.Mod} (fl : Module.Flat Y.A F) (u : V ⟶ F) (i : Injective u.hom) : Y.InjOn .univ (LinearMap.lsmul Y.A V t) := by
  refine injOn_iff.2 fun x _ v (m : t • v = 0) => ?_
  obtain ⟨s, n, d⟩ := h.isDivisor.exists_form (bot_le (a := x.ideal))
  obtain ⟨_, b, w, e, r⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (f := fun _ : Unit => t) (x := fun _ => u v) (by simpa using congr(u $m))
  refine ⟨_, n, i ?_⟩
  rw [map_smul, map_zero, show u v = _ from e (), Finset.smul_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [smul_smul, d.regular (by simpa using r j), zero_smul]

theorem acyclic (r : Y.InjOn .univ (LinearMap.lsmul Y.A V t)) : g.Acyclic .univ V :=
  acyclic_of_class (fun V => Y.InjOn .univ (LinearMap.lsmul Y.A V t)) (fun u _ e fl r => ⟨h.injOn_sub fl u e.inj,
    (h.isDivisor.injOn_pull e.inj e.exact (r.mono (Set.subset_univ _))).mono fun _ _ => Ideal.map_bot.trans_le bot_le⟩) r

theorem null_tor : ∀ i ≥ 2, W.Null (g.tor V i)
  | i + 2, _ => (h.acyclic (h.injOn_sub (inferInstanceAs (Module.Flat Y.A (TensorProduct k Y.A V))) _ (short_cover V).inj)).null i

variable [IsNoetherianRing W.A]

theorem finOn (o : V.IsCoherentSupportedIn S) : FinOn (g.pt ⁻¹' S) (g.tor V) :=
  ⟨g.on_tor o, Filter.eventually_atTop.2 ⟨2, h.null_tor⟩⟩

variable (hl : IsAdditive (g.pt ⁻¹' S) l)
include hl

theorem isAdditive : IsAdditive S fun V => altSum l (g.tor V) :=
  ⟨fun n => altSum_eq_zero fun i => hl.null (null_of_null n i), fun u v o i e s =>
    altSum_tor_add ⟨i, e, s⟩ hl (h.finOn (o.of_injective u i)) (h.finOn (o.of_surjective v s))⟩

theorem altSum_of_regular (r : Injective (LinearMap.lsmul Y.A V t)) : altSum l (g.tor V) = l (g.pull V) :=
  altSum_eq_first fun i => hl.null ((h.acyclic (.of_injective r)).null i)

theorem pull_eq_ker {R F : Y.Mod} {u : R ⟶ F} {v : F ⟶ V} (s : Short u v) (fl : Module.Flat Y.A F) (o : V.IsCoherentSupportedIn S) (z : ∀ m : V, t • m = 0) :
    l (g.pull V) = l (Mod.ker (g.pullMap u)) := by
  have := h.toOnto
  have all (N : Y.Mod) := Map.Onto.toPull_surjective N g
  obtain ⟨w, hw⟩ : ∃ w : F ⟶ R, ∀ m, u (w m) = t • m := Tor.exists_lift (Mod.ofHom F F (LinearMap.lsmul Y.A F t) fun _ _ m => F.smul_mem' h.mem m)
    s.inj fun m => (s.exact _).1 ((v.hom.map_smul t m).trans (z _))
  have mem : ∀ m, g.pullMap w m ∈ (g.pullMap u).hom.ker := (all F).forall.2 fun m => (h.toPull_eq_zero (m := u (w m))).2 ⟨m, (hw m).symm⟩
  refine Gysin.eq_of_quotients hl (g.on_tor o 0) (on_ker (T := g.rightExact) s (g.on_tor o 1)) (g.pullMap v) (Mod.lift (g.pullMap w) _ mem)
    (.of_surjective (g.pullLin_surjective s.surj)) (.of_surjective ?_) (fun x _ => (all F).forall.2 fun m e => ?_)
    fun x _ => (all F).forall.2 fun m e => ?_
  · rintro ⟨r, e⟩
    obtain ⟨r, rfl⟩ := all R r
    obtain ⟨m, e⟩ := (h.toPull_eq_zero (m := u r)).1 e
    exact ⟨g.toPull F m, Subtype.ext (congrArg (g.toPull R) (s.inj ((hw m).trans e)))⟩
  · obtain ⟨n, e⟩ := (h.toPull_eq_zero (m := v m)).1 e
    obtain ⟨r, rfl⟩ := (s.exact m).1 (e.symm.trans (z n))
    exact ⟨1, x.ideal.one_notMem, (one_smul ..).trans <| Subtype.ext <|
      (h.toPull_eq_zero (m := w (u r))).2 ⟨r, s.inj ((u.hom.map_smul t r).trans (hw _).symm)⟩⟩
  · obtain ⟨r, e⟩ := (h.toPull_eq_zero (m := w m)).1 (congrArg Subtype.val e)
    obtain ⟨a, n, e⟩ := Variety.injOn_iff.1 (h.injOn_sub fl (𝟙 F) injective_id) (g.pt x) trivial (m - u r)
      (by rw [LinearMap.lsmul_apply, smul_sub, ← map_smul, e, hw, sub_self])
    refine ⟨g.ring a, fun m => n ((Map.Onto.mem_pt ..).2 m), ?_⟩
    have : a • v m = 0 := by simpa [s.exact.apply_apply_eq_zero] using congr(v $e)
    exact ((g.toPull V).map_smulₛₗ a (v m)).symm.trans ((congrArg _ this).trans (map_zero _))

theorem altSum_of_torsion (o : V.IsCoherentSupportedIn S) (z : ∀ y ∈ Y.supp V, t ∈ y.ideal) : altSum l (g.tor V) = 0 := by
  refine (h.isAdditive hl).mem o ⊥ fun y m d => ?_
  have key {N : Y.Mod} (o : N.IsCoherentSupportedIn S) (z : ∀ m : N, t • m = 0) : altSum l (g.tor N) = 0 := by
    have e : l (g.tor N 0) = l (g.tor N 1) := h.pull_eq_ker hl (short_cover N) (inferInstanceAs (Module.Flat Y.A (TensorProduct k Y.A N))) o z
    rw [altSum_eq_sum (H := g.tor N) fun i le => hl.null (h.null_tor i le), Finset.sum_range_succ,
      Finset.sum_range_one, e]
    simp
  exact key ((y.over.on.mono fun _ le => o.supp (mem_supp_of_le m le)).twist d) (y.over.kills t (z y m))

omit hl in
theorem limit_class [IsNoetherianRing X.A] {f : Map Y X} {c : Map W X} (e : f.comp g = c) (flat : f.FlatOn {y | t ∉ y.ideal}) {J J' : Ideal X.A}
    [X.Homog J] [X.Homog J'] {n : ℕ} (d : X.ProjDimLE (X.zeros J) (X.O.quot J) n) {I : Ideal Y.A} [Y.Homog I]
    (sat : ∀ r, r ∈ I ↔ ∃ i, t ^ i * r ∈ J.map f.ring) (limit : J'.map c.ring = I.map g.ring) (hl : IsAdditive (c.pt ⁻¹' X.zeros J) l) :
    l (c.pull (X.O.quot J')) = altSum l (c.tor (X.O.quot J)) := by
  subst e
  replace hl : IsAdditive (g.pt ⁻¹' (f.pt ⁻¹' X.zeros J)) l := hl.mono fun x m => (congrArg (· ∈ X.zeros J) (Map.pt_comp ..)).mpr m
  have b := f.finOn_tor (V := X.O.quot J) (.of_finite supp_quot_ring.le) d
  have o : (Y.O.quot (J.map f.ring)).IsCoherentSupportedIn _ := (Mod.Like.of_iso (pullCyclic f rfl)).on (b.each 0)
  have le : J.map f.ring ≤ I := fun r m => (sat r).2 ⟨0, by simpa⟩
  let v : Y.O.quot (J.map f.ring) ⟶ Y.O.quot I := Mod.quotMap (𝟙 Y.O) _ _ le
  have s := short_ker (v := v) (Submodule.factor_surjective le)
  have first : altSum l (g.tor (f.tor (X.O.quot J) 0)) = _ := (Mod.Like.of_iso (pullCyclic f (J := J) rfl)).apply_eq (h.isAdditive hl) (b.each 0)
  have next : altSum l (g.tor _) = altSum l (g.tor _) + altSum l (g.tor _) := (h.isAdditive hl).ext o s.isExt
  rw [f.altSum_tor_comp g b.null (fun n => h.finOn (b.each n)) hl, altSum_eq_first fun i => h.altSum_of_torsion hl (b.each _) fun y m =>
    not_not.1 (Set.disjoint_right.1 (acyclic_of_injOn (T := f.rightExact) flat _ i) m), first, next, h.altSum_of_torsion hl (o.sub _), zero_add,
    h.altSum_of_regular hl]
  · exact ((Mod.Like.of_iso (pullCyclic g (J := I) rfl ≪≫ (pullCyclic _ limit).symm)).apply_eq hl (g.on_tor (o.right s.isExt) 0)).symm
  · refine (injective_iff_map_eq_zero _).2 (I.mkQ_surjective.forall.2 fun r z => ?_)
    obtain ⟨i, m⟩ := (sat (t * r)).1 ((Submodule.Quotient.mk_eq_zero I).1 z)
    exact (Submodule.Quotient.mk_eq_zero I).2 ((sat r).2 ⟨i + 1, by rwa [pow_succ, mul_assoc]⟩)
  · refine fun y m => by_contra fun n => notMem_supp_sub.2 ((Submodule.mkQ_surjective _).forall.2 fun r z => ?_) m
    obtain ⟨i, m⟩ := (sat r).1 ((Submodule.Quotient.mk_eq_zero I).1 z)
    exact ⟨t ^ i, y.ideal.primeCompl.pow_mem n i, (Submodule.Quotient.mk_eq_zero _).2 m⟩

end IsFibre
end RamanujanBound.Lift.Special
