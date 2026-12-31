import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.TameQuotients
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.CommutingMapsLimit
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.BlockMatrices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.QuotientSheaf

set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Near.Second

open CategoryTheory QuaternionForms Grand Grand.Limit RamanujanBound Finset Filter Topology Model Model.Over
open Products (Shifted)
open Transport (mapRank)

section

variable {G B S R α : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R] (M : α → GrMod 𝒜 (ModuleCat.{0} R))

abbrev sums : GrMod 𝒜 (ModuleCat.{0} R) where
  obj a := .of R (∀ i, (M i).obj a)
  act a b := .mk' (fun x => ModuleCat.ofHom (.piMap fun i => ((M i).act a b x).hom)) fun _ _ => ModuleCat.hom_ext (LinearMap.ext fun _ => funext fun _ => by simp)
  act_of_ne m h := ModuleCat.hom_ext (LinearMap.ext fun v => funext fun i => congr($((M i).act_of_ne m h) (v i)))
  act_one _ := ModuleCat.hom_ext (LinearMap.ext fun _ => funext fun _ => by simp)
  act_mul c y m h := ModuleCat.hom_ext (LinearMap.ext fun v => funext fun i => congr($((M i).act_mul c y m h) (v i)))

theorem isExactAt_sums {r} {𝔸 : Axes 𝒜 r} {g} (h : ∀ i, IsExactAt 𝔸 (M i) g) : IsExactAt 𝔸 (sums M) g := fun v => by
  have e (v T i) : koszul 𝔸 (sums M) (g + #· • 𝔸.h) v T i = koszul 𝔸 (M i) (g + #· • 𝔸.h) (v · i) T := by rw [block_apply, block_apply, Finset.sum_apply]; rfl
  refine ⟨fun z => ?_, fun ⟨w, k⟩ => k ▸ koszul_koszul w⟩
  choose w k using fun i => (h i (v · i)).1 (funext fun T => (e v T i).symm.trans (congrFun₂ z T i))
  exact ⟨fun T i => w i T, funext₂ fun T i => (e ..).trans (congrFun (k i) T)⟩

end

variable {P α β : Type} [Divisors P] [Fintype α] [Fintype β] {d n₀ m C : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M N Q S : Y.Mod H} {a b c t v h : Deg H}

structure Summand (M S : Y.Mod H) where
  i : M ⟶ S
  p : S ⟶ M
  left (a : Deg H) (v : M.obj a) : p.app a (i.app a v) = v

theorem exists_sum (E : α → Y.Sheaf H) : ∃ (S : Y.Sheaf H) (_ : ∀ i, Summand (E i).M S.M), ∀ a b s, Model.reach S.M a b s = ∑ i, Model.reach (E i).M a b s := by
  classical
  have eq (a b s) : Model.reach (sums (E · |>.M)) a b s = ∑ i, Model.reach (E i).M a b s := by
    simp only [Model.reach]
    rw [← ENNReal.toReal_sum fun i _ => Rk_range_ne_top ((E i).finite _) _, ← Rk.pi, Submodule.pi_univ_bot]
    exact congrArg (Rk.real · ⊥) (SetLike.ext' (Set.range_piMap fun i => Over.mul (E i).M a b s))
  have plain : IsPlain (sums (E · |>.M)) := ⟨fun a => have _ (i : α) := (E i).plain.space a; inferInstanceAs (IsLat _ (∀ _, _)), fun a => by
    choose n ι null even using fun i => (E i).plain.isOver a
    let e := Fintype.equivFin (Σ i, Fin (n i))
    refine ⟨_, .pi fun p => LinearMap.proj (φ := fun _ => Y.C) (e.symm p).2 ∘ₗ ι _ ∘ₗ .proj (φ := fun i => (E i).M.obj a) (e.symm p).1, ?_,
      fun c v => funext fun p => congrFun (even _ c (v _)) _⟩
    rw [LinearMap.ker_eq_bot.2 fun v w k => funext fun i => have := (E i).plain.space a; LinearMap.ker_eq_bot.1 (bot_unique (saturated_bot (null i))) (funext fun j =>
      (e.symm.surjective.forall (p := fun p => ι _ (v p.1) p.2 = ι _ (w p.1) p.2)).2 (congrFun k) ⟨i, j⟩)]
    simp⟩
  have reg : Over.IsRegular (sums (E · |>.M)) := fun g c => by
    simpa only [zero_smul, add_zero] using (good_iff_exact (𝔸 := Y.all.axes H) (g := g)).2 (fun n => isExactAt_sums (E · |>.M) fun i => good_iff_exact.1 ((E i).regular.ray c) n) 0
  refine ⟨⟨_, plain, reg, reg.thick (plain.isOver · |>.finite) fun ε p => ?_⟩, fun i => ⟨⟨fun a => ModuleCat.ofHom (.single _ (fun i => (E i).M.obj a) i), fun a b x => ModuleCat.hom_ext <|
    LinearMap.ext fun v => (funext (Pi.apply_single (fun i => (E i).M.act a b x) (fun _ => map_zero _) i v)).symm⟩,
      ⟨fun _ => ModuleCat.ofHom (.proj i), fun _ _ _ => rfl⟩, fun a v => Pi.single_eq_same (M := fun i => (E i).M.obj a) i v⟩, eq⟩
  obtain ⟨η, p, l⟩ := exists_pos_mul_lt p (Fintype.card α)
  refine (eventually_mem_nhdsWithin.and (eventually_all.2 fun i => (E i).eventually_kernels (a := (convex P).polar H) (v := (convex P).polar H) H.2 H.2 p)).exists.imp
    fun _ => .imp_right fun k s m u => ?_
  grw [← reach_one, eq, eq, ← l, ← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_add_distrib]
  exact sum_le_sum fun i _ => reach_one.trans_le (k i s m u)

namespace Summand

variable (A : Summand M S) (B : Summand N S) (C : Summand Q S)

def lift : (M.obj a →ₗ[Y.Cᵐᵒᵖ] N.obj b) →+ S.obj a →ₗ[Y.Cᵐᵒᵖ] S.obj b := .mk' ((B.i.app b).hom ∘ₗ · ∘ₗ (A.p.app a).hom) fun _ _ => by rw [LinearMap.add_comp, LinearMap.comp_add]

theorem lift_apply (u : M.obj a →ₗ[Y.Cᵐᵒᵖ] N.obj b) (v) : A.lift B u (A.i.app a v) = B.i.app b (u v) := congrArg (B.i.app b <| u ·) (A.left a v)

theorem lift_comp (u : M.obj a →ₗ[Y.Cᵐᵒᵖ] N.obj b) (w : _ →ₗ[Y.Cᵐᵒᵖ] Q.obj c) : B.lift C w ∘ₗ A.lift B u = A.lift C (w ∘ₗ u) := LinearMap.ext fun _ => B.lift_apply C w _

theorem range_lift : (A.lift A (a := a) .id).range = (A.i.app a).hom.range :=
  le_antisymm (fun _ ⟨_, e⟩ => ⟨_, e⟩) fun _ ⟨v, e⟩ => ⟨_, (A.lift_apply A .id v).trans e⟩

@[simps] def shifted {u : ∀ a b, M.obj a →ₗ[Y.Cᵐᵒᵖ] N.obj b} (h : IsTrue t u) : Shifted S t := ⟨fun a b => A.lift B (u a b), fun a b a' b' p q x v =>
  show B.i.app b' (u b b' (A.p.app b _)) = _ by rw [app_act, h p q, app_act]; rfl⟩

theorem mapRank_lift {a : α → Deg H} {b : β → Deg H} (u : ∀ j i, M.obj (a i) ⟶ M.obj (b j)) : (mapRank fun j i => ModuleCat.ofHom (A.lift A (u j i).hom)) = mapRank u :=
  congrArg ENNReal.toReal <| Rk_congr (.piMap fun i => (A.p.app (a i)).hom) (.piMap fun _ => Function.LeftInverse.surjective (A.left _)) fun v => by
    simp only [Submodule.mem_bot, funext_iff, LinearMap.pi_apply, LinearMap.sum_apply]
    exact forall_congr' fun j => .trans (by rw [map_sum]; rfl) (map_eq_zero_iff (A.i.app (b j)).hom (Function.LeftInverse.injective (A.left _)))

end Summand

variable [NeZero d] {E : Y.Sheaf H} {D : Double n₀ E} {ν : PolyFun (Deg H) →ₗ[ℝ] ℝ}

variable (D) in
theorem Double.map_id (p : IsConvex a.1) : D.copy.map a a (𝟙 _) = 𝟙 _ := by
  have e (Y : X.Over) : Transport.fixed Y ((X.chart n₀).x 0) = 1 := funext fun _ => by simp [Transport.fixed]
  simpa only [e, Over.mul, sub_self, Tests.Filtration.of_one, GrMod.act_one] using D.copy.scalar (b := a) (φ := 0) p (by simp)

namespace Double.Lift

variable (L : D.Lift m C h ν)

theorem coker_le (a b s) : coker L.Φ.M a b s ≤ ∑ k : Fin m, coker D.F.M (a + (k.1 + 1) • h) (b + (k.1 + 1) • h) s := by
  have fin : elen ((twists D.F.M fun k : Fin m => (k.1 + 1) • h).obj b) ≠ ⊤ := have := D.F.plain.space; Rk_ne_top (Module.Finite.fg_top (M := ∀ _, _)) _
  simp only [coker, sum_sub_distrib]
  rw [← dim_twists D.F.finite, ← reach_twists D.F.finite, ← Model.coker_eq fin, ← Model.coker_eq (L.Φ.finite _)]
  refine ENNReal.toReal_mono (Rk_row_ne_top fin _ _) ((Rk.map_le (L.π.app b).hom ..).trans' (Rk.mono (fun v _ => (L.onto b v).imp fun _ => .intro trivial) ?_))
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨_, (map_mul_apply L.π v).symm⟩

variable (convex : IsConvex h.1)

include convex

theorem convex_step (p : IsConvex a.1) (k : ℕ) : IsConvex (a + k • h).1 := Divisors.add_mem p ((Summit.convex P).Convex.nsmul_mem convex k)

theorem hom_one (p : IsConvex a.1) : (L.hom (.central E.M 0 1)).app a a = .id := LinearMap.ext <| (L.onto a).forall.2 fun v =>
  (L.natural _ p (add_zero a) v).trans (congrArg _ (funext fun k => congr($((congrArg _ (E.M.act_one _)).trans (D.map_id (convex_step convex p (k.1 + 1)))) (v k))))

theorem hom_comp {t₁ t₂ b : α → Deg H} (u : ∀ i, Shifted E.M (t₁ i)) (v : ∀ i, Shifted E.M (t₂ i)) (w : Shifted E.M t) (p : IsConvex a.1) (e : a + t = c)
    (k : ∀ i, IsConvex (b i).1 ∧ a + t₁ i = b i ∧ b i + t₂ i = c)
    (sum : ∀ D : Deg H, IsConvex D.1 → ∑ i, (v i).app (b i + D) (c + D) ∘ₗ (u i).app (a + D) (b i + D) = w.app (a + D) (c + D)) :
    ∑ i, (L.hom (v i)).app (b i) c ∘ₗ (L.hom (u i)).app a (b i) = (L.hom w).app a c := LinearMap.ext <| (L.onto a).forall.2 fun x => by
  rw [LinearMap.sum_apply, sum_congr rfl fun i _ => by rw [LinearMap.comp_apply, L.natural _ p (k i).2.1, L.natural _ (k i).1 (k i).2.2], ← map_sum, L.natural _ p e]
  refine congrArg _ (funext fun j => ?_)
  rw [← sum ((j.1 + 1) • h) ((Summit.convex P).Convex.nsmul_mem convex _), Finset.sum_apply]
  refine .trans (sum_congr rfl fun i _ => ?_) (map_sum (AddMonoidHom.mk' (fun u => D.copy.map _ (c + (j.1 + 1) • h) (ModuleCat.ofHom u) (x j))
    fun u v => congr($((D.copy.map _ _).map_add (ModuleCat.ofHom u) (ModuleCat.ofHom v)) (x j))) ..).symm
  exact congr($(D.copy.comp (c := c + (j.1 + 1) • h) (convex_step convex p (j.1 + 1)) (convex_step convex (k i).1 (j.1 + 1)) (ModuleCat.ofHom ((u i).app _ _))
    (ModuleCat.ofHom ((v i).app _ _))) (x j)).symm

omit convex

def part (w : Deg H) (k : Fin m) (a b : Deg H) : (D.F.M.twist w).obj a →ₗ[D.Y'.Cᵐᵒᵖ] L.Φ.M.obj b :=
  (L.π.app b).hom ∘ₗ .single _ (fun k : Fin m => D.F.M.obj (b + (k.1 + 1) • h)) k ∘ₗ (D.F.M.act (a + w) _ 1).hom

variable {w : Deg H} {k : Fin m} (e : t + (k.1 + 1) • h = w)

include e

theorem isTrue_part : IsTrue t (L.part w k) := fun a b a' b' p q x v => by
  have {s s'} (p : s = a' + (k.1 + 1) • h) (q : s' = b' + (k.1 + 1) • h) (v) :
      D.F.M.act s' (b' + (k.1 + 1) • h) 1 (D.F.M.act s s' x v) = D.F.M.act _ _ x (D.F.M.act s (a' + (k.1 + 1) • h) 1 v) := by subst p q; simp only [GrMod.act_one]; rfl
  refine .trans (congrArg (L.π.app b') ?_) (app_act L.π ..)
  exact (congrArg (Pi.single k) (this (s := a + w) (s' := b + w) (by rw [← e, ← p, add_assoc]) (by rw [← e, ← q, add_assoc]) v)).trans
    (funext (Pi.apply_single (fun k : Fin m => D.F.M.act (a' + (k.1 + 1) • h) (b' + (k.1 + 1) • h) x) (fun _ => map_zero _) k _)).symm

theorem part_onto (x) : ∃ y, L.part w k (a - t) a y = L.π.app a (Pi.single k x) :=
  have {s} (p : s = a + (k.1 + 1) • h) : ∃ y, D.F.M.act s (a + (k.1 + 1) • h) 1 y = x := by subst p; exact ⟨x, by rw [GrMod.act_one]; rfl⟩
  (this (s := a - t + w) (by rw [← e]; abel)).imp fun _ e => congrArg (L.π.app a <| Pi.single k ·) e

theorem part_natural {s} (u : Shifted E.M s) (p : IsConvex (a + t).1) (q : a + s = b) (x) :
    L.part w k b (b + t) (D.copy.map (a + w) (b + w) (ModuleCat.ofHom (u.app _ _)) x) = (L.hom u).app _ _ (L.part w k a (a + t) x) := by
  have {r r' i j} (p : r = i) (q : r' = j) (v) : D.F.M.act r' j 1 (D.copy.map r r' (ModuleCat.ofHom (u.app _ _)) v) =
    D.copy.map i j (ModuleCat.ofHom (u.app _ _)) (D.F.M.act r i 1 v) := by subst p q; simp only [GrMod.act_one]; rfl
  refine .trans (congrArg (L.π.app (b + t)) ?_) (L.natural u p (by rw [add_right_comm, q]) _).symm
  exact (congrArg (Pi.single k) (this (r := a + w) (r' := b + w) (i := a + t + (k.1 + 1) • h) (j := b + t + (k.1 + 1) • h) (by rw [← e, add_assoc]) (by rw [← e, add_assoc]) x)).trans
    (funext (Pi.apply_single (fun k : Fin m => D.copy.map (a + t + (k.1 + 1) • h) (b + t + (k.1 + 1) • h) (ModuleCat.ofHom (u.app _ _))) (fun _ => map_zero _) k _)).symm

end Double.Lift

end FormsAsCovers.Summit.Near.Second
