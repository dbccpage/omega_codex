import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.CompletionAction
import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.StructureSheaf
import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.Main
import Gln.GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.Restrictions

noncomputable section
namespace FormsAsCovers.Tests.Filtration
open Grand Grand.GradedComplexes RamanujanBound RamanujanBound.Axes CategoryTheory Limits
open RamanujanBound.Descent (cone coneCongr)
open scoped ENNReal

theorem times_of {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} (𝔸 : Axes 𝒜 r)
    [Ring R] [BigLength R] (M : GrMod 𝒜 (ModuleCat.{0} R)) (y : Axes.Form 𝒜) {a b : G} (e : a + y.g = b) : ((𝔸.of R).obj (M.twist a)).times y.cen y.g ≫
      ((𝔸.twistOf R y.g).app _ ≪≫ (𝔸.of R).mapIso ((twistAddF _ _ a y.g b e).app M)).hom = (𝔸.of R).map ((twistMultiplication _ _ y.cen a b).app M) := by
  have : (toTwistF 𝒜 _ y.cen y.g).app (M.twist a) ≫ (twistAddF _ _ a y.g b e).hom.app M = (twistMultiplication _ _ y.cen a b).app M :=
    GrMod.hom_ext fun c => act_comp_one M (show c + y.g + a = c + b by rw [← e]; abel) _
  rw [← this, Functor.map_comp]; exact toTwist_of_assoc ..

variable {P A Λ M : Type} [Ring A] {Y : Space P} {d : ℕ} {F : Filtration Y d A} [Ring Λ] [AddCommGroup M] [Module Λ M] [Module A M] [SMulCommClass A Λ M]
  {z : P → ℝ} (W : F.Mod Λ M) (h : F.Vanishes z) {H : Y.Convex} {D D' E : Layer z H} {g g' g'' : Y.under H}

abbrev Layer.To (D E : Layer z H) (g g' : Y.under H) : Prop := g.1 ≤ g' ∧ g.1 - D.g ≤ g' - E.g

namespace Mod

def quotMap (l : D.To E g g') (a : Y.under H) : W.Quot D (a + g) →ₗ[Λ] W.Quot E (a + g') :=
  Submodule.mapQ _ _ (Submodule.inclusion (W.mono (add_le_add le_rfl l.1))) fun _ m => W.mono (by simpa [add_sub_assoc] using l.2) m

omit [SMulCommClass A Λ M] in
variable {W} in
theorem Has.map {a} {x : W.Quot D (a + g)} {v} (k : W.Has D x v) (l : D.To E g g') : W.Has E (W.quotMap l a x) v := by obtain ⟨m, rfl⟩ := k; exact ⟨_, rfl⟩

def layerMap (l : D.To E g g') : (W.layer h D).twist g ⟶ (W.layer h E).twist g' :=
  GrMod.homMk (fun a => ModuleCat.ofHom (W.quotMap l a)) fun a b _ k => ModuleCat.hom_ext <| LinearMap.ext fun (x : W.Quot D (a + g)) => by
    obtain ⟨s, m, rfl⟩ := exists_of k
    obtain ⟨⟨v, e⟩, ⟨i, p⟩, j, q⟩ := And.intro (exists_has x) (And.intro D.le E.le)
    have t := Truncates.trunc (n := i + j) (F.mem_complete.1 m)
    have u := (e.act h (b := b + g) (by abel) m (p.trans (nsmul_le_nsmul_left h.nonneg (by simp))) t).map l
    have w := (e.map l).act h (b := b + g') (by abel) m (q.trans (nsmul_le_nsmul_left h.nonneg (by simp))) t
    first | exact u.eq w rfl | exact w.eq u rfl

structure ExactCoefficientFunctor (z : P → ℝ) (H : Y.Convex) (R : Type) [Ring R] [BigLength R] where
  Q : ObjectProperty (ModuleCat.{0} Λ)
  [serre : Q.IsSerreClass]
  mem (D : Layer z H) (a) : Q (.of Λ (W.Quot D a))
  Φ : Q.FullSubcategory ⥤ ModuleCat.{0} R
  [additive : Φ.Additive]
  [left : PreservesFiniteLimits Φ]
  [right : PreservesFiniteColimits Φ]
  ne_top (X) : elen (Φ.obj X) ≠ ∞

namespace ExactCoefficientFunctor
attribute [instance] serre additive left right
variable {W} {R : Type} [Ring R] [BigLength R] (V : W.ExactCoefficientFunctor z H R)

abbrev mod (D : Layer z H) : GrMod (h.hat.deg H) (ModuleCat.{0} R) := (Transport.inside V.Q (W.layer h D) (V.mem D)).map V.Φ

def modMap (l : D.To E g g') : (V.mod h D).twist g ⟶ (V.mod h E).twist g' :=
  (GrMod.mapCoefficientsFunctor _ V.Φ).map (X := (Transport.inside V.Q (W.layer h D) (V.mem D)).twist g) (Y := (Transport.inside V.Q (W.layer h E) (V.mem E)).twist g')
    ⟨fun a => ObjectProperty.homMk ((W.layerMap h l).app a), fun a b x => ObjectProperty.hom_ext _ ((W.layerMap h l).comm a b x)⟩

theorem modMap_comp (l : D.To E g g') (k : E.To D' g' g'') : V.modMap h l ≫ V.modMap h k = V.modMap h ⟨l.1.trans k.1, l.2.trans k.2⟩ :=
  GrMod.hom_ext fun _ => (V.Φ.map_comp ..).symm.trans (congrArg V.Φ.map (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (Submodule.quot_hom_ext _ _ _ fun _ => rfl))))

abbrev obj (D : Layer z H) (g : Y.under H) : (h.hat.axes H).Large R := ((h.hat.axes H).of R).obj ((V.mod h D).twist g)

def twistIso (D : Layer z H) (e : g + g' = g'') : ((h.hat.axes H).twist R g').obj (V.obj h D g) ≅ V.obj h D g'' :=
  ((h.hat.axes H).twistOf R g').app _ ≪≫ ((h.hat.axes H).of R).mapIso ((twistAddF _ _ g g' g'' e).app (V.mod h D))

theorem isTri (e : D.g + D'.g = E.g) (l : D.To E (-D'.g) 0) (k : E.To D' 0 0) :
    IsTri (((h.hat.axes H).of R).map (V.modMap h l)) (((h.hat.axes H).of R).map (V.modMap h k)) := by
  have ex a : Function.Exact (W.quotMap l a) (W.quotMap k a) := fun x => by
    have q : (a + 0).1 - D'.g = ↑(a + -D'.g) := by simp [sub_eq_add_neg]
    refine ⟨fun o => ?_, fun ⟨y, o⟩ => ?_⟩
    · obtain ⟨v, p⟩ := exists_has x
      exact ⟨_, (Has.map ⟨q ▸ (p.map k).eq_zero.1 o, rfl⟩ l).eq p rfl⟩
    · obtain ⟨v, p⟩ := exists_has y
      exact o ▸ ((p.map l).map k).eq_zero.2 (q ▸ p.fst)
  let S a : ShortComplex V.Q.FullSubcategory := .mk (X₁ := ⟨_, V.mem D _⟩) (X₂ := ⟨_, V.mem E _⟩) (X₃ := ⟨_, V.mem D' _⟩)
    (ObjectProperty.homMk (ModuleCat.ofHom (W.quotMap l a))) (ObjectProperty.homMk (ModuleCat.ofHom (W.quotMap k a)))
    (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (ex a).linearMap_comp_eq_zero))
  have s a : ((S a).map V.Φ).ShortExact := by
    suffices Function.Injective (W.quotMap l a) ∧ Function.Surjective (W.quotMap k a) from
      (ShortExact.reflects_shortExact_of_faithful V.Q.ι (ModuleCat.shortComplex_shortExact ((S a).map V.Q.ι) (ex a) this.1 this.2)).map_of_exact V.Φ
    refine ⟨(injective_iff_map_eq_zero _).2 fun x o => ?_, fun x => ?_⟩ <;> obtain ⟨v, p⟩ := exists_has x
    · exact p.eq_zero.2 (W.mono (le_of_eq (by rw [← e]; push_cast; abel)) ((p.map l).eq_zero.1 o))
    · exact ⟨_, (Has.map (D := E) ⟨p.fst, rfl⟩ k).eq p rfl⟩
  exact (h.hat.axes H).isTri_of (S := .mk (V.modMap h l) (V.modMap h k) (GrMod.hom_ext fun a => ((S a).map V.Φ).zero)) ((GrMod.shortExact_iff _).2 s)

theorem mulF_app_eq_modMap (e : g + D'.g = g') (l : D.To D g g') : (twistMultiplication _ _ ((h.hat.cox H).form D'.g).cen g g').app (V.mod h D) = V.modMap h l := by
  have k a : (W.layer h D).act (a + g) (a + g') ((h.hat.cox H).form D'.g).x = ModuleCat.ofHom (W.quotMap l a) := ModuleCat.hom_ext <| LinearMap.ext fun x => by
    obtain ⟨v, p⟩ := exists_has x
    rw [show ((h.hat.cox H).form D'.g).x = h.hat.of D'.g (.C 1) from ite_eq_left D'.nonneg]
    exact (p.smul h (by rw [← e]; abel) (F.one D'.nonneg)).eq (p.map l) (one_smul ..)
  exact GrMod.hom_ext fun a => congrArg V.Φ.map (ObjectProperty.hom_ext _ (k a))

theorem times_eq (e : g + D'.g = g') (l : D.To D g g') : (V.obj h D g).times ((h.hat.cox H).form D'.g).cen ((h.hat.cox H).form D'.g).g ≫ (V.twistIso h D e).hom =
    ((h.hat.axes H).of R).map (V.modMap h l) := (times_of (h.hat.axes H) (V.mod h D) ((h.hat.cox H).form D'.g) e).trans (congrArg _ (V.mulF_app_eq_modMap h e l))

def coneIso (l : D.To D (-D'.g) 0) : cone (((h.hat.axes H).of R).map (V.modMap h l)) ≅
    cone ((V.obj h D (-D'.g)).times ((h.hat.cox H).form D'.g).cen ((h.hat.cox H).form D'.g).g) :=
  coneCongr (.refl _) (V.twistIso h D (neg_add_cancel _)) ((V.times_eq h _ l).trans (Category.id_comp _).symm)

theorem kills (D : Layer z H) : Kills ((h.hat.cox H).form D.g) (𝟙 (V.obj h D 0)) := by
  have l : D.To D 0 D.g := ⟨D.nonneg, sub_le_sub_right D.nonneg _⟩
  have k a : W.quotMap l a = 0 := LinearMap.ext fun x => let ⟨v, p⟩ := exists_has x; (p.map l).eq_zero.2 (by simpa using p.fst)
  have o : V.modMap h l = 0 := GrMod.hom_ext fun a => (congrArg V.Φ.map (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (k a)))).trans (V.Φ.map_zero ..)
  have := V.times_eq h (zero_add _) l
  rw [o, Functor.map_zero] at this
  exact kills_id.2 (zero_of_comp_mono (V.twistIso h D (zero_add D.g)).hom this)

theorem good (D : Layer z H) (a : g.1 ∈ Y.Convex) (b : g.1 - D.g ∈ Y.Convex) : ∀ n : ℕ, (h.hat.axes H).Good (V.mod h D) (g + n • (h.hat.axes H).h) :=
  good_transfer (M := Transport.inside V.Q (W.layer h D) (V.mem D)) (U := V.Q.ι) (W.good_layer h D a b) V.Φ

def finite (D : Layer z H) (g : Y.under H) : (h.hat.axes H).Mod R := ⟨V.obj h D g, by
  obtain ⟨c, a, b⟩ := D.g.2
  have := V.good h D (g := c • Y.polar H) (by convert Y.Convex.smul_mem (r := 1 / 2) (by simp) (add_mem a b) using 1; change c • H.1 = _; module) b
  exact (KeepsFin.fin (F := (h.hat.axes H).twist R g) (fin_of_good fun n => ⟨this n, V.ne_top _⟩)).of_iso (((h.hat.axes H).twistOf R g).app _)⟩

open Cox

theorem cone_eq {N N' : (h.hat.axes H).Mod R} (y : Axes.Form (h.hat.deg H)) (e : (ob N).twist (-y.g) = ob N') : (ob N).cone y = ob (Mods.res y N') := by
  rw [cone_isoClass, twist_isoClass, ← ob_eq_ob_iff_nonempty_iso.2 ⟨resIso y (ob_eq_ob_iff_nonempty_iso.1 (twist_isoClass.symm.trans e)).some⟩]
  exact ob_eq_ob_iff_nonempty_iso.2 ⟨ObjectProperty.isoMk _ (Mods.coneTwist y (-y.g) N.obj).symm⟩

theorem twist_finite (e : g + g' = g'') : (ob (V.finite h D g)).twist g' = ob (V.finite h D g'') := twist_isoClass.trans (ob_eq_ob_iff_nonempty_iso.2 ⟨ObjectProperty.isoMk _ (V.twistIso h D e)⟩)

theorem rules (e : D.g + D'.g = E.g) : ((ob (V.finite h D 0)).twist (-D'.g)).Ext (ob (V.finite h E 0)) (ob (V.finite h D' 0)) ∧
    (ob (V.finite h D' 0)).cone ((h.hat.cox H).form D.g) = (ob (V.finite h D 0)).cone ((h.hat.cox H).form D'.g) := by
  have t {D D' : Layer z H} (e : D.g + D'.g = E.g) := V.isTri h e ⟨by simpa using D'.nonneg, le_of_eq (by rw [← e]; push_cast; abel)⟩
    ⟨le_rfl, by simpa [← e] using D.nonneg⟩
  obtain ⟨i⟩ := Descent.cross (t e) (t ((add_comm ..).trans e))
  rw [← Functor.map_comp, ← Functor.map_comp, modMap_comp, modMap_comp] at i
  have k (D D' : Layer z H) : (ob (V.finite h D 0)).cone ((h.hat.cox H).form D'.g) = ob (Mods.res ((h.hat.cox H).form D'.g) (V.finite h D (-D'.g))) :=
    cone_eq h ((h.hat.cox H).form D'.g) (V.twist_finite h (zero_add _))
  rw [V.twist_finite h (zero_add _), ext_ob_iff_isExt, k, k]
  exact ⟨FinPart.isExt_iff.2 (t e).isExt, ob_eq_ob_iff_nonempty_iso.2 ⟨ObjectProperty.isoMk _ ((V.coneIso h _).symm ≪≫ i ≪≫ V.coneIso h _)⟩⟩

theorem exists_formal [NeZero d] [Algebra ℚ R] : ∃ O : (h.hat.sheaves H R).Formal z, ∀ D : Layer z H, O.cone D.g = ob (V.finite h D 0) := by
  have inj : Function.Injective fun D : Layer z H => D.g.1 := by rintro ⟨⟨⟩⟩ ⟨⟨⟩⟩ rfl; rfl
  obtain ⟨f, e⟩ : ∃ f : (P → ℝ) → IsomorphismClass (h.hat.axes H) R, ∀ D : Layer z H, f D.g = ob (V.finite h D 0) :=
    ⟨_, inj.extend_apply _ fun _ => ob (V.finite h ⟨0, le_rfl, 0, by simp⟩ 0)⟩
  have lay {u} (a : (h.hat.sheaves H R).Eff u) (b : Below u z) : ∃ D : Layer z H, D.g.1 = u := by
    obtain ⟨⟨g, p, rfl⟩, c, -, l⟩ := And.intro ((h.hat.cox H).of_eff a) b
    exact ⟨⟨g, p, ⌈c⌉₊, fun p => (le_of_abs_le (l p)).trans (by simpa using mul_le_mul_of_nonneg_right (Nat.le_ceil c) (h.nonneg p))⟩, rfl⟩
  have sum (D D' : Layer z H) : ∃ E : Layer z H, D.g + D'.g = E.g :=
    ⟨⟨_, add_nonneg D.nonneg D'.nonneg, _, (add_le_add D.le.choose_spec D'.le.choose_spec).trans (add_smul ..).ge⟩, rfl⟩
  have dg (g : Y.under H) : (h.hat.cox H).deg g = g := (h.hat.cox H).deg_ord g
  refine ⟨⟨f, fun a b => ?_, fun a a' b b' => ?_, fun a a' b b' => ?_⟩, e⟩ <;> obtain ⟨D, rfl⟩ := lay a b
  · rw [e]; exact ((h.hat.cox H).liesOn_ord (M := V.finite h D 0) (g := D.g) D.nonneg).2 (Mods.nil_of_kills (V.kills h D))
  all_goals obtain ⟨D', rfl⟩ := lay a' b'; obtain ⟨E, k⟩ := sum D D'
  · change ((f _).twist ((h.hat.cox H).deg _)).Ext (f ↑(D.g + D'.g)) _
    rw [k, e, e, e, map_neg, dg]; exact (V.rules h k).1
  · change (f _).cone ((h.hat.cox H).form ((h.hat.cox H).deg _)) = (f _).cone ((h.hat.cox H).form ((h.hat.cox H).deg _))
    rw [e, e, dg, dg]; exact (V.rules h k).2

end ExactCoefficientFunctor

open Transport ModuleCat.Algebra in
theorem exists_formal [NeZero d] [Algebra ℚ Λ] (H : Y.Convex) (ℓ : QuaternionForms.Gauge Λ) (top : ∀ g : Y.under H, ∃ U ∈ Y.Convex, g ≤ U)
    (fin : ∀ D, ∀ U ∈ Y.Convex, D ≤ U → ℓ (W.N D) ((W.N D).map (DistribSMul.toLinearMap Λ M F.X.1)) ≠ ∞) :
    ∃ (R : Type) (_ : Ring R) (_ : Algebra ℚ R) (_ : BigLength R) (O : (h.hat.sheaves H R).Formal z), ∀ D : Layer z H, ∃ N, O.cone D.g = Cox.ob N ∧
      ∀ g : Y.under H, g.1 ∈ Y.Convex → g.1 - D.g ∈ Y.Convex → N.obj.chi g = (ℓ (W.N g) (W.N (g - D.g))).toReal := by
  have len (D : Layer z H) a : Transport.size ℓ (.of Λ (W.Quot D a)) = _ := (ℓ.top_bot_quotient _).trans (ℓ.top_comap_subtype ..)
  have ne (a : Y.under H) (n : ℕ) : ℓ (W.N a) (W.N (a - n • z)) ≠ ∞ := by
    obtain ⟨U, u, l⟩ := top a
    induction n with
    | zero => simp
    | succ n ih => exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ih, fin _ U u ((sub_le_self _ (nsmul_nonneg h.nonneg n)).trans l)⟩) ((ℓ.triangle ..).trans
        (add_le_add le_rfl (ℓ.anti_right (Submodule.map_le_iff_le_comap.2 fun _ m => W.mono (le_of_eq (by module)) (W.smul h.mem m)))))
  obtain ⟨ι, _, mem⟩ : ∃ (ι : Type) (_ : Infinite ι), ∀ (D : Layer z H) a, modest ℓ ι (.of Λ (W.Quot D a)) := ⟨ℕ ⊕ Σ p : Layer z H × _, W.Quot p.1 p.2, inferInstance,
    fun D a => ⟨len D a ▸ ne_top_of_le_ne_top (ne a _) (ℓ.anti_right (W.mono (sub_le_sub_left D.le.choose_spec _))),
      Cardinal.mk_le_of_injective (f := fun x => .inr ⟨(D, a), x⟩) fun _ _ => by simp⟩⟩
  obtain ⟨C, ⟨Φ⟩⟩ := exists_lenCat ℚ (modest ℓ ι).FullSubcategory
  let V : W.ExactCoefficientFunctor z H C.enlarge.R := ⟨_, mem, Φ.toFunctor ⋙ C.enlarge.F, fun _ => (C.enlarge.elen_obj _).trans_ne ENNReal.ofReal_ne_top⟩
  obtain ⟨O, e⟩ := V.exists_formal h
  refine ⟨_, _, _, _, O, fun D => ⟨_, e D, fun g a b => ?_⟩⟩
  refine (chi_of_good (good_twist.2 (by simpa only [zero_smul] using V.good h D a b 0))).trans ((congrArg _ (C.enlarge.elen_obj _)).trans ?_)
  rw [ENNReal.toReal_ofReal (len_nonneg _)]
  exact (len_obj Φ.toFunctor _).trans ((one_mul _).trans (congrArg ENNReal.toReal ((len D (g + 0)).trans (by rw [add_zero]))))

end Mod
end FormsAsCovers.Tests.Filtration
