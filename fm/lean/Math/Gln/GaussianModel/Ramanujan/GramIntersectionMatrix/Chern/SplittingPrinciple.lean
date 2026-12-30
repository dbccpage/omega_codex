import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Chern.Descent
import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Chern.ProjectiveBundle
import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Excess.LineQuotient
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.Hom
import Gln.GaussianModel.Ramanujan.Variety.Smooth.Bundles.Frames
import Gln.GaussianModel.Ramanujan.Variety.Smooth.Bundles.Subbundles

namespace RamanujanBound.Chern
open Function CategoryTheory Variety Variety.Test
variable {k : Type} [Field k] {X Y : Variety k} {E F : X.Mod} {e : ℕ} {g : Fin e → X.G}

inductive Splits : X.Mod → ∀ {e : ℕ}, (Fin e → X.G) → Prop
  | nil {E : X.Mod} {g : Fin 0 → X.G} : X.BundleOfRank E 0 → Splits E g
  | cons {K E : X.Mod} {e : ℕ} {g : Fin (e + 1) → X.G} (u : K ⟶ E) (v : E ⟶ X.O.twist (g 0)) : X.BundleOfRank E (e + 1) → X.InjOn .univ u.hom →
    X.ExactOn .univ u.hom v.hom → X.SurjOn .univ v.hom → Splits K (fun i : Fin e => g i.succ) → Splits E g

namespace Splits

theorem bundle (h : Splits E g) : X.BundleOfRank E e := by cases h <;> assumption

theorem of_iso (h : Splits E g) (j : E ≅ F) : Splits F g := by
  have a : X.IsoOn .univ j.hom.hom := .of_bijective (Mod.equiv j).bijective
  have a' : X.IsoOn .univ j.inv.hom := .of_bijective (Mod.equiv j).symm.bijective
  cases h with
  | nil b => exact .nil (b.of_equiv (Mod.equiv j))
  | cons u v b i x s h =>
    refine .cons (u ≫ j.hom) (j.inv ≫ v) (b.of_equiv (Mod.equiv j)) (a.inj.comp i) (a.exactOn_comp.2 ?_) (s.comp a'.surj) h
    rwa [← Mod.hom_comp, j.hom_inv_id_assoc]

theorem cons_pull {K : X.Mod} {d : X.G} (u : K ⟶ E) (v : E ⟶ X.O.twist d) (b : X.BundleOfRank E (e + 1)) (i : X.InjOn .univ u.hom)
    (x : X.ExactOn .univ u.hom v.hom) (s : X.SurjOn .univ v.hom) (f : Map Y X) {g : Fin (e + 1) → Y.G} (z : g 0 = f.deg d)
    (h : Splits (f.pull K) fun i : Fin e => g i.succ) : Splits (f.pull E) g := by
  have j := f.pullLine d
  rw [← z] at j
  have a : Y.IsoOn .univ j.hom.hom := .of_bijective (Mod.equiv j).bijective
  exact .cons (f.pullMap u) (f.pullMap v ≫ j.hom) (b.pull f) (FlatOn.injOn_pull (S := .univ) bundle_of_flat.flat i x s f)
    (a.inj.exactOn_comp.2 (x.pull f s)) (a.surj.comp (s.pull f)) h

theorem pull (h : Splits E g) (f : Map Y X) : Splits (f.pull E) fun i => f.deg (g i) := by
  induction h with
  | nil b => exact .nil (b.pull f)
  | cons u v b i x s _ ih => exact cons_pull u v b i x s f rfl ih

variable [X.Projective]

theorem cls_eq (h : Splits E g) : cls E = ∑ i, line (g i) := by
  induction h with
  | nil b =>
    have := b.finite
    exact cls_null ((Mod.null_iff _).2 (Set.eq_empty_of_forall_notMem fun x => (b.flat.freeRank_eq_zero trivial).1 (b.rank x)))
  | cons u v b i x s h ih => rw [cls_exact h.bundle.1 b.1 bundle_of_flat u v i x s, ih, Fin.sum_univ_succ, add_comm]

theorem cls_dual (h : Splits E g) : ∀ [Module.Finite X.A E], cls E.dual = ∑ i, line (-g i) := by
  induction h with intro _
  | nil b =>
    have := b.dual.finite
    exact cls_null ((Mod.null_iff _).2 (Set.eq_empty_of_forall_notMem fun x => (b.dual.flat.freeRank_eq_zero trivial).1 (b.dual.rank x)))
  | cons u v b i x s h ih =>
    have := h.bundle.finite
    rw [cls_exact bundle_of_flat.dual b.1.dual h.bundle.1.dual (Mod.dualMap v) (Mod.dualMap u) (s.lcomp X.A) (x.lcomp X.A s)
      (bundle_of_flat.flat.surjOn_lcomp X.A i x s), ih, Fin.sum_univ_succ, cls_iso (X.O.twistIhom X.O _ ≪≫ (Mod.twistFunctor _).mapIso X.O.ihomStructureSheafIso)]

theorem eulerClass (h : Splits E g) : E.eulerClass test = toTest (∏ i, (1 - line (g i))) := by
  induction h with
  | nil b => simp [additive.eulerClass_zero b]
  | cons u v b i x s h ih =>
    have := h.bundle.finite
    rw [additive.eulerClass_of_exactOn b u v i x s, Fin.prod_univ_succ, sub_mul, one_mul, map_sub, toTest_line_mul, ← ih, sub_right_inj,
      additive.eulerClass_eq_sum h.bundle (lt_add_one _), (additive.twist _).eulerClass_eq_sum h.bundle (lt_add_one _), map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, test, test, twist_of (on_plain (coherent (h.bundle.1.wedge j)) 1)]

end Splits

variable [X.Projective] [Y.Projective]

theorem cls_pull_dual [Module.Finite X.A E] (h : X.Bundle E) (f : Map Y X) : cls (f.pull E.dual) = cls (f.pull E).dual := by
  let c : E.dual →ₛₗ[f.ring] (f.pull E).dual := ⟨⟨f.pullCovector, fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩
  have hc (a) (m : E) : f.descLin c (f.toPull _ a) (f.toPull E m) = f.ring (a m) := by simp [c]
  refine cls_isoOn (Bundle.pull (M := E.dual) h.dual f) (h.pull f).dual (f.pullDesc _ _ c fun _ a => f.pullCovector_mem a) fun y _ => ?_
  obtain ⟨s, n, ⟨F⟩⟩ := h.flat.exists_frame (x := f.pt y) trivial
  rw [f.mem_pt s.mem] at n
  rw [Map.pullDesc_hom]
  generalize f.descLin c = u at hc
  refine ⟨Point.injective_iff.2 fun z e => ⟨_, n, ?_⟩,
    Point.surjective_iff.2 fun a => ⟨_, n, ∑ i, a (f.toPull E (F.vec i)) • f.toPull _ (F.coord i), Map.Pull.ext f fun m => ?_⟩⟩
  · have : ∑ i, (u.flip (f.toPull E (F.vec i))).smulRight (f.toPull _ (F.coord i)) = f.ring s.val • LinearMap.id := Map.Pull.ext f fun a => by
      have : ∑ i, a (F.vec i) • F.coord i = s.val • a := LinearMap.ext fun m => by simpa [mul_comm] using congrArg a (F.sum_coord m)
      simpa [hc] using congrArg (f.toPull _) this
    simpa [e] using congr($this z).symm
  · simpa [hc, mul_comm] using congr(a (f.toPull E $(F.sum_coord m)))

theorem exists_splits (h : X.BundleOfRank E e) (x : X.Point) :
    ∃ (Y : Variety k) (_ : Y.Projective) (f : Map Y X) (y : Y.Point) (g : Fin e → Y.G), f.pt y = x ∧ Descends f ∧ Splits (f.pull E) g := by
  induction e generalizing X with
  | zero => exact ⟨X, ‹_›, .id X, x, 0, by simp, descends_id, .nil (h.pull _)⟩
  | succ e ih =>
    have := h.finite
    obtain ⟨s, n, ⟨F⟩⟩ := h.flat.exists_frame (x := x) trivial
    rw [h.rank x] at F
    obtain ⟨Y, f, w, _, t, δ, v, _, H, onto, s, y, rfl⟩ := exists_space E (x := x) (F.coord 0) (m := F.vec 0) (by rwa [F.coord_self])
    have := H.projective
    have i : Y.InjOn .univ v.hom.ker.subtype := .of_injective Subtype.val_injective
    have x : Y.ExactOn .univ v.hom.ker.subtype v.hom := .of_exact v.hom.exact_subtype_ker_map
    obtain ⟨W, _, f', z, g, rfl, d, sp⟩ := ih (E := Mod.ker v) (.kernel i x s (h.pull f) bundleOfRank_ring) y
    exact ⟨W, ‹_›, f.comp f', z, Fin.cons (f'.deg δ) g, Map.pt_comp .., (descends_of_relProj H onto).comp d,
      (Splits.cons_pull (Mod.incl _ v.hom.ker) v (h.pull f) i x s f' rfl sp).of_iso (f.pullComp E f').symm⟩

end RamanujanBound.Chern
