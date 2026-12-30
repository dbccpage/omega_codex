import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Comparison.HullsOverExtensions
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Comparison.Hulls

noncomputable section
namespace SteinbergRankThree.Descent.Base.Ruling
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Hodge.Variety Filter
open RankTwoForms (Fun)
variable {G : HaarGroup} {A : Base G} {B C E : A.Over} (R : B.Ruling) (f : B.Hom C) {T : RankTwoForms.Surf C.k} (c : R.surf.IsChange T f.emb)
  {ι : Type} [Finite ι]

@[irreducible] def same : Same C.V ⟨C.k, T⟩ := (R.link f c).same

theorem same_eq : R.same f c = (R.link f c).same := by unfold same; rfl

@[simp] theorem same_const (X : C.k.Sub ι) : (R.same f c).emb (C.const X) = Fun.const _ X := by rw [same_eq]; exact (R.link f c).emb_const X
theorem same_fn {X : B.Ω.Sub ι} (x : B.v.field X) : (R.same f c).emb (f.fn.emb X) = Fun.map f.emb (R.emb X) := by
  rw [same_eq]; exact Compare.change_fn R f c x

include c in
theorem exists_same : ∃ σ : Same C.V ⟨C.k, T⟩, (∀ (ι : Type) [Finite ι] (X : C.k.Sub ι), σ.emb (C.const X) = Fun.const _ X) ∧
    ∀ (ι : Type) [Finite ι] (X : B.Ω.Sub ι), B.v.field X → σ.emb (f.fn.emb X) = Fun.map f.emb (R.emb X) :=
  ⟨R.same f c, fun _ _ => R.same_const f c, fun _ _ _ => R.same_fn f c⟩

theorem same_fst (a i) : ((R.same f c).cl a).1 i = f.cl (R.N (1 - i)) ⬝ a := by rw [same_eq]; exact (R.link f c).cl_fst a i
theorem same_N (i) : (R.same f c).cl (f.cl (R.N i)) = (Pi.single i 1, 0) := by rw [same_eq]; exact (R.link f c).cl_N i

theorem same_hull {u} (top : Tendsto u (hyperfilter ℕ) atTop) {X} {Λ : ℝ} (x : (Compare.scaled C.toBase top).Over X) (l : 0 ≤ Λ) :
    (T.V.family.scale u).hull (fun n => (X n).map (R.same f c).emb.toPPoint) Λ = (Compare.scaled C.toBase top).hull X (2 * Λ) / 2 := by
  rw [same_eq]; exact (R.link f c).hull_eq top x l

theorem same_emb {g : C.Hom E} {h : B.Hom E} {U : RankTwoForms.Surf E.k} (_ : T.IsChange U g.emb) (c' : R.surf.IsChange U h.emb) (e : g.comp f = h)
    {X : C.Ω.Sub ι} (x : C.v.field X) : (R.same h c').emb (g.fn.emb X) = Fun.map g.emb ((R.same f c).emb X) := by
  refine Over.Hom.emb_ext ((R.same h c').emb.comp g.fn.emb fun _ _ _ => g.fn.field) ((Fun.map g.emb).compPartialFieldEmb (R.same f c).emb)
    (fun X => ?_) (fun F m ψ => ?_) x <;> change (R.same h c').emb (g.fn.emb _) = Fun.map g.emb ((R.same f c).emb _)
  · rw [g.fn_const, same_const, same_const, RankTwoForms.Fun.map_const]
  have k := B.v.field_K (B.ground.mem m) ψ
  rw [g.fn_K m, ← h.fn_K m, ← f.fn_K m, R.same_fn h c' k, R.same_fn f c k, RankTwoForms.Fun.map_map congr(($e).emb)]

theorem same_cl {g : C.Hom E} {h : B.Hom E} {U : RankTwoForms.Surf E.k} (d : T.IsChange U g.emb) (c' : R.surf.IsChange U h.emb) (e : g.comp f = h) (a) :
    (R.same h c').cl (g.cl a) = d.cl ((R.same f c).cl a) := by
  suffices k : (R.same h c').cl.toContinuousLinearMap.comp g.cl = d.cl.comp (R.same f c).cl.toContinuousLinearMap from congr($k a)
  refine ext_cls fun X x => ?_
  change (R.same h c').cl (g.cl _) = d.cl ((R.same f c).cl _)
  have n := C.V.le x.over.source
  rw [g.cl_cls x, Same.cl_cls _ (g.finite x), Same.cl_cls _ x, d.cl_cls (((R.same f c).fixed x.over).2 x), ← d.toChange_sys]
  refine congrArg _ <| (Sys.map_sys _ (g.fn.field n) (g.fn.field x.over.kernel)).trans <| .trans ?_
    (Sys.map_sys d.toChange.toPPoint ((R.same f c).field.2 ⟨_, n, rfl⟩) ((R.same f c).field.2 ⟨_, x.over.kernel, rfl⟩)).symm
  exact congr(sys $((R.same_emb f c d c' e n).trans (d.toChange_apply _).symm) $((R.same_emb f c d c' e x.over.kernel).trans (d.toChange_apply _).symm))

theorem same_isTrue {y : C.SurfaceClass} (t : C.IsTrue y) : ((R.same f c).cl y).1 = 0 ∧ RankTwoForms.Surf.IsTrue ((R.same f c).cl y).2 := by
  obtain ⟨a, plus, minus⟩ := t.nef
  have z : ((R.same f c).cl y).1 = 0 := funext fun i => by
    have k {ξ : C.SurfaceClass} (n : Nef ξ) : f.cl (R.N (1 - i)) ⬝ ξ ≤ C.H ⬝ ξ := by
      simpa only [f.proj_dot, f.cl_H, dot_comm ξ] using (f.nef_proj n).dot_le (R.isNull (1 - i)).le
    have h : f.cl (R.N (1 - i)) ⬝ C.H = C.H ⬝ C.H := by rw [← f.cl_H, f.dot_cl, dot_comm, (R.isNull _).degree]; simp
    replace plus := k plus; replace minus := k minus
    simp only [dot_add, dot_sub, dot_smul, h] at plus minus
    rw [same_fst, Pi.zero_apply]; linarith [t.prim]
  obtain ⟨ε, e, ample⟩ := R.ample
  have k {y : C.SurfaceClass} (n : Nef (a • C.H + y)) (z : ((R.same f c).cl y).1 = 0) : RankTwoForms.Surf.Nef (fun _ => |a| / ε, ((R.same f c).cl y).2) := by
    have : Nef ((|a| / ε) • (f.cl (R.N 0) + f.cl (R.N 1)) + y) := by
      convert (n.add (C.v.tower.nef_H.smul (sub_nonneg.2 (le_abs_self a)))).add ((f.nef ample).smul (t := |a| / ε) (by positivity)) using 1
      simp only [map_add, map_sub, map_smul, f.cl_H]
      match_scalars <;> field
    refine (congrArg RankTwoForms.Surf.Nef ?_).mp ((R.same f c).nef_cl.2 this)
    rw [map_add, map_smul, map_add, same_N, same_N]
    exact Prod.ext (funext fun i => by fin_cases i <;> simp [z]) (by simp)
  replace minus := k (sub_eq_add_neg _ y ▸ minus) (by simp [z])
  rw [map_neg] at minus
  exact ⟨z, _, k plus z, minus⟩

end SteinbergRankThree.Descent.Base.Ruling
