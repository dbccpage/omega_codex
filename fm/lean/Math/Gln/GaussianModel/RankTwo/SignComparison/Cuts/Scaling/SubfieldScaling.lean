import Gln.GaussianModel.RankTwo.SignComparison.Cuts.Scaling.HeightsAndClasses
import Gln.GaussianModel.RankTwo.SignComparison.Cuts.Scaling.ExactLineBundles
import Gln.GaussianModel.RankTwo.SignComparison.Twist.Scaling.StableHullDegrees

noncomputable section
namespace RankTwoForms.Same.Cuts.Dilation
open GaussianFoundations GaussianFoundations.Galois Maass Descent Points Surf

variable {Ω K : Lin} [Tensor Ω] [GaussianFoundations.Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {A B A' B' : Coeff S} {t : ℝ}

theorem scales {f f' : SitedFieldEmbedding S.const.lin K} (d : Dilation ⟨K, f⟩ ⟨K, f'⟩ t) (e : d.emb = .id _) : d.Scales := fun Z a Λ z p l => by
  have : Twist.Scale.Takes S f f' (.of t t) Z (d.sys Z) := ⟨z, d.over_sys z, fun {X Λ} x _ => by
    have o := toMap_eq_sysOver S f X ▸ (S.toMap f).over_sys x
    have w := o.mul z
    have le := (S.surf.map f).V.le
    rw [← show d.sys (sysOver S f X) = sysOver S f' ((S.act (.of t t)).sysMap X) by
      obtain ⟨N, A, rfl⟩ := X.exists_rep
      rw [SitedFieldEmbedding.sysMap_sys, sysOver_sys, sysOver_sys]
      exact (Sys.map_sys _ (fn_mem ⟨K, f⟩ N) (fn_mem ⟨K, f⟩ A)).trans (congrArg₂ _ (d.map_fn N) (d.map_fn A)), ← Sys.map_mul _ le o z]
    refine (Sys.hull_sys ..).trans (congrArg₂ _ (unnormalisedHull_emb d.map le (fun C => ⟨fun c => ?_, fun ⟨_, c, e⟩ => e ▸ d.const c⟩) (le w.source) w.kernel Λ)
      (d.map.exc_apply_apply (le w.source) w.kernel))
    obtain ⟨C, -, rfl⟩ := (S.surf.map f').const_eq.le c
    exact ⟨_, const_mem ⟨K, f⟩ C, (d.map_const C).trans (by rw [e]; rfl)⟩⟩
  have s (i) : (Member.of t t).scale i = t := by fin_cases i <;> simp [d.pos]
  simpa only [s] using this.hull_eq p l

variable {d : Dilation A B t} {d' : Dilation A' B' t} (a : A.Hom A') (b : B.Hom B') (comm : d'.emb.comp a.emb = b.emb.comp d.emb)
include comm

theorem sys_comm {X : Sys (Fun A.k)} (x : X.Over A.surf.V.const A.surf.V.field) :
    d'.sys (a.ground.change.toChange.sys X) = b.ground.change.toChange.sys (d.sys X) := by
  have e {X : (Fun A.k).Sub Unit} (x : A.surf.V.field X) : d'.map (a.ground.change.toChange X) = b.ground.change.toChange (d.map X) := by
    rw [IsChange.toChange_apply, IsChange.toChange_apply]
    refine ext_field (d'.map.comp ((Fun.map a.emb).toPartialFieldEmb _) fun _ _ _ => map_mem a) ((Fun.map b.emb).compPartialFieldEmb d.map) (fun _ _ X => ?_) (fun X => ?_) x
    · change d'.map (Fun.map a.emb _) = Fun.map b.emb (d.map _)
      simpa [d.map_const, d'.map_const] using congr($comm X)
    · change d'.map (Fun.map a.emb _) = Fun.map b.emb (d.map _)
      rw [Cuts.map_fn, d.map_fn, d'.map_fn, Cuts.map_fn]
  have n := A.surf.V.le x.source
  exact (Sys.map_sys _ (a.ground.change.toChange.field n) (a.ground.change.toChange.field x.kernel)).trans
    ((congrArg₂ _ (e n) (e x.kernel)).trans (Sys.map_sys b.ground.change.toChange.toPPoint (d.field n) (d.field x.kernel)).symm)

theorem Scales.down (h : d'.Scales) : d.Scales := fun X c Λ x p l => by
  have := d.pos
  rw [← a.ground.change.toChange.hull_eq x p l, ← h (a.ground.change.toChange.over_sys x) p l, sys_comm a b comm x,
    b.ground.change.toChange.hull_eq (d.over_sys x) (fun i => mul_pos d.pos (p i)) (by positivity)]

theorem Acts.prim_comm {g g'} (h : d.Acts g) (h' : d'.Acts g') (D) : g' (a.prim D) = b.prim (g D) := by
  refine Prim.induction (P := fun D => g' (a.prim D) = b.prim (g D)) (isClosed_eq (by fun_prop) (by fun_prop)) (fun X => ?_) (by simp +contextual) (by simp +contextual) D
  obtain ⟨X, (x : A.surf.Fixed X), e⟩ := range_cls.subset (Set.mem_range_self (f := A.surf.cls) X)
  have s := congrArg B'.surf.cls (sys_comm a b comm x.isOver)
  rw [IsChange.toChange_sys, IsChange.toChange_sys, (h' (a.ground.change.fixed x)).2, ← a.ground.change.cl_cls x, ← b.ground.change.cl_cls (h x).1, (h x).2, e] at s
  simpa [d.pos.ne'] using! congrArg Prod.snd s

end RankTwoForms.Same.Cuts.Dilation
