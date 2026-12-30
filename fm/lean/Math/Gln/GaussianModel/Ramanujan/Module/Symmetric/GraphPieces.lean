import Gln.GaussianModel.Ramanujan.Module.Symmetric.MonadPieces

noncomputable section
namespace RamanujanBound.Symmetric
open CategoryTheory MvPolynomial Axes Lines

variable {r : ℕ} {R : Type} [Ring R] (B : LinesMod r R) {a b c d : Fin r → ℤ} {t : Poly r} (w : Equiv.Perm (Fin r)) {M : (linesVar r).Mod}

open Classical in
def onGraph (a : Fin r → ℤ) (m : M) : Pairs r →ₗ[Poly r] M := graph w fun c => if c + a ∈ diag r then m else 0

open Classical in
theorem onGraph_second (h : t ∈ linesDeg r c) (m : M) : onGraph w a m (second t) = if c + a ∈ diag r then (perm w).ring t • m else 0 := by
  rw [onGraph, graph_second _ _ h, smul_ite, smul_zero]

def toGraph (e : (perm w).deg a + b = d) : B.obj d →ₗ[R] piece B (matched .univ w) a b where
  toFun m := ⟨onGraph w a (incl B d m), kills_graph w fun c => by
    classical exact if_congr (by rw [add_assoc, add_mem_cancel_left one_mem_diag]) rfl rfl, pairs_ext fun c t h => by
    rw [comp_second h, onGraph_second w h]
    split_ifs with k
    · rw [← perm_diag w k, map_add, add_assoc, e]
      exact (tot B).proj_of_mem ((tot B).smul_mem ((perm w).mem _ _ h) (incl_mem B m))
    · rfl⟩
  map_add' _ _ := Subtype.ext <| pairs_ext fun c t h => by
    simp only [Submodule.coe_add, LinearMap.add_apply, onGraph_second w h, map_add, smul_add, ite_add_ite, add_zero]
  map_smul' x _ := Subtype.ext <| pairs_ext fun c t h => by
    simp only [Submodule.coe_smul, LinearMap.smul_apply, onGraph_second w h, map_smul, smul_comm _ x, RingHom.id_apply, smul_ite, smul_zero]

theorem toGraph_val (e : (perm w).deg a + b = d) (m) : (toGraph B w e m).1 = onGraph w a (incl B d m) := rfl

theorem toGraph_bijective (e : (perm w).deg a + b = d) (k : Charted r (tot B)) : Function.Bijective (toGraph B w e) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun m z => incl_injective B d ?_, fun Φ => ?_⟩
  · rw [map_zero]
    refine k.eq_zero ((perm w).deg a) fun c h t m => ?_
    have := congr($z.1 (second ((perm w.symm).ring t)))
    rw [toGraph_val, onGraph_second w ((perm w.symm).mem _ _ m), ite_eq_left] at this
    · simpa [Prod.map_comp_map] using this
    · obtain ⟨n, h⟩ := h; exact ⟨n, funext fun i => by simpa using congrFun h (w i)⟩
  · obtain ⟨m, h⟩ := k.exists_smul Φ.2.1 a
    refine ⟨partOf B d m, Subtype.ext (.trans (pairs_ext fun c t l => ?_) Φ.2.2)⟩
    rw [toGraph_val, onGraph_second w l, comp_second l, incl_partOf]
    split_ifs with n
    · rw [h c n t l, ← perm_diag w n, map_add, add_assoc, e]; exact ((tot B).proj_add_smul ((perm w).mem _ _ l) ..).symm
    · rfl

variable (R a b) in
def graphMap : GrMod.restrictF _ _ _ (perm w).mem ⋙ GrMod.twistF _ _ (a + b ∘ w) ⟶ sub R (matched .univ w) a b where
  app B := GrMod.homMk (fun c => ModuleCat.ofHom (toGraph B w (d := (perm w).deg (c + (a + b ∘ w))) (by ext; simp [add_assoc]))) fun c d x h =>
    ModuleCat.hom_ext <| LinearMap.ext fun m => Subtype.ext <| .trans (pairs_ext fun g t l => by
      change onGraph w (d + a) (incl B _ ((B.restrict _ _ (perm w).mem).act _ _ x m)) _ = onGraph w (c + a) (incl B _ m) (second x * second t)
      rw [← map_mul, onGraph_second w l, onGraph_second w (SetLike.mul_mem_graded h l), B.restrict_act _ _ _ (by rwa [add_sub_add_right_eq_sub]),
        incl_act B ((perm w).mem _ _ h) (by rw [← map_add]; congr 1; abel), mul_comm x, map_mul, mul_smul, show d - c + g + (c + a) = g + (d + a) by abel])
      (sub_act B h _).symm
  naturality B B' f := GrMod.hom_ext fun c => ModuleCat.hom_ext <| LinearMap.ext fun m => Subtype.ext <| pairs_ext fun g t l => by
    change onGraph w (c + a) (incl B' _ (f.app _ m)) _ = (totMap f).hom (onGraph w (c + a) (incl B _ m) _)
    rw [onGraph_second w l, onGraph_second w l, ← totMap_incl]
    split_ifs; exacts [(map_smul _ _ _).symm, (map_zero _).symm]

theorem isIso_graphMap (k : Charted r (tot B)) : IsIso ((graphMap R a b w).app B) :=
  (GrMod.isIso_iff _).2 fun _ => (ConcreteCategory.isIso_iff_bijective _).2 (toGraph_bijective B w (by ext; simp [add_assoc]) k)

end RamanujanBound.Symmetric
