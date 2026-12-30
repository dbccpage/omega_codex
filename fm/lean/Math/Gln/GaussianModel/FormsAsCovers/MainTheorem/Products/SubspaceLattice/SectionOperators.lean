import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.FormulaCopies
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.EvenSites

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Products.Union Tests.Filtration
open Summit.Model (dim)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {e g : Point}

open GaussianFoundations Grand.Variety
open Model.Over (unspread unspread_mul)

section

variable {Y : X.Over} {M : Y.Mod H} {a b s : Deg H}

def spreadMap (u : M.obj a →ₗ[Y.Cᵐᵒᵖ] M.obj b) : (Model.Over.spread M).obj a →ₗ[Y.Cᵐᵒᵖ] (Model.Over.spread M).obj b :=
  ((ModuleCat.restrictScalars _).map (ModuleCat.ofHom u)).hom

def spreadShifted (u : Shifted M s) : Shifted (Model.Over.spread M) s := ⟨fun a b => spreadMap (u.app a b), by
  rintro a b _ _ rfl rfl x v
  refine congr($((GrMod.homMk (E := Model.Over.spread M) (F := (Model.Over.spread M).twist s)
    (fun a => (ModuleCat.restrictScalars _).map (ModuleCat.ofHom (u.app a (a + s)))) fun a b x m => ?_).comm a b x) v)
  obtain ⟨t, k, rfl⟩ := exists_of m
  refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
  have := unspread_mul M ((add_sub_add_right_eq_sub b a s).symm ▸ k) (spreadMap (u.app a _) v)
  rw [Model.Over.mul, Model.Over.mul, add_sub_add_right_eq_sub] at this
  exact (congrArg (u.app b _) (unspread_mul M k v)).trans ((u.comm rfl rfl _ (unspread M a v)).trans this.symm)⟩

end

namespace Stage

variable (E : Stage F)

abbrev spread : Stage F := ⟨E.Y, E.unit, fun n => Model.Over.spread (E.M n), E.pos, (E.isTame.plain · |>.spread), (E.isTame.regular · |>.spread),
  fun n ε p => (E.isTame.thick n ε p).imp fun _ => And.imp_right .spread, by simpa using E.isTame.bounded,
  let ⟨m, κ, p, h⟩ := E.isTame.tame; ⟨m, κ, p, h.mono fun _ k θ i => (k θ i).spread⟩, by simpa using E.isTame.linear⟩

def toSpread : Copy E E.spread where
  lim _ _ _ := .mk' spreadMap fun _ _ => rfl
  comp _ _ _ _ := rfl
  rank {n _ _ _ _ a b} u _ _ := congrArg (fun r : ENNReal => r.toReal / _) <| .symm <|
    Free.Rk_transport (MulSemiringAction.toRingEquiv 𝔖 (E.Y n).C regroup⁻¹) (AddEquiv.piCongrRight fun j => unspread (E.M n) (b j)) (fun _ _ => rfl)
      (fun x => (AddEquiv.piCongrRight fun i => unspread (E.M n) (a i)).surjective.exists.trans <| exists_congr fun v => by
        simp only [funext_iff, LinearMap.pi_apply, LinearMap.sum_apply]; rfl) fun _ => .rfl
  scalar {n a b φ} _ _ l := LinearMap.ext fun v =>
    ((unspread_mul (E.M n) (unit_mem _ l) v).trans (congrArg (Model.Over.mul (E.M n) a b · _) (Model.Over.toEven_central (Lat.unit _ φ)))).symm
  hom := spreadShifted
  app _ _ _ _ := rfl

def odd {a : ι → Deg H} (near : F.Near e a) {s : ∀ n, (E.Y n).Ring} (m : ∀ n, s n ∈ (E.Y n).all.sec (a n)) : E.spread.Endo e :=
  ⟨a, near, fun n => .ofHom (Model.Over.oddHom _ (m n))⟩

variable {E}

def Sub.spread (N : E.Sub) : E.spread.Sub := fun n => ⟨fun a => ⟨((N n).1 a).toAddSubmonoid.comap (unspread _ a).toAddMonoidHom, fun _ _ => ((N n).1 a).smul_mem _⟩, fun a b x v m => by
  induction x using DirectSum.Decomposition.inductionOn ((E.Y n).all.deg H) with
  | zero => rw [map_zero]; exact ((N n).1 b).zero_mem
  | add _ _ p q => rw [map_add]; exact ((N n).1 b).add_mem p q
  | @homogeneous g x =>
    by_cases e : g + a = b
    · obtain ⟨t, k, e⟩ := exists_of (show x.1 ∈ (E.Y n).all.deg H (b - a) by rw [← eq_sub_of_add_eq e]; exact x.2)
      rw [← e]; exact Set.mem_of_eq_of_mem (s := (N n).1 b) (unspread_mul _ k v) (GradedSubmodules.act_mem (N n) m _ _)
    · rw [GrMod.act_of_ne _ x.2 e]; exact ((N n).1 b).zero_mem⟩

theorem term_spread (a) (N A : E.Sub) : term a N.spread A.spread = term a N A :=
  funext fun n => congrArg (fun r : ENNReal => r.toReal / E.unit n)
    (Model.Over.Rk_spread (U := (N.spread n).1 (a n)) (V := (A.spread n).1 _) (U' := (N n).1 _) (V' := (A n).1 _) (fun _ => .rfl) fun _ => .rfl).symm

end Stage

end FormsAsCovers.Summit.Products.Lat
