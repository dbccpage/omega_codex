import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.EvenSystems
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.SpanningField

noncomputable section
namespace RankTwoForms.Change
open GaussianFoundations GaussianFoundations.Galois Maass Filter Bases

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {S : GenericSurface Ω} {V : Variety Ω' (Fin 2)} (e : Change S.variety V)

theorem sys_member (m) : e.sys (S.sys m) = Maass.sys ⊤ (e (S.member m)) := (Sys.map_sys _ trivial trivial).trans (by simp)

theorem product_eq (s) : product (fun m => e (S.member m)) s = e.sys (S.prod s) := by
  induction s using Multiset.induction with
  | empty => exact (Sys.map_one _).symm
  | cons m s h =>
    rw [S.prod_cons, show e.sys _ = e.sys _ * e.sys _ from Sys.map_mul _ S.variety.le (S.over_sys m) (S.over_prod s), ← h, sys_member]; simp [product]

def spanning : Spanning V.height S.entropy.choose where
  rich := V.rich
  member m := e (S.member m)
  generate := (SubField.adjoin_le.2 ⟨V.le, fun _ => e.field trivial⟩).antisymm <| e.generate (SubField.le_adjoin ..) fun _ _ _ x =>
    (e.restrict (F := S.const.adjoin S.member) le_top).mem_of_adjoin (fun _ c => SubField.adjoin_const (e.const c))
      (V.const.adjoin_self fun m => e (S.member m)) (S.generate.ge x)
  rk_member _ := (e.rk_eq trivial).trans S.rk_member
  exactly i m := have ⟨_, x, b, h⟩ := Height.exactly_sys.1 (S.spanning.exactly i m)
    ⟨_, rfl, e.field x, (e.bdl i x).2 b, (e.ht i x b).trans (h.trans (congrArg (fun r => m.scale i * (1 - r)) (e.rk_eq x).symm))⟩
  even ε p := eventually_all.2 fun i => by
    simpa only [mul_one, sys_member] using even_of_tilt (h := V.height) (i := i) (d := 1) (fun m => e.over_sys (S.over_sys m))
      (fun m _ z => (e.tilt_sys i (S.over_sys m) z).trans_le (((S.spanning.exactly i m).tilt_le (S.over_sys m).pos z).trans (by simp)))
      (fun δ d => by
        filter_upwards [S.le_tilt_formula S.formula_coord (by norm_num [S.rk_coord]) i d, eventually_ge_atTop 0] with Λ h z m
        exact (S.degree_coord ▸ h m).trans (e.tilt_sys i (S.over_sys m) (mul_nonneg z (m.pos i).le)).ge) p
  hull_mul s u Λ z := by simp only [product_eq, e.hull_sys (S.over_prod _) z]; exact S.spanning.hull_mul s u Λ z
  entropy s D K a b c d Λ z := by rw [product_eq, e.hull_sys (S.over_prod _) z]; exact S.spanning.entropy s D K a b c d Λ z

@[simp] theorem spanning_prod : e.spanning.prod = fun s => e.sys (S.prod s) := funext e.product_eq

end RankTwoForms.Change
