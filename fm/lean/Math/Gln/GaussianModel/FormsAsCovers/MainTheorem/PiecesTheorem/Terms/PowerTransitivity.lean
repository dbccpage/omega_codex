import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.FormulaCopies
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.Defs

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Products.Lat
open Grand.Limit Rough

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Lat.Frame ι X H} {E E' E'' : Lat.Stage F}

theorem pow_hom {a : Lat.Copy E E'} {b : Lat.Copy E' E''} {c : Lat.Copy E E''} (m : Mult ι) (h : ∀ {n s} (u : Shifted (E.M n) s), c.hom u = b.hom (a.hom u)) {n s} (u : Shifted ((E.pow m).M n) s) :
    (c.pow m).hom u = (b.pow m).hom ((a.pow m).hom u) := by
  have e (v : Fin (m.q n) → Fin (m.q n) → Shifted (E'.M n) s) (j i) : v j i = cells (slides v) j i := by
    have ext : ∀ {x y : Shifted (E'.M n) s}, x.app = y.app → x = y := by rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl
    refine ext (funext₂ fun a b => LinearMap.ext fun x => .symm ?_)
    exact (LinearMap.sum_apply ..).trans ((Fintype.sum_eq_single i fun k n => by simp [n]).trans (by simp))
  exact congrArg (fun v => (⟨(slides v).app, (slides v).comm⟩ : Shifted ((E''.pow m).M n) s))
    (funext₂ fun j i => (h (cells ⟨u.app, u.comm⟩ j i)).trans (congrArg b.hom (e (fun j i => a.hom (cells ⟨u.app, u.comm⟩ j i)) j i)))

theorem Presented.copy_twice {ν ν' : Mult ι} (p : Presented ((E.pow ν').pow ν)) (a : Lat.Copy E E') (b : Lat.Copy E' E'') :
    p.copy (((a.trans b).pow ν').pow ν) = (p.copy ((a.pow ν').pow ν)).copy ((b.pow ν').pow ν) := by
  simp only [Presented.copy, Lat.Copy.endo, pow_hom ν (pow_hom (a := a) (b := b) (c := a.trans b) ν' fun _ => rfl)]

end FormsAsCovers.Summit.Products.Lat
