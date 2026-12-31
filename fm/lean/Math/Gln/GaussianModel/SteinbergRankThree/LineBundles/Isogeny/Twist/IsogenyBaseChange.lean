import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Realisation.CopiesAlongMaps
namespace SteinbergRankThree.Isogeny

def Coeffs.point {E : Type*} [Ring E] (u : Coeffs E) (Q : Pt E) (f : Bool) : Pt E := (bif f then u.target else u.source) Q.x₀ Q.x₁

theorem Coeffs.point_map {E E' F : Type*} [Ring E] [Ring E'] [FunLike F E E'] [RingHomClass F E E'] (φ : F) (u : Coeffs E) (Q : Pt E) (f) :
    (u.point Q f).map φ = (u.map φ).point (Q.map φ) f := by cases f <;> ext <;> simp [point, source, target]

theorem Pt.forall_coords {E : Type*} {Q : Pt E} {p : E → Prop} : (∀ a ∈ Q.coords, p a) ↔ p Q.x₀ ∧ p Q.x₁ ∧ p Q.η := by simp [coords]

namespace Coeffs.IsIsogeny
open Isogeny.World
variable {E E' : Type} [Ring E] [Ring E'] {u : Coeffs E} {t : E}

theorem map (h : u.IsIsogeny t) (f : E →+* E') : (u.map f).IsIsogeny (f t) :=
  (isIsogeny_map ..).2 ⟨congrArg _ h.x_mul_y, congrArg _ h.y_mul_x, fun _ _ _ m _ n => congrArg _ (h.commute _ _ _ m _ n),
    Bool.forall_bool.2 ⟨congrArg _ h.source, congrArg _ h.target⟩⟩

theorem of_map {f : E →+* E'} (i : Function.Injective f) (h : (u.map f).IsIsogeny (f t)) : u.IsIsogeny t :=
  have j : Function.Injective (polyMap (ι := Unit) f) := fun a b e => by ext x; simpa [i.eq_iff] using congr(($e).coeff x)
  have ⟨a, b, c, d⟩ := (isIsogeny_map ..).1 h
  ⟨Matrix.map_injective i a, Matrix.map_injective i b, fun _ _ _ m _ n => j (c _ _ _ m _ n), j (d false), j (d true)⟩

end Coeffs.IsIsogeny

end SteinbergRankThree.Isogeny
