import Gln.Reciprocity.FontaineMazur.Model.Points.Centred
import Gln.Reciprocity.FontaineMazur.Model.Points.Height
import Gln.Reciprocity.FontaineMazur.Model.Points.Pairing
import Gln.Reciprocity.FontaineMazur.Ground.Product.Defs

noncomputable section

open Discrete ModP FiltrationCone EuclideanCone.Ultralimit

namespace FontaineMazurTheory.Model.ReceivesFamilies

variable {Λ : DepthSpace} {P : PrimeDepths Λ} {F : Type} [Field F] [NumberField F] {E : Bundle Λ}
  [E.IsNeutral] {V : FieldDepths P F} {X : FiltrationCone F} (π : ReceivesFamilies E V X.toAdelicModel)

theorem converges (x : X) [IsCentered x] : π.Converges x (π.point x) :=
  closure_minimal (by rintro _ ⟨_, mem⟩; exact (π.converges_of_mem mem).1) π.isClosed_converges_point
    (mem_closure_of_isCentered x)

@[simps] def toReceives : Receives E V X where
  point := π.point
  mean_eq x _ := (π.converges x).mean_eq.trans (mean_of_isCentered x)
  inner_eq x y _ _ := (π.converges x).inner_eq (π.converges y)
  dist_truncate x _ R := ((π.converges x).dist_eq ((π.converges x).truncate R)).le
  pairing_eq 𝔭 y x _ _ := (π.converges y).pairing_eq (π.converges x) 𝔭
  exists_near x _ L c lt := by
    obtain ⟨ξ, h, mem, lt⟩ := exists_add_mul_dist_lt lt
    obtain ⟨conv, le⟩ := π.converges_of_mem mem
    exact ⟨_, h, le, by rwa [conv.dist_eq (π.converges x)]⟩

theorem point_smul {g : LocalPerm} {e : Embedding E E}
    (lim : ∀ S S', π.Lim S S' → π.Lim (fun k => g • S k) (e.sub S')) (x : X) [IsCentered x] :
    π.point (g • x) = e.filt (π.point x) :=
  ((π.converges x).map (g := fun _ => IsValuedAction.toMetricLatticeHom _ g) (f := e.hom) lim).point_eq

omit [E.IsNeutral] in
theorem point_ofConst {y : X.M.Filtration} {y' : RealFiltration E.Sub}
    (lim : ∀ a, π.Lim (fun _ => y.step a) (y'.step a)) : π.point (ofConst _ y) = y' :=
  (Stepwise.converges_ofConst lim).point_eq

end FontaineMazurTheory.Model.ReceivesFamilies
