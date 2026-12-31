import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.Existence.Morphisms
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.Transfer.Main

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Filter

theorem Morphism.fixed {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] [Complete Ω] [Complete Ω'] {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Nonempty κ] {V : Variety Ω ι}
    {V' : Variety Ω' ι'} {l : κ → ι} {r σ X} (h : Morphism V V' l r σ) : (V.family.Rational fun _ => X) → V'.family.Rational fun _ => X.map σ.toPPoint := by
  simpa using (h.arrow 1 _ fun _ => rfl).rational (X := fun _ => X)

namespace Multi
variable (u : ℕ → ℕ) (A : Multi) {B : Multi} {n : ℕ}

@[irreducible] def pull (j : Fin n) : Arrow ((A.S j).V.family.scale u) (A.scaled u n) (Fun.value A.k j).sysMap _root_.id (j, ·) := (A.morphism_value j).arrow u _ fun _ => rfl

@[irreducible] def init (n) [NeZero n] : Arrow (A.scaled u n) (A.scaled u (n + 1)) (MultiSurfaceFunctions.init n A.k).sysMap _root_.id fun i => (i.1.castSucc, i.2) :=
  (A.morphism_init n).arrow u _ fun _ => rfl

@[irreducible] def front (n) [NeZero n] : Arrow (A.scaled u (n + 1)) ((A.upow (hyperfilter ℕ)).scaled u n) (MultiSurfaceFunctions.front n A.k).sysMap (fun i => (i.1.castSucc, i.2)) _root_.id :=
  (A.morphism_curryLast n).arrow u _ fun _ => rfl

variable {A}

@[irreducible] def IsSlice.arrow {f : A.Hom B} {j : Fin n} {σ} (h : IsSlice f j σ) (u) : Arrow (A.scaled u n) ((B.S j).V.family.scale u) (Sys.map σ.toPPoint) (j, ·) _root_.id :=
  h.morphism.arrow u _ fun _ => rfl

@[irreducible] def Hom.arrow (f : A.Hom B) (u n) [NeZero n] : Arrow (A.scaled u n) (B.scaled u n) f.sys _root_.id _root_.id := (f.morphism n).arrow u _ fun _ => rfl

@[irreducible] def _root_.RankTwoForms.Surf.IsChange.arrow {k k' : Lin} [Tensor k] [Tensor k'] [Complete k] [Complete k'] {S : Surf k} {T : Surf k'} {f} (h : S.IsChange T f) (u) :
    Arrow (S.V.family.scale u) (T.V.family.scale u) (Fun.map f).sysMap _root_.id _root_.id := h.morphism.arrow u _ fun _ => rfl

theorem Fixed.map [NeZero n] {X : Sys (MultiSurfaceFunctions n A.k)} (x : A.Fixed X) (f : A.Hom B) : B.Fixed (f.sys X) := (f.morphism n).fixed x

theorem fixed_value {j : Fin n} {X} (x : (A.S j).Fixed X) : A.Fixed ((Fun.value A.k j).sysMap X) := (A.morphism_value j).fixed x

theorem Fixed.init [NeZero n] {X : Sys (MultiSurfaceFunctions n A.k)} (x : A.Fixed X) : A.Fixed ((MultiSurfaceFunctions.init n A.k).sysMap X) := (A.morphism_init n).fixed x

end Multi
end RankTwoForms.Hybrid
