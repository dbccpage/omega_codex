import Gln.GaussianModel.RankTwo.SecondReduction.Series.ValuedEmbeddings.ExtensionToFibres
import Gln.GaussianModel.MaassForms.RichFields.SubspaceComparison

namespace RankTwoForms.Integers
open GaussianFoundations Maass

structure Commuting {K : Lin} [Tensor K] [ValuedField K] (S : Set Site) (P : Class K) : Prop where
  off : On Sᶜ ≤ P
  copy {ι : Type} [Finite ι] {X : K.Sub ι} {g : Equiv.Perm Site} : (∀ s ∈ S, g s = s) → P X → P (perm g X)
  rk_tens {ι κ : Type} [Finite ι] [Finite κ] {X : K.Res.Sub ι} {Y : K.Res.Sub κ} : P.fibres X → P.fibres Y → IndepOver S X Y → rk (X.tens Y) = rk X * rk Y

theorem Commuting.closure {K : Lin} [Tensor K] [ValuedField K] {S} {P : Class K} (h : Commuting S P) : Commuting S P.closure :=
  have l : P.closure.fibres ≤ P.fibres := Class.fibres_le P.closed_fibres fun ι _ _ x =>
    (P.closed_fibres ι).closure_subset (map_mem_closure ValuedField.red.continuous x fun _ => Class.fibres_red)
  ⟨h.off.trans P.le_closure, fun f x => map_mem_closure (perm _).continuous x fun _ => h.copy f, fun x y => h.rk_tens (l x) (l y)⟩

end RankTwoForms.Integers
