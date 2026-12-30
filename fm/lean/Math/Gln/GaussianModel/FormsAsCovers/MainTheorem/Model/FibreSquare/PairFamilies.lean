import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.Main
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Line.CuspFormClass

namespace FormsAsCovers.Summit
open Grand Grand.Limit FormsAsCovers.Graph NumberField
open GaussianFoundations (Lin World)
open Twin (π)

variable {n : ℕ} [HasField n]

theorem _root_.FormsAsCovers.Graph.IsChains.twin {P β : Type} {d : ℕ} [Meets d P] {c : P → Chain n} (h : IsChains c) (b : P → β) (i) : IsChains fun x : Twin b => c (π i x) := by
  obtain ⟨k, C, l⟩ := h.bound
  refine ⟨fun _ => h.fixed _, fun φ => Twin.unit (h.unit φ) i, k, |C|, fun φ x => (l ..).trans ?_⟩
  have := majorant_pos (π i x); have := φ.gauge_nonneg k
  gcongr
  exacts [le_abs_self C, Finset.single_le_sum (f := fun i => majorant (π i x)) (fun _ _ => (majorant_pos _).le) (Finset.mem_univ i)]

namespace Total
variable {L : Lin} [World L] [Arith L] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {𝓖 : Grand.Setting L n} {𝓗 : Grand.Setting L (Graph.base n)}
  {S : Surface L n} (T : Total 𝓖 𝓗 S)

theorem isFamily_twin (i) : Infinity.True.IsFamily fun x : Twin T.under => (T.place (π i x)).1 :=
  ⟨T.places.chains.twin _ i, T.places.dets.twin _ i, T.good.imp fun _ => .imp_right fun h _ => h _⟩

theorem det_twin (x : Twin T.under) (i j) : (T.place (π i x)).1.det = (T.place (π j x)).1.det := congrArg Prod.fst (x.base i j)

theorem extra_twin (x : Twin T.under) (i j) : (T.place (π i x)).2 = (T.place (π j x)).2 := congrArg (·.2) (x.base i j :)

variable {T} (h : T.HasSquare) {b : Option Bool} (ne : b ≠ some true) (i j : Fin 2)
include ne

theorem HasSquare.emb_base {ι : Type} [Finite ι] (A : Lin.Sub _ ι) : (h.hom i).emb (T.source.𝓚.emb b A) = (h.hom j).emb (T.source.𝓚.emb b A) :=
  ((Square.linkSmall h.full i).same b A).trans (.trans (congrArg (fun c => h.counted.𝓚.emb ⟨b, c⟩ A) (funext fun e => (ne e).elim)) ((Square.linkSmall h.full j).same b A).symm)

theorem HasSquare.exp_base (ψ) : (h.hom i).exp (Pi.single b ψ) = (h.hom j).exp (Pi.single b ψ) := Square.expo_single_eq_of_ne (𝓖 := 𝓖) (𝓗 := 𝓗) (S := S) i j ne ψ

end Total
end FormsAsCovers.Summit
