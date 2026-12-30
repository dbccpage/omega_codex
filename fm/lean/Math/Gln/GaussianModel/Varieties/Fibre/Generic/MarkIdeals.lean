import Gln.GaussianModel.Varieties.CycleClasses.Ideal

namespace GaussianVarieties.Fibre.Generic
open RamanujanBound MvPolynomial
open GaussianVarieties.Class (toRing)

variable {S T : Blocks} {Y Z : Variety Qbar}

theorem map_mark (e : Embedded Y S) (m : S.Mark) (u) : (m.ideal u).map e.reduce = ⨆ i, ((m i).ideal (u i)).map (aeval (e.system i).val) := by
  simp only [Blocks.Mark.ideal, Ideal.map_iSup, Ideal.map_mapₐ]; congr! 3; ext; simp [Embedded.system]

variable [e' : Embedded Y S]

theorem toRing_mem {I : Ideal (S.Poly Qbar)} {f} : toRing Y f ∈ I.map S.reduce ↔ f ∈ I.map e'.reduce := by
  simp only [Ideal.mem_map_iff_of_surjective _ e'.surjective, ← (toRing Y).injective.eq_iff, Class.toRing_reduce]
  exact Ideal.mem_map_iff_of_surjective S.reduce Ideal.Quotient.mk_surjective

set_option backward.isDefEq.respectTransparency false in
theorem mark_prod [e : Embedded Z T] (m : (S.prod T).Mark) (u) : (m.ideal u).map (Embedded.reduce (X := Y.prod Z)) =
    ((Blocks.Mark.ideal (S := S) (m <| .inl ·) (u <| .inl ·)).map e'.reduce).map (Y.fst Z).ring ⊔ ((Blocks.Mark.ideal (S := T) (m <| .inr ·) (u <| .inr ·)).map e.reduce).map (Y.snd Z).ring := by
  have {ι : Type} {f g : ι → (Y.prod Z).A} {I : Ideal (MvPolynomial ι Qbar)} (h : f = g) : I.map (aeval f) = I.map (aeval g) := h ▸ rfl
  rw [map_mark, iSup_sum]
  refine congrArg₂ (· ⊔ ·) (?_ : _ = Ideal.map (Y.fst Z).alg _) (?_ : _ = Ideal.map (Y.snd Z).alg _) <;> refine .trans ?_ (congrArg _ (map_mark ..)).symm <;>
    simp only [Ideal.map_iSup, Ideal.map_mapₐ, comp_aeval] <;>
    refine iSup_congr fun i => this (funext fun _ => aeval_X ..)

end GaussianVarieties.Fibre.Generic
