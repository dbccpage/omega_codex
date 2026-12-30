import Gln.GaussianModel.Foundations.Integers.Main
import Gln.GaussianModel.MaassForms.TwoLegs.FixedLeg.Defs
import Gln.GaussianModel.MaassForms.RichFields.Complement
import Gln.GaussianModel.MaassForms.RichFields.AmbientField
import Gln.GaussianModel.MaassForms.RichFields.Point

noncomputable section
namespace Maass.Reduction.Primes
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub
open Legs (CoverPoint)
variable {L Ω : Lin} [World L] [Tensor Ω] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {ι : Type} [Finite ι] {X Y : L.Sub ι} {x : CoverPoint N Ω}

variable (Θ) in
abbrev expr : Class L := Neutral.adjoin fun p : Equiv.Perm Site × ℝ => perm p.1 (Θ.A p.2)

variable (x) in
def Fills : Prop := ∀ ⦃ι : Type⦄ [Finite ι] ⦃X Y : L.Sub ι⦄, expr Θ X → Neutral Y → X ⊔ Y = ⊤ → x X ⊔ x Y = ⊤

theorem expr_le : expr Θ ≤ Θ.field.toClass := (Class.adjoin_le_span ..).trans (fieldOf_toClass _).ge

variable [HasCopies L] (h : Fills x)
include h

theorem Fills.le_const (m : Θ.field X) (n : Neutral Y) : rk (X ⊔ Y) ≤ rk (x X ⊔ x Y) := by
  obtain ⟨A, e, t⟩ := Class.closure_iff_seq.1 ((fieldOf_toClass Θ.A).le m)
  have k {K : Lin} [Ranked K] (Y : K.Sub ι) : Continuous fun X => rk (X ⊔ Y) := by fun_prop
  refine le_of_tendsto_of_tendsto' (((k Y).tendsto _).comp t)
    (((k _).tendsto _).comp (x.tendsto (.of_forall fun i => N.le (expr_le (e i))) (N.le m) t)) fun i => ?_
  obtain ⟨C, c : Neutral C, compl⟩ := (Integers.rich le_rfl).exists_isCompl (exchangeable_of_constants_le le_rfl (A i ⊔ Y))
  have top := h (e i) (Neutral.sup n c) (by rw [← sup_assoc, compl.sup_eq_top])
  rw [x.map_sup n c, ← sup_assoc] at top
  have a := rk_sup_add_inf (x (A i) ⊔ x Y) (x C)
  have b := rk_sup_add_inf (A i ⊔ Y) C
  simp only [top, compl.sup_eq_top, compl.inf_eq_bot, x.rk_const c, rk_top, rk_bot, Function.comp] at a b ⊢
  linarith [rk_nonneg ((x (A i) ⊔ x Y) ⊓ x C)]

theorem Fills.le_theta (a : Θ.field X) (b : Θ.field Y) : rk (X ⊔ Y) ≤ rk (x X ⊔ x Y) := by
  have n : Neutral (ker (.fst + .snd : Mat (ι ⊕ ι) ι) : L.Sub _) := by in_class
  have l := h.le_const (Θ.field.toClass.prod a b) n
  have r := x.rk_const n
  rw [x.map_comap _ (Class.bot _), x.map_bot] at l r
  rw [x.map_prod (N.le a) (N.le b)] at l
  have k {K : Lin} [Ranked K] (X Y : K.Sub ι) : rk (X ⊔ Y) = rk (X.prod Y ⊔ ker (.fst + .snd)) - rk (ker (.fst + .snd : Mat (ι ⊕ ι) ι) : K.Sub _) := by
    rw [Lin.Sub.sup_eq_map X]
    linarith [rk_exact (.fst + .snd) (X.prod Y), rk_sup_add_inf (X.prod Y) (ker (.fst + .snd))]
  linarith [k X Y, k (x X) (x Y)]

theorem Fills.exc_value_eq [Complete Ω] (a : N.field X) (b : N.field Y) : exc (x X) (x Y) = exc X Y := by
  obtain ⟨Ω', _, _, j, τ, e⟩ := N.facts.extend ((x.toPPoint.restrict N.le).toPartialFieldEmb fun _ _ _ _ => h.le_theta)
  obtain ⟨g, k⟩ := N.galExt.action.conjugate τ.toSitedFieldEmbedding.toPoint (x.toPPoint.push j).toPoint fun _ _ X m => (e (N.galExt.fixed_action.le m)).symm
  obtain ⟨X, rfl⟩ := N.field.exists_incl a
  obtain ⟨Y, rfl⟩ := N.field.exists_incl b
  simpa using congrArg₂ exc (k X) (k Y)

end Maass.Reduction.Primes
