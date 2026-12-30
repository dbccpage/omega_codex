import Gln.Results.AllFields.Lifts.FinitePlacesOnModels
import Gln.Functoriality.Statements.AutomorphicForms.LocalGlobal.CompletionModels
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.InductionAndRestriction
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix Complex
open scoped Pointwise

noncomputable section
namespace SectionsAndComplements.Close.FunctorialLifts.FinitePlaceParameters
open LocalCorrespondence CharactersWithLocalConditions MainClauses.ArithmeticGeometry
open LocalLanglandsTheory (SU2)

variable {x y : LF} {n : ℕ}

theorem q_ne (x : LF) : (x.q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (mt Ideal.absNorm_eq_zero_iff.1 x.v.ne_bot)

def half (x : LF) : x.W →* ℂˣ := MonoidHom.toHomUnits ⟨⟨LF.nrm (1 / 2), by simp [LF.nrm, LF.deg]⟩, fun a b => by
  show LF.nrm (1 / 2) (a * b) = LF.nrm (1 / 2) a * LF.nrm (1 / 2) b
  unfold LF.nrm
  rw [← cpow_add _ _ (q_ne x), ← add_mul, ← Int.cast_add]
  rfl⟩

theorem half_sq (w : x.W) : (half x w : ℂ) * half x w = LF.nrm 1 w := by
  show LF.nrm (1 / 2) w * LF.nrm (1 / 2) w = _
  unfold LF.nrm
  rw [← cpow_add _ _ (q_ne x), ← mul_add, add_halves]

theorem nrm_ne (w : x.W) : LF.nrm 1 w ≠ 0 := half_sq w ▸ mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)

theorem jm_model_of_trace_eq (M : LocalFieldModel x) (V : WD x n) (μ : M.pt.W × SU2 →* GL (Fin n) ℂ) (ss : IsSemisimple μ) (tr : ∀ g, (μ g).val.trace = FunctorialOperations.character M.pt (M.par V) g.1 g.2.val) :
    IsJacobsonMorozovForm (LF.nrm (1 / 2)) V.ρ V.N fun g => μ (M.θ g.1, g.2) := by
  obtain ⟨b, X, h⟩ := jm (M.fl V) (WeilDeligneDictionary.WeilDeligneTransport.fl_isFSS M V) μ ss tr
  have o (c) : μ (1, c) = μ (M.θ 1, c) := by rw [map_one]
  refine ⟨b.imp fun _ e => ⟨e.1, fun c => (e.2 c).trans (o c)⟩, X, fun a ha e => ?_⟩
  obtain ⟨p, q⟩ := h a ha fun c => (e c).trans (o c).symm
  refine ⟨fun w z hz => ?_, q⟩
  rw [← WeilDeligneDictionary.WeilDeligneTransport.flat_rho_weilIso M V w]
  exact p (M.θ w) z (hz.trans (WeilDeligneDictionary.WeilDeligneTransport.nrm_eq M _ w).symm)

theorem pre {k : Fld} [NumberField k] {K : Type} [Field K] [NumberField K] (σ : k ≃+* K) (u : RamanujanSelberg.Pl K) :
    ∃ (c ι : _) (h : Pre (lf u) (WeilDeligneDictionary.ptOf σ u) c ι), WeilDeligneDictionary.Ext' σ (h.toModel₂ Fin0.dw3) ∧ ∀ a : k, ι a = algebraMap (lf u).K _ (algebraMap K _ (σ a)) := by
  obtain ⟨⟨_, c, tp, ι, alg, ind, _, _, _, _, _⟩, rfl, e⟩ := WeilDeligneDictionary.gMod Fin0.modelExistsAtPoint_holds k K σ u
  exact ⟨c, ι, ⟨tp, alg, ind⟩, e, fun a => (alg a).trans (congrArg _ (e a a rfl))⟩

theorem ext_of_pre {pt z : WeilDeligneTheory.Pt} {c c' ι ι'} {s : G} (hP : Pre x pt c ι) (hQ : Pre y z c' ι') (o : WeilDeligneTheory.Ov pt z s) : ∃ e : Ext x y, ∀ w, e.b (ι w) = ι' (s w) := by
  obtain ⟨f, hfc, hfin, hF⟩ := PointAboveExtension.ext_f (pt := o.mid) c hP.tp o.mid_le
  let f' : x.K →+* y.K := c'.toRingHom.comp f
  obtain ⟨b₀, hb₀⟩ := PointAboveExtension.ext_b f' ((RingHom.Finite.of_surjective _ c'.surjective).comp hfin)
  have cont : Continuous f' := hQ.tp.cont.comp hfc
  let ι₀ : Qb →+* x.Kb := b₀.symm.toRingHom.comp (ι'.comp s.toRingEquiv.toRingHom)
  have hι₀ (w) : b₀ (ι₀ w) = ι' (s w) := b₀.apply_symm_apply _
  have pre0 : Pre x pt c ι₀ := by
    refine ⟨hP.tp, fun a => b₀.injective ?_, fun w => ?_⟩
    · rw [hι₀, hb₀, mem_Gal.1 o.mem _ a.2, hQ.alg ⟨a, o.le a.2⟩]
      exact congrArg (fun b => algebraMap y.K y.Kb (c' b)) (hF.2 a ⟨a, o.le a.2⟩ rfl).symm
    · refine .trans ?_ (model_extension_aux_holds x y ⟨f', cont, b₀, hb₀⟩ (ι₀ w))
      refine .trans ?_ ((hQ.ind (s • w)).trans (Iff.of_eq (congrArg (spectralNorm y.K y.Kb · < 1) (hι₀ w).symm)))
      rw [o.eq, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_smul_smul]
  obtain ⟨t, ht⟩ := emb x ι ι₀
  obtain ⟨γ, hγ⟩ := (EpsilonInductivity.mem_D Fin0.dw1 pre0 t).1 (PointAboveExtension.dec_mem hP pre0 t ht)
  refine ⟨⟨f', cont, γ.symm.toRingEquiv.trans b₀, fun a => (congrArg b₀ (γ.symm.commutes a)).trans (hb₀ a)⟩, fun w => ?_⟩
  show b₀ (γ.symm (ι w)) = _
  rw [ht, hγ, γ.symm_apply_apply, hι₀]

end SectionsAndComplements.Close.FunctorialLifts.FinitePlaceParameters
