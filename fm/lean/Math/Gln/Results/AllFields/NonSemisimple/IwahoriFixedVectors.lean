import Gln.Results.AllFields.NonSemisimple.Steps
import Gln.Results.AllFields.WeilDeligne.Main
import Gln.Results.AllFields.RestrictedTensorProducts.Main
import Gln.Results.Clauses.NumberFields.ReciprocityModels.Hypotheses
import Gln.Results.Clauses.NumberFields.ReciprocityModels.CuspForms
import Gln.Functoriality.Statements.Assembly.LocalGlobal.RegularParameters
import Gln.Reciprocity.AllWeights.GaloisRepresentations.IwahoriSemistable.IwahoriFixedVectors

set_option autoImplicit false

open NumberField Matrix Filter

namespace SectionsAndComplements.Close.Gs
open LocalCorrespondence (LF lf LocalFieldModel)
open LocalCorrespondence.LF (deg)
open AutomorphicRepresentation (Fam Rep)
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Place
open SymmetricPowerDeduction.Loc (sup)

section
variable {x : LF} {n : ℕ} {U V W : LocalCorrespondence.WD x n}

theorem iso_symm (h : U.Iso V) : V.Iso U :=
  let ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  ((WeilDeligneDictionary.pIso x M n).1 _ _).2 (((WeilDeligneDictionary.pIso x M n).1 _ _).1 h).symm

theorem iso_trans (h : U.Iso V) (h' : V.Iso W) : U.Iso W :=
  let ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  ((WeilDeligneDictionary.pIso x M n).1 _ _).2 ((((WeilDeligneDictionary.pIso x M n).1 _ _).1 h).trans (((WeilDeligneDictionary.pIso x M n).1 _ _).1 h'))

theorem tr_iff (M : LocalFieldModel x) : U.tr = V.tr ↔ sup (M.par U) = sup (M.par V) := by
  rw [← LocalLanglandsCorrespondence.recs.paramChar_eq_iff_support_eq, (((WeilDeligneDictionary.flat x M).2 n).1 U).2.2.1, (((WeilDeligneDictionary.flat x M).2 n).1 V).2.2.1]
  refine ⟨congrArg _, fun e => funext fun w => ?_⟩
  have at_ (t : x.W → ℂ) : M.ch t (M.θ w) = t w := (dite_eq_left (M.θ w).2).trans (congrArg t (M.θ.symm_apply_apply w))
  rw [← at_ U.tr, e, at_]

theorem iso_tr (h : U.Iso V) : U.tr = V.tr :=
  let ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  (tr_iff M).2 (congrArg _ (((WeilDeligneDictionary.pIso x M n).1 _ _).1 h))

theorem iso_unr (h : U.Iso V) : U.Unr ↔ V.Unr := by
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  rw [(WeilDeligneDictionary.Fin1.pUnr x M n U).1, (WeilDeligneDictionary.Fin1.pUnr x M n V).1, ((WeilDeligneDictionary.pIso x M n).1 _ _).1 h]

theorem iso_of_unr (a : U.Unr) (b : V.Unr) (t : U.tr = V.tr) : U.Iso V := by
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  have e := (tr_iff M).1 t
  rw [AutomorphicRepresentationsGL.Lc.sup_unr ((WeilDeligneDictionary.Fin1.pUnr x M n U).1.1 a), AutomorphicRepresentationsGL.Lc.sup_unr ((WeilDeligneDictionary.Fin1.pUnr x M n V).1.1 b)] at e
  exact ((WeilDeligneDictionary.pIso x M n).1 _ _).2 e

theorem inv_congr (t : U.tr = V.tr) (h : U.inv = ⊤) : V.inv = ⊤ :=
  have i := (st_inertia st_flat x).2.1 n
  (i V).2 fun s d => by rw [← t, LocalCorrespondence.WD.tr, (i U).1.1 h s d]; simp

theorem roots_congr {G : Type} [Monoid G] {a b : G →* Matrix (Fin n) (Fin n) ℂ} (t : ∀ g, (a g).trace = (b g).trace) (g) :
    (a g).charpoly.roots = (b g).charpoly.roots :=
  AutomorphicRepresentationsGL.psum_inj fun k => by rw [← AutomorphicRepresentationsGL.tr_pow, ← AutomorphicRepresentationsGL.tr_pow, ← map_pow, ← map_pow, t]
end

theorem st_iwahori : St_iwahori := fun a ε rec L x n π => by
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  have good := (WeilDeligneDictionary.genericity_on_models x M n π).1
  rcases n.eq_zero_or_pos with rfl | pos
  · obtain ⟨y, y0⟩ := @exists_ne _ good.2.1 0
    exact iff_of_true ⟨y, y0, fun k _ => by rw [show k = 1 from Units.ext (Matrix.ext fun a => a.elim0), map_one]; rfl⟩ (Subsingleton.elim _ _)
  have map : (AutomorphicRepresentationsGL.Iw M.pt.v n).map (AutomorphicRepresentationsGL.Ld.gm M.c) = AutomorphicRepresentationsGL.Iw x.v n := by
    rw [AutomorphicRepresentationsGL.Iw, MonoidHom.map_closure]
    refine congrArg _ (Set.ext fun g => ?_)
    obtain ⟨g, rfl⟩ := AutomorphicRepresentationsGL.Ld.gm_surj (c := M.c) g
    have inj : Function.Injective (AutomorphicRepresentationsGL.Ld.gm M.c : AutomorphicComparison.GLv (Fin n) M.pt.v → _) := Function.LeftInverse.injective (AutomorphicRepresentationsGL.Ld.gm_gm (c := M.c.symm))
    rw [inj.mem_set_image]
    simp only [Set.mem_ofPred_eq, M.tp.map_mem_integralGL_iff₃, AutomorphicRepresentationsGL.Ld.gm_val, M.tp.nrm]
  have pull : AutomorphicRepresentationsGL.Fixes π.rp (AutomorphicRepresentationsGL.Iw x.v n) ↔ AutomorphicRepresentationsGL.Fixes (AutomorphicRepresentationsGL.Ld.pull M.c π.rp) (AutomorphicRepresentationsGL.Iw M.pt.v n) := by
    rw [← map]
    exact exists_congr fun y => and_congr_right fun _ => ⟨fun h k m => h _ ⟨k, m, rfl⟩, fun h _ ⟨k, m, e⟩ => e ▸ h k m⟩
  rw [pull, ReciprocityAllWeights.LocalGlobalCompatibility.Iwahori.fixes_iff (V := M.fl (rec x n π)) LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal pos (M.tp.good good) ((LocalCorrespondence.MOD_of_supercuspidalCorrespondenceExists LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal a ε rec L x M).2.2 n π),
    ((st_inertia st_flat x).2.1 n _).1, M.θ.surjective.forall]
  refine forall_congr' fun w => imp_congr ((st_flat x M _ rfl).2.2.1 w).2.symm ?_
  exact Eq.congr_left (congrArg (rec x n π).ρ (M.θ.symm_apply_apply w))

variable {a ε rec} (L : LocalCorrespondence.IsLocalLanglandsData a ε rec) {F : Type} [Field F] [NumberField F] {r : ℕ} {P : Rep F r} {φ ψ : Fam F r}
include L

theorem rec_loc (h : P.Rec rec φ) {v} {π : LocalCorrespondence.Irr (lf v) r} (l : P.Loc v π.π) : (rec _ _ π).Iso (φ.fin v) :=
  let ⟨π', l', i⟩ := h.1 v
  iso_trans ((L.2.2.inj _ _ _ _).1 (Model.inputs.checks.1 F r P v π π' l l')) i

theorem unr_ae (h : P.Rec rec φ) : ∀ᶠ v in cofinite, (φ.fin v).Unr := by
  obtain ⟨-, ⟨c, o⟩, all⟩ := (FlathDecomposition.result.2 F).1 r P
  obtain ⟨e, s⟩ := ((all c).2 o).1
  exact s.mono fun v s => (iso_unr (rec_loc L h (o.1 v))).1
    ((((WeilDeligneDictionary.main_of_supercuspidalCorrespondence LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal).2 a ε rec L).1 _ _ _).1.1 ⟨_, s.1, (s.2 _).2 ⟨1, (one_smul _ _).symm⟩⟩)

omit L in
theorem exists_rep {u} : Model.Isobaric rec ψ u → ∃ P : Rep F r, P.Rec rec ψ := by
  rintro ⟨s, m, σ, y, rfl, P, -, -, -, -, h⟩
  exact ⟨P, h⟩

omit L in
theorem matching_congr {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ} {ρ} (i : ∀ᶠ v in cofinite, (ψ.fin v).Iso (φ.fin v)) :
    Model.Matching ι ρ ψ → Model.Matching ι ρ φ := fun ⟨b, f, e⟩ =>
  ⟨b, (i.and f).mono fun _ h => ⟨(iso_unr h.1).1 h.2.1, fun Φ d => (roots_congr (congrFun (iso_tr h.1)) Φ).symm.trans (h.2.2 Φ d)⟩, e⟩

end SectionsAndComplements.Close.Gs
