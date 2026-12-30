import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.Assembly
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.Properties.Moduli

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Curves
open ShtukaTheory.Abelian ModJoin

variable {ℓ : ℕ} [Fact ℓ.Prime] {g : ℕ} {X : Family ℓ g}

theorem HasCurves'.raise (h : HasCurves' X) : HasCurves' (raise X) := fun x hx => by
  obtain ⟨P, S, hP⟩ := h x hx
  exact ⟨raisePatch P, {
    monic := S.monic
    unit h := S.unit h
    generic h := S.generic h
    reduces j h := S.reduces j (good h)
    congruent j ϖ h h' := S.congruent j ϖ (good h) (good h')
    parameter := S.parameter
    finite := S.finite
    analytic := S.analytic }, hP⟩

abbrev lowerPatch (P : Patch (raise X)) : Patch X :=
  { f := P.f, r := P.r, d := P.d, p₁ := P.p₁, tower := P.tower, δ := P.δ }

theorem standard_lower {P : Patch (raise X)} (S : P.Standard) : (lowerPatch P).Standard :=
  have good {p v x} (h : (lowerPatch P).Good p v x) : P.Good p v x := ⟨h.prime, h.large, h.mem, h.integral⟩
  { pos := S.pos
    large := le_of_raise S.large
    monic := S.monic
    unit := S.unit
    generic h := S.generic h
    reduces j h := S.reduces j (good h)
    congruent j ϖ h h' := S.congruent j ϖ (good h) (good h')
    parameter := S.parameter
    finite := S.finite
    analytic := S.analytic }

theorem hasCurves_of_raise (h : (raise X).HasCurves) : X.HasCurves := by
  refine top_le_iff.1 (h.ge.trans (sup_le_sup_left (Ideal.span_mono ?_) X.base))
  rintro _ ⟨P, S, e⟩
  exact ⟨lowerPatch P, standard_lower S, e⟩

theorem hasCurves_of_leaves (L : Leaves ℓ g) (B : Basic' X) (i : Family.Irreducible X) (w : Family.GalPairing X)
    (h : HasCurves' X) : X.HasCurves :=
  hasCurves_of_raise (hasCurvesOfShortList_holds ℓ g L _ (basic B i w) h.raise)

theorem moduli_of_all_leaves (L : ∀ g, Leaves ℓ g) (L3 : LGalPairing ℓ) (L4 : LRigid ℓ) (L5 : LMonodromy ℓ)
    (h : ∃ M : Moduli' ℓ, ∀ g, 0 < g → HasCurves' (M.family g)) : ∃ M : Moduli ℓ, M.Pairing ∧ M.HasCurves := by
  obtain ⟨M, hc⟩ := h
  exact moduli_of_leaves L3 L4 L5 ⟨M, fun g hg => hasCurves_of_leaves (L g) (M.basic hg) (L5 _ _ (M.level hg)).1
    (L3 _ _ hg (M.basic hg) M.pairing) (hc g hg)⟩

end AbelianMotives.ClassicalResults₂.Curves
