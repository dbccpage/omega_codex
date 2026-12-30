import Gln.Motives.AbelianVarieties.ClassicalResults.Assembly.MainTheorems.SecondHypotheses
import Gln.Motives.AbelianVarieties.ClassicalResults.Assembly.MainTheorems.Untwisting
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Algebraisation.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ProjectiveModels.Defs

namespace AbelianMotives.ClassicalResults₂
open ShtukaTheory.Abelian

theorem exists_good {g n d : ℕ} (h : n + 1 = d ^ g) : ∃ m : SiegelFamily.Par g n d, SiegelFamily.Good m := by
  classical
  let e : Fin (n + 1) ≃ (Fin g → Fin d) := Fintype.equivOfCardEq (by simp [h])
  refine ⟨(⟨fun i j => if i = j then Complex.I else 0, fun i j => if_congr eq_comm rfl rfl⟩, 0,
    Pi.basisFun ℂ (Fin g → Fin d) ∘ e), fun a ha => ?_, (Pi.basisFun ℂ _).linearIndependent.comp _ e.injective⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  have k (i : Fin g) : ∑ j, a i * (if i = j then Complex.I else 0).im * a j = a i * a i := by
    simp [apply_ite Complex.im]
  exact (Finset.sum_pos' (fun i _ => mul_self_nonneg (a i)) ⟨i, Finset.mem_univ _, mul_self_pos.2 hi⟩).trans_eq
    (Finset.sum_congr rfl fun i _ => (k i).symm)

theorem nonempty_complex_points (h₁ : SiegelFamily.SFrames) (h₂ : SiegelFamily.GoodLevelThreeParametersRealised) {ℓ : ℕ} [Fact ℓ.Prime] (W : VersalFamily.Witness ℓ 3) (g : ℕ) :
    Nonempty (SiegelFamily.Pts (W.family g)) := by
  obtain ⟨Φ, ⟨L⟩⟩ := h₁ ℓ g 3 _ _ _ (W.D g) (by decide) W.sign
  obtain ⟨m, hm⟩ := exists_good Φ.card
  exact ⟨(h₂ ℓ g 3 _ _ _ _ Φ (W.versal g) L rfl m hm).choose⟩

structure VersalFamilyProperties : Prop where
  witness : Nonempty (VersalFamily.Witness 2 3)
  basic : VersalFamily.HBasic 2
  weil : VersalFamily.WeilFrobeniusTheorems 2
  rigid : VersalFamily.HRigid 2
  pairing : VersalFamily.HPairing 2
  algebraic : VersalFamily.HAlgebraic 2

structure SiegelBaseProperties : Prop where
  frames : SiegelFamily.SFrames
  equations : SiegelFamily.SEquations
  fibres : SiegelFamily.SFibres
  add : SiegelFamily.SAdd
  torsion : SiegelFamily.STorsion
  smooth : SiegelFamily.StSmooth
  level : SiegelFamily.StLevel

theorem moduli_of (w : VersalFamilyProperties) (s : SiegelBaseProperties) (a : SiegelFamily.GoodLevelThreeParametersRealised) (c : Cv.CurvesHead 2) {W : VersalFamily.Witness 2 3}
    (m : MasserWustholz W) (l : CanonicalLifts W) : ∃ M : Moduli' 2, ∀ g, 0 < g → Curves.HasCurves' (M.family g) := by
  obtain ⟨bound, hb, hD⟩ := l
  have M (g) := (SiegelFamily.model_of s.frames s.equations s.fibres s.add s.torsion W (by decide) g).some
  have B (g) := w.basic 3 W g (by decide) (s.smooth 2 g 3 _ (M g))
  exact ⟨⟨W.family, fun _ => B _,
    fun hg => s.level 2 W.family _ 3 hg (M _) (nonempty_complex_points s.frames a W _) (B _) (w.pairing 3 W),
    fun hg => ⟨fun a b c e f k => w.weil 3 W _ _ _ _ _ _ a b c e f k, m _ hg⟩, w.rigid 3 W, w.pairing 3 W,
    fun K _ _ _ x _ hx => w.algebraic 3 W _ K x hx, bound, hb, hD⟩, fun g hg => c g _ _ _ (W.D g) hg W.sign⟩

theorem known₁_of (w : VersalFamilyProperties) (s : SiegelBaseProperties) (a : SiegelFamily.GoodLevelThreeParametersRealised) (c : Cv.CurvesHead 2)
    (t : MainClauses.AbelianCuspForms.Faltings → Hodge.HalfTwist 2) (K : Known₂') : Known₁ :=
  let ⟨_, m, l⟩ := K.witness
  ⟨K.faltings, untwist_of_halfTwist K.faltings (t K.faltings), moduli_of w s a c m l⟩

theorem abelianVarieties₂_of (w : VersalFamilyProperties) (s : SiegelBaseProperties) (a : SiegelFamily.GoodLevelThreeParametersRealised) (c : Cv.CurvesHead 2)
    (t : MainClauses.AbelianCuspForms.Faltings → Hodge.HalfTwist 2) (K : Known₂) :
    TheoremB 2 ∧ RationalSystemQuaternionicRealization ∧ NewformOccurs ∧ NewformQuaternion :=
  abelianVarieties₁ (known₁_of w s a c t (K.one w.witness))

end AbelianMotives.ClassicalResults₂
