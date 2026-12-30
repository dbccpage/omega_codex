import Gln.GaussianModel.RankTwo.Automorphic.GeometricHypotheses
import Gln.GaussianModel.RankTwo.BaseField.Existence.Datum

namespace RankTwoForms
open NumberField Automorphic

instance nonempty_datum : Nonempty Datum := by
  have : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) := CyclotomicField.isCyclotomicExtension 3 ℚ
  have := IsCyclotomicExtension.Rat.isTotallyComplex (n := 3) (CyclotomicField 3 ℚ) (by norm_num)
  obtain ⟨-, -, -, h⟩ := Datum.induction (P := fun _ _ _ _ _ => Nonempty Datum) (fun D _ => ⟨D⟩) (CyclotomicField 3 ℚ)
    (Classical.arbitrary _) top_ne_bot
  exact h

open GaussianFoundations GaussianFoundations.Integers RayClassTheory in
def SettlesOver (D : Datum) : Prop := ∀ ⦃τ : Maass.Scale⦄ ⦃L₀ : Lin⦄ [World L₀] ⦃W : Maass.AllFields τ L₀⦄ (Γ : Ground W), D.Base (primeDiv W D.emb) →
  (Neutral : Class L₀).HasSwaps → Motives.HasReadings L₀ → Maass.HardSubspace₂.Separating (Neutral : Class L₀) →
    ∃ (L : Lin) (_ : World L) (_ : Integers.Large L) (φ : Ext L₀ L), φ.Keeps ∧ ∀ f : Statement.Eigenform D.F, Normalised f → f.level ∣ D.N →
      ∃ (Z : Flow) (N : Cover (Γ.map φ).Θ Z) (P : RayClassTheory.Part (primeDiv (W.map φ) D.emb) N) (ρ : P.S →ₜ* Matrix.unitaryGroup (Fin 2) ℂ),
        ∀ᶠ v in .cofinite, (ρ (P.Fr v)).1.trace = f.α v + f.β v

open Classical in
@[irreducible] noncomputable def datum : Datum := if ∀ D, FormsHaveCoverTraces D then epsilon (¬SettlesOver ·) else epsilon (¬FormsHaveCoverTraces ·)

theorem forall_settles (h : FormsHaveCoverTraces datum) (D) : FormsHaveCoverTraces D := by
  by_contra n
  exact Classical.epsilon_spec (p := (¬FormsHaveCoverTraces ·)) ⟨D, n⟩ (by rwa [datum, ite_eq_right fun k => n (k D)] at h)

theorem forall_settlesOver (h : FormsHaveCoverTraces datum) (k : SettlesOver datum) (D) : SettlesOver D := by
  by_contra n
  exact Classical.epsilon_spec (p := (¬SettlesOver ·)) ⟨D, n⟩ (by rwa [datum, ite_eq_left (forall_settles h)] at k)

end RankTwoForms
