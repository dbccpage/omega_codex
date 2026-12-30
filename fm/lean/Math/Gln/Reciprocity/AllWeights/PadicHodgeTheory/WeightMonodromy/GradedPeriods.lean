import Gln.Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.BlockTriangularMatrices
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.PlacesOverEll.Conjugacy

noncomputable section

open PeriodRingTheory Matrix Filter Topology FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters.AtEll FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Automorphy.CMFields.Above

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {ℓ r : ℕ} [Fact ℓ.Prime] {x : WeilDeligneTheory.Pt} {M : CharactersWithLocalConditions.G → Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)} {V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P (PadicAlgCl ℓ) r}
  {e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ} {A : Matrix (Fin r) (Fin r) (PeriodRing ℓ)}

namespace Change

variable {lam μ : Fin r → ℕ} {X : Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)}

theorem grade_up : grade lam μ (up X) = up (grade lam μ X) := grade_map X (algebraMap (PadicAlgCl ℓ) (PeriodRing ℓ)).map_zero

theorem isTri_up (h : IsTri lam μ X) : IsTri lam μ (up X) := h.map (algebraMap (PadicAlgCl ℓ) (PeriodRing ℓ)).map_zero

theorem grade_left (hX : IsTri lam lam X) (hA : IsTri lam μ A) {f : PeriodRing ℓ → PeriodRing ℓ} (zero : f 0 = 0) :
    up (grade lam lam X) * (grade lam μ A).map f = grade lam μ (up X * A.map f) := by
  rw [(isTri_up hX).grade_mul (hA.map zero), grade_up, grade_map A zero]

theorem grade_right (hA : IsTri lam μ A) (hX : IsTri μ μ X) : grade lam μ (A * up X) = grade lam μ A * up (grade μ μ X) := by
  rw [hA.grade_mul (isTri_up hX), grade_up]

theorem grade_rel {Y : Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)} (hX : IsTri μ μ X) (hY : IsTri μ μ Y) {c : PadicAlgCl ℓ} (h : X * Y = c • (Y * X)) :
    grade μ μ X * grade μ μ Y = c • (grade μ μ Y * grade μ μ X) := by
  rw [← hX.grade_mul hY, ← hY.grade_mul hX, h, LinearMap.map_smul]

def gradedWeilDeligne (hρ : ∀ φ, IsTri μ μ (V.ρ φ)) (hN : IsTri μ μ V.N) : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P (PadicAlgCl ℓ) r where
  ρ :=
    { toFun φ := grade μ μ (V.ρ φ)
      map_one' := (congrArg (grade μ μ) V.ρ.map_one).trans grade_one
      map_mul' a b := (congrArg (grade μ μ) (V.ρ.map_mul a b)).trans ((hρ a).grade_mul (hρ b)) }
  N := grade μ μ V.N
  smooth := V.smooth.imp fun _ h => ⟨h.1, fun φ a b => (congrArg (grade μ μ) (h.2 φ a b)).trans grade_one⟩
  nil := V.nil.imp fun j zero => (hN.grade_pow j).symm.trans ((congrArg (grade μ μ) zero).trans (LinearMap.map_zero _))
  rel φ := grade_rel (hρ φ) hN (V.rel φ)

end Change

theorem periods_grade {lam μ : Fin r → ℕ} (tri : ∀ g, IsTri lam lam (M g)) (h : IsPeriodsOf M V e A) (hA : IsTri lam μ A)
    (hρ : ∀ φ, IsTri μ μ (V.ρ φ)) (hN : IsTri μ μ V.N)
    (free : ∀ η ∈ constants ℓ, value ℓ η = 1 → ∀ y : Fin r → PadicAlgCl ℓ, η • (grade lam μ A * up (replicateCol Unit y)) = 0 → y = 0) :
    ∃ V' : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P (PadicAlgCl ℓ) r, (∀ φ, V'.ρ φ = grade μ μ (V.ρ φ)) ∧ V'.N = grade μ μ V.N ∧
      IsPeriodsOf (fun g => grade lam lam (M g)) V' e (grade lam μ A) := by
  refine ⟨Change.gradedWeilDeligne hρ hN, fun _ => rfl, rfl, h.mem_iff, h.smooth.mono fun g k => ⟨k.1, ?_⟩, ?_, fun φ g j lifts degree => ?_, free⟩
  · exact (Change.grade_left (tri (Periods.restrict e g)) hA (_root_.map_zero (act g))).trans (congrArg (grade lam μ) k.2)
  · exact (grade_map A (der ℓ).map_zero).symm.trans ((congrArg (grade lam μ) h.der_eq).trans (Change.grade_right hA hN))
  · exact (Change.grade_left (tri (Periods.restrict e g)) hA (_root_.map_zero (weil j g))).trans
      ((congrArg (grade lam μ) (h.weil_eq φ g j lifts degree)).trans (Change.grade_right hA (hρ φ)))

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
