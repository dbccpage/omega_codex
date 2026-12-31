import Gln.GaussianModel.AllRanks.ModeratePlaces.NumberFieldShtukas
import Gln.GaussianModel.AllRanks.ShtukaField.ReflectionExchange

namespace FormsAsCovers.Graph
open GaussianFoundations Grand Filter Real
noncomputable section

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {I : Type*}

structure Imitates (a : (Fld n)ˣ) (l : Filter I) (x : I → InvertibleMatrixClass L) : Prop where
  mem (i) : (x i).Over (legField L n)
  near : ∀ ε > 0, ∀ᶠ i in l, ∀ t, ((x i).map (frob L t) / matrixClass (FarCycle.numAt (matrices L) (embeddingInAlgebraicClosure₂ n) a.1 (exp t))).Size (ε * exp t) ε

variable [NeZero n]

def anomalyExponent (a : (Fld n)ˣ) : Exponent n := ⟨(multGL n a)⁻¹ • Chain.origin n - Chain.origin n, by simp, by
  simp only [Test.sub_apply]; rw [MeasureTheory.integral_sub (Test.integrable _) (Test.integrable _), Test.integral_act]; simp⟩

theorem val_anomalyExponent (c : Chain n) (a) : c.val (anomalyExponent a) = c.fieldAnomaly a := by simp [anomalyExponent, Chain.fieldAnomaly]

theorem val_fmirror_anomalyExponent (c : Chain n) (a) : c.val (anomalyExponent a).exponentFieldMirror = c.fieldMirror.fieldAnomaly a := by rw [← c.fieldMirror_val, val_anomalyExponent]

end
end FormsAsCovers.Graph
