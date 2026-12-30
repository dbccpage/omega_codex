import Gln.GaussianModel.SteinbergRankThree.Frobenius.Lattices.LatticeSums
import Gln.GaussianModel.SteinbergRankThree.Frobenius.Lattices.Transport

namespace SteinbergRankThree.Frobenius.Valuation
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField
noncomputable section

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓕 : Functions W σ} {𝒞 : 𝓕.Classes} {x : Prime W}
  (η : Valuation 𝒞 x)

protected def graded : Graded x.unif η.Metric (C := Cone 𝒞.V.Cl) 𝒞.H :=
  { graded 𝒞 x with
    isOpen := Metric.isOpen_stabilizer
    cls X := (graded 𝒞 x).cls X.base
    cls_mul X Y := (congrArg _ (map_mul ..)).trans ((graded 𝒞 x).cls_mul ..)
    nonneg X := (graded 𝒞 x).nonneg _
    cls_smul g X := (congrArg _ (Metric.base_smul g X)).trans ((graded 𝒞 x).cls_smul ..)
    nef := closure_mono (by rintro _ ⟨X, h⟩; exact ⟨η.plain X, by rwa [base_plain]⟩) (graded 𝒞 x).nef }

def calculus : Calculus x.unif η.Metric (C := Cone 𝒞.V.Cl) 𝒞.H where
  toGraded := η.graded
  Pair X Y w := Y.base = X.base ∧ ∀ g, w g = (g • Y).weight - (g • X).weight
  Enters := Metric.Enters
  pair_refl X := by simp
  pair_mul h k := ⟨by simp [h.1, k.1], fun g => by simp only [Pi.add_apply, h.2, k.2, smul_mul', Metric.weight_mul]; ring⟩
  pair_smul g h := by simp [h.1, h.2, mul_smul]
  pair_cls h := congrArg (graded 𝒞 x).cls h.1
  pair_weight {X Y _} h := funext h.2 ▸ Y.isWeight.sub X.isWeight
  exists_moved := by
    obtain ⟨X, g, h⟩ := η.exists_moved
    exact ⟨η.plain X.base, X, _, g, ⟨by simp, fun _ => rfl⟩, by simpa [← plain_smul, Metric.weight_plain]⟩
  enters_mono := Metric.Enters.mono
  transport l h e fin := (transport l (fun i => (h i).1) e fin).mono fun _ ⟨P, w₀, c, w, k⟩ => ⟨P, w₀, c, w, fun i =>
    let ⟨Y', b, k⟩ := k i; ⟨Y', _, ⟨b, fun _ => rfl⟩, by simpa only [(h i).2] using k⟩⟩
  glue {X _ _ _ _ _} h l d := (glue_all h.1 l d).mono fun m ⟨Y, e, k⟩ => ⟨Y, by
    show 𝒞.V.cls Y.base.1 = m • 𝒞.V.cls X.base.1
    rw [e, ← Nat.cast_smul_eq_nsmul ℝ]; exact Hodge.Variety.cls_pow X.base.good.finite m,
    fun g i => by
      have := k g
      simp only [Unif.scale_of_mem i, one_mul, ← h.2, mul_pow] at this ⊢
      exact this.imp (fun a w _ => a w _) fun a w _ => a w _⟩

theorem calculus_cls (X : η.Metric) : η.calculus.cls X = (graded 𝒞 x).cls X.base := rfl

theorem calculus_act : η.calculus.act = (graded 𝒞 x).act := rfl

theorem calculus_enters : η.calculus.Enters = Metric.Enters := rfl

end
end SteinbergRankThree.Frobenius.Valuation
