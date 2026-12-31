import Gln.GaussianModel.SteinbergForms.ConstantLabels.AdelicCriterion
import Gln.GaussianModel.MaassForms.Adelic.Measure.FundamentalDomain

noncomputable section

namespace SteinbergForms

open GaussianFoundations.Ideles Function

variable [Base] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] {S : Finset (Place F)} {Γ H : Type} [Group Γ] [Countable Γ]

theorem isAdelic_compHom [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] (f : Γ →* H) (u : H →* (Alg B (Away S))ˣ) (c : Continuous u) (inj : Injective u) (h : ∀ γ, ∃ δ, u (f γ) = Alg.unitOf _ δ) :
    @RamanujanBound.IsAdelic Γ H _ (.compHom _ f) _ :=
  let _ := MulAction.compHom H f
  have := Maass.Adelic.AdelicHaarMeasure.polish (G := H)
  isAdelic_of_mul (fun x => (u x).1) (Units.continuous_val.comp c).measurable (Units.val_injective.comp inj) fun γ =>
    let ⟨δ, e⟩ := h γ; ⟨δ, 1, fun x => show (u (f γ * x)).1 = _ by simp [e]⟩

instance isAdelic_SL1 : @RamanujanBound.IsAdelic (Gamma B) (NormOneGroup B (Away S)) _ (.compHom _ (NormOneGroup.of (B := B) (Away S))) _ :=
  isAdelic_compHom _ (Subgroup.subtype _) continuous_subtype_val Subtype.val_injective fun γ => ⟨γ, rfl⟩

theorem isAdelic_affine [MulAction Γ (NormOneGroup B (Away S) × Alg B (Away S))]
    (h : ∀ γ : Γ, ∃ (δ : Gamma B) (a b c d e : B), ∀ x : NormOneGroup B (Away S) × Alg B (Away S),
      γ • x = (NormOneGroup.of _ δ * x.1, Alg.of _ a * x.2 * Alg.of _ b + Alg.of _ c * x.1.1.1 + x.1⁻¹.1.1 * Alg.of _ d + Alg.of _ e)) :
    RamanujanBound.IsAdelic Γ (NormOneGroup B (Away S) × Alg B (Away S)) := by
  have := Maass.Adelic.AdelicHaarMeasure.polish (G := NormOneGroup B (Away S))
  have : SecondCountableTopology (Multiplicative (Alg B (Away S))) := inferInstanceAs (SecondCountableTopology (Alg B (Away S)))
  have : T2Space (Multiplicative (Alg B (Away S))) := inferInstanceAs (T2Space (Alg B (Away S)))
  have : PolishSpace (Alg B (Away S)) := Maass.Adelic.AdelicHaarMeasure.polish (G := Multiplicative (Alg B (Away S)))
  have m : Measurable fun g : NormOneGroup B (Away S) => g.1.1 := (Units.continuous_val.comp continuous_subtype_val).measurable
  refine isAdelic_of_sums (B := B) (S := S) ![(·.2), (·.1.1.1), (·.1⁻¹.1.1)] (fun i => ?_) (fun x y e => Prod.ext (NormOneGroup.ext (e 1)) (e 0)) fun γ i => ?_
  · fin_cases i; exacts [measurable_snd, m.comp measurable_fst, m.comp measurable_fst.inv]
  obtain ⟨δ, a, b, c, d, e, h⟩ := h γ
  fin_cases i
  exacts [⟨![a, c, 1], ![b, 1, d], e, by simp [h, Fin.sum_univ_three]⟩, ⟨![0, δ.1, 0], 1, 0, by simp [h, Fin.sum_univ_three]⟩,
    ⟨![0, 0, 1], fun _ => δ⁻¹.1.1, 0, by simp [-map_inv, -Units.val_inv_eq_inv_val, h, Fin.sum_univ_three, ← map_inv]⟩]

end SteinbergForms
