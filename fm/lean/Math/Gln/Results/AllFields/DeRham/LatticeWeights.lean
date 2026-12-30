import Gln.Results.AllFields.DeRham.UnionDefs
import Gln.Results.AllFields.DeRham.GaloisStableLattice
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.Injectivity

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory UnitarySimilitudeShimura PadicHodge ReciprocityAllWeights.EtaleCohomologyOfVarieties ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

namespace MainClauses.ArithmeticGeometry.Mixed.Dr

attribute [local instance] MvPolynomial.gradedAlgebra in
theorem alpha_inj {p : ℕ} [Fact p.Prime] {N : ℕ} {X : Scheme.{0}} {f : X ⟶ Spec (.of ℤ_[p])}
    (e : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℤ_[p])) [IsClosedImmersion e] (he : e ≫ ProjSpace.π ℤ_[p] N = f)
    (fin : EtaleCohomologyTheory.AllFin p (bc f (φp p))) (k i : ℕ) {r : ℕ} (x : Fin r → EtaleCohomologyTheory.IntegralAdicCohomology p (bc f (φp p)) i) (li : LinearIndependent ℤ_[p] x) :
    ∃ m : ℕ, ∀ (n : ℕ) (b : Fin r → Ainf p), ∑ l, b l • alpha f k i n ((x l).1 n) = 0 → ∀ l, (p : Ainf p) ^ m * b l ∈ (AinfSetting p).J k n := by
  obtain rfl | hk := k.eq_zero_or_pos
  · exact ⟨0, fun n b _ l => Ideal.mem_sup_left (by rw [pow_zero, Ideal.one_eq_top]; trivial)⟩
  obtain ⟨c, hc⟩ := exists_top_class (p := p) N
  have := connectedSpace_projectiveSpace_baseChange (p := p) N
  exact alpha_inj_of he hk (smooth_proper_projectiveSpace ℤ_[p] N) fin hc x li

theorem overQp (stable : St_Stable) (fin : St_Fin) (model : St_Model) (weights : ∀ (p : ℕ) [Fact p.Prime], St_Weights p) : SimpleWeightsOverQp₂ := by
  intro p _ E f hf i
  have := (stable.proj f hf).isProper
  have : EtaleCohomologyTheory.IsQuasiCompactSeparated E := EtaleCohomologyTheory.IsQuasiCompactSeparated.of_hom f
  have all := fin p (PadicAlgCl p) _ (stable.bc f (algebraMap ℚ_[p] (PadicAlgCl p)) _ _ (IsPullback.of_hasPullback _ _) hf)
  obtain ⟨N, E₀, e, j, 𝒯, square, strata, cuts⟩ := model p f hf
  have := cuts.1
  have := EtaleCohomologyTheory.IsProj.isProper (show EtaleCohomologyTheory.IsProj (ProjSpace.π ℤ_[p] N) from (smooth_proper_projectiveSpace ℤ_[p] N).2)
  have wt := weights p _ 𝒯 e strata cuts
  have inj := alpha_inj e rfl
  generalize e ≫ ProjSpace.π ℤ_[p] N = f₀ at square wt inj
  obtain ⟨all₀, r, ρ, b, x, cont, hb, li, hx⟩ :=
    exists_basis_model f all square (IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] (PadicAlgCl p)).symm i
  exact ⟨r, ρ, b, cont, hb, fun k => SimpleWeightsOverQp.hasWeights_lat (wt k i) (fun g : PadicHodge.Γ p => galMap f₀ (φp p) (g : Qp p →+* Qp p)) ρ k x hx
    (alpha f₀ k i) (alpha_add f₀ k i) (alpha_smul f₀ k i) (alpha_act f₀ k i) (fun n _ ha => smul_eq_zero_of_mem f₀ k i n ha)
    (inj all₀ k i x li)⟩

end MainClauses.ArithmeticGeometry.Mixed.Dr
