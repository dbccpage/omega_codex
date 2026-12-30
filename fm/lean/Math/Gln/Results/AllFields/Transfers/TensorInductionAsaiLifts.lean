import Gln.Results.AllFields.LHomomorphisms.HeckeCharacters

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix Complex

noncomputable section
namespace SectionsAndComplements.Close.Gq
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model FunctorialLifts LiftsAlongModels Twist
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentation (Fam)
open AutomorphicTensorProduct (Isob twI)

theorem a_tensor : A_models → A_tensor := by
  intro mo x ε rec H F _ _ K _ _ _ n m e ψ χ I he l
  obtain ⟨f, k, _, _, le, σ, σ', c⟩ := inputs.models.2.1 F K
  have T := LawsOfLifts.result.1.2.2.1.2.2.2.1 f k le
  have D {e : ℤˣ} (s : e = 1 ∨ Module.finrank F K = 2) : e = 1 ∨ f.relfinrank k = 2 := s.imp_right (degree le σ σ').trans
  have M {n m e B} {ψ : Fam K n} (b : Has σ' ψ B) (he) (χ : Fam F m) := (mo x ε rec H K k σ' n ψ B b).2.2 F f le σ e m χ c he
  have U {B Y} {ψ : Fam K n} (b : Has σ' ψ B) (t : Rest.TensorInduction₂.IsTensorInduction f e B Y) (χ : Fam F m) : IsAsaiLift e ψ χ ↔ Has σ χ Y :=
    (M b he χ).trans ⟨fun ⟨_, y, s⟩ => ((T e B).1 (D he)).unique s t ▸ y, fun y => ⟨Y, y, t⟩⟩
  obtain ⟨B, b, -⟩ := has_of H σ' I
  obtain ⟨Y, y, t⟩ := (M b he χ).1 l
  have P := ((T e B).2.2 Y t).2.2.2.2.1
  refine ⟨fun ψ' χ' d => ?_, fun n' m' e' ψ' χ' Z W I' he' l' z => ?_, fun η ξ ψ' χ' I' l' z => ?_⟩
  · exact (U ((dual_iff H b ψ').1 d) (LawsOfLifts.result.1.1.2.2.2.2.2.2.2.2.2.2.1.2 f k le e B Y t).1 χ').trans (dual_iff H y χ').symm
  · obtain ⟨B', b', -⟩ := has_of H σ' I'
    obtain ⟨Y', y', t'⟩ := (M b' he' χ').1 l'
    obtain ⟨Z₀, z₀, p⟩ := (tensor_iff_exists_isProduct H b b' Z).1 z
    have s : e * e' = 1 ∨ Module.finrank F K = 2 := he.elim (fun a => he'.imp_left fun a' => by rw [a, a', mul_one]) .inr
    exact (M z₀ s W).trans ((exists_congr fun W₀ => and_congr_right' (P e' B' Y' Z₀ (D s) t' p W₀)).trans (tensor_iff_exists_isProduct H y y' W).symm)
  · obtain ⟨η₀, b'⟩ := exists_hecke σ' H I'
    obtain ⟨Y', y', t'⟩ := (M b' (.inl rfl) ξ).1 l'
    obtain ⟨ξ₀, rfl⟩ := FunctorialOperations.exists_hecke (has_rank H y')
    have := (P 1 _ _ _ (D (by rwa [mul_one])) t' ((products k B).2.1 η₀) _).2 ((products f Y).2.1 ξ₀)
    rw [mul_one] at this
    exact (U ((one_iff H b b' ψ').1 z) this χ').trans (one_iff H y y' χ').symm

end SectionsAndComplements.Close.Gq
