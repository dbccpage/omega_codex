import Gln.Results.AllFields.OpenVarieties.SpacesWithOperators
import Gln.Results.AllFields.NormalCone.Statement

set_option autoImplicit false

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Filter

namespace MainClauses.ArithmeticGeometry.FiniteType

open _root_.MainClauses.ArithmeticGeometry.Field (inputs st_galois)

open Along in
theorem geometric (move : St_Move) (all : Mixed.St_All) (cont : Mixed.St_Cont) (un : Mixed.Unramified) (dR : Mixed.KisinDeRhamStatement)
    (F : Type) [Field F] [NumberField F] : Geometric F := fun X f U hf ℓ _ i r ρ h => by
  obtain ⟨k, _, ⟨σ⟩⟩ := Field.exists_model F inputs
  obtain ⟨θ, t⟩ := (st_galois F k σ).2.2.2.1
  obtain ⟨c⟩ := Etale.nonempty_equiv k
  have hk := toModel σ hf
  have h := matrix_of_iso (model_iso move t U ℓ i) ((matrix_iff θ).1 h)
  refine (Field.geometric_iff st_galois t c).2 ((PureGeometricRepresentations.st_geo k c ℓ r _).1.2
    ⟨continuous h (cont k ℓ _ U hk (fun i => (all k ℓ _ U hk i).elim fun _ x => x.1) i).2, ?_, dR k ℓ _ U hk i r _ c h⟩)
  refine ((eventually_cofinite.1 ((un k X _ U hk).and (FontaineMazurTheory.Checks.DeRhamExamples.eventually_notMem ℓ k))).image HeightOneSpectrum.asIdeal).subset
    fun 𝔭 ⟨𝔓, max, lies, g, hg, ne⟩ => ?_
  have : 𝔭.IsMaximal := lies.over ▸ Ideal.isMaximal_under_of_isIntegral_of_isMaximal 𝔓
  exact ⟨⟨𝔭, this.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField this (RingOfIntegers.not_isField k)⟩,
    fun ⟨x, away⟩ => ne (eq_one h ((x ℓ i away).2 𝔓 max lies g hg)), rfl⟩

end MainClauses.ArithmeticGeometry.FiniteType
