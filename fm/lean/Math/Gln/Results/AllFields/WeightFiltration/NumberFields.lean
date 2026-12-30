import Gln.Results.AllFields.OpenVarieties.SpacesWithOperators
import Gln.Results.AllFields.Purity.Companions
import Gln.Results.Clauses.EtaleCohomology.Mixed.Filtrations

set_option autoImplicit false

open NumberField AlgebraicGeometry CategoryTheory Filter

namespace MainClauses.ArithmeticGeometry.FiniteType

open AutomorphicRepresentationsGL (plE)
open _root_.MainClauses.ArithmeticGeometry.Field (inputs st_galois)

open Along in
theorem weightFiltration (move : St_Move) (all : Mixed.St_All) (cont : Mixed.St_Cont) (gr : Mixed.St_Gr) (strict : Mixed.St_Strict) (cl : Mixed.St_Class)
    (un : Mixed.Unramified) (F : Type) [Field F] [NumberField F] (a ε rec) (L : LocalCorrespondence.IsLocalLanglandsData a ε rec) : WeightFiltration ε rec F := fun X f U hf => by
  obtain ⟨k, _, ⟨σ⟩⟩ := Field.exists_model F inputs
  obtain ⟨norm, -, -, ⟨θ, t⟩, rest⟩ := st_galois F k σ
  obtain ⟨-, prime, rep⟩ := rest θ t
  obtain ⟨c⟩ := Etale.nonempty_equiv k
  have hk := toModel σ hf
  have fin := (eventually_cofinite.1 (un k X _ U hk)).preimage (f := plE σ) (plE σ).injective.injOn
  refine ⟨fin.toFinset, fun ℓ _ i => ?_⟩
  have e := model_iso (f := f) move t U ℓ i
  have sq := e.elim fun e he => Mixed.filt.inj _ he e.injective
  choose b mixed using all k ℓ _ U hk
  have mat := (cont k ℓ _ U hk (fun i => (mixed i).1) i).2
  obtain ⟨W, hW, -⟩ := Mixed.filt.sq (cl k ℓ).1 sq (mixed i).2
  refine ⟨?_, fun r ρ h => ?_, W, fun ι => ⟨fun W' => ?_, fun w T r τ q h => ?_⟩⟩
  · obtain ⟨_, _, h, -⟩ := mat
    obtain ⟨r, R, h⟩ := ((Mixed.Gr.isRep h).sq sq).matrix
    obtain ⟨ρ, rfl⟩ := exists_comp θ R
    exact ⟨r, ρ, (matrix_iff θ).2 h⟩
  · have h := matrix_of_iso e ((matrix_iff θ).1 h)
    refine ⟨(rep ℓ r ρ).1.2 (continuous h mat), fun v good away 𝔓 max lies g hg => ?_⟩
    obtain ⟨g, rfl⟩ := θ.surjective g
    obtain ⟨𝔔, max', lies', iff⟩ := prime v 𝔓 max lies
    refine eq_one h ((not_not.1 (mt fin.mem_toFinset.2 good) ℓ i (mt ((norm v).2 ℓ).1 away)).2 𝔔 max' lies' g fun y => ?_)
    have := (iff g 1).1 (fun x => by rw [pow_one]; exact hg x) y
    rwa [pow_one] at this
  · refine (filtration_iff θ (fun w T => exists_congr fun r => ⟨fun ⟨τ, h, p⟩ => ?_, fun ⟨R, h, p⟩ => ?_⟩) W').trans ((strict.2 k ℓ _).2 W hW ι W')
    · exact ⟨_, (matrix_iff θ).1 h, ((rep ℓ r τ).2.1 ι w).1 p⟩
    · obtain ⟨τ, rfl⟩ := exists_comp θ R
      exact ⟨τ, (matrix_iff θ).2 h, ((rep ℓ r τ).2.1 ι w).2 p⟩
  · obtain ⟨T', q', mot⟩ := hW.2.2 w
    obtain ⟨φ, map, surj⟩ := Mixed.Gr.exists_map q' ((quotient_iff θ).1 q)
    obtain ⟨x, y⟩ := (gr k ℓ w _ ((cl k ℓ).1.sq (Mixed.filt.surj φ map surj) mot)).2 r _ c ι ((matrix_iff θ).1 h)
    exact Purity.st_pure a ε rec L F ℓ r ι τ w ((Field.geometric_iff st_galois t c).2 x.geometric) (((rep ℓ r τ).2.1 ι w).2 y)

end MainClauses.ArithmeticGeometry.FiniteType
