import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.Steps
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.JordanConjugacyClasses

set_option autoImplicit false

noncomputable section

open NumberField Filter Topology
open FontaineMazurTheory.SatoTate (IsMaximalCompact algebraicGroup cyclotomic cyclotomic_eq)

namespace MainClauses.ArithmeticGeometry.Name
open MainClauses.ArithmeticGeometry.SatoTateMaximalCompact

theorem s_big : St_generic → St_dense → St_near → St_big := by
  intro gen den near k _ n ℓ _ σ R K hK
  have L : NearLaws σ R := near k n ℓ σ R
  obtain ⟨N, cN, hN⟩ := L.group
  let P : AbsGaloisGroupOf k →* GL (Fin n) ℂ := (Matrix.GeneralLinearGroup.map σ.toRingHom).comp R
  let c : AbsGaloisGroupOf k →* ℂ :=
    { toFun g := σ.toRingHom (cyclotomic ℓ g)
      map_one' := by rw [cyclotomic_eq, map_one, inv_one, map_one]
      map_mul' a b := by rw [cyclotomic_eq, cyclotomic_eq, cyclotomic_eq, map_mul, mul_inv, map_mul] }
  obtain ⟨H, -, -, -, -, hH, aH, -⟩ := st_pairs zariskiClosureProperties_holds st_part (st_jordan zariskiClosureProperties_holds st_part) _ _ P c
  have hset : algebraicGroup σ.toRingHom R = H := Set.ext fun g => (hH g).symm
  have gd : IsGood H K := ((good _ H aH).2.1 K).1 (hset ▸ hK)
  have lies (x : GL (Fin n) ℂ) : LiesOver σ R Set.univ x ↔ x ∈ H := by rw [L.univ, hset]; rfl
  have above (x : GL (Fin n) ℂ) (hx : x ∈ H) : ∃ g, (x, g) ∈ N :=
    (L.point _ x (gen k).1.isCompact_univ ((lies x).2 hx)).imp fun g h => (hN x g).2 h.2
  obtain ⟨G, mem, cG, right, fits⟩ := Big.fibre (gen k).1 (gen k).2.2.2.2 cN gd.compact (den k ℓ).2
    (fun φ s => FontaineMazurTheory.SatoTate.IsUnitaryPart ((R φ).val.map σ) s.val) (by
      rintro φ ⟨v, a, f⟩
      obtain ⟨s, u, cj⟩ := Big.into aH gd (P φ)
      have ns := L.part v φ s a f u
      obtain ⟨h, hh, mK⟩ := cj ((lies s).1 (ns _ univ_mem))
      obtain ⟨η, hη⟩ := above h hh
      exact ⟨s, h, η, u, (hN s φ).2 ns, hη, mK⟩)
  refine ⟨G, fun x g => (mem x g).trans (hN x g), cG, fun x => (above x (gd.le x.2)).imp fun g h => (mem x g).2 h, right, fun v φ a f => ?_⟩
  obtain ⟨x, hx, y, hy, u⟩ := fits φ ⟨v, a, f⟩
  exact ⟨x, hx, y, (hN y 1).1 hy, u⟩

end MainClauses.ArithmeticGeometry.Name
