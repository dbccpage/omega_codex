import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.Steps
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.UnitaryForm
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.GeometricRepresentations
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.Eigenvalues
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.UnitaryPart

set_option autoImplicit false

noncomputable section

open NumberField Filter Matrix
open FontaineMazurTheory.SatoTate (IsEquidistributed)

namespace MainClauses.ArithmeticGeometry.Name
open LocalLanglandsTheory MainClauses.ArithmeticGeometry.Param MainClauses.ArithmeticGeometry.Joint
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (Isob SphI)

namespace FrobeniusEquidistribution

theorem of_isConj {F K : Type} [Field F] [NumberField F] [Group K] [TopologicalSpace K] {x y : RamanujanSelberg.Pl F → K} (h : IsEquidistributed x)
    (e : ∀ᶠ v in cofinite, IsConj (x v) (y v)) : IsEquidistributed y := by
  obtain ⟨μ, haar, prob, mean⟩ := h
  refine ⟨μ, haar, prob, fun f hf inv => (mean f hf inv).congr (e.mono fun v c => ?_)⟩
  obtain ⟨g, hg⟩ := isConj_iff.1 c
  rw [← hg, inv]

variable {D : Datum} {k : Fld} [NumberField k] {n : ℕ}

theorem exists_sum (h : In D k) (ρ : Rep D k n) : ∃ B, IsParameter B ρ := by
  obtain ⟨e, he⟩ := (h.par.bijection n).sums
  exact ⟨_, (he _ ρ).1 (e.apply_symm_apply _)⟩

theorem isConj (h : In D k) {ρ : Rep D k n} {B : Isob k} (par : IsParameter B ρ) {v z z'} (s : SphI B v) (f : IsFrobenius v z) (f' : IsFrobenius v z') :
    IsConj (toImage ρ z) (toImage ρ z') := by
  obtain ⟨g, hg⟩ := isConj_iff.1 (h.classes Unit (fun _ => n) (fun _ => B) (fun _ => ρ) v z z' (fun _ => ⟨par, s⟩) f f')
  have m : g.val () ∈ image ρ := ((h.sums.joint Unit (fun _ => n) fun _ => ρ).2.1 ()).le ⟨g.val, g.2, rfl⟩
  exact isConj_iff.2 ⟨⟨_, m⟩, Subtype.ext (congrFun (congrArg Subtype.val hg) ())⟩

end FrobeniusEquidistribution

theorem satoTateEquidistribution_of_dense_exists : St_dense → St_exists → SatoTateEquidistribution := by
  intro dense ex k _ n ℓ _ σ R D c γ ρ K x z L
  have h := L.heads
  obtain ⟨y, classes, equi⟩ := (h.law k ℓ σ.toRingHom n R L.geometric).equidistributed K L.max
  have cl := ((dense k ℓ).1.and (SatoTateMaximalCompact.GeometricRepresentations₃.eventually_isUnramified L.geometric.2)).mono fun v e => classes v e.1 e.2
  have xy : ∀ᶠ v in cofinite, IsConj (y v) (x v) := (cl.and L.rep).mono fun v e => (e.1 _ (L.gal.frob v _ (L.frob v)) _).1 e.2
  obtain ⟨⟨A, B, τ, alg, mat, part, par⟩, tie⟩ := ex k n ℓ σ R D h L.geometric
  obtain ⟨B', par'⟩ := FrobeniusEquidistribution.exists_sum h ρ
  have s := h.sums.satake n B τ par
  have s' := h.sums.satake n B' ρ par'
  obtain ⟨B₀, one, norm, -⟩ := h.algebraic A alg
  have e : B' = B₀ := (one B').1 ⟨par'.unitary, ((part.2.and (s.1.and s'.1)).and (Eventually.and L.tied (tie A B τ c γ mat part par L.gal))).mono fun v e =>
    (s'.2 v _ e.1.2.2 (L.frob v)).symm.trans ((e.2.1 _ (L.frob v)).trans ((e.2.2 _ (L.frob v)).symm.trans ((s.2 v _ e.1.2.1 (L.frob v)).trans e.1.1)))⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 L.max.prop.2
  obtain ⟨u, b, hu⟩ := FrobeniusEquidistribution.exists_unitary K
  refine ⟨FrobeniusEquidistribution.of_isConj equi xy, ((h.sums.single n ρ).1 z L.frob).natural.2.2 ((h.sums.single n ρ).2 B' par' (e ▸ norm)),
    (cl.and (xy.and s'.1)).mono fun v e φ x' z' f r f' => ⟨e.2.1.symm.trans ((e.1 φ f x').1 r), FrobeniusEquidistribution.isConj h par' e.2.2 (L.frob v) f'⟩, u, b, hu,
    (L.rep.and L.tied).mono fun v ⟨⟨g, _, p⟩, t⟩ => .trans ?_ (t _ (L.frob v)).symm⟩
  have r := SatoTateMaximalCompact.Unitary.roots_part SatoTateMaximalCompact.st_part ((SatoTateMaximalCompact.isUnitaryPart_iff _ _).1 p)
  rw [SatoTateMaximalCompact.Unitary.charpoly_conj, charpoly_map, ← SatoTateMaximalCompact.Unitary.charpoly_conj b, ← hu] at r
  exact r

end MainClauses.ArithmeticGeometry.Name
