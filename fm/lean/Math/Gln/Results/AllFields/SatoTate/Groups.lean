import Gln.Results.AllFields.SatoTate.Reduction
import Gln.Results.Clauses.AutomorphicForms.Functoriality.IsobaricOperations

set_option autoImplicit false

open NumberField Filter

namespace SectionsAndComplements.Close.Gb
open LocalLanglandsTheory MainClauses.ArithmeticGeometry
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentationsGL (plE)
open AutomorphicTensorProduct (Isob CF satI cf)
open AutomorphicRepresentation (Fam)
open CompletedLFunctionResults (HasFrobeniusEigenvalues)
open Transfer (Grp)
open MainClauses.ArithmeticGeometry.Param (Rep)
open Model (Has)
open GeneralLinearForms.MainStatements₂.Sato2 (LawIn Moment)

variable {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec} {D : Datum} {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] {σ : k ≃+* F} {n : ℕ}

private theorem hasNonscalarInfinitesimalCharacter_iff {ψ : Fam F n} {π : CF k} (h : Has σ ψ {π}) : HasNonscalarInfinitesimalCharacter ψ ↔ Joint.HasNonscalarInfChar π := by
  have w (τ l u) : CompletedLFunctionResults.wt (ψ.inf τ) l u ≠ ⊥ ↔ (l, u) ∈ π.f.parameterAtEmbedding (τ.comp σ.toRingHom) := by
    have d := CompletedLFunctionTheory.dA CompletedLFunctionTheory.coord CompletedLFunctionTheory.coordW F τ n (ψ.inf τ)
    have i : ComplexEmbedding.IsReal τ ↔ (InfinitePlace.mk (τ.comp σ.toRingHom)).IsReal :=
      (ComplexEmbedding.isReal_comp_iff (f := σ)).symm.trans InfinitePlace.isReal_mk_iff.symm
    rw [← show BaseChangeAndInduction.pE {π} _ = π.f.parameterAtEmbedding _ from Multiset.singleton_bind _ _, ← Model.atEm_family Model.inputs.transfers.2.1]
    by_cases c : (InfinitePlace.mk (τ.comp σ.toRingHom)).IsReal
    · rw [AdmissibleField.In.atEm, dite_eq_left c]
      exact (d.1 (i.2 c) _ ((h.2 τ).1 c)).2.2 l u
    · exact (d.2 (mt i.1 c) _ ((h.2 τ).2 c)).2.2 l u
  simp only [Joint.HasNonscalarInfChar, LocalLanglandsTheory.Inf.inf_eq]
  refine ⟨fun ⟨τ, l, u, l', u', x, y, ne⟩ => ⟨τ.comp σ.toRingHom, _, Multiset.mem_map.2 ⟨_, (w τ l u).1 x, rfl⟩, _, Multiset.mem_map.2 ⟨_, (w τ l' u').1 y, rfl⟩, ne⟩,
    fun ⟨s, _, x, _, y, ne⟩ => ?_⟩
  obtain ⟨τ, rfl⟩ : ∃ τ : F →+* ℂ, τ.comp σ.toRingHom = s := ⟨s.comp σ.symm.toRingHom, RingHom.ext fun x => congrArg s (σ.symm_apply_apply x)⟩
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 x
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 y
  exact ⟨τ, a.1, a.2, c.1, c.2, (w τ _ _).2 ha, (w τ _ _).2 hc, ne⟩

section
variable (b : Base rec σ)
include b

private theorem lawIn_move {J : Type} [Fintype J] {n : J → ℕ} {α : J → RamanujanSelberg.Pl k → Multiset ℂ} {a : J → RamanujanSelberg.Pl F → Multiset ℂ} {Γ} (l : LawIn n α Γ)
    (e : ∀ i, α i ∘ plE σ =ᶠ[cofinite] a i) : LawIn n a Γ := by
  obtain ⟨c, g, s, d⟩ := l
  refine ⟨c, g ∘ plE σ, ?_, (b.laws _ g).1.2 d⟩
  filter_upwards [(Model.eventually_equiv (plE σ) _).2 s, eventually_all.2 e] with v s e i
  exact (s i).trans (e i)

private theorem moment_move {α : RamanujanSelberg.Pl k → Multiset ℂ} {a : RamanujanSelberg.Pl F → Multiset ℂ} {j m} (l : Moment α j m) (e : α ∘ plE σ =ᶠ[cofinite] a) : Moment a j m :=
  Law.Forms.hasMean_iff.2 ((Law.Forms.hasMean_iff.1 (((b.means _).1 m).2 l)).congr (e.mono fun _ e => congrArg (fun s : Multiset ℂ => (‖s.sum‖ : ℂ) ^ j) e))

private theorem exists_cusp {ψ : Fam F n} {ρ : Rep D k n} (p : IsParameter σ ψ ρ) (c : ψ.Cuspidal rec) : ∃ π : CF k, Has σ ψ {π} ∧ Param.IsParameter {π} ρ := by
  obtain ⟨A, e, p⟩ := p
  obtain ⟨π, rfl, -⟩ := (b.cuspidal n ψ A e).1 c
  exact ⟨π, e, p⟩

private theorem trivial_iff {η : Fam F 1} {χ : AutomorphicRepresentationsGL.Hecke k} (u : BaseChangeAndInduction.UH χ) (e : Has σ η (isobaricOfHecke χ)) : HasFrobeniusEigenvalues η (fun _ => {1}) ↔ χ.χ = 1 := by
  obtain ⟨ξ, c, -⟩ := Joint.exists_cusp_same (MainClauses.ArithmeticGeometry.cusp_form_definitions_comparison_holds.2 k) (LocalLanglandsTheory.Chars.unit_isobaricOfHecke u)
  exact (b.frob 1 η _ _ e).trans ((Model.eventually_equiv (plE σ) fun w => satI (isobaricOfHecke χ) w = {1}).trans
    ((eventually_congr ((Joint.same_roots c).mono fun v e => by rw [e])).trans (Joint.trivial_iff c).symm))

variable (loc : ∀ n (ψ : Fam F n) A, Has σ ψ A → Model.LocalFactors ε σ ψ A) {ψ ψ' : Fam F 2} {π π' : CF k} (h : Has σ ψ {π})
include loc h

omit b in
private theorem tensor_iff_twist_eq (h' : Has σ ψ' {π'}) {η : Fam F 1} {χ : AutomorphicRepresentationsGL.Hecke k} (e : Has σ η (isobaricOfHecke χ)) : ψ'.IsTensorFamily η ψ ↔ AutomorphicTensorProduct.twI χ {π'} = {π} := by
  have P := FunctorialOperations.products Model.inputs.pairs.1 k {π'}
  have t := P.2.1 χ
  refine ((loc 2 ψ' _ h').tensor 1 η _ ψ _ e h).trans ⟨fun s => (P.1 _).1.unique t ⟨s.1, s.2.1, s.2.2⟩, fun s => ?_⟩
  rw [s] at t
  exact ⟨t.1, t.2, t.3⟩

private theorem of_twist (h' : Has σ ψ' {π'}) {χ : AutomorphicRepresentationsGL.Hecke k} (t : Joint.IsTwist π π' χ) : ∃ η, Has σ η (isobaricOfHecke χ) ∧ IsTwist rec ψ ψ' η := by
  have x (A : Isob k) (n) (r : AutomorphicTensorProduct.rank A = n) : ∃ η : Fam F n, Has σ η A := r ▸ b.forms.exist A
  obtain ⟨η, e⟩ := x (isobaricOfHecke χ) 1 ((congrArg Multiset.sum (Multiset.map_singleton _ _)).trans (Multiset.sum_singleton _))
  exact ⟨η, e, (b.cuspidal 1 η _ e).2 ⟨_, rfl, LocalLanglandsTheory.Chars.unit_isobaricOfHecke t.1 _ (Multiset.mem_singleton_self _)⟩, (tensor_iff_twist_eq loc h h' e).2 t.2⟩

private theorem dihedral_iff : Dihedral rec ψ ↔ Joint.Dihedral π := by
  refine ⟨fun ⟨η, ne, ⟨P, c, u, r⟩, t⟩ => ?_, fun ⟨χ, ne, t⟩ => (of_twist b loc h h t).imp fun η e => ⟨mt (trivial_iff b t.1 e.1).1 ne, e.2⟩⟩
  obtain ⟨τ, s, -⟩ := (b.forms.bijection 1).2 P c
  have o := b.forms.cuspidal 1 one_pos τ P s
  obtain ⟨χ, u, rfl⟩ := LocalLanglandsTheory.Dict.rank_one τ (o.unitary.1 u)
  have e := (o.parameters η).1 r
  exact ⟨χ, mt (trivial_iff b u e).2 ne, u, (tensor_iff_twist_eq loc h h e).1 t⟩
end

theorem s_groups : St_groups := by
  intro b x ε rec L F _ _ k _ σ D h
  have b : Base rec σ := b x ε rec L F k σ
  have O := Joint.result.1.2.2.2.2 D h k
  have M := (GeneralLinearForms.MainStatements₂.theorem_and_complements_of_transfers Collection.Top.transfers).2
  have W := MainClauses.ArithmeticGeometry.cusp_form_definitions_comparison_holds.2 k
  have loc := Model.s_local Model.inputs (Model.s_forms Model.inputs) x ε rec L k F σ
  refine ⟨fun n ψ a ρ p c f u => ?_, fun J _ n ψ a ρ i p u c => ?_, fun ψ ρ p c u => ?_, fun J _ ψ ρ p u ap => ?_⟩
  · obtain ⟨π, e, p⟩ := exists_cusp b p c
    have f := (b.frob n ψ _ a e).1 f
    obtain ⟨Γ, law, s⟩ := Joint.lawIn_single O.sums p ((b.untwisted D _ ρ).1 u) .rfl
    exact s ▸ (M.free.sato.groups F Unit _ (fun _ => a) Γ () (lawIn_move b law fun _ => f) (moment_move b (Joint.square W M p.unitary) f)).named
  · obtain ⟨π, e, q⟩ := exists_cusp b (p i).1 c
    choose A s t using fun j => (p j).1
    exact M.free.sato.groups F J _ a _ i (lawIn_move b (Joint.lawIn_family O.sums t ((b.untwisted D _ _).1 u) fun _ => .rfl) fun j => (b.frob _ _ _ _ (s j)).1 (p j).2)
      (moment_move b (Joint.square W M q.unitary) ((b.frob _ _ _ _ e).1 (p i).2))
  · obtain ⟨π, e, p⟩ := exists_cusp b p c
    rw [hasNonscalarInfinitesimalCharacter_iff e, dihedral_iff b loc e]
    exact O.groups.two π ρ p ((b.untwisted D _ ρ).1 u)
  · choose π e q using fun i => exists_cusp b (p i).1 (p i).2.1
    exact O.groups.product J π ρ (fun i => ⟨q i, (hasNonscalarInfinitesimalCharacter_iff (e i)).1 (p i).2.2.1, mt (dihedral_iff b loc (e i)).2 (p i).2.2.2⟩) ((b.untwisted D _ _).1 u)
      fun i j ne ⟨χ, t⟩ => ap ne ((of_twist b loc (e i) (e j) t).imp fun _ => And.right)

end SectionsAndComplements.Close.Gb
