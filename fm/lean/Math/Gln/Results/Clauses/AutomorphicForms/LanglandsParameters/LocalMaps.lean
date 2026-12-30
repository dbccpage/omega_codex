import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.ArchimedeanPlaces

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.Param
open LocalLanglandsTheory AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc
open CharactersWithLocalConditions (Fld Gal)
open Transfer (Grp)
open Transfer.Global (mem weilAt)

variable {D : Datum} (B : Base D) (k : Fld) [NumberField k]
include B

theorem localMaps : LocalMaps D k := by
  refine ⟨fun p x => ⟨(B.weil.max p x).1, ?_⟩, B.weil.onto, B.weil.embAll k (inc k), fun x => ⟨gal_ι x, (mem B _).symm.trans (B.weil.real k (inc k) x)⟩⟩
  have W := fun σ : WW k (D.prime p x) => B.weil.inW k (inc k) _ p x σ _ (weilAt B σ.2)
  exact ⟨MonoidHom.mk' (fun g => ⟨D.loc p x g.1 g.2, (mem B _).1 ((W g.1).2 g.2)⟩) fun g g' => Subtype.ext (B.weil.mul p x g.1 g'.1 g.2 g'.2 (W g.1).1 (W g'.1).1),
    Topology.IsInducing.subtypeVal.continuousOn_iff.2 (Lift.loc_cont D k p x), fun g => ⟨rfl, B.weil.gal p x g.1 g.2 (W g.1).1⟩⟩

theorem on_loc {n : ℕ} (ρ : Rep D k n) (p x) {P} (e : P = D.prime p x) : IsUnitaryRepOnSubgroup ⊤ fun g : WW k P × SU2 => mat ρ (D.loc p x g.1 g.2) := by
  subst e
  have W := fun σ : WW k (D.prime p x) => B.weil.inW k (inc k) _ p x σ _ (weilAt B σ.2)
  exact (on_mat ρ).top (fun g => (mem B _).1 ((W g.1).2 g.2)) fun g g' => B.weil.mul p x g.1 g'.1 g.2 g'.2 (W g.1).1 (W g'.1).1

omit B in
theorem s_twoGroups : St_twoGroups := fun D D' B B' C C' K K' k _ => by
  refine ⟨localMaps B k, fun n m A A' ρ ρ' h h' => ?_⟩
  have a := (K k n A ρ).1 h
  have a' := (K' k m A' ρ').1 h'
  refine ⟨⟨fun e => ?_, fun e => ?_⟩, fun e x x' => ?_⟩
  · subst e
    exact (a.2.2.and a'.2.2).mono fun v u => ⟨_, u⟩
  · obtain ⟨R, r⟩ := (B.lawsA k).par A' a'.1
    refine ((B.lawsA k).inj _ _ _ _ _ _ a r).2 ((B.laws k (inc k)).unique _ _ _ _ a.2.1 r.2.1 ?_)
    filter_upwards [e, a'.2.2, r.2.2] with v ⟨b, u, u'⟩ s t
    refine ⟨b, u, fun p x σ j c w => (t p x σ j c w).trans ?_⟩
    obtain ⟨p', x', σ', w'⟩ := B'.weil.ex k (inc k) v (-j)
    exact (s p' x' σ' j 1 w').symm.trans (u' p' x' σ' j 1 w')
  · subst e
    have c := C k A n _ a
    have c' := C' k A m _ a'
    refine ⟨fun p e => (iso_iff (on_loc B k ρ p x rfl) (on_loc B' k ρ' p x' e)).2 fun g _ => ?_, fun e => ?_⟩
    · exact (c.fin p x g.2 g.1 g.1.2).trans ((congrArg (finiteParameterCharacter A · g.1 g.2) e).trans (c'.fin p x' g.2 g.1 ((congrArg (WW k) e).le g.1.2)).symm)
    have t (u) : (mat ρ (x⁻¹ * D.ι u * x)).trace = (mat ρ' (x'⁻¹ * D'.ι u * x')).trace := by rw [c.complex, c'.complex, e]
    have i : D.H (inc k) (x⁻¹ * D.j * x) ↔ D'.H (inc k) (x'⁻¹ * D'.j * x') := by rw [B.weil.real, B'.weil.real, e]
    by_cases j : D.H (inc k) (x⁻¹ * D.j * x)
    · have o := (mem B _).1 j
      have o' := (mem B' _).1 (i.1 j)
      refine iso_real (onReal_mat ρ o) (onReal_mat ρ' o') t fun u => (congrArg _ (mat_j ρ o u)).trans (.trans ?_ (congrArg _ (mat_j ρ' o' u)).symm)
      rw [c.real x u j, c'.real x' u (i.1 j), e]
    · obtain ⟨X, Y, b, b', f⟩ := (iso_iff (on_ι ρ x) (on_ι ρ' x')).2 fun u _ => t u
      refine ⟨X, Y, b, b', fun g => g.rec ?_ f⟩
      show mat ρ (x⁻¹ * D.j * x) * X = X * mat ρ' (x'⁻¹ * D'.j * x')
      rw [(on_mat ρ).off _ (mt (mem B _).2 j), (on_mat ρ').off _ (mt (mem B' _).2 (mt i.2 j)), Matrix.zero_mul, Matrix.mul_zero]

end MainClauses.ArithmeticGeometry.Param
