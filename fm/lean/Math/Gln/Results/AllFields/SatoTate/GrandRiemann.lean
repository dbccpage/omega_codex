import Gln.Results.AllFields.SatoTate.Weights
import Gln.Results.AllFields.SatoTate.Dual
import Gln.Results.AllFields.Lifts.Statement
import Gln.Results.AllFields.NonUnitaryPairs.GrandRiemannHypothesis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix Complex
open scoped Classical

noncomputable section
namespace SectionsAndComplements.Close.Gb
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model FunctorialLifts
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (Isob cf)
open AutomorphicRepresentation (Rep Fam)

variable {F : Type} [Field F] [NumberField F] {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec} (L : LocalCorrespondence.IsLocalLanglandsData a ε rec)
include L

theorem HasExponents.ex {k : Fld} [NumberField k] {σ : k ≃+* F} {n : ℕ} {ψ : Fam F n} {A ξ} (h : Has σ ψ A) : HasExponents rec ψ ξ → Finset.univ.val.map ξ = Gb.ex A := by
  rintro ⟨c, d, ρ, x, i, e⟩
  obtain ⟨φ, p, -⟩ := id i.1
  obtain ⟨pos, π, has, one⟩ := NonUnitaryPairs.lift σ L i fun j => (p j).2
  rw [e, h.unique inputs has, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨π₀, u, m⟩ := (one j).2.2.superset rfl
  have m := Multiset.mem_singleton.1 m
  rw [← m, ex_single u]
  exact congrArg (Multiset.replicate · _) (congrArg AutomorphicTensorProduct.CF.rk m).symm

omit L in
theorem exists_exponents {n : ℕ} {ψ : Fam F n} : Isobaric rec ψ .univ → ∃ ξ, HasExponents rec ψ ξ := by
  rintro ⟨c, d, ρ, x, rfl, -, i, -⟩
  refine ⟨fun b => x (finSigmaFinEquiv.symm b).1, c, d, ρ, x, i, ?_⟩
  rw [map_eq, finSigmaFinEquiv.symm.sum_comp fun b => ({x b.1} : Multiset ℝ), Fintype.sum_sigma]
  simp [Multiset.nsmul_singleton]

theorem grandRiemann_of (G : ∀ (s : ℕ) (E : Fin s → Type) [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)] (n : Fin s → ℕ),
    Representations F E n ∧ HolomorphicFunctoriality rec F E n ∧ Charts F E n) : Gb.GrandRiemann ε rec F := by
  refine ⟨fun _ _ => exists_exponents, fun s E _ _ _ n ψ iso => ?_⟩
  obtain ⟨R, T, ⟨C⟩, ch⟩ := G s E n
  obtain ⟨par, T⟩ := T ψ iso
  refine ⟨fun v => ⟨(par.fin v).1, fun ι o => ((par.fin v).2 ι o).1⟩, fun θ => (par.inf.2 θ).1, fun m r hol =>
    ⟨holomorphic_dual hol, ((R.algebraic m r).2 hol).2, (T m r hol).1, fun χ lift => ?_⟩⟩
  choose A hA using fun i => ((NonUnitaryPairs.forms (C.τ i) L).isobaric _ (ψ i)).2.1.1 (iso i)
  have rk (i) := ((NonUnitaryPairs.forms (C.τ i) L).unique _ _ _ (hA i)).1
  obtain ⟨S⟩ := (((BlockLifts.result.2.1 C.k s C.K C.le).2 A).1 n).2 rk
  obtain ⟨Y, hY, b⟩ := ((ch C m r).2 ψ A S χ hol hA).1 lift
  have line := (((T m r hol).2 χ).2.2 lift).1
  refine ⟨?_, fun ξ η hξ hη z g hg => ?_, fun x y hx hy => ?_, fun u => ?_, fun χ' => ⟨isLiftL_dual lift, fun lift' => ?_⟩⟩
  · obtain ⟨c, d, π, y, -, -, i, -⟩ := ((NonUnitaryPairs.forms C.σ L).isobaric _ χ).2.1.2 ⟨Y, hY⟩
    obtain ⟨φ, p, -⟩ := id i.1
    obtain ⟨e, ⟨P, mix⟩, -⟩ := NonUnitaryPairs.grandRiemann L m c d π χ y φ i fun j => (p j).2
    exact ⟨c, d, π, y, φ, P, i, (e _).2 subset_rfl, fun j => (p j).2, mix⟩
  · obtain ⟨g', e⟩ := C.Φ.surjective ⟨g, 1⟩
    have w := split_weights S C.le ((ch C m r).1.1 hol) b (fun i => (hξ i).ex L (hA i)) z g' (Subtype.ext (AlgEquiv.ext fun y => C.J.injective ((C.right g' y).symm.trans (by rw [e]; rfl)))) fun i u => by
      let t : Emb F (E i) := ⟨C.J.toRingHom.comp ((u.1 : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb).comp ((LocalLanglandsTheory.inc (C.K i)).comp (C.τ i).symm.toRingHom)), fun y => by
        obtain ⟨y, rfl⟩ := C.σ.surjective y
        show C.J (u.1 ((C.τ i).symm _)) = _
        rw [← C.comm, RingEquiv.symm_apply_apply, ← C.lies]
        exact congrArg C.J (u.2 y)⟩
      rw [← C.left g' i u t fun y => congrArg (fun y : C.K i => C.J (u.1 y)) ((C.τ i).symm_apply_apply y), e]
      exact hg i t
    rw [← hη.ex L hY, Multiset.map_map] at w
    rw [← e]
    exact w
  · have sub := (NonUnitaryPairs.isobaric_iff L hY).1 (line x y hx hy)
    exact ⟨line x y hx hy, _, NonUnitaryPairs.modulus L hY sub ▸ NonUnitaryPairs.riemann_of_has L hY sub⟩
  · have i := line 0 0 u fun z => by
      rw [show central 0 z = 1 from SemidirectProduct.ext (funext₂ fun _ _ => Units.ext (by simp [central])) rfl]
      simp
    refine ⟨i, if m = 0 then 0 else poles Y, ?_⟩
    rw [HasPoles]
    split_ifs with z
    · rfl
    · exact (s_global inputs (s_forms inputs) (s_local inputs (s_forms inputs)) a ε rec L C.k F C.σ m χ Y hY).2
        (((Growth.result.2.1 C.k).2 Y).2.2.1.2 ((NonUnitaryPairs.isobaric_iff L hY).1 i)) (Nat.pos_of_ne_zero z)
  · obtain ⟨χ₀, d⟩ := (models.2.2.1 F).2.1 m χ
    have c (χ) := ((ch C m (dual r)).2 ψ A S χ (holomorphic_dual hol) hA).1
    obtain ⟨Y₀, h₀, b₀⟩ := c χ₀ (isLiftL_dual lift d)
    obtain ⟨Y', h', b'⟩ := c χ' lift'
    obtain ⟨l⟩ := (grand_riemann_langlands_lFunctions_holds.2 C.k _ _ S.f fun j => ⟨C.le _, S.isSplitting.1 j⟩).2.1
    rw [((NonUnitaryPairs.factors L hY).dual χ'), ← h₀.unique inputs (((NonUnitaryPairs.factors L hY).dual χ₀).1 d), b₀.unique l b']
    exact h'

end SectionsAndComplements.Close.Gb
