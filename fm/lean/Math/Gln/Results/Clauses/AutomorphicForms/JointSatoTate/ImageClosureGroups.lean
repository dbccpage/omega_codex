import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.Steps
import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.CompactUnitaryGroups
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.HeckeCentralCharacters
import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.RealExponents
import Gln.Results.Clauses.LFunctions.RankinSelberg.RiemannHypothesis
import Gln.Results.Clauses.LFunctions.Poles.TateCharacter

set_option autoImplicit false

noncomputable section

open NumberField Filter Complex
open GeneralLinearForms.MainStatements₂ (CuspidalRep AllFieldsComplements Isobaric Equidistributed unitaryMatrixEigenvalues expImaginaryMul₂)
open GeneralLinearForms.MainStatements₂.Sato2 (LawIn UnitaryGroupProduct₃ Moment SatoTateGroupClassification)

namespace MainClauses.ArithmeticGeometry.Joint
open LocalLanglandsTheory MainClauses.ArithmeticGeometry.Param Dict
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob satI)
open Lift (U)

variable {D : Datum} {k : Fld} [NumberField k] {J : Type} [Fintype J]

section
variable (S : Sums D k)
include S

theorem classes {n : ℕ} {A : Isob k} {ρ : Rep D k n} (h : IsParameter A ρ) {z : RamanujanSelberg.Pl k → Transfer.Grp D k} (f : ∀ v, IsFrobenius v (z v)) : ∀ᶠ v in cofinite, unitaryMatrixEigenvalues (ρ (z v)) = satI A v :=
  (S.satake n A ρ h).1.mono fun v s => (S.satake n A ρ h).2 v _ s (f v)

theorem lawIn_family {n : J → ℕ} {A : J → Isob k} {ρ : ∀ i, Rep D k (n i)} (h : ∀ i, IsParameter (A i) (ρ i)) (u : Untwisted (family ρ)) {α : J → RamanujanSelberg.Pl k → Multiset ℂ}
    (e : ∀ i, satI (A i) =ᶠ[cofinite] α i) : LawIn n α (image (family ρ)) := by
  choose z f using S.frobenius
  have d := (S.joint J n ρ).1 z f
  refine ⟨d.compact, fun v => toImage (family ρ) (z v), eventually_all.2 fun i => ((classes S (h i) f).and (e i)).mono fun v a => ?_, d.natural.1.2 u⟩
  show unitaryMatrixEigenvalues (ρ i (z v)) = _
  exact a.1.trans a.2

theorem lawIn_single {n : ℕ} {A : Isob k} {ρ : Rep D k n} (h : IsParameter A ρ) (u : Untwisted ρ) {α : RamanujanSelberg.Pl k → Multiset ℂ} (e : satI A =ᶠ[cofinite] α) :
    ∃ Γ, LawIn (fun _ : Unit => n) (fun _ => α) Γ ∧ Γ.map (Pi.evalMonoidHom _ ()) = image ρ := by
  choose z f using S.frobenius
  have d := (S.single n ρ).1 z f
  have := d.compact
  exact lawIn_unit _ (d.natural.1.2 u) (((classes S h f).and e).mono fun v a => a.1.trans a.2)
end

theorem same_roots {π : CuspidalRep k} {A : Isob k} (h : Same {π} A) : satI A =ᶠ[cofinite] π.roots := h.2.mono fun v e => e.trans (roots_single π v)

theorem isTwist_iff (B : Base D) {π π' η : CuspidalRep k} {σ σ' : CF k} {χ : AutomorphicRepresentationsGL.Hecke k} (h : Same {π} {σ}) (h' : Same {π'} {σ'}) (c : Same {η} (isobaricOfHecke χ)) (u : BaseChangeAndInduction.UH χ) (one : η.n = 1)
    (M : AllFieldsComplements) : IsTwist σ σ' χ ↔ GeneralLinearForms.MainStatements₂.Sato2.IsTwist π π' η := by
  have w : ∀ᶠ v in cofinite, satI (AutomorphicTensorProduct.twI χ {σ'}) v = GeneralLinearForms.SatakeSystemBackground.ten (η.roots v) (π'.roots v) := by
    filter_upwards [((B.chars B.prerequisites₃).1 k χ _ u h'.1).2.2.2.1, same_roots h', same_roots c, character M one] with v a b d ⟨z, _, e⟩
    rw [a, b, d, e, GeneralLinearForms.SatakeSystemBackground.ten, AutomorphicTensorProduct.tens, Multiset.singleton_bind]
    simp only [Multiset.map_singleton, Multiset.bind_singleton, mul_comm]
  refine ⟨fun t => ⟨one, ?_⟩, fun t => ⟨u, isobaric_unique ?_⟩⟩
  · rw [t.2] at w
    exact ((same_roots h).and w).mono fun v a => a.1.symm.trans a.2
  · filter_upwards [w, t.2, same_roots h] with v a b d
    rw [a, d, b]

theorem trivial_iff {η : CuspidalRep k} {χ : AutomorphicRepresentationsGL.Hecke k} (c : Same {η} (isobaricOfHecke χ)) : χ.χ = 1 ↔ ∀ᶠ v in cofinite, η.roots v = {1} := by
  have s (v) : satI (isobaricOfHecke (AutomorphicRepresentationsGL.Hecke.one k)) v = {1} := by
    have s : satI {normPower k 0} v = _ := (Multiset.singleton_bind _ _).trans (LFunctionPoles.sat_normPower LocalLanglandsTheory.compatibilityPrerequisites_holds.inn.glob _ v).2
    rwa [normPower, LFunctionPoles.twist_zero, neg_zero, cpow_zero] at s
  refine ⟨fun e => ?_, fun e => ?_⟩
  · obtain rfl : χ = AutomorphicRepresentationsGL.Hecke.one k := by
      obtain ⟨χ, _, _⟩ := χ
      obtain rfl : χ = 1 := e
      rfl
    exact (same_roots c).mono fun v a => a.symm.trans (s v)
  · rw [Chars.one1_injective (isobaric_unique (B := isobaricOfHecke (AutomorphicRepresentationsGL.Hecke.one k)) (((same_roots c).and e).mono fun v a => a.1.trans (a.2.trans (s v).symm)))]
    rfl

section
variable (W : Dict.OverField k)
include W

theorem exists_cusp_same {σ : CF k} (u : AutomorphicTensorProduct.Unit {σ}) : ∃ π : CuspidalRep k, Same {π} {σ} ∧ π.n = σ.rk ∧ (π.HasDistinctExponents ↔ HasNonscalarInfChar σ) := by
  obtain ⟨P, h, -⟩ := W.bijection.2 _ u
  obtain ⟨π, rfl⟩ := Multiset.card_eq_one.1 (Multiset.card_eq_card_of_rel ((W.members _ _).1 h))
  have o := W.isobaric _ _ h
  have e (τ) : σ.f.inf τ = π.exponents τ := by simpa [isobaricInfinityType₂, Isobaric.exponents] using o.exponents τ
  exact ⟨π, h, by simpa [AutomorphicTensorProduct.rank, Isobaric.rank] using o.rank.symm, by simp only [HasNonscalarInfChar, CuspidalRep.HasDistinctExponents, e]⟩

theorem exists_character {η : CuspidalRep k} (one : η.n = 1) : ∃ χ, BaseChangeAndInduction.UH χ ∧ Same {η} (isobaricOfHecke χ) := by
  obtain ⟨A, h, -⟩ := W.bijection.1 {η}
  obtain ⟨χ, u, rfl⟩ := Chars.exists_hecke h.1 (by simpa [Isobaric.rank, one] using (W.isobaric _ _ h).rank.symm)
  exact ⟨χ, u, h⟩

theorem dihedral_iff (B : Base D) (M : AllFieldsComplements) {π : CuspidalRep k} {σ : CF k} (h : Same {π} {σ}) : Dihedral σ ↔ GeneralLinearForms.MainStatements₂.Sato2.Dihedral π := by
  refine ⟨fun ⟨χ, ne, t⟩ => ?_, fun ⟨η, ne, t⟩ => ?_⟩
  · obtain ⟨η, c, one, -⟩ := exists_cusp_same W ((B.chars B.prerequisites₃).1 k χ _ t.1 h.1).1
    exact ⟨η, not_eventually.1 (mt (trivial_iff c).2 ne), (isTwist_iff B h h c t.1 one M).1 t⟩
  · obtain ⟨χ, u, c⟩ := exists_character W t.1
    exact ⟨χ, mt (trivial_iff c).1 (not_eventually.2 ne), (isTwist_iff B h h c u t.1 M).2 t⟩

theorem square (M : AllFieldsComplements) {σ : CF k} (u : AutomorphicTensorProduct.Unit {σ}) : Moment (satI {σ}) 2 1 := by
  obtain ⟨π, h, -⟩ := exists_cusp_same W u
  have := (M.fields k).sato.square π 0
  rw [twist_zero] at this
  exact Law.Forms.hasMean_iff.2 ((Law.Forms.hasMean_iff.1 this).congr ((same_roots h).mono fun v e => by rw [e]))
end

theorem contains (M : AllFieldsComplements) (full : St_full) (π : J → CuspidalRep k) (h : ∀ i, (π i).n = 2 ∧ (π i).HasDistinctExponents ∧ ¬GeneralLinearForms.MainStatements₂.Sato2.Dihedral (π i))
    (apart : Pairwise fun i j => ¬∃ η, GeneralLinearForms.MainStatements₂.Sato2.IsTwist (π i) (π j) η) {Γ} (law : LawIn (fun _ => 2) (fun i => (π i).roots) Γ) :
    ∀ s : UnitaryGroupProduct₃ fun _ : J => 2, (∀ i, (s i).val.det = 1) → s ∈ Γ := by
  have R := M.free.sato.rankTwo k
  obtain ⟨t, Γ', -, law', c⟩ := R.law J π fun i => (h i).1
  refine full k J _ _ Γ Γ' law law' (.of_forall fun v i => ?_) (c (fun i => ⟨R.fourth _ (h i).1 (h i).2.2, ((M.fields k).sato.spread _).2 (h i).2.1⟩)
    fun i j ne => R.apart _ _ (h i).1 (h j).1 (h i).2.2 (apart ne)).1
  rw [GeneralLinearForms.MainStatements₂.Sato2.twist, Multiset.sum_map_mul_left (f := fun x => x), Multiset.map_id', norm_mul, expImaginaryMul₂, norm_exp_ofReal_mul_I, one_mul]

theorem s_groups (G : GlobalCorrespondence) (W : AutomorphicFormDictionary) (M : AllFieldsComplements) : St_groups := fun full D h k _ S => by
  have B := Pairs.base h
  have W := W.2 k
  have rank {σ : CF k} {ρ : Rep D k 2} (a : IsParameter {σ} ρ) : σ.rk = 2 := by simpa [AutomorphicTensorProduct.rank] using ((G.2.2 D h k).bijection 2).rank _ ρ a
  refine ⟨fun n σ ρ a u => ?_, fun J _ n A ρ i a u c => ?_, fun σ ρ a u => ?_, fun J _ σ ρ a u ap => ?_⟩
  · obtain ⟨Γ, law, e⟩ := lawIn_single S a u .rfl
    exact e ▸ (M.free.sato.groups k Unit _ _ Γ () law (square W M a.unitary)).named
  · obtain ⟨σ, e⟩ := Multiset.card_eq_one.1 c
    have v := (a i).unitary
    refine M.free.sato.groups k J _ _ _ i (lawIn_family S a u fun _ => .rfl) ?_
    rw [e] at v
    show Moment (satI (A i)) 2 1
    rw [e]
    exact square W M v
  · obtain ⟨π, same, n, ns⟩ := exists_cusp_same W a.unitary
    obtain ⟨Γ, law, e⟩ := lawIn_single S a u (same_roots same)
    have named : SatoTateGroupClassification π.roots (image ρ) := e ▸ (M.free.sato.groups k Unit _ _ Γ () law (twist_zero π.roots ▸ (M.fields k).sato.square π 0)).named
    have sp := ((M.fields k).sato.spread π).trans ns
    refine ⟨fun s => ⟨fun no y det => ?_, fun d => named.prime Nat.prime_two (dihedral_lacunary M π ((dihedral_iff W B M same).1 d)) (sp.2 s)⟩,
      fun s => ((named.two rfl).2.2 (mt sp.1 s)).imp fun _ => Exists.imp fun _ => And.left⟩
    rw [← e]
    exact ⟨fun _ => y, contains M full (fun _ => π) (fun _ => ⟨n.trans (rank a), ns.2 s, mt (dihedral_iff W B M same).2 no⟩) Subsingleton.pairwise law _ fun _ => det, rfl⟩
  · choose π same n ns using fun i => exists_cusp_same W (a i).1.unitary
    refine contains M full π (fun i => ⟨(n i).trans (rank (a i).1), (ns i).2 (a i).2.1, mt (dihedral_iff W B M (same i)).2 (a i).2.2⟩) (fun i j ne ⟨η, t⟩ => ap ne ?_)
      (lawIn_family S (fun i => (a i).1) u fun i => same_roots (same i))
    obtain ⟨χ, c, s⟩ := exists_character W t.1
    exact ⟨χ, (isTwist_iff B (same i) (same j) s c t.1 M).2 t⟩

end MainClauses.ArithmeticGeometry.Joint
