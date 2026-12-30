import Gln.Results.AllFields.SatoTate.Reduction

set_option autoImplicit false

open NumberField Filter
open FontaineMazurTheory.SatoTate (algebraicGroup)

namespace SectionsAndComplements.Close.Gb
open LocalLanglandsTheory MainClauses.ArithmeticGeometry
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentationsGL (plE)
open AutomorphicTensorProduct (satI)
open AutomorphicRepresentation (Fam)
open MainClauses.ArithmeticGeometry.Param (Rep)
open Model (Has Isobaric)

variable {D : Datum} {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] {σ : k ≃+* F} {θ : Gal(AlgebraicClosure k/k) ≃* Gal(AlgebraicClosure F/F)}
  {n ℓ : ℕ} [Fact ℓ.Prime] {R : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)}
omit [NumberField k] in
theorem algebraicGroup_along (t : Field.Galois.Along σ θ) (ι : PadicAlgCl ℓ →+* ℂ) : algebraicGroup ι R = algebraicGroup ι (R.comp θ.toMonoidHom) :=
  Set.ext fun g => forall_congr' fun f => imp_congr (θ.surjective.forall.trans (forall_congr' fun s => by
    rw [show FontaineMazurTheory.SatoTate.cyclotomic ℓ (θ s) = FontaineMazurTheory.SatoTate.cyclotomic ℓ s from
      congrArg (fun u : ℤ_[ℓ]ˣ => algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) u) (t.cyclotomic s)]; rfl)) Iff.rfl

theorem governs_of (t : Field.Galois.Along σ θ) {ι : PadicAlgCl ℓ ≃+* ℂ} {ρ : Rep D k n} (h : Joint.Governs ρ ι (R.comp θ.toMonoidHom)) : Governs ρ ι R :=
  ⟨t.law _ h.1, fun G m => h.2 G (by rwa [← algebraicGroup_along t])⟩

theorem algebraic_of {x ε rec} (L : LocalCorrespondence.IsLocalLanglandsData x ε rec) (b : Base rec σ) (N : ∀ n (ψ : Fam F n) A, Has σ ψ A → (IsNormalised rec ψ ↔ Joint.IsNormalised A))
    (d : D.IsLanglands) (V : Name.OverField D k) : Algebraic rec D σ := fun n => by
  obtain ⟨⟨c⟩, S, J, O⟩ := V
  obtain ⟨θ, t⟩ := Model.exists_transport σ
  have geo {ℓ : ℕ} [Fact ℓ.Prime] {R : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)} (g : Model.Geometric R) : IsGeometric (R.comp θ.toMonoidHom) :=
    have h := (Model.geometric_iff t).1 g
    ⟨h.1, h.2, h.3⟩
  refine ⟨fun ψ a I g f => ?_, fun ℓ _ ι R => ⟨fun g => ?_, fun ρ p => ?_⟩⟩
  · obtain ⟨A, h⟩ := (b.forms.isobaric n ψ).2.1.1 I
    obtain ⟨B, one, norm, rk, -⟩ := J A ((Model.algebraic_iff transfers_holds.2.1 h).1 g)
    obtain ⟨β, hB⟩ : ∃ β : Fam F n, Has σ β B := (rk.trans (b.forms.unique n ψ A h).1) ▸ b.forms.exist B
    have e : ∀ᶠ v in cofinite, (a ∘ (plE σ).symm) v = satI A v := (Model.eventually_equiv (plE σ) _).1
      (((b.frob n ψ A a h).1 f).mono fun v p => (congrArg a ((plE σ).symm_apply_apply v)).trans p.symm)
    have part {β' : Fam F n} {B'} (h' : Has σ β' B') : IsUnitaryPart rec a β' ↔ B' = B :=
      ((b.part n β' B' a h').trans (and_congr_right' (eventually_congr (e.mono fun v p => by rw [p])))).trans (one B')
    have u := (b.forms.unique n β B hB).2.1
    refine ⟨β, fun β' => ⟨fun p => ?_, fun i => (part ((u β').2 i)).2 rfl⟩, (N n β B hB).2 norm, fun ℓ _ ι => ?_⟩
    · obtain ⟨B', h', -⟩ := (b.forms.isobaric n β').2.2.1 p.1
      exact (u β').1 ((part h').1 p ▸ h')
    · obtain ⟨R, x', -, m⟩ := (modelsAdic.2 x ε rec L F ℓ n ι).galois ψ I g
      have m' := (Model.matching_iff t h).1 m
      refine ⟨R, m, fun ρ => (b.partOf D n ℓ ρ ι R θ d t).trans (.trans ⟨fun ⟨_, A', B', y, z, p⟩ => ?_, fun p => ⟨geo x', A, B, m', (one B).2 rfl, p⟩⟩ (b.parameter D n β B ρ hB).symm)⟩
      obtain rfl := (isobaricReciprocity.2 k c ℓ ι).form_unique n _ A A' m' y
      exact (one B').1 z ▸ p
  · obtain ⟨A, B, ρ, -, m, u, p⟩ := ((O n).1 ℓ ι _ (geo g)).2
    exact ⟨ρ, (b.partOf D n ℓ ρ ι R θ d t).2 ⟨geo g, A, B, m, u, p⟩⟩
  · obtain ⟨g, A, B, m, u, p⟩ := (b.partOf D n ℓ ρ ι R θ d t).1 p
    obtain ⟨A', -, -, alg, m', -⟩ := ((O n).1 ℓ ι _ g).2
    obtain rfl := (isobaricReciprocity.2 k c ℓ ι).form_unique n _ A A' m m'
    obtain ⟨B', one, norm, -, gov⟩ := J A alg
    obtain rfl := (one B).1 u
    exact ⟨(b.untwisted D _ ρ).2 ((S.single n ρ).2 B p norm), governs_of t (((gov ℓ).2 ι).2 n ρ _ p g m)⟩

theorem cohomology_of {ε rec} (b : Base rec σ) (H : Field.HasseWeilSerre ε rec F) (a : Algebraic rec D σ) : Cohomology rec D σ := fun X f d V => by
  obtain ⟨r, P, W, H⟩ := H X f d V
  refine ⟨r, P, W, fun i => ?_⟩
  obtain ⟨ψ, E, m, H⟩ := H i
  obtain ⟨A, h, -⟩ := ((b.forms.isobaric _ ψ).1 _).2.1 H.main.isobaric.1
  have I : Isobaric rec ψ .univ := (b.forms.isobaric _ ψ).2.1.2 ⟨A, h⟩
  have fr : CompletedLFunctionResults.HasFrobeniusEigenvalues ψ fun v => (P i v).aroots ℂ := W.good.mono H.satake
  obtain ⟨β, one, norm, -⟩ := (a _).1 ψ _ I H.main.isobaric.2 fr
  have u := (one β).2 ⟨fun _ => ⟨1, by simp⟩, fun _ => ⟨.refl _⟩⟩
  refine ⟨β, u, norm, fun ρ ℓ _ ι R p c => ?_⟩
  have G := H.galois ℓ ι R c
  have q : IsPartOf rec σ ρ ι R := ⟨G.geometric.1, ψ, _, β, I, (G.matching ψ I).2 (((b.forms.unique _ ψ A h).2.1 ψ).1 h), fr, u, p⟩
  exact ⟨q, (((a _).2 ℓ ι R).2 ρ q).2⟩

theorem s_algebraic : St_algebraic := fun b N x ε rec L F _ _ k _ σ D d =>
  have a := algebraic_of L (b x ε rec L F k σ) (N x ε rec L F k σ) d (Name.result.2 D d k)
  ⟨a, cohomology_of (b x ε rec L F k σ) (Field.result.2.2 x ε rec L F).2.2.2.1 a⟩

end SectionsAndComplements.Close.Gb
