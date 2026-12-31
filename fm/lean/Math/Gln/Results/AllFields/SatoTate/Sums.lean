import Gln.Results.AllFields.SatoTate.Reduction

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

variable {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec} {D : Datum} {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] {σ : k ≃+* F}

private theorem chebotarev (b : Base rec σ) (h : D.IsLanglands) (R : ∀ n (ψ : Fam F n) A, Has σ ψ A → AutomorphicTensorProduct.Unit A → 0 < n → Model.Riemann ε ψ (MainClauses.ArithmeticGeometry.poles A))
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {φ : Grp D k →ₜ* H} (c : Joint.Chebotarev φ) : Chebotarev ε σ φ := fun z f => by
  obtain ⟨y, rfl⟩ : ∃ y, y ∘ plE σ = z := ⟨z ∘ (plE σ).symm, funext fun v => congrArg z ((plE σ).symm_apply_apply v)⟩
  have d := c y ((plE σ).surjective.forall.2 fun v => (b.frobenius D v _).1 (f v))
  have l := b.laws _ fun w => Joint.toImage φ (y w)
  have u := (b.untwisted D H φ).symm
  refine ⟨d.compact, ?_, fun n r => ?_, (l.1.trans d.natural.1).trans u, (l.2.trans d.natural.2).trans u⟩
  · intro _ _ μ _ _ g c e
    exact ((b.means fun w => g (Joint.toImage φ (y w))).2.1 _).2 (d.logarithmic μ g c e)
  · obtain ⟨B, p, s, e⟩ := d.primes n r
    obtain ⟨β, hβ⟩ := b.family D n B _ h p
    exact ⟨β, _, ⟨B, hβ, p⟩, R n β B hβ p.unitary, ((b.means fun w => (r (Joint.toImage φ (y w))).val.trace).2.2 _).2 s, e⟩

private theorem satake_isobaric_sum {ι : Type} (s : Finset ι) (A : ι → Isob k) (v) : satI (∑ i ∈ s, A i) v = ∑ i ∈ s, satI (A i) v :=
  map_sum (⟨⟨fun A => satI A v, Multiset.zero_bind _⟩, fun _ _ => Multiset.add_bind _ _ _⟩ : Isob k →+ Multiset ℂ) A s

theorem s_sums : St_sums := by
  intro b N x ε rec L F _ _ k _ σ D h
  have b : Base rec σ := b x ε rec L F k σ
  have N := N x ε rec L F k σ
  have S := (Joint.result.1.2.2.2.2 D h k).sums
  have P := Model.s_forms Model.inputs
  have R n ψ A e := (Model.s_global Model.inputs P (Model.s_local Model.inputs P) x ε rec L k F σ n ψ A e).2
  refine ⟨fun v => (S.frobenius (plE σ v)).imp fun z => (b.frobenius D v z).2, fun n ψ ρ ⟨A, e, p⟩ => ⟨fun a f => ?_, fun r m π v a z s t f => ?_⟩,
    fun n ρ => ⟨chebotarev b h R (S.single n ρ).1, fun ψ ⟨A, e, p⟩ c => (b.untwisted D _ ρ).2 ((S.single n ρ).2 A p ((N n ψ A e).1 c))⟩,
    fun J _ n ρ => ⟨chebotarev b h R (S.joint J n ρ).1, (S.joint J n ρ).2.1, fun ψ c => ?_⟩⟩
  · filter_upwards [(b.frob n ψ A a e).1 f, (Model.eventually_equiv (plE σ) _).2 (S.satake n A ρ p).1] with v c s z f
    exact ((S.satake n A ρ p).2 _ z s ((b.frobenius D v z).1 f)).trans c
  · obtain ⟨pos, τ, c, rfl⟩ := (b.sum n ψ A e).2 r m π s
    have o i := ((b.forms.cuspidal _ (pos i) _ _ (c i)).satake v (a i)).1 (t i)
    refine ((S.satake n _ ρ p).2 _ z (fun y m => ?_) ((b.frobenius D v z).1 f)).trans
      ((satake_isobaric_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => (Multiset.singleton_bind _ _).trans (o i).2))
    obtain ⟨i, -, m⟩ := Multiset.mem_sum.1 m
    obtain rfl := Multiset.mem_singleton.1 m
    exact (o i).1
  · choose A e p using fun i => (c i).1
    exact (b.untwisted D _ _).2 ((S.joint J n ρ).2.2 A fun i => ⟨p i, (N _ _ _ (e i)).1 (c i).2⟩)

end SectionsAndComplements.Close.Gb
