import Gln.Results.Clauses.AbelianVarieties.AbstractNumberField.GaloisFormTransport
import Gln.Results.Clauses.AbelianVarieties.Modularity.CuspForms
import Gln.Results.Clauses.NumberFields.ReciprocityModels.AdicReciprocity
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.Completions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter

namespace MainClauses.ArithmeticGeometry.AbelGeometry.Transport
open MainClauses.AbelianCuspForms (Pair Rep GaloisGroup WeightForm MatchesSystem HasPolynomial polynomial System)
open AutomorphicRepresentationsGL (plE)
open Model (IsTransport eventually_equiv)
open MainClauses.ArithmeticGeometry.Field (PairLink pull)

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] {σ : K ≃+* F} {θ : GaloisGroup K ≃* GaloisGroup F}

theorem absNorm_placeEquiv (σ : K ≃+* F) (v : RamanujanSelberg.Pl F) : Ideal.absNorm (plE σ v).asIdeal = Ideal.absNorm v.asIdeal :=
  Nat.card_congr (Ideal.quotientEquiv _ _ (RingOfIntegers.mapRingEquiv σ)
    (Ideal.map_comap_of_surjective _ (RingOfIntegers.mapRingEquiv σ).surjective _).symm).toEquiv

omit [NumberField K] [NumberField F] in
theorem placeEquiv_apply_symm (σ : K ≃+* F) (w : RamanujanSelberg.Pl K) : plE σ (plE σ.symm w) = w :=
  IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun a => iff_of_eq (congrArg (· ∈ w.asIdeal) ((RingOfIntegers.mapRingEquiv σ).symm_apply_apply a)))

variable (σ) in
structure Moved (g : WeightForm K) (f : WeightForm F) : Prop where
  rank : g.f.n = f.f.n
  α (v) : g.α (plE σ v) = f.α v
  l (τ : F →+* ℂ) : g.l (τ.comp σ.toRingHom) = f.l τ

theorem Moved.symm {g : WeightForm K} {f : WeightForm F} (m : Moved σ g f) : Moved σ.symm f g :=
  ⟨m.rank.symm, fun w => (m.α _).symm.trans (congrArg g.α (placeEquiv_apply_symm σ w)),
    fun τ => (m.l _).symm.trans (congrArg g.l (RingHom.ext fun x => congrArg τ (σ.symm_apply_apply x)))⟩

variable (σ) in
theorem exists_moved (f : WeightForm F) : ∃ g, Moved σ g f := by
  obtain ⟨y, rk, sat, inf, -⟩ := LocalLanglandsTheory.compatibilityPrerequisites_holds.dn F f.f
  obtain ⟨x, r, -⟩ := RamanujanSelberg.JacquetUnitarityTransport.rel σ y
  obtain ⟨g, rk', sat', inf'⟩ := LocalLanglandsTheory.compatibilityPrerequisites_holds.up K x
  refine ⟨⟨g, fun w => f.α ((plE σ).symm w), fun τ => f.l (τ.comp σ.symm.toRingHom), (eventually_equiv (plE σ) _).1 (f.sat.mono fun v s => ?_), fun τ => ⟨?_, (f.inf _).2⟩⟩,
    rk'.trans (r.hn.trans rk), fun v => congrArg f.α ((plE σ).symm_apply_apply v), fun τ => congrArg f.l (RingHom.ext fun z => congrArg τ (σ.apply_symm_apply z))⟩
  · obtain ⟨a, b⟩ := sat v _ s
    beta_reduce
    rw [Equiv.symm_apply_apply, ← b, ← r.hsat v a]
    exact sat' _ ((r.hsph v).2 a)
  · have e : (τ.comp σ.symm.toRingHom).comp (σ : K →+* F) = τ := RingHom.ext fun z => congrArg τ (σ.symm_apply_apply z)
    rw [← inf _ _ (f.inf _).1, ← r.hinf, e]
    exact inf' τ

theorem hasPolynomial_move {ℓ n : ℕ} [Fact ℓ.Prime] (t : IsTransport σ θ) {s : Rep F ℓ n} {v Q} (h : HasPolynomial s v Q) : HasPolynomial (pull t s) (plE σ v) Q := fun 𝔓 p o g => by
  have := (plE σ v).isMaximal
  obtain ⟨𝔔, m, o', f⟩ := t.prime v.asIdeal 𝔓 (Ideal.IsMaximal.of_liesOver_isMaximal 𝔓 (plE σ v).asIdeal) o
  have r := h 𝔔 m.isPrime o' (θ g)
  rw [absNorm_placeEquiv]
  exact ⟨fun i => r.1 fun y => by simpa using f g 1 (fun x => by simpa using i x) y, fun i => r.2 (f g _ i)⟩

theorem polynomial_move {β : System K} {α : System F} {v} (h : β (plE σ v) = α v) : polynomial β 1 (plE σ v) = polynomial α 1 v := by
  unfold polynomial
  rw [h, absNorm_placeEquiv]

theorem exists_hom {B : Type} [Field B] {S T : Subfield B} (e : S ≤ T) : ∃ i : S →+* T, T.subtype.comp i = S.subtype ∧ ∀ (x : S) (y : T), y.1 = x.1 → y = i x :=
  ⟨Subfield.inclusion e, RingHom.ext fun _ => rfl, fun _ _ h => Subtype.ext h⟩

omit [NumberField K] in
theorem conjugate_apply {B C : Type} [Field B] [Field C] (P : Pair K B) (j : P.E →+* C) (x : P.A.Centre) : (AbelianModularity.conjugate P j).φ x = j (P.toImageField x) := rfl

omit [NumberField K] [NumberField F] in
theorem exists_inclusion {B : Type} [Field B] {P' : Pair K B} {P : Pair F B} (l : PairLink σ P' P) : ∃ i : P.E →+* P'.E, P'.E.subtype.comp i = P.E.subtype ∧
    ∀ (C : Type) [Field C] (j : P'.E →+* C), PairLink σ (AbelianModularity.conjugate P' j) (AbelianModularity.conjugate P (j.comp i)) := by
  obtain ⟨l, u⟩ := l
  obtain ⟨i, a, b⟩ := exists_hom (S := P.E) (T := P'.E) (Subfield.closure_mono fun _ ⟨x, hx⟩ => ⟨l.centre x, (u x).trans hx⟩)
  exact ⟨i, a, fun C _ j => ⟨l, fun x => (conjugate_apply P' j (l.centre x)).trans ((congrArg j (b (P.toImageField x) (P'.toImageField (l.centre x)) (u x))).trans
    ((RingHom.comp_apply j i _).symm.trans (conjugate_apply P (j.comp i) x).symm))⟩⟩

theorem matchesSystem_move {P' : Pair K ℂ} {P : Pair F ℂ} (l : PairLink σ P' P) {β : System K} {α : System F} (h : ∀ v, β (plE σ v) = α v)
    (m : MatchesSystem P α) : MatchesSystem P' β := by
  obtain ⟨Q, q, all⟩ := m
  obtain ⟨θ, t⟩ := Model.exists_transport σ
  obtain ⟨i, e, l'⟩ := exists_inclusion l
  obtain ⟨R, r⟩ : ∃ R : RamanujanSelberg.Pl K → Polynomial P'.E, ∀ v, R (plE σ v) = (Q v).map i :=
    ⟨fun w => (Q ((plE σ).symm w)).map i, fun v => congrArg (fun w => (Q w).map i) ((plE σ).symm_apply_apply v)⟩
  refine ⟨R, (eventually_equiv (plE σ) _).1 (q.mono fun v a => ?_), fun ℓ _ j => ?_⟩
  · rw [r, Polynomial.map_map, e, polynomial_move (h v), a]
  · obtain ⟨n, d, s, c, p⟩ := all ℓ (j.comp i)
    refine ⟨n, d, pull t s, PairLink.constituent (fun _ => rfl) t (l' _ j) c, (eventually_equiv (plE σ) _).1 (p.mono fun v a => ?_)⟩
    rw [r, Polynomial.map_map]
    exact hasPolynomial_move t a

theorem Moved.matches_iff {g : WeightForm K} {f : WeightForm F} (m : Moved σ g f) {P' : Pair K ℂ} {P : Pair F ℂ} (l : PairLink σ P' P) :
    MainClauses.AbelianCuspForms.Matches P f ↔ MainClauses.AbelianCuspForms.Matches P' g :=
  ⟨matchesSystem_move l m.α, matchesSystem_move l.symm m.symm.α⟩

end MainClauses.ArithmeticGeometry.AbelGeometry.Transport
