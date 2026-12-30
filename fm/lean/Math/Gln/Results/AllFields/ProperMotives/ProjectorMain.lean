import Gln.Results.AllFields.ProperMotives.ProjectorStatement
import Gln.Results.AllFields.ProperMotives.ProjectorTransport
import Gln.Results.Clauses.Motives.Projectors.Main
import Gln.Results.Clauses.NumberFields.HasseWeilTransport.Main

set_option autoImplicit false

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Filter ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Rest.Proj
open CharactersWithLocalConditions (Fld Qb)
open AutomorphicRepresentationsGL (plE)
open _root_.MainClauses.ArithmeticGeometry.Field (IsChart inputs st_galois st_factors)

set_option backward.isDefEq.respectTransparency false in
theorem conjugate {n : ℕ} (γ : ℂ →+* ℂ) {S T : GL (Fin n) ℂ} {a b : Matrix (Fin n) (Fin n) ℂ} (h : S.val * a = b * S.val) (h' : T.val * a.map γ = a * T.val) :
    (S * T * (S.map γ)⁻¹).val * b.map γ = b * (S * T * (S.map γ)⁻¹).val := by
  have one : (S.map γ).val * a.map γ = b.map γ * (S.map γ).val := Matrix.map_mul.symm.trans ((congrArg (Matrix.map · γ) h).trans Matrix.map_mul)
  have two : (S.map γ)⁻¹.val * b.map γ = a.map γ * (S.map γ)⁻¹.val := by
    rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, one, Units.mul_inv_cancel_right]
  rw [Units.val_mul, Units.val_mul, mul_assoc _ _ (b.map γ), two, ← mul_assoc, mul_assoc _ _ (a.map γ), h', ← mul_assoc, h, mul_assoc b, mul_assoc b]

set_option backward.isDefEq.respectTransparency false in
theorem rational {x : LocalCorrespondence.LF} {n : ℕ} (M : LocalCorrespondence.LocalFieldModel x) (V : LocalCorrespondence.WD x n) {y : WeilDeligneTheory.Pt} (h : M.pt = y) (U : WeilDeligneTheory.WeilDeligneRep₂ y.k y.P ℂ n) (e : U.Iso (h ▸ M.fl V)) :
    (∀ γ : ℂ →+* ℂ, (U.map γ).Iso U → ∃ T : GL (Fin n) ℂ, T.val * V.N.map γ = V.N * T.val ∧ ∀ g, T.val * (V.ρ g).map γ = V.ρ g * T.val) ∧
    ∀ g, ∃ g', V.tr g = (U.ρ g').trace := by
  subst h
  refine ⟨fun γ ⟨T, a, b⟩ => ?_, fun g => ?_⟩
  · obtain ⟨S, a', b'⟩ := e
    refine ⟨_, conjugate γ a' a, fun g => ?_⟩
    obtain ⟨g, rfl⟩ := M.θ.symm.surjective g
    exact conjugate γ (b' g) (b g)
  · obtain ⟨g, rfl⟩ := M.θ.symm.surjective g
    exact ⟨g, (Etale.trace_eq_of_iso e g).symm⟩

variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec} (L : LocalCorrespondence.IsLocalLanglandsData a ε rec) {F : Type} [Field F] [NumberField F]

set_option backward.isDefEq.respectTransparency false in
include L in
theorem transfer {k : Fld} [NumberField k] {σ : k ≃+* F} {θ} (t : IsChart σ θ) {X X' : Scheme.{0}} {f : X ⟶ Spec (.of F)} {f' : X' ⟶ Spec (.of k)} {E : Type} [Field E]
    {i n : ℕ} {m : ℤ} {P} {u : ∀ (ℓ : ℕ) [Fact ℓ.Prime], (E →+* PadicAlgCl ℓ) → Operator f ℓ i}
    {u' : ∀ (ℓ : ℕ) [Fact ℓ.Prime], (E →+* PadicAlgCl ℓ) → Projector.Operator f' ℓ i} (h : Projector.IsAutomorphicMotive @u' m n P)
    (same : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j), (IsIdempotentElem (u ℓ j) ↔ IsIdempotentElem (u' ℓ j)) ∧
      ∀ (n : ℕ) (T : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)), IsImage (u ℓ j) T ↔ Projector.IsImage (u' ℓ j) (T.comp θ.toMonoidHom))
    {ℓ₀ : ℕ} [prime : Fact ℓ₀.Prime] {j₀} (idem₀ : IsIdempotentElem (u ℓ₀ j₀)) :
    IsAutomorphicMotive ε rec @u m n fun v => P (plE σ v) := by
  obtain ⟨norm, -, -, -, rest⟩ := st_galois F k σ
  have W := (rest θ t).2.2
  obtain ⟨⟨c⟩, choices⟩ := h.choices
  have almost := (plE σ).injective.tendsto_cofinite
  have back {ℓ r : ℕ} [Fact ℓ.Prime] (R : Gal(Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)) : ∃ ρ : _ →* _, ρ.comp θ.toMonoidHom = R :=
    ⟨R.comp θ.symm.toMonoidHom, MonoidHom.ext fun g => congrArg R (θ.symm_apply_apply g)⟩
  have real {ℓ r : ℕ} [Fact ℓ.Prime] {j} {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)} (q : IsRealisation (u ℓ j) m ρ) :
      Projector.IsRealisation (u' ℓ j) m (ρ.comp θ.toMonoidHom) := by
    obtain ⟨x, T, y, z⟩ := q
    exact ⟨(same ℓ j).1.1 x, _, ((same ℓ j).2 r T).1 y, ((W ℓ r T).2.2.1 m ρ).1 z⟩
  have some (ℓ : ℕ) [Fact ℓ.Prime] (j) (x : IsIdempotentElem (u ℓ j)) :
      ∃ ρ : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ), IsRealisation (u ℓ j) m ρ := by
    obtain ⟨R, -, T, y, z⟩ := h.realisation ℓ j ((same ℓ j).1.1 x)
    obtain ⟨ρ, rfl⟩ := back R
    obtain ⟨T, rfl⟩ := back T
    exact ⟨ρ, x, T, ((same ℓ j).2 n T).2 y, ((W ℓ n T).2.2.1 m ρ).2 z⟩
  have poly : ∀ᶠ v in cofinite, ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)), IsRealisation (u ℓ j) m ρ →
      (ℓ : 𝓞 F) ∉ v.asIdeal → HasPolynomial ρ v ((P (plE σ v)).map j) :=
    (almost.eventually h.polynomials).mono fun v p ℓ _ j ρ q away => (Field.Galois.Along.forall_primes t v fun _ _ e => and_congr (e.forall_inertia (· = 1))
      (by rw [(norm v).1]; exact e.forall_frobenius _ fun M => M.val.charpoly = (P (plE σ v)).map j)).2 (p.2 ℓ j _ (real q) (mt ((norm v).2 ℓ).1 away))
  obtain ⟨ρ₀, real₀⟩ := some ℓ₀ j₀ idem₀
  refine ⟨some, fun ℓ _ j r ρ q => h.rank ℓ j r _ (real q), ((almost.eventually h.polynomials).mono fun v p => (norm v).1 ▸ p.1).and poly, choices, fun τ => ?_,
    fun ℓ _ j ι ρ q => ?_⟩
  · obtain ⟨A, U, D, s, Z, side⟩ := h.lFunction τ
    obtain ⟨D, rfl⟩ := (st_factors F k σ).1.2 D
    obtain ⟨ι₀, e₀⟩ := (choices.2 ℓ₀).2 j₀ τ
    have side₀ := side ℓ₀ j₀ c ι₀ _ e₀ (real real₀)
    obtain ⟨ψ, has⟩ := Field.exists_family inputs L σ side₀.compatible.rank
    have each (ℓ : ℕ) [Fact ℓ.Prime] (j) (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ) (e : ∀ a, ι (j a) = τ a) (q : IsRealisation (u ℓ j) m ρ) :
        Field.IsLFunction ε rec (i + 2 * m) ψ D s ∧ Field.IsGaloisSide rec (i + 2 * m) ψ D s ι ρ :=
      have x := side ℓ j c ι _ e (real q)
      Field.core inputs st_galois st_factors L t c has x.geometric x.compatible x.factors Z.completed
    have rat (v) := ((Field.forms inputs L σ).places v).2.2.elim fun M ⟨e, o⟩ => rational M (ψ.fin v) e (U (plE σ v))
      (Model.iso_flat M _ e _ (Z.parameter _).1 ((has.1 v M e o).trans (Z.parameter _).2.symm))
    refine ⟨ψ, D, s, (each ℓ₀ j₀ ι₀ ρ₀ e₀ real₀).1, ⟨fun v γ fix => (rat v).1 γ.toRingHom ((Z.rational _).1 γ fix), fun v g => ?_, fun v => ?_⟩, ?_,
      fun ℓ _ j ι ρ e q => (each ℓ j ι ρ e q).2⟩
    · obtain ⟨g', e⟩ := (rat v).2 g
      exact ((Z.rational _).2 g').imp fun _ => e.trans
    · obtain ⟨Q, y⟩ := Z.euler (plE σ v)
      rw [(norm v).1] at y
      exact ⟨Q, fun s => (congrFun (congrArg D.linv ((plE σ).symm_apply_apply v)) s).symm.trans (y s)⟩
    · obtain ⟨b, x, y⟩ := (Field.matching_iff st_galois t c has).2 side₀.satake
      filter_upwards [x, y, poly, almost.eventually (GoodReductionPurity.eventually_away k prime.out.ne_zero)] with v x y p away
      obtain ⟨𝔓, g, max, lies, acts⟩ := Etale.exists_frobenius (AlgebraicClosure F) v
      have e := y 𝔓 max lies g acts
      rw [(p ℓ₀ j₀ ρ₀ real₀ (mt ((norm v).2 ℓ₀).2 away) 𝔓 max lies).2 g acts, Polynomial.map_map, show ι₀.toRingHom.comp j₀ = τ from RingHom.ext e₀] at e
      exact e ▸ x
  · obtain ⟨τ⟩ := choices.1
    obtain ⟨A, U, D, s, -, side⟩ := h.lFunction τ
    obtain ⟨ι₀, e₀⟩ := (choices.2 ℓ).2 j τ
    exact ((Field.result.2.2 a ε rec L F).2.2.2.2.2.1 ℓ n ι ρ).1 ((Field.geometric_iff st_galois t c).2 (side ℓ j c ι₀ _ e₀ (real q)).geometric)

variable (F)

set_option backward.isDefEq.respectTransparency false in
theorem traces : Traces F := fun X f d hf => by
  obtain ⟨k, _, ⟨σ⟩⟩ := Field.exists_model F inputs
  obtain ⟨θ, J, hJ, hθ⟩ := (st_galois F k σ).2.2.2.1
  refine ⟨fun e => ⟨graph hf e, fun ℓ _ i => act_graph hJ ℓ i hf e⟩, fun c i => ?_⟩
  obtain ⟨x, h⟩ := Projector.result.2.2.2.2.2.2 k X _ d (Field.Geometry.variety σ hf) (c.model σ) i
  refine ⟨x, fun ℓ _ => ?_⟩
  obtain ⟨e, gal, act⟩ := exists_equiv hJ ℓ i hf
  obtain ⟨finite, comm, eq⟩ := h ℓ
  refine ⟨.equiv e, fun g => ?_, ?_⟩
  · obtain ⟨g, rfl⟩ := θ.surjective g
    exact (act c).commute (gal g _ (hθ g)) (comm g)
  · rw [(act c).conj, LinearMap.trace_conj', eq]

omit [NumberField F] in
theorem exists_sum {k : Fld} {σ : k ≃+* F} {θ} (t : IsChart σ θ) {X : Scheme.{0}} {f : X ⟶ Spec (.of F)} {d : ℕ} (hf : IsVariety d f) {E : Type} [Field E]
    (p : Correspondence d f →₀ E) (i : ℕ) : ∃ (f' : X ⟶ Spec (.of k)) (p' : Projector.Correspondence d f' →₀ E), (∀ (ℓ : ℕ) [Fact ℓ.Prime] (j),
      (IsIdempotentElem (combination (Correspondence.act ℓ i) p j) ↔ IsIdempotentElem (Projector.combination (Projector.Correspondence.act ℓ i) p' j)) ∧
      ∀ (n : ℕ) (T : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)), IsImage (combination (Correspondence.act ℓ i) p j) T ↔
        Projector.IsImage (Projector.combination (Projector.Correspondence.act ℓ i) p' j) (T.comp θ.toMonoidHom)) ∧ IsVariety d f' := by
  obtain ⟨J, hJ, hθ⟩ := t
  exact ⟨_, p.mapDomain (Correspondence.model σ), fun ℓ _ j => move hJ ℓ i hf hθ p j, Field.Geometry.variety σ hf⟩

include L in
theorem correspondences : Correspondences ε rec F := by
  rintro X f d hf E _ _ p i m ⟨ℓ₀, prime, j₀, idem⟩
  obtain ⟨k, _, ⟨σ⟩⟩ := Field.exists_model F inputs
  obtain ⟨θ, t⟩ := (st_galois F k σ).2.2.2.1
  obtain ⟨f', p', same, hf'⟩ := exists_sum F t hf p i
  have idem' := (same ℓ₀ j₀).1.1 idem
  obtain ⟨n, P, h⟩ := Projector.result.2.2.2.2.2.1 k X f' d hf' E p' i m ⟨ℓ₀, prime, j₀, idem'⟩
  have key := transfer L (u := fun ℓ _ => combination (Correspondence.act ℓ i) p) (u' := fun ℓ _ => Projector.combination (Projector.Correspondence.act ℓ i) p')
    (ℓ₀ := ℓ₀) (j₀ := j₀) t h same idem
  exact ⟨n, _, key⟩

variable {F} in
theorem IsAutomorphicMotive.congr {X : Scheme.{0}} {f : X ⟶ Spec (.of F)} {E : Type} [Field E] {i n : ℕ} {m : ℤ} {P}
    {u u' : ∀ (ℓ : ℕ) [Fact ℓ.Prime], (E →+* PadicAlgCl ℓ) → Operator f ℓ i} (h : IsAutomorphicMotive ε rec @u m n P) (eq : ∀ (ℓ : ℕ) [Fact ℓ.Prime], u ℓ = u' ℓ) :
    IsAutomorphicMotive ε rec @u' m n P := by
  obtain rfl : @u = @u' := funext fun ℓ => funext fun _ => eq ℓ
  exact h

include L in
theorem endomorphisms : Endomorphisms ε rec F := by
  intro X f d hf E _ _ p idem i m
  have all (ℓ : ℕ) [Fact ℓ.Prime] (j) := idempotent ℓ i p j idem
  choose c hc using (traces F X f d hf).1
  have eq (ℓ : ℕ) [Fact ℓ.Prime] : combination (Correspondence.act ℓ i) (p.coeff.mapDomain c) = combination (pullBack ℓ i) p.coeff :=
    combination_mapDomain ℓ i (fun e => hc e ℓ i) _
  obtain ⟨j⟩ : Nonempty (E →+* PadicAlgCl 2) := ⟨(IsAlgClosed.lift (R := ℚ) (S := E) (M := PadicAlgCl 2)).toRingHom⟩
  have two := all 2 j
  rw [← eq 2] at two
  obtain ⟨n, P, h⟩ := correspondences L F X f d hf E (p.coeff.mapDomain c) i m ⟨2, _, j, two⟩
  exact ⟨all, n, P, h.congr eq⟩

theorem result : Result := ⟨Field.result, EtaleCohomologyTheory.weilCoh, fun F _ _ => ⟨traces F, fun _ _ _ L => ⟨endomorphisms L F, correspondences L F⟩⟩⟩

end MainClauses.ArithmeticGeometry.Rest.Proj
