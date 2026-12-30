import Gln.Results.AllFields.ProperCorrespondences.Statement
import Gln.Results.AllFields.ProperMotives.CompatibleSystems

set_option autoImplicit false

noncomputable section

open NumberField AlgebraicGeometry CategoryTheory

namespace MainClauses.ArithmeticGeometry.ProperChow

open Complete.Motive (motive model move)

theorem motives (T : Traces) : Motives := by
  rintro k _ X f d hf E _ _ p i m ⟨ℓ₀, _, j₀, idem⟩
  exact motive (fun ℓ _ => Correspondence.act ℓ i) p m (fun ℓ _ c => (T k X f d hf c i).1.elim fun _ h => (h ℓ).2.1)
    (fun c _ => (T k X f d hf c i).2.mono fun v h g ⟨𝔓, max, lies, acts⟩ => h 𝔓 max lies g acts) hf ℓ₀ j₀ idem

open Projector in
theorem sums (M : Motives) (ex : Examples) {k : CharactersWithLocalConditions.Fld} [NumberField k] {X : Scheme.{0}} {f : X ⟶ Spec (.of k)} {d : ℕ} (hf : Proper.IsSmoothProper d f)
    {E : Type} [Field E] [NumberField E] (p : End (Over.mk f) →₀ E) (i : ℕ) (m : ℤ) (ℓ₀ : ℕ) [prime : Fact ℓ₀.Prime] (j₀) (idem : IsIdempotentElem (combination (pullBack ℓ₀ i) p j₀)) :
    ∃ n P, IsAutomorphicMotive (fun ℓ _ => combination (pullBack ℓ i) p) m n P := by
  obtain ⟨c, hc⟩ : ∃ c : End (Over.mk f) → ProperChow.Correspondence d f, ∀ (e) (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ), (c e).act ℓ i = pullBack ℓ i e :=
    (((ex k X f d).2.2.1 hf).2).elim fun _ h => ⟨_, h⟩
  have eq (ℓ : ℕ) [Fact ℓ.Prime] : combination (ProperChow.Correspondence.act ℓ i) (p.mapDomain c) = combination (pullBack ℓ i) p :=
    combination_mapDomain (fun e => hc e ℓ i) _
  rw [← eq ℓ₀] at idem
  obtain ⟨n, P, h⟩ := M k X f d hf E (p.mapDomain c) i m ⟨ℓ₀, prime, j₀, idem⟩
  exact ⟨n, P, h.congr eq⟩

theorem endomorphisms (M : Motives) (ex : Examples) : Endomorphisms := by
  intro k _ X f d hf E _ _ p idem i m
  have all (ℓ : ℕ) [Fact ℓ.Prime] (j) := Projector.st_image.2.1 k X f ℓ i E p j idem
  exact ⟨all, sums M ex hf _ i m 2 (IsAlgClosed.lift (R := ℚ) (S := E) (M := PadicAlgCl 2)).toRingHom (all 2 _)⟩

open Rest.Proj in
theorem exists_sum {F : Type} [Field F] {k : CharactersWithLocalConditions.Fld} {σ : k ≃+* F} {X : Scheme.{0}} {f : X ⟶ Spec (.of F)} (i : ℕ) {θ} (t : Field.IsChart σ θ) {d : ℕ}
    (hf : Proper.IsSmoothProper d f) {E : Type} [Field E] (p : End (Over.mk f) →₀ E) :
    ∃ (f' : X ⟶ Spec (.of k)) (p' : End (Over.mk f') →₀ E), (∀ (ℓ : ℕ) [Fact ℓ.Prime] (j),
      (IsIdempotentElem (combination (pullBack ℓ i) p j) ↔ IsIdempotentElem (Projector.combination (Projector.pullBack ℓ i) p' j)) ∧
      ∀ (n : ℕ) (T : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)), IsImage (combination (pullBack ℓ i) p j) T ↔
        Projector.IsImage (Projector.combination (Projector.pullBack ℓ i) p' j) (T.comp θ.toMonoidHom)) ∧ Proper.IsSmoothProper d f' := by
  obtain ⟨J, hJ, hθ⟩ := t
  exact ⟨_, p.mapDomain (model σ), fun ℓ _ j => move hJ ℓ i hθ p j, hf.toModel σ⟩

open Rest.Proj in
theorem endomorphismsOver (M : Motives) (ex : Examples) (a ε rec) (L : LocalCorrespondence.IsLocalLanglandsData a ε rec) (F : Type) [Field F] [NumberField F] : EndomorphismsOver ε rec F := by
  intro X f d hf E _ _ p idem i m
  have all (ℓ : ℕ) [Fact ℓ.Prime] (j) := idempotent ℓ i p j idem
  obtain ⟨j₀⟩ : Nonempty (E →+* PadicAlgCl 2) := ⟨(IsAlgClosed.lift (R := ℚ) (S := E) (M := PadicAlgCl 2)).toRingHom⟩
  obtain ⟨k, _, ⟨σ⟩⟩ := Field.exists_model F Field.inputs
  obtain ⟨θ, t⟩ := (Field.st_galois F k σ).2.2.2.1
  obtain ⟨f', p', same, hf'⟩ := ProperChow.exists_sum i t hf p.coeff
  obtain ⟨n, P, h⟩ := sums M ex hf' p' i m 2 j₀ ((same 2 j₀).1.1 (all 2 j₀))
  have key := transfer L (u := fun ℓ _ => combination (pullBack ℓ i) p.coeff) (u' := fun ℓ _ => Projector.combination (Projector.pullBack ℓ i) p')
    (ℓ₀ := 2) (j₀ := j₀) t h same (all 2 j₀)
  exact ⟨all, n, _, key⟩

end MainClauses.ArithmeticGeometry.ProperChow
