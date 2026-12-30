import Gln.Results.AllFields.LHomomorphisms.Charts

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix

noncomputable section
namespace SectionsAndComplements.Close.Gq
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model FunctorialLifts
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentation (Fam)
open AutomorphicTensorProduct (Isob)

theorem exponent {k : Fld} [NumberField k] {s s' : ℕ} {K : Fin s → Fld} {K' : Fin s' → Fld} [∀ i, NumberField (K i)] [∀ j, NumberField (K' j)] (h : ∀ i, k ≤ K i) (h' : ∀ j, k ≤ K' j)
    {n n'} {u : FunctorialOperations.ComplexLGroup k K n →* FunctorialOperations.ComplexLGroup k K' n'} {A B} (l : LGroupGaloisRepresentations.IsLHomomorphism u) (b : LawsOfLifts.IsTransferAlongLHomomorphism A u B) {x y} (one : ∀ i, Exponents (A i) {x i})
    (cen : ∀ z, u (FunctorialOperations.central x z) = FunctorialOperations.central y z) (j) : Exponents (B j) {y j} := by
  obtain ⟨f, p, rfl⟩ : ∃ f : ∀ i, Isob (K i), (∀ i, AutomorphicTensorProduct.Unit (f i)) ∧ A = fun i => (f i).map (normTwist (x i)) :=
    ⟨_, fun i => (LiftsAlongModels.exponents_one _).1 (one i), funext fun i => (Side.untwist _ (by push_cast; ring)).symm⟩
  obtain rfl : n = fun i => AutomorphicTensorProduct.rank (f i) := funext fun i => (b.1 i).symm.trans (FunctorialOperations.rank_twist ..)
  obtain ⟨g, -, c⟩ := (Rest.Hom.result.2.2.2.2.2.2.2 k s' K' h' n' s K h f x u B p l (b.2 ⟨s, fun i => i, f, x, (BlockLifts.result.2.1 k s K h).1 f x p, .id _, BlockLifts.block_id⟩)).2.2 y cen
  rw [LiftsAlongModels.exponents_one, (c j).2.2.1, Side.untwist _ (by push_cast; ring)]
  exact (c j).1

variable {F : Type} [Field F] [NumberField F] {s s' : ℕ} {E : Fin s → Type} {E' : Fin s' → Type} [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)]
  [∀ j, Field (E' j)] [∀ j, NumberField (E' j)] [∀ j, Algebra F (E' j)] {n : Fin s → ℕ} {n' : Fin s' → ℕ} {u : LGroup ℂ F E n →* LGroup ℂ F E' n'} {ψ : ∀ i, Fam (E i) (n i)}

theorem transfer (core : St_core) {a ε rec} (L : LocalCorrespondence.IsLocalLanglandsData a ε rec) (i : ∀ i, Isobaric rec (ψ i) .univ) (hu : IsLHom u) : (∃ φ, IsTransfer u ψ φ) ∧ ∀ φ, IsTransfer u ψ φ → (∀ j, Isobaric rec (φ j) .univ) ∧
    ∀ x y, (∀ i, Isobaric rec (ψ i) {x i}) → (∀ z, u (central x z) = central y z) → ∀ j, Isobaric rec (φ j) {y j} := by
  obtain ⟨C, K', _, τ', Φ', u₀, h', e⟩ := exists_charts u
  choose A c _ using fun j => LiftsAlongModels.has_of L (C.τ j) (i j)
  obtain ⟨B, one, ex, t⟩ := exists_transfer (isChart C) h' e core L c hu
  refine ⟨ex, fun φ p => ⟨fun j => LiftsAlongModels.isobaric_univ L ((t φ).1 p j), fun x y q cen j => (LiftsAlongModels.isobaric_iff L ((t φ).1 p j) _).2
    (exponent C.le h'.le ((lhom_iff (isChart C) h' e).1 hu) ((one B).2 rfl) (fun i => (LiftsAlongModels.isobaric_iff L (c i) _).1 (q i)) (fun z => Φ'.injective ?_) j)⟩⟩
  exact (e _).symm.trans ((congrArg u (C.Φ_inl _)).trans ((cen z).trans (h'.chart.Φ_inl (FunctorialOperations.central y z).left).symm))

theorem a_transfersA (core : St_core) : A_transfersA := fun a ε rec L F _ _ s E _ _ _ n ψ i s' E' _ _ _ n' u hu => by
  have P := parameters (F := F) L i
  obtain ⟨⟨φ₀, t⟩, T⟩ := transfer core L i hu
  refine ⟨⟨φ₀, fun _ => t.iff_iso P⟩, fun φ => ⟨fun p => ⟨(T φ p).1, .of_forall p.1⟩, fun ⟨p, q⟩ => (t.iff_iso P).2 (iso_of_eventually L P (T φ₀ t).1 p (.of_forall t.1) q)⟩,
    fun φ x y p => (T φ p).2 x y, fun φ p => ⟨fun m r χ hr => ⟨fun c => ?_, p.lift hu.1⟩, fun s'' E'' _ _ _ n'' w C hw => ⟨fun c => ?_, p.comp hu.1⟩⟩⟩
  · obtain ⟨χ₀, one⟩ := ((((FunctorialLifts.result a ε rec L F).2.2.2.2.2.2 s' E' n').2.1 φ (T φ p).1).2 m r hr).1
    exact (one χ).2 (HolomorphicFunctoriality.iso P (p.lift hu.1 ((one χ₀).2 (LiftsAlongModels.iso_refl _))) c)
  · obtain ⟨C₀, c₀⟩ := (transfer core L (T φ p).1 hw).1
    exact c₀.congr (fun _ => LiftsAlongModels.iso_refl _) ((p.comp hu.1 c₀).iso P c)

end SectionsAndComplements.Close.Gq
