import Gln.Results.AllFields.SatoTate.Reduction

set_option autoImplicit false

open NumberField Filter Complex RingOfIntegers

namespace SectionsAndComplements.Close.Gb
open LocalLanglandsTheory MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Field.Galois
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentationsGL (plE)
open AutomorphicTensorProduct (Isob CF satI cf)
open AutomorphicRepresentation (Fam)
open CompletedLFunctionResults (HasFrobeniusEigenvalues)
open Model (Has eventually_equiv)

variable {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] (σ : k ≃+* F)

theorem residueCard_placeEquiv (v : RamanujanSelberg.Pl F) : RamanujanSelberg.q (plE σ v) = RamanujanSelberg.q v := congrArg Nat.cast (absNorm_plE σ v)

theorem weil_iff (D : Datum) (v p x g m) : D.Weil (embedding σ) v p x g m ↔ D.Weil (inc k) (plE σ v) p x g m := by
  have e (a : k) : embedding σ (σ a) = inc k a := congrArg (inc k) (σ.symm_apply_apply a)
  refine and_congr ((mapRingEquiv σ).surjective.forall.trans (forall_congr' fun a => ?_)) (and_congr (σ.surjective.forall.trans (forall_congr' fun a => by rw [e])) (by rw [absNorm_plE]))
  rw [mem_plE, show mapRingHom (embedding σ) (mapRingEquiv σ a) = mapRingHom (inc k) a from RingOfIntegers.ext (e a)]

theorem finsum_comp_placeEquiv (N : RamanujanSelberg.Pl k → Prop) (f : RamanujanSelberg.Pl k → ℂ) : ∑ᶠ v ∈ {v | N (plE σ v)}, f (plE σ v) = ∑ᶠ v ∈ {v | N v}, f v :=
  finsum_mem_eq_of_bijOn (plE σ) ((plE σ).bijOn fun _ => Iff.rfl) fun _ _ => rfl

theorem ncard_placeEquiv (N : RamanujanSelberg.Pl k → Prop) : {v | N (plE σ v)}.ncard = {v | N v}.ncard := by
  have e : Set.BijOn (plE σ) {v | N (plE σ v)} {v | N v} := (plE σ).bijOn fun _ => Iff.rfl
  rw [← e.image_eq, Set.ncard_image_of_injective _ (plE σ).injective]

theorem mean_placeEquiv (a : RamanujanSelberg.Pl k → ℂ) (x : ℝ) : (∑ᶠ v ∈ {v : RamanujanSelberg.Pl F | RamanujanSelberg.q v ≤ x}, a (plE σ v)) / {v : RamanujanSelberg.Pl F | RamanujanSelberg.q v ≤ x}.ncard =
    (∑ᶠ v ∈ {v : RamanujanSelberg.Pl k | RamanujanSelberg.q v ≤ x}, a v) / {v : RamanujanSelberg.Pl k | RamanujanSelberg.q v ≤ x}.ncard := by
  rw [← finsum_comp_placeEquiv σ (RamanujanSelberg.q · ≤ x), ← ncard_placeEquiv σ (RamanujanSelberg.q · ≤ x)]
  simp only [residueCard_placeEquiv]

theorem primeSum_comp_placeEquiv_iff (a : RamanujanSelberg.Pl k → ℂ) (M) : GeneralLinearForms.MainStatements₂.PrimeSum (a ∘ plE σ) M ↔ GeneralLinearForms.MainStatements₂.PrimeSum a M := by
  have e (x : ℝ) := finsum_comp_placeEquiv σ (RamanujanSelberg.q · ≤ x) fun v => a v * Real.log (RamanujanSelberg.q v)
  simp only [residueCard_placeEquiv] at e
  simp only [GeneralLinearForms.MainStatements₂.PrimeSum, Function.comp, e]

theorem hasLogarithmicMean_comp_placeEquiv_iff (a : RamanujanSelberg.Pl k → ℂ) (m) : Joint.HasLogarithmicMean (a ∘ plE σ) m ↔ Joint.HasLogarithmicMean a m := by
  have e (x : ℝ) := finsum_comp_placeEquiv σ (RamanujanSelberg.q · ≤ x) fun v => a v * Real.log (RamanujanSelberg.q v) / RamanujanSelberg.q v
  simp only [residueCard_placeEquiv] at e
  simp only [Joint.HasLogarithmicMean, Function.comp, e]

theorem hasNaturalMean_comp_placeEquiv_iff (a : RamanujanSelberg.Pl k → ℂ) (m) : FontaineMazurTheory.SatoTate.HasNaturalMean (fun v => a (plE σ v)) m ↔ FontaineMazurTheory.SatoTate.HasNaturalMean a m := by
  have e (X : ℕ) := finsum_comp_placeEquiv σ (Ideal.absNorm ·.asIdeal ≤ X) a
  have c (X : ℕ) := ncard_placeEquiv σ (Ideal.absNorm ·.asIdeal ≤ X)
  simp only [absNorm_plE] at e c
  simp only [FontaineMazurTheory.SatoTate.HasNaturalMean, FontaineMazurTheory.SatoTate.primesUpTo, e, c]

variable {σ} {n : ℕ} {ψ : Fam F n} {A : Isob k}

theorem frob_iff (h : Has σ ψ A) (a) : HasFrobeniusEigenvalues ψ a ↔ satI A ∘ plE σ =ᶠ[cofinite] a := by
  have u := (eventually_equiv (plE σ) _).2 (Transfer.Finite.unr_ae A)
  exact ⟨fun f => (u.and (CompletedLFunctionTheory.FrobeniusEigenvalues.sat_frob σ h.1 f)).mono fun v c => c.1.2.symm.trans c.2.2,
    fun e => CompletedLFunctionTheory.FrobeniusEigenvalues.frob_sat σ h.1 ((u.and e).mono fun v c => ⟨c.1.1, c.1.2.trans c.2⟩)⟩

theorem sat_power (t : ℝ) (v : RamanujanSelberg.Pl F) : satI {normPower k ((-t : ℝ) * I)} (plE σ v) = CompletedLFunctionResults.contra t (fun _ => {1}) v := by
  refine ((Multiset.singleton_bind _ _).trans (LFunctionPoles.sat_normPower compatibilityPrerequisites_holds.inn.glob _ _).2).trans ?_
  rw [CompletedLFunctionResults.contra, Multiset.map_singleton, div_one, ← residueCard_placeEquiv σ v, ofReal_neg, neg_mul, neg_neg]
  rfl

theorem base : AllBase := fun a ε rec L F _ _ k _ σ => by
  have f := ((models.2.2.2.2 a ε rec L).1 k F σ).1
  have only {n} {ψ : Fam F n} {A B} (h : Has σ ψ A) (h' : Has σ ψ B) : B = A := (f.unique n ψ A h).2.2.1 B h'
  have par (D : Datum) (n) (ψ : Fam F n) (A) (ρ : Param.Rep D k n) (h : Has σ ψ A) : IsParameter σ ψ ρ ↔ Param.IsParameter A ρ :=
    ⟨fun ⟨_, h', p⟩ => only h h' ▸ p, fun p => ⟨A, h, p⟩⟩
  have fam (D : Datum) (n A) (ρ : Param.Rep D k n) (l : D.IsLanglands) (p : Param.IsParameter A ρ) : ∃ ψ : Fam F n, Has σ ψ A :=
    ((globalCorrespondence.2.2 D l k).bijection n).rank A ρ p ▸ f.exist A
  have unit {n} {ψ : Fam F n} {A} (h : Has σ ψ A) : Model.Isobaric rec ψ {0} ↔ AutomorphicTensorProduct.Unit A :=
    (f.isobaric n ψ).2.2.trans ⟨fun ⟨_, h', u⟩ => only h h' ▸ u, fun u => ⟨A, h, u⟩⟩
  have part (n) (β : Fam F n) (B a) (h : Has σ β B) : IsUnitaryPart rec a β ↔ Joint.IsUnitaryPart (a ∘ (plE σ).symm) B :=
    and_congr (unit h) ((frob_iff h _).trans (.trans (eventually_congr (.of_forall fun v => by simp only [Function.comp, Equiv.symm_apply_apply])) (eventually_equiv (plE σ) _)))
  refine ⟨f, residueCard_placeEquiv σ, weil_iff σ, fun D n ρ v a => ?_, fun D v z => ?_, fun n ψ A a h => frob_iff h a, fun n ψ A h => ⟨fun ⟨P, c, u, r⟩ => ?_, fun ⟨π, e, u⟩ => ?_⟩,
    fun n ψ A h => ⟨?_, fun r m ρ s => ?_⟩, par, fam, fun D H _ _ _ φ => ⟨fun u χ t p => ?_, fun u χ t η ⟨A, h, p⟩ e => ?_⟩, part, fun D n ℓ _ ρ ι R θ l t => ?_,
    fun a => ⟨fun m => ?_, hasLogarithmicMean_comp_placeEquiv_iff σ a, primeSum_comp_placeEquiv_iff σ a⟩, fun G _ _ g => ⟨and_congr ?_ (forall₂_congr fun d r => primeSum_comp_placeEquiv_iff σ (fun v => (r (g v)).val.trace) _), ?_⟩⟩
  · simp only [Datum.Unr, weil_iff]
  · simp only [IsFrobenius, Joint.IsFrobenius, weil_iff]
  · obtain ⟨π, d, -⟩ := (f.bijection n).2 P c
    have o := f.cuspidal n c.1 π P d
    exact ⟨cf π c.1, only ((o.parameters ψ).1 r) h, o.unitary.1 u⟩
  · subst e
    obtain rfl : π.rk = n := by simpa [AutomorphicTensorProduct.rank] using (f.unique n ψ _ h).1
    obtain ⟨P, d, -⟩ := (f.bijection _).1 π.2 π.f
    have o := f.cuspidal _ π.2 π.f P d
    exact ⟨P, o.cuspidal, o.unitary.2 u, (o.parameters ψ).2 h⟩
  · obtain ⟨r, m, ρ, x, i, -⟩ := ((f.isobaric n ψ).1 .univ).1.1 ((f.isobaric n ψ).2.1.2 ⟨A, h⟩)
    exact ⟨r, m, ρ, i.1⟩
  · have c (j) : (ρ j).Cuspidal := s.elim fun _ h => (h.1 j).1
    choose π hπ using fun j => ((f.bijection (m j)).2 (ρ j) (c j)).exists
    exact ⟨fun j => (c j).1, π, hπ, only ((f.sums r m (fun j => (c j).1) π ρ n ψ hπ).1 s) h⟩
  · obtain ⟨η, h⟩ : ∃ η : Fam F 1, Has σ η {normPower k (t * I)} := f.exist {normPower k (t * I)}
    refine neg_eq_zero.1 (u χ (-t) η ⟨_, h, p⟩ ((frob_iff h _).2 (.of_forall fun v => ?_)))
    have := sat_power (σ := σ) (-t) v
    rwa [neg_neg] at this
  · obtain rfl : A = {normPower k ((-t : ℝ) * I)} :=
      AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds compatibilityPrerequisites_holds.inn k _ _ ((eventually_equiv (plE σ) _).1 (((frob_iff h _).1 e).mono fun v c => c.trans (sat_power t v).symm))
    exact neg_eq_zero.1 (u χ (-t) p)
  · have M := (modelsAdic.2 a ε rec L F ℓ n ι).models k σ
    have geo : Model.Geometric R ↔ IsGeometric (R.comp θ.toMonoidHom) := (Model.geometric_iff t).trans ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩
    refine and_congr geo ⟨fun ⟨ψ, b, β, i, m, r, u, B, h, p⟩ => ?_, fun ⟨A, B, m, u, p⟩ => ?_⟩
    · obtain ⟨A, h'⟩ := (f.isobaric n ψ).2.1.1 i
      have u := (part n β B b h).1 u
      refine ⟨A, B, (Model.matching_iff t h').1 m, ⟨u.1, (eventually_equiv (plE σ) _).1 ?_⟩, p⟩
      filter_upwards [(eventually_equiv (plE σ) _).2 u.2, (frob_iff h' b).1 r] with v x y
      rw [x, Function.comp, Equiv.symm_apply_apply, ← y]
      rfl
    · obtain ⟨i⟩ := M.2.1
      obtain rfl := (isobaricReciprocity.2 k i ℓ ι).rank n _ A m
      obtain ⟨ψ, h'⟩ := f.exist A
      obtain ⟨β, h⟩ := fam D _ B ρ l p
      refine ⟨ψ, satI A ∘ plE σ, β, (f.isobaric _ ψ).2.1.2 ⟨A, h'⟩, (Model.matching_iff t h').2 m, (frob_iff h' _).2 .rfl, (part _ β B _ h).2 ?_, B, h, p⟩
      rwa [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  · simp only [GeneralLinearForms.MainStatements₂.Sato2.HasMean, Function.comp, mean_placeEquiv]
  · refine forall₂_congr fun _ _ => forall₃_congr fun μ _ _ => forall₃_congr fun φ _ _ => ?_
    simp only [Function.comp, mean_placeEquiv σ fun v => φ (g v)]
  · exact exists_congr fun μ => and_congr_right' (and_congr_right' (forall₃_congr fun φ _ _ => hasNaturalMean_comp_placeEquiv_iff σ (fun v => φ (g v)) _))

end SectionsAndComplements.Close.Gb
