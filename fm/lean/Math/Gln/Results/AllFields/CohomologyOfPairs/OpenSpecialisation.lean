import Gln.Results.AllFields.CohomologyOfPairs.Statement
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Specialization
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.ExtComparison

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Function EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed

namespace SpecOpen

theorem bij_iff {A B C D : Type*} {f : A → B} {g : C → D} {u : A → C} {v : B → D} (hu : Bijective u) (hv : Bijective v) (h : ∀ x, v (f x) = g (u x)) :
    Bijective f ↔ Bijective g := by
  rw [← Bijective.of_comp_iff' hv f, ← Bijective.of_comp_iff g hu, show v ∘ f = g ∘ u from funext h]

variable {Λ : Type} [CommRing Λ] {Y Y' O O' : Scheme.{0}}

theorem fibre {j : O ⟶ Y} [IsOpenImmersion j] {J : D Λ Y} {ε : DerivedArrowOver j 0 (done Λ O) J} (hε : ε.IsExt0) {e : Y' ⟶ Y} {j' : O' ⟶ Y'} {e' : O' ⟶ O}
    (sq : IsPullback j' e' e j) {F : Sh Λ Y'} {χ : DerivedArrowOver e 0 ((singleTerm₂ Λ Y').obj F) J} (cart : χ.IsCartesianOfDegree) (acyc : χ.Acyc) (hu : (DerivedArrowOver.u (Λ := Λ) e).Acyc)
    {N : ℤ} {t : EtaleHypercohomology (done Λ Y') N →ₗ[Λ] Λ} (ht : Perfect t) (m i : ℤ) (h : m + i = N) :
    Nonempty (EtaleHypercohomology (done Λ O') m ≃ Module.Dual Λ (EtaleHypercohomology J i)) ∧ ∀ (c c' : EtaleHypercohomology (done Λ O) m) (v v' : DerivedArrowOver (𝟙 Y) m (done Λ Y) J),
      (DerivedArrowOver.u j).comp v j m = c.comp ε j m → (DerivedArrowOver.u j).comp v' j m = c'.comp ε j m →
      ((DerivedArrowOver.u e').act c m = (DerivedArrowOver.u e').act c' m ↔ ∀ y : EtaleHypercohomology J i, v.act y N = v'.act y N) := by
  have w : e' ≫ j = j' ≫ e := sq.w.symm
  have hβ : Bijective fun a : DerivedArrowOver e m (done Λ Y') J => (t ∘ₗ a.actLinearMap i N h : Module.Dual Λ (EtaleHypercohomology J i)) := by
    refine (bij_iff (cart.bij (𝟙 Y') e (Category.id_comp e) m m (add_zero m) _)
      (LinearEquiv.ofBijective (χ.actLinearMap i i) (acyc i i (zero_add i))).dualMap.bijective fun v => ?_).1 (ht _ 0 0 i m h)
    ext y
    exact congrArg t (DerivedArrowOver.act_act v χ y (Category.id_comp e) (zero_add i) h (add_zero m))
  have hγ : Bijective fun c : EtaleHypercohomology (done Λ O') m => (c.comp (DerivedArrowOver.u e') e' m).comp ε (j' ≫ e) m w :=
    (hε.1.bij e' (j' ≫ e) w m m (add_zero m) _).comp ((DerivedArrowOver.cst_isCartesianOfDegree _).bij (𝟙 O') e' (Category.id_comp _) m m (add_zero m) _)
  have hα : Bijective fun a : DerivedArrowOver e m (done Λ Y') J => (DerivedArrowOver.u j').comp a (j' ≫ e) m := by
    rw [bijective_iff_existsUnique]
    intro z
    obtain ⟨c, rfl⟩ := hγ.2 z
    exact hε.bij sq _ (DerivedArrowOver.cst_isCartesianOfDegree _) m _
  refine ⟨⟨((Equiv.ofBijective _ hγ).trans (Equiv.ofBijective _ hα).symm).trans (Equiv.ofBijective _ hβ)⟩, fun c c' v v' hv hv' => ?_⟩
  have key (c : EtaleHypercohomology (done Λ O) m) (v : DerivedArrowOver (𝟙 Y) m (done Λ Y) J) (hv : (DerivedArrowOver.u j).comp v j m = c.comp ε j m) :
      (((DerivedArrowOver.u e').act c m).comp (DerivedArrowOver.u e') e' m).comp ε (j' ≫ e) m w = (DerivedArrowOver.u j').comp ((DerivedArrowOver.u e).comp v e m) (j' ≫ e) m := by
    rw [DerivedArrowOver.act_comp_u _ _ (zero_add m), DerivedArrowOver.comp_assoc _ c ε (Category.comp_id _) (Category.id_comp j) w (zero_add m) (add_zero m) (add_zero m), ← hv,
      ← DerivedArrowOver.comp_assoc _ _ v w (Category.comp_id j) (Category.comp_id _) (zero_add 0) (zero_add m) (zero_add m),
      ← DerivedArrowOver.comp_assoc _ _ v rfl (Category.comp_id e) (Category.comp_id _) (zero_add 0) (zero_add m) (zero_add m), DerivedArrowOver.cst_comp, DerivedArrowOver.cst_comp]
  have act (v : DerivedArrowOver (𝟙 Y) m (done Λ Y) J) (y : EtaleHypercohomology J i) : ((DerivedArrowOver.u e).comp v e m).act y N = (DerivedArrowOver.u e).act (v.act y N) N :=
    (DerivedArrowOver.act_act _ v y (Category.comp_id e) h (zero_add N) (zero_add m)).symm
  refine ⟨fun H y => (hu N N (zero_add N)).1 ?_, fun H => hγ.1 ?_⟩
  · have : (DerivedArrowOver.u e).comp v e m = (DerivedArrowOver.u e).comp v' e m := hα.1 (by beta_reduce; rw [← key c v hv, ← key c' v' hv', H])
    beta_reduce
    rw [← act, ← act, this]
  · have : (DerivedArrowOver.u e).comp v e m = (DerivedArrowOver.u e).comp v' e m := hβ.1 (LinearMap.ext fun y => congrArg t (((act v y).trans (by rw [H y])).trans (act v' y).symm))
    beta_reduce
    rw [key c v hv, key c' v' hv', this]

abbrev extensionByZero (Λ : Type) [CommRing Λ] (U : Y.Opens) : D Λ Y := (singleTerm₂ Λ Y).obj ((sub Λ U).obj ((cst Λ Y).obj (ModuleCat.of Λ Λ)))

theorem exists_ext0 (S : St_Sub Λ) (j : O ⟶ Y) [IsOpenImmersion j] : ∃ ε : DerivedArrowOver j 0 (done Λ O) (extensionByZero Λ j.opensRange), ε.IsExt0 := by
  have := S.inside j j.opensRange ((cst Λ Y).obj (ModuleCat.of Λ Λ)) fun y => ⟨y, rfl⟩
  refine ⟨DerivedArrowOver.ofSh ((pb Λ j).map ((subι Λ _).app _) ≫ (constantSheafPullbackIso Λ j).hom.app _), (DerivedArrowOver.ofSh_isCartesianOfDegree _).2 inferInstance, fun x hx => ?_⟩
  refine ((singleTerm₂ Λ _).map_isZero (S.outside x.x j.opensRange _ fun y hy => hx ?_)).of_iso (((pb Λ x.x).mapDerivedCategorySingleFunctor 0).app _)
  obtain rfl : y = IsLocalRing.closedPoint x.Ω := Subsingleton.elim (α := PrimeSpectrum x.Ω) _ _
  exact hy

theorem exists_acyc (S : St_Sub Λ) (T : RelativeCohomologyLaws Λ) (e : Y' ⟶ Y) (U : Y.Opens) (h : ∀ i, Bijective (RelativeEtaleCohomology₂.pull e U (e ⁻¹ᵁ U) (ModuleCat.of Λ Λ) i)) :
    ∃ χ : DerivedArrowOver e 0 (extensionByZero Λ (e ⁻¹ᵁ U)) (extensionByZero Λ U), χ.IsCartesianOfDegree ∧ χ.Acyc := by
  obtain ⟨a, ha⟩ := S.iso e U
  obtain ⟨b, hb⟩ := T.arrow
  refine ⟨DerivedArrowOver.ofSh (subPull e U _ _ ≫ (sub Λ _).map ((constantSheafPullbackIso Λ e).hom.app _)), (DerivedArrowOver.ofSh_isCartesianOfDegree _).2 (by rw [← ha]; infer_instance), fun n k hk => ?_⟩
  obtain rfl : n = k := by omega
  rcases lt_or_ge n 0 with hn | hn
  · exact ⟨fun _ _ _ => (subsingleton_HH_single_of_neg _ n hn).elim _ _, fun _ => ⟨0, (subsingleton_HH_single_of_neg _ n hn).elim _ _⟩⟩
  · lift n to ℕ using hn
    exact (bij_iff (b _ _ n).bijective (b _ _ n).bijective (hb e U _ _ n)).1 (h n)

theorem finite (T : RelativeCohomologyLaws Λ) (U : Y.Opens) (h : ∀ i, Finite (RelativeEtaleCohomology₂ U (ModuleCat.of Λ Λ) i)) (n : ℤ) : Finite (EtaleHypercohomology (extensionByZero Λ U) n) := by
  obtain ⟨b, -⟩ := T.arrow
  rcases lt_or_ge n 0 with hn | hn
  · have := subsingleton_HH_single_of_neg ((sub Λ U).obj ((cst Λ Y).obj (ModuleCat.of Λ Λ))) n hn
    infer_instance
  · lift n to ℕ using hn
    exact .of_equiv _ (b U _ n).toEquiv

theorem top (T : RelativeCohomologyLaws Λ) (e : O' ⟶ O) (i : ℕ) (h : Bijective fun c : EtaleHypercohomology (done Λ O) i => (DerivedArrowOver.u e).act c i) :
    Bijective (RelativeEtaleCohomology₂.pull e ⊤ (e ⁻¹ᵁ ⊤) (ModuleCat.of Λ Λ) i) :=
  (bij_iff (T.top _ _ i rfl) (T.top _ _ i rfl) fun x => T.forget_pull e _ _ _ i x le_rfl).2
    ((bij_iff (extCohomologyEquiv O _ i).bijective (extCohomologyEquiv O' _ i).bijective (extCohomologyEquiv_pull e i)).2 h)

theorem generic {j : O ⟶ Y} [IsOpenImmersion j] {e : Y' ⟶ Y} {j' : O' ⟶ Y'} {e' : O' ⟶ O} (sq : IsPullback j' e' e j) (h : (DerivedArrowOver.u (Λ := Λ) e).IsPush) :
    (DerivedArrowOver.u (Λ := Λ) e').Acyc :=
  (baseChangeAlong_etale e j (DerivedArrowOver.u e') (DerivedArrowOver.u e) (DerivedArrowOver.u j') (DerivedArrowOver.u j) ⟨sq, DerivedArrowOver.cst_isCartesianOfDegree _, DerivedArrowOver.cst_isCartesianOfDegree _, (DerivedArrowOver.cst_comp _ _).trans (DerivedArrowOver.cst_comp _ _).symm⟩ (bounded_single₂ _) h).acyc

theorem square {S S' : Scheme.{0}} {j : O ⟶ Y} {g : Y ⟶ S} {s : S' ⟶ S} {e' : O' ⟶ O} {f' : O' ⟶ S'} (sq : IsPullback e' f' (j ≫ g) s) :
    ∃ j' : O' ⟶ pullback g s, IsPullback j' e' (pullback.fst g s) j :=
  ⟨pullback.lift (e' ≫ j) f' (by rw [Category.assoc, sq.w]), (IsPullback.of_bot (by rw [pullback.lift_snd]; exact sq) (pullback.lift_fst _ _ _).symm
    (IsPullback.of_hasPullback g s)).flip⟩

theorem good {S S' : Scheme.{0}} {d : ℕ} {g : Y ⟶ S} (h : Good Λ d g) (s : S' ⟶ S) : Good Λ d (pullback.snd g s) :=
  have := h.sm
  have := h.pr
  ⟨(smoothOfRelativeDimension_isStableUnderBaseChange.{0} (n := d)).of_isPullback (IsPullback.of_hasPullback g s) h.sm, inferInstance,
    h.pbc.bc (IsPullback.of_hasPullback g s)⟩

end SpecOpen

open SpecOpen in
theorem specOpen : OpenClosedFunctorLaws → RelativeCohomologyLawsAllRings → St_SpecOpen := by
  intro S T Λ _ l n hΛ R K _ _ _ tr hl Y O g d j _ _ sp lisse fin
  have hp : EtaleCohomologyTheory.IsProj g := sp.2
  have hg : Good Λ d g := ⟨sp.1, hp.isProper, properBaseChange_of_isProj (n := l ^ n) (by rw [Nat.cast_pow]; exact hl.pow n) hp⟩
  have sη := IsPullback.of_hasPullback g (specMapOfRingHom₂ (algebraMap R K))
  have ss := IsPullback.of_hasPullback g (specMapOfRingHom₂ (IsLocalRing.residue R))
  have pη := isPush_u_genericFibre hl hg sη
  refine ⟨fun e f' sq i => ?_, fun e f' sq i => top (T Λ) e i ?_⟩
  · obtain ⟨j', sq'⟩ := square sq
    exact top (T Λ) e i (generic sq' pη _ _ (zero_add _))
  obtain ⟨j', sq'⟩ := square sq
  obtain ⟨ε, hε⟩ := SpecOpen.exists_ext0 (S Λ) j
  obtain ⟨χη, cη, aη⟩ := exists_acyc (S Λ) (T Λ) _ _ (lisse.1 _ _ sη)
  obtain ⟨χs, cs, as⟩ := exists_acyc (S Λ) (T Λ) _ _ (lisse.2 _ _ ss)
  have := tr.cl
  have := tr.cl'
  obtain ⟨tη, hη, -⟩ := poincare (Λ := Λ) (κ := K) (by simpa using (hl.map (algebraMap R K)).ne_zero) d
  obtain ⟨ts, hs, -⟩ := poincare (Λ := Λ) (κ := IsLocalRing.ResidueField R) (by simpa using (hl.map (IsLocalRing.residue R)).ne_zero) d
  have qη := IsPullback.of_hasPullback (pullback.fst g (specMapOfRingHom₂ (algebraMap R K))) j
  have bη := generic qη pη i i (zero_add _)
  obtain ⟨⟨eη⟩, kη⟩ := SpecOpen.fibre hε qη cη aη pη.acyc (hη _ (good hg _)) i (2 * d - i) (by omega)
  obtain ⟨⟨es⟩, ks⟩ := SpecOpen.fibre hε sq' cs as ((acycMap_specialFibre (K := K) hl hg ss).acyc (DerivedArrowOver.cst_isCartesianOfDegree _) (bounded_single₂ _)) (hs _ (good hg _)) i (2 * d - i) (by omega)
  have : Finite Λ := by
    obtain ⟨a⟩ := hΛ.iso
    have : NeZero (l ^ n) := ⟨pow_ne_zero _ hΛ.pr.ne_zero⟩
    exact .of_equiv _ a.symm.toEquiv
  have := SpecOpen.finite (T Λ) _ fin (2 * d - i)
  have : Finite (Module.Dual Λ (EtaleHypercohomology (extensionByZero Λ j.opensRange) (2 * d - i))) := .of_injective _ DFunLike.coe_injective
  have E := (Equiv.ofBijective _ bη).trans eη
  have := Finite.of_equiv _ E.symm
  have inj : Function.Injective fun c : EtaleHypercohomology (done Λ O) i => (DerivedArrowOver.u e).act c i := fun c c' H => by
    obtain ⟨v, hv, -⟩ := existsUnique_cartesian_comp_eq_of_ext0 hε (DerivedArrowOver.u j) (DerivedArrowOver.cst_isCartesianOfDegree _) i c
    obtain ⟨v', hv', -⟩ := existsUnique_cartesian_comp_eq_of_ext0 hε (DerivedArrowOver.u j) (DerivedArrowOver.cst_isCartesianOfDegree _) i c'
    exact bη.1 ((kη c c' v v' hv hv').2 ((ks c c' v v' hv hv').1 H))
  exact ⟨inj, (Finite.injective_iff_surjective_of_equiv (E.trans es.symm)).1 inj⟩

end MainClauses.ArithmeticGeometry.Mixed
