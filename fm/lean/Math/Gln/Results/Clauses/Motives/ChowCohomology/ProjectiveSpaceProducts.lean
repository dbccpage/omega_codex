import Gln.Results.Clauses.Motives.Correspondences.AdicCoefficientSteps
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Kunneth

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Matrix ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂)
open EtaleCohomologyTheory (EtaleHypercohomology done puL DerivedArrowOver Coef IsQuasiCompactSeparated)

namespace MainClauses.ArithmeticGeometry.Chow

namespace HyperAux

variable {Λ : Type} [CommRing Λ] {κ : Type} [Field κ]

theorem exists_pt (κ : Type) [Field κ] (n : ℕ) : ∃ p : Sp κ ⟶ Space κ n, HasCoords (B := .of κ) p (fun _ => (1 : κ)) ∧ p ≫ Space.π κ n = 𝟙 _ :=
  exists_of_coords (B := .of κ) (a := fun _ => (1 : κ)) (𝟙 _) (i := 0) isUnit_one

theorem line (sp : SpaceLevel Λ κ) {n i : ℕ} (hi : i ≤ n) (a : ℤ) (ha : a = 2 * i) : Nonempty (EtaleHypercohomology (done Λ (Space κ n)) a ≃ₗ[Λ] Λ) := by
  subst ha; exact (sp n).2.2.1 i hi

theorem h0 [Finite Λ] (sp : SpaceLevel Λ κ) (n : ℕ) (x : EtaleHypercohomology (done Λ (Space κ n)) 0) : ∃ c : Λ, x = c • DerivedArrowOver.id _ := by
  obtain ⟨e⟩ := line sp (Nat.zero_le n) 0 (by simp)
  obtain ⟨p, -, -⟩ := exists_pt κ n
  have inj : Function.Injective fun c : Λ => (c • DerivedArrowOver.id _ : EtaleHypercohomology (done Λ (Space κ n)) 0) := fun r s h => by
    have h' := congrArg (puL Λ p 0) h
    simp only [map_smul, EtaleCohomologyTheory.puL_one] at h'
    exact EtaleCohomologyTheory.smul_id_inj h'
  obtain ⟨c, hc⟩ := (Finite.injective_iff_surjective_of_equiv e.symm.toEquiv).1 inj x
  exact ⟨c, hc.symm⟩

theorem const_zero (sp : SpaceLevel Λ κ) {T : Scheme.{0}} {Y : Scheme.{0}} (t : T ⟶ Sp κ) (p : Sp κ ⟶ Y) {a : ℤ} (ha : 0 < a) (x : EtaleHypercohomology (done Λ Y) a) :
    puL Λ (t ≫ p) a x = 0 := by
  obtain ⟨q, -, hq⟩ := exists_pt κ 0
  have := (sp 0).2.1 a (Or.inr (Or.inr (by simpa using ha)))
  have e : t ≫ p = (t ≫ q) ≫ Space.π κ 0 ≫ p := by rw [Category.assoc, ← Category.assoc q, hq, Category.id_comp]
  rw [e, EtaleCohomologyTheory.puL_comp', Subsingleton.elim (puL Λ (Space.π κ 0 ≫ p) a x) 0, map_zero]

theorem pt_bij [Finite Λ] (sp : SpaceLevel Λ κ) {n : ℕ} (p : Sp κ ⟶ Space κ n) (hp : p ≫ Space.π κ n = 𝟙 _) : Function.Bijective (puL Λ p 0) := by
  refine ⟨fun x y h => ?_, fun x => ⟨puL Λ (Space.π κ n) 0 x, by rw [← EtaleCohomologyTheory.puL_comp', hp, EtaleCohomologyTheory.puL_id']⟩⟩
  obtain ⟨r, rfl⟩ := h0 sp n x
  obtain ⟨s, rfl⟩ := h0 sp n y
  simp only [map_smul, EtaleCohomologyTheory.puL_one] at h
  rw [EtaleCohomologyTheory.smul_id_inj h]

theorem finite_coef (l k : ℕ) [h : Coef Λ l k] : Finite Λ := by
  obtain ⟨e⟩ := h.iso
  haveI : NeZero (l ^ k) := ⟨pow_ne_zero _ h.pr.ne_zero⟩
  exact Finite.of_equiv _ e.symm.toEquiv

theorem qs (n : ℕ) : IsQuasiCompactSeparated (Space κ n) := by
  haveI := Space.isProper κ n
  haveI : IsQuasiCompactSeparated (Spec (.of κ)) := EtaleCohomologyTheory.IsQuasiCompactSeparated.of_isAffine
  exact EtaleCohomologyTheory.IsQuasiCompactSeparated.of_hom (Space.π κ n)

theorem basis (sp : SpaceLevel Λ κ) (n i : ℕ) : ∃ r : ℕ, Nonempty (Module.Basis (Fin r) Λ (EtaleHypercohomology (done Λ (Space κ n)) i)) := by
  by_cases h : Odd (i : ℤ) ∨ (i : ℤ) < 0 ∨ 2 * (n : ℤ) < i
  · haveI := (sp n).2.1 i h
    exact ⟨0, ⟨Module.Basis.empty _⟩⟩
  · rw [Int.odd_iff] at h
    obtain ⟨e⟩ := line sp (n := n) (i := i / 2) (by omega) i (by omega)
    exact ⟨1, ⟨(Module.Basis.singleton (Fin 1) Λ).map e.symm⟩⟩

theorem box_two [Finite Λ] (sp : SpaceLevel Λ κ) {n n' : ℕ} {W : Scheme.{0}} (p₁ : W ⟶ Space κ n) (p₂ : W ⟶ Space κ n') {i j : ℤ} (h : i + j = 2)
    (x : EtaleHypercohomology (done Λ (Space κ n)) i) (y : EtaleHypercohomology (done Λ (Space κ n')) j) : ∃ u v, EtaleCohomologyTheory.box p₁ p₂ x y 2 h = puL Λ p₁ 2 u + puL Λ p₂ 2 v := by
  change ∃ u v, (puL Λ p₁ i x).comp (puL Λ p₂ j y) (𝟙 W) 2 = _
  by_cases h0' : i = 0
  · subst h0'
    obtain rfl : j = 2 := by omega
    obtain ⟨c, rfl⟩ := h0 sp n x
    exact ⟨0, c • y, by rw [map_smul, EtaleCohomologyTheory.puL_one, DerivedArrowOver.smul_comp, DerivedArrowOver.id_comp, map_zero, zero_add, map_smul]⟩
  by_cases h2 : i = 2
  · subst h2
    obtain rfl : j = 0 := by omega
    obtain ⟨c, rfl⟩ := h0 sp n' y
    exact ⟨c • x, 0, by rw [map_smul, EtaleCohomologyTheory.puL_one, DerivedArrowOver.comp_smul, DerivedArrowOver.comp_id, map_zero, add_zero, map_smul]⟩
  refine ⟨0, 0, ?_⟩
  rw [map_zero, map_zero, add_zero]
  by_cases hj : j < 0
  · haveI := (sp n').2.1 j (Or.inr (Or.inl hj))
    rw [Subsingleton.elim y 0, map_zero, DerivedArrowOver.comp_zero]
  · haveI := (sp n).2.1 i (by rw [Int.odd_iff]; omega)
    rw [Subsingleton.elim x 0, map_zero, DerivedArrowOver.zero_comp]

theorem split_two [Finite Λ] [IsAlgClosed κ] (sp : SpaceLevel Λ κ) (n n' : ℕ) (z : EtaleHypercohomology (done Λ (pullback (Space.π κ n) (Space.π κ n'))) 2) :
    ∃ u v, z = puL Λ (pullback.fst _ _) 2 u + puL Λ (pullback.snd _ _) 2 v := by
  haveI := qs (κ := κ) n
  haveI := qs (κ := κ) n'
  choose r hr using basis sp n
  have b := fun i => (hr i).some
  have H := EtaleCohomologyTheory.kunneth_mem_span_box (sp n).1.pbc (IsPullback.of_hasPullback (Space.π κ n) (Space.π κ n')) (2 * n)
    (fun a ha => (sp n).2.1 a (Or.inr (Or.inr (by exact_mod_cast ha)))) (fun i => Fin (r i)) (fun i => b i) 1
    (fun i _ x => by rw [(b i).span_eq]; trivial)
    (fun i _ c hc j => by rw [one_mul]; exact Fintype.linearIndependent_iff.1 (b i).linearIndependent c hc j) 2 z
  rw [one_pow, one_smul] at H
  refine Submodule.span_induction (p := fun w _ => ∃ u v, w = puL Λ (pullback.fst _ _) 2 u + puL Λ (pullback.snd _ _) 2 v) ?_ ?_ ?_ ?_ H
  · rintro _ ⟨i, -, j, m, h, y, rfl⟩
    exact box_two sp _ _ h _ y
  · exact ⟨0, 0, by simp⟩
  · rintro _ _ - - ⟨u, v, rfl⟩ ⟨u', v', rfl⟩
    exact ⟨u + u', v + v', by rw [map_add, map_add]; abel⟩
  · rintro c _ - ⟨u, v, rfl⟩
    exact ⟨c • u, c • v, by rw [map_smul, map_smul, smul_add]⟩

theorem supp_bij {X Z : Scheme.{0}} (p : Z ⟶ X) [IsClosedImmersion p] {e : ℤ} {t : EtaleHypercohomology (done Λ X) e →ₗ[Λ] Λ} (ht : EtaleCohomologyTheory.Perfect t)
    (hp : Function.Bijective (puL Λ p 0)) (S : EtaleCohomologyTheory.Loc.RS (Set.range p) (done Λ X)) : Function.Bijective fun θ : EtaleHypercohomology S.R e => S.T.a.act θ e := by
  obtain ⟨P, φ, hφ, ge, le⟩ := EtaleCohomologyTheory.exists_push_of_exact4i (Λ := Λ) p (done Λ Z)
  haveI := ge 0 inferInstance
  haveI := le 0 inferInstance
  obtain ⟨η, hη⟩ := (hφ 0 0 rfl (done Λ X)).2 (DerivedArrowOver.u p)
  replace hη : φ.comp η p 0 = DerivedArrowOver.u p := hη
  have hρ := (DerivedArrowOver.cart_isCartesianOfDegree p S.R).isPush_closed S.van
  have hB : Function.Bijective fun β : DerivedArrowOver p e ((EtaleCohomologyTheory.derivedEtalePullback Λ p).obj S.R) P => β.comp η p e := by
    refine (Function.Bijective.of_comp_iff _ (hφ.isCartesianOfDegree_closed.bij (𝟙 Z) p (by simp) e e (by simp) _)).1 ?_
    convert (EtaleCohomologyTheory.Loc.isCart_unit (Λ := Λ) p).bij (𝟙 Z) p (by simp) e e (by simp) ((EtaleCohomologyTheory.derivedEtalePullback Λ p).obj S.R) using 1
    funext α
    exact (DerivedArrowOver.comp_assoc α φ η (fg := p) (b := 0) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans (by rw [hη])
  have hA : Function.Bijective fun w : DerivedArrowOver (𝟙 X) e S.R P => w.comp η (𝟙 X) e := by
    refine (Function.Bijective.of_comp_iff' (hρ e e (by simp) (done Λ X)) _).1 ?_
    convert hB.comp (hρ e e (by simp) P) using 1
    funext w
    exact (DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow p S.R) w η (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).symm
  have hη0 : Function.Bijective (η.actLinearMap 0 0) := by
    refine (Function.Bijective.of_comp_iff' (hφ.acyc 0 0 rfl) _).1 ?_
    convert hp using 1
    funext x
    exact (EtaleCohomologyTheory.Loc.aa φ η x (ef := p) (by simp)).trans (by rw [hη]; rfl)
  have hC : Function.Bijective fun v : DerivedArrowOver (𝟙 X) e (done Λ X) P => v.comp η (𝟙 X) e := by
    refine (Function.Bijective.of_comp_iff' (ht (done Λ X) 0 0 0 e (by simp)) _).1 ?_
    convert (LinearEquiv.ofBijective _ hη0).dualMap.bijective.comp (ht P 0 0 0 e (by simp)) using 1
    funext v
    ext x
    exact congrArg t (DerivedArrowOver.act_act v η x (a := 0) (by simp) (by simp) (by simp) (by simp)).symm
  refine (Function.Bijective.of_comp_iff _ hA).1 ?_
  convert hC.comp (EtaleCohomologyTheory.Loc.RS.up S (𝟙 X) hφ.vanOn_closed EtaleCohomologyTheory.Loc.id_preimage_subset e) using 1
  funext w
  exact (DerivedArrowOver.act_id_map _ _ (by simp)).trans (DerivedArrowOver.comp_assoc S.T.a w η (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).symm

end HyperAux

open HyperAux in
theorem st_axes (space : All SpaceLevel) : All ProjectiveProductAxesAndTopClasses := by
  intro Λ _ l k _ κ _ _ hl
  have sp := space Λ l k κ hl
  haveI := finite_coef (Λ := Λ) l k
  refine ⟨fun n n' i i' p p' h₁ h₂ h₃ h₄ z hz hz' => ?_, fun d p hp S => ?_⟩
  · obtain ⟨u, v, rfl⟩ := split_two sp n n' z
    rw [map_add, ← EtaleCohomologyTheory.puL_comp', ← EtaleCohomologyTheory.puL_comp'] at hz hz'
    rw [h₁, h₂, EtaleCohomologyTheory.puL_id', const_zero sp _ _ (by norm_num), add_zero] at hz
    rw [h₃, h₄, EtaleCohomologyTheory.puL_id', const_zero sp _ _ (by norm_num), zero_add] at hz'
    rw [hz, hz', map_zero, map_zero, add_zero]
  · haveI := Space.isProper κ d
    haveI := EtaleCohomologyTheory.Loc.isClosedImmersion_of_section_of_isSeparated hp
    obtain ⟨t, ht, -⟩ := EtaleCohomologyTheory.poincare (Λ := Λ) hl d
    exact supp_bij p (ht _ (sp d).1) (pt_bij sp p hp) S

end MainClauses.ArithmeticGeometry.Chow
