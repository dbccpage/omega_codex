import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamilySchemes.Defs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.QuasiProjectiveRepresentability
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.IsoOfProjectiveEmbedding
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.HilbertFunctor.PointOfProjectivePieces
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.HilbertFunctor.PointBaseChange

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian MvPolynomial
open AlgebraicGeometry.HilbertFunctor
open VersalFamily (Framed sp PP)

attribute [local instance] MvPolynomial.gradedAlgebra

namespace FramedGotzmannNumber
variable {g N : ℕ}

theorem exists_iso {S : Type} [CommRing S] (D : ℕ) {Z Z' : Scheme.{0}} (ι : Z ⟶ PP S N) (ι' : Z' ⟶ PP S N)
    (h₁ : IsClosedImmersion ι) (h₂ : IsClosedImmersion ι')
    (h : ∀ e, D ≤ e → ∀ F : MvPolynomial (Fin (N + 1)) S, F.IsHomogeneous e → (F ∈ vanishingForms ι e ↔ F ∈ vanishingForms ι' e)) :
    ∃ e : Z ≅ Z', e.hom ≫ ι' = ι :=
  ProjSpace.exists_iso_comp_eq_of_isClosedImmersion_of_forall_app_awayToSection_eq_zero_iff N D ι ι' fun d hd F hF =>
    ⟨fun a => ((h d hd F hF).1 ⟨hF, a⟩).2, fun a => ((h d hd F hF).2 ⟨hF, a⟩).2⟩

theorem P_eq {S : Type} [CommRing S] (Y : Framed g N S) (i) : Y.P i = Y.L.one (𝟙 _) :=
  (Y.L.nsmul_one_apply _ _).symm.trans (Y.P_torsion i)

theorem iso_of_gen {D : ℕ} {S : Type} [CommRing S]
    (gen : ∀ (Y : Framed g N S) (e : ℕ) (F : MvPolynomial (Fin (N + 1)) S), D ≤ e → F.IsHomogeneous e →
      (F ∈ vanishingForms Y.frame.toProj e ↔ F ∈ Ideal.span (vanishingForms Y.frame.toProj D)))
    (Y Y' : Framed g N S) (h : vanishingForms Y.frame.toProj D = vanishingForms Y'.frame.toProj D) (ho : origin Y = origin Y') : Y.Iso Y' := by
  obtain ⟨e, he⟩ := exists_iso D Y.frame.toProj Y'.frame.toProj Y.frame_isClosedImmersion Y'.frame_isClosedImmersion
    fun e he F hF => by rw [gen Y e F he hF, gen Y' e F he hF, h]
  refine FramedPolarisedAbelianScheme.iso_of_iso_comp_toProj_eq_of_one_comp_toProj_eq_of_forall_comp_toProj_eq Y Y' e ?_ he ho
    fun i => ?_
  · rw [← Y'.frame.toProj_π, ← Category.assoc, he, Y.frame.toProj_π]
  · rw [P_eq, P_eq]; exact ho

theorem freePiece_iff {O : Type} [CommRing O] (I : Ideal (MvPolynomial (Fin (N + 1)) O)) (e r : ℕ) :
    FreePiece I e r ↔ Nonempty (piece I e ≃ₗ[O] (Fin r → O)) := by
  constructor
  · rintro ⟨ev, hs, hk⟩
    exact ⟨(Submodule.quotEquivOfEq _ _ (Submodule.ext fun p => (hk p).symm)).trans (ev.quotKerEquivOfSurjective hs)⟩
  · rintro ⟨b⟩
    refine ⟨b.toLinearMap ∘ₗ Submodule.mkQ _, b.surjective.comp (Submodule.mkQ_surjective _), fun p => ?_⟩
    exact b.map_eq_zero_iff.trans (Submodule.Quotient.mk_eq_zero _)

theorem projective_of_freePiece {O : Type} [CommRing O] {I : Ideal (MvPolynomial (Fin (N + 1)) O)} {e r : ℕ}
    (h : FreePiece I e r) : Module.Projective O (piece I e) ∧ ∀ p : PrimeSpectrum O, Module.rankAtStalk (piece I e) p = r := by
  obtain ⟨b⟩ := (freePiece_iff I e r).1 h
  have : Module.Free O (piece I e) := .of_equiv b.symm
  refine ⟨inferInstance, fun p => ?_⟩
  have : Nontrivial O := p.nontrivial
  rw [Module.rankAtStalk_eq_finrank_of_free, b.finrank_eq]
  simp

theorem freePiece_point {k : Type} [Field k] {h : ℕ → ℕ} (q : Point k N h) (e : ℕ) : FreePiece q.I e (h e) := by
  have := q.finite_piece e
  have hr := q.rankAtStalk_piece e ⟨⊥, Ideal.isPrime_bot⟩
  rw [Module.rankAtStalk_eq_finrank_of_free] at hr
  exact (freePiece_iff _ _ _).2 ⟨LinearEquiv.ofFinrankEq _ _ (by simpa using hr)⟩

theorem zero_mem_vanishingForms {S : Type} [CommRing S] {Z : Scheme.{0}} (ι : Z ⟶ PP S N) (e : ℕ) : 0 ∈ vanishingForms ι e := by
  refine ⟨isHomogeneous_zero _ _ _, fun i => ?_⟩
  rw [HomogeneousLocalization.mk_eq_zero_of_num _ rfl, map_zero, map_zero]

theorem gotzmannDegree_of_subsingleton (hs : ∀ (R : Type) [CommRing R], Framed g N R → Subsingleton R) (D : ℕ) : GotzmannDegree g N D := by
  have gen {S : Type} [CommRing S] (Y : Framed g N S) (e : ℕ) (F : MvPolynomial (Fin (N + 1)) S) (_ : D ≤ e)
      (_ : F.IsHomogeneous e) : F ∈ vanishingForms Y.frame.toProj e ↔ F ∈ Ideal.span (vanishingForms Y.frame.toProj D) := by
    have := hs S Y
    have := Module.subsingleton S (MvPolynomial (Fin (N + 1)) S)
    obtain rfl : F = 0 := Subsingleton.elim _ _
    exact iff_of_true (zero_mem_vanishingForms _ _) (zero_mem _)
  refine ⟨fun {S T} _ _ h Y Y' _ => ?_, gen, fun {k} _ Y => ?_, iso_of_gen gen, fun {O k} _ _ h S Y => ?_⟩
  · have := hs T Y'
    have := Module.subsingleton T (MvPolynomial (Fin (N + 1)) T)
    exact Subsingleton.elim _ _
  · exact absurd (hs k Y) (not_subsingleton k)
  · exact absurd (hs k Y) (not_subsingleton k)

theorem gotzmannDegree_of (m : ℕ) (h : ℕ → ℕ) (hv : ∀ e, m ≤ e → h e = (N + 1) * e ^ g)
    (hgen : ∀ (A : Type) [CommRing A] (p : Point A N h), p.I = Ideal.span {f | f ∈ p.I ∧ f.IsHomogeneous m})
    (hper : ∀ (A : Type) [CommRing A] (s : Set (MvPolynomial (Fin (N + 1)) A)), (∀ p ∈ s, p.IsHomogeneous m) →
      FreePiece (.span s) m (h m) → FreePiece (.span s) (m + 1) (h (m + 1)) → ∃ p : Point A N h, p.I = .span s)
    (hpt : ∀ (R : Type) [CommRing R] (Y : Framed g N R), ∃ q : Point R N h, ∀ d, m ≤ d →
      ∀ F : MvPolynomial (Fin (N + 1)) R, F.IsHomogeneous d → (F ∈ vanishingForms Y.frame.toProj d ↔ F ∈ q.I))
    (Φ : ∀ (A : Type) [CommRing A], Point A N h → (Z : Scheme.{0}) × (Z ⟶ PP A N))
    (h₁ : ∀ (A : Type) [CommRing A] (p : Point A N h), IsClosedImmersion (Φ A p).2 ∧ Flat ((Φ A p).2 ≫ ProjSpace.π A N) ∧
      LocallyOfFinitePresentation ((Φ A p).2 ≫ ProjSpace.π A N))
    (h₂ : ∀ (A : Type) [CommRing A] (p q : Point A N h), (∃ e : (Φ A p).1 ≅ (Φ A q).1, e.hom ≫ (Φ A q).2 = (Φ A p).2) → p = q)
    (h₃ : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (p : Point A N h) (q : Point B N h),
      q.I = Ideal.map (MvPolynomial.map (algebraMap A B)) p.I → ∃ e : (Φ B q).1 ⟶ (Φ A p).1,
        IsPullback e ((Φ B q).2 ≫ ProjSpace.π B N) ((Φ A p).2 ≫ ProjSpace.π A N)
          (Spec.map (CommRingCat.ofHom (algebraMap A B))) ∧ e ≫ (Φ A p).2 = (Φ B q).2 ≫ ProjSpace.map A B N)
    (h₅ : ∀ (A : Type) [CommRing A] (p : Point A N h) (d : ℕ), m ≤ d →
      ∀ F : MvPolynomial (Fin (N + 1)) A, F.IsHomogeneous d → (F ∈ vanishingForms (Φ A p).2 d ↔ F ∈ p.I)) : GotzmannDegree g N m := by
  choose q hq using hpt
  have hspan (R : Type) [CommRing R] (Y : Framed g N R) : Ideal.span (vanishingForms Y.frame.toProj m) = (q R Y).I := by
    rw [hgen R (q R Y)]
    congr 1
    ext F
    exact ⟨fun a => ⟨(hq R Y m le_rfl F a.1).1 a, a.1⟩, fun a => (hq R Y m le_rfl F a.2).2 a.1⟩
  have hiso (R : Type) [CommRing R] (Y : Framed g N R) :
      ∃ e : Y.A ≅ (Φ R (q R Y)).1, e.hom ≫ (Φ R (q R Y)).2 = Y.frame.toProj :=
    exists_iso m _ _ Y.frame_isClosedImmersion (h₁ R _).1 fun d hd F hF => (hq R Y d hd F hF).trans (h₅ R _ d hd F hF).symm
  have gen {S : Type} [CommRing S] (Y : Framed g N S) (e : ℕ) (F : MvPolynomial (Fin (N + 1)) S) (he : m ≤ e)
      (hF : F.IsHomogeneous e) : F ∈ vanishingForms Y.frame.toProj e ↔ F ∈ Ideal.span (vanishingForms Y.frame.toProj m) := by
    rw [hspan]; exact hq S Y e he F hF
  refine ⟨fun {S T} _ _ φ Y Y' hY => ?_, gen, fun {k} _ Y e he => ?_, iso_of_gen gen,
    fun {O k} _ _ φ S Y hS hm hm' hI => ?_⟩
  · let : Algebra S T := φ.toAlgebra
    rw [hspan, hspan]
    obtain ⟨y, hy⟩ := exists_point_I_eq_map N h S T (q S Y)
    refine Eq.trans ?_ hy
    congr 1
    obtain ⟨b, hb, hc⟩ := h₃ S T (q S Y) y hy
    obtain ⟨e, he⟩ := hiso S Y
    obtain ⟨e', he'⟩ := hiso T Y'
    obtain ⟨a, ha, -, -, -, hf⟩ := hY
    have sq : IsPullback (a ≫ e.hom) (Y'.frame.toProj ≫ ProjSpace.π T N) ((Φ S (q S Y)).2 ≫ ProjSpace.π S N)
        (Spec.map (CommRingCat.ofHom (algebraMap S T))) := by
      refine IsPullback.of_iso ha (Iso.refl _) e (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
      · simp
      · simp [Y'.frame.toProj_π]
      · rw [← Category.assoc, he, Y.frame.toProj_π]; simp
      · rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    obtain ⟨j, hj, -⟩ := ProjSpace.exists_iso_hom_comp_eq_of_isPullback_of_comp_eq_map N S T _ _ _ _ _ sq
      (by rw [Category.assoc, he, hf]) _ _ _ hb hc
    refine h₂ T _ _ ⟨e'.symm ≪≫ j, ?_⟩
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, hj, ← he', Iso.inv_hom_id_assoc]
  · rw [hspan, ← hv e he]
    exact freePiece_point _ e
  · let : Algebra O k := φ.toAlgebra
    rw [← hv m le_rfl] at hm
    rw [← hv (m + 1) m.le_succ] at hm'
    obtain ⟨p, hp⟩ := hper O S hS hm hm'
    rw [hspan, ← hp] at hI
    obtain ⟨b, hb, hc⟩ := h₃ O k p (q k Y) hI
    obtain ⟨e, he⟩ := hiso k Y
    refine ⟨_, (Φ O p).2, e.hom ≫ b, (h₁ O p).1, (h₁ O p).2.1, (h₁ O p).2.2, ⟨?_, ?_⟩, fun n F hn hF => ?_⟩
    · refine IsPullback.of_iso hb e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
      · simp
      · rw [← Y.frame.toProj_π, ← he]; simp
      · simp
      · rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, hc, ← Category.assoc, he]; rfl
    · rw [← hp]; exact h₅ O p n hn F hF

end FramedGotzmannNumber

open FramedGotzmannNumber in
theorem sHilb : HilbertDegreeExists := by
  intro g N
  by_cases hP : ∃ (K : Type) (_ : Field K) (I : Ideal (MvPolynomial (Fin (N + 1)) K)),
      (∀ p ∈ I, ∀ d : ℕ, homogeneousComponent d p ∈ I) ∧ ∃ d₁ : ℕ, ∀ d : ℕ, d₁ ≤ d → (Module.finrank K (piece I d) : ℚ) =
        (Polynomial.C ((N : ℚ) + 1) * Polynomial.X ^ g).eval (d : ℚ)
  swap
  · refine ⟨2, le_rfl, gotzmannDegree_of_subsingleton (fun R _ Y => ?_) 2⟩
    by_contra hR
    have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hR
    exact (FramedPolarisedAbelianScheme.isEmpty_of_not_exists_hilbertPolynomial g N 1 hP R).false Y
  obtain ⟨D₀, hD⟩ := MvPolynomial.exists_forall_finrank_piece_succ_le_eval_and_exists_eq_eval N _ hP
  obtain ⟨D₁, hΦ⟩ := exists_closedImmersion_flat_lfp_forall_mem_iff_of_point_hilbertFunctionOf N _ hP
  obtain ⟨D₂, hF⟩ := FramedPolarisedAbelianScheme.exists_point_forall_mem_iff_frame_toProj g N 1 hP
  have hev (e : ℕ) : (Polynomial.C ((N : ℚ) + 1) * Polynomial.X ^ g).eval (e : ℚ) = (((N + 1) * e ^ g : ℕ) : ℚ) := by simp
  generalize Polynomial.C ((N : ℚ) + 1) * Polynomial.X ^ g = P at hD hΦ hF hev
  obtain ⟨m, hm₀, hm₁, hm₂, hm⟩ : ∃ m, D₀ ≤ m ∧ D₁ ≤ m ∧ D₂ ≤ m ∧ 2 ≤ m := ⟨D₀ + D₁ + D₂ + 2, by omega⟩
  obtain ⟨Φ, h₁, h₂, h₃, -, h₅⟩ := hΦ m hm₁
  have hlow : ∀ d, d < m → hilbertFunctionOf N P m d = Nat.choose (N + d) N := fun d hd => ite_eq_left hd
  have hv : ∀ e, m ≤ e → hilbertFunctionOf N P m e = (N + 1) * e ^ g := fun e he =>
    (ite_eq_right (not_lt.2 he)).trans (by rw [hev, Int.floor_natCast, Int.toNat_natCast])
  have hcast : ∀ e, m ≤ e → (hilbertFunctionOf N P m e : ℚ) = P.eval (e : ℚ) := fun e he => by rw [hv e he, hev]
  have hcast' : ∀ e, m ≤ e → (hilbertFunctionOf N P m (e + 1) : ℚ) = P.eval ((e : ℚ) + 1) := fun e he => by
    rw [hcast (e + 1) (by omega), Nat.cast_succ]
  have k₂ : ∀ e, m ≤ e → ∀ (K : Type) [Field K] (J : Ideal (MvPolynomial (Fin (N + 1)) K)),
      (∃ s : Set (MvPolynomial (Fin (N + 1)) K), (∀ p ∈ s, p.IsHomogeneous e) ∧ J = Ideal.span s) →
      Module.finrank K (piece J e) = hilbertFunctionOf N P m e →
      Module.finrank K (piece J (e + 1)) ≤ hilbertFunctionOf N P m (e + 1) := by
    intro e he K _ J hs hJ
    have h1 := (hD e (hm₀.trans he)).1 K J hs (by rw [hJ, hcast e he])
    rw [← hcast' e he] at h1
    exact_mod_cast h1
  have k₃ : ∀ e, m ≤ e → ∃ (K : Type) (_ : Field K) (J : Ideal (MvPolynomial (Fin (N + 1)) K)),
      (∃ s : Set (MvPolynomial (Fin (N + 1)) K), (∀ p ∈ s, p.IsHomogeneous e) ∧ J = Ideal.span s) ∧
      Module.finrank K (piece J e) = hilbertFunctionOf N P m e ∧
      Module.finrank K (piece J (e + 1)) = hilbertFunctionOf N P m (e + 1) := by
    intro e he
    obtain ⟨K, inst, J, hs, hJ, hJ'⟩ := (hD e (hm₀.trans he)).2
    exact ⟨K, inst, J, hs, Nat.cast_injective (R := ℚ) (hJ.trans (hcast e he).symm),
      Nat.cast_injective (R := ℚ) (hJ'.trans (hcast' e he).symm)⟩
  refine ⟨m, hm, gotzmannDegree_of m _ hv (fun A _ p => Point.I_eq_span_of_forall_finrank_piece_succ_le N m _ hlow k₂ A p)
    (fun A _ s hs a b => exists_point_I_eq_of_projective_piece_succ N m _ hlow k₂ k₃ A _ ⟨s, hs, rfl⟩
      (projective_of_freePiece a) (projective_of_freePiece b)) (fun R _ Y => ?_) Φ h₁ h₂ h₃ fun A _ p d hd F hF' => ?_⟩
  · obtain ⟨q, hq⟩ := hF m hm₂ R Y
    exact ⟨q, fun d hd F hF' => ⟨fun a => (hq d hd F hF').2 a.2, fun a => ⟨hF', (hq d hd F hF').1 a⟩⟩⟩
  · exact ⟨fun a => (h₅ A p d hd F hF').2 a.2, fun a => ⟨hF', (h₅ A p d hd F hF').1 a⟩⟩

end AbelianMotives.ClassicalResults₂.SiegelFamily
