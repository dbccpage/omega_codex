import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamilySchemes.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.HomogeneousCoordinates
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.ProjectiveOpenSets

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial HomogeneousLocalization
open VersalFamily (sp PP IsCoords)
open VersalFamily.HomogeneousCoords

attribute [local instance] MvPolynomial.gradedAlgebra

namespace ProjectiveLocalCoords
variable {S B : Type} [CommRing S] [CommRing B] {N : ℕ}

theorem smul_coords {y : Spec (.of B) ⟶ PP S N} {P : Fin (N + 1) → B} (h : IsCoords y P) {c : B} (hc : IsUnit c) :
    IsCoords y fun l => c * P l := by
  obtain ⟨i, ψ, e, hu, hψ⟩ := h
  exact ⟨i, ψ, e, hc.mul hu, fun j => by rw [mul_left_comm, hψ]⟩

def IsCoordinatesOnBasicOpen (y : Spec (.of B) ⟶ PP S N) (f : B) (o : Fin (N + 1) → B) : Prop :=
  ∀ (T : Type) [CommRing T] (φ : B →+* T), IsUnit (φ f) → IsCoords (sp φ ≫ y) (φ ∘ o)

theorem exists_on (y : Spec (.of B) ⟶ PP S N) (p : PrimeSpectrum B) : ∃ f, f ∉ p.asIdeal ∧ ∃ o, IsCoordinatesOnBasicOpen y f o := by
  have htop := Proj.iSup_basicOpen_eq_top (homogeneousSubmodule (Fin (N + 1)) S) _ (ProjSpace.irrelevant_le_span_X S N)
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (htop.ge (Set.mem_univ (y p)))
  obtain ⟨_, ⟨f, rfl⟩, hpf, hf⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp (PrimeSpectrum.isBasis_basic_opens (R := B))
    (U := y ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule (Fin (N + 1)) S) (X i)) (x := p) hi
  let L := Localization.Away f
  have h2 : Set.range (sp (algebraMap B L) ≫ y) ⊆ Set.range (ch S N i) := by
    rintro _ ⟨z, rfl⟩
    change y (sp (algebraMap B L) z) ∈ (ch S N i).opensRange
    rw [Proj.opensRange_awayι]
    exact hf ((PrimeSpectrum.localization_away_comap_range L f).le ⟨z, rfl⟩)
  obtain ⟨ψ, hψ⟩ := specMap_surjective (IsOpenImmersion.lift (ch S N i) _ h2)
  have h3 : IsCoords (sp (algebraMap B L) ≫ y) fun j => ψ (ProjSpace.ratio S N i j) := by
    refine ⟨i, ψ, ?_, ?_, fun j => ?_⟩
    · rw [hψ]; exact (IsOpenImmersion.lift_fac _ _ _).symm
    · simp only [ProjSpace.ratio_self, map_one, isUnit_one]
    · simp only [ProjSpace.ratio_self, map_one, mul_one]
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers f) fun j => ψ (ProjSpace.ratio S N i j)
  choose o ho using hc
  refine ⟨f, hpf, o, fun T _ φ hu => ?_⟩
  have h4 := comp_coords (IsLocalization.Away.lift (S := L) f hu) (smul_coords h3 (IsLocalization.map_units L c))
  rw [← Category.assoc, sp_comp, IsLocalization.Away.lift_comp] at h4
  convert h4 using 1
  funext j
  simp only [Function.comp_apply]
  rw [← Algebra.smul_def, ← ho, IsLocalization.Away.lift_eq]

theorem minors {y : Spec (.of B) ⟶ PP S N} {f g : B} {o q : Fin (N + 1) → B} (ho : IsCoordinatesOnBasicOpen y f o) (hq : IsCoordinatesOnBasicOpen y g q) (l m : Fin (N + 1)) :
    ∃ n : ℕ, (f * g) ^ n * (o l * q m) = (f * g) ^ n * (o m * q l) := by
  let L := Localization.Away (f * g)
  obtain ⟨c, hc⟩ := unit_of_eq (ho L (algebraMap B L) (IsLocalization.Away.isUnit_of_dvd (f * g) (dvd_mul_right _ _)))
    (hq L (algebraMap B L) (IsLocalization.Away.isUnit_of_dvd (f * g) (dvd_mul_left _ _)))
  refine IsLocalization.Away.exists_of_eq (S := L) (f * g) ?_
  have h (j) : algebraMap B L (o j) = c * algebraMap B L (q j) := congrFun hc j
  rw [map_mul, map_mul, h, h]
  ring

theorem local_coords (y : Spec (.of B) ⟶ PP S N) : ∃ (r : ℕ) (o : Fin r → Fin (N + 1) → B),
    ∀ (T : Type) [CommRing T] [IsLocalRing T] (φ : B →+* T) (P), IsCoords (sp φ ≫ y) P →
      (∀ j, ∃ c : T, φ ∘ o j = c • P) ∧ ∃ j i, IsUnit (φ (o j i)) := by
  have htop : Ideal.span {f | ∃ o, IsCoordinatesOnBasicOpen y f o} = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨f, hf, ho⟩ := exists_on y ⟨M, hM.isPrime⟩
    exact hf (hle (Ideal.subset_span ho))
  obtain ⟨t, ht, hspan⟩ := (Ideal.span_eq_top_iff_finite _).mp htop
  let f : Fin t.card → B := fun a => t.equivFin.symm a
  have hmem : ∀ a, ∃ o, IsCoordinatesOnBasicOpen y (f a) o := fun a => ht (t.equivFin.symm a).2
  choose o ho using hmem
  choose n hn using fun x : (Fin t.card × Fin t.card) × Fin (N + 1) × Fin (N + 1) => minors (ho x.1.1) (ho x.1.2) x.2.1 x.2.2
  obtain ⟨M, hM⟩ := (Set.finite_range n).bddAbove
  have hmin (a b l m) : (f a * f b) ^ M * (o a l * o b m) = (f a * f b) ^ M * (o a m * o b l) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (hM ⟨((a, b), l, m), rfl⟩)
    have := hn ((a, b), l, m)
    simp only at this
    rw [pow_add, mul_assoc, this, ← mul_assoc]
  refine ⟨t.card, fun a l => f a ^ M * o a l, fun T _ _ φ P hP => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b, IsUnit (φ (f b)) := by
    by_contra hn
    have hle : Ideal.span (t : Set B) ≤ (IsLocalRing.maximalIdeal T).comap φ := by
      refine Ideal.span_le.mpr fun x hx hu => hn ⟨t.equivFin ⟨x, hx⟩, ?_⟩
      simpa only [f, Equiv.symm_apply_apply] using hu
    have h1 : φ 1 ∈ IsLocalRing.maximalIdeal T := hle (hspan.ge Submodule.mem_top)
    exact h1 (isUnit_one.map φ)
  obtain ⟨c, hc⟩ := unit_of_eq (ho b T φ hb) hP
  have h (j) : φ (o b j) = c * P j := congrFun hc j
  obtain ⟨k, -, -, ⟨u, hu⟩, -⟩ := hP
  refine ⟨fun a => ⟨φ (f a ^ M * o a k) * ↑u⁻¹, funext fun l => ?_⟩, b, k, ?_⟩
  · have h1 := congrArg φ (hmin a b l k)
    simp only [map_mul, map_pow, h, ← hu, mul_pow] at h1
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_pow]
    refine (((hb.pow M).mul c.isUnit).mul u.isUnit).mul_left_cancel ?_
    linear_combination h1 - (φ (f b) ^ M * c * φ (f a) ^ M * φ (o a k) * P l) * u.mul_inv
  · simp only [map_mul, map_pow, h, ← hu]
    exact (hb.pow M).mul (c.isUnit.mul u.isUnit)

theorem mk_eq_eval₂ (i : Fin (N + 1)) {G : MvPolynomial (Fin (N + 1)) S} {e : ℕ} (hG : G.IsHomogeneous e)
    (h : G ∈ homogeneousSubmodule (Fin (N + 1)) S (e • 1)) :
    Away.mk (homogeneousSubmodule (Fin (N + 1)) S) (ProjSpace.X_mem_one S N i) e G h =
      eval₂ (algebraMap S (AffineChartRing₂ S N i)) (ProjSpace.ratio S N i) G := by
  apply HomogeneousLocalization.val_injective
  let L := Localization.Away (X i : MvPolynomial (Fin (N + 1)) S)
  let v : AffineChartRing₂ S N i →+* L := algebraMap _ _
  let a : MvPolynomial (Fin (N + 1)) S →+* L := algebraMap _ _
  let w : Submonoid.powers (X i : MvPolynomial (Fin (N + 1)) S) := ⟨X i ^ 1, 1, rfl⟩
  let c : L := Localization.mk 1 w
  have h1 : v ∘ ProjSpace.ratio S N i = fun j => (a ∘ X) j * c := by
    funext j
    change Localization.mk (X j) w = Localization.mk (X j) 1 * Localization.mk 1 w
    rw [Localization.mk_mul, mul_one, one_mul]
  have h2 : v.comp (algebraMap S (AffineChartRing₂ S N i)) = a.comp C := RingHom.ext fun r => ProjSpace.val_algebraMap S N i r
  change _ = v _
  rw [eval₂_comp_left, h1, h2, VersalFamily.ProjectiveBasicOpens.eval₂_scale _ _ _ hG, ← eval₂_comp_left, eval₂_eta, Away.val_mk]
  change _ = Localization.mk G 1 * Localization.mk 1 w ^ e
  rw [Localization.mk_pow, Localization.mk_mul, one_pow, mul_one, one_mul]
  congr 1
  exact Subtype.ext (by simp [w])

theorem exists_chart {y : Spec (.of B) ⟶ PP S N} {P : Fin (N + 1) → B} (h : IsCoords y P) {ψ : S →+* B}
    (hy : y ≫ ProjSpace.π S N = sp ψ) {i : Fin (N + 1)} (hi : IsUnit (P i)) : ∃ χ : AffineChartRing₂ S N i →+* B, y = sp χ ≫ ch S N i ∧
      χ.comp (algebraMap S (AffineChartRing₂ S N i)) = ψ ∧ ∀ j, χ (ProjSpace.ratio S N i j) * P i = P j := by
  let _ : Algebra S B := ψ.toAlgebra
  obtain ⟨u, hu⟩ := hi
  obtain ⟨χ, hχ⟩ := ProjSpace.exists_algHom_away_apply_ratio_eq S N i (fun k => P k * ↑u⁻¹) (by simp only [← hu, Units.mul_inv])
  have h1 : χ.toRingHom.comp (algebraMap S (AffineChartRing₂ S N i)) = ψ := RingHom.ext fun r => χ.commutes r
  have h2 (j) : χ.toRingHom (ProjSpace.ratio S N i j) * P i = P j := by
    change χ _ * _ = _
    rw [hχ, ← hu, Units.inv_mul_cancel_right]
  refine ⟨χ.toRingHom, eq_of_unit 1 (P' := P) (by simpa using h) ⟨i, χ.toRingHom, rfl, ⟨u, hu⟩, h2⟩ ?_, h1, h2⟩
  rw [hy, chart_π, h1]

theorem exists_extension {A : Type} [CommRing A] {Z : Scheme.{0}} (y : Spec (.of B) ⟶ Z) [IsClosedImmersion y]
    (x : Spec (.of A) ⟶ Z) (b : B) : ∃ a : A, ∀ (k : Type) [CommRing k] (φ : B →+* k) (χ : A →+* k),
      sp φ ≫ y = sp χ ≫ x → φ b = χ a := by
  obtain ⟨I, e, he⟩ := IsClosedImmersion.Spec_iff.mp (inferInstance : IsClosedImmersion (pullback.snd y x))
  obtain ⟨β, hβ⟩ := specMap_surjective (A := B) (B := A ⧸ I) (e.inv ≫ pullback.fst y x)
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (β b)
  refine ⟨a, fun k _ φ χ h => ?_⟩
  obtain ⟨w, hw⟩ := specMap_surjective (A := A ⧸ I) (B := k) (pullback.lift _ _ h ≫ e.hom)
  have h1 : w.comp β = φ := by
    apply ringHom_eq_of_specMap_eq₅
    rw [← sp_comp, hw, hβ, Category.assoc, e.hom_inv_id_assoc, pullback.lift_fst]
  have h2 : w.comp (Ideal.Quotient.mk I) = χ := by
    apply ringHom_eq_of_specMap_eq₅
    rw [← sp_comp, hw, Category.assoc]
    exact (congrArg (pullback.lift _ _ h ≫ ·) he.symm).trans (pullback.lift_snd _ _ _)
  rw [← h1, ← h2, RingHom.comp_apply, RingHom.comp_apply, ha]

theorem exists_form {ψ : S →+* B} (y : Spec (.of B) ⟶ PP S N) [IsClosedImmersion y] (hy : y ≫ ProjSpace.π S N = sp ψ) (b : B)
    (i : Fin (N + 1)) : ∃ (e : ℕ) (G : MvPolynomial (Fin (N + 1)) S), G.IsHomogeneous e ∧
      ∀ (k : Type) [Field k] (φ : B →+* k) (P), IsCoords (sp φ ≫ y) P → φ b * P i ^ e = eval₂ (φ.comp ψ) P G := by
  obtain ⟨a, ha⟩ := exists_extension y (ch S N i) b
  obtain ⟨e, G, hG, rfl⟩ := Away.mk_surjective _ (ProjSpace.X_mem_one S N i) a
  have hG' : G.IsHomogeneous e := by simpa using hG
  refine ⟨e + 1, G * X i, hG'.mul (isHomogeneous_X S i), fun k _ φ P hP => ?_⟩
  rw [eval₂_mul, eval₂_X, pow_succ, ← mul_assoc]
  by_cases h0 : P i = 0
  · rw [h0, mul_zero, mul_zero]
  obtain ⟨χ, h1, h2, h3⟩ := exists_chart hP (ψ := φ.comp ψ) (by rw [Category.assoc, hy, sp_comp]) (Ne.isUnit h0)
  rw [ha k φ χ h1, mk_eq_eval₂ i hG', eval₂_comp_left, ← VersalFamily.ProjectiveBasicOpens.eval₂_scale _ _ _ hG', h2]
  congr 2
  exact funext h3

end ProjectiveLocalCoords

theorem sLocal : VersalFamilyInputs → SLocal := fun _ _ _ _ _ _ _ y hy =>
  ⟨ProjectiveLocalCoords.local_coords y, fun _ b i => ProjectiveLocalCoords.exists_form y hy b i⟩

end AbelianMotives.ClassicalResults₂.SiegelFamily
