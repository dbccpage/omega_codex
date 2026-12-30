import Gln.Results.Clauses.Motives.Correspondences.GeometricSteps
import Gln.Reciprocity.AllWeights.Schemes.Bertini.ProjectiveSpace

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Chow

namespace DegreeAt

variable {κ : Type} [Field κ] [IsAlgClosed κ] {Z P : Scheme.{0}}

theorem etale_iff (φ : Z ⟶ P) (V : P.Opens) : Etale (φ ∣_ V) ↔ Etale ((φ ⁻¹ᵁ V).ι ≫ φ) := by
  rw [← morphismRestrict_ι]
  exact ⟨fun _ => inferInstance, fun _ => Etale.of_comp _ V.ι⟩

theorem etale_of_le (φ : Z ⟶ P) {O O' : Z.Opens} (h : O' ≤ O) (e : Etale (O.ι ≫ φ)) : Etale (O'.ι ≫ φ) := by
  rw [← Scheme.homOfLE_ι _ h, Category.assoc]
  infer_instance

theorem quasiFinite (f : Z ⟶ P) [Etale f] : LocallyQuasiFinite f := by
  constructor
  intro U hU V hV e
  have h := f.etale_appLE hU hV e
  algebraize [(f.appLE U V e).hom]
  exact inferInstanceAs (Algebra.QuasiFinite _ _)

theorem isFinite (φ : Z ⟶ P) [IsProper φ] (V : P.Opens) [Etale (φ ∣_ V)] : IsFinite (φ ∣_ V) :=
  have := quasiFinite (φ ∣_ V)
  .of_isProper_of_locallyQuasiFinite _

theorem etale_of_forall (φ : Z ⟶ P) (W : Z.Opens) (h : ∀ x ∈ W, ∃ O : Z.Opens, x ∈ O ∧ Etale (O.ι ≫ φ)) : Etale (W.ι ≫ φ) := by
  choose O hO e using h
  have : IsZariskiLocalAtSource @Etale := HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @Etale) (fun x : W => W.ι ⁻¹ᵁ O x.1 x.2) ?_ fun x => ?_
  · refine top_le_iff.mp fun x _ => ?_
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hO x.1 x.2⟩
  · have := e x.1 x.2
    rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc]
    infer_instance

theorem card_spec (A : Type) [CommRing A] [Algebra κ A] [Algebra.Etale κ A] [Module.Finite κ A] :
    Finite (PrimeSpectrum A) ∧ (∀ x : PrimeSpectrum A, IsClosed {x}) ∧ Nat.card (PrimeSpectrum A) = Module.finrank κ A := by
  have : IsArtinianRing A := isArtinian_of_tower κ inferInstance
  have := Fintype.ofFinite (PrimeSpectrum A)
  refine ⟨inferInstance, fun x => isClosed_discrete _, ?_⟩
  rw [(Algebra.FormallyEtale.equivPiOfIsSepClosed κ A).toLinearEquiv.finrank_eq]
  simp

theorem card_points (g : Z ⟶ Spec (.of κ)) [IsFinite g] [Etale g] :
    Finite Z ∧ (∀ x : Z, IsClosed {x}) ∧ Nat.card Z = g.finrank (IsLocalRing.closedPoint κ) := by
  wlog hZ : ∃ S, Z = Spec S
  · have _ : IsAffine Z := isAffine_of_isAffineHom g
    obtain ⟨h1, h2, h3⟩ := this (Z.isoSpec.inv ≫ g) ⟨_, rfl⟩
    let e := Scheme.homeoOfIso Z.isoSpec
    refine ⟨e.toEquiv.finite_iff.mpr h1, fun x => ?_, ?_⟩
    · rw [← e.isClosed_image, Set.image_singleton]
      exact h2 _
    · rw [Scheme.Hom.finrank_comp_left_of_isIso] at h3
      exact (Nat.card_congr e.toEquiv).trans h3
  obtain ⟨S, rfl⟩ := hZ
  obtain ⟨φ, rfl⟩ := Spec.map_surjective g
  have h1 : φ.hom.Finite := (IsFinite.SpecMap_iff _).mp ‹_›
  have h2 : φ.hom.Etale := (HasRingHomProperty.Spec_iff (P := @Etale)).mp ‹_›
  let _ : Algebra κ S := φ.hom.toAlgebra
  have : Module.Finite κ S := h1
  have : Algebra.Etale κ S := h2
  obtain ⟨a, b, c⟩ := card_spec (κ := κ) S
  refine ⟨a, b, c.trans ?_⟩
  have := Scheme.Hom.finrank_SpecMap_algebraMap κ S (IsLocalRing.closedPoint κ)
  rw [Module.rankAtStalk_eq_finrank_of_free] at this
  exact this.symm

theorem card_sections (g : Z ⟶ Spec (.of κ)) [IsFinite g] [Etale g] :
    Finite {x : Spec (.of κ) ⟶ Z // x ≫ g = 𝟙 _} ∧ Nat.card {x : Spec (.of κ) ⟶ Z // x ≫ g = 𝟙 _} = g.finrank (IsLocalRing.closedPoint κ) := by
  obtain ⟨a, b, c⟩ := card_points g
  let e : {x : Spec (.of κ) ⟶ Z // x ≫ g = 𝟙 _} ≃ Z := (pointEquivClosedPoint g).trans (Equiv.subtypeUnivEquiv b)
  exact ⟨e.finite_iff.mpr a, (Nat.card_congr e).trans c⟩

def fibreEquiv {F S : Scheme.{0}} {i : F ⟶ Z} {g : F ⟶ S} {φ : Z ⟶ P} {p : S ⟶ P} (h : IsPullback i g φ p) :
    {x : S ⟶ Z // x ≫ φ = p} ≃ {x : S ⟶ F // x ≫ g = 𝟙 _} where
  toFun x := ⟨h.lift x.1 (𝟙 _) (by simpa using x.2), h.lift_snd _ _ _⟩
  invFun x := ⟨x.1 ≫ i, by rw [Category.assoc, h.w, ← Category.assoc, x.2, Category.id_comp]⟩
  left_inv x := Subtype.ext (h.lift_fst _ _ _)
  right_inv x := Subtype.ext (h.hom_ext (by simp) (by simpa using x.2.symm))

theorem card_fibre (φ : Z ⟶ P) (V : P.Opens) [IsFinite (φ ∣_ V)] [Etale (φ ∣_ V)] (p : Spec (.of κ) ⟶ P)
    (hp : p (IsLocalRing.closedPoint κ) ∈ V) :
    Finite {x : Spec (.of κ) ⟶ Z // x ≫ φ = p} ∧ Nat.card {x : Spec (.of κ) ⟶ Z // x ≫ φ = p} = (φ ∣_ V).finrank ⟨_, hp⟩ := by
  have hr : Set.range p ⊆ Set.range V.ι := by
    rintro _ ⟨y, rfl⟩
    rw [Subsingleton.elim y (IsLocalRing.closedPoint κ)]
    exact ⟨⟨_, hp⟩, rfl⟩
  obtain ⟨q, rfl⟩ : ∃ q, q ≫ V.ι = p := ⟨IsOpenImmersion.lift V.ι p hr, IsOpenImmersion.lift_fac _ _ _⟩
  have h := (IsPullback.of_hasPullback (φ ∣_ V) q).paste_horiz (isPullback_morphismRestrict φ V).flip
  obtain ⟨a, b⟩ := card_sections (pullback.snd (φ ∣_ V) q)
  replace b := b.trans (Scheme.Hom.finrank_pullback_snd _ _ _)
  exact ⟨(fibreEquiv h).finite_iff.mpr a, (Nat.card_congr (fibreEquiv h)).trans b⟩

theorem exists_point (π : P ⟶ Spec (.of κ)) [LocallyOfFiniteType π] {S : Set P} (hS : IsLocallyClosed S) (h : S.Nonempty) :
    ∃ p : Spec (.of κ) ⟶ P, p ≫ π = 𝟙 _ ∧ Set.range p ⊆ S := by
  have := LocallyOfFiniteType.jacobsonSpace π
  obtain ⟨x, hx, hc⟩ := nonempty_inter_closedPoints h hS
  refine ⟨pointOfClosedPoint π x hc, pointOfClosedPoint_comp _ _ _, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact (pointOfClosedPoint_apply π x hc y).symm ▸ hx

theorem exists_etale (π : P ⟶ Spec (.of κ)) [LocallyOfFiniteType π] (φ : Z ⟶ P) [IsProper φ] (p : Spec (.of κ) ⟶ P) (hp : p ≫ π = 𝟙 _)
    (h : ∀ x : Spec (.of κ) ⟶ Z, x ≫ φ = p → ∃ O : Z.Opens, Set.range x ⊆ O ∧ Etale (O.ι ≫ φ)) :
    ∃ V : P.Opens, p (IsLocalRing.closedPoint κ) ∈ V ∧ Etale (φ ∣_ V) := by
  let W : Z.Opens := sSup {O | Etale (O.ι ≫ φ)}
  let V : P.Opens := ⟨_, (φ.isClosedMap _ W.isOpen.isClosed_compl).isOpen_compl⟩
  refine ⟨V, ?_, (etale_iff φ V).mpr (etale_of_forall φ _ fun x hx => ?_)⟩
  · rintro ⟨x, hx, e⟩
    have hc : IsClosed {p (IsLocalRing.closedPoint κ)} := (pointEquivClosedPoint π ⟨p, hp⟩).2
    obtain ⟨y, hy, hy'⟩ := exists_point (φ ≫ π) (W.isOpen.isClosed_compl.inter (hc.preimage φ.continuous)).isLocallyClosed ⟨x, hx, e⟩
    have hm := hy' ⟨IsLocalRing.closedPoint κ, rfl⟩
    obtain ⟨O, hO, eO⟩ := h y (ext_of_apply_closedPoint_eq π (by simpa using hy) hp hm.2)
    exact hm.1 ((le_sSup eO : O ≤ W) (hO ⟨_, rfl⟩))
  · have : x ∈ W := by
      by_contra H
      exact hx ⟨x, H, rfl⟩
    obtain ⟨O, a, b⟩ := TopologicalSpace.Opens.mem_sSup.mp this
    exact ⟨O, b, a⟩

theorem hasDegree {d : ℕ} (φ : Z ⟶ Space κ d) [IsProper φ] (V : (Space κ d).Opens) [Etale (φ ∣_ V)] (p : Spec (.of κ) ⟶ Space κ d)
    (hp : p (IsLocalRing.closedPoint κ) ∈ V) :
    Finite {x : Spec (.of κ) ⟶ Z // x ≫ φ = p} ∧ HasDegree φ (Nat.card {x : Spec (.of κ) ⟶ Z // x ≫ φ = p}) := by
  have := isFinite φ V
  obtain ⟨a, b⟩ := card_fibre φ V p hp
  obtain ⟨U, hU, hpU, H⟩ := (IsLocallyConstant.iff_exists_open _).mp (φ ∣_ V).isLocallyConstant_finrank ⟨_, hp⟩
  have hle : V.ι ''ᵁ ⟨U, hU⟩ ≤ V := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  have : Etale (φ ∣_ (V.ι ''ᵁ ⟨U, hU⟩)) := (etale_iff _ _).mpr (etale_of_le φ (fun x hx => hle hx) ((etale_iff φ V).mp inferInstance))
  refine ⟨a, V.ι ''ᵁ ⟨U, hU⟩, ⟨⟨_, ⟨_, hpU, rfl⟩⟩⟩, isFinite φ _, this, fun q _ hq => ?_⟩
  have hm := hq ⟨IsLocalRing.closedPoint κ, rfl⟩
  rw [b, (card_fibre φ V q (hle hm)).2]
  apply H
  obtain ⟨y, hy, e⟩ := hm
  have : y = ⟨_, hle (hq ⟨IsLocalRing.closedPoint κ, rfl⟩)⟩ := Subtype.ext e
  exact this ▸ hy

end DegreeAt

open DegreeAt in
theorem st_degreeAt : St_degreeAt := by
  intro κ _ _ d Z φ _
  have := Space.isProper κ d
  have first : ∀ V : (Space κ d).Opens, Nonempty V → ∃ p : Spec (.of κ) ⟶ Space κ d, p ≫ Space.π κ d = 𝟙 _ ∧ Set.range p ⊆ V :=
    fun V ⟨x⟩ => exists_point _ V.isOpen.isLocallyClosed ⟨x.1, x.2⟩
  refine ⟨first, fun p hp h => ?_, fun V hV e => ?_⟩
  · obtain ⟨V, hV, e⟩ := exists_etale (Space.π κ d) φ p hp h
    exact hasDegree φ V p hV
  · by_cases hn : Nonempty (φ ⁻¹ᵁ V)
    · obtain ⟨x⟩ := hn
      obtain ⟨y, -, hy⟩ := exists_point (φ ≫ Space.π κ d) (φ ⁻¹ᵁ V).isOpen.isLocallyClosed ⟨x.1, x.2⟩
      obtain ⟨a, b⟩ := hasDegree φ V (y ≫ φ) (hy ⟨_, rfl⟩)
      have : Nonempty {x : Spec (.of κ) ⟶ Z // x ≫ φ = y ≫ φ} := ⟨⟨y, rfl⟩⟩
      exact ⟨_, b, fun _ => Nat.card_pos⟩
    · obtain ⟨p, -, hp⟩ := first V hV
      exact ⟨_, (hasDegree φ V p (hp ⟨_, rfl⟩)).2, fun h => (hn h).elim⟩

end MainClauses.ArithmeticGeometry.Chow
