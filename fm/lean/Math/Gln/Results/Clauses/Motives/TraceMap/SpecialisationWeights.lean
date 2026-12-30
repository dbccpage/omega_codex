import Gln.Results.Clauses.Motives.Correspondences.CohomologicalSteps

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace ReciprocityAllWeights.EtaleCohomologyOfVarieties IsLocalRing
open UnitarySimilitudeShimura (Sp spectrumMap₂)
open EtaleCohomologyTheory (EtaleHypercohomology done puL DerivedArrowOver)

namespace MainClauses.ArithmeticGeometry.Chow.Special

attribute [local instance] MvPolynomial.gradedAlgebra

def IsChange {R R' : Type} [CommRing R] [CommRing R'] (ψ : R →+* R') {n : ℕ} (m : Space R' n ⟶ Space R n) : Prop :=
  IsPullback m (Space.π R' n) (Space.π R n) (spectrumMap₂ ψ) ∧
    ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ Space R' n) (a : Fin (n + 1) → B), HasCoords g a ↔ HasCoords (g ≫ m) a

theorem exists_map {Z Z' P P' S S' : Scheme.{0}} {p : Z' ⟶ Z} {t : Z' ⟶ S'} {φ : Z ⟶ P} {π : P ⟶ S} {s : S' ⟶ S} {m : P' ⟶ P} {π' : P' ⟶ S'}
    (h : IsPullback p t (φ ≫ π) s) (hm : IsPullback m π' π s) : ∃ φ' : Z' ⟶ P', φ' ≫ π' = t ∧ IsPullback p φ' φ m := by
  have w : (p ≫ φ) ≫ π = t ≫ s := by rw [Category.assoc, h.w]
  exact ⟨hm.lift _ _ w, hm.lift_snd _ _ w, IsPullback.of_bot (by rw [hm.lift_snd]; exact h) (hm.lift_fst _ _ w).symm hm⟩

theorem isProjective {R R' : Type} [CommRing R] [CommRing R'] {ψ : R →+* R'} {Z Z' : Scheme.{0}} {g : Z ⟶ Sp R} {t : Z' ⟶ Sp R'} {p : Z' ⟶ Z}
    (h : IsProjective g) (sq : IsPullback p t g (spectrumMap₂ ψ)) : IsProjective t := by
  obtain ⟨n, e, he, rfl⟩ := h
  obtain ⟨m, hm, -⟩ := Space.exists_isPullback ψ n
  obtain ⟨e', h1, h2⟩ := exists_map sq hm
  exact ⟨n, e', IsClosedImmersion.isStableUnderBaseChange.of_isPullback h2 he, h1⟩

theorem etale_of_range {Z Z' P P' : Scheme.{0}} {a : Z' ⟶ Z} {b : Z' ⟶ P'} {φ : Z ⟶ P} {x : P' ⟶ P} (sq : IsPullback a b φ x) (V : P.Opens)
    (e : Etale (φ ∣_ V)) (h : Set.range x ⊆ V) : Etale b := by
  have hr : Set.range x ⊆ Set.range V.ι := by rwa [Scheme.Opens.range_ι]
  obtain ⟨q, rfl⟩ : ∃ q, q ≫ V.ι = x := ⟨IsOpenImmersion.lift V.ι x hr, IsOpenImmersion.lift_fac _ _ _⟩
  have r := (isPullback_morphismRestrict φ V).flip
  have w : a ≫ φ = (b ≫ q) ≫ V.ι := by rw [sq.w, Category.assoc]
  have s : IsPullback (r.lift _ _ w) b (φ ∣_ V) q := IsPullback.of_right (by rw [r.lift_fst]; exact sq) (r.lift_snd _ _ w) r
  exact MorphismProperty.of_isPullback (P := @Etale) s e

theorem etale_restrict {Z Z' P P' : Scheme.{0}} {a : Z' ⟶ Z} {b : Z' ⟶ P'} {φ : Z ⟶ P} {x : P' ⟶ P} (sq : IsPullback a b φ x) (V : P.Opens)
    (e : Etale (φ ∣_ V)) : Etale (b ∣_ (x ⁻¹ᵁ V)) :=
  etale_of_range ((isPullback_morphismRestrict b (x ⁻¹ᵁ V)).flip.paste_horiz sq) V e (by rintro _ ⟨y, rfl⟩; exact y.2)

theorem exists_form {K : Type} [Field K] {d : ℕ} (V : (Space K d).Opens) (h : Nonempty V) : ∃ (F : MvPolynomial (Fin (d + 1)) K) (m : ℕ),
    F.IsHomogeneous m ∧ 0 < m ∧ F ≠ 0 ∧ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) K) F ≤ V := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨_, ⟨f, rfl⟩, hf, le⟩ := Opens.isBasis_iff_nbhd.mp (Proj.isBasis_basicOpen (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) K)) hz
  rw [Proj.basicOpen_eq_iSup_proj] at hf le
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hf
  have form : (GradedRing.proj (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) K) i f).IsHomogeneous i :=
    (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) K) f i).2
  refine ⟨_ * MvPolynomial.X 0, i + 1, form.mul (MvPolynomial.isHomogeneous_X K 0), i.succ_pos, mul_ne_zero (fun e => ?_) (MvPolynomial.X_ne_zero 0), ?_⟩
  · rw [e, Proj.basicOpen_zero] at hi
    exact hi
  · rw [Proj.basicOpen_mul]
    exact inf_le_left.trans ((le_iSup _ i).trans le)

theorem range_subset {O : Type} [CommRing O] [IsLocalRing O] {X : Scheme.{0}} (y : Sp O ⟶ X) {U : Set X} (hU : IsOpen U)
    (h : Set.range (spectrumMap₂ (residue O) ≫ y) ⊆ U) : Set.range y ⊆ U := by
  rintro _ ⟨p, rfl⟩
  have e : spectrumMap₂ (residue O) (closedPoint (ResidueField O)) = closedPoint O := comap_closedPoint (residue O)
  have m : y (spectrumMap₂ (residue O) (closedPoint (ResidueField O))) ∈ U := h ⟨closedPoint (ResidueField O), Scheme.Hom.comp_apply _ _ _⟩
  rw [e] at m
  exact ((specializes_closedPoint p).map y.continuous).mem_open hU m

variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [hO : EtaleCohomologyTheory.Trait O K] {d : ℕ}

theorem exists_lift {ϖ : O} (hϖ : residue O ϖ = 0) (h0 : ϖ ≠ 0) {mη : Space K d ⟶ Space O d} (hη : IsChange (algebraMap O K) mη)
    {ms : Space (ResidueField O) d ⟶ Space O d} (hs : IsChange (residue O) ms) (V : (Space K d).Opens) (hV : Nonempty V)
    (x : Sp (ResidueField O) ⟶ Space (ResidueField O) d) (hx : x ≫ Space.π _ d = 𝟙 _) :
    ∃ (y : Sp O ⟶ Space O d) (z : Sp K ⟶ Space K d), z ≫ Space.π K d = 𝟙 _ ∧ Set.range z ⊆ V ∧
      x ≫ ms = spectrumMap₂ (residue O) ≫ y ∧ z ≫ mη = spectrumMap₂ (algebraMap O K) ≫ y := by
  have := hO.dom
  have := hO.fr
  have := hO.cl'
  have : Infinite O := Infinite.of_surjective _ (residue_surjective (R := O))
  obtain ⟨F, m, form, pos, ne, le⟩ := exists_form V hV
  obtain ⟨a, ha⟩ := exists_coords_field x
  obtain ⟨c, hc, hF⟩ : ∃ c : Fin (d + 1) → O, (∀ i, residue O (c i) = a i) ∧ MvPolynomial.eval (fun i => algebraMap O K (c i)) F ≠ 0 := by
    by_contra H
    refine ne (MvPolynomial.funext_set (fun i => algebraMap O K '' {t | residue O t = a i}) (fun i => ?_) fun b hb => ?_)
    · obtain ⟨t, ht⟩ := residue_surjective (R := O) (a i)
      refine Set.infinite_of_injective_forall_mem (f := fun r : O => algebraMap O K (t + ϖ * r)) (fun r r' e => ?_) fun r => ⟨_, ?_, rfl⟩
      · exact mul_left_cancel₀ h0 (add_left_cancel (IsFractionRing.injective O K e))
      · change residue O (t + ϖ * r) = a i
        rw [map_add, map_mul, hϖ, zero_mul, add_zero, ht]
    · choose c h1 h2 using fun i => hb i (Set.mem_univ i)
      obtain rfl : (fun i => algebraMap O K (c i)) = b := funext h2
      rw [map_zero]
      by_contra n
      exact H ⟨c, h1, n⟩
  obtain ⟨i, hi⟩ := ha.unit
  have unit : IsUnit (c i) := (isUnit_map_iff (residue O) _).1 (by rw [hc]; exact hi)
  obtain ⟨y, y1, y2⟩ := exists_of_coords (B := .of O) (a := c) (𝟙 _) unit
  obtain ⟨z, z1, z2⟩ := exists_of_coords (B := .of K) (a := fun i => algebraMap O K (c i)) (𝟙 _) (unit.map (algebraMap O K))
  refine ⟨y, z, z2, ?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    refine le ((z1.mem_basicOpen (ρ := RingHom.id K) (z2.trans (Spec.map_id _).symm) form pos p).2 fun h => ?_)
    exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h (IsUnit.mk0 _ hF))
  · obtain rfl : (fun i => residue O (c i)) = a := funext hc
    refine ((hs.2 _ _ _).1 ha).ext (y1.comp (CommRingCat.ofHom (residue O))) ?_
    rw [Category.assoc, Category.assoc, hs.1.w, y2, ← Category.assoc, hx, Category.id_comp, Category.comp_id]
  · refine ((hη.2 _ _ _).1 z1).ext (y1.comp (CommRingCat.ofHom (algebraMap O K))) ?_
    rw [Category.assoc, Category.assoc, hη.1.w, y2, ← Category.assoc, z2, Category.id_comp, Category.comp_id]

variable (K) in
include hO in
theorem card_lift {C : Scheme.{0}} (c : C ⟶ Sp O) [Etale c] (z : Sp (ResidueField O) ⟶ C) (hz : z ≫ c = spectrumMap₂ (residue O)) :
    Nat.card {y : {y : Sp O ⟶ C // y ≫ c = 𝟙 _} // spectrumMap₂ (residue O) ≫ y.1 = z} = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  constructor
  · refine ⟨fun y y' => Subtype.ext (Subtype.ext ?_)⟩
    have w : y.1.1 ≫ c = y'.1.1 ≫ c := y.1.2.trans y'.1.2.symm
    have e : spectrumMap₂ (residue O) ≫ pullback.lift _ _ w = z ≫ pullback.diagonal c := by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.diagonal_fst, Category.comp_id, y.2]
      · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.diagonal_snd, Category.comp_id, y'.2]
    have r := range_subset (pullback.lift _ _ w) (pullback.diagonal c).isOpenEmbedding.isOpen_range (by
      rw [e]
      rintro _ ⟨p, rfl⟩
      exact ⟨z p, (Scheme.Hom.comp_apply _ _ _).symm⟩)
    have f := IsOpenImmersion.lift_fac (pullback.diagonal c) _ r
    have f1 := f =≫ pullback.fst c c
    have f2 := f =≫ pullback.snd c c
    rw [Category.assoc, pullback.diagonal_fst, pullback.lift_fst] at f1
    rw [Category.assoc, pullback.diagonal_snd, pullback.lift_snd] at f2
    exact f1.symm.trans f2
  · obtain ⟨y, h1, h2⟩ := EtaleCohomologyTheory.Van.lift_pt (K := K) (IsPullback.of_hasPullback c (spectrumMap₂ (residue O)))
      (pullback.lift z (𝟙 _) (hz.trans (Category.id_comp _).symm)) (pullback.lift_snd _ _ _)
    exact ⟨⟨⟨y, h1⟩, h2.symm.trans (pullback.lift_fst _ _ _)⟩⟩

variable {Λ : Type} [CommRing Λ]

theorem isWt {X C : Scheme.{0}} {c : C ⟶ X} [IsFinite c] {P : EtaleCohomologyTheory.D Λ X} {u : DerivedArrowOver c 0 (done Λ C) P} (hu : u.IsPush) {τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P}
    (V : X.Opens) (e : Etale (c ∣_ V)) (x : Sp O ⟶ X) (hx : Set.range x ⊆ V) (h : EtaleCohomologyTheory.IsWt u τ (spectrumMap₂ (algebraMap O K) ≫ x) fun _ => 1) :
    EtaleCohomologyTheory.IsWt u τ (spectrumMap₂ (residue O) ≫ x) fun _ => 1 := by
  have sq := IsPullback.of_hasPullback c x
  have := etale_of_range sq V e hx
  obtain ⟨P', u', τ', χ, hu', hb, hτ⟩ := EtaleCohomologyTheory.Van.exists_down sq hu τ
  have h1 := (EtaleCohomologyTheory.IsWt.bc' hb hτ (spectrumMap₂ (algebraMap O K)) fun _ => 1).1 h
  have h2 := EtaleCohomologyTheory.isWt_residue_of_section_count (K := K) hu' h1 (fun _ => 1) fun z hz => by rw [card_lift K _ z hz, Nat.cast_one]
  exact (EtaleCohomologyTheory.IsWt.bc' hb hτ (spectrumMap₂ (residue O)) fun _ => 1).2 h2

theorem hasWeight {ϖ : O} (hϖ : residue O ϖ = 0) (h0 : ϖ ≠ 0) {mη : Space K d ⟶ Space O d} (hη : IsChange (algebraMap O K) mη)
    {ms : Space (ResidueField O) d ⟶ Space O d} (hs : IsChange (residue O) ms) {Z Zη Zs : Scheme.{0}} {φ : Z ⟶ Space O d} [IsFinite φ]
    {φη : Zη ⟶ Space K d} {φs : Zs ⟶ Space (ResidueField O) d} {gη : Zη ⟶ Z} {gs : Zs ⟶ Z} (V : (Space O d).Opens) (e : Etale (φ ∣_ V))
    (ne : Nonempty (ms ⁻¹ᵁ V)) {P : EtaleCohomologyTheory.D Λ (Space K d)} {u : DerivedArrowOver φη 0 (done Λ Zη) P} {τ : DerivedArrowOver (𝟙 _) 0 (done Λ _) P}
    (p : EtaleCohomologyTheory.Van.TraceExtensionData φ φs mη gη ms gs u τ) (h : HasWeight u τ 1) : HasWeight p.φs p.τs 1 := by
  obtain ⟨W, hW, h⟩ := h
  refine ⟨ms ⁻¹ᵁ V, ne, fun x hx hV => ?_⟩
  obtain ⟨y, z, z1, z2, e1, e2⟩ := exists_lift hϖ h0 hη hs W hW x hx
  refine (EtaleCohomologyTheory.IsWt.bc' p.bs p.ws x fun _ => 1).1 ?_
  rw [e1]
  refine isWt (K := K) p.pO V e y (range_subset y V.isOpen ?_) ?_
  · rw [← e1]
    rintro _ ⟨q, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact hV ⟨q, rfl⟩
  · rw [← e2]
    exact (EtaleCohomologyTheory.IsWt.bc' p.bη p.wη z fun _ => 1).2 (h z z1 z2)

end MainClauses.ArithmeticGeometry.Chow.Special
