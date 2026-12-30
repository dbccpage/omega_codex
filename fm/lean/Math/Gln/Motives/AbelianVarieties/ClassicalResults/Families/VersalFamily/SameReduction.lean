import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Statements

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.VersalFamily
open CategoryTheory AlgebraicGeometry
open ShtukaTheory.Abelian (Qbar HaveSameReduction Near IsPrimeOver)

attribute [local instance] MvPolynomial.gradedAlgebra

namespace PointsMeetAtPrime

theorem meet_smul {K ι : Type} [Field K] (v : AbsoluteValue K ℝ) (c d : Kˣ) (P Q : ι → K) :
    HaveSameReduction v ((c : K) • P) ((d : K) • Q) ↔ HaveSameReduction v P Q := by
  have hcd : 0 < v c * v d := mul_pos (v.pos c.ne_zero) (v.pos d.ne_zero)
  refine exists_congr fun k => exists_congr fun l => forall_congr' fun i => forall_congr' fun j => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  have h1 : (c : K) * P i * (d * Q j) - c * P j * (d * Q i) = c * d * (P i * Q j - P j * Q i) := by ring
  have h2 : v (c * P k) * v (d * Q l) = v c * v d * (v (P k) * v (Q l)) := by
    rw [map_mul, map_mul]; ring
  rw [h1, h2, map_mul, map_mul]
  exact mul_lt_mul_iff_right₀ hcd

theorem minors_iff {κ ι : Type} [Field κ] (P Q : ι → κ) (k l : ι) (hk : P k ≠ 0) (hl : Q l ≠ 0) :
    (∀ i j, P i * Q j - P j * Q i = 0) ↔ ∃ c : κˣ, P = (c : κ) • Q := by
  constructor
  · intro h
    have h1 : ∀ i, P i = P l / Q l * Q i := fun i => by
      have := h i l
      field_simp
      linear_combination this
    have h2 : P l / Q l ≠ 0 := fun h0 => hk (by rw [h1 k, h0, zero_mul])
    exact ⟨Units.mk0 _ h2, funext h1⟩
  · rintro ⟨c, rfl⟩ i j
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

theorem meet_iff {K ι : Type} [Field K] (v : AbsoluteValue K ℝ) (O : ValuationSubring K) (hO : ∀ a, a ∈ O ↔ v a ≤ 1)
    (hm : ∀ a : O, a ∈ IsLocalRing.maximalIdeal O ↔ v a < 1) (P Q : ι → O) (k l : ι) (hk : IsUnit (P k)) (hl : IsUnit (Q l)) :
    HaveSameReduction v (O.subtype ∘ P) (O.subtype ∘ Q) ↔
      ∃ c : (IsLocalRing.ResidueField O)ˣ, IsLocalRing.residue O ∘ P = (c : IsLocalRing.ResidueField O) • (IsLocalRing.residue O ∘ Q) := by
  rw [← minors_iff _ _ k l (hk.map (IsLocalRing.residue O)).ne_zero (hl.map (IsLocalRing.residue O)).ne_zero]
  have key : ∀ i j, ((IsLocalRing.residue O ∘ P) i * (IsLocalRing.residue O ∘ Q) j - (IsLocalRing.residue O ∘ P) j * (IsLocalRing.residue O ∘ Q) i = 0) ↔
      v ((O.subtype ∘ P) i * (O.subtype ∘ Q) j - (O.subtype ∘ P) j * (O.subtype ∘ Q) i) < 1 := fun i j => by
    simp only [Function.comp_apply]
    rw [← map_mul, ← map_mul, ← map_sub, IsLocalRing.residue_eq_zero_iff, hm]
    rfl
  have hu : ∀ a : O, IsUnit a → v a = 1 := fun a ha =>
    le_antisymm ((hO _).1 a.2) (not_lt.1 fun h => (hm a).2 h ha)
  simp only [key]
  constructor
  · rintro ⟨k', l', h⟩ i j
    exact (h i j).trans_le (mul_le_one₀ ((hO _).1 (P k').2) (v.nonneg _) ((hO _).1 (Q l').2))
  · intro h
    refine ⟨k, l, fun i j => (h i j).trans_eq ?_⟩
    change 1 = v (P k) * v (Q l)
    rw [hu _ hk, hu _ hl, mul_one]

theorem sp_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (φ : R →+* S) (ψ : S →+* T) : sp (ψ.comp φ) = sp ψ ≫ sp φ := by
  rw [← Spec.map_comp]
  rfl

theorem exists_lift {R K : Type} [CommRing R] [Field K] (O : ValuationSubring K) {A : Scheme.{0}} (f : A ⟶ Spec (.of R)) (hf : IsProper f)
    (φ : R →+* O) (s : Spec (.of K) ⟶ A) (hs : s ≫ f = sp (O.subtype.comp φ)) :
    ∃ s' : Spec (.of O) ⟶ A, sp O.subtype ≫ s' = s ∧ s' ≫ f = sp φ := by
  have h : UniversallyClosed f := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at h
  obtain ⟨l, h₁, h₂⟩ := (h.1 { R := O, K := K, i₁ := s, i₂ := sp φ, commSq := ⟨hs.trans (sp_comp _ _)⟩ }).exists_lift
  exact ⟨l, h₁, h₂⟩

theorem meet_proj (hC : LCoords) {R K : Type} [CommRing R] [Field K] {n : ℕ} (v : AbsoluteValue K ℝ) (O : ValuationSubring K)
    (hO : ∀ a, a ∈ O ↔ v a ≤ 1) (hm : ∀ a : O, a ∈ IsLocalRing.maximalIdeal O ↔ v a < 1) (y z : Spec (.of O) ⟶ PP R n)
    (P Q : Fin (n + 1) → K) (hP : IsCoords (sp O.subtype ≫ y) P) (hQ : IsCoords (sp O.subtype ≫ z) Q)
    (hb : (sp (IsLocalRing.residue O) ≫ y) ≫ ProjSpace.π R n = (sp (IsLocalRing.residue O) ≫ z) ≫ ProjSpace.π R n) :
    HaveSameReduction v P Q ↔ sp (IsLocalRing.residue O) ≫ y = sp (IsLocalRing.residue O) ≫ z := by
  obtain ⟨P₀, hP₀⟩ := (hC R O n).1 y inferInstance
  obtain ⟨Q₀, hQ₀⟩ := (hC R O n).1 z inferInstance
  obtain ⟨c, rfl⟩ := ((hC R K n).2.2.2 _ _ _ _ hP ((hC R O n).2.1 K O.subtype y P₀ hP₀) rfl).1 rfl
  obtain ⟨d, rfl⟩ := ((hC R K n).2.2.2 _ _ _ _ hQ ((hC R O n).2.1 K O.subtype z Q₀ hQ₀) rfl).1 rfl
  rw [meet_smul, (hC R _ n).2.2.2 _ _ _ _ ((hC R O n).2.1 _ (IsLocalRing.residue O) y P₀ hP₀)
    ((hC R O n).2.1 _ (IsLocalRing.residue O) z Q₀ hQ₀) hb]
  obtain ⟨k, -, -, hk, -⟩ := hP₀
  obtain ⟨l, -, -, hl, -⟩ := hQ₀
  exact meet_iff v O hO hm P₀ Q₀ k l hk hl

end PointsMeetAtPrime

open PointsMeetAtPrime in
theorem meet (hC : LCoords) (hV : LVal) (hOn : LOn) : MeetIffSameReduction := by
  intro g d U p v φ φ' s t P Q hp hn hs ht hP hQ
  obtain ⟨O, hO, hm, -⟩ := hV p v hp
  haveI := U.𝒜.frame_isClosedImmersion
  constructor
  · intro h
    have hx : ∀ i, U.co φ i ∈ O := fun i => (hO _).2 (hn i).1
    have hy : ∀ i, U.co φ' i ∈ O := fun i => by
      have := sub_mem (hx i) ((hO _).2 (hn i).2.le)
      rwa [sub_sub_cancel] at this
    obtain ⟨ψ, rfl⟩ := ((hOn g d U).2 Qbar).2 O φ hx
    obtain ⟨ψ', rfl⟩ := ((hOn g d U).2 Qbar).2 O φ' hy
    have hψ : (IsLocalRing.residue O).comp ψ = (IsLocalRing.residue O).comp ψ' := by
      apply (hOn g d U).1
      funext i
      change IsLocalRing.residue O (U.co ψ i) = IsLocalRing.residue O (U.co ψ' i)
      rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, hm]
      exact (hn i).2
    obtain ⟨s', rfl, hs'⟩ := exists_lift O U.𝒜.f U.𝒜.bundle.proper ψ s hs
    obtain ⟨t', rfl, ht'⟩ := exists_lift O U.𝒜.f U.𝒜.bundle.proper ψ' t ht
    refine ⟨O, hO, s', t', rfl, rfl, ?_⟩
    rw [Category.assoc] at hP hQ
    rw [← cancel_mono U.𝒜.frame.toProj, Category.assoc, Category.assoc]
    refine (meet_proj hC v O hO hm _ _ P Q hP hQ ?_).1 h
    simp only [Category.assoc]
    rw [U.𝒜.frame.toProj_π, hs', ht', ← sp_comp, ← sp_comp, hψ]
  · rintro ⟨O', hO', s', t', rfl, rfl, h⟩
    obtain rfl : O = O' := ValuationSubring.ext _ _ fun a => (hO a).trans (hO' a).symm
    rw [Category.assoc] at hP hQ
    have h' : sp (IsLocalRing.residue O) ≫ s' ≫ U.𝒜.frame.toProj = sp (IsLocalRing.residue O) ≫ t' ≫ U.𝒜.frame.toProj := by
      rw [← Category.assoc, h, Category.assoc]
    exact (meet_proj hC v O hO hm _ _ P Q hP hQ (by rw [h'])).2 h'

end AbelianMotives.ClassicalResults₂.VersalFamily
