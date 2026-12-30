import Gln.Results.Clauses.AbelianVarieties.Statements.HomomorphismSteps
import Gln.Results.Clauses.AbelianVarieties.Parts.Traces
import Gln.Results.Clauses.AbelianVarieties.TateModules.Uniqueness
import Gln.Results.Clauses.AbelianVarieties.TateModules.CompatibleSystem

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory AlgebraicGeometry MonObj NumberField Filter Matrix Polynomial
open scoped Classical

namespace MDegNorm

theorem range_part {E k I W : Type} [Field E] [NumberField E] [Field k] [CharZero k] [AddCommGroup W] [Module k W] {M N : ℕ}
    (z : E →ₐ[ℚ] Matrix (Fin M) (Fin M) ℚ) (u : I → E) (hu : ∀ a, ∃ (m : ℕ) (e : I), 0 < m ∧ m • a = u e)
    (C : Matrix (Fin N) (Fin M) k) (C' : Matrix (Fin M) (Fin N) k) (hC : C * C' = 1) (hC' : C' * C = 1)
    (ψ : E →+* k) (j : W →ₗ[k] (Fin N → k))
    (hr : ∀ y, y ∈ Set.range j ↔ ∀ e, (C * (z (u e)).map (Rat.castHom k) * C') *ᵥ y = ψ (u e) • y) :
    LinearMap.range (Matrix.toLin' C' ∘ₗ j) = part z ψ := by
  have inj : ∀ y y' : Fin M → k, C *ᵥ y = C *ᵥ y' ↔ y = y' := fun y y' =>
    ⟨fun hy => by simpa [Matrix.mulVec_mulVec, hC'] using congrArg (C' *ᵥ ·) hy, fun hy => by rw [hy]⟩
  ext w
  have key : ∀ X : Matrix (Fin M) (Fin M) k, (C * X * C') *ᵥ (C *ᵥ w) = C *ᵥ (X *ᵥ w) := fun X => by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hC', Matrix.mul_one]
  have h0 : w ∈ LinearMap.range (Matrix.toLin' C' ∘ₗ j) ↔ C *ᵥ w ∈ Set.range j := by
    refine exists_congr fun x => ?_
    rw [← inj, LinearMap.comp_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hC, Matrix.one_mulVec]
  rw [h0, hr]
  simp only [key, ← Matrix.mulVec_smul, inj, part, Submodule.mem_iInf, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
  refine ⟨fun H a => ?_, fun H e => H _⟩
  obtain ⟨m, e, hm, he⟩ := hu a
  have hm' : (m : k) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have H' := H e
  have hzm : (z (m • a)).map (Rat.castHom k) = (m : k) • (z a).map (Rat.castHom k) := by
    rw [map_nsmul]
    ext
    simp only [Matrix.map_apply, Matrix.smul_apply]
    simp
  rw [← he, hzm, map_nsmul, Matrix.smul_mulVec, nsmul_eq_mul, mul_smul] at H'
  exact smul_right_injective _ hm' H'

theorem induces_affine {k : Type} [Field k] {ℓ n : ℕ} [Fact ℓ.Prime] {B : AbelianVariety k} (S : Coord ℓ n B.Pt) {a π b : B.X ⟶ B.X}
    {M F N : Matrix (Fin n) (Fin n) ℚ_[ℓ]} (ha : S.Induces S (· ≫ a) M) (hπ : S.Induces S (· ≫ π) F) (hb : S.Induces S (· ≫ b) N) :
    S.Induces S (· ≫ ((a ≫ π) * b)) (F * M + N) := fun x => by
  rw [Matrix.add_mulVec, ofAdd_add, map_mul, ← Matrix.mulVec_mulVec, hπ, ha, hb]
  simp only [MonObj.comp_mul, Category.assoc]

variable {K : Type} [Field K] [NumberField K]

theorem exists_char {A : AbelianVariety K} {v : Place K} {g : ℕ} (𝓡 : Reduction A v g) :
    ∃ p : ℕ, p.Prime ∧ CharP (AlgebraicClosure (IsLocalRing.ResidueField (ringAt v))) p := by
  have : Finite (IsLocalRing.ResidueField (ringAt v)) :=
    Nat.finite_of_card_ne_zero (by rw [𝓡.card]; exact fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h))
  obtain ⟨p, hp⟩ := CharP.exists (IsLocalRing.ResidueField (ringAt v))
  exact ⟨p, CharP.prime_ringChar _ |> fun h => ringChar.eq (IsLocalRing.ResidueField (ringAt v)) p ▸ h, inferInstance⟩

theorem charpoly_int (hc : St_charpoly) {A : AbelianVariety K} {v : Place K} {g : ℕ} (𝓡 : Reduction A v g) {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : (ℓ : 𝓞 K) ∉ v.asIdeal) (T : Tate ℓ A) {σ : GaloisGroup K} (hσ : IsFrobeniusAt v σ) :
    ∃ W : ℤ[X], W.Monic ∧ (T.ρ σ).val.charpoly = W.map (Int.castRingHom _) := by
  obtain ⟨p, hp, _⟩ := exists_char 𝓡
  have := Fact.mk hp
  obtain ⟨W, hW, -, h⟩ := hc _ p 𝓡.B g 𝓡.π 𝓡.smoothB 𝓡.lifts.1
  obtain ⟨S, hS, -⟩ := (𝓡.tate ℓ T σ hℓ).2 hσ
  exact ⟨W, hW, (h ℓ _ S _ (fun h0 => hℓ ((𝓡.cast_zero ℓ).1 h0)) hS).1⟩

theorem degree_det (hc : St_charpoly) (he : St_end_ring) {A : AbelianVariety K} {v : Place K} {g : ℕ} (𝓡 : Reduction A v g) {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : (ℓ : 𝓞 K) ∉ v.asIdeal) (T : Tate ℓ A) {σ : GaloisGroup K} (hσ : IsFrobeniusAt v σ) {a b : A.X ⟶ A.X} (ha : IsMonHom a) (hb : IsMonHom b)
    {M N : Matrix (Fin T.N) (Fin T.N) ℚ_[ℓ]} (hM : T.Induces T a M) (hN : T.Induces T b N) :
    ((T.ρ σ).val * M + N).det = 𝓡.B.deg ((𝓡.bar a ≫ 𝓡.π) * 𝓡.bar b) := by
  obtain ⟨p, hp, _⟩ := exists_char 𝓡
  have := Fact.mk hp
  have := (𝓡.bar_spec a ha).1
  have := 𝓡.lifts.1
  have hm : IsMonHom ((𝓡.bar a ≫ 𝓡.π) * 𝓡.bar b) :=
    ((he _ 𝓡.B.X 𝓡.B.X (isCommMonObj_of_isProper_of_geometricallyIntegral _)).2.1 _ _ inferInstance (𝓡.bar_spec b hb).1).1
  obtain ⟨W, -, -, h⟩ := hc _ p 𝓡.B g _ 𝓡.smoothB hm
  obtain ⟨S, hS, hS'⟩ := (𝓡.tate ℓ T σ hℓ).2 hσ
  exact (h ℓ _ S _ (fun h0 => hℓ ((𝓡.cast_zero ℓ).1 h0)) (induces_affine S (hS' a M ha hM) hS (hS' b N hb hN))).2

end MDegNorm
open MDegNorm ConstituentUniqueness

theorem degree_norm (h₁ : St_det_parts) (h₂ : St_charpoly) (h₃ : St_compatible) (h₄ : St_constituent) (h₅ : St_constituent_unique) (h₆ : St_index)
    (h₇ : St_centre_field) (h₈ : St_lattice) (h₉ : St_induced) (h₁₀ : St_frobenius_exists) (h₁₁ : St_end_ring) : St_degree_norm := by
  intro K _ _ P _ g
  obtain ⟨Λ⟩ := h₈ K P.A
  obtain ⟨-, z, hz, hu, -⟩ := (h₇ K).1 P Λ
  obtain ⟨-, ⟨d₀, hd₀, -⟩, -⟩ := h₆ K P
  obtain ⟨Q, hQ⟩ := h₃ K P
  filter_upwards [hQ] with v hv 𝓡
  have hchar : ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : 𝓞 K) ∉ v.asIdeal → ∀ (ψ : P.E →+* PadicAlgCl ℓ) (n d : ℕ) (t : Rep K ℓ n) (σ : GaloisGroup K),
      Constituent P.A (P.lam ψ) d t → IsFrobeniusAt v σ → (t σ).val.charpoly = (Q v).map ψ :=
    fun ℓ _ hℓ ψ n d t σ ht ⟨𝔓, h𝔓, h𝔓', hσ⟩ => (hv ℓ hℓ ψ n d t ht 𝔓 h𝔓 h𝔓' σ).2 hσ
  have hpoly : (Q v).Monic ∧ (∀ i, IsIntegral ℤ ((Q v).coeff i)) ∧ (Q v).coeff 0 ≠ 0 := by
    obtain ⟨ℓ, hp, hℓ⟩ := PairCompatibleSystem.exists_prime v
    have := Fact.mk hp
    obtain ⟨ψ⟩ := PairCompatibleSystem.exists_embedding P.E ℓ
    obtain ⟨σ, hσ⟩ := h₁₀ K v
    obtain ⟨n, t, ht, -⟩ := h₄ K ℓ P ψ d₀ hd₀
    have hc := hchar ℓ hℓ ψ n d₀ t σ ht hσ
    obtain ⟨⟨T⟩, -⟩ := Λ.tate ℓ
    obtain ⟨j, hj, hjt⟩ := (h₅ K ℓ P.A _ n n d₀ t t ht).2.2 T
    obtain ⟨W, hW, hWc⟩ := charpoly_int h₂ 𝓡 hℓ T hσ
    have hm : ((Q v).map ψ).Monic := hc ▸ Matrix.charpoly_monic _
    refine ⟨monic_of_injective ψ.injective hm, fun i => ?_, fun h0 => ?_⟩
    · have hd := VTraces.charpoly_dvd _ ((T.ρ σ).val.map (algebraMap _ _)) j hj (hjt σ)
      rw [Matrix.charpoly_map, hWc, Polynomial.map_map, RingHom.ext_int (RingHom.comp _ _) (algebraMap ℤ _), hc] at hd
      have hi := isIntegral_coeff_of_dvd W _ hW hm hd i
      rw [coeff_map] at hi
      exact (isIntegral_algHom_iff ψ.toIntAlgHom ψ.injective).1 hi
    · have hdet := Matrix.det_eq_sign_charpoly_coeff (t σ).val
      rw [hc, coeff_map, h0, map_zero, mul_zero] at hdet
      exact (t σ).det_ne_zero hdet
  refine ⟨Q v, hpoly.1, hpoly.2.1, hpoly.2.2, fun ℓ _ hℓ ψ n d t σ ht hσ => ⟨hchar ℓ hℓ ψ n d t σ ht hσ, fun a b => ?_⟩⟩
  obtain ⟨n₀, t₀, ht₀, -⟩ := h₄ K ℓ P ψ d₀ hd₀
  obtain rfl : d = d₀ := ((h₅ K ℓ P.A _ n₀ n d₀ t₀ t ht₀).1 d ht).1
  obtain ⟨⟨T⟩, -⟩ := Λ.tate ℓ
  obtain ⟨C, C', hC, hC', hind⟩ := VTraces.exists_conj Λ T
  have hmap : ∀ e : P.A.Centre, (C * (Λ.r e.1).map (Int.cast : ℤ → ℚ_[ℓ]) * C').map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) =
      C.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) * (z (P.toImageField e)).map (Rat.castHom (PadicAlgCl ℓ)) * C'.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) := fun e => by
    rw [Matrix.map_mul, Matrix.map_mul, hz]
    congr 2
  have hD : C.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) * C'.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) = 1 := by
    rw [← Matrix.map_mul, hC, Matrix.map_one _ (map_zero _) (map_one _)]
  have hD' : C'.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) * C.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) = 1 := by
    rw [← Matrix.map_mul, hC', Matrix.map_one _ (map_zero _) (map_one _)]
  have hdeg := degree_det h₂ h₁₁ 𝓡 hℓ T hσ a.2.1 b.2.1 (hind a.1 a.2.1) (hind b.1 b.2.1)
  rw [← (h₉ K ℓ P.A P.A T T a.1 a.2.1).2.1 _ (hind a.1 a.2.1) σ] at hdeg
  have hdeg' := congrArg (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) hdeg
  rw [map_natCast, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_add _ (map_add _), Matrix.map_mul, hmap, hmap] at hdeg'
  set D := C.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))
  set D' := C'.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))
  set F := (T.ρ σ).val.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) with hF
  have hparts := h₁ P.E (PadicAlgCl ℓ) _ d z (D' * F * D) (Q v) (P.toImageField a) (P.toImageField b) fun φ => by
    obtain ⟨m, s, hs, -⟩ := h₄ K ℓ P φ d hd₀
    obtain ⟨-, -, T', j', hj'⟩ := (constituent_iff _ d s).1 hs
    obtain ⟨j, hj⟩ := hj'.move h₉ T
    refine ⟨m, (s σ).val, Matrix.toLin' D' ∘ₗ j, fun x y hxy => hj.inj ?_, range_part z P.toImageField hu D D' hD hD' φ j fun y => ?_, fun x => ?_,
      hchar ℓ hℓ φ m d s σ hs hσ⟩
    · simpa [Matrix.mulVec_mulVec, hD] using congrArg (D *ᵥ ·) hxy
    · refine (hj.range y).trans (forall_congr' fun e => ?_)
      rw [← hmap]
      exact ⟨fun H => H _ (hind e.1 e.2.1), fun H M hM => by
        rw [(h₉ K ℓ P.A P.A T T e.1 e.2.1).1.unique hM (hind e.1 e.2.1)]; exact H⟩
    · simp only [LinearMap.comp_apply, Matrix.toLin'_apply]
      rw [hj.gal, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hD, Matrix.mul_one]
  rw [← Matrix.det_conj_of_mul_eq_one hD hD', Matrix.mul_add, Matrix.add_mul] at hparts
  simp only [Matrix.mul_assoc, hD, Matrix.mul_one] at hparts hdeg'
  rw [hdeg'] at hparts
  exact_mod_cast hparts

end MainClauses.AbelianCuspForms
