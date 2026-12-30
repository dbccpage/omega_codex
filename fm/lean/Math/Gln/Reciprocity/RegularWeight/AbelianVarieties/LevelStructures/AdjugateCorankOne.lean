import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.SchemeCriteria
section
open Matrix IsLocalRing
noncomputable section
namespace UnitaryVanishing
namespace UpdateColAdjugate

theorem updateCol_mulVec {κ : Type} [Field κ] {n : ℕ} (A : Matrix (Fin n) (Fin n) κ) (i : Fin n) (b y : Fin n → κ) :
    (A.updateCol i b) *ᵥ y = A *ᵥ y + y i • (b - fun k => A k i) := by
  ext k
  simp only [mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have : ∑ j, A.updateCol i b k j * y j - ∑ j, A k j * y j = y i * (b k - A k i) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · rw [updateCol_self]; ring
    · intro j _ hj; rw [updateCol_ne hj, sub_self]
    · intro h; exact absurd (Finset.mem_univ i) h
  linear_combination this

theorem adj_ne {κ : Type} [Field κ] {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) κ)
    (h : Module.finrank κ (LinearMap.ker A.mulVecLin) ≤ 1) : A.adjugate ≠ 0 := by
  intro hadj
  have hcr : ∀ i b, (A.updateCol i b).det = 0 := fun i b => by
    rw [← cramer_apply, cramer_eq_adjugate_mulVec, hadj, zero_mulVec]; rfl
  have hdet : A.det = 0 := by
    by_contra hd
    have h1 := congrFun (congrFun (adjugate_mul A) ⟨0, hn⟩) ⟨0, hn⟩
    rw [hadj, zero_mul] at h1
    simp at h1
    exact hd h1.symm
  obtain ⟨x, hx0, hx⟩ := exists_mulVec_eq_zero_iff.2 hdet
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h'; push Not at h'; exact hx0 (funext h')
  obtain ⟨b, hb⟩ : ∃ b, ∀ z, A *ᵥ z ≠ b := by
    by_contra h'; push Not at h'
    have hs : Function.Surjective A.mulVecLin := fun b => (h' b).imp fun z hz => hz
    have hin := LinearMap.injective_iff_surjective.2 hs
    exact hx0 (hin (by simp [mulVecLin_apply, hx]))
  obtain ⟨y, hy0, hy⟩ := exists_mulVec_eq_zero_iff.2 (hcr i b)
  rw [updateCol_mulVec] at hy
  have hyi : y i = 0 := by
    by_contra hyi
    apply hb (Pi.single i 1 - (y i)⁻¹ • y)
    rw [mulVec_sub, mulVec_smul, mulVec_single_one]
    have h2 : A *ᵥ y = -(y i • (b - fun k => A k i)) := eq_neg_of_add_eq_zero_left hy
    rw [h2, smul_neg, smul_smul, inv_mul_cancel₀ hyi, one_smul]
    ext k; simp [transpose_apply]
  rw [hyi, zero_smul, add_zero] at hy
  obtain ⟨v, hv⟩ := finrank_le_one_iff.1 h
  obtain ⟨c₁, hc₁⟩ := hv ⟨x, by simp [mulVecLin_apply, hx]⟩
  obtain ⟨c₂, hc₂⟩ := hv ⟨y, by simp [mulVecLin_apply, hy]⟩
  have ex := congrFun (congrArg Subtype.val hc₁) i
  have ey := congrFun (congrArg Subtype.val hc₂) i
  simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul] at ex ey
  have hvi : (v : Fin n → κ) i ≠ 0 := fun h0 => hi (by rw [← ex, h0, mul_zero])
  have hc2 : c₂ = 0 := by
    rw [hyi] at ey; exact (mul_eq_zero.1 ey).resolve_right hvi
  apply hy0
  have e2 := congrArg Subtype.val hc₂
  rw [hc2, zero_smul] at e2
  exact e2.symm

theorem exists_dvd_pow_of_mem_maximalIdeal {T : Type} [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] {δ : T} (hδ : δ ≠ 0) :
    ∃ k : ℕ, ∀ t ∈ maximalIdeal T, δ ∣ t ^ k := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible T
  obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hδ hϖ
  refine ⟨k, fun t ht => ?_⟩
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ, Ideal.mem_span_singleton] at ht
  rw [hu, Units.mul_left_dvd]
  exact pow_dvd_pow_of_dvd ht k
end UpdateColAdjugate
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryVanishing
namespace MaximalIdealFibreSum
variable {κ : Type} [Field κ] [IsAlgClosed κ]

theorem pt_of_max {R : Type} [CommRing R] [Algebra κ R] [Module.Finite κ R] (M : Ideal R) [M.IsMaximal] :
    ∃ s : R →ₐ[κ] κ, ∀ r ∈ M, s r = 0 := by
  let _ := Ideal.Quotient.field M
  have : Module.Finite κ (R ⧸ M) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ κ M).toLinearMap (Ideal.Quotient.mkₐ_surjective κ M)
  have hb : Function.Bijective (Algebra.ofId κ (R ⧸ M)) := IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨(AlgEquiv.ofBijective _ hb).symm.toAlgHom.comp (Ideal.Quotient.mkₐ κ M), fun r hr => ?_⟩
  show (AlgEquiv.ofBijective _ hb).symm (Ideal.Quotient.mkₐ κ M r) = 0
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]

theorem fib_sum {B A : Type} [CommRing B] [CommRing A] [Algebra κ B] [Algebra κ A] [Module.Finite κ B]
    [Module.Finite κ A] (φ : B →ₐ[κ] A) (m : ℕ)
    (exists_place_above₆ : ∀ I : Ideal B, I.IsMaximal →
      Module.finrank κ A ≤ m + Module.finrank κ ((I.map φ).restrictScalars κ)) (I : Ideal B) :
    Module.finrank κ A + m * Module.finrank κ (I.restrictScalars κ) ≤
      m * Module.finrank κ B + Module.finrank κ ((I.map φ).restrictScalars κ) := by
  classical
  suffices H : ∀ N, ∀ I : Ideal B, Module.finrank κ B - Module.finrank κ (I.restrictScalars κ) = N →
      Module.finrank κ A + m * Module.finrank κ (I.restrictScalars κ) ≤
        m * Module.finrank κ B + Module.finrank κ ((I.map φ).restrictScalars κ) from H _ I rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro I hN
  by_cases hI : I = ⊤
  · subst hI
    rw [Ideal.map_top, Submodule.restrictScalars_top, Submodule.restrictScalars_top, finrank_top, finrank_top]
    omega
  have hex : ∃ j, ∃ b, b ∉ I ∧ Module.finrank κ ((I ⊔ Ideal.span {b}).restrictScalars κ) = j :=
    ⟨_, 1, fun h => hI ((Ideal.eq_top_iff_one I).mpr h), rfl⟩
  obtain ⟨b, hbI, hbj⟩ := Nat.find_spec hex
  have hmin : ∀ b', b' ∉ I → Module.finrank κ ((I ⊔ Ideal.span {b}).restrictScalars κ) ≤
      Module.finrank κ ((I ⊔ Ideal.span {b'}).restrictScalars κ) := by
    intro b' hb'; rw [hbj]; exact Nat.find_min' hex ⟨b', hb', rfl⟩
  set J := I ⊔ Ideal.span {b} with hJ
  have hbJ : b ∈ J := Ideal.mem_sup_right (Ideal.mem_span_singleton_self b)
  have hIJ : I < J := lt_of_le_of_ne le_sup_left (fun e => hbI (by rw [e]; exact hbJ))
  have hlt : I.restrictScalars κ < J.restrictScalars κ :=
    lt_of_le_of_ne (fun x hx => hIJ.le hx) (fun e => hIJ.ne (Submodule.restrictScalars_injective κ B B e))
  have hdIJ := Submodule.finrank_lt_finrank_of_lt hlt
  have hdJ : Module.finrank κ (J.restrictScalars κ) ≤ Module.finrank κ B := Submodule.finrank_le _
  have ihJ := ih _ (by omega) J rfl
  let 𝔪 : Ideal B := Submodule.comap (LinearMap.mulRight B b) I
  have hmem : ∀ r, r ∈ 𝔪 ↔ r * b ∈ I := fun r => Iff.rfl
  have hmax : 𝔪.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨by rw [hmem, one_mul]; exact hbI, fun J' r hle hr hrJ' => ?_⟩
    have hrb : r * b ∉ I := fun h => hr ((hmem r).mpr h)
    have hle2 : I ⊔ Ideal.span {r * b} ≤ J := sup_le le_sup_left (by
      rw [Ideal.span_le, Set.singleton_subset_iff]; exact Ideal.mul_mem_left _ r hbJ)
    have heq : I ⊔ Ideal.span {r * b} = J := by
      have h2 : (I ⊔ Ideal.span {r * b}).restrictScalars κ = J.restrictScalars κ :=
        Submodule.eq_of_le_of_finrank_le (fun x hx => hle2 hx) (hmin (r * b) hrb)
      exact Submodule.restrictScalars_injective κ B B h2
    have hb : b ∈ I ⊔ Ideal.span {r * b} := heq ▸ hbJ
    obtain ⟨i, hi, y, hy, hiy⟩ := Submodule.mem_sup.mp hb
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    have h1 : 1 - c * r ∈ 𝔪 := by
      rw [hmem]
      have : (1 - c * r) * b = i := by linear_combination (-1 : B) * hiy
      rw [this]; exact hi
    have := J'.add_mem (hle h1) (J'.mul_mem_left c hrJ')
    simpa using this
  have hfm := exists_place_above₆ 𝔪 hmax
  set L := LinearMap.mulRight κ (φ b) with hL
  set I' := (I.map φ).restrictScalars κ with hI'
  set M' := (𝔪.map φ).restrictScalars κ with hM'
  have hJle : (J.map φ).restrictScalars κ ≤ I' ⊔ LinearMap.range L := by
    intro x hx
    have hx' : x ∈ I.map φ ⊔ Ideal.span {φ b} := by
      have : J.map φ = I.map φ ⊔ Ideal.span {φ b} := by
        rw [hJ, Ideal.map_sup, Ideal.map_span, Set.image_singleton]
      rw [← this]; exact hx
    obtain ⟨i, hi, y, hy, rfl⟩ := Submodule.mem_sup.mp hx'
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    exact Submodule.add_mem_sup hi ⟨c, rfl⟩
  have hML : M'.map L ≤ I' ⊓ LinearMap.range L := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨?_, ⟨a, rfl⟩⟩
    have hle : 𝔪.map φ ≤ Submodule.comap (LinearMap.mulRight A (φ b)) (I.map φ) := by
      rw [Ideal.map_le_iff_le_comap]; intro r hr
      show φ r * φ b ∈ I.map φ
      rw [← map_mul]; exact Ideal.mem_map_of_mem φ ((hmem r).mp hr)
    exact hle ha
  have e1 := Submodule.finrank_sup_add_finrank_inf_eq I' (LinearMap.range L)
  have e2 := LinearMap.finrank_range_add_finrank_ker L
  have e3 := LinearMap.finrank_range_add_finrank_ker (L.domRestrict M')
  rw [LinearMap.range_domRestrict] at e3
  have e4 : Module.finrank κ (LinearMap.ker (L.domRestrict M')) ≤ Module.finrank κ (LinearMap.ker L) := by
    rw [LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype]
    exact Submodule.finrank_mono inf_le_right
  have e5 := Submodule.finrank_mono hML
  have e6 := Submodule.finrank_mono hJle
  have hm1 : m * (Module.finrank κ (I.restrictScalars κ) + 1) ≤ m * Module.finrank κ (J.restrictScalars κ) :=
    Nat.mul_le_mul_left _ hdIJ
  rw [Nat.mul_add, Nat.mul_one] at hm1
  omega
end MaximalIdealFibreSum
end UnitaryVanishing
end
end
section
noncomputable section
namespace UnitaryVanishing
namespace CovectorLinearAlgebra
open Matrix CyclicChainProduct
variable {κ : Type} [Field κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M] {r : ℕ}

theorem cov_snd (B : Matrix (Fin r) (Fin r) (TrivSqZeroExt κ M)) (u : Fin r → TrivSqZeroExt κ M)
    (hu : B *ᵥ u = 0) (ρ : Fin r → κ) (hρ : ∀ i, ∑ k, ρ k * (B k i).fst = 0) :
    covectorApply ρ (fun k => ∑ i, (u i).fst • (B k i).snd) = 0 := by
  have hk : ∀ k, ∑ i, (u i).fst • (B k i).snd = - ∑ i, (B k i).fst • (u i).snd := by
    intro k
    have h1 := congrArg TrivSqZeroExt.snd (congrFun hu k)
    simp only [Matrix.mulVec, dotProduct, TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_mul,
      op_smul_eq_smul, Pi.zero_apply, TrivSqZeroExt.snd_zero,
      Finset.sum_add_distrib] at h1
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact h1
  simp only [covectorApply, hk, smul_neg, Finset.sum_neg_distrib, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, neg_eq_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_smul, hρ i, zero_smul]

theorem updateCol_mulVec' (A : Matrix (Fin r) (Fin r) κ) (j : Fin r) (b y : Fin r → κ) :
    A.updateCol j b *ᵥ y = A *ᵥ Function.update y j 0 + y j • b := by
  funext k
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Fintype.sum_eq_add_sum_compl j, Fintype.sum_eq_add_sum_compl j (fun i => A k i * _)]
  simp only [Matrix.updateCol_self, Function.update_self, mul_zero, zero_add]
  rw [add_comm, mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have : i ≠ j := by simpa using hi
  simp [Matrix.updateCol_ne this, Function.update_of_ne this]

omit [Module κᵐᵒᵖ M] [IsCentralScalar κ M] in
theorem cov_lin (B : Matrix (Fin r) (Fin r) (TrivSqZeroExt κ M)) (ρ : Fin r → κ) (c : κ) (v : Fin r → κ) :
    covectorApply ρ (fun k => ∑ i, (c • v) i • (B k i).snd) = c • covectorApply ρ (fun k => ∑ i, v i • (B k i).snd) := by
  simp only [covectorApply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul]
  exact smul_comm _ _ _

end CovectorLinearAlgebra
end UnitaryVanishing
end
end
section
noncomputable section
namespace UnitaryVanishing
namespace FrobeniusVectorKernel
open Matrix CyclicProductLinearAlgebra
variable {κ : Type} [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] {r : ℕ}

def entrywiseFrobenius₂ (x : Fin r → κ) : Fin r → κ := fun i => frobenius κ p (x i)

theorem frobeniusVec_mulVec (D : Matrix (Fin r) (Fin r) κ) (w : Fin r → κ) :
    entrywiseFrobenius₂ p (D *ᵥ w) = D.map (frobenius κ p) *ᵥ entrywiseFrobenius₂ p w := by
  funext i
  exact RingHom.map_mulVec _ _ _ i

theorem frobeniusVec_zero : entrywiseFrobenius₂ (r := r) p (0 : Fin r → κ) = 0 := by
  funext i
  simp [entrywiseFrobenius₂]

theorem frobeniusVec_smul (c : κ) (w : Fin r → κ) : entrywiseFrobenius₂ p (c • w) = frobenius κ p c • entrywiseFrobenius₂ p w := by
  funext i
  simp [entrywiseFrobenius₂]

theorem eq_zero_of_frobeniusVec_eq_zero {w : Fin r → κ} (hw : entrywiseFrobenius₂ p w = 0) : w = 0 := by
  funext i
  have := congrFun hw i
  simp only [entrywiseFrobenius₂, Pi.zero_apply] at this
  exact (frobenius_inj κ p) (by rw [this]; simp)

theorem mod_ne_self {h b₀ k : ℕ} (hb : b₀ < h) (hk1 : 1 ≤ k) (hk : k < h) : (b₀ + k) % h ≠ b₀ := by
  rcases lt_or_ge (b₀ + k) h with h1 | h1
  · rw [Nat.mod_eq_of_lt h1]; omega
  · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]; omega

variable {p} {h : ℕ} {d A : ℕ → Matrix (Fin r) (Fin r) κ} {b₀ : ℕ}

theorem push (hA : ∀ b < h, d b * A b = A ((b + 1) % h) * (d b).map (frobenius κ p)) (hb : b₀ < h) :
    ∀ k x, A ((b₀ + k) % h) *ᵥ entrywiseFrobenius₂ p (cyclicMatrixProduct d h b₀ k *ᵥ x) = cyclicMatrixProduct d h b₀ k *ᵥ (A b₀ *ᵥ entrywiseFrobenius₂ p x)
  | 0, x => by simp [cyclicMatrixProduct, Nat.mod_eq_of_lt hb]
  | k + 1, x => by
    have hc : (b₀ + k) % h < h := Nat.mod_lt _ (by omega)
    have he : (b₀ + (k + 1)) % h = ((b₀ + k) % h + 1) % h := by
      rw [Nat.mod_add_mod, add_assoc]
    rw [cyclicMatrixProduct, ← mulVec_mulVec, frobeniusVec_mulVec, he, mulVec_mulVec, ← hA _ hc, ← mulVec_mulVec, push hA hb k x,
      mulVec_mulVec]

theorem kill (hb : b₀ < h) {y : Fin r → κ} (hy : d b₀ *ᵥ y = 0) : ∀ j, cyclicMatrixProduct d h b₀ (j + 1) *ᵥ y = 0
  | 0 => by simp [cyclicMatrixProduct, Nat.mod_eq_of_lt hb, hy]
  | j + 1 => by rw [cyclicMatrixProduct, ← mulVec_mulVec, kill hb hy j, mulVec_zero]

theorem keyL (hA : ∀ b < h, d b * A b = A ((b + 1) % h) * (d b).map (frobenius κ p)) (hz : cyclicMatrixProduct d h b₀ h = 0)
    (hI : ∀ b < h, b ≠ b₀ → ∀ x, (d b).map (frobenius κ p) *ᵥ x = 0 → A b *ᵥ x = 0 → x = 0) (hb : b₀ < h)
    (x : Fin r → κ) (hx : d b₀ *ᵥ (A b₀ *ᵥ entrywiseFrobenius₂ p x) = 0) : d b₀ *ᵥ x = 0 := by
  classical
  by_contra hne
  have hP : ∃ m, cyclicMatrixProduct d h b₀ (m + 1) *ᵥ x = 0 := ⟨h - 1, by rw [Nat.sub_add_cancel (by omega), hz, zero_mulVec]⟩
  have hm : cyclicMatrixProduct d h b₀ (Nat.find hP + 1) *ᵥ x = 0 := Nat.find_spec hP
  have hmh : Nat.find hP ≤ h - 1 := Nat.find_min' hP (by rw [Nat.sub_add_cancel (by omega), hz, zero_mulVec])
  have hm0 : Nat.find hP ≠ 0 := by
    intro h0
    rw [h0] at hm
    apply hne
    simpa [cyclicMatrixProduct, Nat.mod_eq_of_lt hb] using hm
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hw : cyclicMatrixProduct d h b₀ (k + 1) *ᵥ x ≠ 0 := Nat.find_min hP (by omega)
  have hc : (b₀ + (k + 1)) % h < h := Nat.mod_lt _ (by omega)
  have hd : d ((b₀ + (k + 1)) % h) *ᵥ (cyclicMatrixProduct d h b₀ (k + 1) *ᵥ x) = 0 := by
    rw [mulVec_mulVec, ← cyclicMatrixProduct, ← Nat.succ_eq_add_one, ← hk]
    exact hm
  refine hw (eq_zero_of_frobeniusVec_eq_zero p (hI _ hc (mod_ne_self hb (by omega) (by omega)) _ ?_ ?_))
  · rw [← frobeniusVec_mulVec, hd, frobeniusVec_zero]
  · rw [push hA hb, kill hb hx]

end FrobeniusVectorKernel
end UnitaryVanishing
end
end
