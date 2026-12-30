import Gln.Reciprocity.FontaineMazur.FineMarks.Mark.CoefficientPowerSum
import Gln.Reciprocity.FontaineMazur.Character.Galois

noncomputable section

open Polynomial NumberField

namespace FontaineMazurTheory.Fine

variable {E : Type} [Field E] {r : ℕ} {ϱ : ℝ} {P : (𝓞 E)[X]}

def rootsAt (σ : E →+* ℂ) (P : (𝓞 E)[X]) : Multiset ℂ := (P.map (σ.comp (algebraMap _ _))).roots

structure IsWeil (r : ℕ) (ϱ : ℝ) (P : (𝓞 E)[X]) : Prop where
  monic : P.Monic
  natDegree_eq : P.natDegree = r
  norm_eq : ∀ σ, ∀ z ∈ rootsAt σ P, ‖z‖ = ϱ

namespace IsWeil

theorem card_rootsAt (h : IsWeil r ϱ P) (σ : E →+* ℂ) : (rootsAt σ P).card = r := by
  rw [rootsAt, ← (IsAlgClosed.splits _).natDegree_eq_card_roots, h.monic.natDegree_map, h.natDegree_eq]

theorem map_eq (h : IsWeil r ϱ P) (σ : E →+* ℂ) :
    P.map (σ.comp (algebraMap _ _)) = ((rootsAt σ P).map (X - C ·)).prod :=
  (IsAlgClosed.splits _).eq_prod_roots_of_monic (h.monic.map _)

theorem exists_pow (h : IsWeil r ϱ P) {H : ℕ} (pos : 0 < H) : ∃ F, IsWeil r (ϱ ^ H) F ∧ P ∣ expand _ H F := by
  let b := AdjoinRoot.powerBasis' h.monic
  let M := Algebra.leftMulMatrix b.basis (AdjoinRoot.root P)
  refine ⟨(M ^ H).charpoly, ⟨Matrix.charpoly_monic _, ?_, fun σ z hz => ?_⟩, ?_⟩
  · rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; exact h.natDegree_eq
  · have char : M.charpoly = P := by
      refine eq_of_monic_of_dvd_of_natDegree_le h.monic (Matrix.charpoly_monic _) ?_ ?_
      · rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq]
        apply Algebra.leftMulMatrix_injective b.basis
        rw [← aeval_algHom_apply, map_zero]; exact Matrix.aeval_self_charpoly _
      · rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; rfl
    have := isRoot_of_mem_roots hz
    rw [← Matrix.charpoly_map, ← Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.map_pow,
      spectrum.map_pow_of_pos _ pos] at this
    obtain ⟨y, hy, rfl⟩ := this
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, char] at hy
    rw [norm_pow, h.norm_eq σ y ((mem_roots (h.monic.map _).ne_zero).2 hy)]
  · rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq, expand_aeval]
    apply Algebra.leftMulMatrix_injective b.basis
    rw [← aeval_algHom_apply, map_zero, map_pow]; exact Matrix.aeval_self_charpoly _

theorem norm_coeff_zero (h : IsWeil r ϱ P) (σ : E →+* ℂ) : ‖σ (P.coeff 0)‖ = ϱ ^ r := by
  have := congrArg (fun Q : ℂ[X] => normHom (Q.coeff 0)) (h.map_eq σ)
  simp only [coeff_zero_multiset_prod, map_multiset_prod, Multiset.map_map] at this
  rw [Multiset.map_congr (g := fun _ => ϱ) rfl fun z hz => by simpa using h.norm_eq σ z hz] at this
  simpa [h.card_rootsAt] using this

theorem coeff_normalised (h : IsWeil r ϱ P) (pos : 0 < ϱ) (σ : E →+* ℂ) (n : ℕ) :
    (((rootsAt σ P).map (· / (ϱ : ℂ))).map (X - C ·)).prod.coeff n = (ϱ ^ r)⁻¹ • ϱ ^ n • σ (P.coeff n) := by
  have ne : (ϱ : ℂ) ≠ 0 := mod_cast pos.ne'
  have (Z : Multiset ℂ) : ((Z.map (· / (ϱ : ℂ))).map (X - C ·)).prod =
      C ((ϱ : ℂ) ^ Z.card)⁻¹ * (Z.map (X - C ·)).prod.comp (C (ϱ : ℂ) * X) := by
    induction Z using Multiset.induction with
    | empty => simp
    | cons z Z ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih]
      refine Polynomial.funext fun x => ?_
      simp only [eval_mul, eval_comp, eval_sub, eval_C, eval_X, pow_succ]
      field_simp
  rw [this, ← h.map_eq, coeff_C_mul, comp_C_mul_X_coeff, h.card_rootsAt]
  simp [mul_comm]

theorem norm_normalised (h : IsWeil r ϱ P) (pos : 0 < ϱ) (σ : E →+* ℂ) :
    ∀ α ∈ (rootsAt σ P).map (· / (ϱ : ℂ)), ‖α‖ = 1 :=
  Multiset.forall_mem_map_iff.2 fun z hz => by simp [h.norm_eq σ z hz, abs_of_pos pos, pos.ne']

theorem coeff_le (h : IsWeil r ϱ P) (pos : 0 < ϱ) (σ : E →+* ℂ) (n : ℕ) : ‖ϱ ^ n • σ (P.coeff n)‖ ≤ 2 ^ r * ϱ ^ r := by
  have := (coeff_le_coeffSum one_pos _ n).trans
    (coeffSum_prod_le one_pos le_rfl fun α hα => (h.norm_normalised pos σ α hα).le)
  rwa [h.coeff_normalised pos, Real.rpow_one, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀' (by positivity), Multiset.card_map, h.card_rootsAt] at this

theorem coeff_sub_le (h : IsWeil r ϱ P) (pos : 0 < ϱ) {σ : E →+* ℂ} {η : ℝ}
    (near : ‖(rootsAt σ P).sum / ϱ - r‖ ≤ η) (n : ℕ) :
    ‖(ϱ ^ r)⁻¹ • ϱ ^ n • σ (P.coeff n) - ((X - 1) ^ r : ℂ[X]).coeff n‖ ≤ 3 ^ r * √(2 * η) := by
  have unit := h.norm_normalised pos σ
  have sum (Z : Multiset ℂ) (unit : ∀ α ∈ Z, ‖α‖ = 1) : (Z.map (‖1 - ·‖ ^ 2)).sum = 2 * (Z.card - Z.sum).re := by
    induction Z using Multiset.induction with
    | empty => simp
    | cons α Z ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih fun β hβ => unit β (by simp [hβ]), norm_sub_sq_real,
        unit α (by simp)]
      simp; ring
  have := (coeff_le_coeffSum one_pos _ n).trans (coeffSum_prod_sub_le one_pos le_rfl (Real.sqrt_nonneg (2 * η))
    (fun α hα => (unit α hα).le) fun α hα => ?_)
  · rwa [coeff_sub, h.coeff_normalised pos, Real.rpow_one, Multiset.card_map, h.card_rootsAt] at this
  rw [Real.rpow_one]
  refine Real.le_sqrt_of_sq_le ((Multiset.single_le_sum (Multiset.forall_mem_map_iff.2 fun _ _ => sq_nonneg _) _
    (Multiset.mem_map_of_mem (‖1 - ·‖ ^ 2) hα)).trans ?_)
  rw [sum _ unit, Multiset.card_map, h.card_rootsAt, Multiset.sum_map_div, Multiset.map_id']
  gcongr
  exact (Complex.re_le_norm _).trans (by rwa [norm_sub_rev])

end IsWeil

open Character

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {ℓ : ℕ} [Fact ℓ.Prime] {bad : Finset ℕ}
  {H : Subgroup Gal(Ω/ℚ)} {p w : ℕ} {φ : Gal(Ω/ℚ)} {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ} {j : E →+* PadicAlgCl ℓ}

theorem rootsAt_comp {Z : Multiset (PadicAlgCl ℓ)} (eq : P.map (j.comp (algebraMap _ _)) = (Z.map (X - C ·)).prod)
    (σ : PadicAlgCl ℓ →+* ℂ) : rootsAt (σ.comp j) P = Z.map σ := by
  rw [rootsAt, RingHom.comp_assoc, ← map_map, eq, (IsAlgClosed.splits _).roots_map, roots_multiset_prod_X_sub_C]

theorem isWeil_of_map_eq [NumberField E] (h : IsPureTrace bad ⊤ w τ) (rank : τ 1 = r) (hφ : IsGoodFrobenius bad p φ)
    (eq : P.map (j.comp (algebraMap _ _)) = ((eigenvalues τ φ).map (X - C ·)).prod) : IsWeil r (√p ^ w) P := by
  have monic : P.Monic := monic_of_injective (f := j.comp (algebraMap (𝓞 E) E))
    (j.injective.comp RingOfIntegers.coe_injective) (eq ▸ monic_multiset_prod_of_monic _ _ fun _ _ => monic_X_sub_C _)
  refine ⟨monic, ?_, fun ι z hz => ?_⟩
  · rw [← monic.natDegree_map (j.comp (algebraMap _ _)), eq, natDegree_multiset_prod_X_sub_C_eq_card]
    simpa [rank] using (h.isTrace.apply_pow (g := φ) trivial 0).symm
  obtain ⟨σ, rfl⟩ := exists_complexEmbedding j ι
  obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 (rootsAt_comp eq σ ▸ hz)
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), (h.pure hφ 1 trivial α (by simpa)).norm_sq, pow_right_comm,
    Real.sq_sqrt (by positivity)]
  simp

end FontaineMazurTheory.Fine
