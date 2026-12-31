import Gln.GaussianModel.RankTwo.Automorphic.Vectors.WhittakerDecay

noncomputable section
namespace Automorphic.Rankin
open NumberField Topology ComplexConjugate GaussianFoundations.Ideles RankTwoForms.Statement
open Filter hiding map map_mul map_inv map_one map_add map_smul map_zero map_sub map_neg
open MeasureTheory hiding integral
open Matrix.GeneralLinearGroup (map upperRightHom)
open mixedEmbedding (mixedSpace)
open Vectors (Fn W IsVector rightBy)
open Tate (psi different tr)
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {f : Eigenform F} {S : Finset (Place F)} {φ : Fn F} {𝔫 : Ideal (𝓞 F)} {v : Place F}

theorem exists_orbit_mean (h : IsVector f S φ) (m e : Adele F) : ∃ φ',
    (∀ P : Fn F → Prop, Convex ℝ {φ | P φ} → (∀ x ∈ cube F 0, ∀ z : Circle, P ((z : ℂ) • rightBy (upperRightHom (m * x)) φ)) → P φ') ∧
    ∀ y, W φ' (diagonalGL y 1) = if (different F).1 * (m * (y.1 - e)) ∈ integral F then W φ (diagonalGL y 1) else 0 := by
  let T (x) (φ : Fn F) := (psi (-(x * (m * e))) : ℂ) • rightBy (upperRightHom (m * x)) φ
  have add (x y φ) : T x (T y φ) = T (x + y) φ := by
    simp only [T, map_smul, smul_smul, add_mul, mul_add, neg_add, AddChar.map_add_eq_mul, Circle.coe_mul, Vectors.rightBy_mul]
  have inj (x) : Function.Injective (T x) := Function.LeftInverse.injective (g := T (-x)) fun φ => by
    rw [add]; simp [T, -Matrix.GeneralLinearGroup.upperRightHom_apply]
  obtain ⟨𝔫, n, -, E⟩ := h.level
  obtain ⟨N, p, l⟩ := exists_nat_mul_le ![m, (different F).1 * (m * e)] n
  have fix (x) (s : x ∈ small F N 0) : T x φ = φ := by
    have a : arch x = 0 := norm_le_zero_iff.1 s.1
    have : psi (x * (m * e)) = 1 := by
      rw [← Tate.psi_finite_iff (z := x * (m * e)) |>.2 (fun v => ?_) (withArch 0 1) ⟨by simp, fun v => by simp⟩]
      · congr 1; apply Adele.ext <;> simp [a]
      grw [mul_left_comm, map_mul, norm_mul, s.2 v]; exact (l 1 v).trans (absAt_le_one ..)
    ext g
    simp only [T, AddChar.map_neg_eq_inv, this, inv_one, Circle.coe_one, one_smul]
    refine E.right g (mem_congruence.2 ⟨by rw [map_upper, map_mul, a, mul_zero, AddChar.map_zero_eq_one], fun v => ?_⟩)
    rw [map_upper]; apply upper_mem_localLevel
    grw [mul_comm, map_mul, norm_mul, s.2 v]; exact l 0 v
  obtain ⟨t, i, c⟩ := (isCompact_cube (K := F) (r := 0)).elim_nhds_subcover (fun x => (· - x) ⁻¹' multiples F N)
    fun x _ => ((isOpen_multiples p).preimage (by fun_prop)).mem_nhds (by simp)
  obtain ⟨Z, mem⟩ := Set.Finite.exists_finset (s := (T · φ) '' cube F 0) <| (t.finite_toSet.image (T · φ)).subset <| by
    rintro _ ⟨x, a, rfl⟩
    obtain ⟨y, b, d⟩ := Set.mem_iUnion₂.1 (c a)
    refine ⟨y, b, ?_⟩
    simpa only [add, add_sub_cancel] using congr(T y $(fix (x - y) ⟨(sub_mem_cube a (i y b)).1.trans_eq (add_zero 0), d⟩)).symm
  have ne : (Z.card : ℝ) ≠ 0 := mod_cast Finset.card_ne_zero_of_mem ((mem _).2 ⟨0, ⟨by simp, zero_mem _⟩, rfl⟩)
  refine ⟨∑ z ∈ Z, (Z.card : ℝ)⁻¹ • z, fun P c a => c.sum_mem (by simp) (by simp [ne]) fun z b => ?_, fun y => ?_⟩
  · obtain ⟨x, d, rfl⟩ := (mem z).1 b; exact a x d _
  have val (x) : W (T x φ) (diagonalGL y 1) = psi (x * (m * (y.1 - e))) * W φ (diagonalGL y 1) := by
    simp only [T, map_smul, Vectors.W_rightBy, BoundedContinuousFunction.coe_smul, Vectors.rightBy_apply, diagonalGL_mul_upper, h.W_upper, smul_eq_mul]
    rw [← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, inv_one, mul_one]; congr 3; ring
  rw [← Finset.smul_sum, W.map_smul_of_tower, map_sum, BoundedContinuousFunction.smul_apply, BoundedContinuousFunction.sum_apply]
  split_ifs with a <;> rw [← Tate.psi_finite_iff] at a
  · rw [Finset.sum_eq_card_nsmul fun z b => ?_, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ ne]
    obtain ⟨x, d, rfl⟩ := (mem z).1 b; rw [val, a x d]; simp
  push Not at a
  obtain ⟨x, a, b⟩ := a
  have im : Z.image (T x) = Z := Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun z c => by
    obtain ⟨x', d, rfl⟩ := (mem z).1 c
    exact (mem _).2 ⟨x + x', by simpa using add_mem_small (small_one.ge a) (small_one.ge d), (add ..).symm⟩) (Z.card_image_of_injective (inj x)).ge
  refine smul_eq_zero_of_right _ (eq_zero_of_mul_eq_self_left (b := (psi (x * (m * (y.1 - e))) : ℂ)) (mt Circle.coe_eq_one.1 b) ?_)
  conv_rhs => rw [← im, Finset.sum_image (inj x).injOn]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z c => ?_
  obtain ⟨x', -, rfl⟩ := (mem z).1 c
  rw [add, val, val, add_mul, AddChar.map_add_eq_mul, Circle.coe_mul, mul_assoc]

theorem norm_entries_mul {A B : Matrix (Fin 2) (Fin 2) (v.adicCompletion F)} {q r : ℝ} (a : ∀ i j, ‖A i j‖ ≤ q) (b : ∀ i j, ‖B i j‖ ≤ r) (i j) :
    ‖(A * B) i j‖ ≤ q * r := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (norm_mul_le_of_le (a ..) (b ..)) (norm_mul_le_of_le (a ..) (b ..)))

theorem conj_mem_localLevel {k : GAt v} {x} {q r : ℝ} (i : k ∈ localLevel v ⊤) (a : ∀ i j, ‖(k.1 - 1) i j‖ ≤ q) (p : 1 ≤ r) (b : ‖x‖ ≤ r)
    (l : r * q * r ≤ absAt v 𝔫) : (upperRightHom x)⁻¹ * k * upperRightHom x ∈ localLevel v 𝔫 := by
  have key (k : GAt v) (a : ∀ i j, ‖(k.1 - 1) i j‖ ≤ q) (i j) : ‖(((upperRightHom x)⁻¹ * k * upperRightHom x).1 - 1) i j‖ ≤ absAt v 𝔫 := by
    have z := zero_le_one.trans p
    rw [← Units.inv_mul (upperRightHom x), Units.val_mul, Units.val_mul, ← sub_mul, ← mul_sub_one]
    exact (norm_entries_mul (norm_entries_mul (by simp [p, b, z]) a) (by simp [p, b, z]) i j).trans l
  refine mem_localLevel.2 ⟨key k a, ?_⟩
  rw [mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc]
  refine key _ fun c d => ?_
  have := norm_entry_mul (mem_localLevel_top.1 i).2 a c d
  rwa [mul_sub_one, Units.inv_mul, Matrix.sub_apply, norm_sub_rev] at this

end Automorphic.Rankin
