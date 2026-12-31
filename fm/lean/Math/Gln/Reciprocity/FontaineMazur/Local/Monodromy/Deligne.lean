import Mathlib

open Module Module.End Matrix

namespace FontaineMazurTheory.Local.Monodromy

variable {k : Type} [Field k] {c α : k}

def Shifts {A : Type} [Ring A] [Algebra k A] (f g : A) (c : k) : Prop := f * g = c • (g * f)

namespace Shifts

theorem pow {A : Type} [Ring A] [Algebra k A] {f g : A} (h : Shifts f g c) (i : ℕ) : Shifts f (g ^ i) (c ^ i) := by
  have : SemiconjBy f g (c • g) := Eq.trans h (smul_mul_assoc ..).symm
  simpa [Shifts, smul_pow] using (this.pow_right i).eq

section End

variable {V : Type} [AddCommGroup V] [Module k V] {f g : End k V} (h : Shifts f g c)
include h

theorem apply (v : V) : f (g v) = c • g (f v) := LinearMap.congr_fun h v

theorem map_le (α : k) : (f.maxGenEigenspace α).map g ≤ f.maxGenEigenspace (c * α) := by
  have semi : SemiconjBy g (c • (f - α • 1)) (f - (c * α) • 1) := by
    ext v; simp [h.apply, smul_sub, mul_smul]
  rintro _ ⟨v, hv, rfl⟩
  refine (mem_maxGenEigenspace ..).2 (((mem_maxGenEigenspace ..).1 hv).imp fun j hj => ?_)
  rw [← End.mul_apply, ← (semi.pow_right j).eq, smul_pow]
  simp [hj]

omit h in
theorem _root_.FontaineMazurTheory.Local.Monodromy.exists_eigenvector [IsAlgClosed k] [FiniteDimensional k V] {W : Submodule k V}
    (ne : W ≠ ⊥) (stable : ∀ v ∈ W, f v ∈ W) : ∃ β : k, ∃ v ∈ W, v ≠ 0 ∧ f v = β • v := by
  have := Submodule.nontrivial_iff_ne_bot.2 ne
  obtain ⟨β, hβ⟩ := End.exists_eigenvalue (f.restrict stable)
  obtain ⟨v, hv⟩ := hβ.exists_hasEigenvector
  exact ⟨β, v, v.2, by simpa using hv.2, congrArg Subtype.val hv.apply_eq_smul⟩

variable [IsAlgClosed k] [FiniteDimensional k V]

theorem disjoint (hc : c ≠ 0) {S : Set k} (inj : ∀ α ∈ S, ∀ v ≠ 0, f v = α • v → g v ≠ 0) :
    Disjoint (⨆ α ∈ S, f.maxGenEigenspace α) (LinearMap.ker g) := by
  rw [disjoint_iff]
  by_contra ne
  have stable : (⨆ α ∈ S, f.maxGenEigenspace α).map f ≤ ⨆ α ∈ S, f.maxGenEigenspace α := by
    simp only [Submodule.map_iSup]
    exact iSup₂_mono fun α _ => by simpa using map_le (f := f) (g := f) (c := 1) (by simp [Shifts]) α
  obtain ⟨β, v, ⟨mem, zero⟩, ne, eq⟩ := exists_eigenvector (f := f) ne fun v hv =>
    ⟨stable ⟨v, hv.1, rfl⟩, by simpa [LinearMap.mem_ker.1 hv.2, hc] using (h.apply v).symm⟩
  refine inj β (by_contra fun out => ne ?_) v ne eq zero
  exact Submodule.disjoint_def.1 (f.independent_maxGenEigenspace.disjoint_biSup out) v
    ((mem_maxGenEigenspace ..).2 ⟨1, by simp [eq]⟩) mem

theorem finrank_map (hc : c ≠ 0) (inj : ∀ v ≠ 0, f v = α • v → g v ≠ 0) :
    finrank k ((f.maxGenEigenspace α).map g) = finrank k (f.maxGenEigenspace α) := by
  have := h.disjoint hc (S := {α}) (by simpa using inj)
  rw [iSup_singleton] at this
  rw [← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj fun a b eq => Subtype.ext (LinearMap.injOn_of_disjoint_ker le_rfl this a.2 b.2 eq)

end End

variable {n : Type} [Fintype n] [DecidableEq n] {Φ N : Matrix n n k} {v : n → k} (h : Shifts Φ N c)
include h

theorem mulVecLin : Shifts (A := End k (n → k)) Φ.mulVecLin N.mulVecLin c :=
  LinearMap.ext fun v => by simpa [smul_mulVec] using congrArg (· *ᵥ v) h

theorem transpose (hc : c ≠ 0) : Shifts Φᵀ Nᵀ c⁻¹ := by
  rw [Shifts, ← transpose_mul, ← transpose_mul, show Φ * N = _ from h, transpose_smul, inv_smul_smul₀ hc]

theorem mulVec (eq : Φ *ᵥ v = α • v) : Φ *ᵥ N *ᵥ v = (c * α) • N *ᵥ v := by
  rw [mulVec_mulVec, show Φ * N = _ from h, smul_mulVec, ← mulVec_mulVec, eq, mulVec_smul, mul_smul]

open Finset in
theorem exists_square {i : ℕ} (eq : Φ *ᵥ v = α • v) (zero : N ^ (i + 1) *ᵥ v = 0) (ne : N ^ i *ᵥ v ≠ 0) :
    ∃ B : Matrix n n k, B ≠ 0 ∧ B * Nᵀ = -N * B ∧ Φ * B * Φᵀ = (c ^ i * α ^ 2) • B := by
  let F (p : ℕ × ℕ) := (-1 : k) ^ p.1 • vecMulVec (N ^ p.1 *ᵥ v) (N ^ p.2 *ᵥ v)
  refine ⟨∑ p ∈ antidiagonal i, F p, fun e => ?_, ?_, ?_⟩
  · replace e := congrArg (N ^ i * ·) e
    simp only [mul_sum, mul_zero] at e
    rw [sum_eq_single_of_mem (0, i) (by simp)] at e
    · simp [F, mul_vecMulVec, ne] at e
    · rintro ⟨_ | a, b⟩ mem out
      · simp_all
      · have : N ^ i *ᵥ N ^ (a + 1) *ᵥ v = 0 := by
          rw [mulVec_mulVec, ← pow_add, add_left_comm, pow_add, ← mulVec_mulVec, zero, mulVec_zero]
        simp only [F, Matrix.mul_smul, mul_vecMulVec, this, zero_vecMulVec, smul_zero]
  · have := (Nat.sum_antidiagonal_succ' (n := i) (f := F)).symm.trans Nat.sum_antidiagonal_succ
    simp only [F, zero, zero_vecMulVec, vecMulVec_zero, smul_zero, zero_add] at this
    simpa [F, sum_mul, mul_sum, mul_vecMulVec, vecMulVec_mul, vecMul_transpose, pow_succ'] using this
  · simp only [mul_sum, sum_mul, smul_sum]
    refine sum_congr rfl fun p hp => ?_
    simp only [F, Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul, vecMul_transpose,
      (h.pow _).mulVec eq, smul_vecMulVec, vecMulVec_smul, ← mem_antidiagonal.1 hp]
    module

end Shifts

variable {n : Type} [Fintype n] [DecidableEq n] {Φ N : Matrix n n k} {Q w : ℕ} {m : ℤ}

theorem isRoot_iff : Φ.charpoly.IsRoot α ↔ ∃ v ≠ 0, Φ *ᵥ v = α • v := by
  rw [← Matrix.mem_spectrum_iff_isRoot_charpoly, ← spectrum_toLin', ← hasEigenvalue_iff_mem_spectrum, hasEigenvalue_iff,
    Submodule.ne_bot_iff]
  simp [and_comm]

theorem finrank_eq : finrank k (maxGenEigenspace Φ.mulVecLin α) = Φ.charpoly.rootMultiplicity α := by
  rw [LinearMap.finrank_maxGenEigenspace_eq, charpoly_mulVecLin]

def HasWeight (Q : ℕ) (m : ℤ) (α : k) : Prop := ∀ e : k →+* ℂ, ‖e α‖ ^ 2 = (Q : ℝ) ^ m

theorem norm_zpow_mul (hQ : Q ≠ 0) (e : k →+* ℂ) (j : ℤ) (α : k) :
    ‖e (Q ^ j * α)‖ ^ 2 = (Q : ℝ) ^ (2 * j) * ‖e α‖ ^ 2 := by
  simp [mul_pow, _root_.zpow_mul', zpow_ofNat]

theorem HasWeight.shift (h : HasWeight Q m α) (hQ : Q ≠ 0) (j : ℤ) {m' : ℤ} (eq : 2 * j + m = m') :
    HasWeight Q m' (Q ^ j * α) := fun e => by
  rw [norm_zpow_mul hQ, h, ← zpow_add₀ (by simpa), eq]

def weightPart (Φ : Matrix n n k) (Q : ℕ) (m : ℤ) : Submodule k (n → k) :=
  ⨆ α ∈ {α | IsIntegral ℤ α ∧ HasWeight Q m α}, maxGenEigenspace Φ.mulVecLin α

structure HasBounds (Φ N : Matrix n n k) (Q w : ℕ) : Prop where
  two_le : 2 ≤ Q
  isUnit : IsUnit Φ
  shifts : Shifts Φ N (Q : k)⁻¹
  integral : ∀ {α : k} {v}, v ≠ 0 → Φ *ᵥ v = α • v → N *ᵥ v = 0 → IsIntegral ℤ α
  upper : ∀ {α : k} {v} {i : ℕ}, v ≠ 0 → Φ *ᵥ v = α • v → N ^ i *ᵥ v = 0 →
    ∀ e : k →+* ℂ, ‖e α‖ ^ 2 ≤ (Q : ℝ) ^ (w + i - 1 : ℤ)
  lower : ∀ {α : k} {v} {i : ℕ}, v ≠ 0 → Φᵀ *ᵥ v = α • v → Nᵀ ^ i *ᵥ v = 0 →
    ∀ e : k →+* ℂ, (Q : ℝ) ^ (w - i + 1 : ℤ) ≤ ‖e α‖ ^ 2

namespace HasBounds

variable [CharZero k] (h : HasBounds Φ N Q w)
include h

theorem ne_zero : Q ≠ 0 := by have := h.two_le; omega

theorem down (i : ℕ) : Shifts Φ (N ^ i) ((Q : k) ^ (-i : ℤ)) := by simpa using h.shifts.pow i

theorem up (i : ℕ) : Shifts Φᵀ (Nᵀ ^ i) ((Q : k) ^ (i : ℤ)) := by
  simpa using (h.shifts.transpose (by simpa using h.ne_zero)).pow i

theorem exists_hasWeight (root : Φ.charpoly.IsRoot α) : IsIntegral ℤ α ∧ ∃ m, HasWeight Q m α := by
  have hQ := h.ne_zero
  have ne : α ≠ 0 := by
    rintro rfl; exact spectrum.zero_notMem k h.isUnit (mem_spectrum_iff_isRoot_charpoly.2 root)
  have step (i j : ℤ) : (Q : k) ^ i * (Q ^ j * α) = Q ^ (i + j) * α := by rw [zpow_add₀ (by simpa), mul_assoc]
  have finite : {j : ℤ | Φ.charpoly.IsRoot (Q ^ j * α)}.Finite := by
    refine (Polynomial.finite_setOf_isRoot Φ.charpoly_monic.ne_zero).preimage (f := fun j : ℤ => Q ^ j * α)
      fun i _ j _ eq => (zpow_right_strictMono₀ (a := (Q : ℚ)) (mod_cast h.two_le)).injective ?_
    exact Rat.cast_injective (α := k) (by simpa [ne] using eq)
  have mem : Φ.charpoly.IsRoot (Q ^ (0 : ℤ) * α) := by simpa using root
  obtain ⟨a, ha, top⟩ := Set.exists_max_image _ id finite ⟨0, mem⟩
  obtain ⟨b, hb, bot⟩ := Set.exists_min_image _ id finite ⟨0, mem⟩
  have dies {j : ℤ} {v} (i : ℕ) (eq : Φ *ᵥ v = (Q ^ j * α) • v) (lt : -i + j < b) : N ^ i *ᵥ v = 0 :=
    by_contra fun ne => lt.not_ge (bot _ (isRoot_iff.2 ⟨_, ne, by rw [(h.down i).mulVec eq, step]⟩))
  obtain ⟨d, hd⟩ := Int.le.dest (show b ≤ a from top b hb)
  constructor
  · obtain ⟨v, ne, eq⟩ := isRoot_iff.1 hb
    obtain ⟨j, rfl⟩ := Int.exists_eq_neg_ofNat (show b ≤ 0 from bot 0 mem)
    simpa [hQ] using ((isIntegral_natCast (R := ℤ) (B := k) Q).pow j).mul
      (h.integral ne eq (by simpa using dies 1 eq (by omega)))
  obtain ⟨v, ne, eq⟩ := isRoot_iff.1 ha
  obtain ⟨v', ne', eq'⟩ := (isRoot_iff (Φ := Φᵀ)).1 (by rw [charpoly_transpose]; exact hb)
  refine ⟨w - a - b, fun e => ?_⟩
  have upper := h.upper ne eq (dies (d + 1) eq (by omega)) e
  have lower := h.lower (i := d + 1) ne' eq' (by_contra fun ne => by
    have := isRoot_iff.2 ⟨_, ne, (h.up _).mulVec eq'⟩
    rw [charpoly_transpose, step] at this
    have := top _ this
    dsimp only [id] at this
    omega) e
  rw [norm_zpow_mul hQ] at upper lower
  rw [← le_div_iff₀' (by positivity), ← zpow_sub₀ (by simpa)] at upper
  rw [← div_le_iff₀' (by positivity), ← zpow_sub₀ (by simpa)] at lower
  exact le_antisymm (upper.trans_eq (by congr 1; omega)) (lower.trans_eq' (by congr 1; omega))

omit h [CharZero k] in
theorem eq_bot (out : ¬Φ.charpoly.IsRoot α) : maxGenEigenspace Φ.mulVecLin α = ⊥ := by
  rw [← Submodule.finrank_eq_zero, finrank_eq, Polynomial.rootMultiplicity_eq_zero out]

theorem le_weightPart (hα : HasWeight Q m α) : maxGenEigenspace Φ.mulVecLin α ≤ weightPart Φ Q m := by
  by_cases root : Φ.charpoly.IsRoot α
  · exact le_iSup₂_of_le α ⟨(h.exists_hasWeight root).1, hα⟩ le_rfl
  · simp [eq_bot root]

variable [IsAlgClosed k]

theorem iSup_eq_top : ⨆ i : ℤ, weightPart Φ Q (w + i) = ⊤ := by
  refine top_unique ((iSup_maxGenEigenspace_eq_top Φ.mulVecLin).ge.trans (iSup_le fun α => ?_))
  by_cases root : Φ.charpoly.IsRoot α
  · obtain ⟨-, m, hm⟩ := h.exists_hasWeight root
    exact le_iSup_of_le (m - w) (h.le_weightPart (by simpa using hm))
  · simp [eq_bot root]

theorem bijOn (e : k →+* ℂ) (i : ℕ) :
    Set.BijOn (N ^ i).mulVec (weightPart Φ Q (w + i)) (weightPart Φ Q (w + -i)) := by
  have hQ := h.ne_zero
  have unit (j : ℤ) : (Q : k) ^ j ≠ 0 := zpow_ne_zero _ (by simpa)
  have one : (1 : ℝ) < Q := mod_cast h.two_le
  have down := (h.down i).mulVecLin
  have up := (h.up i).mulVecLin
  have inj {α : k} (hα : HasWeight Q (w + i) α) (v) (ne : v ≠ 0) (eq : Φ *ᵥ v = α • v) : N ^ i *ᵥ v ≠ 0 := fun zero => by
    simpa [hα e, zpow_le_zpow_iff_right₀ one] using h.upper ne eq zero e
  suffices eq : (weightPart Φ Q (w + i)).map (N ^ i).mulVecLin = weightPart Φ Q (w + -i) by
    rw [← eq]
    exact (LinearMap.injOn_of_disjoint_ker le_rfl (down.disjoint (unit _) fun α hα => inj (And.right hα))).bijOn_image
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 (iSup₂_le fun α hα => ?_)) (iSup₂_le fun β hβ => ?_)
  · exact Submodule.map_le_iff_le_comap.1 ((down.map_le α).trans (h.le_weightPart (hα.2.shift hQ _ (by ring))))
  have hα := hβ.2.shift hQ i (m' := w + i) (by ring)
  have le := down.map_le (Q ^ (i : ℤ) * β)
  rw [_root_.zpow_neg, inv_mul_cancel_left₀ (unit _)] at le
  refine (Submodule.eq_of_le_of_finrank_le le ?_).ge.trans (Submodule.map_mono (h.le_weightPart hα))
  have dual := Submodule.finrank_mono (up.map_le β)
  rw [up.finrank_map (unit _) fun v ne eq zero => by
    have := h.lower ne eq zero e
    rw [hβ.2 e, zpow_le_zpow_iff_right₀ one] at this
    omega] at dual
  rw [down.finrank_map (unit _) (inj hα)]
  simpa only [finrank_eq, charpoly_transpose] using dual

end HasBounds

end FontaineMazurTheory.Local.Monodromy
