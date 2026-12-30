import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.SenTraceBound
section

open scoped Matrix

namespace PhiModuleTheory.X.MatrixDistanceFiltration
noncomputable section

section
variable {A : Type} [CommRing A] {n : ℕ} (k : Fin n → ℤ)

def EntriesVanishBelowDistance (s : ℤ) (M : Matrix (Fin n) (Fin n) A) : Prop := ∀ i j, k i - k j < s → M i j = 0
def pr (s : ℤ) (M : Matrix (Fin n) (Fin n) A) : Matrix (Fin n) (Fin n) A :=
  Matrix.of fun i j => if k i - k j = s then M i j else 0

variable {k}
theorem distancePart_apply (s : ℤ) (M : Matrix (Fin n) (Fin n) A) (i j) :
    pr k s M i j = if k i - k j = s then M i j else 0 := rfl

theorem entriesVanishBelowDistance_zero (s : ℤ) : EntriesVanishBelowDistance k s (0 : Matrix (Fin n) (Fin n) A) := fun _ _ _ => rfl
theorem entriesVanishBelowDistance_zero_one : EntriesVanishBelowDistance k 0 (1 : Matrix (Fin n) (Fin n) A) := fun i j h => by
  rw [Matrix.one_apply_ne]; rintro rfl; simp at h
theorem EntriesVanishBelowDistance.add {s : ℤ} {M N : Matrix (Fin n) (Fin n) A} (a : EntriesVanishBelowDistance k s M) (b : EntriesVanishBelowDistance k s N) : EntriesVanishBelowDistance k s (M + N) :=
  fun i j h => by rw [Matrix.add_apply, a i j h, b i j h, add_zero]
theorem EntriesVanishBelowDistance.neg {s : ℤ} {M : Matrix (Fin n) (Fin n) A} (a : EntriesVanishBelowDistance k s M) : EntriesVanishBelowDistance k s (-M) :=
  fun i j h => by rw [Matrix.neg_apply, a i j h, neg_zero]
theorem EntriesVanishBelowDistance.sub {s : ℤ} {M N : Matrix (Fin n) (Fin n) A} (a : EntriesVanishBelowDistance k s M) (b : EntriesVanishBelowDistance k s N) : EntriesVanishBelowDistance k s (M - N) := by
  rw [sub_eq_add_neg]; exact a.add b.neg
theorem EntriesVanishBelowDistance.smul {s : ℤ} {M : Matrix (Fin n) (Fin n) A} (a : EntriesVanishBelowDistance k s M) (c : A) : EntriesVanishBelowDistance k s (c • M) :=
  fun i j h => by rw [Matrix.smul_apply, a i j h, smul_zero]
theorem EntriesVanishBelowDistance.mono {s t : ℤ} (h : t ≤ s) {M : Matrix (Fin n) (Fin n) A} (a : EntriesVanishBelowDistance k s M) : EntriesVanishBelowDistance k t M :=
  fun i j h' => a i j (by omega)
theorem EntriesVanishBelowDistance.mul {s t : ℤ} {M N : Matrix (Fin n) (Fin n) A} (a : EntriesVanishBelowDistance k s M) (b : EntriesVanishBelowDistance k t N) :
    EntriesVanishBelowDistance k (s + t) (M * N) := fun i j h => by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  rcases lt_or_ge (k i - k l) s with c | c
  · rw [a i l c, zero_mul]
  · rw [b l j (by omega), mul_zero]
theorem EntriesVanishBelowDistance.pow {s : ℤ} {M : Matrix (Fin n) (Fin n) A} (a : EntriesVanishBelowDistance k s M) (m : ℕ) : EntriesVanishBelowDistance k (m * s) (M ^ m) := by
  induction m with
  | zero => simpa using (entriesVanishBelowDistance_zero_one (A := A))
  | succ m ih =>
    rw [pow_succ]; have := ih.mul a; push_cast at this ⊢; rwa [add_mul, one_mul]
theorem EntriesVanishBelowDistance.map {B : Type} [CommRing B] {s : ℤ} {M : Matrix (Fin n) (Fin n) A} (a : EntriesVanishBelowDistance k s M) (f : A → B)
    (hf : f 0 = 0) : EntriesVanishBelowDistance k s (M.map f) := fun i j h => by rw [Matrix.map_apply, a i j h, hf]
theorem filtration_projection_compat (s : ℤ) (M : Matrix (Fin n) (Fin n) A) : EntriesVanishBelowDistance k s (pr k s M) := fun i j h => by
  rw [distancePart_apply, if_neg (by omega)]
theorem EntriesVanishBelowDistance.entriesVanishBelowDistance_sub_distancePart {s : ℤ} {M : Matrix (Fin n) (Fin n) A} (a : EntriesVanishBelowDistance k s M) : EntriesVanishBelowDistance k (s + 1) (M - pr k s M) :=
  fun i j h => by
  rw [Matrix.sub_apply, distancePart_apply]
  split_ifs with e
  · exact sub_self _
  · rw [a i j (by omega), sub_zero]
theorem EntriesVanishBelowDistance.distanceProjection_eq_zero_of_lt {s t : ℤ} {M : Matrix (Fin n) (Fin n) A} (a : EntriesVanishBelowDistance k s M) (h : t < s) : pr k t M = 0 := by
  ext i j; rw [distancePart_apply]; split_ifs with e
  · exact a i j (by omega)
  · rfl
theorem distancePart_add (s : ℤ) (M N : Matrix (Fin n) (Fin n) A) : pr k s (M + N) = pr k s M + pr k s N := by
  ext i j; simp only [distancePart_apply, Matrix.add_apply]; split_ifs <;> simp
theorem distancePart_sub (s : ℤ) (M N : Matrix (Fin n) (Fin n) A) : pr k s (M - N) = pr k s M - pr k s N := by
  ext i j; simp only [distancePart_apply, Matrix.sub_apply]; split_ifs <;> simp
theorem distancePart_smul (s : ℤ) (c : A) (M : Matrix (Fin n) (Fin n) A) : pr k s (c • M) = c • pr k s M := by
  ext i j; simp only [distancePart_apply, Matrix.smul_apply]; split_ifs <;> simp
theorem distancePart_map {B : Type} [CommRing B] (s : ℤ) (M : Matrix (Fin n) (Fin n) A) (f : A → B) (hf : f 0 = 0) :
    pr k s (M.map f) = (pr k s M).map f := by
  ext i j; simp only [distancePart_apply, Matrix.map_apply]; split_ifs <;> simp [hf]
theorem pr_zero_one : pr k 0 (1 : Matrix (Fin n) (Fin n) A) = 1 := by
  ext i j; rw [distancePart_apply]; split_ifs with e
  · rfl
  · rw [Matrix.one_apply_ne]; rintro rfl; simp at e
theorem distancePart_idem (s : ℤ) (M : Matrix (Fin n) (Fin n) A) : pr k s (pr k s M) = pr k s M := by
  ext i j; simp only [distancePart_apply]; split_ifs <;> rfl
theorem pr_pr_eq_zero_of_ne {s t : ℤ} (h : s ≠ t) (M : Matrix (Fin n) (Fin n) A) : pr k s (pr k t M) = 0 := by
  ext i j; simp only [distancePart_apply]; split_ifs <;> first | rfl | omega

theorem EntriesVanishBelowDistance.distancePart_zero_mul {M N : Matrix (Fin n) (Fin n) A} (hM : EntriesVanishBelowDistance k 0 M) (hN : EntriesVanishBelowDistance k 0 N) :
    pr k 0 (M * N) = pr k 0 M * pr k 0 N := by
  ext i j
  simp only [distancePart_apply, Matrix.mul_apply]
  split_ifs with h
  · refine Finset.sum_congr rfl fun l _ => ?_
    by_cases a : k i - k l = 0
    · rw [if_pos a, if_pos (by omega)]
    · rw [if_neg a, zero_mul]
      rcases lt_or_ge (k i - k l) 0 with c | c
      · rw [hM i l c, zero_mul]
      · rw [hN l j (by omega), mul_zero]
  · refine (Finset.sum_eq_zero fun l _ => ?_).symm
    split_ifs <;> first | (exfalso; omega) | simp

theorem EntriesVanishBelowDistance.distancePart_mul_of_right_gap {d : ℤ} (hd : 0 < d) {M N : Matrix (Fin n) (Fin n) A} (hM : EntriesVanishBelowDistance k 0 M) (hN : EntriesVanishBelowDistance k 0 N)
    (hN' : EntriesVanishBelowDistance k d (N - pr k 0 N)) :
    pr k d (M * N) = pr k 0 M * pr k d N + pr k d M * pr k 0 N := by
  ext i j
  simp only [distancePart_apply, Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  split_ifs with h
  · refine Finset.sum_congr rfl fun l _ => ?_
    by_cases a : k i - k l = 0
    · simp [a, show k l - k j = d by omega, hd.ne', hd.ne]
    by_cases b : k l - k j = 0
    · simp [b, show k i - k l = d by omega, hd.ne', hd.ne]
    have : M i l * N l j = 0 := by
      rcases lt_or_ge (k i - k l) 0 with c | c
      · rw [hM i l c, zero_mul]
      rcases lt_or_ge (k l - k j) 0 with e | e
      · rw [hN l j e, mul_zero]
      have := hN' l j (by omega)
      simp only [Matrix.sub_apply, distancePart_apply, if_neg b, sub_zero] at this
      rw [this, mul_zero]
    simp [a, b, this]
  · refine (Finset.sum_eq_zero fun l _ => ?_).symm
    split_ifs <;> first | (exfalso; omega) | simp

theorem EntriesVanishBelowDistance.distancePart_mul_of_left_gap {d : ℤ} (hd : 0 < d) {M N : Matrix (Fin n) (Fin n) A} (hM : EntriesVanishBelowDistance k 0 M) (hN : EntriesVanishBelowDistance k 0 N)
    (hM' : EntriesVanishBelowDistance k d (M - pr k 0 M)) :
    pr k d (M * N) = pr k 0 M * pr k d N + pr k d M * pr k 0 N := by
  ext i j
  simp only [distancePart_apply, Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  split_ifs with h
  · refine Finset.sum_congr rfl fun l _ => ?_
    by_cases a : k i - k l = 0
    · simp [a, show k l - k j = d by omega, hd.ne', hd.ne]
    by_cases b : k l - k j = 0
    · simp [b, show k i - k l = d by omega, hd.ne', hd.ne]
    have : M i l * N l j = 0 := by
      rcases lt_or_ge (k i - k l) 0 with c | c
      · rw [hM i l c, zero_mul]
      rcases lt_or_ge (k l - k j) 0 with e | e
      · rw [hN l j e, mul_zero]
      have := hM' i l (by omega)
      simp only [Matrix.sub_apply, distancePart_apply, if_neg a, sub_zero] at this
      rw [this, zero_mul]
    simp [a, b, this]
  · refine (Finset.sum_eq_zero fun l _ => ?_).symm
    split_ifs <;> first | (exfalso; omega) | simp

theorem pr_pr_zero_mul (s : ℤ) (M N : Matrix (Fin n) (Fin n) A) : pr k s (pr k 0 M * N) = pr k 0 M * pr k s N := by
  ext i j
  simp only [distancePart_apply, Matrix.mul_apply]
  split_ifs with h
  · exact Finset.sum_congr rfl fun l _ => by split_ifs <;> first | rfl | (exfalso; omega) | simp
  · exact (Finset.sum_eq_zero fun l _ => by split_ifs <;> first | (exfalso; omega) | simp).symm
theorem pr_mul_pr_zero (s : ℤ) (M N : Matrix (Fin n) (Fin n) A) : pr k s (N * pr k 0 M) = pr k s N * pr k 0 M := by
  ext i j
  simp only [distancePart_apply, Matrix.mul_apply]
  split_ifs with h
  · exact Finset.sum_congr rfl fun l _ => by split_ifs <;> first | rfl | (exfalso; omega) | simp
  · exact (Finset.sum_eq_zero fun l _ => by split_ifs <;> first | (exfalso; omega) | simp).symm

def top (k : Fin n → ℤ) : ℕ := (∑ i, ∑ j, (k i - k j).natAbs) + 1
theorem lt_top (i j : Fin n) : k i - k j < top k := by
  have h1 : (k i - k j).natAbs ≤ ∑ j, (k i - k j).natAbs :=
    Finset.single_le_sum (f := fun j => (k i - k j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have h2 : ∑ j, (k i - k j).natAbs ≤ ∑ i, ∑ j, (k i - k j).natAbs :=
    Finset.single_le_sum (f := fun i => ∑ j, (k i - k j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h3 : k i - k j ≤ ((k i - k j).natAbs : ℤ) := Int.le_natAbs
  have h4 : ((k i - k j).natAbs : ℤ) ≤ ((∑ i, ∑ j, (k i - k j).natAbs : ℕ) : ℤ) := by exact_mod_cast h1.trans h2
  unfold top; rw [Nat.cast_add, Nat.cast_one]; omega
theorem EntriesVanishBelowDistance.eq_zero {s : ℤ} (hs : (top k : ℤ) ≤ s) {M : Matrix (Fin n) (Fin n) A} (a : EntriesVanishBelowDistance k s M) : M = 0 := by
  ext i j; exact a i j ((lt_top i j).trans_le hs)

theorem EntriesVanishBelowDistance.inv {M M' : Matrix (Fin n) (Fin n) A} (hM : EntriesVanishBelowDistance k 0 M) (h : M * M' = 1) : EntriesVanishBelowDistance k 0 M' := by
  have hb : M.BlockTriangular (fun i => -k i) := fun i j hij => hM i j (by beta_reduce at hij; omega)
  letI := invertibleOfRightInverse M M' h
  have := Matrix.blockTriangular_inv_of_blockTriangular hb
  rw [Matrix.inv_eq_right_inv h] at this
  exact fun i j hij => this (by beta_reduce; omega)

theorem kron_mulVec (P Q M : Matrix (Fin n) (Fin n) A) :
    Matrix.kroneckerMap (· * ·) P Q.transpose *ᵥ (fun q : Fin n × Fin n => M q.1 q.2) = fun q => (P * M * Q) q.1 q.2 := by
  funext q
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

end
end
end PhiModuleTheory.X.MatrixDistanceFiltration
end
section

open scoped Matrix

namespace PhiModuleTheory.X.KroneckerRepAction
open PadicHodge PhiModuleTheory.X.MatrixDistanceFiltration
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {n : ℕ}

def conjugationKroneckerRep₂ (W : Γ p → Matrix (Fin n) (Fin n) E) (g : Γ p) : Matrix (Fin n × Fin n) (Fin n × Fin n) E :=
  Matrix.kroneckerMap (· * ·) (W g) (W g⁻¹).transpose

theorem mul_apply_inv_of_isRp {H : Subgroup (Γ p)} {W : Γ p → Matrix (Fin n) (Fin n) E} (hW : IsContinuousRepOn H W) {g : Γ p}
    (hg : g ∈ H) : W g * W g⁻¹ = 1 := by
  rw [← hW.mul g hg _ (H.inv_mem hg), mul_inv_cancel, hW.one]
theorem apply_inv_mul_of_isRp {H : Subgroup (Γ p)} {W : Γ p → Matrix (Fin n) (Fin n) E} (hW : IsContinuousRepOn H W) {g : Γ p}
    (hg : g ∈ H) : W g⁻¹ * W g = 1 := by
  rw [← hW.mul _ (H.inv_mem hg) g hg, inv_mul_cancel, hW.one]
theorem isContinuousRepOn_mono {H H' : Subgroup (Γ p)} {ι : Type} [Fintype ι] [DecidableEq ι] {W : Γ p → Matrix ι ι E}
    (hW : IsContinuousRepOn H W) (h : H' ≤ H) (ho : IsOpen (H' : Set (Γ p))) : IsContinuousRepOn H' W where
  op := ho
  one := hW.one
  mul a ha b hb := hW.mul a (h ha) b (h hb)
  ct ε hε := by
    obtain ⟨U, hU, hb⟩ := hW.ct ε hε
    exact ⟨U, hU, fun g hg => hb g (h hg)⟩
theorem isUnramifiedOn_mono {H H' : Subgroup (Γ p)} {ι : Type} [Fintype ι] [DecidableEq ι] {W : Γ p → Matrix ι ι E}
    (hW : IsUnramifiedOn H W) (h : H' ≤ H) : IsUnramifiedOn H' W := fun g hg => hW g (h hg)

theorem one_prod (i j i' j' : Fin n) :
    (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) E) (i, j) (i', j') =
      (1 : Matrix (Fin n) (Fin n) E) i i' * (1 : Matrix (Fin n) (Fin n) E) j' j := by
  rw [Matrix.one_apply, Matrix.one_apply, Matrix.one_apply, ite_zero_mul_ite_zero, mul_one]
  exact if_congr (by rw [Prod.mk.injEq, @eq_comm _ j' j]) rfl rfl

theorem kW_apply_eq_mul (W : Γ p → Matrix (Fin n) (Fin n) E) (g : Γ p) (i j i' j' : Fin n) :
    conjugationKroneckerRep₂ W g (i, j) (i', j') = W g i i' * W g⁻¹ j' j := rfl

theorem norm_one_le (i j : Fin n) : ‖(((1 : Matrix (Fin n) (Fin n) E) i j : E) : Qp p)‖ ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem key_norm {ε : ℝ} (a b u v : Qp p) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hu : ‖u‖ ≤ min ε 1)
    (hv : ‖v‖ ≤ min ε 1) : ‖(a + u) * (b + v) - a * b‖ ≤ ε := by
  have e : (a + u) * (b + v) - a * b = a * v + u * b + u * v := by ring
  have m0 : 0 ≤ min ε 1 := (norm_nonneg _).trans hu
  have m1 : min ε 1 ≤ ε := min_le_left _ _
  have m2 : min ε 1 ≤ 1 := min_le_right _ _
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le ?_ ?_)) ?_) <;> rw [norm_mul]
  · nlinarith [norm_nonneg a, norm_nonneg v]
  · nlinarith [norm_nonneg u, norm_nonneg b]
  · nlinarith [norm_nonneg u, norm_nonneg v]

theorem isRp_kW {H : Subgroup (Γ p)} {W : Γ p → Matrix (Fin n) (Fin n) E} (hW : IsContinuousRepOn H W) : IsContinuousRepOn H (conjugationKroneckerRep₂ W) where
  op := hW.op
  one := by rw [conjugationKroneckerRep₂, inv_one, hW.one, Matrix.transpose_one, Matrix.one_kronecker_one]
  mul a ha b hb := by
    rw [conjugationKroneckerRep₂, conjugationKroneckerRep₂, conjugationKroneckerRep₂, mul_inv_rev, hW.mul a ha b hb, hW.mul _ (H.inv_mem hb) _ (H.inv_mem ha), Matrix.transpose_mul,
      Matrix.mul_kronecker_mul]
  ct := by
    intro ε hε
    obtain ⟨U, hU, hb⟩ := hW.ct (min ε 1) (lt_min hε one_pos)
    refine ⟨U, hU, fun g hg hgU x => ?_⟩
    obtain ⟨⟨i, j⟩, ⟨i', j'⟩⟩ := x
    have h1 := hb g hg hgU (i, i')
    have h2 := hb g⁻¹ (H.inv_mem hg) (U.inv_mem hgU) (j', j)
    simp only at h1 h2 ⊢
    have e : (conjugationKroneckerRep₂ W g - 1) (i, j) (i', j') = ((1 : Matrix (Fin n) (Fin n) E) i i' + (W g - 1) i i') *
        ((1 : Matrix (Fin n) (Fin n) E) j' j + (W g⁻¹ - 1) j' j) -
        (1 : Matrix (Fin n) (Fin n) E) i i' * (1 : Matrix (Fin n) (Fin n) E) j' j := by
      rw [Matrix.sub_apply, kW_apply_eq_mul, one_prod, Matrix.sub_apply, Matrix.sub_apply, add_sub_cancel,
        add_sub_cancel]
    rw [e]
    push_cast
    exact key_norm _ _ _ _ (norm_one_le i i') (norm_one_le j' j) h1 h2

theorem isUnramifiedOn_kW {H : Subgroup (Γ p)} {W : Γ p → Matrix (Fin n) (Fin n) E} (hW : IsContinuousRepOn H W) (hu : IsUnramifiedOn H W) :
    IsUnramifiedOn H (conjugationKroneckerRep₂ W) := fun g hg hd => by
  have h1 := hu g hg hd
  have h2 : W g⁻¹ = 1 := by
    calc W g⁻¹ = W g * W g⁻¹ := by rw [h1, one_mul]
      _ = 1 := mul_apply_inv_of_isRp hW hg
  rw [conjugationKroneckerRep₂, h1, h2, Matrix.transpose_one, Matrix.one_kronecker_one]

theorem kron_map {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A') (P Q : Matrix (Fin n) (Fin n) A) :
    (Matrix.kroneckerMap (· * ·) P Q.transpose).map f = Matrix.kroneckerMap (· * ·) (P.map f) (Q.map f).transpose := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.kroneckerMap_apply]

theorem action_adjointRep_eq_conj {B : Type} [CommRing B] [Algebra E B] (R : SemistablePeriodData E B) (W : Γ p → Matrix (Fin n) (Fin n) E)
    (g : Γ p) (M : Matrix (Fin n) (Fin n) B) :
    R.ac (conjugationKroneckerRep₂ W) g (fun q => M q.1 q.2) =
      fun q => ((W g).map (algebraMap E B) * M.map (R.s g) * (W g⁻¹).map (algebraMap E B)) q.1 q.2 := by
  rw [SemistablePeriodData.ac, conjugationKroneckerRep₂, kron_map]; exact kron_mulVec _ _ (M.map (R.s g))

theorem deRhamTensorAction_adjointRep_eq_conj (W : Γ p → Matrix (Fin n) (Fin n) E) (g : Γ p) (M : Matrix (Fin n) (Fin n) (DDr E)) :
    deRhamTensorAction (conjugationKroneckerRep₂ W) g (fun q => M q.1 q.2) =
      fun q => ((W g).map (algebraMap E (DDr E)) * M.map (componentwiseGaloisAction E g) * (W g⁻¹).map (algebraMap E (DDr E))) q.1 q.2 := by
  rw [deRhamTensorAction, conjugationKroneckerRep₂, kron_map]; exact kron_mulVec _ _ (M.map (componentwiseGaloisAction E g))

end
end PhiModuleTheory.X.KroneckerRepAction
end
section

open scoped Polynomial Matrix

namespace PhiModuleTheory.X.AdaptedPolynomialMatrices
open PadicHodge Polynomial PhiModuleTheory.X.MatrixDistanceFiltration PhiModuleTheory.X.PolynomialEigenEvaluation
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {B : Type} [CommRing B] [Algebra E B] {R : SemistablePeriodData E B}
  {n : ℕ} {k : Fin n → ℤ}

section ads
variable (R k) in
def AdS (sh : ℤ) (M : Matrix (Fin n) (Fin n) B[X]) : Prop := ∀ i j, IsFrobeniusEigenPolynomial R (k i - k j + sh) (M i j)

theorem AdS.mul (hR : R.Ok) {a b : ℤ} {M N : Matrix (Fin n) (Fin n) B[X]} (hM : AdS R k a M) (hN : AdS R k b N) :
    AdS R k (a + b) (M * N) := by
  intro i j
  rw [Matrix.mul_apply]
  refine IsFrobeniusEigenPolynomial.sum _ _ fun l _ => ?_
  have := (hM i l).mul hR (hN l j)
  rwa [show k i - k l + a + (k l - k j + b) = k i - k j + (a + b) by ring] at this
theorem adapted_zero (a : ℤ) : AdS R k a 0 := fun _ _ => isFrobeniusEigenPolynomial_zero _
theorem AdS.add {a : ℤ} {M N : Matrix (Fin n) (Fin n) B[X]} (hM : AdS R k a M) (hN : AdS R k a N) :
    AdS R k a (M + N) := fun i j => (hM i j).add (hN i j)
theorem AdS.neg {a : ℤ} {M : Matrix (Fin n) (Fin n) B[X]} (hM : AdS R k a M) : AdS R k a (-M) :=
  fun i j => (hM i j).neg
theorem AdS.sub {a : ℤ} {M N : Matrix (Fin n) (Fin n) B[X]} (hM : AdS R k a M) (hN : AdS R k a N) :
    AdS R k a (M - N) := fun i j => (hM i j).sub (hN i j)
theorem adapted_one : AdS R k 0 (1 : Matrix (Fin n) (Fin n) B[X]) := fun i j => by
  by_cases h : i = j
  · subst h; rw [Matrix.one_apply_eq, sub_self, add_zero, ← map_one (algebraMap E B[X])]; exact isFrobeniusEigenPolynomial_algebraMap 1
  · rw [Matrix.one_apply_ne h]; exact isFrobeniusEigenPolynomial_zero _
theorem adapted_alg (W : Matrix (Fin n) (Fin n) E) (hW : ∀ i j, k i ≠ k j → W i j = 0) :
    AdS R k 0 (W.map (algebraMap E B[X])) := fun i j => by
  rw [Matrix.map_apply]
  by_cases h : k i = k j
  · rw [h, sub_self, add_zero]; exact isFrobeniusEigenPolynomial_algebraMap _
  · rw [hW i j h, map_zero]; exact isFrobeniusEigenPolynomial_zero _
theorem AdS.sX (hR : R.Ok) {a : ℤ} {M : Matrix (Fin n) (Fin n) B[X]} (hM : AdS R k a M) (g : Γ p) :
    AdS R k a (M.map (R.sX g)) := fun i j => (hM i j).sX hR g
theorem AdS.deriv (hR : R.Ok) {a : ℤ} {M : Matrix (Fin n) (Fin n) B[X]} (hM : AdS R k a M) :
    AdS R k (a - R.e) (M.map derivative) := fun i j => by
  have := (hM i j).derivative hR
  rwa [show k i - k j + a - R.e = k i - k j + (a - R.e) by ring] at this
theorem AdS.integ (hR : R.Ok) {M : Matrix (Fin n) (Fin n) B[X]} (hM : AdS R k (-R.e) M) :
    AdS R k 0 (M.map (polynomialAntiderivative R)) := fun i j => by
  refine IsFrobeniusEigenPolynomial.isFrobeniusEigenPolynomial_antiderivative hR ?_
  have := hM i j
  rwa [show k i - k j + -(R.e : ℤ) = k i - k j + 0 - R.e by ring] at this
theorem AdS.pr {a : ℤ} {M : Matrix (Fin n) (Fin n) B[X]} (hM : AdS R k a M) (s : ℤ) : AdS R k a (pr k s M) :=
  fun i j => by
  rw [distancePart_apply]; split_ifs
  · exact hM i j
  · exact isFrobeniusEigenPolynomial_zero _
theorem adapted_map_C (c : Matrix (Fin n) (Fin n) B)
    (h : ∀ i j, (k i < k j → c i j = 0) ∧ (k j ≤ k i → R.Eig (k i - k j).toNat (c i j))) :
    AdS R k 0 (c.map C) := fun i j => by
  rw [Matrix.map_apply, add_zero]
  rcases lt_or_ge (k i) (k j) with a | a
  · rw [(h i j).1 a, map_zero]; exact isFrobeniusEigenPolynomial_zero _
  · have := (isFrobeniusEigenPolynomial_C_iff_eigen _ _).2 ((h i j).2 a)
    rwa [Int.toNat_of_nonneg (by omega)] at this
end ads

section deriv
theorem matrix_map_derivative_mul (M N : Matrix (Fin n) (Fin n) B[X]) :
    (M * N).map derivative = M.map derivative * N + M * N.map derivative := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, derivative_mul, Finset.sum_add_distrib]
theorem matrix_map_C_map_derivative (M : Matrix (Fin n) (Fin n) B) : (M.map C).map derivative = 0 := by
  ext i j; simp
theorem map_derivative_map_sX (g : Γ p) (M : Matrix (Fin n) (Fin n) B[X]) :
    (M.map (R.sX g)).map derivative = (M.map derivative).map (R.sX g) := by
  ext i j; simp only [Matrix.map_apply, derivative_polynomialGaloisAction]
end deriv

section sig
theorem deRhamGaloisAction_apply (g : Γ p) (x : DDr E) (σ : Sg E) :
    (componentwiseGaloisAction E g x : Sg E → BdRPlus p) σ = σDp g ((x : Sg E → BdRPlus p) σ) := rfl
theorem alg_apply (a : E) (σ : Sg E) : (algebraMap E (DDr E) a : Sg E → BdRPlus p) σ = G.fD p (σ a) := rfl
theorem deRhamGaloisAction_mul (g h : Γ p) (x : DDr E) : componentwiseGaloisAction E (g * h) x = componentwiseGaloisAction E g (componentwiseGaloisAction E h x) :=
  funext fun σ => by rw [deRhamGaloisAction_apply, deRhamGaloisAction_apply, deRhamGaloisAction_apply]; exact G.σDp_mul g h _
theorem deRhamGaloisAction_one (x : DDr E) : componentwiseGaloisAction E 1 x = x :=
  funext fun σ => by rw [deRhamGaloisAction_apply]; exact G.σDp_one _
theorem deRhamGaloisAction_algebraMap {g : Γ p} (hg : g ∈ conjugatesFixer E) (a : E) : componentwiseGaloisAction E g (algebraMap E (DDr E) a) = algebraMap E (DDr E) a :=
  funext fun σ => by rw [deRhamGaloisAction_apply, alg_apply, G.galois_algClosureToBdRPlus, hg σ a]
end sig

end
end PhiModuleTheory.X.AdaptedPolynomialMatrices
end
section

open scoped Polynomial Matrix

namespace PhiModuleTheory.X.DiagonalFiltrationSetup
open PadicHodge Polynomial PhiModuleTheory.X.MatrixDistanceFiltration PhiModuleTheory.X.PolynomialEigenEvaluation PhiModuleTheory.X.AdaptedPolynomialMatrices
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {B : Type} [CommRing B] [Algebra E B] {R : SemistablePeriodData E B}
  {n : ℕ} {k : Fin n → ℤ}

variable (E k) in
open scoped Classical in
def wE (c : Γ p → Matrix (Fin n) (Fin n) B) (g : Γ p) : Matrix (Fin n) (Fin n) E :=
  Matrix.of fun i j => if h : k i = k j ∧ ∃ a : E, c g i j = algebraMap E B a then h.2.choose else 0

theorem wE_eq_zero_of_ne (c : Γ p → Matrix (Fin n) (Fin n) B) (g : Γ p) (i j : Fin n) (h : k i ≠ k j) :
    wE E k c g i j = 0 := dif_neg fun h' => h h'.1

theorem distancePart_zero_of_blockDiagonal {A : Type} [CommRing A] (M : Matrix (Fin n) (Fin n) A) (h : ∀ i j, k i ≠ k j → M i j = 0) :
    pr k 0 M = M := by
  ext i j; rw [distancePart_apply]; split_ifs with e
  · rfl
  · exact (h i j (by omega)).symm

theorem wE_map_eq_pr_zero (hR : R.Ok) {c : Γ p → Matrix (Fin n) (Fin n) B} {g : Γ p}
    (hc : ∀ i j, k j ≤ k i → R.Eig (k i - k j).toNat (c g i j)) :
    (wE E k c g).map (algebraMap E B) = pr k 0 (c g) := by
  ext i j
  rw [Matrix.map_apply, distancePart_apply]
  by_cases h : k i = k j
  · have e := hc i j h.ge
    rw [h, sub_self, Int.toNat_zero, SemistablePeriodData.Eig, pow_zero, one_smul] at e
    have hx : ∃ a : E, c g i j = algebraMap E B a := hR.eig0 _ e
    have hh : k i = k j ∧ ∃ a : E, c g i j = algebraMap E B a := ⟨h, hx⟩
    rw [if_pos (by omega)]
    simp only [wE, Matrix.of_apply]
    rw [dif_pos hh]; exact hh.2.choose_spec.symm
  · rw [wE_eq_zero_of_ne c g i j h, map_zero, if_neg (by omega)]

theorem map_alg_D (W : Matrix (Fin n) (Fin n) E) :
    (W.map (algebraMap E B)).map R.ι = W.map (algebraMap E (DDr E)) := by
  ext i j; simp only [Matrix.map_apply]; exact R.ι.commutes _

theorem entriesVanishBelowDistance_zero_map {c : Matrix (Fin n) (Fin n) B} {A : Type} [CommRing A] (f : B →+* A)
    (h : ∀ i j, k i < k j → c i j = 0) : EntriesVanishBelowDistance k 0 (c.map f) := fun i j hij => by
  rw [Matrix.map_apply, h i j (by omega), map_zero]

theorem setup (hR : R.Ok) (ht : Tri p) (hs : SenTheoremWithCoefficients p) {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p)))
    (hHA : H ≤ conjugatesFixer E) {c : Γ p → Matrix (Fin n) (Fin n) B} {γ : GL (Fin n) (DDr E)}
    (hc : ∀ g ∈ H, γ.val * (c g).map R.ι = γ.val.map (componentwiseGaloisAction E g) ∧
      ∀ i j, (k i < k j → c g i j = 0) ∧ (k j ≤ k i → R.Eig (k i - k j).toNat (c g i j))) :
    ∃ H1 ≤ H, IsContinuousRepOn H1 (wE E k c) ∧ IsUnramifiedOn H1 (wE E k c) ∧ ∃ γ1 γ0i : Matrix (Fin n) (Fin n) (DDr E),
      EntriesVanishBelowDistance k 0 γ1 ∧ pr k 0 γ1 * γ0i = 1 ∧ (∀ g ∈ H, γ1 * (c g).map R.ι = γ1.map (componentwiseGaloisAction E g)) ∧
      ∀ g ∈ H, pr k 0 γ1 * (wE E k c g).map (algebraMap E (DDr E)) = (pr k 0 γ1).map (componentwiseGaloisAction E g) := by
  obtain ⟨ν, hν, htri⟩ := ht E n k H γ (fun g => (c g).map R.ι) hH fun g hg =>
    ⟨(hc g hg).1, fun i j h => by rw [Matrix.map_apply, ((hc g hg).2 i j).1 h, map_zero]⟩
  set γ1 := (ν * γ).val with hγ1
  have f1 : EntriesVanishBelowDistance k 0 γ1 := fun i j h => htri i j (by omega)
  have rel : ∀ g ∈ H, γ1 * (c g).map R.ι = γ1.map (componentwiseGaloisAction E g) := fun g hg => by
    rw [hγ1, Units.val_mul, mul_assoc, (hc g hg).1, Matrix.map_mul, hν g hg]
  have inv1 : γ1 * (ν * γ)⁻¹.val = 1 := by rw [hγ1, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have fi := EntriesVanishBelowDistance.inv f1 inv1
  have inv0 : pr k 0 γ1 * pr k 0 (ν * γ)⁻¹.val = 1 := by rw [← EntriesVanishBelowDistance.distancePart_zero_mul f1 fi, inv1, pr_zero_one]
  have rel0 : ∀ g ∈ H, pr k 0 γ1 * (wE E k c g).map (algebraMap E (DDr E)) = (pr k 0 γ1).map (componentwiseGaloisAction E g) :=
    fun g hg => by
    have fc : EntriesVanishBelowDistance k 0 ((c g).map R.ι) := entriesVanishBelowDistance_zero_map _ fun i j h => ((hc g hg).2 i j).1 h
    rw [← map_alg_D (R := R), wE_map_eq_pr_zero hR fun i j h => ((hc g hg).2 i j).2 h, ← distancePart_map _ _ _ (map_zero _),
      ← EntriesVanishBelowDistance.distancePart_zero_mul f1 fc, rel g hg, distancePart_map _ _ _ (map_zero _)]
  have := hR.fd
  let γ0 : GL (Fin n) (DDr E) := ⟨pr k 0 γ1, pr k 0 (ν * γ)⁻¹.val, inv0, mul_eq_one_comm.1 inv0⟩
  obtain ⟨H1, hle, hrp, hun⟩ := hs E (Fin n) H (wE E k c) γ0 hH hHA rel0
  exact ⟨H1, hle, hrp, hun, γ1, _, f1, inv0, rel, rel0⟩

end
end PhiModuleTheory.X.DiagonalFiltrationSetup
end
section

open scoped Polynomial Matrix

namespace PhiModuleTheory.X.DerivativeRelationReduction
open PadicHodge Polynomial PhiModuleTheory.X.MatrixDistanceFiltration PhiModuleTheory.X.AdaptedPolynomialMatrices
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ}

theorem deriv_rel {B : Type} [CommRing B] {U V M : Matrix (Fin n) (Fin n) B[X]} (f : B[X] →+* B[X])
    (hf : ∀ x, derivative (f x) = f (derivative x)) (huv : U * V = 1) (hM : M.map derivative = 0) :
    (V * M * U.map f).map derivative =
      V * M * U.map f * (V * U.map derivative).map f - V * U.map derivative * (V * M * U.map f) := by
  have hvu : V * U = 1 := mul_eq_one_comm.1 huv
  have hsf : U.map f * V.map f = 1 := by rw [← Matrix.map_mul, huv, Matrix.map_one _ (map_zero f) (map_one f)]
  have hdf : (U.map f).map derivative = (U.map derivative).map f := by
    ext i j; simp only [Matrix.map_apply, hf]
  have h0 : U.map derivative * V + U * V.map derivative = 0 := by
    rw [← matrix_map_derivative_mul, huv]; ext i j; rw [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
  have hdv : V.map derivative = -(V * U.map derivative * V) := by
    calc V.map derivative = V * U * V.map derivative := by rw [hvu, one_mul]
      _ = V * (U * V.map derivative) := by rw [mul_assoc]
      _ = V * (-(U.map derivative * V)) := by rw [eq_neg_of_add_eq_zero_right h0]
      _ = _ := by rw [mul_neg, mul_assoc]
  rw [matrix_map_derivative_mul, matrix_map_derivative_mul, hM, hdv, hdf, Matrix.map_mul]
  have e : V * M * U.map f * (V.map f * (U.map derivative).map f) = V * M * (U.map derivative).map f := by
    rw [← mul_assoc, mul_assoc (V * M), hsf, mul_one]
  rw [e]
  simp only [mul_zero, add_zero, neg_mul, mul_assoc]
  abel

section
variable {A : Type} [CommRing A]

theorem distancePart_mul_sub_mul {d : ℤ} (hd : 0 < d) {c W ν ν' : Matrix (Fin n) (Fin n) A} (hc : EntriesVanishBelowDistance k 0 c)
    (hcW : EntriesVanishBelowDistance k d (c - W)) (hW : pr k 0 W = W) (hν : EntriesVanishBelowDistance k 1 ν) (hν' : EntriesVanishBelowDistance k 1 ν') :
    pr k d (c * ν' - ν * c) = W * pr k d ν' - pr k d ν * W := by
  have h0 : pr k 0 c = W := by rw [← sub_add_cancel c W, distancePart_add, (hcW).distanceProjection_eq_zero_of_lt hd, hW, zero_add]
  have h1 : EntriesVanishBelowDistance k d (c - pr k 0 c) := by rwa [h0]
  rw [distancePart_sub, EntriesVanishBelowDistance.distancePart_mul_of_left_gap hd hc (hν'.mono zero_le_one) h1, EntriesVanishBelowDistance.distancePart_mul_of_right_gap hd (hν.mono zero_le_one) hc (by rwa [h0]),
    hν.distanceProjection_eq_zero_of_lt one_pos, hν'.distanceProjection_eq_zero_of_lt one_pos, h0]
  simp

theorem distancePart_mul_eq_conj_sub {d : ℤ} (hd : 0 < d) (σ : A →+* A) {G c W Wi g0 g0i : Matrix (Fin n) (Fin n) A}
    (hG : EntriesVanishBelowDistance k 0 G) (hc : EntriesVanishBelowDistance k 0 c) (hcW : EntriesVanishBelowDistance k d (c - W)) (hW : pr k 0 W = W) (hrel : G * c = G.map σ)
    (h0 : pr k 0 G = g0) (hi : g0 * g0i = 1) (hw : W * Wi = 1) (hr0 : g0 * W = g0.map σ) :
    pr k d c * Wi = W * (g0i * pr k d G).map σ * Wi - g0i * pr k d G := by
  have hc0 : pr k 0 c = W := by rw [← sub_add_cancel c W, distancePart_add, (hcW).distanceProjection_eq_zero_of_lt hd, hW, zero_add]
  have e1 := congrArg (pr k d) hrel
  rw [EntriesVanishBelowDistance.distancePart_mul_of_right_gap hd hG hc (by rwa [hc0]), distancePart_map _ _ _ (map_zero σ), h0, hc0] at e1
  have hii : g0i * g0 = 1 := mul_eq_one_comm.1 hi
  have hwi : Wi * W = 1 := mul_eq_one_comm.1 hw
  have hs : g0i.map σ = Wi * g0i := by
    have a1 : g0.map σ * g0i.map σ = 1 := by rw [← Matrix.map_mul, hi, Matrix.map_one _ (map_zero σ) (map_one σ)]
    calc g0i.map σ = Wi * g0i * (g0.map σ * g0i.map σ) := by
          rw [← mul_assoc, ← hr0, ← mul_assoc (Wi * g0i), mul_assoc Wi g0i g0, hii, mul_one, hwi, one_mul]
      _ = Wi * g0i := by rw [a1, mul_one]
  have e2 : pr k d c = g0i * (pr k d G).map σ - g0i * pr k d G * W := by
    rw [← e1, mul_add, ← mul_assoc, hii, one_mul, ← mul_assoc]; abel
  rw [e2, Matrix.map_mul, hs, sub_mul, mul_assoc (g0i * pr k d G), hw, mul_one, ← mul_assoc W, ← mul_assoc W, hw,
    one_mul, mul_assoc]

theorem geom {d : ℤ} (hd : 0 < d) {Y : Matrix (Fin n) (Fin n) A} (hY : EntriesVanishBelowDistance k d Y) :
    (∑ m ∈ Finset.range (top k), Y ^ m) * (1 - Y) = 1 ∧ (1 - Y) * (∑ m ∈ Finset.range (top k), Y ^ m) = 1 ∧
      EntriesVanishBelowDistance k 0 (∑ m ∈ Finset.range (top k), Y ^ m) := by
  have hz : Y ^ top k = 0 := EntriesVanishBelowDistance.eq_zero (s := (top k : ℤ) * d)
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (by omega)) (hY.pow _)
  have h1 : (∑ m ∈ Finset.range (top k), Y ^ m) * (1 - Y) = 1 := by
    have := geom_sum_mul Y (top k)
    rw [hz, zero_sub] at this
    rw [← neg_sub, mul_neg, this, neg_neg]
  refine ⟨h1, mul_eq_one_comm.1 h1, ?_⟩
  exact Finset.sum_induction _ (EntriesVanishBelowDistance k 0) (fun a b ha hb => ha.add hb) (entriesVanishBelowDistance_zero 0)
    (fun m _ => (hY.pow m).mono (mul_nonneg (Nat.cast_nonneg m) hd.le))

theorem red_new {d : ℤ} (hd : 0 < d) {c W Y S G : Matrix (Fin n) (Fin n) A} (hcW : EntriesVanishBelowDistance k d (c - W))
    (hW : pr k 0 W = W) (hS : EntriesVanishBelowDistance k d S) (hG0 : EntriesVanishBelowDistance k 0 G) (hG : G * (1 - Y) = 1) (hP : pr k d c = W * S - Y * W) :
    EntriesVanishBelowDistance k (d + 1) (G * c * (1 - S) - W) := by
  have hdW : pr k d W = 0 := by rw [← hW, pr_pr_eq_zero_of_ne hd.ne']
  have hQ : EntriesVanishBelowDistance k (d + 1) (c - W - pr k d c) := by
    have := hcW.entriesVanishBelowDistance_sub_distancePart; rwa [distancePart_sub, hdW, sub_zero] at this
  have e : G * c * (1 - S) - W = G * ((c - W - pr k d c) - (c - W) * S) := by
    have e1 : G * c * (1 - S) - W = G * (c * (1 - S) - (1 - Y) * W) := by
      rw [mul_sub G (c * (1 - S)) ((1 - Y) * W), ← mul_assoc G (1 - Y) W, hG, one_mul, mul_assoc]
    rw [e1, hP]; congr 1; noncomm_ring
  rw [e]
  have := hG0.mul (hQ.sub ((hcW.mul hS).mono (by omega)))
  rwa [zero_add] at this

end
end
end PhiModuleTheory.X.DerivativeRelationReduction
end
section

open scoped Polynomial Matrix

namespace PhiModuleTheory.X.ExtensionInductionData
open PadicHodge Polynomial PhiModuleTheory.X.MatrixDistanceFiltration PhiModuleTheory.X.PolynomialEigenEvaluation PhiModuleTheory.X.AdaptedPolynomialMatrices PhiModuleTheory.X.KroneckerRepAction PhiModuleTheory.X.DiagonalFiltrationSetup PhiModuleTheory.X.DerivativeRelationReduction
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {B : Type} [CommRing B] [Algebra E B] {R : SemistablePeriodData E B}
  {n : ℕ} {k : Fin n → ℤ}

structure Ctx (R : SemistablePeriodData E B) (k : Fin n → ℤ) (H H1 : Subgroup (Γ p)) (c : Γ p → Matrix (Fin n) (Fin n) B)
    (γ1 γ0i : Matrix (Fin n) (Fin n) (DDr E)) : Prop where
  ok : R.Ok
  le : H1 ≤ H
  fix : H ≤ conjugatesFixer E
  rp : IsContinuousRepOn H1 (wE E k c)
  un : IsUnramifiedOn H1 (wE E k c)
  f1 : EntriesVanishBelowDistance k 0 γ1
  inv : pr k 0 γ1 * γ0i = 1
  rel : ∀ g ∈ H, γ1 * (c g).map R.ι = γ1.map (componentwiseGaloisAction E g)
  rel0 : ∀ g ∈ H, pr k 0 γ1 * (wE E k c g).map (algebraMap E (DDr E)) = (pr k 0 γ1).map (componentwiseGaloisAction E g)
  hc : ∀ g ∈ H, ∀ i j, (k i < k j → c g i j = 0) ∧ (k j ≤ k i → R.Eig (k i - k j).toNat (c g i j))

structure DistanceRemovalState (R : SemistablePeriodData E B) (k : Fin n → ℤ) (H1 : Subgroup (Γ p)) (c : Γ p → Matrix (Fin n) (Fin n) B) (d : ℕ)
    (Hd : Subgroup (Γ p)) (U V : Matrix (Fin n) (Fin n) B[X]) : Prop where
  le : Hd ≤ H1
  op : IsOpen (Hd : Set (Γ p))
  uv : U * V = 1
  fu : EntriesVanishBelowDistance k 1 (U - 1)
  fv : EntriesVanishBelowDistance k 1 (V - 1)
  au : AdS R k 0 U
  av : AdS R k 0 V
  red : ∀ g ∈ Hd, EntriesVanishBelowDistance k d (V * (c g).map C * U.map (R.sX g) - (wE E k c g).map (algebraMap E B[X]))

theorem entriesVanishBelowDistance_zero_of_sub_one {A : Type} [CommRing A] {U : Matrix (Fin n) (Fin n) A} (h : EntriesVanishBelowDistance k 1 (U - 1)) : EntriesVanishBelowDistance k 0 U := by
  have := (h.mono zero_le_one).add entriesVanishBelowDistance_zero_one; rwa [sub_add_cancel] at this
theorem distancePart_zero_eq_one_of_sub_one {A : Type} [CommRing A] {U : Matrix (Fin n) (Fin n) A} (h : EntriesVanishBelowDistance k 1 (U - 1)) : pr k 0 U = 1 := by
  rw [← sub_add_cancel U 1, distancePart_add, h.distanceProjection_eq_zero_of_lt one_pos, pr_zero_one, zero_add]
theorem pr_zero_wE_map {A : Type} [CommRing A] (f : E →+* A) (c : Γ p → Matrix (Fin n) (Fin n) B) (g : Γ p) :
    pr k 0 ((wE E k c g).map f) = (wE E k c g).map f :=
  distancePart_zero_of_blockDiagonal _ fun i j h => by rw [Matrix.map_apply, wE_eq_zero_of_ne c g i j h, map_zero]
theorem map_mul_map_inv_eq_one_of_isContinuousRepOn {A : Type} [CommRing A] (f : E →+* A) {H1 : Subgroup (Γ p)} {c : Γ p → Matrix (Fin n) (Fin n) B}
    (hrp : IsContinuousRepOn H1 (wE E k c)) {g : Γ p} (hg : g ∈ H1) : (wE E k c g).map f * (wE E k c g⁻¹).map f = 1 := by
  rw [← Matrix.map_mul, mul_apply_inv_of_isRp hrp hg, Matrix.map_one _ (map_zero f) (map_one f)]
theorem map_algebraMap_map_derivative (W : Matrix (Fin n) (Fin n) E) : (W.map (algebraMap E B[X])).map derivative = 0 := by
  ext i j; simp only [Matrix.map_apply, Polynomial.algebraMap_apply, derivative_C, Matrix.zero_apply]
theorem matrix_map_algebraMap_map_eval (W : Matrix (Fin n) (Fin n) E) :
    (W.map (algebraMap E B[X])).map (evT R) = W.map (algebraMap E (DDr E)) := by
  ext i j; simp only [Matrix.map_apply, deRhamEvaluation_algebraMap]
theorem ev_C (M : Matrix (Fin n) (Fin n) B) : (M.map C).map (evT R) = M.map R.ι := by
  ext i j; simp only [Matrix.map_apply, deRhamEvaluation_C]
theorem matrix_map_galois_map_eval_comm (hR : R.Ok) {g : Γ p} (hg : g ∈ conjugatesFixer E) (M : Matrix (Fin n) (Fin n) B[X]) :
    (M.map (R.sX g)).map (evT R) = (M.map (evT R)).map (componentwiseGaloisAction E g) := by
  ext i j; simp only [Matrix.map_apply, deRhamEvaluation_galoisAction hR hg]

end
end PhiModuleTheory.X.ExtensionInductionData
end
section

open scoped Polynomial Matrix

namespace PhiModuleTheory.X.ConjugatedCocycleEigen
open PadicHodge Polynomial PhiModuleTheory.X.MatrixDistanceFiltration PhiModuleTheory.X.PolynomialEigenEvaluation PhiModuleTheory.X.AdaptedPolynomialMatrices PhiModuleTheory.X.KroneckerRepAction PhiModuleTheory.X.DiagonalFiltrationSetup PhiModuleTheory.X.DerivativeRelationReduction PhiModuleTheory.X.ExtensionInductionData
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {B : Type} [CommRing B] [Algebra E B] {R : SemistablePeriodData E B}
  {n : ℕ} {k : Fin n → ℤ}

def cpr (R : SemistablePeriodData E B) (c : Γ p → Matrix (Fin n) (Fin n) B) (U V : Matrix (Fin n) (Fin n) B[X]) (g : Γ p) : Matrix (Fin n) (Fin n) B[X] :=
  V * (c g).map C * U.map (R.sX g)
def diagonalPartPolynomial (E : PadicCoeffField p) [Algebra E B] (k : Fin n → ℤ) (c : Γ p → Matrix (Fin n) (Fin n) B) (g : Γ p) : Matrix (Fin n) (Fin n) B[X] :=
  (wE E k c g).map (algebraMap E B[X])
def nuM (U V : Matrix (Fin n) (Fin n) B[X]) : Matrix (Fin n) (Fin n) B[X] := V * U.map derivative
def yM (R : SemistablePeriodData E B) (k : Fin n → ℤ) (d : ℕ) (U V : Matrix (Fin n) (Fin n) B[X]) : Matrix (Fin n) (Fin n) B[X] :=
  (pr k d (nuM U V)).map (polynomialAntiderivative R)
def distanceCocycleDefect (R : SemistablePeriodData E B) (k : Fin n → ℤ) (c : Γ p → Matrix (Fin n) (Fin n) B) (d : ℕ) (U V : Matrix (Fin n) (Fin n) B[X]) (g : Γ p) : Matrix (Fin n) (Fin n) B[X] :=
  pr k d (cpr R c U V g) * diagonalPartPolynomial E k c g⁻¹ - (diagonalPartPolynomial E k c g * (yM R k d U V).map (R.sX g) * diagonalPartPolynomial E k c g⁻¹ - yM R k d U V)

theorem matrix_map_sub_of_map_sub {A A' : Type} [Ring A] [Ring A'] (f : A → A') (hf : ∀ a b, f (a - b) = f a - f b)
    (M N : Matrix (Fin n) (Fin n) A) : (M - N).map f = M.map f - N.map f := by
  ext i j; simp only [Matrix.map_apply, Matrix.sub_apply, hf]

section
variable {H H1 Hd : Subgroup (Γ p)} {c : Γ p → Matrix (Fin n) (Fin n) B} {γ1 γ0i : Matrix (Fin n) (Fin n) (DDr E)}
  {d : ℕ} {U V : Matrix (Fin n) (Fin n) B[X]}

theorem entriesVanishBelowDistance_one_nu (S : DistanceRemovalState R k H1 c d Hd U V) : EntriesVanishBelowDistance k 1 (nuM U V) := by
  have h1 : U.map derivative = (U - 1).map derivative := by
    rw [matrix_map_sub_of_map_sub _ (fun a b => derivative_sub)]
    refine (sub_eq_self.2 ?_).symm
    ext i j; rw [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
  have := (entriesVanishBelowDistance_zero_of_sub_one S.fv).mul (S.fu.map derivative derivative_zero)
  rw [zero_add] at this; rwa [nuM, h1]

theorem entriesVanishBelowDistance_zero_modified_cocycle (hC : Ctx R k H H1 c γ1 γ0i) (S : DistanceRemovalState R k H1 c d Hd U V) {g : Γ p} (hg : g ∈ Hd) :
    EntriesVanishBelowDistance k 0 (cpr R c U V g) := by
  have fc : EntriesVanishBelowDistance k 0 ((c g).map C) := entriesVanishBelowDistance_zero_map _ fun i j h => (hC.hc g (hC.le (S.le hg)) i j).1 h
  have := ((entriesVanishBelowDistance_zero_of_sub_one S.fv).mul fc).mul ((entriesVanishBelowDistance_zero_of_sub_one S.fu).map (R.sX g) (map_zero _))
  simp only [add_zero] at this; exact this

theorem dq (hC : Ctx R k H H1 c γ1 γ0i) (S : DistanceRemovalState R k H1 c d Hd U V) (hd : 0 < d) {g : Γ p} (hg : g ∈ Hd) :
    (distanceCocycleDefect R k c d U V g).map derivative = 0 := by
  have hg1 := S.le hg
  have dc := deriv_rel (R.sX g) (derivative_polynomialGaloisAction g) S.uv (matrix_map_C_map_derivative (c g))
  have hp := distancePart_mul_sub_mul (by exact_mod_cast hd) (entriesVanishBelowDistance_zero_modified_cocycle hC S hg) (S.red g hg) (pr_zero_wE_map _ c g) (entriesVanishBelowDistance_one_nu S)
    ((entriesVanishBelowDistance_one_nu S).map (R.sX g) (map_zero _))
  have hinv : diagonalPartPolynomial E k c g * diagonalPartPolynomial E k c g⁻¹ = 1 := map_mul_map_inv_eq_one_of_isContinuousRepOn _ hC.rp hg1
  have hy : (yM R k d U V).map derivative = pr k d (nuM U V) := by
    ext i j; simp only [yM, Matrix.map_apply, derivative_polynomialAntiderivative]
  unfold distanceCocycleDefect
  rw [matrix_map_sub_of_map_sub _ (fun a b => derivative_sub), matrix_map_sub_of_map_sub _ (fun a b => derivative_sub), matrix_map_derivative_mul, matrix_map_derivative_mul, matrix_map_derivative_mul,
    ← distancePart_map _ _ _ derivative_zero]
  unfold cpr nuM at hp
  unfold nuM at hy
  unfold cpr diagonalPartPolynomial
  rw [dc, hp, map_algebraMap_map_derivative, map_algebraMap_map_derivative, map_derivative_map_sX, hy, distancePart_map _ _ _ (map_zero _)]
  unfold diagonalPartPolynomial at hinv
  simp only [mul_zero, zero_mul, add_zero, zero_add, sub_mul, mul_assoc, hinv, mul_one]
  abel
end

def q0 (R : SemistablePeriodData E B) (k : Fin n → ℤ) (c : Γ p → Matrix (Fin n) (Fin n) B) (d : ℕ)
    (U V : Matrix (Fin n) (Fin n) B[X]) (g : Γ p) : Matrix (Fin n) (Fin n) B :=
  (distanceCocycleDefect R k c d U V g).map fun f => f.coeff 0
def bM (R : SemistablePeriodData E B) (k : Fin n → ℤ) (γ1 γ0i : Matrix (Fin n) (Fin n) (DDr E)) (d : ℕ)
    (U V : Matrix (Fin n) (Fin n) B[X]) : Matrix (Fin n) (Fin n) (DDr E) :=
  γ0i * pr k d (γ1 * U.map (evT R)) - (yM R k d U V).map (evT R)

section
variable {H H1 Hd : Subgroup (Γ p)} {c : Γ p → Matrix (Fin n) (Fin n) B} {γ1 γ0i : Matrix (Fin n) (Fin n) (DDr E)}
  {d : ℕ} {U V : Matrix (Fin n) (Fin n) B[X]}

theorem q_C (hC : Ctx R k H H1 c γ1 γ0i) (S : DistanceRemovalState R k H1 c d Hd U V) (hd : 0 < d) {g : Γ p} (hg : g ∈ Hd) :
    distanceCocycleDefect R k c d U V g = (q0 R k c d U V g).map C := by
  have h := dq hC S hd hg
  refine Matrix.ext fun i j => ?_
  rw [q0, Matrix.map_apply, Matrix.map_apply]
  exact eq_C_of_derivative R _ (by simpa using congrFun (congrFun h i) j)

theorem q_ad (hC : Ctx R k H H1 c γ1 γ0i) (S : DistanceRemovalState R k H1 c d Hd U V) {g : Γ p} (hg : g ∈ Hd) :
    AdS R k 0 (distanceCocycleDefect R k c d U V g) ∧ pr k d (distanceCocycleDefect R k c d U V g) = distanceCocycleDefect R k c d U V g := by
  have hR := hC.ok
  have hgH := hC.le (S.le hg)
  have acp : AdS R k 0 (cpr R c U V g) := by
    have := (S.av.mul hR (adapted_map_C (c g) (hC.hc g hgH))).mul hR (S.au.sX hR g)
    simp only [add_zero] at this; exact this
  have aW : ∀ h, AdS R k 0 (diagonalPartPolynomial E k c h) := fun h => adapted_alg _ (wE_eq_zero_of_ne c h)
  have aν : AdS R k (-R.e) (nuM U V) := by
    have := S.av.mul hR (S.au.deriv hR); rwa [zero_add, zero_sub] at this
  have ay : AdS R k 0 (yM R k d U V) := (aν.pr _).integ hR
  have py : pr k d (yM R k d U V) = yM R k d U V := by rw [yM, distancePart_map _ _ _ polynomialAntiderivative_zero, distancePart_idem]
  have hr : ∀ (h : Γ p) (M : Matrix (Fin n) (Fin n) B[X]), pr k d (M * diagonalPartPolynomial E k c h) = pr k d M * diagonalPartPolynomial E k c h :=
    fun h M => by have := pr_mul_pr_zero (k := k) d ((wE E k c h).map (algebraMap E B[X])) M; rwa [pr_zero_wE_map] at this
  have hl : ∀ (h : Γ p) (M : Matrix (Fin n) (Fin n) B[X]), pr k d (diagonalPartPolynomial E k c h * M) = diagonalPartPolynomial E k c h * pr k d M :=
    fun h M => by have := pr_pr_zero_mul (k := k) d ((wE E k c h).map (algebraMap E B[X])) M; rwa [pr_zero_wE_map] at this
  refine ⟨?_, ?_⟩
  · have := ((acp.pr (d : ℤ)).mul hR (aW g⁻¹)).sub (((aW g).mul hR (ay.sX hR g)).mul hR (aW g⁻¹) |>.sub ay)
    simp only [add_zero] at this; exact this
  · rw [distanceCocycleDefect, distancePart_sub, distancePart_sub, hr, hr, hl, distancePart_idem, distancePart_map _ _ _ (map_zero _), py]

theorem q_eig (hC : Ctx R k H H1 c γ1 γ0i) (S : DistanceRemovalState R k H1 c d Hd U V) (hd : 0 < d) {g : Γ p} (hg : g ∈ Hd)
    (i j : Fin n) : R.Eig d (q0 R k c d U V g i j) := by
  obtain ⟨ha, hp⟩ := q_ad hC S hg
  have hq := q_C hC S hd hg
  by_cases h : k i - k j = d
  · have := ha i j
    rw [h, add_zero, hq, Matrix.map_apply] at this
    exact (isFrobeniusEigenPolynomial_C_iff_eigen _ _).1 this
  · have e : distanceCocycleDefect R k c d U V g i j = 0 := by rw [← hp, distancePart_apply, if_neg h]
    have : q0 R k c d U V g i j = 0 := by rw [q0, Matrix.map_apply, e, coeff_zero]
    rw [this, SemistablePeriodData.Eig, map_zero, smul_zero]

theorem q_ev (hC : Ctx R k H H1 c γ1 γ0i) (S : DistanceRemovalState R k H1 c d Hd U V) (hd : 0 < d) {g : Γ p} (hg : g ∈ Hd) :
    (q0 R k c d U V g).map R.ι = (wE E k c g).map (algebraMap E (DDr E)) * (bM R k γ1 γ0i d U V).map (componentwiseGaloisAction E g) *
      (wE E k c g⁻¹).map (algebraMap E (DDr E)) - bM R k γ1 γ0i d U V := by
  have hR := hC.ok
  have hg1 := S.le hg
  have hgH := hC.le hg1
  have hgA := hC.fix hgH
  have hU : U * cpr R c U V g = (c g).map C * U.map (R.sX g) := by
    unfold cpr; rw [← mul_assoc, ← mul_assoc, S.uv, one_mul]
  have hU' := congrArg (fun M => M.map (evT R)) hU
  simp only [Matrix.map_mul] at hU'
  rw [ev_C, matrix_map_galois_map_eval_comm hR hgA] at hU'
  have hrel : γ1 * U.map (evT R) * (cpr R c U V g).map (evT R) = (γ1 * U.map (evT R)).map (componentwiseGaloisAction E g) := by
    rw [mul_assoc, hU', ← mul_assoc, hC.rel g hgH, Matrix.map_mul]
  have fU := entriesVanishBelowDistance_zero_of_sub_one S.fu
  have hG : EntriesVanishBelowDistance k 0 (γ1 * U.map (evT R)) := by
    have := hC.f1.mul (fU.map (evT R) (map_zero _)); rwa [zero_add] at this
  have hc : EntriesVanishBelowDistance k 0 ((cpr R c U V g).map (evT R)) := (entriesVanishBelowDistance_zero_modified_cocycle hC S hg).map _ (map_zero _)
  have hcW : EntriesVanishBelowDistance k d ((cpr R c U V g).map (evT R) - (wE E k c g).map (algebraMap E (DDr E))) := by
    have := (S.red g hg).map (evT R) (map_zero _)
    rwa [matrix_map_sub_of_map_sub _ (fun a b => map_sub _ a b), matrix_map_algebraMap_map_eval] at this
  have h0 : pr k 0 (γ1 * U.map (evT R)) = pr k 0 γ1 := by
    rw [EntriesVanishBelowDistance.distancePart_zero_mul hC.f1 (fU.map _ (map_zero _)), distancePart_map _ _ _ (map_zero _), distancePart_zero_eq_one_of_sub_one S.fu,
      Matrix.map_one _ (map_zero _) (map_one _), mul_one]
  have key := distancePart_mul_eq_conj_sub (by exact_mod_cast hd) (componentwiseGaloisAction E g) hG hc hcW (pr_zero_wE_map _ c g) hrel h0 hC.inv
    (map_mul_map_inv_eq_one_of_isContinuousRepOn _ hC.rp hg1) (hC.rel0 g hgH)
  have e1 : (q0 R k c d U V g).map R.ι = (distanceCocycleDefect R k c d U V g).map (evT R) := by rw [q_C hC S hd hg, ev_C]
  rw [e1, distanceCocycleDefect, matrix_map_sub_of_map_sub _ (fun a b => map_sub _ a b), matrix_map_sub_of_map_sub _ (fun a b => map_sub _ a b), Matrix.map_mul, Matrix.map_mul,
    Matrix.map_mul, ← distancePart_map _ _ _ (map_zero _), diagonalPartPolynomial, diagonalPartPolynomial, matrix_map_algebraMap_map_eval, matrix_map_algebraMap_map_eval, matrix_map_galois_map_eval_comm hR hgA, key, bM, matrix_map_sub_of_map_sub _ (fun a b => map_sub _ a b)]
  simp only [mul_sub, sub_mul]
  abel
end

end
end PhiModuleTheory.X.ConjugatedCocycleEigen
end
section

open scoped Polynomial Matrix

namespace PhiModuleTheory.X.ExtensionInductiveStep
open PadicHodge Polynomial PhiModuleTheory.X.MatrixDistanceFiltration PhiModuleTheory.X.PolynomialEigenEvaluation PhiModuleTheory.X.AdaptedPolynomialMatrices PhiModuleTheory.X.KroneckerRepAction PhiModuleTheory.X.DiagonalFiltrationSetup PhiModuleTheory.X.DerivativeRelationReduction PhiModuleTheory.X.ExtensionInductionData
  PhiModuleTheory.X.ConjugatedCocycleEigen
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {B : Type} [CommRing B] [Algebra E B] {R : SemistablePeriodData E B}
  {n : ℕ} {k : Fin n → ℤ}

theorem matrix_map_galois_map_C_comm (g : Γ p) (M : Matrix (Fin n) (Fin n) B) : (M.map (R.s g)).map C = (M.map C).map (R.sX g) := by
  ext i j : 1; simp only [Matrix.map_apply, sX_map_C]
theorem matrix_map_algebraMap_map_C (W : Matrix (Fin n) (Fin n) E) :
    (W.map (algebraMap E B)).map C = W.map (algebraMap E B[X]) := by
  ext i j : 1; simp only [Matrix.map_apply, Polynomial.algebraMap_apply]
theorem matrix_smul_map_C (r : B) (M : Matrix (Fin n) (Fin n) B) : (r • M).map C = C r • M.map C := by
  ext i j : 1; simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, C_mul]

theorem adapted_pow (hR : R.Ok) {Y : Matrix (Fin n) (Fin n) B[X]} (hY : AdS R k 0 Y) (m : ℕ) : AdS R k 0 (Y ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact adapted_one
  | succ m ih => rw [pow_succ]; have := ih.mul hR hY; rwa [add_zero] at this
theorem adapted_geom (hR : R.Ok) {Y : Matrix (Fin n) (Fin n) B[X]} (hY : AdS R k 0 Y) (N : ℕ) :
    AdS R k 0 (∑ m ∈ Finset.range N, Y ^ m) :=
  Finset.sum_induction _ (AdS R k 0) (fun _ _ ha hb => ha.add hb) (adapted_zero 0) fun m _ => adapted_pow hR hY m

theorem distancePart_conj_blockDiagonal {A : Type} [CommRing A] (s : ℤ) (W Wi M : Matrix (Fin n) (Fin n) A) (hW : pr k 0 W = W)
    (hWi : pr k 0 Wi = Wi) : pr k s (W * M * Wi) = W * pr k s M * Wi := by
  conv_lhs => rw [← hW, ← hWi]
  rw [pr_mul_pr_zero, pr_pr_zero_mul, hW, hWi]

def Tm (E : PadicCoeffField p) [Algebra E B] (R : SemistablePeriodData E B) (k : Fin n → ℤ) (c : Γ p → Matrix (Fin n) (Fin n) B) (g : Γ p)
    (M : Matrix (Fin n) (Fin n) B[X]) : Matrix (Fin n) (Fin n) B[X] :=
  diagonalPartPolynomial E k c g * M.map (R.sX g) * diagonalPartPolynomial E k c g⁻¹ - M

theorem twistedConjugation_add (c : Γ p → Matrix (Fin n) (Fin n) B) (g : Γ p) (M N : Matrix (Fin n) (Fin n) B[X]) :
    Tm E R k c g (M + N) = Tm E R k c g M + Tm E R k c g N := by
  simp only [Tm, Matrix.map_add _ (map_add _), mul_add, add_mul]; abel

theorem step (hx : HXs p) {H H1 : Subgroup (Γ p)} {c : Γ p → Matrix (Fin n) (Fin n) B}
    {γ1 γ0i : Matrix (Fin n) (Fin n) (DDr E)} (hC : Ctx R k H H1 c γ1 γ0i) {d : ℕ} (hd : 0 < d)
    {Hd : Subgroup (Γ p)} {U V : Matrix (Fin n) (Fin n) B[X]} (S : DistanceRemovalState R k H1 c d Hd U V) :
    ∃ (Hd' : Subgroup (Γ p)) (U' V' : Matrix (Fin n) (Fin n) B[X]), DistanceRemovalState R k H1 c (d + 1) Hd' U' V' := by
  have hR := hC.ok
  have hdz : (0 : ℤ) < d := by exact_mod_cast hd
  have rpd := isContinuousRepOn_mono hC.rp S.le S.op
  obtain ⟨H', hH'le, hH'op, x, a, hxe, hae, har, hz⟩ := hx E B R hR (Fin n × Fin n) Hd (conjugationKroneckerRep₂ (wE E k c)) d
    (fun g q => q0 R k c d U V g q.1 q.2) (fun q => bM R k γ1 γ0i d U V q.1 q.2)
    (fun g hg => hC.fix (hC.le (S.le hg))) (isRp_kW rpd) (isUnramifiedOn_kW rpd (isUnramifiedOn_mono hC.un S.le)) hd
    (fun g hg q => q_eig hC S hd hg q.1 q.2)
    (fun g hg q => by rw [deRhamTensorAction_adjointRep_eq_conj]; exact congrArg (fun M => M q.1 q.2) (q_ev hC S hd hg))
  obtain ⟨Xm, hXm⟩ : ∃ Xm : Matrix (Fin n) (Fin n) B, Xm = Matrix.of fun i j => x (i, j) := ⟨_, rfl⟩
  obtain ⟨Am, hAm⟩ : ∃ Am : Matrix (Fin n) (Fin n) E, Am = Matrix.of fun i j => a (i, j) := ⟨_, rfl⟩
  have hdgE : ∀ h, pr k 0 (wE E k c h) = wE E k c h := fun h => distancePart_zero_of_blockDiagonal _ (wE_eq_zero_of_ne c h)
  have hinvA : ∀ g ∈ H', wE E k c g * pr k d Am * wE E k c g⁻¹ = pr k d Am := fun g hg => by
    have h1 : wE E k c g * Am * wE E k c g⁻¹ = Am := by
      have h3 : Matrix.kroneckerMap (· * ·) (wE E k c g) (wE E k c g⁻¹).transpose *ᵥ (fun q => Am q.1 q.2) =
          fun q => Am q.1 q.2 := by rw [hAm]; exact har g hg
      have := (kron_mulVec (wE E k c g) (wE E k c g⁻¹) Am).symm.trans h3
      exact Matrix.ext fun i j => congrFun this (i, j)
    rw [← distancePart_conj_blockDiagonal _ _ _ _ (hdgE g) (hdgE g⁻¹), h1]
  have hq0p : ∀ g ∈ Hd, pr k d (q0 R k c d U V g) = q0 R k c d U V g := fun g hg => by
    rw [q0, distancePart_map _ _ _ (coeff_zero 0), (q_ad hC S hg).2]
  have eqQ : ∀ g ∈ H', q0 R k c d U V g = (wE E k c g).map (algebraMap E B) * (pr k d Xm).map (R.s g) *
      (wE E k c g⁻¹).map (algebraMap E B) - pr k d Xm + R.cK g • (pr k d Am).map (algebraMap E B) := fun g hg => by
    have h1 : q0 R k c d U V g = (wE E k c g).map (algebraMap E B) * Xm.map (R.s g) *
        (wE E k c g⁻¹).map (algebraMap E B) - Xm + R.cK g • Am.map (algebraMap E B) := by
      refine Matrix.ext fun i j => ?_
      have h2 := hz g hg (i, j)
      have e := action_adjointRep_eq_conj R (wE E k c) g Xm
      have e3 : x = fun q => Xm q.1 q.2 := by rw [hXm]; rfl
      rw [e3, e] at h2
      simp only at h2
      rw [h2, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, hAm, Matrix.of_apply,
        smul_eq_mul, Algebra.smul_def, mul_comm]
    rw [← hq0p g (hH'le hg), h1, distancePart_add, distancePart_sub, distancePart_conj_blockDiagonal _ _ _ _ (pr_zero_wE_map _ c g) (pr_zero_wE_map _ c g⁻¹),
      distancePart_map _ _ _ (map_zero _), distancePart_smul, distancePart_map _ _ _ (map_zero _)]
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (Fin n) (Fin n) B[X],
      Y = yM R k d U V + (pr k d Xm).map C + (X : B[X]) • (pr k d Am).map (algebraMap E B[X]) := ⟨_, rfl⟩
  have hqT : ∀ g ∈ H', distanceCocycleDefect R k c d U V g = Tm E R k c g ((pr k d Xm).map C) +
      C (R.cK g) • (pr k d Am).map (algebraMap E B[X]) := fun g hg => by
    rw [q_C hC S hd (hH'le hg), eqQ g hg, Matrix.map_add _ (map_add _), Matrix.map_sub _ (map_sub _), Matrix.map_mul,
      Matrix.map_mul, matrix_map_galois_map_C_comm, matrix_map_algebraMap_map_C, matrix_map_algebraMap_map_C, matrix_smul_map_C, matrix_map_algebraMap_map_C, Tm, diagonalPartPolynomial, diagonalPartPolynomial]
  have hTa : ∀ g ∈ H', Tm E R k c g ((X : B[X]) • (pr k d Am).map (algebraMap E B[X])) =
      C (R.cK g) • (pr k d Am).map (algebraMap E B[X]) := fun g hg => by
    have h1 : ((X : B[X]) • (pr k d Am).map (algebraMap E B[X])).map (R.sX g) =
        (X + C (R.cK g)) • (pr k d Am).map (algebraMap E B[X]) := by
      ext i j : 1; simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, sX_X_eq_add_C, sX_algebraMap]
    have h2 : diagonalPartPolynomial E k c g * (pr k d Am).map (algebraMap E B[X]) * diagonalPartPolynomial E k c g⁻¹ = (pr k d Am).map (algebraMap E B[X]) := by
      rw [diagonalPartPolynomial, diagonalPartPolynomial, ← Matrix.map_mul, ← Matrix.map_mul, hinvA g hg]
    rw [Tm, h1, Matrix.mul_smul, Matrix.smul_mul, h2, add_smul]; abel
  have hP : ∀ g ∈ H', pr k d (cpr R c U V g) = diagonalPartPolynomial E k c g * Y.map (R.sX g) - Y * diagonalPartPolynomial E k c g := fun g hg => by
    have hg1 : g ∈ H1 := S.le (hH'le hg)
    have e1 : pr k d (cpr R c U V g) * diagonalPartPolynomial E k c g⁻¹ = distanceCocycleDefect R k c d U V g + Tm E R k c g (yM R k d U V) := by
      rw [distanceCocycleDefect, Tm]; abel
    have e2 : Tm E R k c g Y = distanceCocycleDefect R k c d U V g + Tm E R k c g (yM R k d U V) := by
      rw [hY, twistedConjugation_add, twistedConjugation_add, hTa g hg, hqT g hg]; abel
    have hWi : diagonalPartPolynomial E k c g⁻¹ * diagonalPartPolynomial E k c g = 1 := by
      have := map_mul_map_inv_eq_one_of_isContinuousRepOn (algebraMap E B[X]) hC.rp (H1.inv_mem hg1); rwa [inv_inv] at this
    calc pr k d (cpr R c U V g) = pr k d (cpr R c U V g) * diagonalPartPolynomial E k c g⁻¹ * diagonalPartPolynomial E k c g := by
          rw [mul_assoc, hWi, mul_one]
      _ = Tm E R k c g Y * diagonalPartPolynomial E k c g := by rw [e1, e2]
      _ = _ := by rw [Tm, sub_mul, mul_assoc _ (diagonalPartPolynomial E k c g⁻¹), hWi, mul_one]
  have aν : AdS R k (-R.e) (nuM U V) := by
    have := S.av.mul hR (S.au.deriv hR); rwa [zero_add, zero_sub] at this
  have ay : AdS R k 0 (yM R k d U V) := (aν.pr _).integ hR
  have py : pr k d (yM R k d U V) = yM R k d U V := by rw [yM, distancePart_map _ _ _ polynomialAntiderivative_zero, distancePart_idem]
  have axp : AdS R k 0 ((pr k d Xm).map C) := fun i j => by
    rw [Matrix.map_apply, distancePart_apply]
    split_ifs with h
    · rw [h, add_zero]; exact (isFrobeniusEigenPolynomial_C_iff_eigen _ _).2 (by rw [hXm, Matrix.of_apply]; exact hxe (i, j))
    · rw [map_zero]; exact isFrobeniusEigenPolynomial_zero _
  have axa : AdS R k 0 ((X : B[X]) • (pr k d Am).map (algebraMap E B[X])) := fun i j => by
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, distancePart_apply]
    split_ifs with h
    · by_cases he : d = R.e
      · have := (isFrobeniusEigenPolynomial_X (R := R)).mul hR (isFrobeniusEigenPolynomial_algebraMap (Am i j)); rwa [h, he]
      · have : Am i j = 0 := by rw [hAm, Matrix.of_apply, hae he]; rfl
        rw [this, map_zero, mul_zero]; exact isFrobeniusEigenPolynomial_zero _
    · rw [map_zero, mul_zero]; exact isFrobeniusEigenPolynomial_zero _
  have aY : AdS R k 0 Y := by rw [hY]; exact (ay.add axp).add axa
  have pY : pr k d Y = Y := by
    rw [hY, distancePart_add, distancePart_add, distancePart_smul, distancePart_map _ _ _ (map_zero _), distancePart_map _ _ _ (map_zero _), distancePart_idem, distancePart_idem, py]
  have hFY : EntriesVanishBelowDistance k d Y := by rw [← pY]; exact filtration_projection_compat _ _
  obtain ⟨hG1, hG2, hG0⟩ := geom hdz hFY
  refine ⟨H', U * (1 - Y), (∑ m ∈ Finset.range (top k), Y ^ m) * V,
    ⟨hH'le.trans S.le, hH'op, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [mul_assoc U, ← mul_assoc (1 - Y), hG2, one_mul, S.uv]
  · have e : U * (1 - Y) - 1 = (U - 1) - U * Y := by rw [mul_sub, mul_one]; abel
    rw [e]; exact S.fu.sub (((entriesVanishBelowDistance_zero_of_sub_one S.fu).mul hFY).mono (by omega))
  · have e : (∑ m ∈ Finset.range (top k), Y ^ m) * V - 1 =
        (∑ m ∈ Finset.range (top k), Y ^ m) * Y * V + (V - 1) := by
      calc (∑ m ∈ Finset.range (top k), Y ^ m) * V - 1 =
            ((∑ m ∈ Finset.range (top k), Y ^ m) * (1 - Y) + (∑ m ∈ Finset.range (top k), Y ^ m) * Y) * V - 1 := by
              noncomm_ring
        _ = _ := by rw [hG1]; noncomm_ring
    rw [e]; exact (((hG0.mul hFY).mul (entriesVanishBelowDistance_zero_of_sub_one S.fv)).mono (by omega)).add S.fv
  · have := S.au.mul hR (adapted_one.sub aY); rwa [add_zero] at this
  · have := (adapted_geom hR aY (top k)).mul hR S.av; rwa [add_zero] at this
  · intro g hg
    have e : (∑ m ∈ Finset.range (top k), Y ^ m) * V * (c g).map C * (U * (1 - Y)).map (R.sX g) =
        (∑ m ∈ Finset.range (top k), Y ^ m) * cpr R c U V g * (1 - Y.map (R.sX g)) := by
      rw [Matrix.map_mul, Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), cpr]
      simp only [mul_assoc]
    rw [e]
    have := red_new hdz (S.red g (hH'le hg)) (pr_zero_wE_map _ c g) (hFY.map _ (map_zero _)) hG0 hG1 (hP g hg)
    push_cast; exact this

end
end PhiModuleTheory.X.ExtensionInductiveStep
end
section

open scoped Polynomial Matrix

namespace PhiModuleTheory.X
open PadicHodge Polynomial PhiModuleTheory.X.MatrixDistanceFiltration PhiModuleTheory.X.AdaptedPolynomialMatrices PhiModuleTheory.X.KroneckerRepAction PhiModuleTheory.X.DiagonalFiltrationSetup PhiModuleTheory.X.ExtensionInductionData PhiModuleTheory.X.ExtensionInductiveStep

namespace ExtensionInductionAllDistances
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {B : Type} [CommRing B] [Algebra E B] {R : SemistablePeriodData E B}
  {n : ℕ} {k : Fin n → ℤ}

theorem base {H H1 : Subgroup (Γ p)} {c : Γ p → Matrix (Fin n) (Fin n) B} {γ1 γ0i : Matrix (Fin n) (Fin n) (DDr E)}
    (hC : Ctx R k H H1 c γ1 γ0i) : DistanceRemovalState R k H1 c 1 H1 1 1 where
  le := le_refl _
  op := hC.rp.op
  uv := one_mul 1
  fu := by rw [sub_self]; exact entriesVanishBelowDistance_zero 1
  fv := by rw [sub_self]; exact entriesVanishBelowDistance_zero 1
  au := adapted_one
  av := adapted_one
  red g hg := by
    have hgH := hC.le hg
    have fc : EntriesVanishBelowDistance k 0 (c g) := fun i j h => ((hC.hc g hgH i j).1 (by omega))
    rw [Matrix.map_one _ (map_zero _) (map_one _), one_mul, mul_one, ← matrix_map_algebraMap_map_C,
      wE_map_eq_pr_zero hC.ok fun i j h => ((hC.hc g hgH i j).2 h), ← Matrix.map_sub _ (map_sub _)]
    have := fc.entriesVanishBelowDistance_sub_distancePart.map C (map_zero _)
    rwa [zero_add] at this

theorem all_d (hx : HXs p) {H H1 : Subgroup (Γ p)} {c : Γ p → Matrix (Fin n) (Fin n) B}
    {γ1 γ0i : Matrix (Fin n) (Fin n) (DDr E)} (hC : Ctx R k H H1 c γ1 γ0i) (m : ℕ) :
    ∃ (Hd : Subgroup (Γ p)) (U V : Matrix (Fin n) (Fin n) B[X]), DistanceRemovalState R k H1 c (m + 1) Hd U V := by
  induction m with
  | zero => exact ⟨H1, 1, 1, base hC⟩
  | succ m ih =>
    obtain ⟨Hd, U, V, S⟩ := ih
    exact step hx hC (Nat.succ_pos m) S

end
end ExtensionInductionAllDistances

open ExtensionInductionAllDistances in
theorem extension_step_of_sen (p : ℕ) [Fact p.Prime] (_hb : Bas p) (ht : Tri p) (hs : SenTheoremWithCoefficients p) (hx : HXs p) : PeriodExtensionStep p := by
  intro E B _ _ R hR n k H c γ hH hHA hc
  obtain ⟨H1, hle, hrp, hun, γ1, γ0i, f1, inv, rel, rel0⟩ := setup hR ht hs hH hHA hc
  have hC : Ctx R k H H1 c γ1 γ0i := ⟨hR, hle, hHA, hrp, hun, f1, inv, rel, rel0, fun g hg => (hc g hg).2⟩
  obtain ⟨Hd, U, V, S⟩ := all_d hx hC (top k)
  have hW : ∀ g ∈ Hd, V * (c g).map C * U.map (R.sX g) = (wE E k c g).map (algebraMap E B[X]) := fun g hg =>
    sub_eq_zero.1 (EntriesVanishBelowDistance.eq_zero (by push_cast; omega) (S.red g hg))
  obtain ⟨H', hH'le, hH'op, u, hu⟩ := hR.unr (Fin n) Hd (wE E k c) (isContinuousRepOn_mono hrp S.le S.op) (isUnramifiedOn_mono hun S.le)
  let Ug : GL (Fin n) B[X] := ⟨U, V, S.uv, mul_eq_one_comm.1 S.uv⟩
  refine ⟨H', hH'le.trans (S.le.trans hle), hH'op, Ug * Matrix.GeneralLinearGroup.map C u, fun g hg => ?_⟩
  have hUc : (c g).map C * U.map (R.sX g) = U * (wE E k c g).map (algebraMap E B[X]) := by
    rw [← hW g (hH'le hg), ← mul_assoc, ← mul_assoc, S.uv, one_mul]
  show (c g).map C * (U * u.val.map C).map (R.sX g) = U * u.val.map C
  rw [Matrix.map_mul, ← matrix_map_galois_map_C_comm, ← mul_assoc, hUc, mul_assoc, ← matrix_map_algebraMap_map_C, ← Matrix.map_mul, hu g hg]

end PhiModuleTheory.X
end
