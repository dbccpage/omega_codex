import Gln.GaussianModel.QuaternionForms.ModularCurves.CuspForms.AtkinLehnerCosets

namespace QuaternionForms.Modular
open CongruenceSubgroup Forms
open scoped MatrixGroups

variable {N q : ℕ} {t : Gamma0 N → Option (Fin q) → Gamma0 N} {φ : Gamma0 N → ℤ}

namespace Forms

theorem atkinLehner_one_coe_gamma0 (γ : Gamma0 N) : IsAtkinLehnerMatrix N 1 γ.1.1 := .of_det γ.1.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (Gamma0_mem.1 γ.2))

def size (A : Mat) : ℤ := A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2

theorem size_nonneg (A : Mat) : 0 ≤ size A := by unfold size; positivity

theorem size_mul (A B : Mat) : size (A * B) ≤ size A * size B := by
  have h (i j) := sq_nonneg (A i 0 * B 1 j - A i 1 * B 0 j)
  simp only [size, mul_entry]
  linarith [h 0 0, h 0 1, h 1 0, h 1 1]

theorem size_hecke (hq : q.Prime) (i) : size (heckeMatrix q i) ≤ 3 * q ^ 2 := by
  have := hq.pos
  rcases i with _ | ⟨i, hi⟩ <;> simp [size, heckeMatrix] <;> nlinarith

theorem finite_small : {g : SL(2, ℤ) | size g ≤ 3}.Finite := by
  refine ((Set.Finite.pi' fun _ : Fin 2 => Set.Finite.pi' fun _ : Fin 2 => Set.finite_Icc (-2 : ℤ) 2).preimage
    (f := fun (g : SL(2, ℤ)) i j => g i j) (fun _ _ _ _ h => Subtype.ext h)).subset fun g (h : size g ≤ 3) i j => ?_
  have k (i j) := sq_nonneg (g i j)
  have : ∀ i j, g i j ^ 2 ≤ 2 ^ 2 := by
    simp only [Fin.forall_fin_two, size] at h k ⊢
    omega
  exact abs_le_of_sq_le_sq' (this i j) (by simp)

theorem exists_smaller (g : SL(2, ℤ)) (h : 3 < size g) : ∃ s x : SL(2, ℤ), size s ≤ 3 ∧ size x < size g ∧ g = s * x := by
  suffices ∃ s : SL(2, ℤ), size s.1.adjugate ≤ 3 ∧ size (s.1 * g) < size g from
    let ⟨s, h, k⟩ := this; ⟨s⁻¹, s * g, h, k, by simp⟩
  by_contra! k
  have h1 := k ⟨!![1, 1; 0, 1], by simp⟩ (by simp [size])
  have h2 := k ⟨!![1, -1; 0, 1], by simp⟩ (by simp [size])
  have h3 := k ⟨!![1, 0; 1, 1], by simp⟩ (by simp [size])
  have h4 := k ⟨!![1, 0; -1, 1], by simp⟩ (by simp [size])
  simp only [size, mul_entry] at h h1 h2 h3 h4
  simp at h1 h2 h3 h4
  have hd := g.2
  rw [Matrix.det_fin_two] at hd
  have key (u v w : ℤ) (hu : |2 * w| ≤ u) (hv : |2 * w| ≤ v) (e : u * v = 1 + w ^ 2) : u + v ≤ 3 := by
    have := mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)
    rw [abs_mul_abs_self] at this
    obtain rfl : w = 0 := by nlinarith
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' e with h | h <;> omega
  have := key (g 0 0 ^ 2 + g 0 1 ^ 2) (g 1 0 ^ 2 + g 1 1 ^ 2) (g 0 0 * g 1 0 + g 0 1 * g 1 1) (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) (by linear_combination (g 0 0 * g 1 1 - g 0 1 * g 1 0 + 1) * hd)
  linarith

theorem class_bound [NeZero N] (hφ : φ ∈ classes N ℤ) : ∃ C : ℤ, 0 ≤ C ∧ ∀ γ, |φ γ| ≤ C * size γ.1.1 := by
  let r (g : SL(2, ℤ)) : Gamma0 N := ⟨(g : SL(2, ℤ) ⧸ Gamma0 N).out⁻¹ * g, QuotientGroup.eq.1 (by simp)⟩
  have hr (g : SL(2, ℤ)) (γ : Gamma0 N) : φ (r (g * γ)) = φ (r g) + φ γ := by
    rw [← hφ.1]
    exact congrArg φ (Subtype.ext (by simp [r, mul_assoc]))
  obtain ⟨C, hC⟩ := ((finite_small.prod (Set.finite_univ (α := SL(2, ℤ) ⧸ Gamma0 N))).image
    fun x => |φ (r (x.1 * x.2.out)) - φ (r x.2.out)|).bddAbove
  have step (s x : SL(2, ℤ)) (hs : size s ≤ 3) : |φ (r (s * x)) - φ (r x)| ≤ C := by
    obtain ⟨γ, h⟩ := QuotientGroup.mk_out_eq_mul (Gamma0 N) x
    exact hC ⟨(s, x), ⟨hs, trivial⟩, by simp only [h, ← mul_assoc, hr, add_sub_add_right_eq_sub]⟩
  have h0 : 0 ≤ C := (abs_nonneg _).trans (step 1 1 (by simp [size]))
  have pos (g : SL(2, ℤ)) : 1 ≤ size g := by
    have hd := g.2
    rw [Matrix.det_fin_two] at hd
    unfold size
    linarith [sq_nonneg (g 0 0 - g 1 1), sq_nonneg (g 0 1 + g 1 0)]
  have main (n : ℕ) : ∀ g : SL(2, ℤ), size g ≤ n → |φ (r g) - φ (r 1)| ≤ C * size g := by
    induction n with
    | zero => intro g h; have := pos g; omega
    | succ n ih =>
      intro g hg
      rcases le_or_gt (size g) 3 with h | h
      · exact (mul_one g ▸ step g 1 h).trans (le_mul_of_one_le_right h0 (pos g))
      obtain ⟨s, x, hs, hx, rfl⟩ := exists_smaller g h
      nlinarith [step s x hs, ih x (by omega), abs_sub_le (φ (r (s * x))) (φ (r x)) (φ (r 1))]
  refine ⟨C, h0, fun γ => ?_⟩
  have := main _ (1 * γ.1) (Int.self_le_toNat _)
  rwa [hr, add_sub_cancel_left, one_mul] at this

end Forms

theorem exists_isHecke (hq : q.Prime) (hN : ¬ q ∣ N) : ∃ t : Gamma0 N → Option (Fin q) → Gamma0 N, IsHecke t := by
  choose e _ h using fun γ : Gamma0 N => (atkinLehner_one_coe_gamma0 γ).perm (one_dvd _) hq hq.not_dvd_one
  choose B hB h using fun γ i => h γ i (by simp [cosets, hN])
  exact ⟨fun γ i => ⟨⟨B γ i, (hB γ i).det⟩, Gamma0_mem.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (hB γ i).c)⟩, fun γ => ⟨e γ, h γ⟩⟩

theorem IsHecke.mem_classes (hq : q.Prime) (ht : IsHecke t) (hφ : φ ∈ classes N ℤ) : (fun γ => ∑ i, φ (t γ i)) ∈ classes N ℤ := by
  refine ⟨fun γ δ => ?_, Finset.sum_eq_zero fun i _ => ?_⟩
  · obtain ⟨e, he⟩ := ht γ
    obtain ⟨f, hf⟩ := ht δ
    obtain ⟨g, hg⟩ := ht (γ * δ)
    have this (i) : t (γ * δ) i = t γ i * t δ (e i) := by
      refine Subtype.ext (Subtype.ext (hermite_unique (i := g i) (j := f (e i)) hq (by rw [(t _ i).1.2]; exact_mod_cast hq.not_dvd_one) ?_).2)
      rw [← hg]
      change _ * (γ.1.1 * δ.1.1) = (t γ i).1.1 * (t δ (e i)).1.1 * _
      rw [← mul_assoc, he, mul_assoc, hf, mul_assoc]
    simp only [this, hφ.1, Finset.sum_add_distrib, Equiv.sum_comp e fun i => φ (t δ i)]
  · obtain ⟨e, he⟩ := ht (shift N)
    have h := (mat_ext.1 (he i)).2.2.1
    generalize t (shift N) i = γ, e i = j at h
    have hc : γ.1.1 1 0 = 0 := by
      simp only [mul_entry] at h
      cases i <;> cases j <;> simpa [heckeMatrix, shift, ModularGroup.T, hq.ne_zero] using h.symm
    have hd := γ.1.2
    rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hd
    have : γ * γ = shift N ^ (γ.1.1 * γ.1.1) 0 1 := by
      refine Subtype.ext (Subtype.ext (Eq.trans ?_ (ModularGroup.coe_T_zpow _).symm))
      change γ.1.1 * γ.1.1 = _
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' hd with h | h <;> simp [mat_ext, mul_entry, h.1, h.2, hc]
    let F : Gamma0 N →* Multiplicative ℤ := .mk' (fun γ => .ofAdd (φ γ)) hφ.1
    have : F (γ * γ) = 1 := by rw [this, map_zpow, show F (shift N) = 1 from hφ.2, one_zpow]
    linarith [show φ (γ * γ) = 0 from this, hφ.1 γ γ]

theorem hecke_bound [NeZero N] (hφ : φ ∈ classes N ℤ) (γ : Gamma0 N) :
    ∃ C : ℤ, ∀ (q : ℕ) (t : Gamma0 N → Option (Fin q) → Gamma0 N), q.Prime → IsHecke t → |∑ i, φ (t γ i)| ≤ C * q ^ 10 := by
  obtain ⟨C, h0, hC⟩ := class_bound hφ
  refine ⟨18 * C * size γ.1.1, fun q t hq ht => ?_⟩
  obtain ⟨e, he⟩ := ht γ
  have h1 : (1 : ℤ) ≤ q := mod_cast hq.pos
  have hs := size_nonneg γ.1.1
  have this (i) : size (t γ i).1.1 ≤ 3 * q ^ 2 * size γ.1.1 * (3 * q ^ 2) := calc
    _ ≤ q ^ 2 * size (t γ i).1.1 := le_mul_of_one_le_left (size_nonneg _) (one_le_pow₀ h1)
    _ = size ((q : ℤ) • (t γ i).1.1) := by simp only [size, Matrix.smul_apply, smul_eq_mul]; ring
    _ ≤ _ := by
      rw [smul_eq_of_hecke (he i)]
      refine (size_mul _ _).trans (mul_le_mul ((size_mul _ _).trans (by grw [size_hecke hq])) ?_ (size_nonneg _) (by positivity))
      exact le_trans (by simp [size, Matrix.adjugate_fin_two]; linarith) (size_hecke hq (e i))
  calc _ ≤ ∑ i : Option (Fin q), C * (3 * q ^ 2 * size γ.1.1 * (3 * q ^ 2)) := by grw [Finset.abs_sum_le_sum_abs]; gcongr with i; grw [hC, this]
    _ = 9 * C * size γ.1.1 * (q ^ 5 + q ^ 4) := by simp; ring
    _ ≤ 9 * C * size γ.1.1 * (q ^ 10 + q ^ 10) := by gcongr <;> simp
    _ = _ := by ring

end QuaternionForms.Modular
