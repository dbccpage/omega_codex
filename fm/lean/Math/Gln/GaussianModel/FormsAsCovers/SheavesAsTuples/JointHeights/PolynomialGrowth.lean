import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.JointHeights.BoundedHeightApproximation
import Gln.GaussianModel.AllRanks.CountingFunctions.RoughBase

noncomputable section
namespace FormsAsCovers.Tuples
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Lin.Sub Finset Filter Topology

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {H : Count.Sizes k} {A : Ω.Sub Unit} {s δ ε T : ℝ} {d : ℕ} {𝒯 : Sys Ω → Prop}

namespace Sum

theorem exists_far (u : H.UpLow d 𝒯) (p : 0 < ε) (T0 : 0 < T) (tilt : ∀ h ∈ H, tiltHt T (h.emb A) ≤ 1)
    (far : ∀ B, dist B A ≤ 2 * ε → ¬HtLe H B |s|) :
    ∃ A' t, H.Size (sys ⊤ A') t ∧ H.tilt (sys ⊤ A') T ≤ #H * (2 / ε) ∧ ∀ B, dist B A' ≤ ε → ¬HtLe H B s := by
  have top : 2 * ε < dist ⊤ A := not_le.1 fun h => far _ h ((HtLe.const k.top).mono (abs_nonneg s))
  obtain ⟨A', t, near, -, size⟩ := u.dense (A := A) (by rintro rfl; rw [dist_self] at top; linarith) (lt_min p (inv_pos.2 T0))
  rw [lt_min_iff] at near
  refine ⟨A', t, size, ?_, fun B b h => far B (by linarith [dist_triangle B A' A]) (h.mono (le_abs_self s))⟩
  refine (sum_le_card_nsmul _ _ _ fun h m => ?_).trans_eq (nsmul_eq_mul ..)
  have e : h.emb ⊤ ⊓ h.emb A' = h.emb.total A' := (h.emb.total.map_inf ⊤ A').symm.trans (by simp)
  have l : tiltHt T (h.emb.total A) ≤ 1 := tilt h m
  rw [h.tilt_sys trivial trivial, e]
  refine div_le_div₀ zero_le_two ?_ p (by linarith [dist_triangle ⊤ A' A, dist_eq_excess_add_excess ⊤ A', excess_eq_zero₂.2 (le_top (a := A'))])
  grw [tiltHt_le_add T0.le _ (h.emb.total A), h.emb.total.dist_eq, l, near.2.le, mul_inv_cancel₀ T0.ne']; norm_num

theorem exists_exponent (δ0 : 0 < δ) (K c : ℝ) (K0 : 0 ≤ K) (c0 : 0 ≤ c) (d : ℕ) : ∃ J : ℕ, 0 < J ∧ K * (K * (1 + c * J ^ 2)) ^ d ≤ (1 + δ) ^ J := by
  obtain ⟨J, J0, l⟩ := ((eventually_gt_atTop 0).and (((tendsto_pow_const_div_const_pow_of_one_lt (2 * d) (lt_add_of_pos_right 1 δ0)).const_mul
    (K * (K * (1 + c)) ^ d)).eventually_le_const (by simp : _ < (1 : ℝ)))).exists
  rw [← mul_div_assoc, div_le_one (by positivity), pow_mul, mul_assoc, ← mul_pow, mul_assoc] at l
  have : (1 : ℝ) ≤ J ^ 2 := one_le_pow₀ (mod_cast J0)
  exact ⟨J, J0, l.trans' (by gcongr; linarith)⟩

theorem exists_step {f : ℕ → ℕ → ℝ} {n J : ℕ} (mono : ∀ j i, f j i ≤ f (j + 1) i) (lo : ∀ i, 0 ≤ f 0 i) (hi : ∀ i, f n i ≤ 2)
    (long : J * 2 < n * δ) : ∃ j < n, ∀ i < J, f (j + 1) i - f j i ≤ δ := by
  have : ∑ j ∈ range n, ∑ i ∈ range J, (f (j + 1) i - f j i) < ∑ _ ∈ range n, δ := by
    rw [sum_comm]
    refine (sum_le_card_nsmul _ _ 2 fun i _ => ?_).trans_lt (by simpa using long)
    linarith [sum_range_sub (f · i) n, lo i, hi i]
  obtain ⟨j, m, l⟩ := exists_lt_of_sum_lt this
  exact ⟨j, mem_range.1 m, fun i h => (single_le_sum (fun i _ => sub_nonneg.2 (mono j i)) (mem_range.2 h)).trans l.le⟩

variable [Complete Ω]

theorem exists_joint_of_tilt (u : H.UpLow d 𝒯) (r : k.Rich) (p : 0 < ε) :
    ∃ T > 0, ∃ c, ∀ A : Ω.Sub Unit, (∀ h ∈ H, tiltHt T (h.emb A) ≤ 1) → ∃ B, dist B A ≤ 2 * ε ∧ HtLe H B c := by
  by_contra! no
  obtain ⟨M, δ, M0, δ0, small⟩ : ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧ (M + 1) * (2 * δ) + M⁻¹ = ε :=
    ⟨2 / ε, ε / (4 * (2 / ε + 1)), by positivity, by positivity, by field_simp; ring⟩
  obtain ⟨K, K1, rough⟩ := u.exists_rough r
  obtain ⟨m, long⟩ := exists_nat_gt (4 / δ)
  obtain ⟨J, J0, wide⟩ := exists_exponent δ0 K (2 * m * (#H * (2 / ε))) (by positivity) (by positivity) d
  set T := K * (1 + 2 * m * (#H * (2 / ε)) * J ^ 2) with eT
  have T0 : 0 < T := by positivity
  choose A t size tilt far using fun s : ℝ => (no T T0 |s|).elim fun _ h => exists_far u p T0 h.1 h.2
  let c (j : ℕ) : ℝ := j.rec K fun _ c => c + t ((M + 1) * (2 * J * c))
  let X (j : ℕ) := sys ⊤ (A ((M + 1) * (2 * J * c j)))
  obtain ⟨O, κ, o, κ0, lo, hi⟩ := rough {∏ j ∈ range (m * J ^ 2), X j}
  replace hi := hi _ (mem_singleton_self _) (.prod fun _ _ => (size _).over) T T0 (by
    grw [H.tilt_prod_le (fun _ _ => (size _).over) T0.le, sum_le_card_nsmul _ _ _ fun _ _ => tilt _]
    simp only [eT, card_range, nsmul_eq_mul]; push_cast; exact le_of_eq (by ring))
  let P (n : ℕ) := O * ∏ j ∈ range n, X j
  have succ (j) : P (j + 1) = P j * X j := by simp only [P, prod_range_succ, mul_assoc]
  have bound (j) : H.Size (P j) (c j) := by
    induction j with
    | zero => simpa [P, c] using o
    | succ j ih => exact succ j ▸ ih.mul (size _)
  have mono {Λ : ℝ} (l : 0 ≤ Λ) : Monotone fun j => (P j).hull k Λ :=
    monotone_nat_of_le_succ fun j => succ j ▸ Sys.hull_le_mul r (bound j).over.source (size _).over l
  obtain ⟨j, lt, step⟩ := exists_step (f := fun j i => (P j).hull k (2 * ((1 + δ) ^ i * κ)) / ((1 + δ) ^ i * κ)) (n := m * J ^ 2) (J := J)
    (δ := δ / (2 * J)) (fun j i => div_le_div_of_nonneg_right (mono (by positivity) j.le_succ) (by positivity))
    (fun i => div_nonneg (Sys.hull_nonneg (by positivity)) (by positivity))
    (fun i => (div_le_iff₀ (by positivity)).2 ((bound _).over.hull_le (by positivity)))
    (by rw [div_lt_iff₀ δ0] at long; push_cast; field_simp; linarith)
  obtain ⟨Z, near, z⟩ := exists_near (A := A ((M + 1) * (2 * J * c j))) (J := J) r (bound j) κ0 δ0 M0 (by simpa [excess_of_ge₂] using (size _).over.pos)
    (lo.trans (by simpa [P] using mono κ0.le j.zero_le)) ((mono (by positivity) lt.le).trans (by
      have q : 0 < K * T ^ d * κ := by positivity
      have l := (hull_div_anti (X := P (m * J ^ 2)) (k := k) q (mul_le_mul_of_nonneg_right wide κ0.le)).trans
        ((div_le_iff₀ q).2 (hi.trans (by linarith)) : _ ≤ (1 / 2 : ℝ))
      linarith [(div_le_iff₀ (by positivity)).1 l]))
    fun i l => by
      have h := step i l
      rw [← sub_div, div_le_iff₀ (by positivity), succ] at h; linarith
  exact far _ Z (small ▸ near) z

end Sum

theorem exists_joint [Complete Ω] (u : H.UpLow d 𝒯) (r : k.Rich) {φ : Scaling k} (e : ∀ h ∈ H, φ.Scales h) (p : 0 < ε) :
    ∃ δ > 0, ∃ C, ∀ s > 0, ∀ A : Ω.Sub Unit, (∀ h ∈ H, ∃ Z, Bdl Z ∧ dist Z (h.emb A) ≤ δ ∧ ht Z ≤ s) → ∃ B, dist B A ≤ ε ∧ HtLe H B (C * s) := by
  obtain ⟨T, T0, c, h⟩ := Sum.exists_joint_of_tilt u r (half_pos p)
  refine ⟨(2 * T)⁻¹, by positivity, 2 * |c|, fun s s0 A a => ?_⟩
  have t : 0 < 2 * s := by positivity
  obtain ⟨B, near, b⟩ := h (φ.emb (2 * s)⁻¹ A) fun h m => by
    obtain ⟨Z, z, dz, hz⟩ := a h m
    grw [← inv_mul_cancel_left₀ t.ne' T, e h m A (inv_pos.2 t) (by positivity), tiltHt_le (by positivity) z, dz, hz]
    field_simp; norm_num
  refine ⟨φ.emb (2 * s) B, ?_, .of_tilt fun h m Λ l => ?_⟩
  · rw [← (φ.emb (2 * s)).dist_eq] at near
    simp only [← φ.emb_mul t (inv_pos.2 t), mul_inv_cancel₀ t.ne', φ.emb_one] at near; linarith
  · have l' : tiltHt ((2 * s)⁻¹ * Λ) (h.emb B) ≤ |c| := (tiltHt_le_ht (by positivity) (b h m).1).trans ((b h m).2.trans (le_abs_self c))
    grw [← mul_inv_cancel_left₀ t.ne' Λ, e h m B t (by positivity), l']; linarith

end FormsAsCovers.Tuples
