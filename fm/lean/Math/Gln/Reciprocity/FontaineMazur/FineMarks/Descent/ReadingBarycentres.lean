import Gln.Reciprocity.FontaineMazur.FineMarks.Descent.LevelLowering
import Gln.Reciprocity.FontaineMazur.Boxes.Reading.Basic
import Gln.Reciprocity.FontaineMazur.Traces.Barycentre

noncomputable section

open Set Function CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Boxes
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Fine

open Descent

variable {B : Base} {Θ A S : Type} [AddCommGroup Θ] {t n N T k : ℕ} {K : Set Θ}

theorem Descent.Invariant.fills {ξ : A → Θ} (h : Invariant K ξ) {ev : Θ →+ B.Torus}
    (onto : ∀ a, B.ϖ ^ n • a = 0 → a ∈ ev '' K) : Fills n fun x => ev (ξ x) := h.comp ev onto

variable [Finite A] [Nonempty A] [Finite S] [Nonempty S]

namespace Descent

variable {P : Points} {x : P.Point (A × S)} {a : P.Point A} {η : ℝ}

theorem noise_dist_coneAdd_neg_eq_dist_coneAdd_whole (x : P.Point (A × S)) (a : P.Point A) :
    dist (x ∔ P.sum (P.neg A) 0) (P.sum (a ∔ P.neg A) 0) = dist (x ∔ P.sum 0 (P.whole S)) (P.sum a (P.whole S)) := by
  rw [← P.dist_coneAdd_whole, P.coneAdd_whole_assoc, ← P.sum_whole, P.sum_coneAdd_sum, P.sum_coneAdd_sum]; simp

theorem over_of_dist_le (h : dist (x ∔ P.sum 0 (P.whole S)) (P.sum a (P.whole S)) ≤ η) (w : ℝ≥0) :
    Over w (w * η) (w • x) (w • a) 0 := by
  rw [← noise_dist_coneAdd_neg_eq_dist_coneAdd_whole] at h
  rw [Over, ← smul_coneAdd, ← EuclideanCone.smul_zero (X := P.Point S) w, ← P.smul_sum, dist_smul_smul, ← mul_add]
  gcongr
  exact (dist_triangle_left _ _ _).trans (add_le_add ((dist_coneAdd_le _ x).trans_eq (by simp)) h)

theorem abs_mass_reading_further_digits_sub_le [P.Descends] {ξ : A → B.Torus} (h : Fills n ξ) (le : t ≤ n) (d : S → B.Torus)
    (small : B.error (n - t) ≤ 1) :
    |P.mass (P.reading t fun x : A × S => ξ x.1 + d x.2) - P.mass (P.reading t ξ)| ≤ B.error (n - t) * (‖P.neg A‖ + 1) := by
  have h1 := P.dist_reading_add_coneAdd_le h le d
  have h2 := P.inner_info_reading_nonneg ((h.mono le).add_snd d) Prod.snd
  have h3 := P.inner_info_reading_le (fillsGiven_snd (ζ := fun x : A × S => ξ x.1 + d x.2) fun z => h.add_const (d z)) le
  generalize (P.reading t fun x : A × S => ξ x.1 + d x.2) = x at *
  rw [← noise_dist_coneAdd_neg_eq_dist_coneAdd_whole, coneAdd_comm x] at h1
  have h4 := (P.innerPairing.abs_pair_sub_le_right (P.sum (P.neg A) 0) _ _).trans
    (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
  have h5 := P.noise_inner_infoSubWhole_left Prod.snd x
  rw [P.noise_infoSubWhole_snd] at h5
  simp only [Points.innerPairing_pair, inner_self_coneAdd, P.norm_sum_zero, P.norm_neg_sq, P.inner_sum, P.neg_inner,
    P.mass_coneAdd, P.mass_neg, EuclideanCone.inner_zero_left, abs_le] at h4 ⊢
  have := B.error_nonneg (n - t)
  constructor <;> linarith [h4.1, h4.2, mul_le_mul_of_nonneg_left small this]

end Descent

variable {M : Model} {s : Finset ℕ} {X : ℝ} {w : ∀ p, M.Place p → ℝ≥0} {ev : ∀ p, M.Place p → Θ →+ B.Torus}

def Box.IsReadingBarycentre (Y : Box M.toPoints Θ) (s : Finset ℕ) (X : ℝ) (w : ∀ p, M.Place p → ℝ≥0)
    (ev : ∀ p, M.Place p → Θ →+ B.Torus) (t : ℕ) : Prop :=
  ∀ ⦃Ω : Type⦄ [Finite Ω] [Nonempty Ω] (ξ : Ω → Θ), (∀ p v, Fills t fun x => ev p v (ξ x)) →
    M.IsBarycentre s X (fun p v => w p v • M.reading t fun x => ev p v (ξ x)) (Y.pt ξ)

theorem Descent.integral_le_mul {f : ∀ p, M.Place p → ℝ} {c W : ℝ} (total : (M.integral s fun p v => w p v) ≤ W)
    (hc : 0 ≤ c) (h : ∀ p v, f p v ≤ w p v * c) : M.integral s f ≤ W * c :=
  ((M.integral_mono fun p _ => h p).trans_eq (M.integral_mul_const ..)).trans (by gcongr)

namespace Box.IsReadingBarycentre

variable [M.Descends] {Y Y' : Box M.toPoints Θ} {W η : ℝ} {Λ : ℝ≥0} {ξ : A → Θ} (h : Y.IsReadingBarycentre s X w ev t)
include h

theorem displaced (fills : ∀ p v, Fills t fun x => ev p v (ξ x)) (d : S → Θ) :
    M.IsBarycentre s X (fun p v => w p v • M.reading t fun x : A × S => ev p v (ξ x.1) + ev p v (d x.2))
      (Y.pt (displace ξ d)) := by
  simpa using h (displace ξ d) fun p v => by simpa using (fills p v).add_snd fun z => ev p v (d z)

variable (total : (M.integral s fun p v => w p v) ≤ W)
include total

theorem isOver (le : W ≤ Λ) (nonneg : 0 ≤ η) (fills : ∀ p v, Fills t fun x => ev p v (ξ x)) (d : S → Θ)
    (near : ∀ p v, dist ((M.reading t fun x : A × S => ev p v (ξ x.1) + ev p v (d x.2)) ∔ M.sum 0 (M.whole S))
      (M.sum (M.reading t fun x => ev p v (ξ x)) (M.whole S)) ≤ η) :
    Over Λ (W * η) (Y.pt (displace ξ d)) (Y.pt ξ) 0 := by
  have b := ((h ξ fills).coneAdd_smul (M.height_neg A) (M.height_whole A) (M.isOpposite A).symm
    (fun _ _ _ => (M.splits _).symm) w).sum_zero (Ω' := S)
  refine Over.mono (((h.displaced fills d).dist_le b).trans ?_) (Real.toNNReal_le_iff_le_coe.2 (total.trans le)) le_rfl
  refine (M.integral_mono fun p _ v => over_of_dist_le (near p v) (w p v)).trans ?_
  rw [M.integral_add, M.integral_mul_const, M.integral_mul_const]
  gcongr
  exacts [norm_nonneg _, Real.le_coe_toNNReal _]

theorem reads (le : t ≤ n) (le' : t ≤ N) (onto : ∀ p v a, B.ϖ ^ n • a = 0 → a ∈ ev p v '' K)
    (top : ∀ p v a, B.ϖ ^ N • a = 0 ↔ a ∈ range (ev p v)) (small : B.error (n - t) ≤ 1) (weight : W ≤ Λ)
    (norm : W * √(t * B.unit) ≤ Λ) : Y.Reads K Λ (W * B.error (n - t)) where
  norm_le {A _ _ ξ} inv := by
    have fills (p v) := (inv.fills (onto p v)).mono le
    refine (h ξ fills).norm_le_integral.trans ((integral_le_mul total (Real.sqrt_nonneg _) fun p v => ?_).trans norm)
    rw [EuclideanCone.norm_smul]
    gcongr
    exact Real.le_sqrt_of_sq_le (M.norm_reading_sq_le (fills p v))
  mass_le {A S _ _ _ _ ξ} inv d := by
    have fills (p v) := (inv.fills (onto p v)).mono le
    have near (p v) := abs_sub_le_iff.1
      (abs_mass_reading_further_digits_sub_le (P := M.toPoints) (inv.fills (onto p v)) le (fun z => ev p v (d z)) small)
    have nonneg := mul_nonneg (B.error_nonneg (n - t)) (add_nonneg (norm_nonneg (M.neg A)) zero_le_one)
    simp only [(h ξ fills).mass_eq, (h.displaced fills d).mass_eq, abs_sub_le_iff]
    simp only [← M.integral_sub, M.mass_smul, ← mul_sub, mul_assoc]
    exact ⟨integral_le_mul total nonneg fun p v => mul_le_mul_of_nonneg_left (near p v).1 (w p v).2,
      integral_le_mul total nonneg fun p v => mul_le_mul_of_nonneg_left (near p v).2 (w p v).2⟩
  isOver inv d := h.isOver total weight (B.error_nonneg _) (fun p v => (inv.fills (onto p v)).mono le) d fun p v =>
    M.dist_reading_add_coneAdd_le (inv.fills (onto p v)) le fun z => ev p v (d z)
  isOver_top inv d := by
    have fills (p v) := inv.fills (ev := ev p v) fun a ha => by simpa using (top p v a).1 ha
    simpa using h.isOver total weight le_rfl (fun p v => (fills p v).mono le') d fun p v => dist_le_zero.2
      (M.reading_add_coneAdd (fills p v) le' (k := fun z => ev p v (d z)) fun z => (top p v _).2 ⟨_, rfl⟩)

theorem shears [Finite Θ] (h' : Y'.IsReadingBarycentre s X w ev T) (fills : ∀ p v, Fills T (ev p v)) {g : ℕ} (le : t + k + g ≤ T)
    {θ : Θ → Θ} (hθ : ∀ p v x, ev p v (θ x) = B.ϖ ^ k • ev p v x) : Y.Shears Y' θ (W * B.error g) := by
  have fills' (p v) : Fills t (ev p v) := (fills p v).mono (by omega)
  let e : Equiv.Perm (Θ × Θ) :=
    ⟨fun x => (x.1 + θ x.2, x.2), fun x => (x.1 - θ x.2, x.2), fun x => by simp, fun x => by simp⟩
  have b := (h id fills').sum (h' id fills)
  have eq : (Y.pt fun x : Θ × Θ => x.1 - θ x.2) ∔ Y'.pt Prod.snd = M.relabel e (M.sum (Y.pt id) (Y'.pt id)) := by
    rw [← Box.prod_pt, Box.relabel_pt]; rfl
  rw [Box.Shears, eq]
  refine ((b.relabel e).dist_le b).trans (integral_le_mul total (B.error_nonneg g) fun p v => ?_)
  rw [← M.smul_sum, M.relabel_smul, dist_smul_smul]
  gcongr
  refine (M.dist_relabel_sum_reading_le (fills' p v) (fills p v) e (B.ϖ ^ k)
    (fun x => (map_add _ _ _).trans (by rw [hθ])) fun _ => rfl).trans (B.modulus_mono ?_)
  rw [div_eq_inv_mul B.radius]
  refine mul_le_mul_of_nonneg_right ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_) B.radius_pos.le
  have two := B.two_le_norm_radix i
  simp only [map_pow, B.emb_ϖ, Pi.div_apply, Pi.mul_apply, Pi.pow_apply, norm_div, norm_mul, norm_pow]
  rw [div_le_iff₀ (by positivity), le_inv_mul_iff₀ (by positivity)]
  calc _ ≤ ‖B.radix i‖ ^ g * (‖B.radix i‖ ^ k * ‖B.radix i‖ ^ t) := by gcongr
    _ ≤ _ := by rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ (by linarith) (by omega)

end Box.IsReadingBarycentre

end FontaineMazurTheory.Fine
