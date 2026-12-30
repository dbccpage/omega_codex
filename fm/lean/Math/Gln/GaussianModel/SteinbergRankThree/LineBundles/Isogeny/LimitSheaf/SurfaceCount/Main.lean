import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.SurfaceCount.PieceCodimension
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.SurfaceCount.ClassCoefficients
noncomputable section
namespace SteinbergRankThree.Isogeny.Limit
open Finset
open scoped UpperHalfPlane
variable {R H : Type} [Ring R] [Algebra ℂ R] [HasDim R] [AddCommGroup H] [Module R H] [Module ℂ H] [IsScalarTower ℂ R H] {τ : Bool → ℍ}
  {ι : Type} [Fintype ι]

namespace Planes.Surface
variable {P Q : Submodule ℚ ℂ} {N : Numbers ι} (X : Surface τ ι P Q) {S : Stage R H τ N Q} {i : Fin N.n} {B T μ : ℝ}

def twisted (g : Bool → Matrix ι ι ℝ) : Kind → ℝ := (fun κ => (X.twist.1 κ : ℝ)) + coefs X.q g

theorem total_eq (L κ) : X.total L κ = X.twisted (real L.M) κ := by simp [total, twisted, coefs_real]

theorem vol_total (L) : (vol (X.total L) : ℤ) = vol (X.twisted (real L.M)) := by simp [vol, total_eq]

structure Scale (B T : ℝ) : Prop extends Bound X.q B where
  one_le : 1 ≤ T
  eq : X.T = 5 * B * T

namespace Scale
variable {X} (h : X.Scale B T) {g : Bool → Matrix ι ι ℝ}
include h

theorem pos : 0 < T := one_pos.trans_le h.one_le

theorem abs_twisted (p : T ≤ μ) (l : ∀ f j k, |g f j k| ≤ μ) (κ) : |X.twisted g κ| ≤ 12 * B * μ := by
  have : |X.twist.1 κ| ≤ 2 * X.T := by have := X.card_Y; have := X.card_Z; cases κ <;> simp [twist, small] <;> grind
  rify at this
  grw [twisted, Pi.add_apply, abs_add_le, this, h.coefs (h.pos.le.trans p) l, h.eq]
  nlinarith [h.one]

theorem abs_vol (p : T ≤ size g) : |vol (X.twisted g)| ≤ 864 * B ^ 2 * tail T g := by
  have := h.abs_twisted p (abs_le_size g)
  convert abs_vol_sub (y := 0) this (fun κ => by simpa using (abs_nonneg _).trans (this κ)) (by simpa using this) using 1
  · simp [vol]
  · rw [tail_eq g h.pos p]; ring

theorem good {L : Bundle τ ι} (l : ∀ f j k, |real L.M f j k| ≤ 2 * T) : X.Good L := fun κ => by
  have := h.pos
  rify; grw [coefs_real, h.coefs (by positivity) l, h.eq]; nlinarith [h.one]

open Classical in
theorem summand (L : Bundle τ ι) :
    vol (X.twisted (real L.M)) ≤ (if X.Good L then ((vol (X.total L) : ℤ) : ℝ) else 0) + 6000 * B ^ 2 * tail T (real L.M) := by
  have := mul_nonneg (sq_nonneg B) (tail_nonneg (real L.M) h.pos)
  split_ifs with g
  · linarith [X.vol_total L]
  linarith [abs_le.1 (h.abs_vol (g := real L.M) (not_lt.1 fun l => g (h.good fun f j k => by linarith [abs_le_size (real L.M) f j k, h.pos])))]

theorem piece (W : S.Piece P i) {K : Submodule R (ℂ × ℂ → N.Idx → H)} [FinDim K] (t : ∀ Φ ∈ K, X.Twisted Φ) (u : K ≤ X.onAll (S.U i.succ)) {e : ℝ}
    (he : ∀ f κ, N.e i f (dir X.q κ) ≤ e) : excess K (X.onAll (S.U i.castSucc)) + (N.r i * #X.p.Y * #X.p.Z - W.count X.q.s X.q.t X.p) ≤
      N.r i * vol (X.twisted (N.g i)) + 6000 * B ^ 2 * (N.r i * tail T (N.g i) + T * (N.r i + e)) := by
  have r := N.r_nonneg i
  have e0 := (N.e_nonneg ..).trans (he true .row)
  have b := h.one
  have o := h.one_le
  have t0 := tail_nonneg (N.g i) h.pos
  have near : ∀ f j k, |(real W.slope.M - N.g i) f j k| ≤ 1 := W.near
  have big (f j k) : |real W.slope.M f j k| ≤ size (N.g i) + 1 := by
    linarith [abs_le_size (N.g i) f j k, (abs_sub_abs_le_abs_sub (real W.slope.M f j k) (N.g i f j k)).trans (near f j k)]
  have c : X.Covers i W.slope (B * (N.r i + e)) := ⟨by nlinarith, fun κ => by
    grw [entry_real, abs_sub_comm, entry_sub, h.entry zero_le_one near, he]; nlinarith⟩
  have : 0 ≤ B ^ 2 * (N.r i * tail T (N.g i)) ∧ 0 ≤ B ^ 2 * T * N.r i ∧ 0 ≤ B ^ 2 * T * e := by and_intros <;> positivity
  obtain l | l := le_total (size (N.g i)) T
  · have s (f j k) : |real W.slope.M f j k| ≤ 2 * T := by linarith [big f j k]
    have v := abs_vol_sub (h.abs_twisted (by linarith) s) (h.abs_twisted (g := N.g i) (by linarith) fun f j k => by linarith [abs_le_size (N.g i) f j k])
      fun κ => by simpa only [twisted, Pi.add_apply, add_sub_add_left_eq_sub, coefs_sub] using h.coefs zero_le_one near κ
    grw [c.sharp (h.good s) t u, vol_total, h.eq]
    linarith [mul_le_mul_of_nonneg_left (abs_le.1 v).2 r]
  · have s := size_nonneg (N.g i)
    grw [c.rough u (D := 12 * B * (2 * size (N.g i))) (by positivity) fun κ => (X.total_eq ..).trans_le
      (abs_le.1 (h.abs_twisted (by linarith) (fun f j k => by linarith [big f j k]) κ)).2, X.card_Y, X.card_Z, h.eq, ← (abs_le.1 (h.abs_vol l)).1]
    rw [tail_eq _ h.pos l] at this ⊢
    have : B ^ 2 * N.r i * (T * T) ≤ B ^ 2 * N.r i * (T * size (N.g i)) := by gcongr
    have : B ^ 2 * N.r i * (T * size (N.g i)) ≤ B ^ 2 * N.r i * (size (N.g i) * size (N.g i)) := by gcongr
    linarith [show 0 ≤ W.count X.q.s X.q.t X.p from realDim_nonneg _]

end Planes.Surface.Scale

variable (R H τ) in
open Planes Surface in
theorem exists_count (q : Pair ι) (a : q.s ≠ 0) (b : q.t ≠ 0) (h : q.f = q.f' → ∃ i j, q.s i * q.t j ≠ q.s j * q.t i) :
    ∃ (C : ℝ) (𝒮 : Finset (ι → ℤ)), ∀ {N P Q} {S : Stage R H τ N Q} (W : ∀ i, S.Piece P i) {T : ℕ} {p : Plane τ ι q.f q.f'},
      Room τ P Q → 0 < T → p.Fits P T →
        ∑ i, (N.r i * #p.Y * #p.Z - (W i).count q.s q.t p) ≤ N.after q.det - N.before q.det + C * N.error 𝒮 T := by
  obtain ⟨B, bound⟩ := exists_bound q
  refine ⟨6000 * B ^ 2, univ.image (dir q), fun {N P Q S} W T p room pos fits => ?_⟩
  obtain ⟨α, m, free⟩ := room.spare
  have : 1 ≤ B := mod_cast bound.one
  let X : Surface τ ι P Q := ⟨q, p, 5 * B * T, {fits with card := fits.card.trans (by nlinarith)}, room, fun {κ} =>
    κ.rec (fun _ => a) (fun _ => b) fun v e => by simpa [eq_neg_of_add_eq_zero_left e, mul_comm] using h (v rfl), α 0, m 0, by simpa using free.ne_zero 0⟩
  have s : X.Scale B T := ⟨bound, mod_cast pos, by simp [X]⟩
  obtain ⟨G, _, t, l, z, e⟩ := X.exists_global S
  have lower := sum_le_sum (s := univ) fun a _ => s.summand (S.L a)
  have upper := sum_le_sum (s := univ) fun i _ => s.piece (W i) (K := G ⊓ _) (fun Φ m => t Φ m.1) inf_le_right
    (e := ∑ f, ∑ s ∈ univ.image (dir q), N.e i f s) fun f κ => (single_le_sum (fun s _ => N.e_nonneg i f s) (mem_image_of_mem _ (mem_univ κ))).trans
      (single_le_sum (fun f _ => sum_nonneg fun s _ => N.e_nonneg i f s) (mem_univ f))
  have this (i : Fin N.n) : excess (G ⊓ X.onAll (S.U i.succ)) (X.onAll (S.U i.castSucc)) =
      realDim (G ⊓ X.onAll (S.U i.succ)) - realDim (G ⊓ X.onAll (S.U i.castSucc)) := by
    rw [excess_eq, inf_assoc, inf_of_le_right (onAll_mono i.castSucc_le_succ)]
  have tele := (Fin.sum_univ_succ fun i => realDim (G ⊓ X.onAll (S.U i))).symm.trans (Fin.sum_univ_castSucc _)
  rw [z, inf_of_le_left l, realDim_bot] at tele
  rw [sum_add_distrib, funext this, sum_sub_distrib] at upper
  simp only [sum_add_distrib, ← mul_sum, ← e, S.M_eq, N.sum_r] at lower upper
  have gain : ∑ i, N.r i * vol (X.twisted (N.g i)) - ∑ a, vol (X.twisted (real (N.M a))) = _ := sum_vol q N _
  change _ ≤ _ + _ * (∑ a, tail T (real (N.M a)) + ∑ i, N.r i * tail T (N.g i) + _)
  linarith!
