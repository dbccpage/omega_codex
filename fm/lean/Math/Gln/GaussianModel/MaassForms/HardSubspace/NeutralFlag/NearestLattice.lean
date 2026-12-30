import Gln.GaussianModel.Foundations.Cube.Centre.LocalLength

noncomputable section
namespace Maass.HardSubspace₂.View
open Filter Topology Set GaussianFoundations.Cube.Space intervalIntegral
variable {α : Type*} [Lattice α] [Building α] {Y M N H H' : α} {B C : ℝ}

def energy (C : ℝ) (Y M : α) : ℝ := (∫ a in -C..C, ex (tw a Y) M) + C * vl M

theorem integrable_ex {a b : ℝ} : IntervalIntegrable (fun a => ex (tw a Y) M) MeasureTheory.volume a b :=
  Continuous.intervalIntegrable (by fun_prop) ..

theorem energy_submod (h : 0 ≤ C) (Y M N : α) : energy C Y (M ⊔ N) + energy C Y (M ⊓ N) ≤ energy C Y M + energy C Y N := by
  have := integral_mono (f := fun a => ex (tw a Y) (M ⊔ N) + ex (tw a Y) (M ⊓ N)) (g := fun a => ex (tw a Y) M + ex (tw a Y) N)
    (neg_le_self h) (integrable_ex.add integrable_ex) (integrable_ex.add integrable_ex) fun a => by
      simp only [ex_eq]
      linarith [volume_modular (tw a Y ⊓ M) (tw a Y ⊓ N), volume_mono₂ (le_inf_sup : _ ≤ tw a Y ⊓ (M ⊔ N)), congrArg vl (inf_inf_distrib_left (tw a Y) M N)]
  simp only [integral_add integrable_ex integrable_ex] at this
  unfold energy; linear_combination this + C * volume_modular M N

theorem energy_sup_inf_le (h : 0 ≤ C) (l : H' ≤ Y) (u : Y ≤ H) (M : α) : energy C Y ((M ⊔ H') ⊓ H) ≤ energy C Y M := by
  have h1 := integral_mono_on (f := fun a => ex (tw a Y) ((M ⊔ H') ⊓ H)) (g := fun a => ex (tw a Y) M) h integrable_ex integrable_ex fun a m => by
    have := tw_le Y m.1
    simp only [ex_eq]; exact sub_le_sub_left (volume_mono₂ (by order)) _
  have h2 := integral_mono_on (f := fun a => ex (tw a Y) ((M ⊔ H') ⊓ H) + vl ((M ⊔ H') ⊓ H)) (g := fun a => ex (tw a Y) M + vl M) (neg_nonpos.2 h)
    (integrable_ex.add intervalIntegrable_const) (integrable_ex.add intervalIntegrable_const) fun a m => by
      have := le_tw Y m.2
      simp only [ex, sub_add_cancel]; exact volume_mono₂ (by order)
  simp only [integral_add integrable_ex intervalIntegrable_const, integral_const, smul_eq_mul] at h2
  simp only [energy, ← integral_add_adjacent_intervals (a := -C) (b := 0) (c := C) integrable_ex integrable_ex]; linarith

theorem energy_tw (l : tw B Y ≤ M) (u : tw B M ≤ Y) {c : ℝ} (h : |c| ≤ B) :
    energy (2 * B) Y (tw c M) = energy (2 * B) Y M + c * (vl Y - vl M) + c ^ 2 / 2 := by
  rw [abs_le] at h
  have h1 : ∫ a in 2 * B..-c + 2 * B, ex (tw a Y) M = ∫ _ in 2 * B..-c + 2 * B, 0 :=
    integral_congr fun a m => ex_of_le ((tw_anti Y (by grind [mem_uIcc])).trans l)
  have h2 : ∫ a in -c + -(2 * B)..-(2 * B), ex (tw a Y) M = ∫ a in -c + -(2 * B)..-(2 * B), (vl Y - vl M - a) := integral_congr fun a m => by
    have : M ≤ tw a Y := by simpa using tw_mono (by grind [mem_uIcc] : a ≤ -B) u
    simp [ex, this]; ring
  simp only [energy, ex_tw_right, tw_tw, volume_twist₂]
  rw [integral_comp_add_left fun a => ex (tw a Y) M, ← integral_add_adjacent_intervals (b := 2 * B) integrable_ex integrable_ex,
    ← integral_add_adjacent_intervals (b := -(2 * B)) integrable_ex integrable_ex, h1, h2, integral_sub (by simp) (by simp)]
  simp; ring

theorem exists_nearest {S : α → Prop} (sup : ∀ {M N}, S M → S N → S (M ⊔ N)) (inf : ∀ {M N}, S M → S N → S (M ⊓ N))
    (shift : ∀ {M} c, S M → S (tw c M)) (hH : S H) (hB : 1 ≤ B) (l : tw B H ≤ Y) (u : Y ≤ H) :
    ∃ M : Lim α, ∀ n, S (M.1 n) ∧ tw B Y ≤ M.1 n ∧ tw B (M.1 n) ≤ Y ∧ |vl Y - vl (M.1 n)| ≤ eps n ∧
      ∀ k N, S N → tw (eps k) (M.1 n) ≤ N → ∫ a in -(2 * B)..2 * B, ex (tw a Y ⊓ N) (tw (eps k) (M.1 n)) ≤
        2 * B * ex N (tw (eps k) (M.1 n)) + (2 * eps n + eps k ^ 2) := by
  have hC : 0 ≤ 2 * B := by positivity
  let E := energy (2 * B) Y
  let good M := S M ∧ tw B H ≤ M ∧ M ≤ H
  have clip {M} (h : S M) : good ((M ⊔ tw B H) ⊓ H) := ⟨inf (sup h (shift B hH)) hH, by order, by order⟩
  have near {M} (h : good M) : tw B Y ≤ M ∧ tw B M ≤ Y := ⟨(tw_mono le_rfl u).trans h.2.1, (tw_mono le_rfl h.2.2).trans l⟩
  obtain ⟨m, hm⟩ := Real.exists_isGLB (s := E '' {M | good M}) ⟨_, _, clip hH, rfl⟩ ⟨2 * B * vl (tw B H), forall_mem_image.2 fun M h =>
    le_add_of_nonneg_of_le (integral_nonneg (neg_le_self hC) fun _ _ => ex_nonneg ..) (mul_le_mul_of_nonneg_left (volume_mono₂ h.2.1) hC)⟩
  have low {M} (h : S M) : m ≤ E M := (hm.1 ⟨_, clip h, rfl⟩).trans (energy_sup_inf_le hC l u M)
  have vol {M} (h : good M) {η} (p : 0 < η) (e : E M ≤ m + η ^ 2 / 2) : |vl Y - vl M| ≤ η := by
    have a := volume_mono₂ (near h).1; have b := volume_mono₂ (near h).2
    rw [volume_twist₂] at a b
    have := (low (shift (vl M - vl Y) h.1)).trans_eq (energy_tw (near h).1 (near h).2 (abs_le.2 ⟨by linarith, by linarith⟩))
    exact abs_le_of_sq_le_sq (by linarith) p.le
  have (n : ℕ) : ∃ M, good M ∧ E M ≤ m + eps n ^ 2 / 2 := by
    obtain ⟨_, ⟨M, h, rfl⟩, -, e⟩ := hm.exists_between_self_add (half_pos (pow_pos (eps_pos n) 2))
    exact ⟨M, h, e.le⟩
  choose M g e using this
  have t : Tendsto eps 𝒩 (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.mono_left 𝒩_le
  have v : Vanishes fun n k => eps n + eps k := .add (t.comp (tendsto_fst.mono_left curry_le_prod)) (t.comp (tendsto_snd.mono_left curry_le_prod))
  refine ⟨⟨M, IsCau.mk ((v.add v).of_le (fun _ _ => gap_nonneg _ _) fun n k => ?_)⟩,
    fun n => ⟨(g n).1, (near (g n)).1, (near (g n)).2, vol (g n) (eps_pos n) (e n), fun k N s le => ?_⟩⟩
  · obtain ⟨⟨a, _, _⟩, b, _, _⟩ := And.intro (g n) (g k)
    have := energy_submod hC Y (M n) (M k); have := low (sup a b); have := low (inf a b); have := mul_pos (eps_pos n) (eps_pos k)
    have h1 := vol ⟨sup a b, by order, by order⟩ (add_pos (eps_pos n) (eps_pos k)) (by linarith [e n, e k])
    have h2 := vol ⟨inf a b, by order, by order⟩ (add_pos (eps_pos n) (eps_pos k)) (by linarith [e n, e k])
    rw [abs_le] at h1 h2; rw [gap, ex_eq, ex, sup_comm]; linarith
  dsimp only at le ⊢
  have one n : eps n ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
  have h1 := energy_tw (near (g n)).1 (near (g n)).2 ((abs_of_pos (eps_pos k)).trans_le ((one k).trans hB))
  have h2 := low s; have h3 := e n
  have h4 := (mul_le_mul_of_nonneg_left (abs_le.1 (vol (g n) (eps_pos n) (e n))).2 (eps_pos k).le).trans (mul_le_of_le_one_left (eps_pos n).le (one k))
  have d Z : ex (Z ⊓ N) (tw (eps k) (M n)) = ex Z (tw (eps k) (M n)) - ex Z N := by simp [ex_eq, inf_assoc, le]
  simp only [d, integral_sub integrable_ex integrable_ex]
  rw [ex, sup_eq_left.2 le]; simp only [E, energy] at h1 h2 h3
  nlinarith [one n, eps_pos n, sq_nonneg (eps k)]

end Maass.HardSubspace₂.View
