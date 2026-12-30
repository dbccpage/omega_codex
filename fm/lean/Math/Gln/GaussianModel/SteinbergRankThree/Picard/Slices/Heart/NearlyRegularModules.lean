import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Twists
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Complexes.Defs

noncomputable section

namespace SteinbergRankThree.Picard.Slices
open Finset Triangles

variable {ι C : Type} [Fintype ι] [DecidableEq ι] [Triangles C] [AddAction (ι → ℤ) C] {𝓛 : Lines C ι} {σ : Angles C} {a b v D : ι → ℕ} {ε : ℝ} {N : C}

theorem multiaffineInterpolant_split (k : ι) (f : Finset ι → ℂ) (z) : multiaffineInterpolant f z =
    ∑ c ∈ (univ.erase k).powerset, (∏ j ∈ univ.erase k, if j ∈ c then z j else 1 - z j) * ((1 - z k) * f c + z k * f (insert k c)) := by
  rw [multiaffineInterpolant, show (univ : Finset (Finset ι)) = (insert k (univ.erase k)).powerset by simp, sum_powerset_insert (by simp), ← sum_add_distrib]
  refine sum_congr rfl fun c m => ?_
  have n : k ∉ c := fun h => by simpa using mem_powerset.1 m h
  simp only [← mul_prod_erase _ _ (mem_univ k)]
  rw [prod_congr rfl (g := fun j => if j ∈ c then z j else 1 - z j) (f := fun j => if j ∈ insert k c then z j else 1 - z j) (by simp +contextual)]
  simp only [n, mem_insert_self, ite_true, ite_false]; ring

namespace Lines

theorem affine (𝓛 : Lines C ι) (σ : Angles C) (k : ι) (E) : σ.Z (-step k +ᵥ E) = 2 * σ.Z E - σ.Z (step k +ᵥ E) := by
  obtain ⟨D, s, t⟩ := 𝓛.euler k E
  linear_combination σ.Z_add s - σ.Z_add t

theorem IsWide.Z_vadd (w : 𝓛.IsWide (v ·) σ) (a : ι → ℕ) (E) : σ.Z ((fun k => (a k : ℤ)) +ᵥ E) =
    multiaffineInterpolant (fun c => 𝓛.base.Z ((corner c : ι → ℤ) +ᵥ E)) fun k => a k + v k * Complex.I := by
  induction a using step_induction generalizing E with
  | zero => simpa [← Pi.zero_def] using w.Z_eq E
  | step a k ih =>
    rw [show (fun j => ((a + Pi.single k 1 : ι → ℕ) j : ℤ)) = (fun j => (a j : ℤ)) + step k by ext; simp [Pi.single_apply], add_vadd, ih,
      multiaffineInterpolant_split k, multiaffineInterpolant_split k]
    refine sum_congr rfl fun c m => congrArg₂ _ (prod_congr rfl (by simp +contextual)) ?_
    have n : k ∉ c := fun h => by simpa using mem_powerset.1 m h
    have e := 𝓛.affine 𝓛.base k (step k +ᵥ (corner c : ι → ℤ) +ᵥ E)
    rw [show (corner (insert k c) : ι → ℤ) = step k + corner c by ext; simp [corner, Pi.single_apply]; grind]
    simp [add_vadd, vadd_comm (corner c : ι → ℤ)] at e ⊢
    rw [e]; ring

theorem mass_le (h : ∀ c, 𝓛.base.mass ((corner c : ι → ℤ) +ᵥ N) ≤ ε) (n : ℕ) (z : ι → ℤ) (l : ∑ k, (2 * z k - 1).natAbs < n) :
    𝓛.base.mass (z +ᵥ N) ≤ 3 ^ n * ε := by
  induction n generalizing z with
  | zero => cases l
  | succ n ih =>
    by_cases! c : ∀ k, z k = 0 ∨ z k = 1
    · rw [show z = corner {k | z k = 1} by ext k; simp [corner]; grind]
      exact (h _).trans (le_mul_of_one_le_left ((𝓛.base.mass_nonneg _).trans (h ∅)) (one_le_pow₀ (by simp)))
    obtain ⟨k, c⟩ := c
    have next (i : ℤ) (x : (2 * (i + z k) - 1).natAbs < (2 * z k - 1).natAbs := by omega) := ih (Pi.single k i + z) <|
      (sum_lt_sum (fun j _ => by simp [Pi.single_apply]; grind) ⟨k, by simpa⟩).trans_le (Nat.le_of_lt_succ l)
    have euler (i : ℤ) := 𝓛.euler k ((Pi.single k i + z) +ᵥ N)
    simp only [← add_vadd, ← add_assoc, ← Pi.single_neg, ← Pi.single_add] at euler
    rw [pow_succ]
    obtain p | p := lt_or_gt_of_ne c.1
    · obtain ⟨D, s, t⟩ := euler 1
      have := 𝓛.base.mass_le t.prev; simp [𝓛.base.mass_unshift] at this
      linarith [𝓛.base.mass_le s, next 1, next 2]
    · obtain ⟨D, s, t⟩ := euler (-1)
      have := 𝓛.base.mass_le t.next; simp [𝓛.base.mass_shift] at this
      linarith [𝓛.base.mass_le s, next (-1), next (-2)]

def growth (b v : ι → ℕ) : ℕ := (∏ k, (1 + v k + 1)) * (2 ^ Fintype.card ι * 3 ^ (∑ k, (2 * b k + 3) + 1))

theorem IsWide.mass_le (w : 𝓛.IsWide (v ·) σ) (h : ∀ c, 𝓛.base.mass ((corner c : ι → ℤ) +ᵥ N) ≤ ε) (z : ι → ℤ) (l : ∀ k, |z k| ≤ b k) :
    σ.mass (z +ᵥ N) ≤ growth b v * ε := by
  obtain ⟨θ, e⟩ := (σ.below_atBot (z +ᵥ N)).exists
  have x := σ.above_add_below (θ - Real.pi) (z +ᵥ N)
  have y := w.above_le (b := 1) le_rfl (θ - Real.pi - ∑ k, (v k : ℝ)) ((z - 1) +ᵥ N)
  simp only [← add_vadd, add_sub_cancel, Pi.one_apply, Int.cast_one, div_one, sub_add_cancel] at x y
  grw [sum_le_card_nsmul (ι := Finset ι) _ _ (2 * (3 ^ (∑ k, (2 * b k + 3) + 1) * ε)) fun c _ => by
    grw [Angles.above_le_mass, Lines.mass_le h _ _ (Nat.lt_succ_of_le (sum_le_sum (g := fun k => 2 * b k + 3) fun k _ => by
      have := l k; simp [corner]; grind))]] at y
  simp [growth] at y ⊢; linarith

variable {Y : (ι → ℕ) → C} {r : (ι → ℕ) → ℝ} (h : 𝓛.IsModule (3 • b) Y r ε) (w : 𝓛.IsWide (v ·) σ) (f : Fits b v D)
include h w f

theorem IsModule.tail_le (l : ∀ k, b k ≤ 2 * a k ∧ a k < 2 * b k) : σ.tail (1 / 300) ((fun k => (a k : ℤ)) +ᵥ Y 0) ≤ 2 * (growth b v * ε) := by
  have u : b + a + 1 ≤ 3 • b := fun k => by have := l k; simp; omega
  obtain ⟨N, t, n⟩ := h.twist u
  have x := w.above_le (b := (a ·)) (fun k => by have := l k; simp; omega) 0 (Y 0)
  have y := w.below_le (b := (b ·)) (fun k => by have := l k; simp; omega) 0 (Y (b + a))
  have z := σ.below_le (𝓛.tri (-fun k => (b k : ℤ)) t).prev (-(1 / 300))
  rw [← add_vadd, show (-fun k => (b k : ℤ)) + (fun k => ((b + a) k : ℤ)) = fun k => (a k : ℤ) by ext; simp, σ.below_unshift] at z
  simp only [h.above, h.below u, sum_const_zero, mul_zero, Int.cast_natCast] at x y
  have s : ∑ k, (v k / a k : ℝ) ≤ 2 * ∑ k, (v k / b k : ℝ) := by
    rw [mul_sum]; refine sum_le_sum fun k _ => ?_
    have := l k
    rw [← mul_div_assoc, div_le_div_iff₀ (by norm_cast; omega) (by norm_cast; omega)]; norm_cast; nlinarith
  replace x := (σ.above_anti _ (b := 1 / 300) (by linarith [f.narrow])).trans x
  replace y := (σ.below_mono _ (a := -(1 / 300)) (by linarith [f.narrow])).trans y
  grw [σ.below_le_mass _ (_ +ᵥ N), w.mass_le (b := b) n _ (by simp)] at z
  unfold Angles.tail; linarith

theorem IsModule.near (l : ∀ k, b k + 2 ≤ 2 * a k ∧ a k + 2 ≤ 2 * b k) (s : ι → ℤ) (o : ∀ k, |s k| ≤ 1) :
    σ.tail (1 / 300) (s +ᵥ Y a) ≤ 6 * (growth b v * ε) ∧ ‖σ.Z (s +ᵥ Y a) - σ.Z ((s + fun k => (a k : ℤ)) +ᵥ Y 0)‖ ≤ growth b v * ε := by
  obtain ⟨N, t, n⟩ := h.twist (a := a) fun k => by have := l k; simp; omega
  replace t := 𝓛.tri s t; rw [← add_vadd] at t
  replace n := w.mass_le (b := b) n s fun k => by grind
  refine ⟨?_, by simpa [σ.Z_add t] using (σ.norm_Z_le_mass _).trans n⟩
  have x := h.tail_le w f (a := fun k => (s k + a k).toNat) fun k => by have := l k; have := o k; grind
  rw [show (fun k => ((s k + a k).toNat : ℤ)) = s + fun k => (a k : ℤ) by ext k; have := l k; have := o k; simp; grind] at x
  unfold Angles.tail at x ⊢
  grw [σ.above_le t, σ.below_le t, σ.above_le_mass _ (s +ᵥ N), σ.below_le_mass _ (s +ᵥ N)]; linarith

end Lines

end SteinbergRankThree.Picard.Slices
