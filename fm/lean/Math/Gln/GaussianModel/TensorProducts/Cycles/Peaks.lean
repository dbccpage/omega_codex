import Gln.GaussianModel.TensorProducts.CutsAndConvexity.Points
import Gln.GaussianModel.TensorProducts.Cycles.ThetaSums.Defs

noncomputable section
namespace GaussianTensorProducts.Cycle
open Grand Grand.𝔸 Grand.Limit GaussianTensorProducts.Ages Real MeasureTheory

variable {n : ℕ} (c : Chain n) (x δ : ℝ) (ψ : Test (Fin n) ℝ)

def heavy : ℝ := ∑' u, if 0 < ageOf c x u ∧ δ < |cleared ψ (located c u)| then cleared ψ (located c u) else 0

def Entered (t : ℝ) : Prop := ∀ s < x, ∀ v ∈ c.group 1 s, δ < |ψ v| → real v ∈ points c t

variable {c x δ ψ} {t s w θ ε ε' ρ : ℝ}

theorem Entered.mono (h : Entered c x δ ψ t) (l : t ≤ s) : Entered c x δ ψ s := fun _ a _ b d => FormsAsCovers.Tube.points_mono c l (h _ a _ b d)

theorem located_div {N u} (o : Off c N) (a : 0 < ageOf c x u) : (N : ℚ)⁻¹ • located c u ∈ c.group 1 (x - ageOf c x u) := by
  rw [← o.smul_mem, smul_inv_smul₀ (mod_cast o.ne_zero)]; exact (located_mem_of_ageOf a).2

theorem exists_lt_abs_of_heavy_ne_zero (o : Off c ψ.level) (z : heavy c x δ ψ ≠ 0) : ∃ s < x, ∃ v ∈ c.group 1 s, δ < |ψ v| := by
  contrapose! z
  exact (tsum_congr fun u => ite_eq_right_iff.2 fun h => absurd (z _ (sub_lt_self _ h.1) _ (located_div o h.1)) h.2.not_ge).trans tsum_zero

theorem Entered.abs_sub_le (e : Entered c x δ ψ t) (o : Off c ψ.level) (k : Clean c w x) (pos : 0 < w) (l : t < x) (z : 0 ≤ δ) :
    |c.mass 1 t ψ - ψ 0 - heavy c x δ ψ| ≤ √(ψ.level ^ ((n + 2) * 2) * ψ.seminorm ((n + 2) * 2) * δ) * (2 * (2 / w + 1) ^ n) := by
  have one : (1 : ℝ) ≤ ψ.level := mod_cast Nat.pos_of_ne_zero o.ne_zero
  have back (u) : ψ.level • real ((ψ.level : ℚ)⁻¹ • located c u) = u := by
    rw [map_smul, ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (mod_cast o.ne_zero), real_located]
  obtain ⟨S, le⟩ := k.summable pos (sqrt_nonneg (ψ.level ^ ((n + 2) * 2) * ψ.seminorm ((n + 2) * 2) * δ))
    (f := fun u => if x - t ≤ ageOf c x u ∧ |cleared ψ (located c u)| ≤ δ then cleared ψ (located c u) else 0) (by grind) fun u _ => by
      split_ifs with h
      swap; · simp
      refine le_sqrt_of_sq_le ?_
      have a : 1 + ‖u‖ ≤ ψ.level * (1 + ‖real ((ψ.level : ℚ)⁻¹ • located c u)‖) := by
        rw [mul_one_add]; exact add_le_add one ((congrArg _ (back u)).ge.trans norm_nsmul_le)
      rw [mul_pow, ← pow_mul, sq, ← mul_assoc]
      refine mul_le_mul ?_ h.2 (abs_nonneg _) (mul_nonneg (by positivity) (ψ.seminorm_nonneg _))
      grw [a, mul_pow, mul_assoc]; gcongr; exact ψ.le_seminorm ..
  suffices heavy c x δ ψ = _ from this ▸ (congrArg _ (sub_sub_cancel (c.mass 1 t ψ - ψ 0) _)).trans_le le
  refine (tsum_congr fun u => ?_).trans ((o.hasSum (k t l).1 l).sub S.hasSum).tsum_eq
  have (a : 0 < ageOf c x u) (b : δ < |cleared ψ (located c u)|) : x - t ≤ ageOf c x u :=
    le_ageOf (ne_zero_of_ageOf a) (back u ▸ nsmul_mem (e _ (sub_lt_self _ a) _ (located_div o a) b) ψ.level)
  grind

theorem abs_before_sub_le (T : x ∈ c.times 1) (z : 0 ≤ t) (h : ∀ s, x - t ≤ s → s < x → |c.mass 1 s ψ - θ| ≤ ε) :
    |c.before 1 x ψ - θ * t - c.before 1 (x - t) ψ| ≤ ε * t := by
  have l := sub_le_self x z
  have i := c.integrableOn_Iic 1 T ψ
  have a := intervalIntegral.integral_Iic_sub_Iic (i.mono_set (Set.Iic_subset_Iic.2 l)) i
  have b := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := x - t) (b := x) (f := fun s => c.mass 1 s ψ - θ) (C := ε) <|
    (volume.ae_ne x).mono fun s ne m => have m := Set.uIoc_of_le l ▸ m; h s m.1.le (m.2.lt_of_ne ne)
  rw [intervalIntegral.integral_sub (c.intervalIntegrable_mass 1 T l ψ) intervalIntegrable_const, intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul] at a b
  rw [abs_of_nonneg z, norm_eq_abs] at b
  convert b using 2; unfold Chain.before; linarith

variable {j : Fin n} {u v : Fin n → 𝔸} {H : AddSubgroup (Fin n → 𝔸)}

theorem exists_reduce (z : 0 ≤ ε) {d} (l : d ≤ n) (h : ∀ l : Fin n, l < d → ∃ u ∈ H, Window.IsNear ε l u) {v : Fin n → ℝ} (le : ∀ k : Fin n, k < d → |v k| ≤ ρ) :
    ∃ w ∈ H, ∀ k : Fin n, 0 ≤ ρ → if k < d then |v k - real w k| ≤ 1 / 2 + 7 ^ d * (ρ * ε) else |real w k| ≤ 7 ^ d * (ρ * ε) := by
  induction d generalizing v ρ with
  | zero => exact ⟨0, zero_mem _, fun k p => by simpa using mul_nonneg p z⟩
  | succ d ih =>
    let j : Fin n := ⟨d, l⟩
    obtain ⟨u, m, near⟩ := h j d.lt_succ_self
    have half := abs_sub_round (v j)
    have two : |(round (v j) : ℝ)| ≤ 2 * ρ := by
      have a := round_le (v j) 0; have := le j d.lt_succ_self; simp only [Int.cast_zero, sub_zero] at a; grind
    generalize round (v j) = a at half two
    have mul {b e : ℝ} (h : |b| ≤ e) : |a * b| ≤ 2 * ρ * e := abs_mul (a : ℝ) b ▸ mul_le_mul two h (abs_nonneg _) ((abs_nonneg _).trans two)
    obtain ⟨w, m', b⟩ := ih (ρ := 5 * ρ) (v := fun k => v k - a * real u k) (by omega) (fun l k => h l (by omega)) fun k l =>
      (abs_sub _ _).trans (by linarith [le k (by omega), mul (near.low k l)])
    refine ⟨a • u + w, add_mem (zsmul_mem m _) m', fun k p => ?_⟩
    rw [show real (a • u + w) k = a * real u k + real w k by simp, pow_succ]
    have b := b k (by positivity)
    have := le_mul_of_one_le_left (mul_nonneg p z) (one_le_pow₀ (n := d) (by simp : (1 : ℝ) ≤ 7))
    obtain lt | e | gt := lt_trichotomy k.1 d
    · simp only [lt, Nat.lt_add_right 1 lt, ↓reduceIte, ← sub_sub] at b ⊢; linarith [mul_nonneg p z]
    · obtain rfl : k = j := Fin.ext e
      have x := mul (near.high j le_rfl)
      simp only [e, lt_irrefl, Nat.lt_add_one, ↓reduceIte, abs_le] at b x half ⊢; constructor <;> linarith
    have x := mul (near.high k gt.le)
    simp only [gt.not_gt, show ¬k.1 < d + 1 by omega, show k ≠ j from Fin.ne_of_gt gt, ↓reduceIte, abs_le] at b x ⊢; constructor <;> linarith

theorem IsPeak.exists_near (p : IsPeak ρ ε' j v) (m : v ∈ H) (z : 0 ≤ ε) (h : ∀ l < j, ∃ u ∈ H, Window.IsNear ε l u) (small : 7 ^ n * (ρ * ε) ≤ ε')
    (half : ε' ≤ 1 / 2) : ∃ u ∈ H, Window.IsNear (2 * ε') j u ∧ ∀ k < j, |real u k| ≤ 1 := by
  have pos := (norm_nonneg _).trans p.le
  let K : AddSubgroup (Fin n → 𝔸) := (lattice (Fin n) 1 ⊓ .pi {k | j ≤ k} fun _ => multiples 2).comap finite.toAddMonoidHom
  obtain ⟨w, ⟨m', int, res⟩, b⟩ := exists_reduce (H := H ⊓ K) z j.2.le (fun l lt => (h l lt).imp fun u ⟨a, b⟩ => ⟨⟨a, b.int, fun k (le : j ≤ k) => by
    simpa [Fin.ne_of_gt (lt.trans_le le)] using b.residue k (lt.le.trans le)⟩, b⟩) (v := real v) fun k _ => (PiLp.norm_apply_le (real v) k).trans p.le
  have : 7 ^ j.1 * (ρ * ε) ≤ ε' := le_trans (by gcongr; exacts [by simp, j.2.le]) small
  refine ⟨v - w, sub_mem m m', ?_⟩
  have low (k) (l : k < j) : |real (v - w) k| ≤ 1 := by
    have b := b k pos; simp only [Fin.val_fin_lt, l, ↓reduceIte] at b; exact b.trans (by linarith)
  refine ⟨⟨map_sub finite v w ▸ sub_mem p.int int, fun k l => (low k l).trans one_le_two, fun k l => ?_, fun k l => ?_⟩, low⟩
  · have a := p.high k l; have b := b k pos
    simp only [Fin.val_fin_lt, not_lt.2 l, ↓reduceIte, map_sub, PiLp.sub_apply, abs_le] at a b ⊢; constructor <;> linarith
  simpa [sub_right_comm] using sub_mem (p.residue k l) (res k l)

theorem isNear_mono (h : Window.IsNear ε j u) (l : ε ≤ ε') : Window.IsNear ε' j u := ⟨h.1, h.2, fun k a => (h.3 k a).trans l, h.4⟩

theorem abs_sub_of_close {N} (k : Close N ε u v) (l) : |real u l - real v l| ≤ ε := (PiLp.norm_apply_le (real u - real v) l).trans k.le

theorem int_of_close {N} (k : Close N ε u v) (i : finite v ∈ lattice (Fin n) 1) : finite u ∈ lattice (Fin n) 1 := by
  simpa using add_mem (lattice_le_one k.mem) i

theorem isNear_of_close (h : Window.IsNear ε j v) (low : ∀ k < j, |real v k| ≤ 1) (k : Close 2 ε' u v) (l : ε' ≤ 1 / 2) :
    Window.IsNear (ε + ε') j u ∧ ∀ k < j, |real u k| ≤ 3 / 2 := by
  have a := abs_sub_of_close k
  have b (k) (lt : k < j) : |real u k| ≤ 3 / 2 := by linarith [a k, low k lt, abs_sub_abs_le_abs_sub (real u k) (real v k)]
  refine ⟨⟨int_of_close k h.int, fun k l => (b k l).trans (by norm_num), fun k l => ?_, fun i l => ?_⟩, b⟩
  · exact (_root_.abs_sub_le _ (real v k) _).trans (by linarith [a k, h.high k l])
  simpa using add_mem (mem_lattice.1 k.mem i) (h.residue i l)

theorem norm_le_of_abs {v : Euc (Fin n)} (h : ∀ k, |v k| ≤ ε) : ‖v‖ ≤ n * ε := by
  rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
  exact (norm_sum_le_of_le _ fun k _ => by simpa [norm_smul] using h k).trans (by simp : ∑ _ : Fin n, ε ≤ _)

theorem isNear_bounds (h : Window.IsNear ε j u) (l : ε ≤ 1 / 2) : real u ≠ 0 ∧ ‖real u‖ ≤ n * 2 := by
  refine ⟨fun e => ?_, norm_le_of_abs fun k => (lt_or_ge k j).elim (h.low k) fun a => by have := h.high k a; grind⟩
  have := (h.high j le_rfl).trans l
  rw [e] at this; norm_num at this

end GaussianTensorProducts.Cycle
