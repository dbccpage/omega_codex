import Gln.GaussianModel.LanglandsGroup.HardSubspaces.Shuffle
import Gln.GaussianModel.LanglandsGroup.HardSubspaces.Width

namespace LanglandsGroupTheory.Hard
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset Equiv MeasureTheory
open Maass.HardSubspace₂.Permutations (proj into el elements_sup le_iff_elements_le proj_eq_iff)

variable {L : Lin} [Tensor L] {R n T : ℕ} {Q : Partition L (Perm (Fin R))} {y : Fin R → Fin n → Bool} {k : SubField L} {C ε : ℝ} {w : L.Sub Unit → ℝ}

@[simp] theorem meanWidth_top : meanWidth Q y ⊤ = 0 := by simp [meanWidth, wd, cutWidth, rk_summands_compl]
@[simp] theorem meanWidth_bot : meanWidth Q y ⊥ = 0 := by simp [meanWidth, wd, cutWidth, rk_bot]

@[simp] theorem shuffled_top : shuffled Q ⊤ = 0 := by
  rw [shuffled_eq, shuffledLeakRankExcess, shuffleExcessLeak_eq, excess_eq_zero₂.2 fun _ => by simp]; simp

@[simp] theorem shuffled_bot : shuffled Q ⊥ = 0 := by
  rw [shuffled_eq, shuffledLeakRankExcess, shuffleExcessLeak_eq, show (⊥ : L.Sub Unit).pow (Fin R → Bool) = ⊥ by ext; simp [funext_iff]]; simp

theorem projection_le_iff {A} {X Y : L.Sub Unit} : projection Q A X ≤ Y ↔ proj Q A ∈ into X Y := by
  refine le_iff_elements_le.trans ⟨fun h v m => ?_, fun h v m => ?_⟩
  · obtain ⟨a, b⟩ := (proj_eq_iff Q (A := A) (v := v)).1 rfl
    exact h ⟨show _ ∈ el (_ ⊔ _) from elements_sup ▸ AddSubgroup.mem_sup.2 ⟨v, m, _, neg_mem b, by simp⟩, a⟩
  · obtain ⟨x, a, z, b, rfl⟩ := AddSubgroup.mem_sup.1 (elements_sup ▸ show v ∈ el (X ⊔ _) from m.1)
    exact (proj_eq_iff Q (v := x)).2 ⟨m.2, by rw [sub_add_cancel_left]; exact neg_mem b⟩ ▸ h x a

theorem HardFlag.integrable (H : HardFlag k C n ε) (top : w ⊤ = 0) (bot : w ⊥ = 0) :
    (Integrable fun τ => w (H.F τ)) ∧ ∀ τ ∉ Set.Ioc 0 1, w (H.F τ) = 0 := by
  let f := SimpleFunc.map w ⟨H.F, fun _ => (Set.ordConnected_singleton.preimage_anti H.antitone).measurableSet, H.finite⟩
  have z τ (h : τ ∉ Set.Ioc 0 1) : w (H.F τ) = 0 := by
    rcases not_and_or.1 h with h | h; exacts [H.eq_top (not_lt.1 h) ▸ top, H.eq_bot (not_le.1 h) ▸ bot]
  exact ⟨IntegrableOn.integrable_of_forall_notMem_eq_zero f.integrable_of_isFiniteMeasure z, z⟩

theorem exists_offset {g : ℝ → ℝ} {ℓ b : ℝ} (i : Integrable g) (p : 0 < ℓ) (z : ∀ τ ∉ Set.Ioc 0 (T * ℓ), g τ = 0) (l : ℓ * b < ∫ τ, g τ) :
    ∃ s, b < ∑ t ∈ range T, g (s + t * ℓ) := by
  contrapose! l
  have j t (_ : t ∈ range T) := i.comp_add_right (t * ℓ)
  have := intervalIntegral.integral_mono p.le (integrable_finsetSum _ j).intervalIntegrable intervalIntegrable_const l
  have e := intervalIntegral.sum_integral_adjacent_intervals (a := fun t => t * ℓ) (n := T) fun _ _ => i.intervalIntegrable
  rw [Nat.cast_zero, zero_mul, intervalIntegral.integral_of_le (by positivity), setIntegral_eq_integral_of_forall_compl_eq_zero z] at e
  rw [intervalIntegral.integral_finsetSum fun t m => (j t m).intervalIntegrable] at this
  simpa [← e, add_mul, add_comm ℓ] using this

theorem nonempty_flag {F : ℕ → L.Sub Unit} (T0 : 0 < T) (anti : ∀ t, F (t + 1) ≤ F t) (low : ∀ i j t, proj Q {π | π i = j} ∈ into (F (t + 1)) (F t))
    (hT : 1 ≤ C / √R * T) (wide : T * (1 / C) ≤ ∑ t ∈ range T, meanWidth Q y (F t)) (still : ∑ t ∈ range T, shuffled Q (F t) ≤ T * ε) :
    Nonempty (HardFlag (⊤ : SubField L) C n ε) := by
  let N : ℕ → L.Sub Unit | 0 => ⊤ | t + 1 => if t < T then F t else ⊥
  have a : Antitone N := antitone_nat_of_succ_le <| by rintro (_ | t) <;> simp only [N] <;> split_ifs <;> first | omega | simp [anti]
  have b : ∀ {m}, T < m → N m = ⊥ | t + 1, l => by simp [N, Nat.lt_succ_iff.1 l |>.not_gt]
  have p : (0 : ℝ) < T := mod_cast T0
  have e {w : L.Sub Unit → ℝ} (top : w ⊤ = 0) (bot : w ⊥ = 0) : ∫ τ : ℝ, w (N ⌈τ * T⌉₊) = (∑ t ∈ range T, w (F t)) / T := by
    have (x : ℝ) : w (N ⌈x⌉₊) = ∑ t ∈ range T, ((Nat.ceil : ℝ → ℕ) ⁻¹' {t + 1}).indicator (fun _ => w (F t)) x := by
      simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff]; cases ⌈x⌉₊ <;> simp [N, top, bot, apply_ite w]
    simp only [Nat.preimage_ceil_of_ne_zero (Nat.succ_ne_zero _)] at this
    rw [Measure.integral_comp_mul_right fun x : ℝ => w (N ⌈x⌉₊), funext this,
      integral_finsetSum _ fun t _ => (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc]
    simp [inv_mul_eq_div]
  refine ⟨⟨R, y, Q, fun _ => trivial, fun τ => N ⌈τ * T⌉₊, fun _ => trivial, fun _ _ l => a (by gcongr),
    ((Set.finite_le_nat (T + 1)).image N).subset (Set.range_subset_iff.2 fun τ => ?_), fun l => ?_, fun l => b (Nat.lt_ceil.2 (by nlinarith)), fun i j τ => ?_,
    by rwa [e meanWidth_top meanWidth_bot, le_div_iff₀' p], by rwa [e shuffled_top shuffled_bot, div_le_iff₀' p]⟩⟩
  · rcases le_or_gt ⌈τ * T⌉₊ (T + 1) with l | l
    exacts [⟨_, l, rfl⟩, ⟨_, le_refl (T + 1), (b T.lt_succ_self).trans (b (by omega)).symm⟩]
  · rw [Nat.ceil_eq_zero.2 (by nlinarith)]
  · refine le_trans ?_ (a (show _ ≤ ⌈τ * T⌉₊ - 1 by rw [← Nat.ceil_sub_one]; exact Nat.ceil_mono (by linarith)))
    obtain _ | _ | t := ⌈τ * T⌉₊ <;> try exact le_top
    simp only [Nat.add_sub_cancel, N, projection_le_iff]; split_ifs <;> first | omega | exact low i j t | simp [Maass.HardSubspace₂.Permutations.mem_into]

end LanglandsGroupTheory.Hard
