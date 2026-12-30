import Gln.GaussianModel.LanglandsGroup.HardSubspaces.Flags
import Gln.GaussianModel.LanglandsGroup.HardSubspaces.DisplacementBounds

namespace LanglandsGroupTheory.Hard
open GaussianFoundations GaussianFoundations.Galois Maass Filter Finset MeasureTheory
open Maass.HardSubspace₂.Permutations (Stack)

variable {L : Lin} [Tensor L] [Complete L] {k : SubField L} {C ε : ℝ} {n : ℕ}

theorem HardFlag.subspace (H : HardFlag k C n ε) (packs : k.HasPackings) (one : 1 ≤ C) (p : 0 < ε) : Nonempty (HardSubspace k (6 * C ^ 2) n (12 * C * ε)) := by
  have R0 : 0 < H.R := Nat.pos_of_ne_zero fun z => H.wide.not_gt <| by
    have e (τ : ℝ) X : cutWidth H.Q X {_π | τ < 0} = 0 := by by_cases l : τ < 0 <;> simp [l, cutWidth, rk_bot]
    simp [meanWidth, wd, charge, show (H.R : ℝ) = 0 by simpa, e]; linarith
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, C / √H.R = ℓ := ⟨_, rfl⟩
  have ℓ0 : 0 < ℓ := hℓ ▸ by positivity
  obtain ⟨T, lo, hi⟩ : ∃ T : ℕ, 1 ≤ T * ℓ ∧ T * ℓ ≤ 2 * C := ⟨⌈1 / ℓ⌉₊, (div_le_iff₀ ℓ0).1 (Nat.le_ceil _), by
    have : ℓ ≤ C := hℓ ▸ div_le_self (by positivity) (Real.one_le_sqrt.2 (mod_cast R0))
    grw [(Nat.ceil_lt_add_one (by positivity)).le, add_mul, div_mul_cancel₀ _ ℓ0.ne']; linarith⟩
  have T0 : (0 : ℝ) < T := by nlinarith
  have : NeZero T := ⟨mod_cast T0.ne'⟩
  obtain ⟨i, z⟩ := H.integrable (w := meanWidth H.Q H.word) meanWidth_top meanWidth_bot
  obtain ⟨i', z'⟩ := H.integrable (w := shuffled H.Q) shuffled_top shuffled_bot
  obtain ⟨a, good⟩ := exists_offset (T := T) (b := T * (1 / (6 * C ^ 2))) (i.sub (i'.div_const (2 * C * ε))) ℓ0
    (fun τ h => by have : τ ∉ Set.Ioc 0 1 := fun m => h ⟨m.1, m.2.trans lo⟩; simp [z τ this, z' τ this]) <| by
      rw [integral_sub' i (i'.div_const _), integral_div, ← mul_assoc, mul_comm ℓ]
      refine lt_of_le_of_lt (b := 2 * C * (1 / (6 * C ^ 2))) (by gcongr) (lt_of_lt_of_le (b := 1 / C - ε / (2 * C * ε)) (by field_simp; norm_num) ?_)
      gcongr; exacts [H.wide, H.still]
  obtain ⟨S, cS, q, o⟩ := Site.exists_large <| (eventually_all.2 fun π => eventually_on (H.Q π)).and (H.finite.eventually_all.2 fun X _ => eventually_on X)
  rw [Set.forall_mem_range] at o
  obtain ⟨P, u, mem, new⟩ := packs.exists_uniform (Fin T) cS
  obtain ⟨S', cS', o'⟩ := P.exists_on
  let s : Stack H.Q T := ⟨P, fun t => H.F (a + t * ℓ), by simpa using u, fun π => new.off_compl (q π), fun _ => new.off_compl (o _),
    fun _ => H.antitone (by gcongr; simp)⟩
  have low i j : s.Lowers {π | π i = j} := fun t => projection_le_iff.1 ((H.lowers ..).trans (H.antitone (by push_cast; linarith)))
  replace good : 1 / (6 * C ^ 2) < meanWidth H.Q H.word s.U - shuffled H.Q s.U / (2 * C * ε) := by
    refine lt_of_mul_lt_mul_left (good.trans_eq ?_) T0.le
    simp only [Stack.U, meanWidth_mix _ s.offQ fun t => s.off t.1, shuffled_eq, shuffledLeakRankExcess, leak_mix_eq_sum _ _ s.offQ fun t => s.off t.1, s.uniform, sum_range,
      mul_sum, sum_div, ← sum_sub_distrib, Pi.sub_apply]
    exact sum_congr rfl fun t _ => by simp only [s]; field_simp
  have on : On (S ∪ S') s.U := (o'.subset Set.subset_union_right).mix fun _ => On.inl (o _)
  have kU : k s.U := mem.mix fun _ => H.F_mem _
  have steps : √H.R ≤ C ^ 2 * T := by
    rw [← hℓ, ← mul_div_assoc, le_div_iff₀ (by positivity)] at lo; grw [← le_self_pow₀ one two_ne_zero]; linarith
  have pos : 0 ≤ shuffled H.Q s.U / (2 * C * ε) := by unfold shuffled; positivity
  refine ⟨⟨H.R, R0, H.word, H.Q, s.U, H.Q_mem, kU, _, cS.union cS', fun π => On.inl (q π), on, fun i => ?_, by linarith,
    fun card off apart h => (expect_displacement_le (fun π => On.inl (q π)) on card off apart h).trans ?_, fun t h h' near => ?_⟩⟩
  · obtain ⟨B, B', h, l, u, d⟩ := s.spread (f := (· i)) (low i) (C := k.toClass ⊓ On (S ∪ S')) (fun π => ⟨H.Q_mem π, On.inl (q π)⟩) ⟨kU, on⟩
    refine ⟨B, B', fun j => ⟨(h j).1.1, (h j).2.1.1⟩, fun j => ⟨(h j).1.2, (h j).2.1.2, (h j).2.2⟩, l, u, d.trans ?_⟩
    rw [div_le_div_iff₀ T0 (by positivity)]; linarith [Real.sqrt_nonneg H.R]
  · have := meanWidth_le H.Q H.word (U := s.U) (X := ⊥) (d := 1) fun A => ((cutWidth_le _).trans (rk_le_one _)).trans (le_add_of_nonneg_left (cutWidth_nonneg _))
    rw [meanWidth_bot, Real.sqrt_one] at this
    have : shuffled H.Q s.U / (2 * C * ε) ≤ 6 := by linarith [show 0 < 1 / (6 * C ^ 2) by positivity]
    rw [div_le_iff₀ (by positivity)] at this; gcongr; linarith
  · refine (displacement_le s (fun π => On.inl (q π)) (o'.subset Set.subset_union_right) (fun _ => On.inl (o _)) low t h h' near).trans ?_
    gcongr _ + ?_ * _; rw [div_le_iff₀ T0]; linarith

theorem exists_subspace (h : Hard k) (packs : k.HasPackings) :
    ∃ C ≥ 1, ∀ η > 0, ∃ᶠ n : ℕ in atTop, Nonempty (HardSubspace k C n (η / Real.log n)) := by
  obtain ⟨C, one, h⟩ := h
  refine ⟨6 * C ^ 2, by nlinarith, fun η p => ((h (η / (12 * C)) (by positivity)).and_eventually (eventually_gt_atTop 1)).mono fun n ⟨⟨H⟩, l⟩ => ?_⟩
  have : 0 < Real.log n := Real.log_pos (mod_cast l)
  convert H.subspace packs one (by positivity) using 2; field_simp

end LanglandsGroupTheory.Hard
