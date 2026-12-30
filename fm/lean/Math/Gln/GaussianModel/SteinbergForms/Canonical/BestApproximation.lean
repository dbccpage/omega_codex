import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Lattice
import Gln.GaussianModel.RankTwo.Foundations.Weights.Integral

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Nullstellensatz GaussianFoundations.Flag RankTwoForms MeasureTheory Set

variable {α P : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {Q : α → Prop}

theorem meanOn_eq {E : GaussianFoundations.Flag α} (h : E.LawSupportedIn (Icc 0 1)) (Z : α) : E.meanOn Z = ∫ t in (0 : ℝ)..1, rk (E t ⊓ Z) := by
  obtain ⟨a, b⟩ := lawSupportedIn_Icc_iff.1 h
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (.of_forall fun t => ?_)
  rcases le_or_gt t 0 with l | l
  · simp [l, l.not_gt, top_le_iff.1 (a ▸ E.antitone l)]
  rcases le_or_gt t 1 with k | k
  · simp [l, l.not_ge, k]
  · simp [l.not_ge, k.not_ge, b t k]

theorem bdd_rank (Z : P → α) : Bdd fun z => rk (Z z) := .of_mem fun _ => ⟨rk_nonneg _, rk_mono le_top⟩

variable [CompleteSpace α]

theorem exists_shadow (q : IsLat Q) (cl : IsClosed {X | Q X}) (Y : α) : ∃ E : ℝ → α, Antitone E ∧ (∀ t, Q (E t)) ∧
    ∫ t in (0 : ℝ)..1, rk (E t) = rk Y ∧ ∀ Z, Q Z → rk (Y ⊓ Z) ≤ ∫ t in (0 : ℝ)..1, rk (E t ⊓ Z) := by
  have s : Supermodular (ind Y).meanOn 0 1 := supermodular_meanOn (lawSupportedIn_Icc_iff.2 ⟨by simp [ind_apply], fun t h => by simp [ind_apply, h.not_ge, (one_pos.trans h).not_ge]⟩)
  obtain ⟨E, h⟩ := s.exists_shadow q cl
  have e := meanOn_eq (h.lawSupportedIn_of_supermodular q s)
  refine ⟨E, E.antitone, h.mem, ?_, fun Z z => by simpa [e] using h.le z⟩
  simpa [h.mean] using (e ⊤).symm

theorem exists_rational_max (q : IsLat Q) (cl : IsClosed {X | Q X}) (w : Weight P) {Z : P → α} {Z₀ : α} (z : ∀ p, Q (Z p)) (z₀ : Q Z₀) (c : ℝ)
    {b : ℝ} (p : 0 ≤ b) : ∃ X, Q X ∧ ∀ Y, c * rk Y + b * rk (Y ⊓ Z₀) + (w fun p => rk (Y ⊓ Z p)) ≤ c * rk X + b * rk (X ⊓ Z₀) + w fun p => rk (X ⊓ Z p) := by
  have B := @bdd_rank α P _ _ _
  set m := fun Y => w fun p => rk (Y ⊓ Z p)
  have mono : Monotone m := fun X Y l => w.mono (fun _ => by gcongr) (B _) (B _)
  have sup (X Y Z : α) : rk (X ⊓ Z) + rk (Y ⊓ Z) ≤ rk ((X ⊔ Y) ⊓ Z) + rk (X ⊓ Y ⊓ Z) := by simpa [inf_comm Z] using Shadow.meanOn_add_le (ind Z) X Y
  have cont : Continuous m := (LipschitzWith.of_le_add_mul' w.mass fun X Y => by
    have := w.le_mass_mul (f := fun p => rk (X ⊓ Z p) - rk (Y ⊓ Z p)) (c := dist X Y)
      (fun p => by linarith [rk_le_rk_add_excess (X ⊓ Z p) (Y ⊓ Z p), excess_inf_right_le X Y (Z p), excess_le_dist₂ X Y]) ((B _).sub (B _))
    simp at this; linarith).continuous
  obtain ⟨X, x, h⟩ := Shadow.exists_max (d := fun Y => c * rk Y + b * rk (Y ⊓ Z₀) + m Y) (b := |c| * rk (⊤ : α) + b * rk (⊤ : α) + m ⊤) q cl (by fun_prop)
    (fun X _ => by gcongr; exacts [rk_nonneg _, le_abs_self c, le_top, le_top, mono le_top]) fun X Y _ _ => by
      have := w.mono (fun p => sup X Y (Z p)) ((B _).add (B _)) ((B _).add (B _))
      simp at this; linear_combination this + b * sup X Y Z₀ - c * rk_sup_add_inf X Y
  refine ⟨X, x, fun Y => ?_⟩
  obtain ⟨E, a, e, r, l⟩ := exists_shadow q cl Y
  have A (Z : α) : Antitone fun t => rk (E t ⊓ Z) := fun _ _ l => rk_mono (inf_le_inf_right _ (a l))
  have I {f : ℝ → ℝ} (h : Antitone f) : IntervalIntegrable f volume 0 1 := h.intervalIntegrable
  have i₁ := (I (f := fun t => rk (E t)) (by simpa using A ⊤)).const_mul c
  have i₂ := (I (A Z₀)).const_mul b
  have i₃ := I (f := fun t => m (E t)) (mono.comp_antitone a)
  have k := intervalIntegral.integral_mono_on zero_le_one ((i₁.add i₂).add i₃) intervalIntegrable_const fun t _ => h _ (e t)
  have n := w.mono (fun p => l _ (z p)) (B _) (.of_mem (a := 0) (b := rk (⊤ : α)) fun p => ⟨intervalIntegral.integral_nonneg zero_le_one (by simp), by
    simpa using intervalIntegral.integral_mono_on zero_le_one (I (A (Z p))) intervalIntegrable_const fun t _ => rk_mono le_top⟩)
  rw [w.integral_of_antitone (fun p => A (Z p)) 0 1 fun _ => B _] at n
  rw [intervalIntegral.integral_add (i₁.add i₂) i₃, intervalIntegral.integral_add i₁ i₂] at k
  simp only [intervalIntegral.integral_const_mul, r, intervalIntegral.integral_const, sub_zero, one_smul] at k
  linear_combination k + n + b * l _ z₀

end SteinbergForms.Canonical
