import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.AbsorbingSystems.Entropy
import Gln.GaussianModel.MaassForms.Variety.Axiomatic.Roofs.IndependentSums

namespace SteinbergRankThree.Pads.Weight
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Lin.Sub Maass Hulls MeasureTheory intervalIntegral
open Maass.Varieties.Printed.Roofs (exists_compl_off)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k F : SubField Ω} {A B C D K Y Y' : Ω.Sub Unit} {U : Set Site} {X M : Sys Ω} {τ θ η : ℝ}
  (W : Weight k F) (r : k.Rich)
include r

theorem mul_hull_le (u : U.Countable) (c : F C) (oC : On U C) (d : k D) (oD : On Uᶜ D) (m : W.field K) (t : 0 < τ) :
    rk D * W.hull τ C ≤ exc D K + W K C / τ := by
  obtain ⟨E, e, oE, -, s, n⟩ := exists_compl_off r (le_baseConstantPart d) k.top u oD (Class.top _)
  have o := W.on_flag c u oC τ
  have f := W.field.inf (W.mem_flag c τ) (W.const_le e)
  have x := excess_sup_sup D E K (W.flag τ C ⊓ E)
  have y := W.mul (W.field_flag c τ) c e (Class.bot _) o oC oE (Class.bot _)
  have z := excess_inf_eq_mul_rk₂ (Class.top _) o oE
  rw [inf_top_eq] at s
  rw [top_inf_eq] at z
  rw [s, inf_comm _ E, excess_inf_right_of_le₂ le_rfl, z, inf_comm] at x
  have h := W.hull_le c (Class.sup _ m f) t
  grw [x, (W.isWeight c).sup_le m f] at h
  rw [sup_bot_eq, excess_bot₂] at y
  rw [y, n, show exc ⊤ D = 1 - rk D by simp [exc]] at h
  unfold hull at *
  linear_combination h

variable (s : F ≤ old k)
include s

section
variable (u : U.Countable) (c : F C) (a : F A) (oC : On U C) (oA : On Uᶜ A)
include u c a oC oA

theorem piece_le (y : k Y) (y' : k Y') (o : On Uᶜ Y) (o' : On Uᶜ Y') (l : Y' ≤ Y) (m : W.field K) (t : 0 < τ) :
    (exc Y A - exc Y' A) * W.hull τ C ≤ exc Y K - exc Y' K + (W (K ⊓ Y) (C ⊔ A) - W (K ⊓ Y') (C ⊔ A)) / τ := by
  have i {Z : Ω.Sub Unit} (z : k Z) : F Z := W.le (W.const_le z)
  have oB : On Uᶜ (A ⊔ Y') := Class.sup _ oA o'
  obtain ⟨D, d, oD, z, e, n⟩ := exists_compl_off r (s (Class.sup _ a (i y'))) y u oB o
  have ⟨fY, fY', fD, fK⟩ := And.intro (i y) (And.intro (i y') (And.intro (i d) (W.le m)))
  have f : F (K ⊓ Y ⊔ Y') := by in_class
  have g : F (C ⊔ A) := by in_class
  have g' : F (C ⊔ A ⊔ Y') := by in_class
  rw [← exc_sup_eq_sub_of_le l, ← n]
  refine (W.mul_hull_le r u c oC d oD (W.field.inf (Class.sup _ (W.field.inf m (W.const_le y)) (W.const_le y')) (W.const_le d)) t).trans ?_
  gcongr ?_ + ?_ / _
  · rw [inf_comm _ D, excess_inf_right_of_le₂ le_rfl]
    refine (excess_mono₃ (le_sup_right.trans e.le) le_rfl).trans ?_
    rw [exc_sup_eq_sub_of_le l, inf_comm, excess_inf_right_of_le₂ le_rfl, excess_inf_right_of_le₂ l]
  · have le : (C ⊔ A ⊔ Y') ⊓ D ≤ C := by
      have := kernel_inf_sup (Class.top _) oC oD oB
      simp only [top_inf_eq, inf_comm D, z, sup_bot_eq] at this
      rw [sup_assoc, this]; exact inf_le_left
    have x := W.sup_add_inf (F.inf fK fY) fY' g fY'
    have x' := W.sup_add_inf f fD g' fD
    rw [W.const y' fY', excess_self₃, inf_assoc, inf_eq_right.2 l] at x
    rw [W.const d fD, excess_self₃] at x'
    linarith [W.mono c (F.inf f fD) (F.inf f fD) (F.inf g' fD) le_rfl le, W.nonneg (Class.sup _ g' fD) (Class.sup _ f fD),
      W.mono g (F.inf fK fY') (F.inf fK fY') (F.inf g fY') le_rfl inf_le_left]

theorem integral_piece_le (y : k Y) (y' : k Y') (o : On Uᶜ Y) (o' : On Uᶜ Y') (l : Y' ≤ Y) (p : 0 < θ) (q : θ ≤ 1) :
    (exc Y A - exc Y' A) * (θ * ((∫ τ in 0..1, W.hull τ C) + exc ⊤ C * (1 - θ))) ≤
      (∫ τ in 0..1, exc Y (W.flag τ (C ⊔ A))) - (∫ τ in 0..1, exc Y' (W.flag τ (C ⊔ A))) +
        θ * ((∫ τ in 0..1, W (W.flag τ (C ⊔ A) ⊓ Y) (C ⊔ A) / τ) - ∫ τ in 0..1, W (W.flag τ (C ⊔ A) ⊓ Y') (C ⊔ A) / τ) := by
  have m : F (C ⊔ A) := Class.sup _ c a
  have i Z := W.integrable_excess_flag m Z 0 1
  have j {Z} (z : k Z) := W.integrable_inf m (W.le (W.const_le z)) 0 1
  have p' := inv_pos.2 p
  rw [← integral_sub (i _) (i _), ← integral_sub (j y) (j y'), ← intervalIntegral.integral_const_mul θ,
    ← integral_add ((i _).sub (i _)) (((j y).sub (j y')).const_mul θ)]
  refine le_trans ?_ <| integral_mono_on_of_le_Ioo zero_le_one ((integrable_scale (W.integrable_hull c) p').const_mul (exc Y A - exc Y' A))
    (((i _).sub (i _)).add (((j y).sub (j y')).const_mul θ)) fun τ ⟨t, _⟩ =>
      (W.piece_le r s u c a oC oA y y' o o' l (W.mem_flag m τ) (mul_pos p' t)).trans_eq (by field_simp)
  rw [intervalIntegral.integral_const_mul, integral_scale (W.hull · C) p', W.integral_hull_eq c ((one_le_inv₀ p).2 q), div_inv_eq_mul, mul_comm θ]
  have := exc_nonneg ⊤ C
  have := sub_nonneg.2 (excess_mono₃ l (le_refl A))
  gcongr; simpa using Real.one_sub_inv_le_log_of_pos p'

theorem mimics (p : 0 < η) (q : η < 1) (b : ∀ Y, On Uᶜ Y → exc Y B = ∫ τ in 0..1, exc Y (W.flag τ (C ⊔ A)))
    (h : ∫ τ in 0..1, W.hull τ (C ⊔ A) ≤ exc ⊤ A * ((∫ τ in 0..1, W.hull τ C) + η ^ 2 * exc ⊤ C)) : Mimics k U (4 * η) (exc ⊤ C) A B := by
  have m : F (C ⊔ A) := Class.sup _ c a
  let g Y := exc Y B + (∫ τ in 0..1, W (W.flag τ (C ⊔ A) ⊓ Y) (C ⊔ A) / τ) - exc Y A * ∫ τ in 0..1, W.hull τ C
  refine ⟨fun Y => exc Y B - exc Y A * exc ⊤ C + 2 * (η * (exc Y A * exc ⊤ C) + g Y / η), ?_, fun Y Y' y y' o o' l => ?_⟩
  · have e := (b ⊤ (Class.top _)).trans (W.integral_excess_top_flag m le_rfl)
    have : g ⊤ / η ≤ η * (exc ⊤ A * exc ⊤ C) := by
      simp only [g, inf_top_eq, e, ← W.integral_hull m, div_le_iff₀ p]; linarith
    rw [excess_top_sup_mul_of_compl oC oA] at e
    simp [excess_eq_zero₂.2 bot_le, show g ⊥ = 0 by simp [g, W.bot m, exc]]; linarith
  · have x := W.integral_piece_le r s u c a oC oA y y' o o' l one_pos le_rfl
    have z := W.integral_piece_le r s u c a oC oA y y' o o' l (sub_pos.2 q) (by linarith)
    rw [← b Y o, ← b Y' o'] at x z
    obtain ⟨d, d0, e⟩ : ∃ d ≥ 0, g Y = g Y' + d * η :=
      ⟨(g Y - g Y') / η, div_nonneg (by simp only [g]; linarith) p.le, by field_simp; ring⟩
    have n := mul_nonneg p.le (mul_nonneg (sub_nonneg.2 (excess_mono₃ l (le_refl A))) (exc_nonneg ⊤ C))
    have : (1 - η) * ((exc Y A - exc Y' A) * exc ⊤ C - d) ≤ exc Y B - exc Y' B := le_of_mul_le_mul_left (by
      simp only [g] at e; linear_combination z + (1 - η) * e) p
    simp only [e, add_div, mul_div_cancel_right₀ _ p.ne', abs_le]
    constructor <;> linarith [mul_nonneg p.le d0]

theorem mimics_of_ent (p : 0 < η) (q : η < 1) (b : ∀ Y, On Uᶜ Y → exc Y B = ∫ τ in 0..1, exc Y (W.flag τ (C ⊔ A))) (pA : 0 < exc ⊤ A)
    (pC : 0 < exc ⊤ C) (h : W.ent (sys ⊤ A * sys ⊤ C) ≤ W.ent (sys ⊤ C) + η ^ 2) : Mimics k U (4 * η) (exc ⊤ C) A B := by
  rw [mul_comm, sys_top_mul oC oA, W.ent_sys (Class.sup _ c a), W.ent_sys c, excess_top_sup_mul_of_compl oC oA, div_le_iff₀ (mul_pos pC pA)] at h
  exact W.mimics r s u c a oC oA p q b (h.trans_eq (by field_simp))

end

theorem ent_le_mul (x : X ∈ fullSystems F) (m : M ∈ fullSystems F) : W.ent M ≤ W.ent (X * M) := by
  obtain ⟨C, U, u, -, c, oC, pC, rfl⟩ := exists_off m Set.countable_empty
  obtain ⟨A, V, -, d, a, oA, pA, rfl⟩ := exists_off x u
  have oA := On.mono oA d.subset_compl_left
  have m : F (C ⊔ A) := Class.sup _ c a
  have h := W.integral_piece_le r s u c a oC oA k.top (Class.bot _) (Class.top _) (Class.bot _) le_top one_pos le_rfl
  simp [W.bot m, excess_eq_zero₂.2 bot_le, W.integral_excess_top_flag m le_rfl, ← W.integral_hull m] at h
  grw [mul_comm, sys_top_mul oC oA, W.ent_sys m, W.ent_sys c, excess_top_sup_mul_of_compl oC oA, ← h]
  exact le_of_eq (by field_simp)

end SteinbergRankThree.Pads.Weight
