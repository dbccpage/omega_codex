import Gln.GaussianModel.RationalPoints.Construction.Family.Quotient.SpannedSubsheaf

noncomputable section
namespace GaussianFoundations.Points.Construction.Fam
open Filter Topology Lin.Sub
variable {k : Type} [Field k] [Ground k] [Uncountable k] {ι β J : Type} [Finite ι] [Finite β] [Finite J] {L : Lin} [Module k L.M] [Linear k L]
  [Ranked L] [Complete L] {t : J → ℤ} {w : β → M k → k} {a e : ℤ} {Y Y' : (Fam (J → M k) L).Sub ι}

theorem kcomap_Γ {β' : Type} [Finite β'] {f : Matrix β' β k} {g w'} (h : Multiplies f g w w') (n : ∀ᶠ u in cofinite, g u ≠ 0) :
    (Γ t w' Y).scalarComap (kroneckerOneRight ι f) = Γ t w Y := h.kcomap_sections n _

theorem Γ_le_inf_cut (h : InSystem w) (l : Y ≤ Y') (S) : Γ t w Y ≤ Γ t w Y' ⊓ cut t w S Y :=
  le_inf (by rw [← inf_eq_left, ← Γ_inf, inf_eq_left.2 l]) ((tame t Y).sections_le_cut h (by simp))

private theorem rk_le_insert [DecidableEq (M k)] (h : InSystem w) (S u) :
    rk (Γ t w Y' ⊓ cut t w S Y) ≤ rk (Γ t w Y' ⊓ cut t w (insert u S) Y) + exc Y' Y := by
  rw [← sub_le_iff_le_add', Curve.rk_cut_insert, ← (shift t u).excess_hom_eq]
  exact excess_mono₃ (scalarMap_le_iff_le_scalarComap.2 (inf_le_left.trans ((le_Γ_iff t Y' h).1 le_rfl u))) le_rfl

theorem le_rk_cut {a : ℕ} (h : IsBasis w a) (pos : 0 < a) (l : Y ≤ Y') (S : Finset (M k)) :
    count t Y' a - S.card * (rk Y' - rk Y) ≤ rk (Γ t w Y' ⊓ cut t w S Y) := by
  classical induction S using Finset.induction with
  | empty => simp [cut, Curve.cut, rk_Γ t Y' h pos]
  | insert u S n ih =>
    rw [Finset.card_insert_of_notMem n, Nat.cast_succ]; linarith [rk_le_insert (t := t) (Y := Y) (Y' := Y') h.inSystem S u, excess_of_ge₂ l]

theorem rk_cut_le (h : IsBasis w a) (y : Fam.Fin t Y) (S : Finset (M k)) (Y') :
    rk (Γ t w Y' ⊓ cut t w S Y) ≤ rk (Γ t w Y) + Fam.h0 t Y Y' (a - S.card) := by
  classical
  refine sub_le_iff_le_add'.1 (le_csSup ?_ ⟨β, ‹_›, w, S, by simpa, rfl⟩)
  generalize a - S.card = e
  have b {β : Type} [Finite β] {w : β → M k → k} (e) (S : Finset (M k)) (h : IsBasis w (e + S.card)) (n : e ≠ 0) :
      rk (Γ t w Y' ⊓ cut t w S Y) - rk (Γ t w Y) ≤ 1 - Fam.deg t Y + |(e : ℝ)| * Nat.card ι := by
    obtain ⟨T, l, -, -, -, b⟩ := exists_generated h n y le_top (N := Γ t w Y' ⊓ cut t w S Y) (by simp) one_pos
    have : rk Y ≤ rk T := by simpa using rk_mono l
    have : e * (rk T - rk Y) ≤ |(e : ℝ)| * Nat.card ι := mul_le_mul (le_abs_self _) (by linarith [rk_le_card T, rk_nonneg Y]) (by linarith) (abs_nonneg _)
    linarith [deg_nonpos (t := twisted t 1) (Y := T)]
  refine ⟨1 - Fam.deg t Y + |(e : ℝ)| * Nat.card ι + (Nat.card ι + exc Y' Y), ?_⟩
  rintro _ ⟨β, _, w, S, h, rfl⟩
  obtain rfl | n := eq_or_ne e 0
  · obtain ⟨u, n⟩ := S.exists_notMem
    have := b (-1) (insert u S) (w := w) (by simpa [n] using h) (by simp)
    simp only [Int.cast_neg, Int.cast_one, abs_neg, abs_one, Int.cast_zero, abs_zero] at this ⊢
    linarith [rk_le_insert (t := t) (Y := Y) (Y' := Y') h.inSystem S u]
  · exact (b e S h n).trans (le_add_of_nonneg_right (add_nonneg (by simp) (by simp)))

theorem h0_le {r : ℝ} (h : ∀ {β : Type} [Finite β] (w : β → M k → k) (S : Finset (M k)), IsBasis w (e + S.card) →
    rk (Γ t w Y' ⊓ cut t w S Y) - rk (Γ t w Y) ≤ r) : Fam.h0 t Y Y' e ≤ r :=
  csSup_le ⟨_, _, inferInstance, secBasis (.single 0 e), ∅, by simpa using isBasis_sec (.single (0 : M k) e), rfl⟩ fun _ ⟨_, _, w, S, b, e⟩ => e ▸ h w S b

theorem h0_le_pred (y : Fam.Fin t Y) (l : Y ≤ Y') : Fam.h0 t Y Y' e ≤ Fam.h0 t Y Y' (e - 1) + (rk Y' - rk Y) := h0_le fun w S h => by
  classical
  obtain ⟨u, n⟩ := S.exists_notMem
  have := rk_cut_le h y (insert u S) Y'
  rw [show e + S.card - (insert u S).card = e - 1 by simp [n]; ring] at this
  linarith [rk_le_insert (t := t) (Y := Y) (Y' := Y') h.inSystem S u, excess_of_ge₂ l]

theorem h0_le_succ (y : Fam.Fin t Y) (l : Y ≤ Y') : Fam.h0 t Y Y' e ≤ Fam.h0 t Y Y' (e + 1) := h0_le fun w S h => by
  obtain ⟨W, s, m⟩ := h.system.exists_mul_le (isSystem_sec (divOf {0}))
  obtain ⟨n, w', b, rfl⟩ := s.exists_basis
  obtain ⟨f, m⟩ := exists_multiplies (g := theta {0}) (w := w) (w' := w') fun i => m (Submodule.mul_mem_mul_rev (mem_span_self w i) (theta_mem_sec _))
  have c := rk_cut_le b y S Y'
  rw [show e + S.card + (divOf {(0 : M k)}).degree - S.card = e + 1 by simp; ring] at c
  have z : ∀ᶠ u in cofinite, theta {(0 : M k)} u ≠ 0 := by simp
  have : (Γ t w Y' ⊓ cut t w S Y).scalarMap₂ (kroneckerOneRight ι f) ≤ Γ t w' Y' ⊓ cut t w' S Y :=
    le_inf (scalarMap_le_iff_le_scalarComap.2 (inf_le_left.trans (kcomap_Γ m z).ge)) (Curve.le_cut.2 fun u o => m.scalarMap_kronecker_le_comap fun _ =>
      inf_le_right.trans (Curve.le_cut.1 (le_refl (cut t w S Y)) u o))
  rw [← excess_of_ge₂ (Γ_le_inf_cut h.inSystem l S), ← kcomap_Γ (Y := Y) m z, ← excess_scalarMap_eq_excess_scalarComap, exc]
  linarith [rk_mono (sup_le this (Γ_le_inf_cut b.inSystem l S))]

private theorem rk_Γ_bot (h : IsBasis w a) : rk (Γ t w (⊥ : (Fam (J → M k) L).Sub ι)) = 0 := by simpa using congrArg rk (Γ_const t h (⊥ : L.Sub ι))

theorem h0_bot {a : ℕ} (pos : 0 < a) : Fam.h0 t ⊥ Y a = count t Y a := by
  refine le_antisymm (h0_le fun w S h => ?_) ?_
  · obtain ⟨n, w', f, b, m, -, e⟩ := h.exists_vanishing S
    simp only [rk_Γ_bot h, sub_zero, cut, Lax.map_bot]
    rw [← e, inf_comm, ← scalarMap_scalarComap, kcomap_Γ m (by simp), ← rk_Γ t Y (by simpa using b) pos]; exact rank_scalarMap_le ..
  · have h := isBasis_sec (.single (0 : M k) a)
    simpa [rk_Γ_bot h, cut, Curve.cut, count] using rk_cut_le (t := t) h (Class.bot _) ∅ Y

variable (k L ι t) in
@[simps] def along : Peel.Along ((Fam (J → M k) L).Sub ι) where
  C Y := Fam.Fin t Y
  d := Fam.deg t
  h0 := Fam.h0 t
  inf := Class.inf _
  small {Y Y'} y _ l := by
    refine tendsto_order.2 ⟨fun r n => .of_forall fun e => n.trans_le ?_, fun ε pos => ?_⟩
    · simpa using (rk_mono (Γ_le_inf_cut (inSystem_sec _) l _)).trans (rk_cut_le (isBasis_sec (.single (0 : M k) e)) y ∅ Y')
    obtain ⟨K, p⟩ := (toDeg k ι L (twisted t 1)).exists_approxSlopeBoundPrice (fin_lift.2 y) (δ := ε / 3) (by positivity)
    filter_upwards [eventually_lt_atBot 0, (tendsto_intCast_atBot_iff.2 tendsto_id).eventually_le_atBot (-K)] with e n (low : (e : ℝ) ≤ _)
    refine (h0_le (r := 2 * ε / 3) fun w S h => ?_).trans_lt (by linarith)
    obtain ⟨T, a, -, -, f, b⟩ := exists_generated h n.ne y l le_rfl (ε := ε / 3) (by positivity)
    have p := p.le (f t 1 y (by simp))
    have r := rk_mono a
    simp only [toDeg_d, deg_lift, dist_comm T, dist_of_le a, Emb.rk_eq] at p r; nlinarith
  anti {Y} _ := antitone_nat_of_succ_le fun a => by
    rw [h0_bot a.succ_pos]
    obtain rfl | pos := a.eq_zero_or_pos
    · have h : IsBasis (secBasis (.single (0 : M k) 1)) (1 : ℕ) := by simpa using isBasis_sec (.single (0 : M k) 1)
      simpa [rk_Γ_bot h, rk_bot] using (le_rk_cut h one_pos bot_le {0}).trans (rk_cut_le (t := t) h (Class.bot _) _ Y)
    · rw [h0_bot pos]; exact antitone_count t Y a.le_succ
  large y := (tendsto_count y).congr' ((eventually_gt_atTop 0).mono fun _ pos => by simp only [h0_bot pos])

end GaussianFoundations.Points.Construction.Fam
