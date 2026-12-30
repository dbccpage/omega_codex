import Gln.GaussianModel.Foundations.Moduli.Regular.Transverse

noncomputable section
namespace GaussianFoundations.Moduli.Regular
open Lin.Sub Sheaf Filter Topology Set Rules GaussianFoundations.Flow GaussianFoundations.Cross

variable {L Ω : Lin} [World L] [Tensor Ω] {w w₀ w₁ w₂ ε η : ℝ}

section
variable {Z : Flow} {C : Square L Z} [C.Wide] {ψ φ₁ φ₂ : Z → ℝ} {F G : Rules.Factor C}

theorem gap_nonneg (f : C.Fin ψ) (l : mass ψ ≤ w₁) (l' : comass ψ ≤ w₂) : 0 ≤ gap C ψ w₁ w₂ := by unfold gap; linarith [f.le_V l l']

theorem exists_gap_le (f : C.Fin ψ) (p : 0 < η) (hε : 0 < ε) : ∃ w ≥ comass ψ, ∀ w₁ ≥ mass ψ + η, ∀ w₂ ≥ w, gap C ψ w₁ w₂ ≤ ε := by
  obtain ⟨w, l, h⟩ := ((eventually_ge_atTop (comass ψ)).and ((tendsto_gap f (lt_add_of_pos_right _ p)).eventually_le_const hε)).exists
  refine ⟨w, l, fun w₁ a w₂ b => ?_⟩
  have := C.defect_mono f.1 p.le (sub_nonneg.2 l) (le_sub_iff_add_le'.2 a) (sub_le_sub_right b _)
  simp only [Square.defect, add_sub_cancel, gap] at this h ⊢; linarith

theorem rk_D_K_K (d : Disjoint F.sites G.sites) (f : C.Fin ψ) (p₁ : IsProfile φ₁) (p₂ : IsProfile φ₂) (l₁ : w₁ ≤ F.width) (l₂ : w₂ ≤ G.width) :
    F.width * G.width * rk (G.Γ (F.K ψ) ⊓ F.T w₁ ⊓ G.T w₂ ⊓ F.K φ₁ ⊓ G.K φ₂) = C.V ψ (w₁ - mass φ₁) (w₂ - mass φ₂) := by
  have := Rules.rk_inf_K {true, false} (cond · F G) (φ := (cond · φ₁ φ₂)) (w := (cond · w₁ w₂)) (by simp [Pairwise, d, d.symm]) (by simp [*])
    (by simp [*]) (G.const_Γ (F.K ψ)) (Bool.forall_bool.2 ⟨fun _ => ⟨F.K ψ, show G.Off _ by member, rfl⟩,
      fun _ => ⟨G.K (Z.adj ψ), show F.Off _ by member, (Factor.symm d f.1).symm⟩⟩)
  simp only [Finset.inf_insert, Finset.inf_singleton, cond] at this
  rw [← F.rk_D d f.1 (by linarith [mass_nonneg p₁]) (by linarith [mass_nonneg p₂]), inf_assoc _ (F.T (w₁ - _)), ← this]
  congr 2; ac_rfl

end

variable [Sheaves L] [Places L] {c : SmoothCurve L} {F G : Rules.Factor c.square} {x : c.Valued Ω} {ψ φ₁ φ₂ : line → ℝ}

theorem _root_.GaussianFoundations.Moduli.SmoothCurve.TwoLegs.symm (t : c.TwoLegs F G w₁ w₂) : c.TwoLegs G F w₂ w₁ := ⟨t.2, t.1, t.3.symm, t.5, t.4⟩

section
variable (r : c.IsRegular x) (t : c.TwoLegs F G w₁ w₂) (f : c.square.Fin ψ)
include r t f

theorem rk_low (p : IsProfile φ₁) (l : w₀ ≤ F.width) :
    F.width * G.width * rk (x (G.Γ (F.K ψ) ⊓ F.T w₁ ⊓ G.T w₂) ⊓ x (F.K φ₁) ⊓ x (F.T w₀)) ≤ c.square.V ψ (w₀ - mass φ₁) w₂ := by
  have d := t.disjoint
  have e := map_Γ_K_T (B := G.K (line.adj ψ) ⊓ G.T w₂) r t.left (by member) p w₀
  rw [F.Γ_inf, F.Γ_eq (G.T w₂), ← Factor.symm d f.1] at e
  have := rk_D_K_K d f p .zero l t.le_right
  rw [mass_zero, sub_zero, G.K_zero, inf_top_eq] at this
  rw [← this, ← x.rk_eq (show c.square.Alg _ by member), show G.Γ (F.K ψ) ⊓ F.T w₀ ⊓ G.T w₂ ⊓ F.K φ₁ = G.Γ (F.K ψ) ⊓ G.T w₂ ⊓ F.K φ₁ ⊓ F.T w₀ by ac_rfl, e]
  have := F.width_pos; have := G.width_pos
  gcongr
  exact x.mono (show c.square.Alg _ by member) (show c.square.Alg _ by member) (inf_le_inf_right _ inf_le_left)

theorem excess_high_part_le (p : IsProfile φ₂) (m : mass ψ < w₀) (l : w₀ ≤ w₁) :
    F.width * G.width * exc (x (G.Γ (F.K ψ) ⊓ F.T w₁ ⊓ G.T w₂) ⊓ x (G.K φ₂)) (x (F.T w₀)) ≤
      (w₁ - w₀) * (w₂ - mass φ₂ - comass ψ) + gap c.square ψ w₁ (w₂ - mass φ₂) := by
  obtain ⟨-, g, d, l₁, l₂⟩ := t
  obtain ⟨s, h⟩ := exists_isSec g
  have l₀ := l.trans l₁
  have o : G.Off (F.K ψ ⊓ F.T w₁) := by member
  have o' : G.Off (F.T w₀) := by member
  have b := (F.bundle_kernel_inf_truncation f l₁).1; have b' := (F.neutral_T w₀).1
  have q : IsSubbundlePair (F.K ψ ⊓ F.T w₀) (F.K ψ ⊓ F.T w₁) := ⟨(F.bundle_kernel_inf_truncation f l₀).1, b, inf_le_inf_left _ (F.T_mono l)⟩
  have y := Class.sup _ (Constants.sheavesOff_sheaf o.1 o.2) (Constants.sheavesOff_sheaf o'.1 o'.2)
  have flat := share_K_sup_T f l l₁
  have i := h.Γ_le y le_sup_left; have i' := h.Γ_le y le_sup_right
  have h₀ := H0_subadd bot_le (le_sup_right (a := sheaf (F.K ψ ⊓ F.T w₁)) (b := sheaf (F.T w₀))) (w₂ - mass φ₂)
  rw [H0_sup, ← sheaf_inf b b', inf_assoc, inf_eq_right.2 (F.T_mono l), H0_sheaf q, H0_bot_sheaf b'] at h₀
  generalize sheaf (F.K ψ ⊓ F.T w₁) ⊔ sheaf (F.T w₀) = Y at *
  rw [G.Γ_inf, G.Γ_eq (F.T w₁)] at i
  have := h.const Y; have pF := F.width_pos; have pG := G.width_pos
  grw [x.mono (show c.square.Alg _ by member) (show c.square.Alg _ by member) (inf_le_inf_right (G.T w₂) i), ← h.map_inf y flat l₂ p r g,
    x.exc_point_le₂ (show c.square.Alg _ by member) (show c.square.Alg _ by member),
    excess_mono₃ le_rfl (show G.Γ (F.T w₀) ⊓ G.K φ₂ ⊓ G.T w₂ ≤ F.T w₀ by rw [G.Γ_eq (F.T w₀)]; order)]
  rw [excess_of_ge₂ (by order), mul_assoc, mul_sub G.width, h.rk_inf y flat l₂ p, G.rk_Γ_K _ p l₂]
  have r₁ := F.rk_K_T f.profile l₁; have r₀ := F.rk_K_T f.profile l₀
  rw [max_eq_left (by linarith)] at r₁ r₀
  linear_combination F.width * (h₀ + h0_sub_h1 (F.K ψ ⊓ F.T w₀) (F.K ψ ⊓ F.T w₁) (w₂ - mass φ₂) + h1_quot_le (isSubbundlePair_bot q.1) q (w₂ - mass φ₂)) +
    h1_K_T F f (m.trans_le l) l₁ (w₂ - mass φ₂) + F.ht_K_T f m l₀ - F.ht_K_T f (m.trans_le l) l₁ + (w₂ - mass φ₂) * (r₁ - r₀)

end

theorem exists_rk_le (M : ℝ) (f : c.square.Fin ψ) (hε : 0 < ε) : ∃ w, ∀ {Ω : Lin} [Tensor Ω] {x : c.Valued Ω} {F G w₁ w₂ φ₁ φ₂},
    c.IsRegular x → c.TwoLegs F G w₁ w₂ → w ≤ w₂ → IsProfile φ₁ → IsProfile φ₂ → mass φ₂ ≤ M →
      F.width * G.width * rk (x (G.Γ (F.K ψ) ⊓ F.T w₁ ⊓ G.T w₂) ⊓ x (F.K φ₁) ⊓ x (G.K φ₂)) ≤ c.square.V ψ (w₁ - mass φ₁) (w₂ - mass φ₂) + ε := by
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt (half_pos hε) M
  obtain ⟨w, big, gap⟩ := exists_gap_le f p (half_pos (half_pos hε))
  refine ⟨w + M, fun {Ω _ x F G w₁ w₂ φ₁ φ₂} r t l p₁ p₂ m => ?_⟩
  have m₁ := mass_nonneg p₁; have m₂ := mass_nonneg p₂; have pos := (mul_pos F.width_pos G.width_pos).le
  replace small := (mul_le_mul_of_nonneg_right m p.le).trans small.le
  obtain low | high := le_total w₁ (mass ψ + η + mass φ₁)
  · have k : x (G.Γ (F.K ψ) ⊓ F.T w₁ ⊓ G.T w₂) ≤ x (F.T w₁) := x.mono (show c.square.Alg _ by member) (show c.square.Alg _ by member) (by order)
    refine (mul_le_mul_of_nonneg_left (rk_mono (by order)) pos).trans ((rk_low r t f p₁ t.le_left).trans ?_)
    grw [c.square.V_le_add f.1 _ (sub_le_self w₂ m₂), sub_sub_cancel, max_le (show w₁ - mass φ₁ - mass ψ ≤ η by linarith) p.le]
    linarith
  have a := le_trans (mul_le_mul_of_nonneg_left (rk_mono (inf_le_inf_right _ (inf_le_left (b := x (G.K φ₂))))) pos)
    (rk_low r t f p₁ (high.trans t.le_left))
  have b := le_trans (mul_le_mul_of_nonneg_left (excess_mono₃ (inf_le_inf_right _ (inf_le_left (b := x (F.K φ₁)))) le_rfl) pos)
    (excess_high_part_le r t f p₂ (by linarith) high)
  have g₁ := gap _ le_rfl w₂ (by linarith)
  have g₂ := gap w₁ (by linarith) (w₂ - mass φ₂) (by linarith)
  have g₃ := gap_nonneg f (w₁ := w₁ - mass φ₁) (w₂ := w₂ - mass φ₂) (by linarith) (by linarith)
  rw [excess_eq_rank_sub_rank_inf₂] at b; rw [add_sub_cancel_right] at a; unfold Cross.gap at g₁ g₃
  linarith

theorem two_legs (M : ℝ) (f : c.square.Fin ψ) (hε : 0 < ε) : ∃ w, ∀ {Ω : Lin} [Tensor Ω] {x : c.Valued Ω} {F G w₁ w₂ φ₁ φ₂},
    c.IsRegular x → c.TwoLegs F G w₁ w₂ → w ≤ max w₁ w₂ → IsProfile φ₁ → IsProfile φ₂ → mass φ₁ ≤ M → mass φ₂ ≤ M →
      F.width * G.width * exc (x (G.Γ (F.K ψ) ⊓ F.T w₁ ⊓ G.T w₂) ⊓ x (F.K φ₁) ⊓ x (G.K φ₂))
        (x (G.Γ (F.K ψ) ⊓ F.T w₁ ⊓ G.T w₂ ⊓ F.K φ₁ ⊓ G.K φ₂)) ≤ ε := by
  obtain ⟨w, h⟩ := exists_rk_le M f hε; obtain ⟨w', h'⟩ := exists_rk_le M f.adj hε
  refine ⟨max w w', fun {Ω _ x F G w₁ w₂ φ₁ φ₂} r t l p₁ p₂ m₁ m₂ => ?_⟩
  have a : c.square.Alg (G.Γ (F.K ψ) ⊓ F.T w₁ ⊓ G.T w₂) := by member
  have b := Class.inf _ a (F.alg_K φ₁)
  rw [excess_of_ge₂ ((x.inf_le b (G.alg_K _)).trans (inf_le_inf_right _ (x.inf_le a (F.alg_K _)))), x.rk_eq (Class.inf _ b (G.alg_K _)), mul_sub,
    rk_D_K_K t.disjoint f p₁ p₂ t.le_left t.le_right, sub_le_iff_le_add']
  obtain l | l := le_max_iff.1 l
  · have := h' r t.symm (le_of_max_le_right l) p₂ p₁ m₁
    rwa [← Factor.symm t.disjoint f.1, Square.V_adj f.1, mul_comm G.width, inf_right_comm, inf_right_comm (G.Γ _)] at this
  · exact h r t (le_of_max_le_left l) p₁ p₂ m₂

end GaussianFoundations.Moduli.Regular
