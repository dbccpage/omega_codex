import Gln.GaussianModel.RankTwo.Descent.Sides.Rectangles.Cells

namespace RankTwoForms.Descent.Rectangles.Fibres
open GaussianFoundations GaussianFoundations.Galois Maass Samp Filter Topology
variable {K : Lin} [Tensor K] [Complete K] [IsRich K] {P : Type} {B : Fibres K P} {p : ℝ × ℝ} {F : Samp K P} {v : Weight P} {a L α β ε : ℝ}

variable (B) in
def Rect (F : Samp K P) (v : Weight P) (a : ℝ) (p : ℝ × ℝ) (α β ε : ℝ) : Prop := ∃ e, e * v.mass ≤ ε ∧
  F.HasDoubleCut v (B.fst p a) (B.snd p a) (α / a * 2 ^ ⌊a / p.1⌋₊) (β / a * 2 ^ ⌊a / p.1⌋₊) (B.w F.rank) e

omit [Complete K] [IsRich K] in
theorem rect_of_mass (f : Level B.w F) (l : v ≤ B.w) (m : v.mass ≤ ε) : B.Rect F v a p α β ε :=
  ⟨1, by simpa, hasDoubleCut_one (f.cell l).le f.pos (one_pos.trans_eq B.size_fst.symm) (one_pos.trans_eq B.swap.size_fst.symm)⟩

omit [Complete K] [IsRich K] in
theorem Rect.cell (h : B.Rect F B.w a p α β ε) (f : Level B.w F) (l : v ≤ B.w) (e0 : 0 ≤ ε) : B.Rect F v a p α β ε := by
  obtain m | m := le_or_gt v.mass ε
  · exact rect_of_mass f l m
  obtain ⟨e, le, h⟩ := h
  obtain ⟨-, Y, s, c, k⟩ := h.mono (ε' := ε) le_rfl le_rfl (by simpa using le)
  have m := e0.trans_lt m
  have eq := div_mul_cancel₀ ε m.ne'
  exact ⟨_, eq.le, (f.cell l).le, Y, s, (c.of_weight (r := 1) fun f b p => by simpa using l f b p).mono le_rfl
    (by rw [((B.level_fst p a).cell l).mean_eq]; linear_combination -B.w F.rank * B.w (B.fst p a).rank * eq), hasCut_cell k (B.level_snd p a) l eq.ge⟩

theorem HasWideGeneratingCuts.rect (h : B.HasWideGeneratingCuts) (h' : B.swap.HasWideGeneratingCuts) (L1 : 1 ≤ L) (α0 : 0 < α) (β0 : 0 < β) (ε0 : 0 < ε) :
    ∀ᶠ e in 𝓝[>] 0, ∀ᶠ a in atTop, ∀ᶠ A in atTop, ∀ᶠ p in curryNhdsZeroAtTop, ∀ {l M v v' α' β'}, B.Tight p l M A L e v v' α β α' β' →
      (∀ d d', B.Deg M d d' → d + d' ≤ v.mass * (α + β) + v'.mass * (α' + β') + e →
        d ≤ v.mass * α + v'.mass * α' + 8 * e ∧ d' ≤ v.mass * β + v'.mass * β' + 8 * e) ∧ ∀ᶠ q in l, B.Rect (M * q.1) v a p ((1 - ε) * α) ((1 - ε) * β) ε := by
  obtain ⟨θ, θ0, θε, θ1⟩ : ∃ θ > 0, θ ≤ ε ∧ θ ≤ 1 := ⟨min ε 1, by simpa⟩
  obtain ⟨γ, γ0, γ1, eq⟩ : ∃ γ > 0, 4 * γ ≤ 1 ∧ 9 * (4 * γ) / θ ^ 2 = θ := ⟨θ ^ 3 / 36, by positivity, by grw [θ1]; norm_num, by field_simp; norm_num⟩
  filter_upwards [Ioc_mem_nhdsGT one_pos, Ioc_mem_nhdsGT (by positivity : 0 < γ / (24 / γ) ^ 4 * ε / (61 * L ^ 2))] with e ⟨e0, e1⟩ ⟨_, le⟩
  filter_upwards [h ((1 + γ) * α) (by positivity) e e0, h' ((1 + γ) * β) (by positivity) e e0, eventually_ge_atTop 1, eventually_ge_atTop (2 / (γ * e))]
    with a r r' a1 big
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop ((a + 20 * L ^ 2) / e)] with A aA huge
  have a0 : 0 < a := by positivity
  filter_upwards [r, r', B.deg_fst a0.le e0, B.deg_snd a0.le e0, B.deg_fst (a0.le.trans aA) e0, B.deg_snd (a0.le.trans aA) e0,
    B.thin_fst (ε := γ * (α / a)) a0 (by positivity), B.swap.thin_fst (ε := γ * (β / a)) a0 (by positivity)]
    with p ⟨R, r⟩ ⟨R', r'⟩ d d' D D' f f' l M v v' α' β' t
  have s : B.Setup p l M a A L e v v' α β α' β' := ⟨t, ⟨d, d'⟩, ⟨D, D'⟩, e0, e1, L1, a1, aA, (div_le_iff₀ e0).1 huge⟩
  refine ⟨fun _ _ m n => ⟨s.fst_le m n, s.swap.fst_le m (by linarith)⟩, ?_⟩
  obtain m | m := le_total v.mass ε
  · obtain ⟨_, _, k, -⟩ := t.deg
    exact t.flat.mono fun _ f => rect_of_mass (B.level (B.mul k f.deg)) t.cell.le m
  filter_upwards [s.hasDoubleCut r r' f f' (((le_div_iff₀' (by positivity)).1 le).trans (by gcongr)) ((div_le_iff₀' (by positivity)).1 big) γ0 γ1 θ0 θ1] with q c
  rw [eq, B.mean_fst, show B.w (B.snd p a).rank = _ from B.swap.mean_fst] at c
  refine ⟨θ, by linear_combination θε + θ * (t.mass + v'.mass_nonneg), c.mono ?_ ?_⟩ <;> grw [θε] <;> simp [mul_div_assoc, mul_assoc]

end RankTwoForms.Descent.Rectangles.Fibres
