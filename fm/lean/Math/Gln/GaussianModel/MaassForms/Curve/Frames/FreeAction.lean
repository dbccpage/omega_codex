import Gln.GaussianModel.MaassForms.Curve.Frames.MovingZeros

noncomputable section

namespace Maass.Frames

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function Divisor

variable {k : Lin} [Tensor k] [Complete k] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {g : G}

theorem exists_separate {x y : P} (h : x ≠ y) : ∃ E : Divisor G P, 0 < E x ∧ ¬0 < E y := by
  obtain ⟨K, c, n⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨f, a, b, s, r⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := (1 : G)))
    ((isOpen_interior (s := K)).isClosed_compl.union (finite_smul_eq c x y).isClosed) (by simp [h, mem_interior_iff_mem_nhds, n])
  refine ⟨(ofFun f (fun u => (r u).1) f.continuous s).about x, about_pos.2 ⟨1, by simp [a rfl]⟩, fun p => ?_⟩
  obtain ⟨u, p, e⟩ := about_pos.1 p
  exact p.ne' (b ((em' _).imp_right fun m => ⟨interior_subset m, e⟩))

theorem thin_lowers_one (E : Divisor G P) {ρ : ℝ} (p : 0 < ρ) : ∀ᶠ α in thin G, Lowers α ρ E := by
  obtain ⟨δ, p, l⟩ := ((tendsto_mass_lower E).eventually_const_lt (sub_lt_self _ p)).exists_gt
  filter_upwards [thin_le p, thin_margin E p] with α a m
  refine ⟨E.lower δ, fun x => by simp, by linarith, fun u x h h' => le_min (m u x h h') ?_⟩
  have := a u; simp only [lower_apply] at h' ⊢; grind

section

variable (h : ∀ V ∈ 𝓝 (1 : G), ∃ᶠ x in far G P, ∃ u ∈ V, u • x = g⁻¹ • x)
include h

theorem boxed_sup (T T' : Frame k G P) (α : Profile G) : Boxed T T' α (T.D T' α ⊔ T.D (T'.translate g) α) := by
  have := D_translate T T' 1 g α
  rw [show T.translate 1 = T by apply Frame.ext <;> simp [funext_iff], one_smul] at this
  refine this ▸ fun δ p => Eventually.frequently ?_
  filter_upwards [thin_isBox (P := P) α p, thin_isBox (P := P) (α.about g⁻¹) p] with β a b ε e
  refine (h _ (((tendsto_mass_about (α.lower δ)).const_mul T.unit).eventually_le_const (u := ε) (by simpa))).mono fun x ⟨u, l, e⟩ => ?_
  specialize b x
  rw [show (α.about g⁻¹).lower δ = (α.lower δ).about g⁻¹ by ext; simp, about_about, ← e, ← about_about] at b
  refine (excess_sup_le₂ ..).trans ?_
  rw [excess_eq_zero₂.2 (D_le_box T T' (a x)), zero_add]
  refine (excess_mono₃ (D_le_box T T' b) le_rfl).trans ((excess_sup_right_le ..).trans ((excess_inf_right_le ..).trans ?_))
  exact (excess_kernel_about_le T _ _ x).trans l

theorem le_translate (C : Curve k G P) (f : ∀ w (R : Set Site), R.Countable → ∃ T ∈ C.frames, T.width = w ∧ Disjoint T.sites R)
    (E : Divisor G P) : E ≤ g • E := by
  suffices ∀ n : ℕ, n * (E.mass - (g • E ⊓ E).mass) ≤ E.mass + 2 by
    refine (tsub_eq_zero_iff_le.1 (mass_eq_zero.1 (le_antisymm ?_ (mass_nonneg _)))).trans (inf_le_left (b := E))
    rw [mass_sub inf_le_right]; by_contra! p
    obtain ⟨n, l⟩ := exists_lt_nsmul p (E.mass + 2)
    exact (this n).not_gt (by simpa using l)
  intro n
  obtain ⟨T', m', w', -⟩ := f (2 * n * E.mass + 1) ∅ Set.countable_empty
  obtain ⟨T, m, w, d⟩ := f (E.mass + 1) _ T'.countable
  obtain ⟨ρ, ρ₀, ρ₁⟩ := exists_pos_mul_lt one_pos (4 * n + 2 : ℝ)
  obtain ⟨α, l, r, p, v, μ⟩ := ((thin_lowers_one E ρ₀).and ((thin_err C ρ₀).and (thin_mass_pos.and ((thin_support C.nhd_mem).and
    (tendsto_mass_thin.eventually_le_const one_pos))))).exists
  have y := (boxed_sup h T T' α).rk_le (boxed_zero ((boxed_sup h T T' α).le.trans (inf_comm ..).le)) d
  set Y := T.D T' α ⊔ T.D (T'.translate g) α
  have E₀ := E.mass_nonneg; have nE := mul_nonneg n.cast_nonneg E₀; have := T.unit_pos; have := T'.unit_pos
  have moves (j : ℕ) (F : Divisor G P) (b : F.mass + j * E.mass + 1 ≤ T'.width) : exc (T.K 0 ⊓ T'.K (F + j • g • E) ⊔ Y)
      (T.K 0 ⊓ T'.K (F + j • E) ⊔ Y) ≤ 2 * j * (T.unit * T'.unit * (ρ * α.mass + err C α)) := by
    induction j generalizing F with
    | zero => simp
    | succ j i =>
      push_cast at b ⊢
      specialize i (F + E) (by rw [mass_add]; linarith)
      simp only [add_right_comm F E] at i; simp only [succ_nsmul, ← add_assoc]
      have s := (excess_sup_right_le _ _ Y).trans (excess_bracket_move_le (T' := T'.translate g) d m (C.translate_mem m' g) p v l (F := 0)
        (F' := g⁻¹ • (F + j • g • E)) (by simpa [w]) (by simp; linarith)).2
      have t := (excess_sup_right_le _ _ Y).trans (excess_bracket_move_le d m m' p v l (F := 0) (F' := F + j • g • E) (by simpa [w]) (by simp; linarith)).1
      simp only [bracket, sup_assoc _ _ Y, Frame.translate_K, Frame.translate_unit, smul_add g, smul_inv_smul,
        show T.D T' α ⊔ Y = Y from sup_eq_right.2 le_sup_left, show T.D (T'.translate g) α ⊔ Y = Y from sup_eq_right.2 le_sup_right] at s t
      exact ((excess_triangle₄ ..).trans (add_le_add s ((excess_triangle₄ ..).trans (add_le_add t i)))).trans_eq (by ring)
  have z := moves n 0 (by rw [mass_zero]; linarith)
  have e : (n • g • E ⊓ n • E).mass = n * (g • E ⊓ E).mass := by rw [← mass_nsmul]; congr 1; ext; simp [mul_min_of_nonneg]
  have o := mass_sup_add_inf (n • g • E) (n • E)
  simp only [mass_nsmul, mass_translate] at o
  have a := le_excess_diagonal d p.le le_rfl (E := 0) (E' := n • g • E ⊓ n • E) (by simp; linarith) (by linarith [(n • g • E ⊔ n • E).mass_nonneg])
  have b := excess_inf_diagonal_le d m m' α (E := 0) (E' := n • E) (by simp; linarith) (by simp; linarith)
  have c := excess_inf_diagonal_le d m m' α (E := 0) (E' := 0) (by simp; linarith) (by simp; linarith)
  rw [K_inf T' (by linarith [(n • g • E ⊓ n • E).mass_nonneg]), (indep_K d ..).inf_sup (indep_K d ..), e] at a
  rw [excess_of_ge₂ (D_le ..), (indep_K d ..).rk_inf, rk_K_of_le T (by simp; linarith), rk_K_of_le T' (by simp; linarith)] at c
  rw [max_eq_left (by linarith), max_eq_left (by simp; linarith)] at y
  simp only [zero_add, mass_zero, mass_nsmul] at a b c y z
  generalize T.K 0 ⊓ T'.K (n • g • E) = X, T.K 0 ⊓ T'.K (n • E) = X' at a b z
  have i : rk (X ⊔ X' ⊔ T.D T' α) ≤ rk (X ⊔ Y ⊔ (X' ⊔ Y)) := rk_mono (sup_sup_distrib_right X X' Y ▸ sup_le_sup_left le_sup_left _)
  have j := (rk_le_rk_add_excess _ _).trans (add_le_add le_rfl (excess_sup_right_le Y (T.D T' α) X'))
  rw [excess_of_ge₂ le_sup_left, sup_comm Y, sup_comm _ X'] at j
  have q : 0 ≤ α.mass ^ 2 := sq_nonneg _
  unfold exc at a b z; unfold err at z r
  refine le_of_mul_le_mul_left ?_ (show 0 < T.unit * T'.unit * α.mass by positivity)
  linear_combination a + b + c + y + z + i + j + T.unit * T'.unit * (q + (2 * n + 2) * r + α.mass * (ρ₁ + w))

end

theorem eventually_free (C : Curve k G P) (f : ∀ w (R : Set Site), R.Countable → ∃ T ∈ C.frames, T.width = w ∧ Disjoint T.sites R)
    {K : Set G} (c : IsCompact K) : ∀ᶠ x in far G P, ∀ g ∈ K, g • x = x → ∀ y : P, g • y = y := by
  refine c.induction_on (p := fun K => ∀ᶠ x in far G P, ∀ g ∈ K, g • x = x → ∀ y : P, g • y = y) (by simp)
    (fun _ _ l h => h.mono fun x h g m => h g (l m)) (fun _ _ h h' => (h.and h').mono fun x h g m => m.elim (h.1 g) (h.2 g)) fun g _ => ?_
  have t : Tendsto (g⁻¹ * ·) (𝓝[K] g) (𝓝 1) := ((continuous_const_mul g⁻¹).tendsto' g 1 (by simp)).mono_left nhdsWithin_le_nhds
  by_cases h : ∀ V ∈ 𝓝 (1 : G), ∃ᶠ x in far G P, ∃ u ∈ V, u • x = g⁻¹ • x
  · have e (y : P) : y = g⁻¹ • y := by
      by_contra n
      obtain ⟨E, a, b⟩ := exists_separate (G := G) n
      exact b (a.trans_le (le_translate h C f E y))
    refine ⟨_, t (LocallyFree.free (P := P)), .of_forall fun x u m a y => ?_⟩
    rw [← inv_mul_eq_one.1 (m x (by rw [mul_smul, a, ← e]))]; exact eq_inv_smul_iff.1 (e y)
  · push Not at h
    obtain ⟨V, n, h⟩ := h
    exact ⟨_, t n, h.mono fun x h u m a => (h _ m (by rw [mul_smul, a])).elim⟩

end Maass.Frames
