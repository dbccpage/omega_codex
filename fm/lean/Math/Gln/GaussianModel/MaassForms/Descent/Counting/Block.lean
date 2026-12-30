import Gln.GaussianModel.MaassForms.Descent.Basic
import Gln.GaussianModel.Foundations.RiemannRoch.Stage.LargeNumbers

noncomputable section
namespace Maass.Descent.Counting
open GaussianFoundations Lin.Sub MeasureTheory Filter Topology Real

variable {Ω : Lin} [World Ω] {I I' : Ω.Sub Unit} {t D D' T : ℝ}

def laplace (t : ℝ) (I : Ω.Sub Unit) : ℝ := ∫ x, exp (-t⁻¹ * x) ∂slopes I ⊤

def IsBlock (t D : ℝ) (I : Ω.Sub Unit) : Prop := ∃ I', IsSubbundlePair I' I ∧ (∀ S, On S I → On S I') ∧ SlopesGe 0 ⊥ I' (-t) ∧
  laplace t I' ≤ (1 - rk I) * exp (-t⁻¹ * D)

theorem quotient (b : Bdl I) : IsSubbundlePair I ⊤ := ⟨b, Bdl.top, le_top⟩

theorem subbundle (b : Bdl I) : IsSubbundlePair ⊥ I := ⟨Bdl.bot, b, bot_le⟩

theorem ae_slopes (b : Bdl I) : ∀ᵐ x ∂slopes I ⊤, 0 ≤ x := (slopesGe_iff_ae (quotient b)).1 (slopesGe_top I)

theorem integrable_laplace (b : Bdl I) (p : 0 < t) : Integrable (fun x => exp (-t⁻¹ * x)) (slopes I ⊤) :=
  (integrable_const 1).mono' (by fun_prop) ((ae_slopes b).mono fun x hx => by simp; positivity)

theorem h1_le_of_laplace {v : ℝ} (b : Bdl I) (p : 0 < t) (l : laplace t I ≤ v * exp (-t⁻¹ * D)) : h1 I ⊤ (-D) ≤ t * v := calc
  _ ≤ t * exp (t⁻¹ * D) * laplace t I := by
    rw [h1_eq_integral (quotient b), laplace, ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun _ => le_max_right ..) ((integrable_laplace b p).const_mul _)
      (.of_forall fun x => max_le ?_ (by positivity))
    simp only [mul_assoc, ← exp_add]
    rw [← inv_mul_le_iff₀ p]; linarith [add_one_le_exp (t⁻¹ * D + -t⁻¹ * x)]
  _ ≤ t * exp (t⁻¹ * D) * (v * exp (-t⁻¹ * D)) := by gcongr
  _ = _ := by rw [neg_mul, exp_neg]; field_simp

theorem laplace_le (b : Bdl I) (p : 0 < t) (hT : 0 ≤ T) : laplace t I ≤ 1 - rk I - t⁻¹ * (1 - T / t) * (ht I - h0 I ⊤ (-T)) := by
  have q := quotient b
  have i := integrable_slopes q
  have j : Integrable (fun x => max (x + -T) 0) (slopes I ⊤) := (i.add (integrable_const _)).pos_part
  have k : Integrable (fun x => t⁻¹ * (1 - T / t) * (x - max (x + -T) 0)) (slopes I ⊤) := (i.sub j).const_mul _
  have := integral_mono_ae (integrable_laplace b p) ((integrable_const 1).sub k) ((ae_slopes b).mono fun x hx => by
    obtain ⟨y, e, y0, yx, yT⟩ : ∃ y, x - max (x + -T) 0 = y ∧ 0 ≤ y ∧ y ≤ x ∧ y ≤ T := ⟨_, rfl, by grind⟩
    simp only [Pi.sub_apply, e]
    have z0 : 0 ≤ t⁻¹ * y := by positivity
    have zT : t⁻¹ * y ≤ T / t := by rw [inv_mul_eq_div]; gcongr
    calc _ ≤ (t⁻¹ * y + 1)⁻¹ := by rw [neg_mul, exp_neg]; gcongr; exact (add_one_le_exp _).trans (by gcongr)
      _ ≤ 1 - t⁻¹ * y + (t⁻¹ * y) ^ 2 := by rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith [pow_nonneg z0 3]
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left zT z0])
  rw [integral_sub' (integrable_const 1) k, integral_const_mul, integral_sub i j, integral_slopes q, ← h0_eq_integral q] at this
  exact this.trans (by simp [slopes_univ q])

theorem isBlock_neutral (n : Neutral I) (p : 0 < t) : IsBlock t 0 I :=
  ⟨I, ⟨n.1, n.1, le_rfl⟩, fun _ => id, (slopesGe_neutral n ⊥).mono (by linarith), by
    simpa [h0_top n.1] using laplace_le n.1 p le_rfl⟩

theorem IsBlock.perm (h : IsBlock t D I) (g : Equiv.Perm Site) : IsBlock t D (perm g I) := by
  obtain ⟨I', q, o, s, l⟩ := h
  exact ⟨GaussianFoundations.perm g I', ⟨by simpa using q.1, by simpa using q.2, by simpa using q.3⟩, fun S h => on_perm.2 (o _ (on_perm.1 h)),
    by simpa using s.perm (subbundle q.1) g, by simpa [laplace, ← slopes_perm g (quotient q.1)] using l⟩

theorem indep_of_on {L : Lin} [Sited L] {A B B' : L.Sub Unit} (i : Indep A B) (o : ∀ S, On S B → On S B') : Indep A B' :=
  i.imp fun _ h => ⟨h.1, o _ h.2⟩

theorem on_of_on_sup {L : Lin} [Tensor L] {A B : L.Sub Unit} {S : Set Site} (i : Indep A B) (n : B ≠ ⊤) (o : On S (A ⊔ B)) : On S A := by
  obtain ⟨U, V, u, v, d, a, b⟩ := i.exists_countable
  obtain ⟨S', l, s, o⟩ := On.exists_countable o
  obtain ⟨g, f, e⟩ := exists_copy (S := S' ∪ V) (T := U \ (S' ∪ V)) (s.union v) (u.mono Set.diff_subset) u Set.disjoint_sdiff_right
  have gB := On.fixed b fun x h => f x (.inr h)
  have gA : perm g A = A := by
    have k : perm g A ⊔ B = A ⊔ B := by simpa [gB] using On.fixed o fun x h => f x (.inl h)
    have := dist_sup_pow (gB ▸ i.perm g) i
    simpa [k, sub_eq_zero, (show rk B < 1 by simpa using rk_strictMono n.lt_top).ne'] using this
  have := On.of_copy (On.mono a (by simp)) f (e.mono_left Set.diff_subset) gA
  exact On.mono (On.inter this a) fun x h => l (h.1.resolve_right (Set.disjoint_left.1 d h.2))

theorem IsBlock.sup (h : IsBlock t D I) (h' : IsBlock t D' I') (i : Indep I I') (n : I ≠ ⊤) (n' : I' ≠ ⊤) :
    IsBlock t (D + D') (I ⊔ I') := by
  obtain ⟨B, q, o, s, l⟩ := h
  obtain ⟨B', q', o', s', l'⟩ := h'
  refine ⟨B ⊔ B', ⟨Bdl.sup q.1 q'.1, Bdl.sup q.2 q'.2, sup_le_sup q.3 q'.3⟩,
    fun S h => (On S).sup (o S (on_of_on_sup i n' h)) (o' S (on_of_on_sup i.symm n (sup_comm I I' ▸ h))),
    by simpa using s.sup s' (subbundle q.1) (subbundle q'.1), ?_⟩
  rw [laplace, RiemannRochFamily.laplace_adds (adds_quot_quot q.1 q'.1 (indep_of_on (indep_of_on i.symm o).symm o')), i.rk_sup, mul_add, exp_add]
  exact (mul_le_mul l l' (by unfold laplace; positivity) (le_trans (by unfold laplace; positivity) l)).trans_eq (by ring)

theorem eventually_isBlock (b : Bdl I) (l : D * (1 - rk I) < ht I) : ∀ᶠ t in atTop, IsBlock t D I := by
  have s := subbundle b
  obtain ⟨T, hT, T0⟩ := ((((tendsto_h0 (quotient b)).comp tendsto_neg_atTop_atBot).eventually_lt_const (sub_pos.2 l)).and
    (eventually_ge_atTop 0)).exists
  have le (t : ℝ) := ht_step_le_right s (-t)
  have lim : Tendsto (fun t => ht (step ⊥ I (-t))) atTop (𝓝 (ht I)) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => (eventually_ge_atTop 0).mono fun t p => ?_⟩
    · by_contra n
      exact ha.not_ge (bdl_and_height_le_of_tendsto ((tendsto_step_atBot s).comp tendsto_neg_atTop_atBot) tendsto_const_nhds
        ((not_eventually.1 n).mono fun t h => ⟨bundle_step s _, not_lt.1 h⟩)).2
    · nlinarith [le t, rk_mono (step_le s (-t))]
  have z : Tendsto (fun t : ℝ => T / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_gt_atTop 0, ((lim.const_sub (ht I)).add_const (D * (1 - rk I))).eventually_lt
    ((z.const_sub 1).mul (lim.sub_const (h0 I ⊤ (-T)))) (by simp only [Function.comp] at hT; linarith), z.eventually_le_const one_pos]
    with t p k k'
  have q := subquotient_step_right s (-t)
  refine ⟨_, q, fun S o => on_step s (On S).bot o _, slopesGe_step s _, (laplace_le q.1 p T0).trans ?_⟩
  have u := h0_subadd q (quotient b) (-T)
  have v : h0 (step ⊥ I (-t)) I (-T) = 0 := (slopesLe_step s _).h0_eq q (by linarith)
  rw [v, zero_add] at u
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (sub_nonneg.2 (rk_le_one I)))
  have : rk I - rk (step ⊥ I (-t)) ≤ t⁻¹ * ((1 - T / t) * (ht (step ⊥ I (-t)) - h0 (step ⊥ I (-t)) ⊤ (-T)) - D * (1 - rk I)) := by
    rw [le_inv_mul_iff₀ p]; linarith [le t, mul_le_mul_of_nonneg_left u (sub_nonneg.2 k')]
  linarith

end Maass.Descent.Counting
