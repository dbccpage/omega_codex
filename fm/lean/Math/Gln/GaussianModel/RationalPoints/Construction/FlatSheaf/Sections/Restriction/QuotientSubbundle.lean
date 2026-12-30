import Gln.GaussianModel.RationalPoints.Construction.Restriction.QuotientSections

noncomputable section
namespace GaussianFoundations.Points.Construction
open Filter Topology MeasureTheory Rules Lin.Sub Function Cut Finset
open scoped RealInnerProductSpace
variable {L : Lin} [World L] {ι : Type} [Finite ι] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {V : Vars c} {F : Axis c}
  {χ ψ g₀ g₁ : Z → ℝ} {D D' : Axis c → Z → ℝ} {A : L.Sub ι} {a w : ℝ}
  {E : Type*} [AddCommGroup E] [Module ℝ E] [ShiftRightModule c.spectrum E] [FiniteDimensional ℝ E] {p : ShiftEquivariantMap E (Axis c → c.spectrum.N)} {g : Form E}

theorem Cut.Moving.inf_K {v} (h : Moving V F A) (N : V.New F w) (d : V.Lifts v D) (s : c.spectrum.Divisor χ) (pos : 0 < a) (e : a + mass χ = w)
    (b : Bdl (along N D A ⊓ (F.K χ).pow ι)) : F.width * rk (along N D A ⊓ (F.K χ).pow ι) = h0 ⊥ A a ∧
      V.q A a v (c.spectrum.classOf χ) = (comass χ + V.ν D) * h0 ⊥ A a - F.width * ht (along N D A ⊓ (F.K χ).pow ι) := by
  have n : V.New F a := ⟨N.1, N.2, pos, by linarith [N.lt, s.profile.mass_nonneg]⟩
  have k := lifts_update n d s (e ▸ N.lt)
  have sh := n.sh_sections h.mov h.off h.bdl
  have le : F.Γ A ⊓ (F.T a).pow ι ≤ n.vars.amb.pow ι := by
    rw [n.newVars_ambient, Lin.Sub.pow_inf, inf_comm]; gcongr
    exact (F.Γ.mono h.le).trans (F.Γ_const (Class.pow _ (Vars.const_of_sh V.subsheaf_ambient))
      (Class.pow _ (Class.finsetInf _ fun G m => G.on_T ((V.sites_subset m).trans n.disjoint.subset_compl_right)))).le
  have r := F.rk_Γ_T ⟨Vars.alg_of_moving h.mov, h.off⟩ n.lt.le
  have ν : n.vars.ν (update D F χ) = comass χ + V.ν D := by
    rw [Vars.ν, n.vars_axes, Finset.sum_insert n.notMem, update_self, Vars.ν]
    congr! 3 with G m; exact update_of_ne (ne_of_mem_of_not_mem m n.notMem) ..
  rw [← h.ev_eq N d.fits n s.smooth e] at b ⊢
  have f := (k.fin_iff sh le).2 b
  rw [PartialRankEmbedding.rk_eq _ (Vars.moving_of_subsheaf sh), ← n.q_eq h.mov h.off h.bdl h.le f, Vars.New.q, k.deg_eq f le, ν, ← r]
  exact ⟨rfl, by ring⟩

theorem Vars.Lifts.chain_cut {x v : E} {Y : ℕ → L.Sub ι} {u : ℕ → ℝ} {m : ℕ} {ε : ℝ} {S : Set Site} {φ : c.spectrum.N} (d : V.Lifts (p x) D)
    (h : ∀ i j, i ≤ j → ∀ y, V.IsFiniteDegreeSubquotient (p y) (Y i) (Y j)) (sub : V.sites ⊆ S) (site : ∀ j, On S (Y j)) (anti : Antitone u) (e : ∀ y, V.deg (p y) (Y 0) = g y)
    (s : c.spectrum.Divisor ψ)
    (roch : Tendsto (fun a => d.fits.q (Y 0) a (p v) φ - d.fits.q (Y 0) (a - mass ψ) (p v) (φ + c.spectrum.classOf ψ)) atTop
      (𝓝 (mass ψ * g v + 2 * ⟪g.kappa x v, c.spectrum.classOf ψ⟫ + rk (Y 0) * (‖φ + c.spectrum.classOf ψ‖ ^ 2 - ‖φ‖ ^ 2))))
    (i₀ : Integrable fun z => ψ z * g₀ z) (i₁ : Integrable fun z => ψ z * g₁ z)
    (l₀ : ∀ z : Z, ∑ j ∈ range m, V.h0 (p (Probe.shift z x + v)) (Y j) (Y (j + 1)) (a * Z.exp z + 2 * φ.eval z + u (j + 1)) ≤ g₀ z)
    (l₁ : ∀ z : Z, ∑ j ∈ range m, V.h0 (p (Probe.shift z x + v)) (Y j) (Y (j + 1))
      ((a - mass ψ) * Z.exp z + 2 * (φ + c.spectrum.classOf ψ).eval z + -comass ψ + u (j + 1)) ≤ g₁ z) (pos : 0 < ε) :
    ∀ᶠ B : Pole c in comap Pole.order atTop, On Sᶜ B.B → ∀ {F w D' χ} (N : d.fits.wide.New F w), d.fits.wide.Lifts (p v) D' → c.spectrum.Divisor χ →
      c.spectrum.classOf χ = φ → Disjoint S F.sites → On F.sitesᶜ B.B → a + B.order + V.ν D + mass χ = w →
      let H (j) := along N D' (B.sheaf (V.ev D (Y 0)) (V.ev D (Y j)))
      let t (j) := comass χ + V.ν D' + u j
      let loss (m) (X : L.Sub ι) := weighted H t m X - weighted H t m (X ⊓ (F.K (χ + ψ)).pow ι)
      Bdl (H 0 ⊓ (F.K χ).pow ι) → ∀ X, Bdl X → X ≤ H m ⊓ (F.K χ).pow ι →
        2 * F.width * (loss m X - loss 0 (H 0 ⊓ (F.K χ).pow ι)) ≤ ((∫ z, ψ z * g₀ z) + ∫ z, ψ z * g₁ z) / 2 + ε := by
  have l (j) := (h j j le_rfl 0).le_ambient_pow
  have sh (j) := (h j j le_rfl 0).left.1
  have q : 0 < ε / 4 := by linarith
  have far (a : ℝ) := tendsto_atTop_add_const_left atTop a tendsto_id
  obtain ⟨ig, eg⟩ := g.integral x v s.fin
  have bound (a u : ℝ) (t : c.spectrum.N) := exists_error (x := p x) (v := p v) (b := fun z => a * Z.exp z + 2 * t.eval z + u) (sh 0) (l 0) s ig
    (fun z _ => by rw [← e, map_add, p.map_shift]) (by have := t.continuous_eval; fun_prop) (integral_affine s a t u).1 q
  have rank (a : ℝ) : Tendsto (fun r => V.h0 (p x) ⊥ (Y 0) (a + r) - (a + r) * rk (Y 0)) atTop (𝓝 (g x)) := by
    have T : Tendsto (fun r => V.h1 (p x) ⊥ (Y 0) (a + r)) atTop (𝓝 0) :=
      (GaussianFoundations.tendsto_h1 ((V.lifts _).isFiniteDegreeSubquotient_eval ⟨Class.bot _, (h 0 0 le_rfl x).left, bot_le, l 0⟩)).comp (tendsto_atTop_add_const_right _ _ (far a))
    refine (zero_add (g x) ▸ T.add_const (g x)).congr fun r => ?_
    have := h0_sub_h1 (x := p x) (Class.bot _) (sh 0) (a + r)
    rw [deg_bot, rk_bot, e] at this; linarith
  have lim := ((roch.comp (far a)).add ((rank (a - mass ψ)).const_mul (comass ψ - u 0))).add ((rank a).const_mul (u 0))
  refine eventually_comap.2 ?_
  filter_upwards [bound a (u 0) φ, bound (a - mass ψ) (-comass ψ + u 0) (φ + c.spectrum.classOf ψ),
    lim.eventually_const_lt (sub_lt_self _ q), eventually_gt_atTop (mass ψ - V.ν D - a)]
  rintro _ ⟨G₀, j₀, m₀, t₀⟩ ⟨G₁, j₁, m₁, t₁⟩ low room B rfl off F w D' χ N k f rfl dis oB ew H t loss b₀ X bX le
  have o (i j) : B.Off V (Y i) (Y j) := ⟨S, sub, site i, site j, off⟩
  have oe (j) : On F.sitesᶜ (V.ev D (Y j)) := On.mono (d.fits.on_ev (moving_of_subsheaf (sh j)) sub (site j)) dis.subset_compl_right
  have mov (j) : Moving d.fits.wide F (B.sheaf (V.ev D (Y 0)) (V.ev D (Y j))) :=
    have k := d.moving_and_subquotient_poleSheaf (h 0 j j.zero_le x) (o 0 j)
    ⟨k.1, Class.sup _ (oe 0) (Class.inf _ (oe j) (Class.pow _ oB)), k.2.2, sup_le (d.ev_le_wide (sh 0) (l 0)) (inf_le_of_left_le (d.ev_le_wide (sh j) (l j)))⟩
  let A (j) (z : Z) := d.fits.wide.ev D' (c.tr z (B.sheaf (V.ev D (Y 0)) (V.ev D (Y j))))
  have eA (j z) : A j z = _ := d.ev_pole k (o 0 j) (sh 0) (sh j) z
  have hz {i j} (l : i ≤ j) (z : Z) : V.IsFiniteDegreeSubquotient (Probe.shift z (p x) + p v) (Y i) (Y j) := by simpa using h i j l (Probe.shift z x + v)
  have sq {i j} (l : i ≤ j) (z) := ((d.graph k z).moving_and_subquotient_poleSheaf (hz l z) ((o i j).shift z)).2
  have step (j : ℕ) (z) : GaussianFoundations.IsSubbundlePair (A j z) (A (j + 1) z) := by
    rw [eA, eA]; exact ⟨(sq j.zero_le z).2, (sq (j + 1).zero_le z).2, sup_le_sup_left (inf_le_inf_right _ ((d.graph k z).isFiniteDegreeSubquotient_eval (hz j.le_succ z)).3) _⟩
  have key (z σ) : pieces (A · z) t m (σ + (B.order + V.ν D) * Z.exp z - comass χ) ≤
      V.h0 (Probe.shift z (p x) + p v) ⊥ (Y 0) (B.order * Z.exp z + (σ + u 0)) + (∑ j ∈ range m, V.h0 (p (Probe.shift z x + v)) (Y j) (Y (j + 1)) (σ + u (j + 1))) / 2 := by
    have ν : V.ν ((fun F => Z.shift z (D F)) + D') = Z.exp z * V.ν D + V.ν D' := d.ν_graph k z
    rw [sum_div]; refine add_le_add (le_of_eq ?_) (sum_le_sum fun j _ => ?_)
    · simp only [(d.graph k z).h0_bot_eq (sh 0) (l 0), eA, Pole.sheaf, sup_inf_self, ν, t]; ring_nf
    have a := ((d.graph k z).isFiniteDegreeSubquotient_eval (hz j.zero_le z)).3
    have b := ((d.graph k z).isFiniteDegreeSubquotient_eval (hz (Nat.le_add_right j 1) z)).3
    rw [map_add, p.map_shift, ← (d.graph k z).h0_pole (hz j.le_succ z) ((o _ _).shift z), mul_div_cancel_left₀ _ two_ne_zero]
    refine (h0_le_of_inf (step j z) (sq j.le_succ z) ?_ ?_ _).trans_eq (congrArg _ (by simp only [Pole.shift, ν, t]; ring))
    · rw [eA]; exact sup_le_sup_right a _
    · rw [eA, eA, Pole.sheaf, sup_inf_assoc_of_le _ a, inf_right_comm, inf_of_le_right b]; rfl
  have i {G g : Z → ℝ} (j : Integrable fun z => ψ z * G z) (i : Integrable fun z => ψ z * g z) :
      (Integrable fun z => ψ z * (G z + g z / 2)) ∧ ∫ z, ψ z * (G z + g z / 2) = (∫ z, ψ z * G z) + (∫ z, ψ z * g z) / 2 := by
    simp only [mul_add (ψ _), ← mul_div_assoc (ψ _), integral_add j (i.div_const 2), integral_div, and_true]; exact j.add (i.div_const 2)
  have μ := f.test.mass_add s.test
  have main := Room.chain (F := F) (w := w) ⟨f, s, by linarith, N.lt.le⟩ (H := H) (A := A) (m := m) (t := t) (b := 0) (fun j _ => (mov j).leads N k.fits)
    (fun z j _ => ⟨fun _ => (step j z).1, (mov j).on_graph N k.fits z⟩) (fun z j _ => (step j z).3) (fun j _ => add_le_add le_rfl (anti j.le_succ)) bX
    (le.trans inf_le_left) (by have : H m ≤ _ := (mov m).along_le N k.fits; rw [Lin.Sub.pow_inf]; order) (.inl rfl) (by simp) (by simp) (i j₀ i₀).1 (i j₁ i₁).1
    (fun z => ((key z _).trans (add_le_add (t₀ z) (div_le_div_of_nonneg_right (l₀ z) zero_le_two))).trans_eq'
      (congrArg _ (by simp only [Cut.slope, f.fin.eval_eq, ← ew, Pi.zero_apply]; ring)))
    fun z => ((key z _).trans (add_le_add ((t₁ z).trans_eq' (by rw [add_assoc _ (-comass ψ)])) (div_le_div_of_nonneg_right (l₁ z) zero_le_two))).trans_eq'
      (congrArg _ (by simp only [Cut.slope, (f.add s).fin.eval_eq, ← ew, Pi.zero_apply, μ, c.spectrum.classOf_add f.fin s.fin, f.test.comass_add s.test]; ring))
  have sub' : H 0 ⊓ (F.K χ).pow ι ⊓ (F.K (χ + ψ)).pow ι = H 0 ⊓ (F.K (χ + ψ)).pow ι := by
    rw [inf_assoc, inf_of_le_right (pow_mono (κ := ι) (F.K_anti f.profile (f.add s).profile (le_add_of_nonneg_right s.nonneg)) :)]
  have := s.profile.mass_nonneg
  obtain ⟨r₀, q₀⟩ := (mov 0).inf_K N k f (by linarith) ew b₀
  obtain ⟨r₁, q₁⟩ := (mov 0).inf_K (a := a - mass ψ + B.order + V.ν D) N k (f.add s) (by linarith) (by linarith) (sub' ▸ Bdl.inf b₀ (Bdl.pow (F.bundle_kernel (f.add s).smooth)))
  have low' : loss 0 (H 0 ⊓ (F.K χ).pow ι) = ht (H 0 ⊓ (F.K (χ + ψ)).pow ι) - ht (H 0 ⊓ (F.K χ).pow ι) + t 0 * (rk (H 0 ⊓ (F.K χ).pow ι) - rk (H 0 ⊓ (F.K (χ + ψ)).pow ι)) := by
    simp only [loss, weighted, sub', sum_range_zero]; ring
  change F.width * loss m X ≤ _ at main
  rw [low']; clear_value loss
  simp only [H, t, Pole.sheaf, sup_inf_self, ← d.h0_bot_eq (sh 0) (l 0), c.spectrum.classOf_add f.fin s.fin, f.test.comass_add s.test,
    show d.fits.wide.ν D' = V.ν D' from rfl] at r₀ r₁ q₀ q₁ ⊢
  simp only [comp_apply, id, Fits.q, ← sub_add_eq_add_sub a, norm_add_sq_real] at low
  rw [eg, (integral_affine s _ _ _).2] at m₀ m₁; rw [inner_add_left, real_inner_self_eq_norm_sq] at m₁
  rw [(i j₀ i₀).2, (i j₁ i₁).2] at main
  linear_combination 2 * main + m₀ + m₁ + 2 * low.le + 2 * q₀ - 2 * q₁ - 2 * (comass χ + V.ν D' + u 0) * (r₀ - r₁)

end GaussianFoundations.Points.Construction
