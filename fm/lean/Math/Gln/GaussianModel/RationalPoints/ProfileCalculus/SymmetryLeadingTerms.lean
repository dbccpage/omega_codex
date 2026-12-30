import Gln.GaussianModel.RationalPoints.ProfileCalculus.Kernels

noncomputable section
namespace GaussianFoundations.Points.Axis
open Lin.Sub Rules Filter Topology MeasureTheory GaussianFoundations.Flow
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {c : Curve L Z} {F G : Axis c}
  {A B N X : L.Sub ι} {J : L.Sub Unit} {φ χ ψ : Z → ℝ} {d w w' ε : ℝ}

theorem symm (n : Disjoint F.sites G.sites) (h : OpenProfile ψ) : G.Γ (F.K ψ) = F.Γ (G.K (Z.adj ψ)) := by
  have t {F G : Axis c} (n : Disjoint F.sites G.sites) {ψ} (p : Profile ψ) :=
    G.tendsto_Γ (fun _ => off (F.alg_K _) (F.on_K n.subset_compl_right)) (fun i => F.K_anti (p.cut i).profile p (p.cut_le i)) (F.tendsto_cut p)
  refine tendsto_nhds_unique (t n h.1) ((t n.symm h.1.adj).congr fun i => ?_)
  rw [F.K_eq (h.1.cut i), G.K_eq (h.1.adj.cut i), ← adj_cut, ← factor_Γ, ← factor_Γ, Factor.symm n (h.2 i)]

theorem h0_swap (n : Disjoint F.sites G.sites) (h : OpenProfile ψ) (j : F.Ideal J d) (o : F.Off A) (o' : G.Off A) (l : w ≤ F.width)
    (l' : w' ≤ G.width) : F.width * h0 ⊥ (F.Γ A ⊓ (J ⊓ F.K ψ ⊓ F.T w).pow ι) w' = G.width * h0 ⊥ (A ⊓ (G.K (Z.adj ψ) ⊓ G.T w').pow ι) (w - d) := by
  have _ := j.const; have oJ := On.compl j.on n.symm
  have e := j.rk_eq (A := A ⊓ (G.K (Z.adj ψ) ⊓ G.T w').pow ι) (by in_class) .zero l
  rw [mass_zero, sub_zero] at e
  rw [← e, ← G.rk_Γ_T (by in_class) l', mul_left_comm]
  simp only [Γ_inf, Lax.map_pow, symm n h, G.Γ_const (F.const_Γ A) (by in_class), G.Γ_const j.const oJ, G.Γ_const (F.const_T w) (by in_class),
    F.Γ_const (G.const_T w') (by in_class), K_zero, inf_top_eq, pow_inf]
  congr 3; ac_rfl

variable (F) in
theorem h0_K_comass (h : OpenProfile ψ) : h0 ⊥ ((F.K ψ).pow ι) (comass ψ) = 0 := by
  obtain ⟨G, l, n⟩ := exists_wide c F.countable (comass ψ)
  have e : G.K (Z.adj ψ) ⊓ G.T (comass ψ) = ⊥ := by simpa [G.width_pos.ne'] using G.rk_K_T h.1.adj l
  simpa [e, F.width_pos.ne'] using h0_swap (ι := ι) n h F.ideal_top (Class.top _) (Class.top _) le_rfl l

theorem comass_mul_le (h : OpenProfile ψ) (b : Bdl X) (l : X ≤ (F.K ψ).pow ι) : comass ψ * rk X ≤ ht X := by
  linarith [le_h0_bot b l (comass ψ), F.h0_K_comass (ι := ι) h]

variable (c) in
theorem leading_shift (w : Within χ ψ) (h : OpenProfile ψ) : ∃ δ > 0, ∀ {F G : Axis c}, Disjoint F.sites G.sites →
    ∀ t {z β φ₁ φ₂}, Thin δ z β → Profile φ₁ → Profile φ₂ →
      G.Γ (F.K (Z.shift t ψ)) ⊓ F.K φ₁ ⊓ G.K φ₂ ≤ F.K (φ₁ + β) ⊔ G.K (φ₂ + Z.shift z (Z.adj (Z.shift t χ))) := by
  obtain ⟨a, l⟩ := w.1.3.exists_bound_of_continuousOn Z.continuous_pos.continuousOn
  obtain ⟨n, k⟩ := exists_nat_gt a
  have v : Within χ (cut n ψ) := ⟨w.1, w.2, fun z m => (w.3 z m).trans_eq (Set.indicator_of_mem (s := {z | |Z.pos z| < n}) ((l z m).trans_lt k) _).symm⟩
  obtain ⟨δ, pos, lead⟩ := Factor.leading_shift c.square v (h.2 n)
  refine ⟨δ, pos, fun {F G} d t {z β φ₁ φ₂} thin p q => ?_⟩
  have r := (w.1.shift t).adj.shift z
  have lim (F : Axis c) {φ β} (p : Profile φ) (b : IsProfile β) : Tendsto (fun i => F.factor.K (cut i φ + β)) atTop (𝓝 (F.K (φ + β))) :=
    (F.tendsto_K (fun i => ((p.cut i).add b).profile) (p.add b.profile) (by simpa [dist₁] using p.tendsto_dist₁)).congr fun i => F.K_eq ((p.cut i).add b)
  grw [F.K_anti ((h.1.cut n).shift t).profile (h.1.shift t) fun _ => h.1.cut_le n _, F.K_eq ((h.1.cut n).shift t), ← factor_Γ]
  exact le_of_tendsto_of_tendsto' ((tendsto_const_nhds.inf_nhds (F.extends_K.tendsto p)).inf_nhds (G.extends_K.tendsto q))
    ((lim F p thin.1).sup_nhds (lim G q r)) fun i => lead d t thin (p.cut i) (q.cut i)

variable (c) in
theorem leading (w : Within χ ψ) (h : OpenProfile ψ) : ∃ δ > 0, ∀ {F G : Axis c}, Disjoint F.sites G.sites →
    ∀ {z β φ₁ φ₂}, Thin δ z β → Profile φ₁ → Profile φ₂ → G.Γ (F.K ψ) ⊓ F.K φ₁ ⊓ G.K φ₂ ≤ F.K (φ₁ + β) ⊔ G.K (φ₂ + Z.shift z (Z.adj χ)) :=
  (leading_shift c w h).imp fun _ h => ⟨h.1, fun d _ _ _ _ t p q => by simpa using h.2 d 1 t p q⟩

theorem values (o : F.Off A) (p : 0 < ε) : ∃ δ > 0, ∀ z β, Thin δ z β → exc (F.Γ A) ((F.K β).pow ι ⊔ c.tr z A) ≤ ε * mass β := by
  cases isEmpty_or_nonempty ι
  · exact ⟨1, one_pos, fun _ _ t => (excess_le_rk₂ ..).trans (by simpa [SlopeBoundRulesPrice.of_isEmpty A] using mul_nonneg p.le (mass_nonneg t.1))⟩
  obtain ⟨S, cS, sub, oA⟩ := Site.exists_large ((Site.eventually_subset F.countable).and (eventually_on A))
  obtain ⟨Φ, k, n, oΦ⟩ := c.C.ample.exists_packing ι cS
  have off := On.mono oΦ (Set.compl_subset_compl.2 sub)
  have pos : (0 : ℝ) < Nat.card ι := mod_cast Nat.card_pos
  have j {κ : Type} [Finite κ] {X : L.Sub κ} (h : On S X) := On.indep_compl h oΦ
  obtain ⟨δ, q, h⟩ := F.factor.values (Class.pack c.Alg (c.alg_of_const n) o.1) (Class.pack _ off o.2) _ (div_pos p pos)
  refine ⟨δ, q, fun z β t => ?_⟩
  replace h := h (Z.shift z⁻¹ β) (by simpa using t.shift z⁻¹)
  have a := c.alg_tr z o.1
  rw [← (c.tr z⁻¹).exc_apply_apply (by in_class) (by in_class), c.tr_const (F.const_Γ A), (c.tr _).map_sup (by in_class) a, (c.tr _).map_pow (F.alg_K _),
    F.tr_K t.1.profile, c.tr_tr, mul_inv_cancel, c.tr_one, ← div_le_div_iff_of_pos_right pos, ← k.excess_pack_eq_div_card (j (by in_class)) (j (by in_class)),
    k.packs.pack_sup (j (by in_class)).base (j oA).base, k.packs.pack_pow (j (F.on_K sub)).symm, pow_unit, F.K_eq (t.1.shift _)]
  refine (excess_mono₃ ?_ le_rfl).trans (h.trans_eq (by rw [mass_shift]; ring))
  rw [factor_Γ]; refine le_trans ?_ (F.Γ.map_le ..)
  rw [Γ_inf, Γ_comap, F.Γ_const n off]; rfl

theorem of_values (o : F.Off A) (n : c.C N) (h : ∀ ε > 0, ∃ᶠ α in c.square.thin, exc N ((F.K α).pow ι ⊔ A) ≤ ε * mass α) : N ≤ F.Γ A := by
  refine sup_eq_right.1 (F.eq_of_le le_sup_right (le_of_forall_pos_le_add fun η q => ?_)).symm
  obtain ⟨b, near⟩ := exists_hp_le A F.width (half_pos q)
  obtain ⟨ε, p, small⟩ := exists_pos_mul_lt (half_pos q) (2 * Nat.card ι + 2 * F.width * |b|)
  obtain ⟨δ, pos, v⟩ := values o p
  have w := F.width_pos
  obtain ⟨α, h, d, m, l, -, jets⟩ := ((h ε p).and_eventually ((c.square.eventually_diagonal pos).and
    ((c.square.eventually_mass_le p).and (F.factor.jets w le_rfl p)))).exists
  replace h := (excess_sup_le₂ ..).trans (add_le_add h (by simpa using v 1 α d.1 : exc (F.Γ A) _ ≤ ε * mass α))
  replace n := c.C.neutral (Class.sup _ n (F.const_Γ A))
  rw [F.rk_Γ o]; generalize N ⊔ F.Γ A = N at h n
  have k : Bdl (F.K α) := F.K_eq d.1.1 ▸ F.factor.bundle_kernel_of_finite d.fin
  have k' := Bdl.pow (κ := ι) k
  rw [← F.K_eq d.1.1, factor_T, T_width, inf_top_eq, factor_width, ← mul_div_assoc, le_div_iff₀ w] at jets
  have up := (le_h0' (Bdl.sup n.1 k') le_sup_right le_rfl _).trans (SmoothingHypothesisPrice.pow c.prices ⟨k, Class.top _, le_top⟩
    (On.indep_compl (F.on_K le_rfl) o.2) (by simp) le_sup_right (by simp) b (-F.width) F.width)
  grw [excess_sup_le₂, h, excess_eq_zero₂.2 le_sup_left, rk_top, Nat.card_unique (α := Unit), Nat.cast_one] at up
  have low := comass_mul_le d.fin.1.isOpen (Bdl.inf n.1 k') inf_le_right
  have r := (F.rk_K d.1.1.profile).trans (max_eq_left (sub_nonneg.2 l))
  have s : F.width * rk N ≤ F.width * rk (N ⊓ (F.K α).pow ι) + Nat.card ι * ε := by
    linear_combination F.width * (rk_le_card (N ⊔ (F.K α).pow ι) - rk_sup_add_inf N ((F.K α).pow ι) - rk_pow (ι := ι) (F.K α)) + (Nat.card ι : ℝ) * (m - r)
  have a := d.mass_pos
  rw [d.comass] at low; refine le_of_mul_le_mul_left ?_ a
  linear_combination mass α * (s + near + small.le) + F.width * (low + up + ht_sup_add_inf n.1 k' + n.2) + (Nat.card ι : ℝ) * jets - hp b A F.width * r

end GaussianFoundations.Points.Axis
