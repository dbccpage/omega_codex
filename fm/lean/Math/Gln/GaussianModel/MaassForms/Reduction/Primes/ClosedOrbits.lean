import Gln.GaussianModel.Foundations.Orbits.IndependentConditions
import Gln.GaussianModel.MaassForms.RichFields.RichSubfields

noncomputable section
namespace Maass.Reduction.Primes
open GaussianFoundations GaussianFoundations.Curve GaussianFoundations.Orbits GaussianFoundations.Places GaussianFoundations.Sheaf Lin.Sub MeasureTheory Filter Topology Metric
variable {Z : Flow} {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] (c : GaussianFoundations.Curve L Z) [MovingDivisors c] [Graphs c]
  {ι : Type} [Finite ι] {X Y : L.Sub ι} {ε δ : ℝ}

theorem exists_witness (e : c.Expr X) (y : c.C Y) (oX : On c.σ.sitesᶜ X) (oY : On c.σ.sitesᶜ Y) (top : X ⊔ Y = ⊤) (pos : 0 < ε) :
    ∃ u M, ∃ δ > 0, ∀ k : ℕ, ∃ E : L.Sub (Fin k × ι), Neutral E ∧ exc ⊤ E ≤ M ∧ ∀ v s Θ, IsCompact Θ → Θ ⊆ ball s δ → volume.real Θ ≤ k →
      volume.real Θ * (exc ⊤ (val v (c.tr (u * s) X) ⊔ val v Y) - ε) ≤ c.conditions (c.place v) E 1 Θ := by
  obtain ⟨r, δ, d, h⟩ := c.high_translates e oX one_pos pos
  specialize h (Z.real r) (by simp)
  use Z.real r
  replace top := congrArg (c.tr (Z.real r) ·) top
  simp only [PHom.map_sup _ (c.alg_of_expr e) (c.alg_of_const y), c.tr_const y, PHom.map_top] at top
  replace e := c.expr_tr (Z.real r) e
  replace oX := c.on_tr (Z.real r) oX
  simp only [← c.tr_tr]
  generalize c.tr (Z.real r) X = X at *
  have a := c.alg_of_expr e
  refine ⟨H1 ⊥ (sheaf X) 0, δ, d, fun k => ?_⟩
  have g := c.σ.const_Γ k (sheaf X)
  have n : Neutral (Y.right (Fin k)) := Neutral.right (c.C.neutral y)
  refine ⟨_, Neutral.sup (c.C.neutral g) n, ?_, fun v s Θ cpt sub l => ?_⟩
  · have := c.σ.generation_mod 1 y oY (c.σ.dom_sheaf (c.reg_of_alg a) oX) le_rfl k.cast_nonneg le_rfl
    rw [show ∀ G : L.Sub (Fin k × ι), G.map (.right _ 1) = G by intro G; ext; simp] at this
    simp [c.isBundle_of_expr e, exc, top] at this ⊢
    linarith
  have m := compact_slide s⁻¹ cpt
  have b := c.alg_K k (bar 1 (slide s⁻¹ Θ))
  specialize h _ m.measurableSet (fun σ m => by rw [mem_ball, ← dist_mul_right _ _ s]; simpa using sub m) k
  rw [← bar, ← (c.tr s).exc_apply_apply (c.alg_of_const g) (by in_class), c.tr_const g, PHom.map_sup _ (c.Alg.left b) (c.Alg.right a), PHom.map_left _ b,
    PHom.map_right _ a, ← c.K_shift (isProfile_bar zero_le_one m), ← bar_slide, volume_slide, show slide s (slide s⁻¹ Θ) = Θ by ext; simp [slide]] at h
  replace h := ((val v).excess_spec_le ..).trans h
  rw [val_left_sup_right v (On.indep_compl (c.on_K _ _) (c.on_tr _ oX))] at h
  have cork := c.exc_top_K_eq_integral (k := k) (isProfile_bar zero_le_one cpt) (by rwa [integral_bar cpt.measurableSet, one_mul])
  have prod := rk_left_sup_right (On.indep_compl (on_val v (c.on_K k (bar 1 Θ))) ((On _).sup (on_val v (c.on_tr s oX)) (on_val v oY)))
  rw [integral_bar cpt.measurableSet, one_mul, Orbits.excess_top₂] at cork
  rw [Spec.rk_eq, cork, right_sup] at prod
  rw [conditions, place_apply, place_apply, val_sup v (c.C.neutral g) n, Lax.map_right, Orbits.excess_top₂, Orbits.excess_top₂, Nat.card_prod, Nat.cast_mul]
  generalize (val v (c.K k (bar 1 Θ))).left ι = K, (val v (c.tr s X)).right (Fin k) = A, (val v Y).right (Fin k) = B, val v (c.σ.Γ k (sheaf X)) = G at *
  have := excess_sup_right_le G (K ⊔ A) (B ⊔ K)
  rw [show K ⊔ A ⊔ (B ⊔ K) = K ⊔ (A ⊔ B) by order, ← sup_assoc G] at this
  linarith [rk_le_rk_add_excess (G ⊔ B ⊔ K) (K ⊔ (A ⊔ B))]

variable (Z) in
theorem exists_cell (d : 0 < δ) : ∃ V > 0, ∀ τ : Z, 2 ≤ Z.pos τ → ∀ s ∈ domain τ, ∃ Θ, IsCompact Θ ∧ Θ ⊆ ball s δ ∧ Θ ⊆ domain τ ∧ volume.real Θ = V := by
  obtain ⟨r, pos, l⟩ := exists_pos_mul_lt (lt_min d one_pos) 3
  rw [lt_min_iff] at l
  refine ⟨volume.real (closedBall (1 : Z) r), ENNReal.toReal_pos (measure_closedBall_pos _ _ pos).ne' measure_closedBall_lt_top.ne, fun τ two s ⟨lo, hi⟩ => ?_⟩
  obtain ⟨t, near, lo, hi⟩ : ∃ t, |t| = 2 * r ∧ r ≤ Z.pos s + t ∧ Z.pos s + t + r < Z.pos τ := by
    obtain h | h := le_total (Z.pos s) 1
    exacts [⟨2 * r, by simp [pos.le], by linarith, by linarith⟩, ⟨-(2 * r), by simp [pos.le], by linarith, by linarith⟩]
  refine ⟨_, isCompact_closedBall (s * Z.real t) r, closedBall_subset_ball' ?_, fun z m => ?_, ?_⟩
  · have := (dist_mul_left s _ _).trans (Z.dist_real t 0)
    simp only [Z.real_zero, mul_one, sub_zero] at this
    linarith
  · have := abs_le.1 ((Z.abs_pos_sub_le _ _).trans m)
    rw [Z.pos_mul, Z.pos_real] at this
    constructor <;> linarith
  · rw [Measure.real, ← measure_preimage_mul _ (s * Z.real t), preimage_mul_left_closedBall, inv_mul_cancel, Measure.real]

theorem eventually_fills [Fibres c] (e : c.Expr X) (y : c.C Y) (top : X ⊔ Y = ⊤) (pos : 0 < ε) :
    ∀ᶠ ℓ in atTop, ∀ v : c.Periodic, Z.pos v.period = ℓ → ∀ s, exc ⊤ (val v.place (c.tr s X) ⊔ val v.place Y) ≤ ε := by
  wlog o : On c.σ.sitesᶜ X ∧ On c.σ.sitesᶜ Y generalizing X Y
  · obtain ⟨g, -, o⟩ := exists_perm_off_family c.σ.countable (X := fun _ : Empty => X) nofun fun b => cond b X Y
    refine (this (Constants.expr_perm g e) (c.const_perm (g := g) |>.2 y) (by rw [← Hom.map_sup, top]; simp) ⟨o true, o false⟩).mono fun _ h v l s => ?_
    have := h v l s
    rwa [c.tr_perm, val_perm, val_perm, ← Hom.map_sup, Orbits.excess_top₂, Emb.rk_eq, ← Orbits.excess_top₂] at this
  obtain ⟨u, M, δ, d, h⟩ := exists_witness c e y o.1 o.2 top (half_pos pos)
  obtain ⟨V, V₀, cell⟩ := exists_cell Z d
  obtain ⟨n, big⟩ := exists_lt_nsmul (mul_pos V₀ (half_pos pos)) (M + Nat.card ι)
  by_contra bad
  obtain ⟨I, sub, rfl⟩ := (frequently_cofinite_iff_infinite.1
    (((not_eventually.1 bad).and_eventually (eventually_ge_atTop 2)).filter_mono atTop_le_cofinite)).exists_subset_card_eq n
  have (ℓ : I) : ∃ (v : c.Periodic) (s Θ : _), Z.pos v.period = ℓ ∧ ε < exc ⊤ (val v.place (c.tr (u * s) X) ⊔ val v.place Y) ∧
      IsCompact Θ ∧ Θ ⊆ ball s δ ∧ Θ ⊆ domain v.period ∧ volume.real Θ = V := by
    obtain ⟨bad, two⟩ := sub ℓ.2
    push Not at bad
    obtain ⟨v, l, s, drop⟩ := bad
    obtain ⟨n, m, -⟩ := existsUnique_domain v.pos (u⁻¹ * s)
    refine ⟨v, _, (cell _ (l ▸ two) _ m).imp fun _ h => ⟨l, ?_, h⟩⟩
    rwa [mul_assoc, mul_inv_cancel_left, c.val_tr_mul (v.stab_eq ▸ Subgroup.zpow_mem_zpowers _ _)]
  choose v s Θ len drop cpt near inside vol using this
  have ne i : (Θ i).Nonempty := nonempty_of_measureReal_ne_zero ((vol i).trans_ne V₀.ne')
  obtain ⟨k, sum, l⟩ := ((Periodic.sum_conditions_le .univ v (fun i _ j _ e => Subtype.ext <| by
    obtain ⟨g, e⟩ := isConj_iff.1 (Periodic.isConj e)
    simp [← len, ← e]) one_pos (fun i => ⟨Unit, fun _ => Θ i, fun _ => (ne i).some, fun _ => cpt i, fun _ => (ne i).some_mem, fun _ => inside i,
      Subsingleton.pairwise⟩) one_pos).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop V)).exists
  obtain ⟨E, const, bound, h⟩ := h k
  have := (Finset.card_nsmul_le_sum _ _ (V * (ε / 2)) fun i _ => by
    have := h (v i).place _ _ (cpt i) (near i) ((vol i).trans_le l)
    rw [vol] at this
    simp only [Finset.univ_unique, Finset.sum_singleton]
    nlinarith [drop i]).trans (sum ι E const)
  rw [Finset.card_univ, Fintype.card_coe] at this
  linarith

end Maass.Reduction.Primes
