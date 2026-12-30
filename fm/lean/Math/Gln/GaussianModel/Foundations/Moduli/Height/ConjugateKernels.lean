import Gln.GaussianModel.Foundations.Moduli.Height.Sections

noncomputable section
namespace GaussianFoundations.Moduli.Height
open Lin.Sub Galois Topology Sheaf Rules Set MeasureTheory GaussianFoundations.Flow Places
open Filter (Tendsto atTop)
variable {L : Lin} [World L] [Sheaves L] [Places L] (c : SmoothCurve L) {X Y C : L.Sub Unit} {h δ r ε : ℝ}

theorem mul_corank_le (F : Rules.Factor c.square) (x : c.C X) (p : 0 ≤ h) (n : ℕ) (wide : 4 * n * h ≤ F.width) :
    n * (1 - rk (X ⊔ F.K (scaledIntervalIndicator h (-2) 2))) ≤ 1 - rk (X ⊔ F.K (scaledIntervalIndicator h (-2) (4 * n - 2))) := by
  have prof {a b} : IsProfile (scaledIntervalIndicator h a b) := isProfile_scaledIntervalIndicator p
  induction n with
  | zero => simp [rk_le_one]
  | succ n ih =>
    have n₀ := n.cast_nonneg (α := ℝ)
    push_cast at wide ⊢
    have sup := scaledIntervalIndicator_sup (a := -2) (b := 4 * n - 2) (d := 4 * (n + 1) - 2) p (by linarith) (by linarith)
    have top := F.K_inf prof prof (by rw [sup, mass_scaledIntervalIndicator] <;> linarith)
    have same : rk (X ⊔ F.K (scaledIntervalIndicator h (4 * n - 2) (4 * (n + 1) - 2))) = rk (X ⊔ F.K (scaledIntervalIndicator h (-2) 2)) := by
      rw [← c.rk_tr (line.real (4 * n)) (X ⊔ F.K (scaledIntervalIndicator h (-2) 2)), (c.tr _).map_sup (c.alg_of_const x) (F.alg_K _), c.tr_const x,
        show c.tr _ _ = _ from F.tr_K prof _]
      congr 3; ext; simp only [Flow.shift, scaledIntervalIndicator_apply, pos_mul, pos_inv, pos_real]; grind
    rw [scaledIntervalIndicator_inf p, F.K_zero] at top
    rw [← sup, F.K_sup prof prof]
    specialize ih (by linarith)
    generalize F.K (scaledIntervalIndicator h (-2) (4 * n - 2)) = A at *; generalize F.K (scaledIntervalIndicator h (4 * n - 2) _) = B at *
    have := rk_sup_add_inf (X ⊔ A) (X ⊔ B)
    rw [← sup_sup_distrib_left, ← top] at this
    simp at this; linarith [rk_mono (sup_inf_le (a := X) (b := A) (c := B))]

theorem exists_pair (n : ℕ) : ∃ δ ∈ Ioc 0 1, ∃ Y Y' : L.Sub Unit, Off c Y ∧ c.Alg Y' ∧ On c.σ.sitesᶜ Y' ∧ rk Y' < 1 ∧
    (∀ k, sections c k Y ≤ c.K k (scaledIntervalIndicator δ 0 δ) ⊔ Y'.pow _) ∧ ∀ X, c.C X → n * (1 - rk (X ⊔ Y)) ≤ 1 - rk X := by
  obtain ⟨ψ, bump, prof, cont, adj, pos, supp⟩ := c.square.exists_bump one_pos
  obtain ⟨h, bound⟩ := cont.bddAbove_range_of_hasCompactSupport prof.compact
  replace bound (z) : ψ z ≤ h := bound ⟨z, rfl⟩
  have h₀ : 0 ≤ h := pos.le.trans (bound 1)
  obtain ⟨F, wide, d⟩ := c.square.exists_factor c.σ.countable (4 * n * h)
  have off φ : On c.σ.sitesᶜ (F.K φ) := On.compl (F.on_K φ) d
  have o : Off c (F.K ψ) :=
    ⟨F.alg_K ψ, F.subbundle_K_of_elementary (by simpa using Square.Elementary.bump 1 bump prof cont adj one_pos), off ψ⟩
  obtain ⟨δ, m, thin⟩ : ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ z : line, |line.pos z| ≤ δ → δ + (line.exp z)⁻¹ * δ ≤ ψ z := by
    have : ∀ᶠ x : ℝ × line in 𝓝 (0, 1), x.1 + line.exp x.2⁻¹ * x.1 < ψ x.2 := ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)
    obtain ⟨r, p, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 this
    exact ⟨min r 1, by simpa, fun z l => by
      simpa using (@h (min r 1, z) (by simp [Prod.dist_eq, line.dist_eq, abs_of_pos (lt_min p one_pos), l.trans (min_le_left ..)])).le⟩
  have α : IsProfile (scaledIntervalIndicator δ 0 δ) := isProfile_scaledIntervalIndicator m.1.le
  refine ⟨δ, m, F.K ψ, F.K (scaledIntervalIndicator δ 0 δ), o, F.alg_K _, off _, ?_, fun k => ?_, fun X x => ?_⟩
  · refine lt_of_mul_lt_mul_left ?_ F.width_pos.le
    simp [F.rk_K α, mass_scaledIntervalIndicator m.1.le, F.width_pos, m.1]
  · have fits : Fits c.square.box ψ (scaledIntervalIndicator δ 0 δ) (scaledIntervalIndicator δ 0 δ) := fun z u => by
      simp only [scaledIntervalIndicator_apply, pos_mul]
      split_ifs <;> try simp
      exact c.square.box_le (thin z (by grind)) le_rfl le_rfl (c.smooth m.1.le (mul_pos (inv_pos.2 (line.exp_pos z)) m.1).le)
    obtain ⟨y, len, value, l⟩ := ((F.len_box prof α α fits (F.reg_K ψ) o.bdl (F.on_K ψ) le_rfl).and
      (F.val_K.and ((c.eventually_exc_sections_le_excMod o.alg (F.alg_K (scaledIntervalIndicator δ 0 δ)) o.bdl o.on (off _) α k).comap Subtype.val))).exists
    rw [← (value _ α).2] at len; rw [← excess_sections, ← c.square_graph y α] at l
    exact excess_eq_zero₂.1 ((l.trans len).antisymm (exc_nonneg ..))
  · have : F.K (scaledIntervalIndicator h (-2) 2) ≤ F.K ψ := F.K_anti prof (isProfile_scaledIntervalIndicator h₀) fun z => by
      have := supp z; have := bound z
      simp only [line.dist_eq, pos_one, scaledIntervalIndicator_apply] at *; grind
    grw [← this, mul_corank_le c F x h₀ n wide, ← le_sup_left]

theorem exists_special (a : c.Alg C) (o : On c.σ.sitesᶜ C) : ∃ X, c.C X ∧ On c.σ.sitesᶜ X ∧ rk X = rk C ∧
    ∀ (k) (D : L.Sub (Fin k)), c.C D → rk (X.pow _ ⊔ D) ≤ rk (C.pow _ ⊔ D) := by
  obtain ⟨y, pure, dom⟩ := (c.frequently_pure.and_eventually (c.eventually_dom a)).exists
  obtain ⟨v, s, -, pure⟩ := nonempty_of_measure_ne_zero pure
  have r : rk (y (c.tr s C)) = rk C := by simp [dom]
  refine ⟨_, y.const _, y.on (c.on_tr s o), r, fun k D d => ?_⟩
  have := (val v).dist_le (C.pow _) D
  rw [Lax.map_pow, pure.val_eq dom, ← Lax.map_pow, c.dist_val_const v (Class.pow _ (y.const _)) d] at this
  simp only [rk_sup_eq_dist, rk_pow, r]; linarith

theorem exists_remainder (y : Off c Y) (a : c.Alg C) (o : On c.σ.sitesᶜ C) (h : ∀ X, c.C X → rk X = rk C → 1 - rk (X ⊔ Y) < r) (pos : 0 < ε)
    {w k : ℕ} (l : w ≤ k) :
    ∃ Q, c.C Q ∧ On c.σ.sitesᶜ Q ∧ rk Q ≤ r ∧ exc ⊤ (sections c k Y ⊔ (C ⊔ Q).pow _ ⊔ map (.widen l) ⊤) ≤ h1 ⊥ Y w + ε := by
  obtain ⟨X, x, oX, rX, special⟩ := exists_special c a o
  obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt pos (k - w : ℝ)
  obtain ⟨Q, q, inf, sup⟩ := SubField.complement c.consts_le c.hasPackings c.swaps_field (X := X ⊔ Y) (c.Alg.sup (c.alg_of_const x) y.alg)
    (lt_min pos (sub_pos.2 (h X x rX)))
  obtain ⟨g, e, oQ⟩ := exists_perm_off c.σ.countable ((On _).sup oX y.on) Q
  rw [← (perm g).rk_eq, Hom.map_inf, e, le_min_iff] at inf; rw [← (perm g).excess_hom_eq, Hom.map_sup, e, le_min_iff] at sup
  replace q := c.C.perm g q
  generalize perm g Q = Q at *
  refine ⟨Q, q, oQ, by linarith [rk_sup_add_inf (X ⊔ Y) Q, rk_le_one (X ⊔ Y ⊔ Q)], ?_⟩
  have gen := c.σ.generation_mod 1 (c.C.sup x q) ((On _).sup oX oQ) y.dom w.cast_nonneg (Nat.cast_le.2 l) (le_refl (k : ℝ))
  have one (U : L.Sub (Fin k × Unit)) : U.map (Mat.right _ 1) = U := by ext; simp
  rw [one, Sections.Γw_self, ← excess_sections, sat_sheaf y.bdl, H1_bot_sheaf y.bdl, Lin.Sub.map_one, exc, exc,
    rk_sup_pow (On.indep_compl (c.σ.on_T ..) ((On _).sup oX oQ)), c.σ.rk_T w.cast_nonneg (Nat.cast_le.2 l)] at gen
  have special := special k (sections c k Y ⊔ Q.pow _ ⊔ c.σ.T k w) (c.C.sup (c.C.sup (const_sections c k Y) (c.C.pow q)) (c.σ.const_T ..))
  replace sup := mul_le_mul_of_nonneg_left sup.1 (sub_nonneg.2 (Nat.cast_le (α := ℝ).2 l))
  rw [← c.σ.T_nat l]
  simp only [exc, Lax.map_top, top_sup_eq, rk_top, Nat.card_fin, Nat.card_unique, Nat.cast_one, pow_sup] at gen sup ⊢
  simp only [sup_assoc, sup_comm, sup_left_comm] at gen sup special ⊢
  linarith

variable {Ω : Lin} [Tensor Ω]

theorem exists_conjugate_kernels_le (j : SitedFieldEmbedding L Ω) {N : SubField Ω} (le : c.field.image j ≤ N) (swaps : (c.consts.image j).Swaps N) {G : Type} [Fintype G]
    (i : G → PartialFieldEmb c.field Ω) (mem : ∀ g {X : L.Sub Unit}, c.Alg X → N (i g X))
    (const : ∀ g {ι : Type} [Finite ι] {X : L.Sub ι}, c.C X → i g X = j X)
    (core : ∀ X : L.Sub Unit, c.Alg X → ∃ H, c.Alg H ∧ j H = inter (i · X)) {P : L.Sub Unit → Prop}
    (dense : ∀ X, c.Alg X → On c.σ.sitesᶜ X → ∀ ε > 0, ∃ C, P C ∧ c.Alg C ∧ On c.σ.sitesᶜ C ∧ dist X C < ε) :
    ∃ δ ∈ Ioc 0 1, ∃ (C : L.Sub Unit) (n : ℕ), P C ∧ ∀ (p : ℝ → Gauge Ω) (k : ℝ → ℕ), Tendsto k atTop atTop →
      (∀ ξ {ι : Type} [Finite ι] {X : L.Sub ι}, c.C X → p ξ (j X) = 0) →
      (∀ g {ι : Type} [Finite ι] {X : L.Sub ι}, c.Alg X → Tendsto (p · (i g X)) atTop (𝓝 0)) →
      ∀ ε > 0, ∀ g, ∀ᶠ ξ in atTop, p ξ (i g (c.K (k ξ) (scaledIntervalIndicator δ 0 δ))) ≤ n * (k ξ * p ξ (j C)) + ε := by
  obtain ⟨δ, m, Y, Y', y, alg, off, proper, incl, generic⟩ := exists_pair c (8 * (Nat.card G + 1))
  obtain ⟨H, h, eH⟩ := core Y' alg
  have on g {S} {ι : Type} [Finite ι] {X : L.Sub ι} (a : c.Alg X) : On S X → On S (i g X) := fun ⟨T, l, t, e⟩ =>
    ⟨T, l, t, fun π f => by rw [← (i g).map_perm π a, e π f]⟩
  have rY g : rk (i g Y') = rk Y' := (i g).rk_eq alg
  have large : 1 - rk H ≤ Nat.card G * (1 - rk Y') := by
    simpa [← eH, exc, rY, inter_eq_inf fun _ : G => (⊤ : Ω.Sub Unit), mul_sub] using excess_inter_le_sum (fun _ => ⊤) (i · Y')
  obtain ⟨C, good, a, o, near⟩ := dense H h (j.on_iff.1 (eH ▸ Class.inter _ (on · alg off))) ((1 - rk Y') / 4) (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_ge (2 / (1 - rk Y'))
  rw [div_le_iff₀ (by linarith)] at hn
  refine ⟨δ, m, C, 2 * n, good, fun p k wide free lim e pos g => ?_⟩
  obtain ⟨ε, pos, small⟩ := exists_pos_mul_lt pos (n * 3 : ℝ)
  obtain ⟨w, hw⟩ := ((tendsto_h1 ⟨Bdl.bot, y.bdl, bot_le⟩).eventually_le_const pos).natCast_atTop.exists
  filter_upwards [wide.eventually_ge_atTop w,
    ((lim g (c.alg_K w (scaledIntervalIndicator δ 0 δ))).add ((lim g alg).const_mul (w : ℝ))).eventually_le_const (u := ε) (by simpa)] with ξ l fixed
  specialize @free ξ
  generalize p ξ = p, k ξ = k at *
  obtain ⟨Q, q, oQ, rQ, rem⟩ := exists_remainder c (r := (1 - rk Y') / 4) y a o (fun X x r => by
    have := generic X x; have := (Nat.card G).cast_nonneg (α := ℝ)
    push_cast at *; nlinarith [(abs_le.1 (abs_rk_sub_le H C)).2]) pos l
  have oC := j.on ((On _).sup o oQ)
  have cost : p (j (C ⊔ Q)) ≤ p (j C) := by simpa [free q] using p.sup (j C) (j Q)
  have cancel := p.cancel (X := i g (c.K k (scaledIntervalIndicator δ 0 δ))) (H := i g Y' ⊔ j (C ⊔ Q)) (n := n) (((SubField.gc j).monotone_l c.consts_le).trans le)
    (c.hasPackings.image j) swaps (fun ⟨_, x, e⟩ => e ▸ free x) (N.sup (mem g alg) (le ⟨_, c.Alg.sup a (c.alg_of_const q), rfl⟩))
    (On.indep_compl (on g (c.alg_K k _) (c.on_K k _)) ((On _).sup (on g alg off) oC)) (by
      have := (excess_mono₃ (le_refl (j (C ⊔ Q))) (eH ▸ inter_le _ g : j H ≤ i g Y')).trans_eq (j.excess_hom_eq ..)
      rw [exc, rY, sup_comm] at this
      have : (1 - rk Y') / 2 ≤ 1 - rk (i g Y' ⊔ j (C ⊔ Q)) := by linarith [excess_sup_le₂ C Q H, excess_le_rk₂ Q H, excess_le_dist₂ C H, dist_comm C H]
      grw [← this]; linarith)
  have incl := (i g).mono (c.alg_of_const (const_sections c k Y)) (c.Alg.sup (c.alg_K k _) (c.Alg.pow alg)) (incl k)
  rw [(i g).map_sup (c.alg_K k _) (c.Alg.pow alg), (i g).map_pow alg, const g (const_sections c k Y)] at incl
  have divide := p.divide (.widen l) (sup_le_sup_right incl ((j (C ⊔ Q)).pow _))
  rw [← j.excess_hom_eq, Lax.map_top, Hom.map_sup, Hom.map_sup, Lax.map_pow, Hom.map_map, Lax.map_top] at rem
  rw [sup_assoc, ← pow_sup, comap_sup_pow (On.indep_compl (on g (c.alg_K k _) (c.on_K k _)) ((On _).sup (on g alg off) oC)),
    ← (i g).map_comap _ (c.alg_K k _), c.comap_widen_K] at divide
  grw [cancel, divide, rem, p.sup, p.sup, free (const_sections c k Y), p.pow, p.pow, p.sup (i g Y'), cost]
  calc _ ≤ n * (2 * (k * p (j C)) + 3 * ε) := by
        gcongr n * ?_; linarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 l) (p.nonneg (j C))]
    _ ≤ _ := by push_cast; linarith

end GaussianFoundations.Moduli.Height
