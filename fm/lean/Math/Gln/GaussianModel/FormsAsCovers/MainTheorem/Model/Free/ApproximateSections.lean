import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.Defect

noncomputable section
namespace FormsAsCovers.Summit.Model.Over
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology
open Free (defect defect_le defect_sub defect_mul defect_inv eventually_gap)

variable {P α : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {D D' R U : P → ℝ} {l : Filter α} {a b : α → Y.Fn} {x y : Y.Fn} {ε δ : ℝ}

theorem IsNearly.mono (l : ε ≤ δ) (k : D ≤ D') : Y.IsNearly ε D x → Y.IsNearly δ D' x := fun ⟨τ, m, b, n, r, e⟩ =>
  have := smul_le_smul_of_nonneg_right l X.first_nonneg
  ⟨τ, Y.tower.sec_mono this m, b, Y.tower.sec_mono (add_le_add k this) n, by linarith, e.trans l⟩

theorem hasBasis_nearby (D) : (Y.nearby D).HasBasis (0 < ·) fun ε => {a | Y.IsNearly ε D a} :=
  hasBasis_biInf_principal' (fun _ p _ q => ⟨_, lt_min p q, fun _ => .mono (min_le_left ..) le_rfl, fun _ => .mono (min_le_right ..) le_rfl⟩) ⟨1, one_pos⟩

theorem nearby_mono : Monotone Y.nearby := fun _ _ l => iInf₂_mono fun _ _ => principal_mono.2 fun _ => .mono le_rfl l

theorem nearby_sec {s : α → Y.Ring} (m : ∀ᶠ i in l, s i ∈ Y.all.sec D) : Tendsto (Y.fn <| s ·) l (Y.nearby D) :=
  (hasBasis_nearby D).tendsto_right_iff.2 fun _ p => have z := smul_nonneg p.le X.first_nonneg
    m.mono fun _ m => ⟨1, Y.all.one z, _, Y.tower.sec_mono (le_add_of_nonneg_right z) m, by simp [p.le]⟩

theorem nearby_congr (h : Tendsto a l (Y.nearby D)) (e : Tendsto (fun i => ‖a i - b i‖) l (𝓝 0)) : Tendsto b l (Y.nearby D) := by
  rw [(hasBasis_nearby D).tendsto_right_iff] at h ⊢
  intro ε p
  filter_upwards [h _ (half_pos p), e.eventually_le_const (half_pos p)] with i ⟨τ, m, β, n, r, k⟩ e
  have := smul_le_smul_of_nonneg_right (half_le_self p.le) X.first_nonneg
  refine ⟨τ, Y.tower.sec_mono this m, β, Y.tower.sec_mono (add_le_add le_rfl this) n, by linarith, ?_⟩
  grw [norm_sub_le_norm_sub_add_norm_sub _ (a i * Y.fn τ), k, ← sub_mul, rank_mul_le_left, norm_sub_rev, e, add_halves]

variable (Y) in
def Takes (ε : ℝ) (R D : P → ℝ) (a : Y.Fn) : Prop := ∃ s, ‖a - Y.fn s‖ ≤ ε ∧ defect Y s R D ≤ .ofReal ε

namespace Takes

theorem nonneg : Y.Takes ε R D x → 0 ≤ ε := fun ⟨_, l, _⟩ => (norm_nonneg _).trans l

theorem mono (l : ε ≤ δ) : Y.Takes ε R D x → Y.Takes δ R D x := fun ⟨s, a, b⟩ => ⟨s, a.trans l, by grw [b, l]⟩

theorem congr (l : ‖y - x‖ ≤ δ) : Y.Takes ε R D x → Y.Takes (δ + ε) R D y := fun ⟨s, a, b⟩ =>
  ⟨s, by grw [norm_sub_le_norm_sub_add_norm_sub _ x, l, a], by grw [b, ← l, ← norm_nonneg, zero_add]⟩

theorem sub (h : Y.Takes ε R D x) (k : Y.Takes δ R D y) : Y.Takes (ε + δ) R D (x - y) := have ⟨s, a, b⟩ := h; have ⟨t, c, e⟩ := k
  ⟨s - t, by grw [map_sub, sub_sub_sub_comm, norm_sub_le, a, c], by grw [defect_sub, b, e, ENNReal.ofReal_add h.nonneg k.nonneg]⟩

theorem mul (h : Y.Takes ε D D' x) (k : Y.Takes δ R D y) : Y.Takes (ε + δ) R D' (x * y) := have ⟨s, a, b⟩ := h; have ⟨t, c, e⟩ := k
  ⟨s * t, by grw [map_mul, rank_mul_sub_le, a, c], by grw [defect_mul _ _ _ D, b, e, ENNReal.ofReal_add h.nonneg k.nonneg, add_comm]⟩

theorem inv (c : IsConvex R) (h : Y.Takes ε R R x) (l : ‖x * y - 1‖ ≤ δ) : Y.Takes (2 * (ε + δ)) R R y := by
  have ⟨s, a, b⟩ := h
  obtain ⟨γ, r, σ, e⟩ := Free.exists_unit s
  refine ⟨↑σ⁻¹, ?_, ?_⟩
  · rw [← rank_unit_mul (σ.isUnit.map Y.fn), mul_sub, ← map_mul, σ.mul_inv, map_one, e, map_add, fn_const]
    grw [norm_sub_le_norm_sub_add_norm_sub _ (x * y), ← sub_mul, rank_mul_le_left, add_sub_right_comm, norm_add_le, norm_sub_rev, OpHom.rank_map]
    linarith [norm_sub_norm_le x (Y.fn s), norm_le_insert (x * y) 1, rank_mul_le_left x y, norm_one (α := Y.Fn)]
  · grw [defect_inv c, e, ← sub_neg_eq_add, defect_sub, b, defect_le (neg_mem (Free.const_mem Y γ)), zero_add, Rk.self, add_zero]
    exact ENNReal.ofReal_le_ofReal (by linarith [h.nonneg, norm_nonneg (x * y - 1)])

theorem fraction (c : IsConvex D) (r : IsConvex R) (big : 0 < X.vol R) (h : Y.Takes (min (X.vol R * ε) ε) R D x) :
    ∃ τ ∈ Y.all.sec R, ∃ b ∈ Y.all.sec D, 1 - ε ≤ ‖Y.fn τ‖ ∧ ‖x * Y.fn τ - Y.fn b‖ ≤ ε := by
  have ⟨s, a, k⟩ := h
  obtain ⟨τ, m, b, n, l, e⟩ := Free.exists_fraction (s := s) (g := 1) c r big (h.nonneg.trans (min_le_right ..)) <| by
    rw [map_one, Module.End.one_eq_id, Submodule.map_id]; exact k.trans (by grw [min_le_left])
  exact ⟨τ, m, b, n, l, by grw [← one_mul b, ← e, map_mul, ← sub_mul, rank_mul_le_left, a, min_le_right]⟩

end Takes

variable (Y) in
theorem eventually_takes (c : IsConvex D) (r : IsConvex R) (p : 0 < ε) :
    ∃ δ > 0, ∀ D', IsConvex D' → (∀ p, D' p ≤ D p + δ * X.weak p) → ∀ᶠ x in Y.nearby D', Y.Takes ε R (D + R) x := by
  obtain ⟨η, z, le⟩ := exists_pos_mul_lt p 7
  obtain ⟨δ, g, g', q⟩ := ((eventually_gap Y (Divisors.add_mem c r) z).and ((eventually_gap Y r z).and self_mem_nhdsWithin)).exists
  obtain ⟨M, pos, w⟩ := X.exists_le_weak X.isConvex_first
  obtain ⟨t, t0, t1, t2⟩ : ∃ t > 0, t ≤ η ∧ t ≤ δ / 2 / M := ⟨min η (δ / 2 / M), by positivity, by simp⟩
  have f : IsConvex (t • X.first) := Divisors.smul_mem t0.le X.isConvex_first
  have small p : t * X.first p ≤ δ / 2 * X.weak p := by have := X.weak_pos p; grw [le_abs_self (X.first p), w, t2]; field_simp; rfl
  refine ⟨_, half_pos q, fun D' c' l => mem_of_superset ((hasBasis_nearby D').mem_of_mem t0) fun x ⟨τ, m, b, n, k, e⟩ => ?_⟩
  have A : Y.Takes η R (D + R) (Y.fn b) := ⟨b, by simp [z.le], (defect_le n ..).trans
    (g _ (Divisors.add_mem (Divisors.add_mem c' f) r) fun p => by dsimp; linarith [l p, small p])⟩
  have B : Y.Takes η R R (Y.fn τ) := ⟨τ, by simp [z.le], (defect_le m ..).trans
    (g' _ (Divisors.add_mem f r) fun p => by dsimp; linarith [small p, mul_pos q (X.weak_pos p)])⟩
  obtain ⟨y, reg⟩ := OpField.regular (Y.fn τ)
  have i : ‖Y.fn τ * y - 1‖ ≤ η := by rw [norm_sub_rev, rank_one_sub (by rw [← mul_assoc, reg]), rank_mul_quasi reg]; linarith
  refine ((A.mul (B.inv r i)).congr (δ := η + t) ?_).mono (by linarith)
  grw [show x - Y.fn b * y = (x * Y.fn τ - Y.fn b) * y - x * (Y.fn τ * y - 1) by noncomm_ring, norm_sub_le, rank_mul_le_left _ y, rank_mul_le_right, e, i, add_comm]

theorem tendsto_nearby (c : IsConvex D) : Tendsto a l (Y.nearby D) ↔ ∀ R, IsConvex R → ∀ ε > 0, ∀ᶠ i in l, Y.Takes ε R (D + R) (a i) := by
  refine ⟨fun h R r ε p => ?_, fun h => (hasBasis_nearby D).tendsto_right_iff.2 fun ε p => ?_⟩
  · obtain ⟨δ, q, k⟩ := eventually_takes Y c r p
    exact h.eventually (k D c fun p => le_add_of_nonneg_right (mul_pos q (X.weak_pos p)).le)
  have f : IsConvex (ε • X.first) := Divisors.smul_mem p.le X.isConvex_first
  have big : 0 < X.vol (ε • X.first) := by rw [Free.vol_smul X X.isConvex_first p.le]; exact mul_pos (pow_pos p d) X.vol_first
  exact (h _ f _ (lt_min (mul_pos big p) p)).mono fun _ => Takes.fraction (Divisors.add_mem c f) f big

theorem nearby_sub (c : IsConvex D) (h : Tendsto a l (Y.nearby D)) (k : Tendsto b l (Y.nearby D)) : Tendsto (a - b) l (Y.nearby D) := by
  rw [tendsto_nearby c] at *
  exact fun R r ε p => ((h R r _ (half_pos p)).and (k R r _ (half_pos p))).mono fun _ h => add_halves ε ▸ h.1.sub h.2

theorem nearby_mul (c : IsConvex D) (c' : IsConvex D') (h : Tendsto a l (Y.nearby D)) (k : Tendsto b l (Y.nearby D')) :
    Tendsto (a * b) l (Y.nearby (D + D')) := (tendsto_nearby (Divisors.add_mem c c')).2 fun R r ε p =>
  (((tendsto_nearby c).1 h _ (Divisors.add_mem c' r) _ (half_pos p)).and ((tendsto_nearby c').1 k R r _ (half_pos p))).mono fun _ h =>
    add_halves ε ▸ add_assoc D D' R ▸ h.1.mul h.2

theorem nearby_inv (h : Tendsto a l (Y.nearby 0)) (e : Tendsto (fun i => ‖a i * b i - 1‖) l (𝓝 0)) : Tendsto b l (Y.nearby 0) := by
  simp only [tendsto_nearby (Divisors.unit_mem (zero_mem (units P))), zero_add] at h ⊢
  exact fun R r ε p => ((h R r (ε / 4) (by positivity)).and (e.eventually_le_const (u := ε / 4) (by positivity))).mono fun _ h => (h.1.inv r h.2).mono (by linarith)

theorem exists_mem_nearby (c : IsConvex D) {V} (m : V ∈ Y.nearby D) : ∃ δ > 0, ∀ D', IsConvex D' → (∀ p, D' p ≤ D p + δ * X.weak p) → V ∈ Y.nearby D' := by
  obtain ⟨ε, p, sub⟩ := (hasBasis_nearby D).mem_iff.1 m
  have f : IsConvex (ε • X.first) := Divisors.smul_mem p.le X.isConvex_first
  have big : 0 < X.vol (ε • X.first) := by rw [Free.vol_smul X X.isConvex_first p.le]; exact mul_pos (pow_pos p d) X.vol_first
  obtain ⟨δ, q, k⟩ := eventually_takes Y c f (lt_min (mul_pos big p) p)
  exact ⟨δ, q, fun D' c' l => (k D' c' l).mono fun _ h => sub (h.fraction (Divisors.add_mem c f) f big)⟩

theorem nearby_of_weak (c : IsConvex D) {s : α → Y.Ring}
    (h : ∀ δ > 0, ∀ᶠ i in l, ∃ D', IsConvex D' ∧ (∀ p, D' p ≤ D p + δ * X.weak p) ∧ s i ∈ Y.all.sec D') : Tendsto (Y.fn <| s ·) l (Y.nearby D) := fun _ m =>
  let ⟨δ, p, k⟩ := exists_mem_nearby c m
  (h δ p).mono fun i ⟨D', c', l, m⟩ => nearby_sec (l := pure i) (s := s) m (k D' c' l)

theorem eventually_fraction (c : IsConvex D) (u : IsConvex U) (big : 0 < X.vol U) (p : 0 < ε) :
    ∀ᶠ a in Y.nearby D, ∃ τ ∈ Y.all.sec U, ∃ b ∈ Y.all.sec (D + U), 1 - ε ≤ ‖Y.fn τ‖ ∧ ‖a * Y.fn τ - Y.fn b‖ ≤ ε :=
  ((tendsto_nearby c).1 tendsto_id U u _ (lt_min (mul_pos big p) p)).mono fun _ => Takes.fraction (Divisors.add_mem c u) u big

theorem eventually_fraction' (c : IsConvex D) (u : IsConvex U) (big : 0 < X.vol U) (p : 0 < ε) : ∃ δ > 0, ∀ᶠ a in Y.nearby D, ∀ D', IsConvex D' →
    (∀ p, |D' p - D p| ≤ δ * X.weak p) → ∃ τ ∈ Y.all.sec U, ∃ b ∈ Y.all.sec (D' + U), 1 - ε ≤ ‖Y.fn τ‖ ∧ ‖a * Y.fn τ - Y.fn b‖ ≤ ε := by
  have z := half_pos (lt_min (mul_pos big p) p)
  obtain ⟨δ, g, q⟩ := ((Free.eventually_gap' Y (Divisors.add_mem c u) z).and self_mem_nhdsWithin).exists
  refine ⟨δ, q, ((tendsto_nearby c).1 tendsto_id U u _ z).mono fun a ⟨s, l, k⟩ D' c' w => Takes.fraction (Divisors.add_mem c' u) u big ⟨s, l.trans (by linarith), ?_⟩⟩
  rw [← add_halves (min ..), ENNReal.ofReal_add z.le z.le]
  exact (Rk.triangle ..).trans (add_le_add k (g _ (Divisors.add_mem c' u) (by simpa using w)))

theorem nearby_of_fractions (c : IsConvex D) (h : ∀ U ∈ Y.nearby 0, ∀ V ∈ Y.nearby D, ∀ ε > 0, ∀ᶠ i in l, ∃ σ ∈ U, ∃ β ∈ V, ∃ r,
    ‖σ * r - 1‖ ≤ ε ∧ (‖a i - β * r‖ ≤ ε ∨ ‖a i - r * β‖ ≤ ε)) : Tendsto a l (Y.nearby D) := (tendsto_nearby c).2 fun R r ε p => by
  obtain ⟨η, z, le⟩ := exists_pos_mul_lt p 6
  have zero := (tendsto_nearby (Y := Y) (Divisors.unit_mem (zero_mem (units P)))).1 tendsto_id
  have dr := Divisors.add_mem c r
  simp only [zero_add] at zero
  filter_upwards [h _ ((zero R r η z).and (zero _ dr η z)) _ ((tendsto_nearby c).1 tendsto_id R r η z) η z] with i ⟨σ, u, β, v, y, e, k⟩
  exact k.elim (fun k => ((Takes.mul v (u.1.inv r e)).congr k).mono (by linarith)) fun k => (((u.2.inv dr e).mul v).congr k).mono (by linarith)

theorem eventually_mem_nearby (c : IsConvex D) (u : IsConvex U) {V} (m : V ∈ Y.nearby D) : ∀ᶠ t : ℝ in 𝓝[>] 0, V ∈ Y.nearby (D + t • U) := by
  obtain ⟨⟨δ, p, k⟩, M, q, w⟩ := And.intro (exists_mem_nearby c m) (X.exists_le_weak u)
  filter_upwards [Ioo_mem_nhdsGT (div_pos p q)] with t ⟨z, l⟩
  refine k _ (Divisors.add_mem c (Divisors.smul_mem z.le u)) fun p => add_le_add le_rfl (?_ : t * U p ≤ _)
  have := X.weak_pos p
  grw [le_abs_self (U p), w, l]; field_simp; rfl

theorem exists_annihilator (c : IsConvex D) (u : IsConvex U) (big : 0 < X.vol U) (p : 0 < ε) :
    ∃ η > 0, ∀ b ∈ Y.all.sec D, ‖Y.fn b‖ ≤ η → ∃ τ ∈ Y.all.sec U, 1 - ε ≤ ‖Y.fn τ‖ ∧ b * τ = 0 := by
  obtain ⟨η, q, l⟩ := exists_pos_mul_lt (mul_pos big p) (X.vol (D + U))
  refine ⟨η, q, fun b m k => ?_⟩
  have := Free.vol_nonneg X (Divisors.add_mem c u)
  obtain ⟨τ, m, _, -, l, e⟩ := Free.exists_fraction (s := b) (g := 0) u u big p.le (by grw [map_zero, Submodule.map_zero, Free.Rk_map_le c u m, k, l])
  exact ⟨τ, m, l, e.trans (zero_mul _)⟩

theorem exists_completion (u : IsConvex U) {τ} (_ : τ ∈ Y.all.sec U) :
    ∃ z ∈ Y.all.sec U, ∃ c, ‖UltraPower.mk late c‖ ≤ 1 - ‖Y.fn τ‖ ∧ IsUnit (τ + z * Y.const c) := by
  obtain ⟨z, m, i, -⟩ := Free.exists_scalar Y u
  obtain ⟨s, rfl⟩ := i.dvd (a := τ)
  obtain ⟨c, l, k⟩ := Free.exists_unit s
  exact ⟨z, m, c, by rwa [map_mul, rank_unit_mul (i.map _)], mul_add z .. ▸ i.mul k⟩

end FormsAsCovers.Summit.Model.Over
