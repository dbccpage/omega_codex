import Gln.GaussianModel.RankTwo.TameSystems.GaussianFlags.IteratedSumClass
import Gln.GaussianModel.RankTwo.TameSystems.GaussianFlags.Rescaling

namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Varieties Gauss MeasureTheory

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω (Fin 2)} {x y : GaussianFoundations.Flag (Ω.Sub Unit)} {X Y G : Ω.Sub Unit} {d : ℕ} {ρ ε : ℝ}

section
variable (s : IsStack V.const x 0 1 X) (b : x.LawSupportedIn (Set.Icc 0 1)) (f : V.Subsheaf X)
include s b f

theorem IsStack.chern_copySum (c : IsCopySum x d y) (p : 0 < d) (g : IsStack V.const y 0 d G) :
    V.Subsheaf G ∧ ‖V.family.chern (fun _ => G) - V.family.chern fun _ => X‖ = 0 := by
  have q : (0 : ℝ) < d := by positivity
  have h := s.hasClass_copySum b f c p
  have k := g.hasClass q (c.lawSupportedIn_of_isCopySum b) (h.stack q g).1
  have e α := (k.integrates α).unique (h.integrates α) fun _ => rfl
  simp only [map_smul, smul_right_inj q.ne'] at e
  exact ⟨(h.stack q g).1, NumLe.antisymm (fun α _ => (e α).le) fun α _ => (e α).ge⟩

theorem IsStack.height_gauss_le (r : 0 < ρ) (p : 0 < d) (g : IsGauss V.const x d ρ G) :
    V.Subsheaf G ∧ ∀ α : V.family.Cl, (∀ Y, 0 ≤ height α Y) → 2 * ρ / √d * height α G ≤ height α X := by
  obtain ⟨y, c, g⟩ := g
  have h := s.hasClass_copySum b f c p
  obtain ⟨m, e⟩ := h.stack (by linarith [show 0 < ρ * √d by positivity]) g
  refine ⟨m, fun α a => le_of_mul_le_mul_left ?_ (show (0 : ℝ) < d by positivity)⟩
  have := (e α).trans_le (window_le (h.integrates α) (.of_forall fun _ => a _) (window_nonneg _ r.le d))
  rw [map_smul, ← height, smul_eq_mul] at this
  linear_combination this + 2 * ρ * height α G * Real.div_sqrt (x := d)

theorem IsStack.chern_gauss_le (r : 0 < ρ) (p : 0 < d) (g : IsGauss V.const x d ρ G) :
    V.Subsheaf G ∧ (2 * ρ / √d) • V.family.chern (fun _ => G) ≼ V.family.chern fun _ => X :=
  (s.height_gauss_le b f r p g).imp_right fun h α a => (map_smul ..).trans_le (h α (height_nonneg a))

theorem IsStack.chern_gauss (e : 0 < ε) : ∀ᶠ ρ : ℝ in atTop, ∀ d > 0, ∀ G, IsGauss V.const x d ρ G →
    V.Subsheaf G ∧ ‖(2 * ρ / √d) • V.family.chern (fun _ => G) - V.family.chern fun _ => X‖ ≤ ε := by
  have F := (s.hasClass_one b f).field
  filter_upwards [eventually_gt_atTop 0, eventually_all.2 fun i => s.eventually_window (V.height i) b F (f.2 i) (half_pos e)] with ρ r w d p G g
  obtain ⟨m, l⟩ := s.height_gauss_le b f r p g
  have deg i : ht ((V.height i).emb X) - ε / 2 ≤ 2 * ρ / √d * ht ((V.height i).emb G) := by
    obtain ⟨y, c, g⟩ := g
    obtain ⟨Λ, l, w⟩ := ((eventually_ge_atTop 0).and (w i)).exists
    have l : 0 ≤ Λ * √d := by positivity
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < d by positivity)
    linear_combination w d p y c - g.tilt_eq (V.height i) (c.mem F) l + 2 * ρ * √d * tiltHt_le_ht l (m.2 i) - 2 * ρ * ht ((V.height i).emb G) * Real.div_sqrt (x := d)
  have dot (α : V.family.Cl) : V.family.dot α (V.family.chern (fun _ => X) - (2 * ρ / √d) • V.family.chern fun _ => G) = height α X - 2 * ρ / √d * height α G := by
    simp [height]
  refine ⟨m, le_of_sq_le_sq ?_ e.le⟩
  rw [norm_sub_rev, length_sq, dot, dot]
  refine (sub_le_self _ (sub_nonneg.2 (l _ fun Y => ?_))).trans (pow_le_pow_left₀ (sub_nonneg.2 (l _ (height_nonneg (by simp)))) ?_ 2)
  · rw [height, dot_comm, dot]; exact sub_nonneg.2 (l _ (height_nonneg (nef_chern _)))
  · simp only [height_rulings, f, m, Fin.sum_univ_two]; linarith [deg 0, deg 1]

theorem IsStack.tail_gauss_uniform (e : 0 < ε) : ∀ᶠ τ : ℝ in atTop, ∀ ρ > 0, ∀ d > 0, ∀ G, IsGauss V.const x d ρ G →
    ∀ i, ht ((V.height i).emb G) ≤ tiltHt (τ * √d) ((V.height i).emb G) + ε * √d / ρ := by
  obtain ⟨R, big, w⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun i => s.eventually_window (V.height i) b (s.hasClass_one b f).field (f.2 i) e)).exists
  filter_upwards [eventually_ge_atTop 0, eventually_all.2 w] with τ t w ρ r d p G ⟨y, c, g⟩ i
  have l : 0 ≤ τ * √d := by positivity
  have q : 0 < ρ * √d := by positivity
  have h := s.hasClass_copySum b f c p
  obtain ⟨m, k⟩ := h.stack (by linarith) g
  have T : Flag.Integrates _ _ := ⟨h.integrable_tilt i l, rfl⟩
  have H := h.integrates (V.family.ruling (i - 1))
  have lo := (w i d p y c).trans (window_le T (.of_forall fun _ => tiltHt_nonneg l _) (window_nonneg _ big d))
  have hi := window_le (H.sub T) ((h.tilt_le i l).mono fun _ => sub_nonneg.2) (window_nonneg (d * x.mean) r.le d)
  rw [intervalIntegral.integral_sub H.integrable.intervalIntegrable T.integrable.intervalIntegrable, ← k, ← g.tilt_eq _ h.field l, map_smul, ← height,
    height_ruling m, height_ruling f, smul_eq_mul] at hi
  have : ρ * √d * (ε * √d / ρ) = d * ε := by field_simp; simp
  exact le_of_mul_le_mul_left (by linarith [show 0 ≤ d * ε by positivity]) q

theorem IsStack.tail_gauss (r : 0 < ρ) (e : 0 < ε) : ∀ᶠ τ : ℝ in atTop, ∀ d > 0, ∀ G, IsGauss V.const x d ρ G →
    V.Subsheaf G ∧ ∀ i, ht ((V.height i).emb G) ≤ tiltHt (τ * √d) ((V.height i).emb G) + ε * √d :=
  (s.tail_gauss_uniform b f (mul_pos e r)).mono fun _ h d p G g => ⟨(s.chern_gauss_le b f r p g).1, fun i => (h ρ r d p G g i).trans_eq (by field_simp)⟩

theorem IsStack.converges_gauss (e : 0 < ε) : ∀ᶠ ρ : ℝ in atTop, ∀ (u d : ℕ → ℕ) (G : ℕ → Ω.Sub Unit), ∀ Λ > 0,
    Tendsto (fun n => √(d n) / u n) V.family.𝒰 (𝓝 Λ) → (∀ᶠ n in V.family.𝒰, IsGauss V.const x (d n) ρ (G n)) → letI 𝓖 := V.family.scale u
      𝓖.Subsheaf G ∧ 𝓖.Converges (quot G) ∧ ∀ (N : Sys Ω) (w : ℝ), V.family.Rational (fun _ => N) → V.family.chern (fun _ => X) = w • V.family.cls (fun _ => N) →
        ‖(2 * ρ / Λ) • 𝓖.chern G - w • 𝓖.cls fun n => N ^ u n‖ ≤ ε := by
  filter_upwards [s.chern_gauss b f e, eventually_ge_atTop 128] with ρ h r u d G Λ l t g
  have r0 : 0 < ρ := by positivity
  have all : ∀ᶠ n in V.family.𝒰, 0 < u n ∧ 0 < d n ∧ √(d n) ≤ 2 * Λ * u n ∧ IsGauss V.const x (d n) ρ (G n) ∧ V.Subsheaf (G n) ∧ 1 / 4 ≤ 1 - rk (G n) := by
    filter_upwards [g, t.eventually_const_lt l, t.eventually_le_const (lt_two_mul_self l)] with n g lo hi
    have p : 0 < u n := Nat.pos_of_ne_zero fun z => by simp [z] at lo
    have q : 0 < d n := Nat.pos_of_ne_zero fun z => by simp [z] at lo
    exact ⟨p, q, (div_le_iff₀ (by positivity)).1 hi, g, (h _ q _ g).1, by
      linarith [(abs_le.1 (g.abs_rk_sub_le (ε := 1 / 8) b q (by norm_num) (by norm_num) (by linarith))).2]⟩
  have c : (V.family.scale u).Converges (quot G) := by
    refine converges_of_tail (C := 4 * Λ * height V.family.rulings X / ρ)
      (all.mono fun n ⟨p, q, v, g, m, k⟩ => ⟨p, (family m).rational (by simp; linarith), fun i => ?_⟩) fun i ε e => ?_
    · have a := (s.height_gauss_le b f r0 q g).2 V.family.rulings (height_nonneg (by simp))
      have z := height_nonneg V.family.nef_rulings X
      have := (nef_chern (𝓕 := V.family) fun _ => G n).degree_le_total i
      rw [(family m).degree_family, ht_fixed m, ← height] at this
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at a
      rw [div_mul_eq_mul_div, le_div_iff₀ r0]
      linear_combination 2 * a + 4 * ρ * this + 2 * height V.family.rulings X * v + 4 * ρ * mul_le_mul_of_nonneg_right k (deg_nonneg (𝓕 := V.family) (fun _ => sys ⊤ (G n)) i)
    obtain ⟨τ, z, h⟩ := ((eventually_ge_atTop 0).and (s.tail_gauss b f r0 (show 0 < ε / (8 * Λ) by positivity))).exists
    refine ⟨⌈τ * (2 * Λ)⌉₊, all.mono fun n ⟨p, q, v, g, m, k⟩ => ?_⟩
    have := (h _ q _ g).2 i
    grw [tiltHt_mono (Λ' := ⌈τ * (2 * Λ)⌉₊ * u n) (by positivity) (by grw [v, ← Nat.le_ceil, ← mul_assoc]), v, ht_fixed m, tilt_fixed m.1 i (by positivity),
      show ε / (8 * Λ) * (2 * Λ * u n) = 1 / 4 * (ε * u n) by field_simp; ring, k, ← mul_add] at this
    exact le_of_mul_le_mul_left this (by linarith)
  refine ⟨⟨all.mono fun _ h => h.2.2.2.2.1.1, fun _ => c.rational⟩, c, fun N w n k => ?_⟩
  rw [chern, smul_smul]
  refine length_le c n ((tendsto_const_nhds.div t l.ne').mul (tendsto_corank (𝓕 := V.family.scale u) G)) (all.mono fun n ⟨p, q, _, g, _⟩ => ⟨p, ?_⟩)
  have := (h _ q _ g).2
  rw [k, chern, smul_smul, corank_fixed] at this
  rwa [show ((fun _ => 2 * ρ) / fun n => √(d n) / u n : ℕ → ℝ) n * (1 - rk (G n)) / u n = 2 * ρ / √(d n) * (1 - rk (G n)) by dsimp; field_simp]

theorem IsStack.chern_gauss_scale (e : 0 < ε) : ∀ᶠ ρ : ℝ in atTop, ∀ (u d : ℕ → ℕ) (G : ℕ → Ω.Sub Unit), ∀ Λ > 0,
    Tendsto (fun n => √(d n) / u n) V.family.𝒰 (𝓝 Λ) → (∀ᶠ n in V.family.𝒰, IsGauss V.const x (d n) ρ (G n)) → letI 𝓖 := V.family.scale u
      𝓖.Subsheaf G ∧ ‖(2 * ρ / Λ) • 𝓖.chern G - (1 - rk X) • 𝓖.cls fun n => sys ⊤ X ^ u n‖ ≤ ε := by
  filter_upwards [s.converges_gauss b f e] with ρ h u d G Λ l t g
  obtain ⟨m, -, h⟩ := h u d G Λ l t g
  obtain z | z := (rk_le_one X).eq_or_lt
  · exact ⟨m, by simpa only [z, sub_self, zero_smul] using h 1 0 .one (by simp [chern, z])⟩
  · exact ⟨m, h _ _ ((family f).rational (by simpa)) (by rw [chern, corank_fixed])⟩

end

theorem exists_gauss_near {N : Sys Ω} (n : V.family.Rational fun _ => N) (e : 0 < ε) : ∃ Y, V.Subsheaf Y ∧ ∀ᶠ Λ : ℕ in atTop,
    ∀ (u : ℕ → ℕ) (G : ℕ → Ω.Sub Unit), (∀ᶠ n in V.family.𝒰, 0 < u n ∧ IsGauss V.const (.ind Y) ((Λ * u n) ^ 2) (Λ * N.rank) (G n)) →
      letI 𝓖 := V.family.scale u
      (∀ᶠ n in V.family.𝒰, rk (G n) ≤ 2 / 3) ∧ 𝓖.Rational (quot G) ∧ ‖𝓖.cls (quot G) - 𝓖.cls fun n => N ^ u n‖ ≤ ε := by
  obtain ⟨Y, y, k⟩ := exists_chern_eq n
  have r : 0 < N.rank := n.over.exists.choose_spec.pos
  obtain ⟨δ, p, l⟩ := Degree.exists_small (fun δ => max (12 * δ) ((2 + 8 * ‖V.family.cls fun _ => N‖) * δ / ε)) (b := 1) (by simp)
  rw [max_lt_iff, div_lt_one e] at l
  refine ⟨Y, y, ?_⟩
  filter_upwards [eventually_gt_atTop 0, (tendsto_natCast_atTop_atTop.atTop_mul_const r).eventually
    (((isStack_ind V.packings Y).converges_gauss (lawSupportedIn_ind₂ Y) y (mul_pos r p)).and (eventually_ge_atTop (2 / δ ^ 2)))] with Λ q ⟨h, big⟩ u G g
  obtain ⟨-, c, h⟩ := h u (fun n => (Λ * u n) ^ 2) G Λ (by positivity) (tendsto_const_nhds.congr' (g.mono fun n h => by
    dsimp only; rw [Nat.cast_pow, Real.sqrt_sq (by positivity)]; simp [h.1.ne'])) (g.mono fun _ h => h.2)
  have half := g.mono fun n ⟨_, g⟩ => abs_le.1 (g.abs_rk_sub_le (lawSupportedIn_ind₂ Y) (by positivity) p (by linarith) ((div_le_iff₀ (by positivity)).1 big))
  refine ⟨half.mono fun _ h => by linarith, c.rational, ?_⟩
  have γ : (V.family.scale u).corank G ∈ Set.Icc (1 / 2 - 2 * δ) (1 / 2 + 2 * δ) := lim_mem _ (half.mono fun _ h => ⟨by linarith, by linarith⟩)
  have D := length_le (ε := ‖V.family.cls fun _ => N‖) (w := 1) (c := 0) c n tendsto_const_nhds (g.mono fun _ h => ⟨h.1, by simp⟩)
  specialize h N _ n k
  rw [zero_smul, one_smul, zero_sub, norm_neg] at D
  rw [chern, smul_smul, show 2 * (Λ * N.rank) / Λ = N.rank * 2 by field_simp, mul_assoc, mul_smul, ← smul_sub, norm_smul_of_nonneg r.le, mul_le_mul_iff_right₀ r] at h
  generalize (V.family.scale u).corank G = t, (V.family.scale u).cls (quot G) = ξ, ((V.family.scale u).cls fun n => N ^ u n) = η at *
  have a : ‖1 - 2 * t‖ ≤ 4 * δ := by rw [Real.norm_eq_abs]; grind
  have := norm_add_le ((2 * t) • ξ - η) ((1 - 2 * t) • η)
  grw [h, norm_smul, a, D, show (2 * t) • ξ - η + (1 - 2 * t) • η = (2 * t) • (ξ - η) by module, norm_smul_of_nonneg (by grind)] at this
  nlinarith [γ.1, norm_nonneg (ξ - η)]

end Maass
