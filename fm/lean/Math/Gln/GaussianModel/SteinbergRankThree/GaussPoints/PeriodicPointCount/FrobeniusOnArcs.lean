import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.Kernel

noncomputable section
namespace SteinbergRankThree.Gauss.Count
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Separation.Tubes

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} (𝓜 : Model W σ)

structure Path where
  L : Lin
  [tensor : Tensor L]
  [valued : ValuedField L]
  (x y : Galois.Point 𝓜.Fn L)
  const {X : 𝓜.Fn.Sub Unit} : 𝓜.v.const X → y X = x X
  flat (X Y : 𝓜.Fn.Sub Unit) : exc (y X) (y Y) ≤ exc (red (y X)) (red (y Y))

attribute [instance] Path.tensor Path.valued

def soundPaths : Filter (Path 𝓜) := atTop.lift' fun t => {π | ∃ s ∈ t, ∀ φ, 𝓜.v.Keeps s fun X => π.y (𝓜.act φ X)}

variable (W) in
def large : Filter (centre W) := comap (Z.exp ·.1.1.1) atTop

variable {𝓜} {R : 𝓜.S.Laws} {X : 𝓜.Fn.Sub Unit} {ε θ θ' : ℝ}

namespace Path
variable (π : Path 𝓜)

def far (X : 𝓜.Fn.Sub Unit) (θ : ℝ) : ℝ := excMod θ (π.y X) (π.x X)

def gap (X : 𝓜.Fn.Sub Unit) : ℝ := exc (red (π.y X)) (red (π.x X))

abbrev move (φ : W.pairs) : Path 𝓜 where
  L := π.L
  x := π.x.comp (𝓜.act φ).toPoint
  y := π.y.comp (𝓜.act φ).toPoint
  const c := π.const (const_act 𝓜 φ c)
  flat _ _ := π.flat ..

@[simp] theorem far_move (φ X) : (π.move φ).far X = π.far (𝓜.act φ X) := rfl

theorem far_mono (X) (p : 0 < θ) (l : θ ≤ θ') : π.far X θ ≤ π.far X θ' := excMod_mono _ _ l

theorem far_swap (X) (p : 0 < θ) : excMod θ (π.x X) (π.y X) = π.far X θ := by simp [far, excMod_swap (π.y X) _ p]

end Path

theorem eventually_keeps {P : Finset (𝓜.Fn.Sub Unit) × ℕ → Prop} (h : ∀ᶠ t in atTop, P t) :
    ∀ᶠ π in soundPaths 𝓜, ∃ t, P t ∧ ∀ φ, 𝓜.Sound t (π.y <| 𝓜.act φ ·) (π.x <| 𝓜.act φ ·) :=
  mem_of_superset (mem_lift' h) fun π ⟨t, p, k⟩ => ⟨t, p, fun φ => ⟨(π.move φ).y.isValue, (π.move φ).x.isValue,
    fun X => (π.move φ).const (𝓜.const_eq ▸ ⟨X, trivial, rfl⟩), fun χ => by simpa only [𝓜.act.mul_apply] using k (χ * φ)⟩⟩

theorem eventually_isPair {P : Finset (𝓜.Fn.Sub Unit) × ℕ → Prop} (h : ∀ᶠ t in atTop, P t) :
    ∀ᶠ π in soundPaths 𝓜, ∃ t, P t ∧ ∀ φ, 𝓜.v.IsPair t (π.y <| 𝓜.act φ ·) (π.x <| 𝓜.act φ ·) :=
  (eventually_keeps h).mono fun π ⟨t, p, k⟩ => ⟨t, p, fun φ => ⟨(k φ).left, (k φ).right, (π.move φ).const, by simpa using (k φ).keeps 1⟩⟩

variable (R) in
def near : Filter (Path 𝓜) := soundPaths 𝓜 ⊓ comap (fun π (X : contactElements R) => π.gap X) (𝓝 0)

theorem eventually_gap (s : X ∈ contactElements R) (e : 0 < ε) : ∀ᶠ π in near R, π.gap X ≤ ε :=
  (tendsto_pi_nhds.1 (tendsto_inf_right tendsto_comap : Tendsto (fun π (X : contactElements R) => π.gap X) (near R) (𝓝 0)) ⟨X, s⟩).eventually_le_const e

namespace Kernel
variable (k : Kernel R)

theorem exists_translate (s : X ∈ contactElements R) (e : 0 < ε) : ∃ c > 0, ∀ᶠ π in soundPaths 𝓜, ∀ φ, ∀ θ > 0, π.far (𝓜.act φ k.B) θ ≤ k.a / 2 →
    ∃ u ∈ k.O, excMod (c * θ) (π.y (𝓜.act φ (tr 𝓜 u X))) (π.x (𝓜.act φ X)) ≤ ε := by
  obtain ⟨c, pos, h⟩ := k.gap (isCompact_singleton (x := X)) (by simpa) e
  exact ⟨c, pos, (eventually_isPair h).mono fun π ⟨t, h, p⟩ φ θ q l => by simpa using h _ _ _ (p φ) θ q l⟩

theorem deep (g) (s : X ∈ contactElements R) (e : 0 < ε) :
    ∃ c > 0, ∀ᶠ π in soundPaths 𝓜, ∀ θ > 0, π.far (tr 𝓜 g k.B) θ ≤ k.a / 2 → π.far X (c * θ) ≤ π.gap X + ε := by
  obtain ⟨c, pos, h⟩ := k.exists_translate (tr_mem_slim s g⁻¹) (half_pos e)
  refine ⟨c, pos, h.mono fun π h θ p l => ?_⟩
  obtain ⟨u, -, h⟩ := h (translation W g) θ p l
  change excMod _ (π.y (tr 𝓜 g _)) (π.x (tr 𝓜 g _)) ≤ _ at h
  rw [Action.apply_inv_apply] at h
  have r : rk (tr 𝓜 g (tr 𝓜 u (tr 𝓜 g⁻¹ X))) = rk X := by simp
  generalize tr 𝓜 g (tr 𝓜 u (tr 𝓜 g⁻¹ X)) = Y at h r
  have q := mul_pos pos p
  have swap := excess_swap₂ (red (π.y Y)) (red (π.x X))
  simp only [red.rk_eq, π.x.rk_eq, π.y.rk_eq] at swap
  unfold Path.far Path.gap
  linarith [excMod_triangle (π.y X) (π.y Y) (π.x X) q, reducedExcess_le_excess (π.y X) (π.y Y) q, π.flat X Y,
    excess_triangle₄ (red (π.y X)) (red (π.x X)) (red (π.y Y)), red_le_excMod (π.y Y) (π.x X) q]

theorem contracts {O} (t : 𝓜.Tubes k.B k.a O) (n : ℕ) (e : 0 < ε) :
    ∀ᶠ q in near R ×ˢ large W, ∀ θ > 0, q.1.far k.B θ ≤ k.a / 2 → q.1.far (𝓜.act q.2 k.B) (2 ^ (n + 1) * θ) ≤ ε := by
  have step {ε} (e : 0 < ε) : ∃ δ > 0, ∃ M > 0, ∀ᶠ π in near R, ∀ (φ) (τ : centre W), M ≤ Z.exp τ.1.1.1 → π.gap (𝓜.act φ k.B) ≤ δ → ∀ θ > 0,
      π.far (𝓜.act φ k.B) θ ≤ k.a / 2 → π.far (𝓜.act (τ * φ) k.B) (2 * θ) ≤ ε := by
    obtain ⟨δ, d, h⟩ := t.contracts e
    classical
    obtain ⟨t, h⟩ := h.exists
    refine ⟨δ, d, t.2 + 1, by positivity, ((eventually_keeps (eventually_ge_atTop t)).filter_mono inf_le_left).mono fun π ⟨s, l, p⟩ φ τ m => ?_⟩
    rw [𝓜.act.mul_apply]
    have v (χ) : 𝓜.v.IsValue fun X => π.y (𝓜.act φ (𝓜.act χ X)) := ((π.move φ).move χ).y.isValue
    exact h _ _ _ { p φ with keeps χ := (Surface.Var.IsPair.anti ⟨v χ, v χ, fun _ => rfl, (p φ).keeps χ⟩ l).keeps } τ τ.2 (by linarith)
  induction n generalizing ε with
  | zero =>
    obtain ⟨δ, d, M, -, h⟩ := step e
    filter_upwards [(h.and (eventually_gap k.isSlim d)).prod_mk (tendsto_comap.eventually_ge_atTop M : ∀ᶠ φ in large W, _)] with q ⟨⟨h, g⟩, m⟩
    simpa using h 1 q.2 m (by simpa)
  | succ n ih =>
    obtain ⟨δ, d, M, m, h⟩ := step e
    obtain ⟨τ, rfl⟩ := exists_centre W m
    have t : Tendsto (τ⁻¹ * ·) (large W) (large W) := tendsto_comap_iff.2 <| by
      simpa [Function.comp_def, large] using (tendsto_comap (f := fun φ : centre W => Z.exp φ.1.1.1)).const_mul_atTop (inv_pos.2 m)
    filter_upwards [h.prod_inl _, (tendsto_id.prodMap t).eventually (ih (lt_min d (half_pos k.pos)))] with q h i θ p l
    obtain ⟨a, b⟩ := le_min_iff.1 (i θ p l)
    simpa [pow_succ' _ (n + 1), mul_assoc] using h _ τ le_rfl ((red_le_excMod ..).trans a) _ (by positivity) b

theorem frozen (g) (s : X ∈ contactElements R) (e : 0 < ε) (C : ℝ) : ∀ᶠ q in near R ×ˢ large W, ∀ θ > 0, q.1.far (tr 𝓜 g k.B) θ ≤ k.a / 2 →
    ∀ s ∈ Set.Ioc 0 (C * θ), q.1.far (𝓜.act q.2 X) s ≤ ε := by
  obtain ⟨k', -, fine, -, O, t⟩ := exists_kernel R (eventually_dist_tr X (half_pos e)) 0
  obtain ⟨c, pos, h⟩ := k'.exists_translate s (half_pos e)
  have quarter := half_pos (half_pos k'.pos)
  obtain ⟨d, pd, deep⟩ := k.deep g k'.isSlim quarter
  obtain ⟨n, big⟩ := pow_unbounded_of_one_lt (C / (2 * c * d)) (one_lt_two (α := ℝ))
  rw [div_lt_iff₀ (by positivity)] at big
  filter_upwards [k'.contracts t n (half_pos k'.pos), ((eventually_gap k'.isSlim quarter).and ((h.and deep).filter_mono inf_le_left)).prod_inl _]
    with ⟨π, φ⟩ i ⟨gap, h, deep⟩ θ p l s ⟨q, m⟩
  obtain ⟨u, o, h⟩ := h φ _ (by positivity) (i (d * θ) (by positivity) (by linarith [deep θ p l]))
  have a := (excMod_mono (θ := s) _ _ (by rw [pow_succ]; nlinarith)).trans h
  have b : exc (π.y (𝓜.act φ X)) (π.y (𝓜.act φ (tr 𝓜 u X))) ≤ ε / 2 :=
    ((π.move φ).y.excess_spec_le ..).trans ((excess_le_dist₂ ..).trans ((dist_comm ..).trans_le (fine o)))
  exact (excMod_triangle _ (π.y (𝓜.act φ (tr 𝓜 u X))) _).trans (by linarith [(reducedExcess_le_excess _ _ q).trans b])

theorem _root_.SteinbergRankThree.Gauss.Count.frozen_gap (s : X ∈ contactElements R) (e : 0 < ε) : ∀ᶠ q in near R ×ˢ large W, q.1.gap (𝓜.act q.2 X) ≤ ε := by
  obtain ⟨k, -⟩ := exists_kernel R univ_mem 0
  filter_upwards [k.frozen 1 s e 1, (eventually_gap k.isSlim (half_pos (half_pos k.pos))).prod_inl _] with q h g
  obtain ⟨θ, l, p⟩ := (((tendsto_excMod_zero _ _).eventually_le_const (g.trans_lt (half_lt_self (half_pos k.pos)))).and self_mem_nhdsWithin).exists
  exact (red_le_excMod _ _ p).trans (h θ p (by rwa [Action.one_apply]) θ ⟨p, by simp⟩)

end Kernel

end SteinbergRankThree.Gauss.Count
