import Gln.GaussianModel.Foundations.Moduli.Height.Gauge
import Gln.GaussianModel.Foundations.Moduli.Subcurve.Swaps
import Gln.GaussianModel.Foundations.CurveSquare.Main

noncomputable section
namespace GaussianFoundations.Moduli.Height
open Lin.Sub Galois Topology Sheaf Rules Set MeasureTheory GaussianFoundations.Flow
open Filter (Tendsto atTop)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z Z' : L.Sub Unit} {φ ψ : line → ℝ} {h a b d δ : ℝ} {k : ℕ}

def scaledIntervalIndicator (h a b : ℝ) : line → ℝ := (line.pos ⁻¹' Ico a b).indicator fun _ => h

theorem scaledIntervalIndicator_apply (z) : scaledIntervalIndicator h a b z = if a ≤ line.pos z ∧ line.pos z < b then h else 0 := by simp [scaledIntervalIndicator, indicator]

theorem isProfile_scaledIntervalIndicator (p : 0 ≤ h) : IsProfile (scaledIntervalIndicator h a b) :=
  ⟨fun _ => indicator_nonneg (fun _ _ => p) _,
    (integrableOn_const (by simp [line.volume_preimage_pos])).integrable_indicator (line.measurable_pos measurableSet_Ico),
    .intro (line.isCompact_setOf_pos_mem_Icc a b) fun z => by rw [scaledIntervalIndicator_apply]; grind⟩

theorem mass_scaledIntervalIndicator (l : a ≤ b) : mass (scaledIntervalIndicator h a b) = (b - a) * h := by
  simp [mass, scaledIntervalIndicator, integral_indicator (line.measurable_pos measurableSet_Ico), Measure.real, line.volume_preimage_pos, l]

theorem scaledIntervalIndicator_sup (p : 0 ≤ h) (l : a ≤ b) (l' : b ≤ d) : scaledIntervalIndicator h a b ⊔ scaledIntervalIndicator h b d = scaledIntervalIndicator h a d := by ext; simp only [Pi.sup_apply, scaledIntervalIndicator_apply]; grind
theorem scaledIntervalIndicator_inf (p : 0 ≤ h) : scaledIntervalIndicator h a b ⊓ scaledIntervalIndicator h b d = 0 := by ext; simp only [Pi.inf_apply, Pi.zero_apply, scaledIntervalIndicator_apply]; grind

variable (c : SmoothCurve L)

def sections (k : ℕ) (Z : L.Sub Unit) : L.Sub (Fin k) := (c.σ.Γ k (sheaf Z)).reindex (.prodPUnit _)

structure Off (Z : L.Sub Unit) : Prop where
  alg : c.Alg Z
  bdl : Bdl Z
  on : On c.σ.sitesᶜ Z

variable {c} in
theorem Off.dom (o : Off c Z) : c.σ.Dom (sheaf Z) := c.σ.dom_sheaf (c.reg_of_alg o.alg) o.on

variable {c} in
theorem Off.tr (o : Off c Z) (u) : Off c (c.tr u Z) := ⟨c.alg_tr u o.alg, (c.bundle_translate_and_height o.alg o.bdl u).1, c.on_tr u o.on⟩

theorem exists_off (x : c.Alg Z) (o : On c.σ.sitesᶜ Z) (p : 0 < δ) : ∃ B, Off c B ∧ dist Z B < δ := by
  obtain ⟨B, ⟨r, b⟩, near⟩ := Constants.exists_regular_subbundle_near c.bdl (c.reg_of_alg x) p
  obtain ⟨g, e, o⟩ := exists_perm_off c.σ.countable o B
  exact ⟨perm g B, ⟨c.alg_perm.2 (c.reg_le_alg r), by simpa, o⟩, by rwa [← e, Emb.dist_eq]⟩

theorem const_sections (k Z) : c.C (sections c k Z) := Class.reindex _ (c.σ.const_Γ ..)

theorem left_sections : (sections c k Z).left Unit = c.σ.Γ k (sheaf Z) := by ext; simp [sections, Unique.forall_iff]

theorem excess_sections (K : L.Sub (Fin k)) : exc (sections c k Z) (K ⊔ Z'.pow _) = exc (c.σ.Γ k (sheaf Z)) (K.left Unit ⊔ Z'.right (Fin k)) := by
  rw [← left_sections, show Z'.right (Fin k) = (Z'.pow (Fin k)).left Unit by rw [pow_left, ← pow_right, pow_unit], ← left_sup]; simp

theorem rk_sections (o : Off c Z) (p : IsProfile φ) : rk (sections c k Z ⊓ c.K k φ) = h0 ⊥ Z (k - mass φ) := by
  obtain ⟨y, f, m⟩ := (c.fine.and (c.eventually_dom (c.alg_of_const (const_sections c k Z)))).exists
  have := rk_Γ_van c.σ o.dom o.bdl (f.regular p) (le_refl (k : ℝ))
  rw [← y.emb.rk_eq (y.Dom.inf m (f.dom_K p k)), y.emb.map_inf m (f.dom_K p k), y.map_const (const_sections c k Z), f.apply_K p]
  simpa [← left_sections, ← left_inf, f.integral_graph p.2.1, mass] using this

def values (k : ℕ) (φ : line → ℝ) (Z : L.Sub Unit) : L.Sub (Fin 1) := (sections c (k + 1) Z ⊔ c.K (k + 1) φ).comap (.widen k.succ_pos)

theorem K_le_values : c.K 1 φ ≤ values c k φ Z := (c.comap_widen_K _ φ).ge.trans (comap_mono _ le_sup_right)

theorem rk_kernel (p : IsProfile φ) (m : mass φ ≤ 1) (k : ℕ) : rk (c.K (k + 1) φ) = k + 1 - mass φ := by
  rw [c.rk_K p, ← mass, Nat.cast_succ, max_eq_left (by linarith [k.cast_nonneg (α := ℝ)])]

section
variable {c} (o : Off c Z) (wide : h1 ⊥ Z k ≤ 0)
include o wide

theorem rk_values (p : IsProfile φ) (m : mass φ ≤ 1) : rk (values c k φ Z) = 1 - mass φ * (1 - rk Z) := by
  have s : IsSubbundlePair ⊥ Z := ⟨Bdl.bot, o.bdl, bot_le⟩
  have h (w : ℝ) (l : k ≤ w) : h0 ⊥ Z w = w * rk Z - ht Z := by
    simpa [(((h1_anti s l).trans wide).antisymm (h1_nonneg s w)), neg_add_eq_sub] using h0_sub_h1 ⊥ Z w
  have top : map (.widen k.succ_pos) ⊤ ⊔ c.K (k + 1) φ = ⊤ := rk_eq_card.1 <| by
    have := rk_comap (.widen k.succ_pos) (c.K (k + 1) φ)
    rw [c.comap_widen_K, exc, rk_kernel c p m, rk_kernel c p m] at this
    simp at this ⊢; linarith
  have all := rk_sections c (k := k + 1) o .zero; have part := rk_sections c (k := k + 1) o p
  rw [h _ (by simp)] at all; rw [h _ (by simp; linarith)] at part
  rw [values, rk_comap, exc, sup_left_comm, top]
  simp at all part ⊢; linarith [rk_sup_add_inf (sections c (k + 1) Z) (c.K (k + 1) φ), rk_kernel c p m k]

theorem dist_values (p : IsProfile φ) (m : mass φ ≤ 1) (o' : On c.σ.sitesᶜ Z') (r : rk Z' = rk Z) :
    dist (values c k φ Z) (c.K 1 φ ⊔ Z'.pow _) ≤ 2 * exc (sections c (k + 1) Z) (c.K (k + 1) φ ⊔ Z'.pow _) := by
  have := (excess_comap_le₄ (.widen k.succ_pos) _ _).trans (excess_sup_le₂ (sections c (k + 1) Z) (c.K _ φ) (c.K _ φ ⊔ Z'.pow _))
  rw [← values, comap_sup_pow (On.indep_compl (c.on_K ..) o'), c.comap_widen_K, excess_eq_zero₂.2 le_sup_left] at this
  rw [dist_eq_two_mul_excess, rk_values o wide p m, rk_sup_pow (On.indep_compl (c.on_K ..) o'), rk_kernel c p m, r]
  simp at this ⊢; linarith

theorem split_values (q : Gauge L) (p : IsProfile φ) (p' : IsProfile ψ) (d : φ ⊓ ψ = 0) (m : mass (φ ⊔ ψ) ≤ 1) :
    q (values c k φ Z) + q (values c k ψ Z) ≤ q (values c k (φ ⊔ ψ) Z) + q (c.K 1 φ) + q (c.K 1 ψ) := by
  have e : mass (φ ⊔ ψ) = mass φ + mass ψ := by simpa [d] using mass_sup_add_inf p p'
  have l : mass φ ≤ 1 := by linarith [mass_nonneg p']
  have l' : mass ψ ≤ 1 := by linarith [mass_nonneg p]
  have top : c.K 1 φ ⊔ c.K 1 ψ = ⊤ := rk_eq_card.1 <| by
    have := rk_sup_add_inf (c.K 1 φ) (c.K 1 ψ)
    rw [← c.K_sup p p', rk_kernel c p l, rk_kernel c p' l', rk_kernel c (p.sup p') m] at this
    simp at this ⊢; linarith
  suffices values c k (φ ⊔ ψ) Z = values c k φ Z ⊓ values c k ψ Z from this ▸ q.split top (K_le_values c) (K_le_values c)
  refine eq_of_le_of_rk_le (by unfold values; rw [c.K_sup p p']; apply le_inf <;> gcongr <;> simp) ?_
  have := rk_sup_add_inf (values c k φ Z) (values c k ψ Z)
  rw [top_unique (top.ge.trans (sup_le_sup (K_le_values c) (K_le_values c))), rk_values o wide p l, rk_values o wide p' l'] at this
  rw [rk_values o wide (p.sup p') m, e]
  simp at this; linarith

end

theorem cancel_kernel (q : Gauge L) (free : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, c.C X → q X = 0) (o : On c.σ.sitesᶜ Z) (p : IsProfile φ)
    (m : mass φ ≤ 1) {n : ℕ} (l : 1 ≤ n * mass φ) : q Z ≤ n * q (c.K 1 φ ⊔ Z.pow _) := by
  refine (q.cancel c.consts_le c.hasPackings c.swaps_field free (H := (c.K 1 φ).reindex finOneEquiv) (c.Alg.reindex (c.alg_K 1 φ))
    (On.indep_compl (Class.reindex _ (c.on_K ..)) o).symm (n := n) (by simpa [rk_kernel c p m])).trans ?_
  gcongr
  have : q ((c.K 1 φ ⊔ Z.pow _).reindex finOneEquiv) ≤ _ := q.comap ..
  simpa [reindex_sup, sup_comm] using this

theorem exists_short (o : Off c Z) (p : 0 < δ) {ε} (pos : 0 < ε) : ∃ r > 0, ∀ᶠ ξ in atTop, ∀ η ∈ Icc 0 r, ∀ k τ,
    exc (sections c k (c.flow ξ Z)) (c.K k (scaledIntervalIndicator δ τ (τ + η)) ⊔ (c.flow (ξ + τ) Z).pow _) ≤ ε * (η * δ) := by
  obtain ⟨r, hr, near⟩ := c.exists_drift_le o.alg pos
  refine ⟨r, hr, ?_⟩
  filter_upwards [(Real.tendsto_exp_atTop.const_div_atTop δ).eventually_le_const hr] with ξ l η m k τ
  rw [excess_sections]
  refine (c.exc_sections_le_of_drift_le (o.tr _).alg (o.tr _).alg (o.tr _).bdl (o.tr _).on (o.tr _).on (isProfile_scaledIntervalIndicator p.le) (ε := ε) (fun z h => ?_) k).trans_eq
    (by rw [← mass, mass_scaledIntervalIndicator (by simp [m.1])]; simp)
  have i : τ ≤ line.pos z ∧ line.pos z < τ + η := by by_contra n; simp [scaledIntervalIndicator_apply, n] at h
  have := near (line.real τ * z⁻¹) (by simp [line.dist_eq, abs_lt]; constructor <;> linarith [m.2]) _ l
  rw [← c.drift_tr o.alg (o.tr _).alg (line.real ξ)] at this
  convert this using 2
  · simp only [Curve.tr_tr]; congr 3; ext; simp; ring
  · simp [scaledIntervalIndicator_apply, i, mul_div_cancel₀]

theorem le_of_kernel (q : ℝ → Gauge L) (free : ∀ ξ {ι : Type} [Finite ι] {X : L.Sub ι}, c.C X → q ξ X = 0)
    (lim : ∀ φ, Tendsto (q · (c.K 1 φ)) atTop (𝓝 0)) (o : Off c Z) (p : 0 < δ) (le : δ ≤ 1) {m : ℕ} (hm : 1 ≤ m * (δ * δ)) {k : ℝ → ℕ}
    (wide : ∀ ξ, h1 ⊥ (c.flow ξ Z) (k ξ) ≤ 0) (lower : ∀ ξ, ∀ τ ≥ 0, a ≤ q ξ (c.flow (ξ + τ) Z))
    (upper : ∀ᶠ ξ in atTop, q ξ (c.K (k ξ + 1) (scaledIntervalIndicator δ 0 δ)) ≤ b) : a ≤ m * b := by
  have m₀ : (0 : ℝ) < m := pos_of_mul_pos_left (one_pos.trans_le hm) (by positivity)
  refine (div_le_iff₀' m₀).1 (le_of_forall_pos_le_add fun e pos => ?_)
  obtain ⟨ε, pos, small⟩ := exists_pos_mul_lt pos (4 * δ * δ)
  obtain ⟨r, hr, short⟩ := exists_short c o p pos
  obtain ⟨n, hn⟩ := exists_nat_gt (δ / r)
  have n₀ : (0 : ℝ) < n := (div_pos p hr).trans hn
  obtain ⟨η, η₀, ηr, eη⟩ : ∃ η > 0, η ≤ r ∧ n * η = δ := ⟨δ / n, by positivity, (div_le_comm₀ n₀ hr).2 hn.le, by field_simp⟩
  have prof {a b} : IsProfile (scaledIntervalIndicator δ a b) := isProfile_scaledIntervalIndicator p.le
  have light {a b} (l : 0 ≤ a) (l' : a ≤ b) (l'' : b ≤ δ) : mass (scaledIntervalIndicator δ a b) ≤ 1 := by rw [mass_scaledIntervalIndicator l']; nlinarith
  have (i : ℕ) (l : i ≤ n) : ∀ᶠ ξ in atTop, i * (a / (m * n) - 4 * (ε * (η * δ))) ≤ q ξ (values c (k ξ) (scaledIntervalIndicator δ 0 (i * η)) (c.flow ξ Z)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have low : 0 ≤ i * η := by positivity
      have mid : i * η ≤ i * η + η := by linarith
      have high : i * η + η ≤ δ := by rw [← eη, ← add_one_mul]; gcongr; exact_mod_cast l
      have cheap φ := (lim φ).eventually_le_const (show 0 < ε * (η * δ) by positivity)
      filter_upwards [ih (by omega), short, cheap (scaledIntervalIndicator δ 0 (i * η)), cheap (scaledIntervalIndicator δ (i * η) (i * η + η))] with ξ ih short c₁ c₂
      have split := split_values (o.tr _) (wide ξ) (q ξ) prof prof (scaledIntervalIndicator_inf p.le)
        (scaledIntervalIndicator_sup p.le low mid ▸ light le_rfl (low.trans mid) high)
      have cancel := (lower ξ _ low).trans (cancel_kernel c (q ξ) (free ξ) (o.tr _).on prof (light low mid high) (n := m * n)
        (by rw [mass_scaledIntervalIndicator mid]; convert hm using 1; rw [← eη]; push_cast; ring))
      rw [Nat.cast_mul, ← div_le_iff₀' (by positivity)] at cancel
      have near := dist_values (o.tr _) (wide ξ) prof (light low mid high) (o.tr (line.real (ξ + i * η))).on (by simp)
      rw [scaledIntervalIndicator_sup p.le low mid] at split
      rw [Nat.cast_succ, add_one_mul _ η]
      linarith [cancel.trans ((q ξ).le_dist _ (values c (k ξ) (scaledIntervalIndicator δ (i * η) (i * η + η)) (c.flow ξ Z))), short η ⟨η₀.le, ηr⟩ (k ξ + 1) (i * η)]
  obtain ⟨ξ, sum, upper⟩ := ((this n le_rfl).and upper).exists
  replace sum := sum.trans (((q ξ).comap ..).trans ((q ξ).sup ..))
  rw [free ξ (const_sections ..), eη, show n * (a / (m * n) - 4 * (ε * (η * δ))) = a / m - 4 * δ * δ * ε by rw [← eη]; field_simp] at sum
  linarith

end GaussianFoundations.Moduli.Height
