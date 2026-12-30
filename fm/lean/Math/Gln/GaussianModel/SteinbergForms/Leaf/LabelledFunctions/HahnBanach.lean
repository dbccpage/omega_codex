import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.SmithNormalForm

noncomputable section
namespace SteinbergForms.Leaf.Labelled
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl Coef)

section
variable {𝕜 V : Type*} [NormedField 𝕜] [ProperSpace 𝕜] [IsUltrametricDist 𝕜] [AddCommGroup V] [Module 𝕜 V] {M : Set V}
  (hM : ∀ x ∈ M, ∀ y ∈ M, ∀ c : 𝕜, ‖c‖ ≤ 1 → x - c • y ∈ M) (f : V →ₗ.[𝕜] 𝕜) (h : ∀ x : f.domain, x.1 ∈ M → ‖f x‖ ≤ 1)
include hM h

private theorem step (y : V) : ∃ c, ∀ (x : f.domain) (a : 𝕜), x + a • y ∈ M → ‖f x + a * c‖ ≤ 1 := by
  let I := {p : f.domain × 𝕜 // p.2 ≠ 0 ∧ p.1 + p.2 • y ∈ M}
  let t (p : I) := {c | ‖f p.1.1 + p.1.2 * c‖ ≤ 1}
  have e (p : I) : t p = Metric.closedBall (-f p.1.1 / p.1.2) (1 / ‖p.1.2‖) := by
    ext c; rw [mem_closedBall_iff_norm, le_div_iff₀' (norm_pos_iff.2 p.2.1), ← norm_mul, mul_sub, mul_div_cancel₀ _ p.2.1, sub_neg_eq_add, add_comm]; rfl
  have l {p q : I} (l : ‖q.1.2‖ ≤ ‖p.1.2‖) : t p ⊆ t q := fun c m => by
    obtain ⟨d, b, e⟩ : ∃ d, ‖d‖ ≤ 1 ∧ q.1.2 = d * p.1.2 := ⟨_, (norm_div ..).trans_le (div_le_one_of_le₀ l (norm_nonneg _)), (div_mul_cancel₀ _ p.2.1).symm⟩
    have := h (q.1.1 - d • p.1.1) (by convert hM _ q.2.2 _ p.2.2 d b using 1; simp [e, mul_smul])
    refine le_trans (le_of_eq ?_) ((IsUltrametricDist.norm_add_le_max ..).trans (max_le this ((norm_mul_le_of_le b m).trans (by simp))))
    simp only [f.map_sub, f.map_smul, e, smul_eq_mul]; ring_nf
  obtain ⟨c, m⟩ : (⋂ p, t p).Nonempty := by
    obtain _ | _ := isEmpty_or_nonempty I; · simp
    exact IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t
      (fun p q => (le_total ‖q.1.2‖ ‖p.1.2‖).elim (fun k => ⟨p, subset_rfl, l k⟩) fun k => ⟨q, l k, subset_rfl⟩) (by simp [e])
      (fun p => e p ▸ isCompact_closedBall ..) fun p => e p ▸ Metric.isClosed_closedBall
  refine ⟨c, fun x a k => ?_⟩
  obtain rfl | z := eq_or_ne a 0
  · simpa using h x (by simpa using k)
  · exact Set.mem_iInter.1 m ⟨(x, a), z, k⟩

theorem hahn_banach : ∃ g : V →ₗ[𝕜] 𝕜, (∀ x : f.domain, g x = f x) ∧ ∀ x ∈ M, ‖g x‖ ≤ 1 := by
  obtain ⟨g, l, k⟩ := zorn_le_nonempty₀ {g : V →ₗ.[𝕜] 𝕜 | ∀ x : g.domain, x.1 ∈ M → ‖g x‖ ≤ 1} (fun c s d y m => by
    refine ⟨LinearPMap.sSup c d.directedOn, fun x b => ?_, fun _ => LinearPMap.le_sSup _⟩
    obtain ⟨_, ⟨g, m, rfl⟩, k⟩ := (Submodule.mem_sSup_of_directed (Set.Nonempty.image _ ⟨y, m⟩)
      (directedOn_image.2 (d.directedOn.mono LinearPMap.domain_mono.monotone))).1 x.2
    rw [← (LinearPMap.le_sSup d.directedOn m).2 (x := ⟨x, k⟩) rfl]; exact s m _ b) f h
  have t (y) : y ∈ g.domain := by
    by_contra n
    obtain ⟨c, b⟩ := step hM g k.1 y
    refine n ((k.2 (y := g.supSpanSingleton y c n) ?_ (LinearPMap.left_le_sup ..)).1 (Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)))
    rintro ⟨z, m⟩ i
    obtain ⟨x, u, _, v, rfl⟩ := Submodule.mem_sup.1 m
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 v
    rw [LinearPMap.supSpanSingleton_apply_mk _ _ _ _ _ u]; exact b ⟨x, u⟩ a i
  exact ⟨g.toFun ∘ₗ LinearMap.id.codRestrict _ t, fun x => (l.2 rfl).symm, fun x => k.1 ⟨x, t x⟩⟩

end

variable [SteinbergRankThree.Datum] {𝕜 : Coef} {V : Type*} [AddCommGroup V] [Module Cl V] (M : Submodule 𝕜.int V)

def polar : Submodule 𝕜.int (V →ₗ[𝕜.field] Cl) where
  carrier := {p | (∀ f, p f ∈ 𝕜) ∧ ∀ f ∈ M, p f ∈ 𝕜.int}
  zero_mem' := by simp
  add_mem' a b := ⟨fun f => add_mem (a.1 f) (b.1 f), fun f m => add_mem (a.2 f m) (b.2 f m)⟩
  smul_mem' c _ a := ⟨fun f => mul_mem c.2.1 (a.1 f), fun f m => mul_mem c.2 (a.2 f m)⟩

theorem exists_polar (E : Submodule 𝕜.field V) (q : V → Cl)
    (h : ∀ f ∈ E, (∀ g ∈ E, q (f + g) = q f + q g) ∧ (∀ c ∈ 𝕜, q (c • f) = c * q f) ∧ q f ∈ 𝕜 ∧ (f ∈ M → ‖q f‖ ≤ 1)) : ∃ p ∈ polar M, ∀ f ∈ E, p f = q f := by
  have := FiniteDimensional.proper ℚ_[ℓ] 𝕜.field
  obtain ⟨g, a, b⟩ := hahn_banach (𝕜 := 𝕜.field) (M := (M : Set V)) (fun _ a _ b c l => M.sub_mem a (M.smul_mem ⟨c, c.2, l⟩ b))
    ⟨E, ⟨fun f => ⟨q f, (h f f.2).2.2.1⟩, fun f g => Subtype.ext ((h f f.2).1 g g.2)⟩, fun c f => Subtype.ext ((h f f.2).2.1 c c.2)⟩ fun f => (h f f.2).2.2.2
  exact ⟨Algebra.linearMap .. ∘ₗ g, ⟨fun f => (g f).2, fun f m => ⟨(g f).2, b f m⟩⟩, fun f m => congr($(a ⟨f, m⟩).1)⟩

variable {M}

theorem mem_of_polar {f : V} (h : ∀ p ∈ polar M, ‖p f‖ ≤ 1) : f ∈ M := by
  by_contra n
  have l : (ℓ : Cl) ∈ {c : Cl | c ∈ 𝕜 ∧ ‖c‖ ≤ 1} ∩ Metric.ball 0 1 := by
    have : (ℓ : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ SteinbergRankThree.Half.one_lt_ell
    simp [this, this.le]
  obtain ⟨π, ⟨⟨k, -⟩, b⟩, m⟩ := ((𝕜.isCompact_le 1).inter_right (IsUltrametricDist.isClosed_ball 0 1)).exists_isMaxOn ⟨_, l⟩ continuous_norm.continuousOn
  have z : 0 < ‖π‖ := lt_of_lt_of_le (by simpa using SteinbergRankThree.Half.ell_pos) (m l)
  obtain ⟨g, e⟩ := Module.Projective.exists_dual_eq_one 𝕜.field (x := f) fun e => n (e ▸ M.zero_mem)
  obtain ⟨p, a, e'⟩ := exists_polar M (𝕜.field ∙ f) (fun v => g v / π) fun v s => ⟨by simp [add_div],
    fun c k => by rw [show g (c • v) = _ from g.map_smul ⟨c, k⟩ v]; exact mul_div_assoc .., div_mem (g v).2 k, fun i => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 s
      rw [g.map_smul, e, smul_eq_mul, mul_one, norm_div, div_le_one z]
      have : ‖c.1‖ < 1 := not_le.1 fun l => n <| by
        convert M.smul_mem ⟨c.1⁻¹, Coef.mem_int'.2 ⟨inv_mem c.2, by simpa using inv_le_one_of_one_le₀ l⟩⟩ i
        exact (inv_smul_smul₀ (norm_pos_iff.1 (one_pos.trans_le l)) f).symm
      exact m ⟨⟨c.2, this.le⟩, mem_ball_zero_iff.2 this⟩⟩
  have := h p a
  rw [e' f (Submodule.mem_span_singleton_self f), e, norm_div, div_le_one z] at this
  exact this.not_gt (by simpa using b)

theorem exists_polars {κ : Type} [Fintype κ] (f : κ → V) {δ : Cl} (k : δ ∈ 𝕜) (z : δ ≠ 0) (h : ∀ u, δ • f u ∈ M) :
    ∃ p : κ → _, (∀ u, p u ∈ polar M) ∧ ∀ g ∈ Submodule.span 𝕜.field (.range f), (∀ u, ‖p u g‖ ≤ 1) → g ∈ M := by
  let T : (V →ₗ[𝕜.field] Cl) →ₗ[𝕜.int] κ → Cl := ⟨⟨fun p => p ∘ f, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨a, e⟩ := Coef.exists_columns (M := (polar M).map T) (r := δ⁻¹) (by
    rintro _ ⟨p, m, rfl⟩ u
    refine (Coef.inv_mul_mem_int (inv_mem k) (inv_ne_zero z)).1 ?_
    rw [inv_inv]; exact (p.map_smul ⟨δ, k⟩ (f u) ▸ m.2 _ (h u) :)) (inv_mem k)
  choose p m d using fun u => e ▸ 𝕜.col_mem a u
  refine ⟨p, m, fun g s b => mem_of_polar fun q i => ?_⟩
  obtain ⟨c, x⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (e.ge (Submodule.mem_map_of_mem i))
  simp only [← d, ← map_smul, ← map_sum] at x
  rw [← LinearMap.eqOn_span (f := ∑ u, c u • p u) (g := q) (Set.eqOn_range.2 x) s, LinearMap.sum_apply]
  exact (𝕜.int.sum_mem fun u _ => mul_mem (c u).2 ⟨(m u).1 g, b u⟩).2

end SteinbergForms.Leaf.Labelled
