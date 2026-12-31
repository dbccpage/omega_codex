import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Rate

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Transport
open CategoryTheory RamanujanBound RamanujanBound.Axes Filter Topology Set
open Grand.Limit (Divisors IsConvex)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {K c : ℝ}

def HasFrames (d : ℕ) (K c : ℝ) : Prop := 1 ≤ c ∧ ∀ ⦃P : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄ ⦃H : (convex P).Convex⦄ ⦃h : Deg H⦄, X.IsBig H →
  IsAmple (X.self.all.rich H) h → ∀ Y : X.Over, ∃ σ : Stability (Y.Cx H), Rounds h K c σ

section
variable {Y : X.Over} {H : (convex P).Convex} {ι : Type} [Fintype ι] {t : Test H} {D : Set (P → ℝ)} {h h' Z : Deg H} {b θ : ι → ℝ} {a m x : ℝ} {E : Y.Cx H}
  {ω : ℝ → ℝ}

structure HasModulus (h : Deg H) (ω : ℝ → ℝ) (m : ℝ) (E : Y.Cx H) : Prop where
  size : size h E ≤ m
  thin : ∀ x ∈ Ioc (0 : ℝ) 1, thinAt h x E ≤ m * ω x

omit [Fintype ι] in
theorem Weighs.heavier (w : Weighs b θ x) (p : 0 ≤ a) : Weighs (a * b ·) θ x := { w with nonneg i := mul_nonneg p (w.nonneg i) }

theorem along_le_thinAt (n : h ∈ (Y.all.rich H).nef) (p : 0 ≤ Z.1) (l : Dom (Y.all.rich H) (x • h) Z) (q : x ≤ 1 / 2) :
    along h Z E ≤ (1 + cost d 1) * thinAt h x E := by
  obtain ⟨z, mem, u⟩ := Y.exists_central (U := (x • h - Z : Deg H).1) (by exact l.2)
  have i : Y.all.of (x • h - Z) z ∈ injective Y H := ⟨_, _, mem, u, rfl⟩
  exact (loss_le_thin (U := injective Y H) ⟨Z, 1, Y.all.one p, isUnit_one, rfl⟩ (Tests.Filtration.of_mem ..)).trans <|
    thin_mono n (.of_le (x := 2 * x) n ((Dom.refl l.nef).sub l).congr (by linarith)) (Tests.Filtration.of_mem (x • h - Z) _)
      (fun _ j => ⟨mul_mem_injective i j, mul_mem_injective j i⟩) (add_sub_cancel ..) E

theorem Bounded.shorter (k : Bounded X t D (K • h) fun _ E => a * size h E + gauges h b θ E) (frames : HasFrames d K c) (big : X.IsBig H)
    (ample : IsAmple (X.self.all.rich H) h) (small : AreSmall X.self D (c⁻¹ • h)) (w : Weighs b θ (1 / 2)) (a0 : 0 ≤ a) :
    Bounded X t D h fun _ E => c * a * size h E + 2 * c * gauges h b (2 * θ ·) E := fun Y E fine => by
  obtain ⟨σ, r⟩ := frames.2 big ample Y
  have := Real.pi_gt_three
  have p : IsPart σ E E := ⟨.base, (r.narrow fine.regular).mono⟩
  exact (r.cone small fine p.zero p p.2.above.cuts.isExt fine.thick).le w a0 (zero_le_one.trans frames.1) k

end

variable {I : Type} {H : I → (convex P).Convex} (X) (l : Filter I) (t : ∀ i, Test (H i)) (D : I → Set (P → ℝ)) (h : ∀ i, Deg (H i))

def HasNormBoundUpToThinness (ω : ℝ → ℝ) (a ε : ℝ) : Prop := ∃ (ι : Type) (_ : Fintype ι) (b θ : ι → ℝ), Weighs b θ ε ∧ ∑ j, b j * ω (θ j) ≤ ε ∧
  ∀ᶠ i in l, Bounded X (t i) (D i) (h i) fun _ E => (a + ε) * size (h i) E + gauges (h i) b θ E

def Deep (a : ℝ) : Prop := ∀ ⦃ω : ℝ → ℝ⦄, Tendsto ω (𝓝[>] 0) (𝓝 0) → ∀ ε > 0, HasNormBoundUpToThinness X l t D h ω a ε

variable {X l t D h} {D' : I → Set (P → ℝ)} {ω : ℝ → ℝ} {a a' ε : ℝ}

theorem tendsto_stretch (lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) (b : ℝ) (p : 0 < a) : Tendsto (fun x => b * ω (a * x)) (𝓝[>] 0) (𝓝 0) := by
  simpa using (lim.comp (by simpa using Filter.TendstoNhdsWithinIoi.const_mul p (tendsto_id (x := 𝓝[>] 0)))).const_mul b

theorem Deep.of_linear (k : ∀ ε > 0, ∃ Λ, ∀ θ ∈ Ioc (0 : ℝ) 1, ∀ᶠ i in l, Bounded X (t i) (D i) (h i) fun _ E => (a + ε) * size (h i) E + Λ * gauge (h i) θ E) :
    Deep X l t D h a := fun ω lim ε ε0 => by
  obtain ⟨Λ, k⟩ := k ε ε0
  obtain ⟨θ, small, m, -, le⟩ := (((lim.const_mul |Λ|).eventually_le_const (u := ε) (by simpa)).and (Eventually.and (Ioc_mem_nhdsGT one_pos) (Ioc_mem_nhdsGT ε0))).exists
  exact ⟨Unit, inferInstance, fun _ => |Λ|, fun _ => θ, ⟨fun _ => abs_nonneg Λ, fun _ => m.1, fun _ => le⟩, by simpa, (k θ m).mono fun i b => b.mono fun _ E =>
    add_le_add le_rfl (by simpa [gauges] using mul_le_mul_of_nonneg_right (le_abs_self Λ) (gauge_nonneg m.1.le))⟩

theorem Deep.both (p : Deep X l t D h a) (q : Deep X l t D' h a') (lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) (ε0 : 0 < ε) {s : ℝ} (s0 : 0 < s) :
    ∃ (ι : Type) (_ : Fintype ι) (b θ : ι → ℝ), Weighs b θ s ∧ ∑ j, b j * ω (θ j) ≤ ε ∧ ∀ᶠ i in l,
      Bounded X (t i) (D i) (h i) (fun _ E => (a + ε) * size (h i) E + gauges (h i) b θ E) ∧
      Bounded X (t i) (D' i) (h i) fun _ E => (a' + ε) * size (h i) E + gauges (h i) b θ E := by
  obtain ⟨e, e0, e1, e2⟩ : ∃ e > 0, e ≤ s ∧ e ≤ ε / 2 := ⟨_, lt_min s0 (half_pos ε0), min_le_left .., min_le_right ..⟩
  obtain ⟨⟨ι, _, b, θ, w, m, p⟩, κ, _, b', θ', w', m', q⟩ := And.intro (p lim e e0) (q lim e e0)
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim b b', Sum.elim θ θ', .mono ⟨Sum.rec w.1 w'.1, Sum.rec w.2 w'.2, Sum.rec w.3 w'.3⟩ e1, by simp; linarith, ?_⟩
  refine (p.and q).mono fun i => .imp (·.mono fun _ E => ?_) (·.mono fun _ E => ?_)
  all_goals
    rw [show gauges (h i) (Sum.elim b b') (Sum.elim θ θ') E = gauges (h i) b θ E + gauges (h i) b' θ' E from Fintype.sum_sum_type _]
    nlinarith only [e0, e2, size_nonneg (h i) E, w.gauges_nonneg (h := h i) (E := E), w'.gauges_nonneg (h := h i) (E := E)]

theorem HasNormBoundUpToThinness.le (k : HasNormBoundUpToThinness X l t D h ω a ε) (p : 0 ≤ a + ε) : ∀ᶠ θ in 𝓝[>] 0, ∀ᶠ i in l, ∀ ⦃Y : X.Over⦄ ⦃E : Y.Cx (H i)⦄ ⦃m⦄, IsFine (D i) (h i) E →
    size (h i) E ≤ m → (∀ x ∈ Icc θ ε, gauge (h i) x E ≤ m * ω x) → |value (t i) E| ≤ (a + 2 * ε) * m := by
  obtain ⟨ι, _, b, x, w, small, k⟩ := k
  filter_upwards [nhdsWithin_le_nhds (eventually_all.2 fun j => eventually_le_nhds (w.pos j))] with θ le
  filter_upwards [k] with i k Y E m fine mass thin
  have m0 := (size_nonneg ..).trans mass
  have g : gauges (h i) b x E ≤ m * ∑ j, b j * ω (x j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (mul_le_mul_of_nonneg_left (thin _ ⟨le j, w.le j⟩) (w.nonneg j)).trans_eq (mul_left_comm ..)
  exact (k fine).trans (by dsimp only; grw [g, small, mass]; linarith only)

end FormsAsCovers.Summit.Transport
