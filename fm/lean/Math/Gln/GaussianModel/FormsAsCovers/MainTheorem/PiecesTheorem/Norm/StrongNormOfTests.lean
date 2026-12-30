import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HodgeBound.Defs

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Strong
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Filter Topology Set
open Transport hiding along
open Robustness.Hodge (Under HasDeepSizeBound thinOf)
open Grand.Limit (Divisors IsConvex majorant)
open FormsAsCovers.Tests.Space (polar)
open FormsAsCovers.Tests.Filtration (of_mem)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {R : Type} [Ring R] [BigLength R] {E F : (Y.all.axes H).Mod R}
  {b g h h' k : Deg H} {a c m r K : ℝ} {ω : ℝ → ℝ} {ζ : ℝ}

noncomputable abbrev along (h g : Deg H) (E : (Y.all.axes H).Mod R) : ℝ := loss h g (Y.all.of g 1) E

abbrev EquationAnnihilates (g : Deg H) (E : (Y.all.axes H).Mod R) : Prop := Grand.GradedComplexes.Kills ((Y.all.cox H).form g) (𝟙 E.obj)

theorem EquationAnnihilates.mono (z : EquationAnnihilates g E) (p : 0 ≤ g.1) (l : g.1 ≤ k.1) : EquationAnnihilates k E := z.of_dvd ⟨_, ((Y.all.cox H).form_sub p l).symm⟩

theorem loss_form {W : Deg H} (p : 0 ≤ W.1) : loss h ((Y.all.cox H).form W).g ((Y.all.cox H).form W).x E = along h W E := congrArg (loss h W · E) (ite_eq_left p)

variable (h E) in
def Thick : Prop := HasDeepSizeBound (Y := fun _ : Unit => Y) (H := fun _ => H) (R := fun _ => R) ⊤ (fun _ => h) fun _ => E

theorem thick_iff : Thick E h ↔ Tendsto (thinOf h · E) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨fun t => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => (t.thin p).mono fun θ l => ?_, fun t ε p => ?_⟩
  · simpa [abs_of_nonneg (show 0 ≤ thinOf h θ E from thin_nonneg ..)] using l
  exact ((t.add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (size h E))).eventually_le_const (by simpa)).mono fun _ l => .of_forall fun _ => l

theorem Thick.under (t : Thick E h) (n : IsConvex h.1) (u : Under (Y.all.rich H) h c F E) : Thick F h := HasDeepSizeBound.under t (.of_forall fun _ => n) (.of_forall fun _ => u)

theorem Thick.change (t : Thick E h) (n : IsConvex h.1) (p : 0 < K) (l : Dom (Y.all.rich H) (K • h) h') : Thick E h' := HasDeepSizeBound.change t p (.of_forall fun _ => ⟨n, l⟩)

theorem under_of_below (l : Frame.Below (Y.all.rich H) h c 1 F E) : Under (Y.all.rich H) h (2 * c) F E := by
  have := l.nonneg
  refine ⟨by positivity, fun μ m => ?_⟩
  obtain _ | @⟨δ, g, s, p, q, e⟩ := m
  exacts [by linarith [l.size, mul_nonneg this (size_nonneg h E)], by linarith [l.loss s p q e, mul_le_mul_of_nonneg_left l.size p, mul_nonneg this (loss_nonneg h g s E)]]

theorem thin_le_of_dom (n : h ∈ (Y.all.rich H).nef) (l : Dom (Y.all.rich H) k g) (q : Dom (Y.all.rich H) (c • h) k) (half : c ≤ 1 / 2) :
    thin (injective Y H) h g E ≤ (1 + cost d 1) * thin (injective Y H) h k E := by
  obtain ⟨z, mem, u⟩ := Y.exists_central (U := (k - g : Deg H).1) (by exact l.2)
  have i : Y.all.of (k - g) z ∈ injective Y H := ⟨_, _, mem, u, rfl⟩
  exact thin_mono n (.of_le (x := 2 * c) n (q.sub (q.trans l)).congr (by linarith)) (of_mem (k - g) _)
    (fun _ j => ⟨mul_mem_injective i j, mul_mem_injective j i⟩) (add_sub_cancel ..) E

variable (h k r) in
structure Holds : Prop where
  pos : 0 < r
  low : k ∈ (X.self.all.rich H).nef
  rest : h - r • k ∈ (X.self.all.rich H).nef

theorem Holds.nef (o : Holds (X := X) h k r) : h ∈ (Y.all.rich H).nef := sub_add_cancel h _ ▸ add_mem o.rest ((X.self.all.rich H).nef.smul_mem o.pos.le o.low)

theorem Holds.dom (o : Holds (X := X) h k r) (p : 0 ≤ c) (l : Dom (Y.all.rich H) ((c * r) • k) g) : Dom (Y.all.rich H) (c • h) g :=
  l.mono (mem_of_eq_of_mem (by module) ((X.self.all.rich H).nef.smul_mem p o.rest))

variable (E h k m ω ζ) in
structure Steady : Prop where
  thick : Thick E h
  size : size h E ≤ m
  thin : ∀ η > 0, ζ ≤ η → ∀ θ ∈ Ioc 0 (ω η), thin (injective Y H) h (θ • k) E ≤ η * m

theorem Steady.nonneg (s : Steady E h k m ω ζ) : 0 ≤ m := (size_nonneg ..).trans s.size

theorem Steady.change (s : Steady E h k m ω ζ) (n : h ∈ (Y.all.rich H).nef) (p : 0 < K) (l : Dom (Y.all.rich H) (K • h) h') : Steady E h' k (cost d K * m) ω ζ :=
  have := cost_twist_constant_pos d K
  ⟨s.thick.change n p l, by grw [size_le n l, s.size], fun η q z θ i => by grw [thin_le n l, s.thin η q z θ i, mul_left_comm]⟩

theorem Steady.under (s : Steady E h k m ω ζ) (o : Holds (X := X) h k r) (u : Under (Y.all.rich H) h c F E) :
    Steady F h k (c * m) (fun η => min (ω (η / 2)) (min 1 (η / 2) * r)) (2 * ζ) := by
  have := u.1; have r0 := o.pos; have := s.nonneg
  refine ⟨s.thick.under (o.nef (Y := Y)) u, by grw [u.size, s.size], fun η p z θ ⟨q, l⟩ => ?_⟩
  simp only [le_min_iff, ← div_le_iff₀ r0] at l
  have := size_nonneg h F
  refine (le_add_of_nonneg_right (by positivity)).trans ((u.thin (δ := θ / r) (by positivity) l.2.1 (o.dom (by positivity) ?_) _).trans ?_)
  · rw [div_mul_cancel₀ _ r0.ne']; exact .refl ((X.self.all.rich H).nef.smul_mem q.le o.low)
  grw [s.thin _ (half_pos p) (by linarith only [z]) θ ⟨q, l.1⟩, s.size, l.2.2]; linarith

variable (X H) in
theorem eventually_loss_le (pos : ∀ η > 0, 0 < ω η) (r0 : 0 < r) {η : ℝ} (p : 0 < η) : ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ ζ in 𝓝[>] 0,
    ∀ {Y : X.Over} {R : Type} [Ring R] [BigLength R] {E : (Y.all.axes H).Mod R} {h k g m x},
    Steady E h k m ω ζ → Holds (X := X) h k r → Dom (Y.all.rich H) ((δ * r) • k) g → x ∈ injective Y H → x ∈ Y.all.deg H g → loss h g x E + δ * size h E ≤ η * m := by
  obtain ⟨ε, q, lt⟩ := exists_pos_mul_lt p (2 + cost d 1)
  filter_upwards [Ioc_mem_nhdsGT (div_pos (pos ε q) r0), Ioc_mem_nhdsGT q, Ioc_mem_nhdsGT one_half_pos] with δ ⟨δ0, l⟩ ⟨_, small⟩ ⟨_, half⟩
  filter_upwards [Ioc_mem_nhdsGT q] with ζ z Y R _ _ E h k g m x s o dom i mem
  have := cost_twist_constant_pos d 1; have := s.nonneg
  grw [loss_le_thin i mem, thin_le_of_dom o.nef dom (o.dom δ0.le (.refl dom.nef)) half, s.thin ε q z.2 _ ⟨by positivity, (le_div_iff₀ r0).1 l⟩, s.size, small, ← lt]
  linarith

variable (X) (𝒯 : Deg H → Set (Test H)) (U : P → ℝ) (𝒟 : Set (P → ℝ))

def IsAnnihilatedByEquations {X : Summit.Model P d} {Y : X.Over} (𝒟 : Set (P → ℝ)) (E : (Y.all.axes H).Mod R) : Prop := ∀ D ∈ 𝒟, ∃ g : Deg H, g.1 = D ∧ EquationAnnihilates g E

def Full (a : ℝ) : Prop := ∀ ⦃Y : X.Over⦄ ⦃R : Type⦄ [Ring R] [Algebra ℚ R] [BigLength R] ⦃E : (Y.all.axes H).Mod R⦄ ⦃h⦄, IsAmple (Y.all.rich H) h → IsConvex (h.1 - U) →
  Thick E h → IsAnnihilatedByEquations 𝒟 E → ∀ τ ∈ 𝒯 h, |τ E.obj.chi| ≤ a * size h E

def BoundsAt (b : Deg H) (a r : ℝ) : Prop := ∀ ⦃ω : ℝ → ℝ⦄, (∀ η > 0, 0 < ω η) → ∀ ε > 0, ∀ᶠ ζ in 𝓝[>] 0, ∀ᶠ N : ℝ in atTop,
  ∀ ⦃Y : X.Over⦄ ⦃R : Type⦄ [Ring R] [Algebra ℚ R] [BigLength R] ⦃E : (Y.all.axes H).Mod R⦄ ⦃h m⦄, Holds (X := X) h (polar H + N • b) r → IsConvex (h.1 - U) →
    Steady E h (polar H + N • b) m ω ζ → IsAnnihilatedByEquations 𝒟 E → ∀ τ ∈ 𝒯 h, |τ E.obj.chi| ≤ a * size h E + ε * m

def HasNorm (b : Deg H) (a : ℝ) : Prop := ∀ r > 0, BoundsAt X 𝒯 U 𝒟 b a r

def Grows : Prop := ∀ ⦃h h' : Deg H⦄, IsConvex (h' - h).1 → 𝒯 h ⊆ 𝒯 h'

variable {X} in
theorem Holds.round {N : ℝ} (o : Holds (X := X) h (polar H + N • b) r) (p : 0 ≤ N) (n : IsConvex b.1) : h - r • polar H ∈ (Y.all.rich H).nef :=
  mem_of_eq_of_mem (by module) (add_mem o.rest ((X.self.all.rich H).nef.smul_mem (x := b) (mul_nonneg o.pos.le p) n))

end FormsAsCovers.Summit.Strong
