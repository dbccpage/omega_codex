import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.LagrangeEstimates

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough.SmallEquations

class EquationSet (P : Type) where
  D : Set (P → ℝ)

def slack (d : ℕ) [NeZero d] : ℝ := min (Transport.Frame.tiny d (constants d).C₀) (min (exists_shift d).choose 1)

theorem slack_pos (d : ℕ) [NeZero d] : 0 < slack d := lt_min (Transport.Frame.tiny_spec (constants d).one.1).1 (lt_min (exists_shift d).choose_spec.1 one_pos)

end FormsAsCovers.Summit.Products.Rough.SmallEquations

namespace FormsAsCovers.Summit.Products.Rough.SmallEquations
open CategoryTheory Limits QuaternionForms RamanujanBound RamanujanBound.Axes Finset Filter FormsAsCovers.Summit.Transport
open Summit.Model (dim)
open Summit.Model.Over (Kernels)
open Transport.Frame (rowsOf irreg IsSharp)
open FormsAsCovers.Shear (tw)
open Grand.Limit (Divisors IsConvex)
open Spans (Slide)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a c e g h : Deg H} {δ : ℝ}
  {M' : Y.Mod H} {U Z : GradedSubmodules M} {V V' : GradedSubmodules M'} {Γ : Set (Deg H)} {κ ω : ℝ}
variable [EquationSet P] [NeZero d]

variable (X) in
def Fine (h : Deg H) : Prop := AreSmall X.self EquationSet.D (slack d • h)

theorem Fine.le {x : ℝ} (s : Fine X h) (nef : IsConvex h.1) (l : slack d ≤ x) : AreSmall Y EquationSet.D (x • h) :=
  fun Z m => (s Z m).imp_right (.imp fun _ => .imp_right fun k => Dom.of_le (A := X.self.all.rich H) nef k l)

theorem Fine.more {h' : Deg H} (s : Fine X h) (l : IsConvex (h' - h).1) : Fine X h' :=
  fun Z m => (s Z m).imp_right (.imp fun _ => .imp_right fun k => Dom.mono k (smul_sub (slack d) h' h ▸ (X.self.all.rich H).nef.smul_mem (slack_pos d).le l))

theorem kills_twist {Z} (k : Summit.Model.Over.Kills M Z) (g) : Summit.Model.Over.Kills (M.twist g) Z := fun a b l =>
  (congrArg (fun v => M.act (a + g) (b + g) (Y.all.of v 1)) (add_sub_add_right_eq_sub b a g).symm).trans (k (a + g) (b + g) ((add_right_comm ..).trans_le (add_le_add_left l g.1)))

structure IsSlim (M : Y.Mod H) (k : Deg H) (κ ω : ℝ) : Prop extends old : Rough.IsSlim M k κ ω where
  kills : ∀ Z ∈ EquationSet.D, Summit.Model.Over.Kills M Z

variable (X) in
abbrev IsTest (t : Test H) := IsTestOn X EquationSet.D t

variable (X) in
def IsSlight (h : Deg H) (κ x m : ℝ) (p : Deg H → ℝ) : Prop := ∀ ⦃t A B⦄, IsTest X t h A B κ → |t p| ≤ A * x + B * m

theorem _root_.FormsAsCovers.Summit.Products.Rough.IsSmall.slightOn {K x m p} (s : IsSmall Y EquationSet.D h K κ x m p) (nef : IsConvex h.1) (one : 1 ≤ K) : IsSlight X h κ x m p :=
  fun _ _ _ t => s.le t.nonneg fun _ _ f => t.bounded (f.of_subset fun _ i => (i.congr (one_smul ℝ h).symm rfl).of_le nef one)

structure IsBase (M : Y.Mod H) (h c : Deg H) (κ ω : ℝ) : Prop where
  sheaf : IsSheaf M
  first : IsConvex (c - h).1
  mem : κ ∈ Set.Ioc 0 1
  tame : IsTame h κ ω ((tw _ _ ((constants d).o • h)).obj (sheaf.toSheaf.twist _ first).cx)
  kills : ∀ Z ∈ EquationSet.D, Summit.Model.Over.Kills M Z
  small : Fine X h

theorem IsBase.mono {ω'} (b : IsBase M h c κ ω) (l : ω ≤ ω') : IsBase M h c κ ω' := ⟨b.1, b.2, b.3, b.4.mono l, b.5, b.6⟩

abbrev IsBase.span (b : IsBase M h c κ ω) (am : IsAmple (Y.all.rich H) h) (Z : GradedSubmodules M) := Rough.span am (b.1.toSheaf.twist _ b.2) (twist Z _)

set_option maxHeartbeats 1000000 in
theorem IsBase.piece (b : IsBase M h c κ ω) (am : IsAmple (Y.all.rich H) h) {W} (t : IsExt (b.span am U).T.A (b.span am Z).T.A W) (band : Robustness.Ranks.Band (frame am) W) :
    letI V := (tw _ _ ((constants d).o • h)).obj W
    IsPiece (sharp am) EquationSet.D h (constants d).C₀ V ∧ IsTame h κ (4 * |Transport.Frame.cutCostErrorConstant d (constants d).C₀| * ω) V ∧ centred h c Z - centred h c U = V.obj.chi := by
  let τ := tw (Y.all.axes H) Y.Cᵐᵒᵖ ((constants d).o • h)
  have fine := isFine_twist_of_two_le am (D := EquationSet.D) (b.1.toSheaf.twist _ b.2) (fun Z m => kills_twist (b.kills Z m) _)
    (constants d).two; have := Real.pi_gt_three
  refine ⟨isPiece_of (isSharp_sharp am) (b.small.le am.cv (min_le_left ..)) fine ⟨.quot (isPart_span (b.span am Z) ((isSharp_sharp am).narrow fine.1).1).1 (t.map τ)
    (Slicing.below.mono (σ := (sharp am).toSlicing) (b.span am U).T.below (by linarith only [this])), Slicing.above.mono (σ := (sharp am).toSlicing) band.1 (by linarith only [this]),
    Slicing.below.mono (σ := (sharp am).toSlicing) band.2 (by linarith only [this])⟩,
    ((isTame_span am (b.span am U) b.tame).of_le (isTame_span am (b.span am Z) b.tame) fun _ s => s.le₃ (t.map τ)).mono (by linarith only), ?_⟩
  rw [centred_eq am b.1 b.2, centred_eq am b.1 b.2]; exact funext fun a => sub_eq_of_eq_add' (additive_chi a (t.map τ))

set_option maxHeartbeats 4000000 in
variable (d) in
theorem exists_long (K : ℝ) : ∀ᶠ N : ℕ in atTop, ∃ C ≥ 0, ∀ {P : Type} [Divisors P] [EquationSet P] {X : Summit.Model P d} {Y : X.Over} {H} {M' : Y.Mod H} {h c' : Deg H} {κ ω}, X.IsBig H →
    IsAmple (Y.all.rich H) h → IsBase M' h c' κ ω → ∃ φ : GradedSubmodules M' → ℝ, (∀ {V δ}, IsNear (GradedSubmodules.mod V) h (ray h c' N) δ → |φ V| ≤ C * δ) ∧
    ∀ {M : Y.Mod H} {c e} {f : Slide M M' e} {U Z V V' δ}, c + e = c' → IsBase M h c κ ω → IsNear (GradedSubmodules.mod U) h (ray h c N) δ → IsNear (GradedSubmodules.mod Z) h (ray h c N) δ →
      Step f U Z V V' (ray h c N) δ → IsSmall Y.flat EquationSet.D h K κ (C * δ + (φ V' - φ V)) (C * ω) (centred h c' V' - centred h c' V - (centred h c Z - centred h c U)) := by
  obtain ⟨n, D, D0, near⟩ := exists_rounding d
  obtain ⟨B, B0, cones⟩ := exists_cones d K (constants d).one.1 (constants d).sum (constants d).all
  obtain ⟨u, deg, q, eq⟩ := Transport.Frame.exists_quot d (p := 1) (by simp) (∑ j, ((constants d).z j).re • .X ^ (j.1 + (constants d).o))
  obtain ⟨S, S0, hS⟩ : ∃ S ≥ 0, ∑ j ∈ range (d + 1), |u.coeff j| = S := ⟨_, sum_nonneg fun _ _ => abs_nonneg _, rfl⟩
  have one := zero_le_one.trans (constants d).one.1; have two := zero_le_one.trans (constants d).one.2
  have weigh {x : ℕ → ℝ} {δ} (l : ∀ j ≤ d, |x j| ≤ δ) : |∑ j ∈ range (d + 1), u.coeff j * x j| ≤ S * δ := by
    grw [abs_sum_le_sum_abs, ← hS, sum_mul]; exact sum_le_sum fun j m => by grw [abs_mul, l j (mem_range_succ_iff.1 m)]
  obtain ⟨C, C0, l₁, l₂⟩ := ((eventually_ge_atTop (0 : ℝ)).and ((eventually_ge_atTop (B * (constants d).C₀ * (50 * (S * (2 * D + 1)) + 10 ^ 17 * (D + (constants d).C * (1 + D))))).and
    (eventually_ge_atTop (B * (8 * |Transport.Frame.cutCostErrorConstant d (constants d).C₀|))))).exists
  filter_upwards [eventually_ge_atTop (d + 1 + n + (constants d).b)] with N long
  refine ⟨C, C0, fun {P _ _ X Y H M' h c' κ ω} big am base => ?_⟩
  have on {c : Deg H} {j N : ℕ} (l : j < N) : j • h + (c - h) ∈ ray h c N := ⟨j - 1, abs_le.2 (by omega), by module⟩
  have rows {M : Y.Mod H} {c Z δ} (b : IsBase M h c κ ω) (r : IsNear (GradedSubmodules.mod Z) h (ray h c N) δ) (j : ℕ) (l : j ≤ d) :
      |hilbert h c Z (j • h + (c - h)) - dm (Z.1 (j • h + (c - h)))| ≤ D * δ := (near am b.1 b.2 (r.mono ray_mono)).2.2 _ (convex_of (convex_nsmul am.cv j))
    (convex_of (convex_smul am.cv (t := d + 2 - j) (sub_nonneg.2 (by norm_cast; omega)))) (r.mono (ray_trans (on (Nat.lt_succ_of_le l))))
  have proj := proj_eq (isSharp_sharp am) deg eq
  let z {M : Y.Mod H} {c} (b : IsBase M h c κ ω) (Z : GradedSubmodules M) := b.span am Z
  refine ⟨fun V => -(B * (constants d).C₀ * (50 * ∑ j ∈ range (d + 1), u.coeff j * (hilbert h c' V (j • h + (c' - h)) - dm (V.1 (j • h + (c' - h)))) +
    10 ^ 17 * (constants d).C * (z base V).escape ((constants d).b • h))), fun {V δ} r => ?_, fun {M c e f U Z V V' δ} eq b left right step => ?_⟩
  · have := base.1.lengths; have := r.nonneg am
    have l : |(z base V).escape ((constants d).b • h)| ≤ D * δ := (abs_of_nonneg (ex_nonneg ..)).trans_le (near am base.1 base.2 (r.mono ray_mono)).2.1
    grw [abs_neg, abs_mul, abs_add_le, abs_mul 50, abs_mul (10 ^ 17 * _), weigh (rows base r), l, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity), ← l₁, ← sub_nonneg]
    ring_nf; positivity
  have := base.1.lengths; have := b.1.lengths; have δ0 := left.nonneg am
  have row (a) : a + (c - h) + e = a + (c' - h) := by rw [← eq]; module
  let g : (b.1.toSheaf.twist _ b.2).M ⟶ (base.1.toSheaf.twist _ base.2).M :=
    ⟨fun a => ModuleCat.ofHom (f.app (a + (c - h)) (a + (c' - h))), fun a b x => ModuleCat.hom_ext (LinearMap.ext (f.comm (row a) (row b) x))⟩
  obtain ⟨W, W', T, t₁, t₂, t, b₁, b₂, mass⟩ := exists_step' ((constants d).window (isSharp_sharp am)) (z b U) (z b Z) (z base V) (z base V') g
    ((base.1.toSheaf.twist _ base.2).regular _ (convex_nsmul am.cv _)) (fun _ => step.le.1 _) (fun _ => step.le.2 _)
    (fun a => by have := (step.maps (a + (c - h))).1; rwa [row] at this) fun a => by have := (step.maps (a + (c - h))).2; rwa [row] at this
  let τ := tw (Y.all.axes H) Y.Cᵐᵒᵖ ((constants d).o • h)
  obtain ⟨p₁, s₁, e₁⟩ := b.piece am t₁ b₁
  obtain ⟨p₂, s₂, e₂⟩ := base.piece am t₂ b₂
  have chi : centred h c' V' - centred h c' V - (centred h c Z - centred h c U) = (τ.obj T).obj.chi := by
    rw [e₁, e₂]; exact funext fun a => sub_eq_of_eq_add' (additive_chi a (t.map τ))
  rw [chi]
  refine (cones (Y := Y) big (b.small.le am.cv (min_le_left ..)) (isSharp_sharp am) b.mem (t.map τ) p₁ p₂ (s₁.of_le s₂ fun _ s => s.le₃ (t.map τ))).mono ?_ (by have := b.tame.nonneg; grw [← l₂]; linarith only)
  have value (a) : T.obj.chi a = hilbert h c' V' (a + (c' - h)) - hilbert h c' V (a + (c' - h)) - (hilbert h c Z (a + (c - h)) - hilbert h c U (a + (c - h))) := by
    simpa only [centred, origin, τ, chi_twist, shift_apply, Pi.sub_apply, ← add_assoc, sub_add_cancel] using congrFun chi.symm (a - (constants d).o • h)
  have low := weigh (x := fun j => T.obj.chi (j • h) - ((hilbert h c' V' (j • h + (c' - h)) - dm (V'.1 (j • h + (c' - h)))) -
      (hilbert h c' V (j • h + (c' - h)) - dm (V.1 (j • h + (c' - h)))))) (δ := (2 * D + 1) * δ) fun j l => by
    have x := abs_le.1 (rows b left j l); have y := abs_le.1 (rows b right j l); have w := abs_le.1 (step.abs_le (on (j := j) (by omega)) (row _))
    rw [value, abs_le]; constructor <;> linarith only [x, y, w]
  simp only [mul_sub (u.coeff _) (T.obj.chi _), mul_sub (u.coeff _) (_ - _), sum_sub_distrib, ← proj] at low
  have coker := step.coker _ (on (j := (constants d).b) (by omega))
  rw [row] at coker
  have last {s m p x y l k e v v' : ℝ} (h₁ : s ≤ (constants d).C₀ * m) (h₂ : m ≤ -(50 * p) + 10 ^ 17 * (l + (constants d).C * (k + e + v - v')))
      (h₃ : |p - (y - x)| ≤ S * ((2 * D + 1) * δ)) (h₄ : l ≤ D * δ) (h₅ : k ≤ δ) (h₆ : e ≤ D * δ) :
      B * s ≤ C * δ + (-(B * (constants d).C₀ * (50 * y + 10 ^ 17 * (constants d).C * v')) - -(B * (constants d).C₀ * (50 * x + 10 ^ 17 * (constants d).C * v))) := by
    clear * - h₁ h₂ h₃ h₄ h₅ h₆ l₁ δ0 B0 one two
    grw [h₁, h₂, h₄, h₅, h₆, ← l₁]; linarith only [mul_le_mul_of_nonneg_left (abs_le.1 h₃).1 (mul_nonneg B0 one)]
  exact last (by rw [Stability.mass_comap]; exact (isSharp_sharp am).le_mass _) mass low (near am b.1 b.2 (left.mono ray_mono)).1 coker (near am b.1 b.2 (right.mono ray_mono)).2.1

end FormsAsCovers.Summit.Products.Rough.SmallEquations

namespace FormsAsCovers.Summit.Products.Rough.SmallEquations
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes GenericFibreTheory.Rational Finset Filter Topology Real ZeroObject FormsAsCovers.Summit.Transport FormsAsCovers.Summit.Transport.Frame
open FormsAsCovers.Summit.Model (dim reach)
open FormsAsCovers.Summit.Model.Over (Kernels AreUniformlyThick)
open FormsAsCovers.Language.Thick (coh)
open FormsAsCovers.Shear (tw)
open Grand.Limit (Divisors IsConvex)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {h k g v : Deg H} {E F : Y.Cx H} {κ θ x y m n c C K : ℝ} {p q : Deg H → ℝ}
variable [EquationSet P] [NeZero d]

set_option maxHeartbeats 800000 in
theorem exists_limit {F : ℕ → Y.Cx H} (tiny : Fine X h) (big : X.IsBig H) (am : IsAmple (Y.all.rich H) h) (hκ : κ ∈ Set.Ioc 0 1) (l : d + 1 ≤ K) {w : ℕ → ℝ} (w0 : ∀ n, 0 < w n)
    (light : ∀ n, w n ≤ 1) (zero : Tendsto (fun q => w q.1) tripleUltrafilter.1 (𝓝 0)) (neat : ∀ n, IsNearlyRegularComplex (Y.all.rich H) (defects Y H EquationSet.D) ((26 * K) • h) 0 (F n))
    (t : ∀ n, IsTame h κ (c / w n) (F n)) : ∃ G : Y.flat.Cx H, IsFine EquationSet.D (K • h) G ∧ IsTame h κ (limitClosureConstantCost d * c) G ∧
      ∀ a, Dom (Y.all.rich H) (K • h) a → Tests.Mods.row G a = G.obj.chi a ∧ Tendsto (fun q => w q.1 * (F q.1).obj.chi a) tripleUltrafilter.1 (𝓝 (G.obj.chi a)) := by
  have K0 : 0 < K := d.cast_add_one_pos.trans_le l
  have c0 : 0 ≤ c := by simpa using (le_div_iff₀ (w0 0)).1 (t 0).nonneg
  have := slope_pos d; have := cost_twist_constant_pos d 1
  have defect := (tiny.le (Y := Y) (x := 1) am.cv (by simp [slack])).isDefect (am.smul one_pos).nef
  have below n : w n * size h (F n) ≤ c := (le_div_iff₀' (w0 n)).1 (t n).size
  have bound {K a} (m : Dom (Y.all.rich H) (K • h) a) n : w n * len ((coh 0 (F n)).obj a) ≤ cost d K * c := by
    have := w0 n; have := cost_twist_constant_pos d K; grw [len_le_row, row_le am.nef m, mul_left_comm, below]
  have wide {a} (m : Dom (Y.all.rich H) (K • h) a) := m.of_le (y := 26 * K) am.nef (by linarith)
  choose M multiple _ even using fun n => exists_scaled (finite_rowsOf (F n)) (w0 n).le (light n)
  have m n : Scales (w n) (F n) (M n) := ⟨(w0 n).le, multiple n, fun _ => QuaternionForms.Rk_ne_top Module.Finite.fg_top _⟩
  have near n a (i : Dom (Y.all.rich H) (K • h) a) : w n * irreg (F n) a ≤ w n ∧ NearEven (M n) a ⌈cost d K * c + 1⌉₊ (w n) := by
    have := w0 n
    refine ⟨mul_le_of_le_one_right this.le ((neat n (wide i)).1.trans zero_le_one), mul_one (w n) ▸
      even n zero_le_one (nearEven_of_lt ?_ ((length_gradedPoints_obj ..).trans_le (ENNReal.ofReal_le_natCast.2 (Nat.le_ceil _)))) ?_⟩
    · exact ((defect _ (.inl rfl)).ofReal ..).trans_lt ((ENNReal.ofReal_lt_ofReal_iff one_pos).2 (((neat n (wide i)).2 _ (.inl rfl)).trans_lt one_pos))
    · grw [(Nat.ceil_lt_add_one (len_nonneg _)).le, mul_add_one, bound i, light n, ← Nat.le_ceil]
  obtain ⟨L⟩ := Model.Over.nonempty_flat (M := fun q => M q.1) big (fun a => let ⟨K, i⟩ := (am.eventually a).exists
    ⟨_, fun q => (ENNReal.ofReal_toReal ((m _).3 a)).ge.trans (ENNReal.ofReal_le_natCast.2 ((((m _).dim_eq a).trans_le (bound i _)).trans (Nat.le_ceil _)))⟩)
    (areThick_of_tame am hκ (fun _ => m _) (fun _ => w0 _) (fun _ => t _) (fun _ => (w0 _).le) zero fun q a i => near q.1 a (i.of_le am.nef l))
  obtain ⟨R⟩ := L.rounding (am.smul K0) fun 𝔸 _ a i => by
    have k n := (m n).gap_le fun p l => (neat n ((i p l).congr (smul_smul ..) rfl)).1
    exact squeeze_zero (fun _ => (k _).1) (fun q => (k _).2.trans (by simp)) tendsto_const_nhds
  have first {n} (j : n ∈ range (d + 1)) := (dom_row (v := 0) am.nef j l (.zero (by simpa using am.nef))).1
  have kernels θ (i : θ ∈ Set.Ioc (0 : ℝ) 1) n (j : n ∈ range (d + 1)) : Kernels L.mod (n • h) ((θ / 2) • h) ((1 + cost d 1) * c * θ ^ κ) := by
    obtain ⟨δ, δ0, nef⟩ := id am
    have p := half_pos i.1
    refine kernels_flat L (fun _ => (w0 _).le) zero (fun q => (near q.1 _ (first j)).2) big (mul_pos p δ0)
      (am.smul p).nef fun q => (kernels_of_tame (m _) (w0 _) (t _) am.nef i (am.smul i.1).nef (by simp) j).1.anti ((m _).3 _) ?_
    rw [show θ • h - ((θ / 2) • h + (θ / 2 * δ) • (convex P).polar H) = (θ / 2) • (h - δ • (convex P).polar H) by module]
    exact (Y.all.rich H).nef.smul_mem p.le nef
  have total {f : ℕ → ℝ} {y} (l : ∀ n ∈ range (d + 1), f n ≤ y) : ∑ n ∈ range (d + 1), f n ≤ (d + 1) * y := by simpa using sum_le_card_nsmul _ _ _ l
  have small : size h R.cx ≤ (d + 1) * c := (size_eq_sum ..).trans_le <| total fun n j => (R.row_eq (first j)).trans_le <| le_of_tendsto' (L.tendsto_dim _) fun q => by
    have := w0 q.1
    grw [(m _).dim_eq, len_le_row, ← below q.1, size_eq_sum, ← single_le_sum (fun _ _ => Tests.Mods.row_nonneg) j]
  have tame : IsTame h κ (limitClosureConstantCost d * c) R.cx := by
    rw [limitClosureConstantCost, mul_assoc]
    refine .of_thin hκ am.nef one_le_two (by grw [small, coneLimitCostConstant, ← sub_nonneg]; ring_nf; positivity) fun θ i => ?_
    have := i.1; have := size_nonneg h R.cx
    grw [R.thinAt_le am l (half_pos i.1).le (by linarith [i.2]) (by positivity) (kernels θ i), small, (half_le_self i.1.le).trans (le_rpow hκ i), coneLimitCostConstant, ← sub_nonneg]
    ring_nf; positivity
  refine ⟨R.cx, ⟨R.regular fun _ => id, tame.isThick hκ am, R.isOver (fun a i => isOver_flat L (fun _ => (w0 _).le) zero fun q => (near q.1 a i).2) fun Z mem a i b _ e => ?_⟩, tame, fun a i => ?_⟩
  · obtain ⟨pos, g, rfl, -⟩ := tiny Z mem
    obtain rfl : a + g = b := Subtype.ext e
    refine (L.reach_mod (Y.flat.all.one (by simpa))).trans ?_
    rw [map_one, ← map_one Y.seq]
    refine tendsto_nhds_unique (L.tendsto_reach (s := 1) fun _ => Y.all.one (by simpa)) (squeeze_zero (fun _ => Model.reach_nonneg) (fun q => ?_) tendsto_const_nhds)
    rw [(m _).reach_eq, add_sub_cancel_left, ← Transport.Frame.stray_support]
    exact mul_nonpos_of_nonneg_of_nonpos (w0 _).le ((neat _ (wide i)).2 _ (.inr ⟨g, mem, rfl⟩))
  rw [R.chi_eq i]
  exact ⟨R.row_eq i, (L.tendsto_dim a).congr fun q => by rw [(m _).dim_eq, sub_eq_zero.1 (abs_nonpos_iff.1 ((abs_chi_le ..).trans (neat q.1 (wide i)).1))]⟩

theorem exists_merge {I : Type} [Fintype I] {F : I → Y.Cx H} {v} (tiny : AreSmall Y EquationSet.D v) (cv : v ∈ (Y.all.rich H).nef)
    (f : ∀ i, IsNearlyRegularComplex (Y.all.rich H) (defects Y H EquationSet.D) h 0 (F i)) (k : I → ℕ) :
    ∃ G, IsNearlyRegularComplex (Y.all.rich H) (defects Y H EquationSet.D) h 0 G ∧ (∀ a, G.obj.chi a = ∑ i, k i * (F i).obj.chi a) ∧ ∀ μ : Y.Cx H → ℝ, IsSize μ → μ G ≤ ∑ i, k i * μ (F i) := by
  classical
  have defect := tiny.isDefect cv
  obtain ⟨s, rfl⟩ : ∃ s : Multiset I, (s.count ·) = k := ⟨(Finsupp.equivFunOnFinite.symm k).toMultiset, by simp⟩
  induction s using Multiset.induction with
  | empty => exact ⟨0, .zero defect, fun a => by simpa using (GenericFibreTheory.Test.additive_chi a).zero (isZero_zero (Y.Cx H)), fun μ s => by simp [s.zero]⟩
  | cons i s ih =>
    obtain ⟨G, n, chi, le⟩ := ih
    have t := IsExt.biprod G (F i); have n' := f i
    refine ⟨G ⊞ F i, fun a m => ⟨(Robustness.Ranks.irreg_ext t a).trans (add_nonpos (n m).1 (n' m).1), fun δ j =>
      ((defect δ j).stray_sum (Ordinary.spaces _ _ [] 0) G (F i) a).trans (add_nonpos ((n m).2 δ j) ((n' m).2 δ j))⟩,
      fun a => (GenericFibreTheory.Test.additive_chi a t).trans ?_, fun μ s => (s.le_add t).trans ?_⟩ <;> simp [Multiset.count_cons, add_mul, sum_add_distrib, chi, *]

theorem limit {p : ℕ → Deg H → ℝ} (tiny : Fine X h) (s : ∀ n, IsSmall Y EquationSet.D h (26 * K + 1) κ x m (p n)) (big : X.IsBig H) (am : IsAmple (Y.all.rich H) h) (hκ : κ ∈ Set.Ioc 0 1)
    (l : d + 1 ≤ K) : ∃ f, IsPoly f ∧ IsSlight X h κ (2 * x) (2 * limitClosureConstantCost d * m) f ∧ ∀ a, Dom (Y.all.rich H) (K • h) a → Tendsto (p ·.1 a) tripleUltrafilter.1 (𝓝 (f a)) := by
  have one := tiny.le (Y := Y) (x := 1) am.cv (by simp [slack])
  choose I _ F u c fine eq small tame using s
  have zero : Tendsto (fun q : ℕ × ℕ × ℕ => 1 / (q.1 + 1 : ℝ)) tripleUltrafilter.1 (𝓝 0) := (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop).comp tendsto_stage
  choose N large huge using fun n : ℕ => exists_ge_ge (n + 1 : ℝ) ((n + 1) * ∑ i, size h (F n i))
  have N0 n : 0 < N n := n.cast_add_one_pos.trans_le (large n)
  have half (v : ∀ n, I n → ℝ) (pos : ∀ n i, 0 ≤ v n i) (le : ∀ n i, v n i ≤ |u n i|) : ∃ f, IsPoly f ∧ IsSmall Y.flat EquationSet.D h K κ x (limitClosureConstantCost d * m) f ∧
      ∀ a, Dom (Y.all.rich H) (K • h) a → Tendsto (fun q => ∑ i, v q.1 i * (F q.1 i).obj.chi a) tripleUltrafilter.1 (𝓝 (f a)) := by
    choose G neat chi sum using fun n => exists_merge (h := (26 * K) • h) one (am.smul one_pos).nef
      (fun i => (fine n i).1.isNearlyRegularComplex_of_isFine one (Dom.refl (am.smul one_pos).nef).congr) fun i => ⌊N n * v n i⌋₊
    replace sum (n) {μ} (s : IsSize μ) : μ (G n) ≤ N n * ∑ i, |u n i| * μ (F n i) := by
      grw [sum n μ s, mul_sum]; refine sum_le_sum fun i _ => ?_
      have := s.nonneg (F n i); have := pos n i; have := N0 n; grw [Nat.floor_le (by positivity), le, mul_assoc]
    obtain ⟨E, f, t, lim⟩ := exists_limit (c := m) (w := fun n => 1 / N n) tiny big am hκ l (fun n => one_div_pos.2 (N0 n)) (fun n => div_le_one_of_le₀ (le_trans (by simp) (large n)) (N0 n).le)
      (squeeze_zero (fun _ => (one_div_pos.2 (N0 _)).le) (fun _ => one_div_le_one_div_of_le (by positivity) (large _)) zero) neat
      fun n θ i => by
        have := i.1; have := N0 n
        grw [Transport.gauge, thinAt, sum n (isSize_thin ..), sum n (isSize_size h), div_div_eq_mul_div, div_one, ← tame n, mul_comm _ (N n), mul_left_comm, ← mul_add, mul_assoc,
          mul_sum, sum_mul, ← sum_add_distrib]
        gcongr with j; grw [mul_assoc, ← (fine n j).2 θ i, Transport.gauge]; linarith only
    have first {n} (j : n ∈ range (d + 1)) := lim _ (dom_row (v := 0) am.nef j l (.zero (by simpa using am.nef))).1
    refine ⟨_, .chi E, ⟨Unit, inferInstance, fun _ => E, 1, _, fun _ => ⟨f, t⟩, by simp, ?_, by simp⟩, fun a i => ?_⟩
    · suffices size h E ≤ x by simpa
      rw [size_eq_sum, sum_congr rfl fun _ j => (first j).1]
      refine le_of_tendsto' (tendsto_finsetSum _ fun _ j => (first j).2) fun q => ?_
      have := N0 q.1
      grw [← mul_sum, one_div, inv_mul_le_iff₀ (by positivity), ← small q.1, ← sum _ (isSize_size h), size_eq_sum]
      exact sum_le_sum fun n j => by
        linarith [(abs_le.1 (abs_chi_le (G q.1) (n • h))).2, len_le_row 0 (n • h) (G q.1),
          (neat q.1 (dom_row (v := 0) am.nef j (by linarith [d.cast_nonneg (α := ℝ)]) (.zero (by simpa using am.nef))).1).1]
    refine (lim a i).2.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun ⟨n, _⟩ => ?_) (mul_zero (cost d K) ▸ zero.const_mul _))
    have := N0 n; have := cost_twist_constant_pos d K
    have each (j) : |1 / N n * (⌊N n * v n j⌋₊ * (F n j).obj.chi a) - v n j * (F n j).obj.chi a| ≤ 1 / N n * (cost d K * size h (F n j)) := by
      have e := sub_eq_zero.1 (abs_nonpos_iff.1 ((abs_chi_le ..).trans ((fine n j).1.regular.irreg (i.of_le am.nef (by linarith [d.cast_nonneg (α := ℝ)]))).le))
      have k := Nat.abs_floor_sub_le (mul_nonneg (N0 n).le (pos n j))
      rw [show 1 / N n * (⌊N n * v n j⌋₊ * (F n j).obj.chi a) - v n j * (F n j).obj.chi a = 1 / N n * ((⌊N n * v n j⌋₊ - N n * v n j) * (F n j).obj.chi a) by field_simp]
      grw [abs_mul, abs_mul, abs_of_pos (by positivity), k, one_mul, e, abs_of_nonneg (len_nonneg _), len_le_row, row_le am.nef i]
    dsimp only
    grw [Real.dist_eq, chi, mul_sum, ← sum_sub_distrib, abs_sum_le_sum_abs, sum_le_sum fun j _ => each j, ← mul_sum, ← mul_sum, (le_div_iff₀' n.cast_add_one_pos).2 (huge n)]
    exact le_of_eq (by field_simp)
  obtain ⟨f, a, s, lf⟩ := half (fun n i => max (u n i) 0) (by simp) (by simp [le_abs_self])
  obtain ⟨g, b, t, lg⟩ := half (fun n i => max (-u n i) 0) (by simp) (by simp [neg_le_abs])
  refine ⟨_, a.add (b.smul (-1)), ((s.add (t.smul _)).mono (by simp [two_mul]) (by simp [two_mul, add_mul])).slightOn am.nef (by linarith [d.cast_nonneg (α := ℝ)]), fun a i => ?_⟩
  simpa [eq, ← sum_sub_distrib, ← sub_mul, ← sub_eq_add_neg] using (lf a i).sub (lg a i)

end FormsAsCovers.Summit.Products.Rough.SmallEquations
