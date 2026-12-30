import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.DeepSheafBounds
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.IterationEstimates

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Transport
open CategoryTheory RamanujanBound RamanujanBound.Axes Filter Real Topology
open RamanujanBound.Descent (cone)
open Grand.Limit (Divisors IsConvex)
open Tests.Filtration (of_mem of_mul)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (Summit.convex P).Convex} {t : Test H} {D : Set (P → ℝ)} {h h' f : Deg H}
  {c δ κ ε B : ℝ} {n e C C' : ℕ}

variable (Y) in
theorem exists_scalar (φ : X.E n) : ∃ x y : Subring.center Y.Ring, x.1 ∈ Y.all.sec (X.val n · φ) ∧ y.1 ∈ Y.all.sec (X.val n · (-φ)) ∧ y.1 * x = 1 := by
  have (m : ℕ) : ∃ g : X.E n →+ X.E m, n ≤ m → ∀ p, (X.val m p).comp g = X.val n p :=
    if l : n ≤ m then (X.mono l).imp fun _ h _ => h.2 else ⟨0, fun k => (l k).elim⟩
  choose g hg using this
  have mem φ : (fun m => (Y.variety m).unit (g m φ)) ∈ Y.all.sec (X.val n · φ) := (Tests.Tower.mem_sec (T := Y.tower) (Q := fun m G => G (g m φ))
    (Summit.Model.Near.of_eq (fun m => ⟨{g m φ}, by simp, rfl⟩) (Eventually.mono (Nat.hyperfilter_le_atTop (eventually_ge_atTop n)) fun m l =>
      funext fun p => DFunLike.congr_fun (hg m l p) φ))).2 (.of_mem fun m => (Y.variety m).unit_mem fun _ => le_rfl)
  have central φ : (fun m => (Y.variety m).unit (g m φ)) ∈ Subring.center Y.Ring :=
    Subring.mem_center_iff.2 fun s => funext fun m => ((Y.variety m).commute_unit _ (s m)).symm
  exact ⟨⟨_, central φ⟩, ⟨_, central (-φ)⟩, mem _, mem _, funext fun m => ((Y.variety m).unit.map_add_eq_mul ..).symm.trans (by simp)⟩

variable (Y) in
theorem exists_line (φ : X.E n) (eq : ∀ p, f.1 p = max 0 (X.val n p φ)) : ∃ L : (Y.all.axes H).Line, L.deg = f ∧ L.x = Y.all.cen f 1 ∧ L.x.1 ∈ injective Y H := by
  obtain ⟨x, y, a, b, inv⟩ := exists_scalar Y φ
  let u : Deg H := ⟨(X.val n · φ), 0, by simpa using! Divisors.unit_mem (X.unit n φ), by simpa using! Divisors.unit_mem (neg_mem (X.unit n φ))⟩
  have mem : Y.all.of (f - u) 1 ∈ Ideal.span {(Y.all.cen f 1).1, (Y.all.cen f x).1} := by
    rw [← inv, of_mul (g := -u) (g' := f) (Y.sec_le (fun p => by simp [u]) b) (Y.sec_le (fun p => by simp [eq]) a) (neg_add_eq_sub ..)]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (.inr rfl))
  refine ⟨{ deg := f, x := Y.all.cen f 1, y := Y.all.cen f x, x_mem := of_mem .., y_mem := of_mem .., noZero := fun i => ?_ }, rfl, rfl, f, 1,
    Y.all.one fun p => by simp [eq], isUnit_one, rfl⟩
  exact ((Y.all.cox H).apart (g := f) (g' := f - u) (funext fun p => by change min (f.1 p) (f.1 p - X.val n p φ) = 0; grind) i).imp fun _ k =>
    Ideal.span_le.2 (Set.pair_subset (Ideal.subset_span (.inl rfl)) mem) k

variable (X) in
structure Slopes (t : Test H) (h f : Deg H) (B : ℝ) : Prop where
  bound (Y : X.Over) {p : ℕ} : 0 < p → ∃ Λ ≥ 0, ∀ E : Y.Cx H, IsThick E → IsIso (Shear.sec (Y.all.cen (p • f) 1) (p • f) E) → |value t E| ≤ Λ * size h E
  fibre {Y : X.Over} (L : (Y.all.axes H).Line) {p : ℕ} {E : Y.Cx H} : 0 < p → L.deg = p • f → IsThick E →
    letI F := cone (Shear.sec L.x L.deg E); |value t F| ≤ B * size h F

theorem Slopes.onFibres (s : Slopes X t h f B) (B0 : 0 ≤ B) (φ : X.E n) (eq : ∀ p, f.1 p = max 0 (X.val n p φ)) (dom : Dom (X.self.all.rich H) h' h)
    (frame : ∀ Y : X.Over, ∃ σ : Stability (Y.Cx H), Rounds h' 1 c σ) {p : ℕ} (p0 : 0 < p) (m g) : OnFibres X t D h' (p • f) c m (B * cost d 1) g := fun Y => by
  obtain ⟨σ, r⟩ := frame Y
  obtain ⟨L, deg, first, -⟩ := exists_line (f := p • f) Y (p • φ) fun q => by simp [eq, mul_max_of_nonneg]
  obtain ⟨Λ, Λ0, bound⟩ := s.bound Y p0
  rw [← first, ← deg] at bound
  have l (E : Y.Cx H) := size_le (A := Y.all.rich H) (K := 1) (h := h') (a := h) dom.nef (by rwa [one_smul]) E
  exact ⟨σ, L, r, deg, .inl ⟨⟨_, mul_nonneg Λ0 (cost_twist_constant_pos d 1).le, fun E k i => by grw [bound E k i, l, mul_assoc]⟩,
    fun E j k => (s.fibre (Shear.move L j) p0 deg k).trans ((mul_le_mul_of_nonneg_left (l _) B0).trans_eq (mul_assoc ..).symm)⟩⟩

variable (X) in
def BoundsTame (C δ : ℝ) : Prop := ∀ n e j : ℕ, ∀ κ > (0 : ℝ), ∀ ε > 0, ∀ᶠ L : ℝ in atTop,
  ∀ ⦃I : Type⦄ ⦃l : Filter I⦄ ⦃H : I → (convex P).Convex⦄ ⦃t : ∀ i, Test (H i)⦄ ⦃D⦄ ⦃h f Z h' : ∀ i, Deg (H i)⦄, ∀ w ≤ exp (-(κ * L)), ∀ B ∈ Set.Icc 0 (L ^ j),
  (∀ᶠ i in l, X.IsBig (H i) ∧ IsAmple (X.self.all.rich (H i)) (h i) ∧ AreSmall X.self (D i) (δ • h i) ∧ Dom (X.self.all.rich (H i)) (δ • h i) (Z i) ∧
    Nonempty (Polar X n e w (h i) (f i) (Z i)) ∧ Slopes X (t i) (h i) (f i) B ∧ IsConvex (h' i - h i - exp (κ * L) • f i).1) →
  Deep X l t D h (L ^ j) → Deep X l t (fun i => insert (Z i).1 (D i)) h B → HasNormBoundUpToThinness X l t D h' (· ^ κ) (C * B) ε

set_option maxHeartbeats 800000 in
theorem boundsTame (δ0 : 0 < δ) (rate : ∀ n e, ∃ C', HasRate X c δ C n e C') (frames : HasFrames d 1 c) : BoundsTame X (δ⁻¹ * cost d 1) δ := by
  intro n e j κ κ0 ε ε0
  obtain ⟨C', rate⟩ := rate n e
  have c1 := cost_one_le_constant d 1
  obtain ⟨η, total, η0, η1⟩ := ((((tendsto_id.mono_left (nhdsWithin_le_nhds (a := 0))).const_mul (δ⁻¹ * (3 + 2 * cost d 1))).eventually_le_const (u := ε)
    (by simpa)).and (Ioc_mem_nhdsGT one_pos)).exists
  rw [id] at total
  filter_upwards [eventually_rounds κ0 (lt_min η0 (rpow_pos_of_pos ε0 κ)) (δ⁻¹ + C) j C', eventually_ge_atTop 1] with L ⟨k, ℓ, two, few, main, narrow, cheap⟩ L1
  intro I l H t D h f Z h' w hw B ⟨B0, B1⟩ good all boundary
  have lim : Tendsto (· ^ κ : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) := ((continuous_rpow_const κ0.le).tendsto' _ _ (zero_rpow κ0.ne')).mono_left nhdsWithin_le_nhds
  obtain ⟨ι, _, b, θ, old, tiny, both⟩ := all.both boundary (tendsto_stretch lim ((ℓ ^ C') ^ k) (a := 8 ^ k) (by positivity)) η0 (s := (8 ^ k)⁻¹ * min 1 ε) (by positivity)
  let b' (o : Option ι) := o.elim (2 * (1 + cost d 1) * L ^ j) b
  let θ' (o : Option ι) := o.elim (2 ^ ℓ)⁻¹ θ
  have wt : Weighs b' θ' (8 ^ k)⁻¹ := ⟨Option.rec (by dsimp [b']; positivity) old.1, Option.rec (by simp [θ']) old.2,
    Option.rec (inv_anti₀ (by positivity) few) (old.mono (mul_le_of_le_one_right (by positivity) (min_le_left ..))).3⟩
  have wt' : Weighs b' (8 ^ k * θ' ·) ε := ⟨wt.1, fun i => mul_pos (by positivity) (wt.pos i), Option.rec
    ((rpow_le_rpow_iff (x := 8 ^ k * (2 ^ ℓ)⁻¹) (by positivity) ε0.le κ0).1 ((le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (one_le_pow₀ (mod_cast (by omega : 1 ≤ ℓ)))) (one_le_pow₀ L1))).trans (narrow.trans (min_le_right ..))))
    (old.mul (a := 8 ^ k) (by positivity) (by simp)).3⟩
  grw [min_le_left] at main narrow
  refine ⟨_, inferInstance, _, _, wt'.heavier (a := δ⁻¹ * (ℓ ^ C') ^ k) (by positivity), le_trans ?_ total, ?_⟩
  · simp only [mul_assoc δ⁻¹, ← Finset.mul_sum]
    gcongr δ⁻¹ * ?_
    rw [Fintype.sum_option]; dsimp [b', θ']
    grw [(Finset.sum_congr rfl fun _ _ => by ring).trans_le (a := ∑ i, (ℓ ^ C') ^ k * b i * (8 ^ k * θ i) ^ κ) tiny]
    linarith only [mul_le_mul_of_nonneg_right narrow (by positivity : 0 ≤ 1 + cost d 1)]
  filter_upwards [good, both] with i ⟨big, ample, small, dom, ⟨polar⟩, slopes, far⟩ ⟨whole, edge⟩
  have nef : f i ∈ (X.self.all.rich (H i)).nef := polar.isConvex_fibre
  have more {Y : X.Over} {a a'} (le : a ≤ a') (E : Y.Cx (H i)) : a * size (h i) E + gauges (h i) b θ E ≤ a' * size (h i) E + gauges (h i) b' θ' E :=
    add_le_add (mul_le_mul_of_nonneg_right le (size_nonneg ..)) ((le_add_of_nonneg_left (mul_nonneg (wt.1 none) (gauge_nonneg (wt.2 none).le))).trans
      (Fintype.sum_option fun o => b' o * gauge (h i) (θ' o) E).ge)
  have one (i : ℕ) : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ one_le_two
  have η2 := η1.trans (one_le_pow₀ (n := j) L1)
  replace slopes : Slopes X (t i) (h i) (f i) (B + η) :=
    ⟨slopes.1, fun L _ _ p e k => (slopes.2 L p e k).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right η0.le) (size_nonneg ..))⟩
  refine (rate big ℓ two k polar (A := 2 * L ^ j) (B := (B + η) * cost d 1) (h' := h' i)
    (by grw [hw, exp_neg, ← cheap, ← one (k * _), ← C.cast_nonneg (α := ℝ)] <;> simp [mul_comm, δ0]) ample dom small wt (by positivity) (by positivity)
    ⟨none, rfl, by grw [B1, η2]; dsimp [b']; linarith only⟩ (whole.mono fun _ => more (by linarith only [η2]))
    (edge.mono fun _ => more (le_mul_of_one_le_right (by positivity) c1)) (fun p p0 _ => slopes.onFibres (by positivity) polar.φ polar.fibre
      (.of_nef ample.nef (by simpa using nsmul_mem nef (C * p))) (frames.2 big (ample.add (nsmul_mem nef _))) p0 _ _) ?_).mono fun _ E => ?_
  · rw [show h' i - h i - (C * 2 ^ (k * ℓ ^ C')) • f i = h' i - h i - exp (κ * L) • f i + (exp (κ * L) - C * 2 ^ (k * ℓ ^ C')) • f i by module]
    refine Divisors.add_mem far (Divisors.smul_mem (sub_nonneg.2 ?_) nef)
    grw [← cheap, ← one ℓ, ← (inv_pos.2 δ0).le]; simp
  have e : δ⁻¹ * (η * cost d 1 + 2 * (L ^ j / 2 ^ k)) ≤ ε := by grw [main, ← total]; linarith only [show 0 < δ⁻¹ * η * (1 + cost d 1) by positivity]
  rw [gauges_mul]
  linarith only [mul_le_mul_of_nonneg_right (mul_div_assoc (2 : ℝ) .. ▸ e) (size_nonneg (h' i) E)]

end FormsAsCovers.Summit.Transport
