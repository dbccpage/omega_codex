import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.PuncturedDisc
import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.Frame

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Set MeasureTheory MulOpposite Stokes Stokes.Make
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Bop (Deep IsProj)
open SteinbergRankThree (Bop AdicField)
open SteinbergForms.Leaf (Pt Setting Rim Roots Shrinks)
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G]
  [MeasureSpace G] {L : Setting K (m + 1) Γ G} {b : Stage.Back L} {A : Leaf.Annulus} {c : Rim} {μ ε : ℝ}
  {c' : Rim} {y : Roots ℂ_[ℓ]} {γ : NNRat} {D ω w β l r a x τ ζ : ℝ} {Y : Set (Pt (m + 1))}

structure Nested (c c' : Rim) (D : ℝ) : Prop where
  centre : c.centre = c'.centre
  lo : (c'.depth : ℝ) ≤ c.depth
  hi : (c.depth : ℝ) ≤ D

namespace Well
variable (W : Well A c' γ D ω)

def mass (c : Rim) (β l r x : ℝ) : Rim →₀ ℝ := .single c' (β - l - x) + .single W.auxiliary_fact₅ l + .single c x - r • W.rep

abbrev val (c : Rim) (w β l r x a : ℝ) : Pt (m + 1) → ℝ := level w (W.mass c β l r x) (a - β * c'.depth)

theorem depthSum_eq_piecewise (h : Nested c c' D) : baseWeightValuation y (W.mass c β l r x) + (a - β * c'.depth) = a - r * baseWeightValuation y W.rep +
    if dip W.auxiliary_fact₅ y ≤ c'.depth then β * (dip W.auxiliary_fact₅ y - c'.depth) else l * (dip W.auxiliary_fact₅ y - c'.depth) + x * (min (dip W.auxiliary_fact₅ y) c.depth - c'.depth) := by
  simp only [mass, map_sub, map_add, map_smul, depthSum_single, truncatedDepth_eq_min W.hole_centre.symm (W.le.trans W.hole_deep.2.le), truncatedDepth_eq_min (h.centre.trans W.hole_centre.symm) (h.hi.trans W.hole_deep.2.le)]
  split; exacts [by rw [min_eq_left ‹_›, min_eq_left (h.lo.trans' ‹_›)]; ring, by rw [min_eq_right (le_of_not_ge ‹_›)]; ring]

theorem val_le {β' l' r' x' a' : ℝ} (h : Nested c c' D) (z : Pt (m + 1)) (k₁ : β' ≤ β := by linarith) (k₂ : l ≤ l' := by linarith) (k₃ : r' ≤ r := by linarith)
    (k₄ : a ≤ a' := by linarith) (k₅ : a + (l + x) * (c.depth - c'.depth) ≤ a' + (l' + x') * (c.depth - c'.depth) := by nlinarith) :
    W.val c w β l r x a z ≤ W.val c w β' l' r' x' a' z := by
  simp only [val, level, add_assoc, W.depthSum_eq_piecewise h]
  have := mul_le_mul_of_nonneg_right k₃ (W.nonneg z.base)
  split; · nlinarith
  obtain k | k := le_total (dip W.auxiliary_fact₅ z.base) c.depth
  · rw [min_eq_left k]; obtain j | j := le_total (l + x) (l' + x') <;> nlinarith
  · rw [min_eq_right k]; nlinarith

theorem mass_apply {e : Rim} [Decidable (c' = e)] [Decidable (c = e)] (h : ¬(A.Misses e ∧ D < e.depth)) : W.mass c β l r x e = (if c' = e then β - l - x else 0) + if c = e then x else 0 := by
  classical
  simp [-Finsupp.single_sub, mass, Finsupp.single_apply, not_not.1 (mt (W.rep_deep e) h), show W.auxiliary_fact₅ ≠ e from fun k => h (k ▸ W.hole_deep)]

theorem misses {e : Rim} (n : e ≠ c) (j : e ≠ c') (k : W.mass c β l r x e ≠ 0) : A.Misses e := by
  classical exact by_contra fun o => k (by simp [W.mass_apply (o ·.1), j.symm, n.symm])

theorem nef (p : 0 ≤ x) (h : l + x ≤ β) (e) (n : W.mass c β l r x e < 0) : A.Misses e := by
  classical exact by_contra fun k => by rw [W.mass_apply (k ·.1)] at n; split_ifs at n <;> linarith

include W in
theorem holds (h : Nested c c' D) : A.Holds (4 * γ) c := ⟨by simpa [Rim.size, W.centre, h.centre] using W.outer.trans h.lo, fun e i =>
  le_sup_of_le_right (Leaf.negPower_anti (by linarith [(W.holes e i).1, h.hi]))⟩

theorem exists_height (h : Nested c c' D) : ∃ p ∈ Icc 0 ω, ∀ {e : Rim} (β l r x a), Nested e c' D →
    ∀ᶠ y in generic c, baseWeightValuation y (W.mass e β l r x) + (a - β * c'.depth) = a - r * p + l * (c.depth - c'.depth) + x * (min (c.depth : ℝ) e.depth - c'.depth) := by
  have far := (W.rep.support.eventually_all.2 fun e _ => generic_mem c e.centre).and (A.holes.eventually_all.2 fun e _ => generic_mem c e.1)
  obtain ⟨z, same, out⟩ := far.exists
  refine ⟨_, ⟨W.nonneg z, W.small _ fun e i => out e i ▸ le_sup_of_le_right (Leaf.negPower_anti h.hi)⟩, fun β l r x a k => ?_⟩
  filter_upwards [far, generic_mem c c.centre] with y i j
  have u : dip W.auxiliary_fact₅ y = c.depth := by simp [dip, Rim.size, W.hole_centre, ← h.centre, j, h.hi.trans W.hole_deep.2.le]
  rw [W.depthSum_eq_piecewise k, u, show baseWeightValuation y W.rep = baseWeightValuation z W.rep from Finset.sum_congr rfl fun e n => by simp [Rim.size, i.1 e n, same e n]]
  split; exacts [by simp [h.lo.antisymm' ‹_›, k.lo], by ring]

def inner : Leaf.Annulus := ⟨c'.centre, c'.depth, (shrink A γ).holes, c'.pos, (shrink A γ).off.imp fun _ => .imp_right fun h y k =>
  h y (by simpa [shrink, W.centre] using k.trans (Leaf.negPower_anti (by linarith [W.outer, W.pos] : A.depth + γ ≤ (c'.depth : ℝ))))⟩

theorem mem_inner : y ∈ W.inner.set μ ↔ ‖y - c'.centre‖₊ ≤ Leaf.pw (c'.depth + μ) ∧ ∀ h ∈ A.holes, Leaf.pw (h.2 - γ - μ) ≤ ‖y - h.1‖₊ := by
  classical exact and_congr_right' (Finset.forall_mem_image.trans (by simp))

theorem inner_subset : W.inner.set 0 ⊆ A.set γ := fun y i =>
  (W.mem_inner.1 i).imp (fun h => W.centre ▸ h.trans (Leaf.negPower_anti (by linarith [W.outer, W.pos]))) (by simp)

theorem inner_holds (h : Nested c c' D) (a : μ ≤ 3 * γ) (k : c'.depth + μ ≤ c.depth) : W.inner.Holds μ c :=
  ⟨by simpa [inner, Rim.size, h.centre], (holds_shrink (W.holds h) (by linarith)).2⟩

theorem flat {A₀ : Leaf.Annulus} (s : A₀.set 0 ⊆ A.set γ) (h : ∀ y ∈ A₀.set 0, ‖y - c'.centre‖₊ ≤ Leaf.pw c'.depth) (e) (n : e ≠ c) (k : W.mass c β l r x e ≠ 0) :
    A₀.Misses e ∨ ∀ y ∈ A₀.set 0, ‖y - e.centre‖₊ ≤ Leaf.pw e.depth := by
  obtain rfl | j := eq_or_ne e c'; · exact .inr h
  exact .inl fun y i => W.misses n j k y (set_anti A W.pos.le (s i))

set_option maxHeartbeats 600000 in
theorem eventually_deepen {x' θ h : ℝ} {d : Leaf.Side → ℝ} (two : 2 ≤ m) (i : Nested c c' D) (lt : (c'.depth : ℝ) < c.depth) (w0 : 0 ≤ w) (pd : ∀ k, 0 < d k) (d₁ : ∀ k, w < d (.inl k))
    (d₂ : x' < d (.inr c)) (lx : x < x') (eθ : (x' - x) * (c.depth - c'.depth) = θ) (pζ : 0 < ζ) (high : ∀ᶠ y in generic c, baseWeightValuation y (W.mass c β l r x) + (a - β * c'.depth) = h) :
    ∀ᶠ X in lists L {c}, ∀ q, ∀ᶠ q' in atTop, ∀ {Z e S} (J : Rack X d Z e), Obeys A e q' (W.val c w β l r x a) S →
      ∃ y : Bop K, Shrinks y ((J.read S).len (h + θ)) ∧ Obeys A e q (W.val c w β l (r + θ) x' (a - ζ)) (op y • S) := by
  classical
  have t0 : 0 < θ := eθ ▸ mul_pos (sub_pos.2 lx) (sub_pos.2 lt)
  obtain ⟨μ, μ0, μ₁, μ₂, μ₃⟩ := ((gt_mem_nhds W.pos).and ((gt_mem_nhds (sub_pos.2 lt)).and
    (((continuous_const_mul (x' - x)).tendsto' 0 0 (mul_zero _)).eventually_lt_const (half_pos pζ)))).exists_gt
  obtain ⟨p, hp, height⟩ := W.exists_height i
  obtain ⟨z, e₁, e₂⟩ := (high.and (height β l r x a i)).exists
  have key (z : Pt (m + 1)) : W.val c w β l (r + θ) x' (a - ζ / 2) z ≤ W.val c w β l r x a z + θ ∧
      (z.base ∉ W.inner.set μ → W.val c w β l (r + θ) x' (a - ζ / 2) z ≤ W.val c w β l r x a z) := by
    have u := mul_le_mul_of_nonneg_left (min_le_right (dip W.auxiliary_fact₅ z.base) c.depth) (sub_pos.2 lx).le; have v := mul_nonneg t0.le (W.nonneg z.base)
    simp only [val, level, add_assoc, W.depthSum_eq_piecewise i, W.mem_inner, not_and_or, not_forall, not_le]
    refine ⟨by split <;> linarith, Or.rec (fun n => ?_) fun ⟨e, j, n⟩ => ?_⟩
    · have : dip W.auxiliary_fact₅ z.base ≤ c'.depth + μ := loweredWeight_le (W.hole_centre ▸ n.le)
      split <;> linarith [mul_le_mul_of_nonneg_left ((min_le_left _ (c.depth : ℝ)).trans this) (sub_pos.2 lx).le]
    · split <;> linarith [mul_le_mul_of_nonneg_left (W.edge _ e j (n.le.trans (Leaf.negPower_anti (by linarith)))) t0.le]
  have kill := eventually_kill (L := L) (A := A) (ψ := W.val c w β l r x a) (β := W.mass c β l (r + θ) x') (C := θ) two μ0 (W.inner_holds i (by linarith) (by linarith)) W.pos W.inner_subset w0
    (W.flat W.inner_subset fun _ i => by simpa using (W.mem_inner.1 i).1) pd d₁
    (by simpa [W.mass_apply (·.2.not_ge i.hi), show c' ≠ c from fun e => (e ▸ lt).false]) (height β l (r + θ) x' (a - ζ / 2) i) (fun z _ => key z) (half_pos pζ)
  filter_upwards [kill] with X kill q
  filter_upwards [kill q, eventually_ge_atTop q] with q' kill lq Z e S J o
  obtain ⟨y, s, le⟩ := kill J o
  replace o := (o.mono lq).smul s.norm_le
  have eq (z : Pt (m + 1)) : W.val c w β l (r + θ) x' (a - ζ) z = W.val c w β l (r + θ) x' (a - ζ / 2) z - ζ / 2 := by simp only [val, level]; ring
  refine ⟨y, s.mono (Bop.len_depth_mono _ (by rw [min_self] at e₂ ⊢; linarith only [e₁, e₂, eθ, pζ, mul_nonneg t0.le hp.1])), ⟨o.1.1, ?_⟩, o.cut⟩
  simp only [eq]
  refine (le.union ((o.le.onto (sep_subset _ (·.base ∉ W.inner.set 0))).weaken fun z i => Leaf.negPower_anti ?_)).onto fun z i => ?_
  exacts [by linarith only [(key z).2 (i.2 <| set_anti _ μ0.le ·), pζ], by simp [i, em]]

theorem eventually_peel (two : 2 ≤ m) (i : Nested c c' D) (w0 : 0 ≤ w) (t0 : 0 ≤ τ) (lx : 2 * τ ≤ x) (lβ : l + 2 * τ ≤ β) (pζ : 0 < ζ) (pε : 0 < ε) (q) :
    ∀ᶠ q' in atTop, ∀ {e} {S : L.Fun}, e.IsProj → e.On L.sitesᶜ → Obeys A e q' (W.val c w β l r x a) S → ∃ (y : Bop K) (T : L.Fun), Shrinks y ε ∧
      Obeys A e q (W.val c w β (l + τ) r 0 (a - ζ)) T ∧ Obeys A e q (W.val c w β l r 0 (a - ζ + (x - 2 * τ) * (c.depth - c'.depth))) (op y • S - T) := by
  have lo := sub_nonneg.2 i.lo; have gap := mul_nonneg (sub_nonneg.2 lx) lo; have := mul_nonneg t0 lo
  have key (z : Pt (m + 1)) : letI u := W.val c w β (l + τ) r (x - τ) a z; letI v := W.val c w β l r (2 * τ) (a + (x - 2 * τ) * (c.depth - c'.depth)) z
      max u v = W.val c w β (l + τ) r τ (a + (x - 2 * τ) * (c.depth - c'.depth)) z ∧ min u v ≤ W.val c w β l r x a z := by
    simp only [val, level, add_assoc (low z _), W.depthSum_eq_piecewise i]
    split; · exact ⟨(max_eq_right (by linarith)), min_le_left ..⟩
    obtain k | k := le_total (dip W.auxiliary_fact₅ z.base) c.depth
    · rw [min_eq_left k]; exact ⟨(max_eq_right (by nlinarith)).trans (by ring), min_le_of_left_le (by linarith)⟩
    · rw [min_eq_right k]; exact ⟨(max_eq_left (by nlinarith)).trans (by ring), min_le_of_right_le (by linarith)⟩
  refine (eventually_cousin (L := L) two level_mild level_mild w0 (W.nef t0 (by linarith)) (fun z _ => (key z).1) pζ pε q).mono fun q' h e S pe oe o => ?_
  obtain ⟨y, T, s, u, v⟩ := h pe oe (o.mono le_rfl fun z _ => (key z).2)
  have eq (l x a z) : W.val (m := m) c w β l r x a z - ζ = W.val c w β l r x (a - ζ) z := by simp only [val, level]; ring
  exact ⟨y, T, s, u.mono le_rfl fun z _ => (W.val_le i z).trans (eq ..).ge, v.mono le_rfl fun z _ => (W.val_le i z).trans (eq ..).ge⟩

end Well

set_option maxHeartbeats 800000 in
theorem exists_raise {A₀ : Leaf.Annulus} (two : 2 ≤ m) (s : Stock L b.home) (pμ : 0 < μ) (holds : A₀.Holds (2 * μ) c) (inside : ∀ y ∈ A₀.set 0, ‖y - c'.centre‖₊ ≤ Leaf.pw c'.depth)
    (lt : (c'.depth : ℝ) < c.depth) (e : 0 < ε) : ∀ᶠ κ in 𝓝[>] 0, ∃ ρ > 0, ∀ {A γ D ω} (W : Well A c' γ D ω) (Q : Problem K (m + 1) G) {w β l r a θ h : ℝ}, Nested c c' D → A₀.set 0 ⊆ A.set γ →
      0 < w → 0 < θ → l + 2 * θ / (c.depth - c'.depth) ≤ β → (∀ᶠ y in generic c, baseWeightValuation y (W.mass c β l r 0) + (a - β * c'.depth) = h) →
      HoldsForStageData b A Q fun {R Y} t => ∀ᶠ X in stocked Y s c, ∀ q, ∀ᶠ q' in atTop, ∀ S : L.Fun, Obeys A R.cut q' (W.val c w β l r 0 a) S → mean t X.1 X.2 S (h + θ) ≤ ρ * θ →
        ∃ (y : Bop K) (T : L.Fun), Shrinks y (R.cut.rank * s.unit * w ^ (2 * m) * (ε * κ * θ * θ)) ∧ Obeys A R.cut q (W.val c w β (l + κ * θ) (r + 2 * θ) 0 (a - 4)) T ∧
          Obeys A R.cut q (W.val c w β l (r + 2 * θ) 0 (a - 4 + θ)) (op y • S - T) := by
  classical
  obtain ⟨g, g0, eg⟩ : ∃ g > 0, (c.depth - c'.depth : ℝ) = g := ⟨_, sub_pos.2 lt, rfl⟩
  have tiny (a : ℝ) {e : ℝ} (p : 0 < e) : ∀ᶠ x in 𝓝 0, a * x < e := ((continuous_const_mul a).tendsto' 0 0 (mul_zero _)).eventually_lt_const p
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (tiny (4 * g) one_pos), nhdsWithin_le_nhds (tiny (64 * 2 ^ (2 * m + 1) * g) e)]
    with κ (k0 : 0 < κ) (k₁ : _ < _) (k₂ : _ < _)
  obtain ⟨δ, d0, d₁, d₂⟩ := ((gt_mem_nhds one_pos).and (tiny 16 (by positivity : 0 < ε * κ * g))).exists_gt
  obtain ⟨f, hf, M, M0, lower⟩ := exists_frame two s pμ holds d0
  obtain ⟨n, big⟩ := exists_nat_gt (M * g)
  have n0 : (0 : ℝ) < n := big.trans' (by positivity)
  refine ⟨δ / n, by positivity, fun {A γ D ω} W Q w β l r a θ h i sub w0 t0 lβ high => ?_⟩
  obtain ⟨u, u0, rfl⟩ : ∃ u > 0, θ = n * u * g := ⟨θ / n / g, by positivity, by field_simp⟩
  rw [eg, mul_div_assoc, mul_div_cancel_right₀ _ g0.ne'] at lβ
  obtain ⟨p, hp, height⟩ := W.exists_height i
  replace height (β l r x a) := height β l r x a i; simp only [min_self, eg] at height
  obtain ⟨z, e₁, e₂⟩ := (high.and (height β l r 0 a)).exists
  have nu := mul_pos n0 u0; have pd := girth_pos (one_pos.trans hf.1) w0 nu; have τ0 : 0 < κ * (n * u * g) := by positivity
  have pd' := girth_pos two_pos w0 (mul_pos four_pos τ0); have lτ : 4 * (κ * (n * u * g)) ≤ n * u := by nlinarith
  have wide : A.Holds γ c := ⟨(W.holds i).1.trans (by simp; linarith [W.pos]), fun x j => ((W.holds i).2 x j).trans' (by simp; linarith [W.pos])⟩
  refine (((HoldsForStageData.all (finite_Iio n) fun j _ => lower W.pos wide sub Q (θ := u * g) (x := n * u) w0 (by positivity)
    (by simp [W.mass_apply (·.2.not_ge i.hi), show c' ≠ c from fun e => (e ▸ lt).false]) (by nlinarith) (W.nef nu.le (by linarith)) (W.flat sub inside)
      (height β l (r + j * (u * g)) (n * u) (a - j / n - (n - j) * u * g))).and (exists_rack (c := c) s pd')).and
      (.of fun Y i _ _ => eventually_region i 0)).mono fun {R Y} t _ ⟨⟨lower, rack⟩, reg, _⟩ => ?_
  obtain ⟨q₀, lower⟩ := ((finite_Iio n).eventually_all.2 lower).exists
  have deepen (j : ℕ) (k : j ∈ Iio n) := W.eventually_deepen (L := L) (x' := (j + 1) * u) (θ := u * g) two i lt w0.le pd (fun _ => lt_mul_of_one_lt_left w0 hf.1)
    ((mul_le_mul_of_nonneg_right (mod_cast k) u0.le).trans_lt (lt_mul_of_one_lt_left nu hf.1)) (by linarith) (by rw [eg]; ring) (one_div_pos.2 n0) (height β l (r + j * (u * g)) (j * u) (a - j / n))
  have mid := height β l (r + n * u * g) 0 (a - 1 - 1 + (n * u - 2 * (κ * (n * u * g))) * g)
  filter_upwards [(finite_Iio n).eventually_all.2 lower, rack, eventually_level (w := w) wide mid, eventually_lists ((finite_Iio n).eventually_all.2 deepen),
    eventually_lists (W.eventually_deepen (x' := 4 * (κ * (n * u * g))) (θ := 4 * (κ * (n * u * g)) * g) two i lt w0.le pd' (fun _ => lt_two_mul_self w0)
      (lt_two_mul_self (by positivity)) (by positivity) (by rw [eg, sub_zero]) one_pos mid)] with X lower ⟨J', rank⟩ level deepen again q
  have r0 := R.pos; have s0 := s.pos; have oc : R.cut.On L.sitesᶜ := R.on_cut.mono fun _ i k => i.2 (R.sites k)
  obtain ⟨v, v0, ev⟩ : ∃ v > 0, R.cut.rank * s.unit * w ^ (2 * m) = v := ⟨_, by positivity, rfl⟩
  have layers (j) (lj : j ≤ n) : ∀ q, ∀ᶠ q' in atTop, ∀ S : L.Fun, Obeys A R.cut q' (W.val c w β l r 0 a) S → mean t X.1 X.2 S (h + n * u * g) ≤ δ * (u * g) →
      ∃ y : Bop K, Shrinks y (j * (4 * δ * v * (n * u) * (u * g))) ∧ Obeys A R.cut q (W.val c w β l (r + j * (u * g)) (j * u) (a - j / n)) (op y • S) := by
    induction j with
    | zero => exact fun q => (eventually_ge_atTop q).mono fun _ l S o _ => ⟨1, by simpa using Shrinks.one, by simpa using o.mono l⟩
    | succ j ih =>
      intro q
      obtain ⟨⟨q₁, deepen, lq⟩, J, lower, -⟩ := And.intro ((deepen j lj q).and (eventually_ge_atTop q₀)).exists (lower j lj)
      refine (ih (by omega) q₁).mono fun _ ih S o short => ?_
      obtain ⟨y, sy, o⟩ := ih S o short
      obtain ⟨z, sz, k⟩ := deepen J o
      have lj : (j + 1) * (u * g) ≤ n * (u * g) := mul_le_mul_of_nonneg_right (mod_cast lj) (by positivity)
      have ug := mul_pos u0 g0; have := mul_nonneg (mul_nonneg j.cast_nonneg ug.le) hp.1
      replace lower := lower _ (o.mono lq fun z _ => W.val_le i z (k₅ := by rw [eg]; linarith))
      grw [mean_smul (θ' := h + n * u * g) sy.norm_le, short] at lower
      swap; · linarith [div_nonneg j.cast_nonneg n0.le]
      refine ⟨_, (sy.mul (sz.mono ((Bop.len_depth_mono _ (by linarith)).trans lower))).mono ?_, by rw [op_mul, mul_smul]; convert k using 2 <;> push_cast <;> ring⟩
      rw [← mul_assoc _ (w ^ _), ev]; push_cast; linarith only [mul_lt_mul_of_pos_right d₁ (by positivity : 0 < δ * v * (n * u) * (u * g))]
  have peel {r x a} (lx) (q) := W.eventually_peel (L := L) (β := β) (l := l) (r := r) (x := x) (a := a) two i w0.le τ0.le lx (by linarith) one_pos
    (by positivity : 0 < v * (ε * κ * (n * u * g) * (n * u * g)) / 4) q
  simp only [eg] at peel
  obtain ⟨q₁, peel₂⟩ := (peel (r := r + n * u * g + 4 * (κ * (n * u * g)) * g) (x := 4 * (κ * (n * u * g))) (a := a - 1 - 1 + (n * u - 2 * (κ * (n * u * g))) * g - 1) (by linarith) q).exists
  obtain ⟨q₂, again, l₁, l₂⟩ := ((again q₁).and ((eventually_ge_atTop q).and (eventually_ge_atTop t.quality))).exists
  obtain ⟨q₃, peel₁⟩ := (peel (r := r + n * u * g) (x := n * u) (a := a - 1) (by linarith) q₂).exists
  refine (layers n le_rfl q₃).mono fun _ layers S o short => ?_
  obtain ⟨y₁, s₁, o⟩ := layers S o (short.trans_eq (by field_simp))
  rw [div_self n0.ne', ← mul_assoc] at o
  obtain ⟨y₂, T₁, s₂, o₁, o⟩ := peel₁ R.proj oc o
  obtain ⟨y₃, s₃, o₃⟩ := again J' o
  obtain ⟨y₄, T₂, s₄, o₂, o₄⟩ := peel₂ R.proj oc o₃
  have τg := mul_pos τ0 g0; have lg := mul_le_mul_of_nonneg_right lτ g0.le
  have deep := J'.deep_read (o.mono l₂).le fun j z i => ⟨reg (X.2 j i), (level j z i).1.ge⟩
  refine ⟨_, op y₄ • op y₃ • T₁ + T₂, (((s₁.mul s₂).mul (s₃.mono (Bop.len_le_rank deep (by linarith only [τg])))).mul s₄).mono ?_,
    .add (((o₁.smul s₃.norm_le).smul s₄.norm_le).mono l₁ fun z _ => W.val_le i z (k₅ := by linarith)) (o₂.mono le_rfl fun z _ => W.val_le i z (k₅ := by linarith)), ?_⟩
  · grw [add_sub_cancel_left, rank, volume_girth, ← ev]
    linarith only [mul_lt_mul_of_pos_right d₂ (by positivity : 0 < R.cut.rank * s.unit * w ^ (2 * m) * (n * u) * (n * u * g)),
      mul_lt_mul_of_pos_right k₂ (by positivity : 0 < R.cut.rank * s.unit * w ^ (2 * m) * κ * (n * u * g) * (n * u * g))]
  · simpa only [op_mul, mul_smul, smul_sub, sub_sub] using o₄.mono (χ := W.val c w β l (r + 2 * (n * u * g)) 0 (a - 4 + n * u * g)) le_rfl fun z _ => W.val_le i z (k₅ := by linarith)

end SteinbergForms.Filling.Chow
