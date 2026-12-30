import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Polytope.NarrowSubquotients

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Fibres.Polytope.Concave
open FormsAsCovers.Summit.Transport FormsAsCovers.Summit.Transport.Frame Filter Topology
open Grand.Limit (Divisors IsConvex)

structure Modulus where
  f : ℝ → ℝ
  one : f 1 = 1
  le {x : ℝ} : 0 ≤ x → x ≤ 1 → x ≤ f x
  mono {x y : ℝ} : 0 ≤ x → x ≤ y → f x ≤ f y
  mul {x K : ℝ} : 0 ≤ x → 1 ≤ K → f (K * x) ≤ K * f x
  lim : Filter.Tendsto f (nhdsWithin 0 (.Ioi 0)) (nhds 0)

instance : HPow ℝ Modulus ℝ := ⟨fun x κ => κ.f x⟩

namespace Modulus
variable (κ : Modulus) {x y : ℝ}

theorem pow_one : (1 : ℝ) ^ κ = 1 := κ.one

theorem pow_le : 0 ≤ x → x ≤ 1 → x ≤ x ^ κ := κ.le

theorem pow_mono : 0 ≤ x → x ≤ y → x ^ κ ≤ y ^ κ := κ.mono

theorem pow_mul : 0 ≤ x → 1 ≤ y → (y * x) ^ κ ≤ y * x ^ κ := κ.mul

end Modulus

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {h k : Deg H} {E F : Y.Cx H} {t : Test H} {D : Set (P → ℝ)}
  {κ : Modulus} {m c x K B ε : ℝ}

def IsSlim (h : Deg H) (κ : Modulus) (m : ℝ) (E : Y.Cx H) : Prop := ∀ x ∈ Set.Ioc (0 : ℝ) 1, Transport.gauge h x E ≤ m * x ^ κ

variable (X) in
structure Tamed (t : Test H) (D : Set (P → ℝ)) (h : Deg H) (κ : Modulus) (B ε : ℝ) : Prop where
  nonneg : 0 ≤ B ∧ 0 ≤ ε
  le ⦃Y : X.Over⦄ ⦃E : Y.Cx H⦄ ⦃m⦄ : IsFine D h E → IsSlim h κ m E → |value t E| ≤ B * size h E + ε * m

theorem isSlim_of (nef : h ∈ (Y.all.rich H).nef) (one : 1 ≤ K) (top : size h E ≤ m)
    (le : ∀ x ∈ Set.Ioc (0 : ℝ) 1, thinAt h (x / K) E ≤ m * x ^ κ) : IsSlim h κ ((2 + cost d 1) * K * m) E := fun x ⟨p, l⟩ => by
  have z := (size_nonneg h E).trans top; have := cost_twist_constant_pos d 1
  have low := κ.pow_le p.le l
  have := p.le.trans low
  have thin : thinAt h x E ≤ (1 + cost d 1) * (m * (K * x ^ κ)) := by
    obtain small | large := le_total (K * x) 1
    · have k := le (K * x) ⟨by positivity, small⟩
      grw [mul_div_cancel_left₀ _ (by positivity), κ.pow_mul p.le one] at k
      exact k.trans (le_mul_of_one_le_left (by positivity) (by linarith))
    refine thin_le_of (by positivity) fun s _ _ => ?_
    grw [loss_le_size nef (K := 1) (.of_abs nef (by rwa [abs_of_pos p])), top, ← low, ← large, mul_one]
  have rest : x * size h E ≤ m * (K * x ^ κ) := by grw [top, ← low, ← one]; linarith
  rw [Transport.gauge]; linarith

namespace IsSlim
variable (s : IsSlim h κ m E)
include s

theorem size : size h E ≤ m := by
  have := s 1 (by simp)
  simp only [Transport.gauge, one_mul, κ.pow_one] at this
  linarith [show 0 ≤ thinAt h 1 E from thin_nonneg ..]

theorem nonneg : 0 ≤ m := (size_nonneg ..).trans s.size

theorem thin (l : x ∈ Set.Ioc 0 1) : thinAt h x E ≤ m * x ^ κ := (le_add_of_nonneg_right (mul_nonneg l.1.le (size_nonneg ..))).trans (s x l)

theorem mono (l : m ≤ c) : IsSlim h κ c E := fun x k => (s x k).trans (mul_le_mul_of_nonneg_right l (k.1.le.trans (κ.pow_le k.1.le k.2)))

theorem thick (am : IsAmple (Y.all.rich H) h) : IsThick E := (isThick_iff am).2 <| squeeze_zero' (.of_forall fun _ => thin_nonneg ..)
  (eventually_of_mem (Ioc_mem_nhdsGT one_pos) fun _ => s.thin)
  (mul_zero m ▸ κ.lim.const_mul m :)

theorem below (nef : h ∈ (Y.all.rich H).nef) (b : Below (Y.all.rich H) h c 1 F E) : IsSlim h κ (2 * c * m) F := fun x l => by
  have z := b.nonneg; have p := l.1; have := size_nonneg h E; have t : 0 ≤ thinAt h x E := thin_nonneg ..
  have thin : thinAt h x F ≤ c * Transport.gauge h x E := thin_le_of (mul_nonneg z (gauge_nonneg p.le)) fun y u mem => by
    grw [← one_mul (loss ..), b.loss y p.le l.2 (.refl ((Y.all.rich H).nef.smul_mem p.le nef)), loss_le_thin u mem]; rfl
  grw [Transport.gauge, thin, ← one_mul (Transport.size h F), b.size, mul_assoc, ← s x l, Transport.gauge]; nlinarith

theorem change (nef : h ∈ (Y.all.rich H).nef) (new : k ∈ (Y.all.rich H).nef) (one : 1 ≤ K) (dom : Dom (Y.all.rich H) (K • h) k) : IsSlim k κ (dominatedPolarisationConstCost d K * m) E := by
  have := cost_twist_constant_pos d 1; have := cost_twist_constant_pos d K; have := s.nonneg
  refine (isSlim_of (K := 2 * K) (m := cost d K * ((1 + cost d 1) * m)) new (by linarith) ?_ fun x ⟨p, l⟩ => ?_).mono (by rw [dominatedPolarisationConstCost_def]; linarith)
  · grw [size_le nef dom, s.size]; gcongr; exact le_mul_of_one_le_left this (by linarith)
  grw [thinAt, thin_le nef dom, thin_le_at nef (x := x / 2) ((dom.smul (x := x / (2 * K)) (by positivity)).congr (by rw [smul_smul]; field_simp) rfl) (by linarith),
    s.thin ⟨by positivity, by linarith⟩, κ.pow_mono (by positivity) (half_le_self p.le)]
  linarith

theorem within {F : Y'.Cx H} (nef : IsConvex h.1) (z : 0 ≤ c) (w : Within h c F E) : IsSlim h κ ((2 + cost d 1) * 2 * (c * m)) F :=
  isSlim_of (by exact nef) one_le_two (by grw [w.small, s.size]) fun x l => (w.thin x l).trans ((mul_le_mul_of_nonneg_left (s x l) z).trans (mul_assoc ..).ge)

end IsSlim

theorem Tamed.mono (b : Tamed X t D h κ B ε) (l : B ≤ K) (e : ε ≤ c) : Tamed X t D h κ K c := ⟨⟨b.nonneg.1.trans l, b.nonneg.2.trans e⟩, fun _ E _ f s => by
  have := s.nonneg; have := size_nonneg h E
  grw [b.le f s, l, e]⟩

theorem Tamed.more (b : Tamed X t D h κ B ε) (nef : IsConvex h.1) (l : IsConvex (k - h).1) : Tamed X t D k κ (cost d 1 * B) (dominatedPolarisationConstCost d 1 * ε) :=
  ⟨⟨mul_nonneg (cost_twist_constant_pos ..).le b.nonneg.1, mul_nonneg (dominatedPolarisationConstCost_pos d one_pos).le b.nonneg.2⟩, fun Y E m f s => by
    have dom : Dom (Y.all.rich H) k h := .of_nef (by exact nef) (by exact l)
    have := b.nonneg.1
    grw [b.le (f.of_subset fun _ => dom.trans) (s.change dom.nef (by exact nef) le_rfl dom.congr), size_le (K := 1) dom.nef dom.congr]; linarith⟩

end FormsAsCovers.Summit.Fibres.Polytope.Concave

namespace FormsAsCovers.Summit.Fibres.Polytope.Concave
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Slicing FormsAsCovers.Language Real Finset Filter Topology ZeroObject FormsAsCovers.Summit.Transport FormsAsCovers.Summit.Transport.Frame
open FormsAsCovers.Shear (tw twAdd twZero)
open Grand.Limit (Divisors IsConvex)
open scoped ENNReal

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}

def Passes (h k : Deg H) (σ : Stability (Y.Cx H)) (θ c : ℝ) : Prop := ∀ ⦃t D κ B ε E ω⦄, Tamed X t D h κ B ε → D.Finite → (∀ Z ∈ D, 0 ≤ Z) →
  (∀ δ ∈ defects Y H D, EventuallyRemovesDefect (Y.all.rich H) σ θ k δ E) → σ.Between (θ - π / 3) (θ + π / 3) E → IsSlim h κ ω E → |value t E| ≤ c * (B * size h E + ε * ω)

set_option maxHeartbeats 800000 in
theorem eventually_passes (d : ℕ) [NeZero d] (C : ℝ) {z : Fin (d + 1) → ℂ} (sum : ∑ n, z n = 1) : ∀ᶠ m : ℕ in atTop, ∀ θ, cos θ ≠ 0 → ∀ᶠ c in atTop,
    ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {h} {σ : Stability (Y.Cx H)}, X.IsBig H → IsAmple (Y.all.rich H) h →
      IsSharp (Y.all.rich H) ((m : ℝ) • h) C z σ → ∀ ξ > (0 : ℝ), Passes h (ξ • (m : ℝ) • h) σ θ c := by
  obtain ⟨k, long⟩ := exists_nat_ge (d + 1 : ℝ)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ), tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * (C * ((d + 5) * (26 * k + (26 * k + 1 + d)))))]
    with m m1 coarse θ angle
  obtain ⟨u, deg, v, inv⟩ := exists_quot d (p := .X ^ (26 * k + 1) * turned z m θ) (by simpa [eval_turned sum] using angle) 1
  obtain ⟨a, ha⟩ : ∃ a, a = coneLimitCostConstant d (2 * (cost d 1 * (lensCostConstant d C * cost d m)) * cost d (26 * k + 1 + d)) := ⟨_, rfl⟩
  filter_upwards [eventually_ge_atTop ((∑ i : Fin (d + 1), |u.coeff i|) * ((2 + cost d 1) * 2 * a))] with c large P _ X Y H h σ big am f ξ p t D κ B ε E ω bound fin pos cures b slim
  have C1 := f.one_le; have c₁ := cost_twist_constant_pos d 1
  have a0 : 0 ≤ a := by have := cost_twist_constant_pos d d; have := cost_twist_constant_pos d m; have := cost_twist_constant_pos d (26 * k + 1 + d); have := Frame.slope_pos d; rw [ha, coneLimitCostConstant, lensCostConstant]; positivity
  have defect : ∀ δ ∈ defects Y H D, IsDefect .univ δ := Set.forall_mem_insert.2 ⟨isDefect_field trivial, Set.forall_mem_image.2 fun _ _ => isDefect_support (Set.mem_univ _) _⟩
  choose F fine chi within using fun i : Fin (d + 1) => have l := i.is_le
    (isLimit_of (K := 26 * k) (U := 26 * k + 1 + d) (s := 26 * k + 1 + i) f am (moves Y H) m1 (((fin.preimage Subtype.val_injective.injOn).image _).insert _) defect p cures b angle
      (by positivity) (by norm_cast; omega) (by norm_cast; omega) (by push_cast; grw [l, ← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith)).exists_fine big am
        (slim.thick am) defect pos long
  have same : E.obj.chi = ∑ i : Fin (d + 1), u.coeff i • op h (.X ^ (26 * k + 1 + i) * turned z m θ) E.obj.chi := by
    have : op h (u * (.X ^ (26 * k + 1) * turned z m θ)) E.obj.chi = op h 1 E.obj.chi :=
      sub_eq_zero.1 (by rw [← _root_.sub_apply, ← map_sub, inv, mul_comm, map_mul]; exact (congrArg (op h v) (op_chi am.nef E)).trans (map_zero _))
    rw [map_one, u.as_sum_range' _ deg, sum_mul, map_sum, _root_.sum_apply, sum_range] at this
    exact this.symm.trans (sum_congr rfl fun n _ => by rw [← Polynomial.smul_X_eq_monomial, smul_mul_assoc, map_smul, ← mul_assoc, ← pow_add, add_comm n.1]; rfl)
  have k1 : (1 : ℝ) ≤ k := by linarith only [long, d.cast_nonneg (α := ℝ)]
  obtain ⟨B0, ε0⟩ := bound.nonneg
  have ω0 := slim.nonneg; have s0 := size_nonneg h E
  rw [value, chi_eq_of_range (F := F) (u := (u.coeff ·)) (E := E) (am.smul (one_pos.trans_le k1)) fun g i => by
    rw [congrFun same g, Finset.sum_apply]; exact sum_congr rfl fun j _ => by rw [chi j g i]; rfl, map_sum]
  grw [abs_sum_le_sum_abs, ← large, mul_assoc, sum_mul]
  refine sum_le_sum fun i _ => ?_
  have w := ha ▸ within i
  rw [map_smul, smul_eq_mul, abs_mul]
  refine mul_le_mul_of_nonneg_left ((bound.le ((fine i).of_subset fun _ e => Dom.of_le (x := 1) e.nef e.congr k1) (slim.within (by exact am.nef) a0 w)).trans ?_) (abs_nonneg _)
  grw [w.small]; linarith only [show 0 ≤ (3 + 2 * cost d 1) * a * B * size h E by positivity]

end FormsAsCovers.Summit.Fibres.Polytope.Concave
