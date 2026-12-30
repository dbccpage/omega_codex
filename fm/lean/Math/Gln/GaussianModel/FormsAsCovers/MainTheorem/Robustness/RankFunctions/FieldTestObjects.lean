import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.TestObjectClassRank
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.DeepSheafBounds
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.TameSheafPolynomials

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Values

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes GenericFibreTheory.Rational Finset Filter Topology Real ZeroObject Transport Transport.Frame
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Shear (tw twAdd sec)
open RamanujanBound.Descent (cone toCone tri_cone ext_cone)
open Ranks (IsModulus Band)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {C c a ε : ℝ} {z : Fin (d + 1) → ℂ}

set_option maxHeartbeats 400000 in
theorem eventually_splits (d : ℕ) [NeZero d] (K : ℝ) {z : Fin (d + 1) → ℂ} (one : 1 ≤ C) (sum : ∑ n, z n = 1)
    (all : ∀ (i : Case d) (h : i.G), IsAmple i.A h → ∃ σ : Stability (i.𝔸.Mod i.c.R), IsSharp i.A h C z σ) :
    ∀ᶠ c in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {h} {σ : Stability (Y.Cx H)} {D} {A B E : Y.Cx H}, X.IsBig H →
      IsSharp (Y.all.rich H) h C z σ → AreSmall Y D (tiny d C • h) → IsExt A B E → IsThick E →
      (∀ W ∈ [A, B], Seen (Y.all.rich H) σ (defects Y H D) (tiny d C • h) ((2 * tiny d C) • h) W ∧ σ.Between (-(2 * π / 3)) (π / 6) W) → Splits D h K c E := by
  obtain ⟨κ0, κ1, -⟩ := tiny_spec (d := d) one
  obtain ⟨k, long, le⟩ := (tendsto_natCast_atTop_atTop.eventually ((eventually_ge_atTop (d + 1 : ℝ)).and (eventually_ge_atTop K))).exists
  obtain ⟨m, m1, coarse⟩ := (tendsto_natCast_atTop_atTop.eventually ((eventually_ge_atTop (1 : ℝ)).and
    (eventually_ge_atTop (2 * (C * ((d + 5) * (26 * k + (26 * k + 1 + d)))))))).exists
  obtain ⟨U, -, first⟩ := exists_quot d (p := turned z 1 (-(π / 4))) (by simp [eval_turned sum]) 1
  choose u deg second using fun i => exists_quot d (p := .X ^ (26 * k + 1) * turned z m (angle i)) (by simpa [eval_turned sum] using cos_angle i) U
  let I := near d ×ˢ range (d + 1)
  filter_upwards [eventually_ge_atTop ((∑ i ∈ I, |(u i.1).coeff i.2|) * coneLimitCostConstant d (2 * partCostConstant d m C * cost d (26 * k + 1 + d)))] with c c₃ P _ X Y H h σ D A B E big f s t thick seen
  have nef := (f.ample.smul κ0).nef
  obtain ⟨σ', f'⟩ : ∃ σ' : Stability (Y.Cx H), IsSharp (Y.all.rich H) ((m : ℝ) • h) C z σ' := all ⟨Y.all.rich H, ⟨Y.Cᵐᵒᵖ⟩⟩ _ (f.ample.smul (one_pos.trans_le m1))
  obtain ⟨Q, total, lim⟩ := exists_slices f f' (moves Y H) (s.isDefect nef) κ0 κ1 m1 t seen
  choose F fine chi within using fun i : I => have mem := mem_product.1 i.2; have l := mem_range_succ_iff.1 mem.2
    ((lim _ mem.1).2 (26 * k) (26 * k + 1 + d) (26 * k + 1 + i.1.2) (by positivity) (by norm_cast; omega) (by norm_cast; omega) (by
      push_cast; grw [l, ← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith)).exists_fine big f.ample thick (s.isDefect nef) (s · · |>.1) long
  have congr {p q : Polynomial ℝ} {Q} (z : op h ((.X - .C 1) ^ (d + 1)) Q = 0) : (.X - .C 1) ^ (d + 1) ∣ p - q → op h p Q = op h q Q := fun ⟨a, e⟩ =>
    sub_eq_zero.1 (by rw [← _root_.sub_apply, ← map_sub, e, mul_comm, map_mul]; exact (congrArg (op h a) z).trans (map_zero _))
  have same : E.obj.chi = ∑ i ∈ I, (u i.1).coeff i.2 • op h (.X ^ (26 * k + 1 + i.2) * turned z m (angle i.1)) (Q i.1) := by
    have := congr (op_chi f.ample.nef E) first
    rw [map_mul, map_one] at this
    rw [← (congrArg (op h U) total).trans this |>.trans (rfl : _ = E.obj.chi), map_sum, sum_product]
    refine sum_congr rfl fun i m => ?_
    rw [← congr (lim i m).1 (second i)]
    conv_lhs => rw [(u i).as_sum_range' _ (deg i), sum_mul, map_sum, _root_.sum_apply]
    exact sum_congr rfl fun n _ => by rw [← Polynomial.smul_X_eq_monomial, smul_mul_assoc, map_smul, ← mul_assoc, ← pow_add, add_comm n]; rfl
  refine splits_of F (fun i => (u i.1.1).coeff i.1.2) (f.ample.smul (d.cast_add_one_pos.trans_le long)) (fun j => (fine j).of_subset fun _ i => i.of_le f.ample.nef le)
    within (by rwa [I.sum_coe_sort fun i => |(u i.1).coeff i.2|]) fun a i => ?_
  rw [same, Finset.sum_apply, ← I.sum_coe_sort]; exact sum_congr rfl fun j _ => by rw [chi j a i]; rfl

section
variable {Y : X.Over} {H : (convex P).Convex} {h g : Deg H} {σ : Stability (Y.Cx H)} {E : Y.Cx H} {D : Set (P → ℝ)}

variable (Y H D) in
abbrev kind : Ranks.Kind (Y.all.deg H) := ⟨injective Y H, {y | y.g.1 ∈ D ∧ y.cen = Y.all.cen y.g 1}, ∅⟩

theorem small_kind (s : AreSmall Y D h) : (kind Y H D).Small (Y.all.rich H) h := ⟨fun _ m => s.dom m.1, nofun⟩

theorem sec_of_has (k : (kind Y H D).Has h E) (m : g.1 ∈ D) : sec (Y.all.cen g 1) g E = 0 :=
  k.kill { g, x := (Y.all.cen g 1).1, mem := Tests.Filtration.of_mem .., central := fun y => (Subring.mem_center_iff.1 (Y.all.cen g 1).2 y).symm } ⟨m, rfl⟩

theorem gauge_tw (nef : h ∈ (Y.all.rich H).nef) (dom : Dom (Y.all.rich H) (c • h) g) {θ} (p : 0 ≤ θ) (E : Y.Cx H) : gauge h θ ((tw _ _ g).obj E) ≤ cost d c * gauge h θ E := by
  unfold Transport.gauge thinAt; grw [thin_tw nef dom, size_tw nef dom]; linarith only

theorem dom_nsmul (nef : h ∈ (Y.all.rich H).nef) (k : ℕ) : Dom (Y.all.rich H) ((k : ℝ) • h) (k • h) ∧ Dom (Y.all.rich H) ((k : ℝ) • h) (-(k • h)) :=
  ⟨(Dom.of_abs nef (x := k) (by simp)).congr rfl, (Dom.of_abs nef (x := -k) (by simp)).congr rfl⟩

variable (σ h C) in
def Lies (E : Y.Cx H) : Prop := Seen (Y.all.rich H) σ {offField} (tiny d C • h) ((2 * tiny d C) • h) E

variable (σ h C) in
def IsTestObject (E : Y.Cx H) : Prop := σ.Between (-(2 * π / 3)) (π / 6) E ∧ Lies C h σ E

variable (f : IsSharp (Y.all.rich H) h C z σ)
include f

theorem isDefect_one : ∀ δ ∈ ({offField} : Set (Y.Mod H → _)), IsDefect {g : Deg H | Dom (Y.all.rich H) (tiny d C • h) g} δ := by
  rintro _ rfl; exact isDefect_field (Dom.zero (f.ample.smul (tiny_spec f.one_le).1).nef)

theorem Lies.made {F} (l : Lies C h σ E) (m : Made σ E F) : Lies C h σ F := Seen.made l f (isDefect_one f) (tiny_spec f.one_le).1.le (tiny_spec f.one_le).2.1 m

set_option maxHeartbeats 600000 in
theorem isClass (g : Deg H) : IsClass (σ.comap (tw _ _ g)) fun E : Y.Cx H => IsTestObject C h σ ((tw _ _ g).obj E) where
  zero := have nef := (f.ample.smul (tiny_spec (d := d) f.one_le).1).nef
    And.intro (.zero ((tw _ _ g).map_isZero (isZero_zero _))) <| Lies.made f (Seen.seen_of_isNearlyRegularComplex (h := tiny d C • h + (4 * (d + 1) : ℝ) • tiny d C • h + (2 * tiny d C) • h) (isDefect_one f) nef nef (.zero (isDefect_one f))
      (by convert zero_mem (Y.all.rich H).nef; module)) (.iso .base ((tw _ _ g).map_isZero (isZero_zero _)).isoZero.symm)
  sum {A B} := fun ⟨u, x, p⟩ ⟨v, y, q⟩ => have := preservesBinaryBiproducts_of_preservesBiproducts (tw (Y.all.axes H) Y.Cᵐᵒᵖ g)
    have t := (IsExt.biprod A B).map (tw _ _ g)
    And.intro ⟨t.above₂ u.1 v.1, t.below₂ u.2 v.2⟩ <| Lies.made f ⟨x + y, fun ε pos L δ m a i => by
      linarith only [p ε pos L δ m a i, q ε pos L δ m a i, mul_le_mul_of_nonneg_left ((isDefect_one f δ m).stray_sum L.rows ((tw _ _ g).obj A) ((tw _ _ g).obj B) a) L.pos.le]⟩
      (.iso .base ((tw _ _ g).mapBiprod A B).symm)
  part t l x z := have := pi_gt_three
    have wide {E} (b : Band (σ.comap (tw _ _ g)) E) : σ.Between (-(2 * π / 3)) (π / 6) ((tw _ _ g).obj E) := ⟨b.1.mono (θ := -(2 * π / 3)), b.2.mono (θ := π / 6)⟩
    ⟨⟨wide x, l.2.made f (.sub .base (t.map (tw _ _ g)) (wide z).1)⟩, wide z, l.2.made f (.quot .base (t.map (tw _ _ g)) (wide x).2)⟩
  cut {E θ} m l := by
    have := pi_gt_three; obtain ⟨_, _⟩ := abs_le.1 m
    let τ := σ.comap (tw _ _ g)
    have b : τ.Between (-(2 * π / 3)) (π / 6) E := ⟨l.1.1, l.1.2⟩
    have x : τ.Between (-(2 * π / 3)) (π / 6) (τ.lo θ E) := ⟨(b.1.between_lo θ).1, (τ.below_lo θ E).mono⟩
    have z : τ.Between (-(2 * π / 3)) (π / 6) (τ.hi θ E) := ⟨(τ.above_hi θ E).mono, (b.2.between_hi θ).2⟩
    exact ⟨⟨⟨x.1, x.2⟩, l.2.made f (.sub .base ((τ.isExt θ E).map (tw _ _ g)) z.1)⟩, ⟨z.1, z.2⟩, l.2.made f (.quot .base ((τ.isExt θ E).map (tw _ _ g)) x.2)⟩

theorem isProbe_of_isFine_of_isPart [NeZero d] {F} (n : IsFine ∅ h E) (m : IsPart σ E F) : IsTestObject C h σ F :=
  ⟨m.2, Lies.made f ((seen_of_fine n f nofun).imp fun _ k ε p L δ m => k ε p L δ (.inl m)) m.1⟩

theorem Lies.seen (l : Lies C h σ E) (b : σ.Between (-(2 * π / 3)) (π / 6) E) (s : AreSmall Y D (tiny d C • h)) (e : ∀ g : Deg H, g.1 ∈ D → sec (Y.all.cen g 1) g E = 0) :
    Seen (Y.all.rich H) σ (defects Y H D) (tiny d C • h) ((2 * tiny d C) • h) E := by
  obtain ⟨⟨x, l⟩, κ0, κ1, -⟩ := And.intro l (tiny_spec (d := d) f.one_le)
  generalize tiny d C = κ at *
  have := pi_gt_three; have := f.one_le; have := cost_twist_constant_pos d (2 * κ)
  refine ⟨max x (C * cost d (2 * κ) * size h E + C * cost d (3 * κ) * size h E + C * cost d (2 * κ) * (size h E + cost d κ * size h E)), ?_⟩
  rintro ε p L _ (rfl | ⟨g, mem, rfl⟩) a m
  · exact (l ε p L _ rfl a m).trans (by gcongr; simp)
  obtain ⟨u, i⟩ := (tri_cone (sec (Y.all.cen g 1) g E)).desc (𝟙 _) (by rw [e g mem, zero_comp])
  have k := le_of_abs_le (L.abs_rank_le (g := g) (x := Y.all.cen g 1) (((f.turns (by positivity) m).between b).mono (by linarith) (by linarith)))
  grw [f.mass_tw m, f.mass_tw m, f.mass_tw (K := 3 * κ) ((m.add (s.dom mem)).congr (by module) rfl), ← σ.rk_iso (twAdd (add_comm g a) E),
    (isSize_size h).le₃ (ext_cone (sec (Y.all.cen g 1) g E)), size_tw f.ample.nef (s.dom mem)] at k
  grw [← le_max_right]
  change L.w * stray (offSupport g (Y.all.cen g 1).1) _ a ≤ _
  linarith only [k, rk_retract (σ := σ) (θ := -(π / 4)) ((tw _ _ a).map (toCone (sec (Y.all.cen g 1) g E))) ((tw _ _ a).map u) (by rw [← Functor.map_comp, i, CategoryTheory.Functor.map_id])]

end

variable {𝒰 : Ultrafilter ι} {η : ι → ℝ → ℝ} {H : ι → (convex P).Convex} {t : ∀ i, Test (H i)} {D : ι → Set (P → ℝ)} {h : ∀ i, Deg (H i)}

theorem exists_modulus (m : IsModulus 𝒰 η) : ∃ ω : ℝ → ℝ, Tendsto ω (𝓝[>] 0) (𝓝 0) ∧ ∀ᶠ θ in 𝓝[>] 0, ∀ᶠ i in 𝒰, η i θ ≤ ω θ := by
  let S θ := {x : ℝ | 0 ≤ x ∧ ∀ᶠ i in 𝒰, η i θ ≤ x}
  have : Tendsto (sInf <| S ·) (𝓝[>] 0) (𝓝 0) := tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (Real.sInf_nonneg fun _ => And.left),
    fun _ p => (m.2 _ (half_pos p)).mono fun θ k => (csInf_le (s := S θ) ⟨0, fun _ => And.left⟩ ⟨(half_pos p).le, k⟩).trans_lt (half_lt_self p)⟩
  refine ⟨fun θ => sInf (S θ) + θ, by simpa using this.add (tendsto_id.mono_left nhdsWithin_le_nhds), ?_⟩
  filter_upwards [m.2 1 one_pos, self_mem_nhdsWithin] with θ k p
  obtain ⟨x, ⟨-, k⟩, l⟩ := exists_lt_of_csInf_lt (s := S θ) ⟨1, zero_le_one, k⟩ (lt_add_of_pos_right _ p)
  exact k.mono fun _ => l.le.trans'

theorem le_of_splits (n : ℕ) (k : Deep X 𝒰 t D h a) (a0 : 0 ≤ a) (c0 : 0 ≤ c) (m : IsModulus 𝒰 η) (pos : 0 < ε) : ∀ᶠ i in 𝒰, ∀ ⦃Y : X.Over⦄ ⦃E : Y.Cx (H i)⦄,
    IsConvex (h i).1 → Transport.Splits (D i) (h i) (1 + n) c E → (∀ θ ∈ Set.Icc 0 1, gauge (h i) θ E ≤ η i θ) →
    |value (t i) ((tw _ _ (-(n • h i))).obj E)| ≤ c * cost d n * a * size (h i) E + ε := by
  obtain ⟨ω, lim, good⟩ := exists_modulus m
  obtain ⟨s, (s0 : 0 < s), good⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 good
  obtain ⟨x, bdd, x0, x1⟩ := ((m.2 1 one_pos).and (Ioc_mem_nhdsGT one_pos)).exists
  obtain ⟨δ, δ0, lt⟩ := exists_pos_mul_lt pos (cost d n * (c * x⁻¹ + 2 * c))
  obtain ⟨e, e0, l₁, l₂, l₃⟩ := ((eventually_le_nhds δ0).and ((eventually_le_nhds (half_pos s0)).and (eventually_le_nhds one_half_pos))).exists_gt
  obtain ⟨J, _, b, θ, w, sum, k⟩ := k (tendsto_stretch lim 1 two_pos) e e0
  have p j : 0 < 2 * θ j := mul_pos two_pos (w.pos j)
  filter_upwards [k, bdd, eventually_all.2 fun j => good ⟨p j, by linarith [w.le j]⟩] with i k bdd good Y E nef splits u
  have sz : size (h i) E ≤ x⁻¹ := one_div x ▸ (le_div_iff₀' x0).2 ((le_add_of_nonneg_left (thin_nonneg ..)).trans ((u x ⟨x0.le, x1⟩).trans bdd))
  have g : gauges (h i) b (2 * θ ·) E ≤ e := le_trans (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    ((u _ ⟨(p j).le, by linarith [w.le j]⟩).trans ((good j).trans (one_mul _).ge)) (w.nonneg j)) sum
  have := size_nonneg (h i) E
  have n0 := cost_twist_constant_pos d n
  let τ : Test (H i) := (cost d n)⁻¹ • t i ∘ₗ Products.Rough.shift (-(n • h i))
  have eq {Y : X.Over} (F : Y.Cx (H i)) : |value τ F| = (cost d n)⁻¹ * |value (t i) ((tw _ _ (-(n • h i))).obj F)| :=
    (abs_mul ..).trans (congrArg₂ _ (abs_of_pos (inv_pos.2 n0)) (congrArg (|t i ·|) (funext fun _ => (chi_shift ..).symm)))
  have key := splits.le (w.mono l₃) (add_nonneg a0 e0.le) c0 (t := τ) fun Y F fine => by
    have dom := (dom_nsmul (Y := Y) nef n).2
    rw [eq, inv_mul_le_iff₀ n0]
    refine (k (Products.Rough.isFine_twist fine fun a m => (m.add dom).congr (by module) rfl)).trans ?_
    dsimp only
    grw [size_tw nef dom, mul_add, mul_left_comm, gauges, gauges, mul_sum]
    exact add_le_add le_rfl (sum_le_sum fun j _ => (mul_le_mul_of_nonneg_left (gauge_tw nef dom (w.pos j).le F) (w.nonneg j)).trans_eq (mul_left_comm ..))
  rw [eq, inv_mul_le_iff₀ n0] at key
  grw [key, g, ← lt, ← l₁, ← sz]; linarith only

end FormsAsCovers.Summit.Robustness.Values
