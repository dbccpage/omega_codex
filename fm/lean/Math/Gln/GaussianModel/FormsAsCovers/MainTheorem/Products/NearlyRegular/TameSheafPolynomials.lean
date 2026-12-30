import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.Main

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes GenericFibreTheory.Rational Finset Filter Topology Real ZeroObject FormsAsCovers.Summit.Transport FormsAsCovers.Summit.Transport.Frame
open FormsAsCovers.Summit.Model (dim reach)
open FormsAsCovers.Summit.Model.Over (Kernels AreUniformlyThick)
open FormsAsCovers.Language.Thick (coh)
open FormsAsCovers.Shear (tw)
open Grand.Limit (Divisors IsConvex)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {h k g v : Deg H} {E F : Y.Cx H} {κ θ x y m n c C K : ℝ} {p q : Deg H → ℝ}
  {D : Set (P → ℝ)}

def IsTame (h : Deg H) (κ m : ℝ) (E : Y.Cx H) : Prop := ∀ θ ∈ Set.Ioc (0 : ℝ) 1, Transport.gauge h θ E ≤ m * θ ^ κ

theorem le_rpow (l : κ ∈ Set.Ioc 0 1) (i : θ ∈ Set.Ioc 0 1) : θ ≤ θ ^ κ := self_le_rpow_of_le_one i.1.le i.2 l.2

theorem tendsto_rpow (l : κ ∈ Set.Ioc 0 1) (m : ℝ) : Tendsto (fun θ : ℝ => m * θ ^ κ) (𝓝 0) (𝓝 0) := by
  simpa [l.1.ne'] using ((continuous_rpow_const l.1.le).tendsto 0).const_mul m

theorem thin_le_thinAt (nef : h ∈ (Y.all.rich H).nef) (c : v ∈ (Y.all.rich H).nef) (l : θ • h - v ∈ (Y.all.rich H).nef) (one : θ ≤ 1) (E : Y.Cx H) :
    thin (injective Y H) h v E ≤ (1 + cost d 1) * thinAt h θ E := by
  obtain ⟨z, m, u⟩ := Y.exists_central (U := (θ • h - v).1) l
  have i : Y.all.of (θ • h - v) z ∈ injective Y H := ⟨_, _, m, u, rfl⟩
  exact thin_mono (K := 1) nef ⟨by simpa using add_mem nef l, by convert add_mem ((Y.all.rich H).nef.smul_mem (sub_nonneg.2 one) nef) c using 1; module⟩ (Tests.Filtration.of_mem ..)
    (fun _ j => ⟨mul_mem_injective i j, mul_mem_injective j i⟩) (add_sub_cancel ..) E

namespace IsTame

theorem size (t : IsTame h κ m E) : size h E ≤ m := by
  have := t 1 (by simp); rw [Transport.gauge, one_rpow] at this; linarith [thin_nonneg (injective Y H) h ((1 : ℝ) • h) E]

theorem nonneg (t : IsTame h κ m E) : 0 ≤ m := (size_nonneg ..).trans t.size

theorem mono (t : IsTame h κ m E) (l : m ≤ n) : IsTame h κ n E := fun θ i => (t θ i).trans (mul_le_mul_of_nonneg_right l (rpow_nonneg i.1.le _))

theorem thin (t : IsTame h κ m E) (i : θ ∈ Set.Ioc 0 1) : thinAt h θ E ≤ m * θ ^ κ := le_of_add_le_of_nonneg_left (t θ i) (mul_nonneg i.1.le (size_nonneg ..))

theorem isThick (t : IsTame h κ m E) (l : κ ∈ Set.Ioc 0 1) (am : IsAmple (Y.all.rich H) h) : IsThick E := (isThick_iff am).2 <|
  squeeze_zero' (.of_forall fun _ => thin_nonneg ..) (Eventually.mono (Ioc_mem_nhdsGT one_pos) fun _ => t.thin) ((tendsto_rpow l m).mono_left nhdsWithin_le_nhds)

theorem of_le {N : Y.Cx H} (s : IsTame h κ m E) (t : IsTame h κ n F) (l : ∀ μ : Y.Cx H → ℝ, IsSize μ → μ N ≤ μ E + μ F) : IsTame h κ (m + n) N := fun θ i => by
  have := i.1
  grw [add_mul, ← s θ i, ← t θ i]; unfold Transport.gauge thinAt; grw [l _ (isSize_thin ..), l _ (isSize_size h)]; linarith

theorem of_thin (l : κ ∈ Set.Ioc 0 1) (nef : h ∈ (Y.all.rich H).nef) (one : 1 ≤ K) (s : Transport.size h E ≤ m) (t : ∀ θ ∈ Set.Ioc 0 1, thinAt h (θ / K) E ≤ m * θ ^ κ) :
    IsTame h κ (((1 + cost d 1) * K + 1) * m) E := fun θ i => by
  have := i.1; have := (size_nonneg ..).trans s; have := cost_twist_constant_pos d 1
  rw [add_one_mul (_ * K), add_mul]
  refine add_le_add ?_ (by grw [s, ← le_rpow l i, mul_comm])
  obtain u | u := le_total (θ * K) 1
  · have k := t _ ⟨by positivity, u⟩
    rw [mul_div_cancel_right₀ _ (by positivity), mul_rpow i.1.le (by positivity)] at k
    grw [k, rpow_le_self_of_one_le one l.2, ← this]; linarith
  · grw [thinAt, thin_le_size nef (.of_abs nef (x := θ) (y := 1) (by grind)), s, ← le_rpow l i]
    exact (le_mul_of_one_le_right (by positivity) u).trans_eq (by ring)

end IsTame

theorem exists_change (d : ℕ) (one : 1 ≤ K) : ∃ C ≥ 0, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {h k g : Deg H} {κ m} {E : Y.Cx H}, κ ∈ Set.Ioc 0 1 →
    IsConvex h.1 → IsConvex k.1 → IsConvex (K • h - k).1 → Dom (Y.all.rich H) (K • h) g → IsTame h κ m E →
      size k ((tw _ _ g).obj E) ≤ C * size h E ∧ IsTame k κ (C * m) ((tw _ _ g).obj E) := by
  have := cost_twist_constant_pos d K; have c := cost_twist_constant_pos d 1
  refine ⟨((1 + cost d 1) * K + 1) * (cost d K * (cost d K * (1 + cost d 1))), by positivity, fun {P _ X Y H h k g κ m E} l nef pos le dom t => ?_⟩
  change h ∈ (Y.all.rich H).nef at nef
  have big : Dom (Y.all.rich H) (K • h) k := ⟨add_mem ((Y.all.rich H).nef.smul_mem (by positivity) nef) pos, le⟩
  have := size_nonneg h E; have := t.nonneg
  have s : size k ((tw _ _ g).obj E) ≤ cost d K * (cost d K * (1 + cost d 1)) * size h E := by grw [size_le nef big, size_tw nef dom, ← c]; linarith
  rw [mul_assoc, mul_assoc _ _ m]
  refine ⟨s.trans (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (by positivity))), .of_thin l pos one (by grw [s, t.size]) fun θ i => ?_⟩
  have p : 0 ≤ θ / K := div_nonneg i.1.le (by positivity)
  grw [thinAt, thin_le nef big, thin_tw nef dom, thin_le_thinAt nef ((Y.all.rich H).nef.smul_mem p pos) ?_ i.2, t.thin i]; linarith
  simpa only [smul_sub, smul_smul, div_mul_cancel₀ θ (show K ≠ 0 by positivity)] using (Y.all.rich H).nef.smul_mem p big.2

theorem isFine_twist (f : IsFine D h E) (l : ∀ a, Dom (Y.all.rich H) k a → Dom (Y.all.rich H) h (a + g)) : IsFine D k ((tw _ _ g).obj E) := by
  obtain ⟨M, u, s⟩ := f.lies.field
  obtain ⟨j⟩ := Rate.Fast.rows_tw 0 g E
  have i := (GrMod.mapCoefficientsFunctor _ (isFinite Y.Cᵐᵒᵖ).ι).mapIso j
  refine ⟨fun a m j n => (cohomologyLength_twist₂ ..).trans (f.regular (l a m) j n), f.thick.twist g, ⟨M.twist g, (GrMod.twistF _ _ g).map u ≫ i.inv, fun a m =>
    ⟨epi_comp' (s _ (l a m)).1 (inferInstanceAs (Epi ((GrMod.eval _ _ a).mapIso i).inv)), ?_⟩⟩, fun Z z a m b n e => ?_⟩
  · have := (s _ (l a m)).2
    simp only [Model.Over.IsOver, Model.Over.mul, sub_self] at this ⊢; exact this
  have := f.lies.kills Z z _ (l a m) _ (l b n) (by push_cast; rw [← e]; abel)
  rw [add_sub_add_right_eq_sub] at this
  exact (rank_of_arrowIso (g := (coh 0 E).act (a + g) (b + g) _) (Arrow.isoMk ((GrMod.eval _ _ a).mapIso j) ((GrMod.eval _ _ b).mapIso j) (j.hom.comm ..).symm)).trans this

variable (Y) in
def IsSmall (D : Set (P → ℝ)) (h : Deg H) (K κ x m : ℝ) (p : Deg H → ℝ) : Prop := ∃ (I : Type) (_ : Fintype I) (F : I → Y.Cx H) (u n : I → ℝ),
  (∀ i, IsFine D (K • h) (F i) ∧ IsTame h κ (n i) (F i)) ∧ p = ∑ i, u i • (F i).obj.chi ∧ ∑ i, |u i| * size h (F i) ≤ x ∧ ∑ i, |u i| * n i ≤ m

variable (X) in
def IsSlight (h : Deg H) (κ x m : ℝ) (p : Deg H → ℝ) : Prop := ∀ ⦃t A B⦄, IsTest X t h A B κ → |t p| ≤ A * x + B * m

namespace IsSmall

theorem zero : IsSmall Y D h K κ 0 0 0 := ⟨Empty, inferInstance, 0, 0, 0, by simp⟩

theorem mono : IsSmall Y D h K κ x m p → x ≤ y → m ≤ n → IsSmall Y D h K κ y n p | ⟨I, _, F, u, n, f, e, a, b⟩, l, k => ⟨I, _, F, u, n, f, e, a.trans l, b.trans k⟩

theorem add : IsSmall Y D h K κ x m p → IsSmall Y D h K κ y n q → IsSmall Y D h K κ (x + y) (m + n) (p + q)
  | ⟨I, _, F, u, n, f, e, a, b⟩, ⟨J, _, G, v, k, g, e', a', b'⟩ => ⟨I ⊕ J, inferInstance, Sum.elim F G, Sum.elim u v, Sum.elim n k, Sum.forall.2 ⟨f, g⟩, by simp [e, e'],
    by simpa using add_le_add a a', by simpa using add_le_add b b'⟩

theorem smul (t : ℝ) : IsSmall Y D h K κ x m p → IsSmall Y D h K κ (|t| * x) (|t| * m) (t • p)
  | ⟨I, _, F, u, n, f, e, a, b⟩ => ⟨I, inferInstance, F, (t * u ·), n, f, by simp [e, smul_sum, mul_smul], by grw [← a]; simp [mul_sum, mul_assoc], by grw [← b]; simp [mul_sum, mul_assoc]⟩

theorem sum {I : Type} {s : Finset I} {x m : I → ℝ} {p : I → Deg H → ℝ} (k : ∀ i ∈ s, IsSmall Y D h K κ (x i) (m i) (p i)) :
    IsSmall Y D h K κ (∑ i ∈ s, x i) (∑ i ∈ s, m i) (∑ i ∈ s, p i) := by
  induction s using cons_induction with
  | empty => exact zero
  | cons i s _ ih => rw [forall_mem_cons] at k; simpa only [sum_cons] using k.1.add (ih k.2)

theorem le {t : Test H} {A B : ℝ} (s : IsSmall Y D h K κ x m p) (pos : 0 ≤ A ∧ 0 ≤ B)
    (l : ∀ (F : Y.Cx H) n, IsFine D (K • h) F → IsTame h κ n F → |t F.obj.chi| ≤ A * size h F + B * n) : |t p| ≤ A * x + B * m := by
  obtain ⟨⟨I, _, F, u, n, f, rfl, a, b⟩, _, _⟩ := And.intro s pos
  grw [← a, ← b, map_sum, abs_sum_le_sum_abs, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => by grw [map_smul, smul_eq_mul, abs_mul, l _ _ (f i).1 (f i).2]; linarith

theorem isSlight (s : IsSmall Y ∅ h K κ x m p) (nef : IsConvex h.1) (one : 1 ≤ K) : IsSlight X h κ x m p := fun _ _ _ t =>
  s.le t.nonneg fun _ _ f => t.bounded (f.of_subset fun _ i => (i.congr (one_smul ℝ h).symm rfl).of_le nef one)

end IsSmall

theorem chi_twist (E : Y.Cx H) (g) : ((tw _ _ g).obj E).obj.chi = shift g E.obj.chi := by ext; simp [Large.chi]

def IsPoly (p : Deg H → ℝ) : Prop := ∃ f : Grand.PolyFun (Deg H), ⇑f = p

namespace IsPoly

theorem chi [NeZero d] (E : Y.Cx H) : IsPoly E.obj.chi := ⟨Grand.GradedComplexes.hilbert E, rfl⟩
theorem add : IsPoly p → IsPoly q → IsPoly (p + q) | ⟨f, a⟩, ⟨g, b⟩ => ⟨f + g, a ▸ b ▸ rfl⟩
theorem sub : IsPoly p → IsPoly q → IsPoly (p - q) | ⟨f, a⟩, ⟨g, b⟩ => ⟨f - g, a ▸ b ▸ rfl⟩
theorem smul (c : ℝ) : IsPoly p → IsPoly (c • p) | ⟨f, a⟩ => ⟨c • f, a ▸ rfl⟩

theorem sum [NeZero d] {I : Type} (s : Finset I) (F : I → Y.Cx H) (u : I → ℝ) : IsPoly (∑ i ∈ s, u i • (F i).obj.chi) :=
  sum_induction _ _ (fun _ _ => add) ⟨0, rfl⟩ fun _ _ => (chi _).smul _

theorem ext : IsPoly p → IsPoly q → IsAmple (Y.all.rich H) h → (∀ a, Dom (Y.all.rich H) h a → p a = q a) → p = q := by
  rintro ⟨f, rfl⟩ ⟨g, rfl⟩ am e; rw [polyFun_ext_range am e]

end IsPoly

def IsPiece (σ : Stability (Y.Cx H)) (D : Set (P → ℝ)) (h : Deg H) (C : ℝ) (W : Y.Cx H) : Prop :=
  Seen (Y.all.rich H) σ (defects Y H D) (tiny d C • h) ((2 * tiny d C) • h) W ∧ σ.Between (-(2 * π / 3)) (π / 6) W

theorem areSmall_empty : AreSmall Y ∅ h := nofun

theorem isPiece_of [NeZero d] {σ : Stability (Y.Cx H)} {z} (f : IsSharp (Y.all.rich H) h C z σ) (s : AreSmall Y D (tiny d C • h)) (n : IsFine D h E)
    (a : IsPart σ E F) : IsPiece σ D h C F :=
  have ⟨κ0, κ1, _⟩ := tiny_spec (d := d) f.one_le
  ⟨(seen_of_fine n f s).made f (s.isDefect (f.ample.smul κ0).nef) κ0.le κ1 a.1, a.2⟩

set_option maxHeartbeats 400000 in
theorem exists_cones (d : ℕ) [NeZero d] (K : ℝ) {z : Fin (d + 1) → ℂ} (one : 1 ≤ C) (sum : ∑ n, z n = 1)
    (all : ∀ (i : Case d) (h : i.G), IsAmple i.A h → ∃ σ : Stability (i.𝔸.Mod i.c.R), IsSharp i.A h C z σ) :
    ∃ c ≥ 0, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {h} {σ : Stability (Y.Cx H)} {A B E κ ω D}, X.IsBig H → AreSmall Y D (tiny d C • h) →
      IsSharp (Y.all.rich H) h C z σ → κ ∈ Set.Ioc 0 1 → IsExt A B E → IsPiece σ D h C A → IsPiece σ D h C B → IsTame h κ ω E →
        IsSmall Y.flat D h K κ (c * size h E) (c * ω) E.obj.chi := by
  obtain ⟨κ0, κ1, -⟩ := tiny_spec (d := d) one
  obtain ⟨k, long, le⟩ := (tendsto_natCast_atTop_atTop.eventually ((eventually_ge_atTop (d + 1 : ℝ)).and (eventually_ge_atTop K))).exists
  obtain ⟨m, m1, coarse⟩ := (tendsto_natCast_atTop_atTop.eventually ((eventually_ge_atTop (1 : ℝ)).and
    (eventually_ge_atTop (2 * (C * ((d + 5) * (26 * k + (26 * k + 1 + d)))))))).exists
  obtain ⟨U, -, first⟩ := exists_quot d (p := turned z 1 (-(π / 4))) (by simp [eval_turned sum]) 1
  choose u deg second using fun i => exists_quot d (p := .X ^ (26 * k + 1) * turned z m (angle i)) (by simpa [eval_turned sum] using cos_angle i) U
  let I := near d ×ˢ range (d + 1)
  obtain ⟨b, hb⟩ : ∃ b, b = coneLimitCostConstant d (2 * partCostConstant d m C * cost d (26 * k + 1 + d)) := ⟨_, rfl⟩
  have := cost_twist_constant_pos d 1
  obtain ⟨S, S0, hS⟩ : ∃ S ≥ 0, S = ∑ i : I, |(u i.1.1).coeff i.1.2| := ⟨_, sum_nonneg fun _ _ => abs_nonneg _, rfl⟩
  refine ⟨S * (((1 + cost d 1) * 2 + 1) * |b|), by positivity, fun {P _ X Y H h σ A B E κ ω D} big s f hκ t left right tame => ?_⟩
  rw [hS]
  have thick := tame.isThick hκ f.ample
  have seen : ∀ W ∈ [A, B], IsPiece σ D h C W := by simp [left, right]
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
  rw [← hb] at within
  have := size_nonneg h E
  refine ⟨I, inferInstance, F, fun i => (u i.1.1).coeff i.1.2, _, fun j => ⟨(fine j).of_subset fun _ i => i.of_le f.ample.nef le,
    .of_thin (m := |b| * ω) hκ f.ample.nef one_le_two (by grw [(within j).1, ← tame.size, ← le_abs_self]) fun θ i => ((within j).2 θ i).trans ?_⟩, ?_, ?_, by rw [← sum_mul]; linarith only⟩
  · rw [mul_assoc]; exact mul_le_mul (le_abs_self b) (tame θ i) (gauge_nonneg i.1.le) (abs_nonneg b)
  · refine IsPoly.ext (Y := Y) (.chi E) (.sum _ F _) (f.ample.smul (d.cast_add_one_pos.trans_le long)) fun a i => ?_
    rw [same, Finset.sum_apply, Finset.sum_apply, ← I.sum_coe_sort]; exact sum_congr rfl fun j _ => by rw [Pi.smul_apply _ (F j).obj.chi, chi j a i]; rfl
  · rw [mul_assoc, sum_mul]; refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    grw [(within j).1, ← le_abs_self b, mul_assoc]
    exact le_mul_of_one_le_left ((size_nonneg ..).trans (within j).1) (by linarith)

variable (X) in
structure IsTestOn (D : Set (P → ℝ)) (t : Test H) (k : Deg H) (A B κ : ℝ) : Prop where
  nonneg : 0 ≤ A ∧ 0 ≤ B
  bounded ⦃Y : X.Over⦄ ⦃E : Y.Cx H⦄ ⦃m : ℝ⦄ : IsFine D k E → IsTame k κ m E → |value t E| ≤ A * size k E + B * m

theorem isTestOn_empty {t A B} : IsTestOn X ∅ t k A B κ ↔ IsTest X t k A B κ := ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem exists_shift (d : ℕ) [NeZero d] : ∃ ε > (0 : ℝ), ∀ K ≥ (1 : ℝ), ∃ C ≥ 0, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {H} {h k g : Deg H} {t A B κ D}, X.IsBig H →
    AreSmall X.self D (ε • h) → κ ∈ Set.Ioc 0 1 →
    IsAmple (X.self.all.rich H) h → IsConvex k.1 → IsConvex (K • h - k).1 → Dom (X.self.all.rich H) (K • h) g → 
    IsTestOn X D t k A B κ → IsTestOn X D (t ∘ₗ shift g) h (C * A) (C * B) κ := by
  obtain ⟨C, z, l, sum, all⟩ := exists_sharp d
  refine ⟨_, (tiny_spec (d := d) l).1, fun K one => ?_⟩
  obtain ⟨c, c0, cones⟩ := exists_cones d (K + K) l sum all
  obtain ⟨b, b0, change⟩ := exists_change d one
  refine ⟨b * c, by positivity, fun {P _ X H h k g t A B κ D} big s hκ am pos le dom ⟨⟨A0, B0⟩, test⟩ => ⟨⟨by positivity, by positivity⟩, fun Y E m fine tame => ?_⟩⟩
  obtain ⟨σ, f⟩ : ∃ σ : Stability (Y.Cx H), IsSharp (Y.all.rich H) h C z σ := all ⟨Y.all.rich H, ⟨Y.Cᵐᵒᵖ⟩⟩ h am
  have := pi_gt_three; have zero := isZero_zero (Y.Cx H)
  refine ((cones (Y := Y) big s f hκ (.zero_id zero E) (isPiece_of f s fine ⟨.sub .base (.zero_id zero E) (f.narrow fine.1).1.mono, .zero zero, .zero zero⟩)
    (isPiece_of f s fine ⟨.base, (f.narrow fine.1).mono⟩) tame).le (A := A * b) (B := B * b) ⟨by positivity, by positivity⟩ fun F n fine tame => ?_).trans_eq (by ring)
  obtain ⟨s, tame⟩ := change (Y := Y.flat) hκ am.nef pos le dom tame
  have := test (isFine_twist fine fun a i => ((i.mono le).add dom).congr (add_smul ..).symm rfl) tame
  rw [value, chi_twist] at this
  grw [mul_assoc, mul_assoc, ← s]; exact this

end FormsAsCovers.Summit.Products.Rough
