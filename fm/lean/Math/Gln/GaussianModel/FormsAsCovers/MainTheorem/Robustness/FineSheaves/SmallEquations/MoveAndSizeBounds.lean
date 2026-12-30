import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FineSheaves.SmallEquations.Transfer

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough.SmallEquations
open CategoryTheory Limits QuaternionForms RamanujanBound RamanujanBound.Axes Finset Filter FormsAsCovers.Summit.Transport
open Summit.Model (dim)
open Summit.Model.Over (Kernels)
open Transport.Frame (rowsOf irreg IsSharp)
open FormsAsCovers.Shear (tw)
open Grand.Limit (Divisors IsConvex)
open Spans (Slide)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a c e g h : Deg H} {δ : ℝ}
  {M' : Y.Mod H} {κ x m C : ℝ} {p : Deg H → ℝ}
variable [EquationSet P] [NeZero d]

theorem kills_power {Z} (k : Summit.Model.Over.Kills M Z) (ι : Type) [Fintype ι] : Summit.Model.Over.Kills (power M ι) Z :=
  fun a b l => ModuleCat.hom_ext (LinearMap.ext fun v => funext fun i => congrArg (· (v i)) (k a b l))

theorem IsSlight.of_lt (s : ∀ ε > δ, IsSlight X h κ (C * ε) m p) : IsSlight X h κ (C * δ) m p := fun _ _ _ t =>
  ge_of_tendsto (x := nhdsWithin δ (.Ioi δ)) ((((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul C).const_mul _).add_const _) (eventually_mem_nhdsWithin.mono (s · · t))

variable (d) in
theorem exists_slight {K : ℝ} (one : 1 ≤ K) : ∃ C ≥ 0, ∀ {P : Type} [Divisors P] [EquationSet P] {X : Summit.Model P d} {H} {h k : Deg H} (g) {κ x m p q}, Fine X h → X.IsBig H → κ ∈ Set.Ioc 0 1 →
    IsAmple (X.self.all.rich H) h → IsConvex k.1 → IsConvex (K • h - k).1 → Dom (X.self.all.rich H) (K • h) g → IsSlight X h κ x m p → (∀ a, p a = q (a + g)) →
      IsSlight X k κ (C * x) (C * m) q := by
  have move := (exists_shift d).choose_spec.2
  obtain ⟨C, C0, move⟩ := move K one
  refine ⟨C, C0, fun {P _ _ X H h k} g {κ x m p q} tiny big l am nef le dom s e t A B test => ?_⟩
  rw [show q = shift (-g) p by ext; simp [e]]
  exact (s (move big (tiny.le am.cv (by simp [slack])) l am nef le dom.neg test)).trans_eq (by ring)

variable (d) in
theorem exists_identity : ∃ n ≥ (1 : ℕ), ∃ γ ≥ (0 : ℝ), ∀ {P : Type} [Divisors P] [EquationSet P] {X : Summit.Model P d} {Y : X.Over} {H} {M : Y.Mod H} {h h' c c' : Deg H} {N}, IsSheaf M →
    IsAmple (Y.all.rich H) h → IsConvex h'.1 → IsConvex (h - h').1 → Dom (Y.all.rich H) h (c' - c) → IsConvex (c - (N + n) • h).1 →
    ∃ Φ : Transfer M M h c h' c' n N γ, ∀ o (ι : Type) [Fintype ι] Z, Φ.map o (ι := ι) Z = Z := by
  obtain ⟨n, -, B, B1, spread⟩ := exists_window d (reach d + 2)
  refine ⟨n + (d + 1), by omega, B * (2 + 2 * 2 ^ (d + 1)), by positivity, fun {P _ _ X Y H M h h' c c' N} s am nef le dom first => ?_⟩
  have := s.lengths
  obtain ⟨𝔸, _, rfl⟩ : ∃ 𝔸, Same (Y.all.axes H) 𝔸 ∧ 𝔸.h = h := ⟨am.axes, inferInstance, rfl⟩
  have key {ι : Type} [Fintype ι] {Z : GradedSubmodules (power M ι)} {o δ a b} (m : Dom (Y.all.rich H) ((N : ℝ) • 𝔸.h) o) l (k : a ∈ ray h' b (reach d))
      (i : Dom (Y.all.rich H) 𝔸.h (b - (o + c'))) :=
    spread 𝔸 (c := o + c) (Z := Z) (δ := δ) (a := a) (s.pow ι) am (convex_add (convex_add first m.plus rfl) (convex_nsmul am.cv (d + 1))) l
      (dom_trans am.cv (x := reach d) ((dom_ray nef k).mono (show IsConvex (_ - _ : Deg H).1 from convex_of (convex_nsmul le (reach d)))) 
        ((dom.add i).congr (two_smul ℝ _).symm rfl) (by simp))
  have same (a) : Dom (Y.all.rich H) 𝔸.h (a - a) := (sub_self a).symm ▸ .zero am.nef
  have less {δ : ℝ} (p : 0 ≤ δ) : 0 ≤ 2 ^ (d + 1) * δ := by positivity
  refine ⟨⟨fun _ _ _ Z => Z, fun _ _ _ _ _ => rfl, fun {ι _ Z o δ} m r b i 𝔹 _ e a k => ?_, fun {ι ι' _ _ o e δ f U Z V V'} _ m m' u v t => ⟨f, t.le, t.maps, fun a k => ?_, fun a k => ?_⟩⟩,
    fun _ _ _ _ => rfl⟩ <;> rw [mul_assoc]
  · exact (key m (fun b l => (isNear_iff.1 r 𝔸 rfl b (ray_mono (by omega) l)).trans (by linarith only [r.nonneg am, less (r.nonneg am)])) k i).1 nef
      (convex_add le (convex_nsmul am.cv (reach d + 1))) 𝔹 e a rfl
  all_goals have δ0 := u.left.nonneg am
  · rw [← twistedMap_apply f Z rfl]
    refine (key m' (fun b l => (isNear_iff.1 v.right 𝔸 rfl b (ray_mono (by omega) l)).trans (by linarith only [δ0, less δ0]))
      (k.imp fun _ => .imp_right fun e => by rw [← e]; module) (same _)).2 (V ⊔ twistedMap f Z) ?_
    rintro _ ⟨j, l, rfl⟩
    rw [show o + e + c + j • 𝔸.h = o + c + j • 𝔸.h + e by module, GradedSubmodules.sup_apply, twistedMap_apply f Z rfl]
    exact (t.coker _ ⟨j, by omega, rfl⟩).trans (by linarith only [δ0, less δ0])
  refine (ex_sub_le U Z V V' (t.maps a).2).trans ((key m (fun b l => ?_) k (same _)).2 U fun b l => (t.ker (ray_mono (by omega) l)).trans (by linarith only [less δ0]))
  linarith only [δ0, isNear_iff.1 u.left 𝔸 rfl b (ray_mono (by omega) l), le_of_abs_le (abs_submoduleKoszulLength_sub_le_of_ray (a := b) (Z := Z ⊓ twistedComap f V) 𝔸
    (le_inf t.le.1 fun a => Submodule.map_le_iff_le_comap.1 (t.maps a).1) fun _ i => t.ker (ray_trans l le_rfl i))]

set_option maxHeartbeats 400000 in
variable (d) in
theorem exists_move : ∃ N : ℕ, ∃ C ≥ (0 : ℝ), ∀ K ≥ (1 : ℝ), ∃ C' ≥ (0 : ℝ), ∀ {P : Type} [Divisors P] [EquationSet P] {X : Summit.Model P d} {Y : X.Over} {H} {M : Y.Mod H} {h h' k c c' : Deg H}
    {Z : GradedSubmodules M} {κ ω δ}, Fine X h' → X.IsBig H → IsSlim M k κ ω → IsAmple (Y.all.rich H) k → IsAmple (Y.all.rich H) h' → IsConvex (h - h').1 → Dom (Y.all.rich H) h (c' - c) →
    IsConvex (c - N • h).1 → IsConvex (K • k - c).1 → IsNear (GradedSubmodules.mod Z) h (ray h c N) δ → IsSlight X h' κ (C * δ) (C' * ω) (shift c' (hilbert h' c' Z - hilbert h c Z)) := by
  obtain ⟨n, pos, γ, γ0, identity⟩ := exists_identity d
  obtain ⟨N, C, C0, carries⟩ := exists_carries d (le_refl (n + (d + 1)))
  obtain ⟨S, S0, slight⟩ := exists_slight d (K := (constants d).o + 1) (by simp)
  refine ⟨N + n + 2, 2 * (S * (C * γ)), by positivity, fun K one => ?_⟩
  obtain ⟨B, B0, base⟩ := exists_bases d one
  refine ⟨2 * (S * (C * B)), by positivity, fun {P _ _ X Y H M h h' k c c' Z κ ω δ} tiny big s ample am' le dom first last reg => .of_lt fun ε l => ?_⟩
  have := s.lengths
  have am : IsAmple (Y.all.rich H) h := by simpa using am'.add (show h - h' ∈ _ from le)
  have start (j : ℕ) (l : j ≤ N + n + 2 := by omega) := convex_ray (n := 0) first am.cv mem_ray j
  obtain ⟨p, -, carries⟩ := carries s.toIsSheaf big am (start N) ((reg.nonneg am).trans_lt l) (reg.mono ray_mono l.le)
  have key {g b : Deg H} (a : IsAmple (Y.all.rich H) g) (le : IsConvex (h - g).1) (dom : Dom (Y.all.rich H) h (b - c)) (ge : IsConvex (g - h').1)
      (near : Dom (Y.all.rich H) g (b - c')) : IsSlight X h' κ (S * (C * (γ * ε))) (S * (C * (B * ω))) (shift c' (s.toSheaf.cx.obj.chi - hilbert g b Z - shift (-c) p)) := by
    obtain ⟨Φ, e⟩ := identity (N := N) s.toIsSheaf am a.cv le dom (start (N + n))
    have bases ⦃o⦄ (m : Dom (Y.all.rich H) ((N : ℝ) • h) o) (ι : Type) [Fintype ι] : IsBase (power M ι) g (o + b) κ (Fintype.card ι * (B * ω)) := by
      suffices k : Rough.IsBase (power M ι) g (o + b) κ (Fintype.card ι * (B * ω)) from ⟨k.1, k.2, k.3, k.4, fun Z i => kills_power (s.kills Z i) ι, tiny.more ge⟩
      simpa only [add_assoc, sub_add_cancel] using base (N := N + 1) s.old ample a.cv le (start (N + 1 + 1)) last (dom_trans am.cv m (dom.congr (one_smul ℝ _).symm rfl) (by simp) rfl) ι
    have cv := (bases (.zero (convex_smul am.cv N.cast_nonneg)) Unit).first
    rw [zero_add] at cv
    refine slight (origin d g 0 + (b - c')) (tiny.more ge) big s.mem a am'.cv (convex_add ge (convex_nsmul a.cv (constants d).o)) (dom_trans a.cv (dom_origin a.cv)
      (Dom.congr (A := Y.all.rich H) near (one_smul ℝ _).symm rfl) le_rfl rfl) (carries (I := Unit) (w := 1) (g := fun _ => b - c) Φ ⟨s.toIsSheaf, a, le, ⟨γ0, mul_nonneg B0 s.nonneg⟩, bases,
        fun _ => (dom.congr (one_smul ℝ _).symm rfl).of_le am.nef (mod_cast pos), fun _ _ _ _ => ⟨0, fun ι _ T η _ => by rw [e, add_assoc, sub_add_cancel]; simp⟩⟩) fun x => ?_
    rw [e, e, centred, centred, hilbert_unit s.toIsSheaf a cv, hilbert_unit s.toIsSheaf a cv, (hilbert_ends a s.toSheaf cv).2, Fintype.sum_unique]
    simp only [Pi.sub_apply, shift_apply, Pi.one_apply, one_smul, show x + (origin d g 0 + (b - c')) + c' = x + origin d g b by simp only [origin]; module]
    exact congrArg (_ - p ·) (by simp only [origin]; module)
  convert (key (b := c) am (by simpa using convex_smul am.cv le_rfl) (by simpa using Dom.zero am.nef) le (by simpa using dom.neg)).sub
    (key am' le dom (by simpa using convex_smul am.cv le_rfl) (by simpa using Dom.zero am'.nef)) using 1
  exacts [by ring, by ring, by simp only [map_sub]; abel]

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
  {k : Deg H} {κ x m K : ℝ} {p : Deg H → ℝ} {N : ℕ}
variable [EquationSet P] [NeZero d]

variable (X) in
structure Window (N : ℕ) (K : ℝ) (k h c : Deg H) : Prop extends old : Rough.Window X N K k h c where
  small : Fine X h

variable (d)

theorem exists_return (K : ℝ) : ∃ C ≥ 0, ∀ {P : Type} [Divisors P] [EquationSet P] {X : Summit.Model P d} {H} {h k c : Deg H} (g s) {N κ x m p q}, Window X N K k h c → κ ∈ Set.Ioc 0 1 →
    Dom (X.self.all.rich H) (((constants d).o : ℝ) • h) g → Dom (X.self.all.rich H) ((2 * K + 2 * d) • k) s → IsSlight X h κ x m p → (∀ a, p a = q (a + (g + c - s))) →
      IsSlight X k κ (C * x) (C * m) q := by
  obtain ⟨L, one, l₁, l₂⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop K).and (eventually_ge_atTop ((constants d).o + K * K + (2 * K + 2 * d) * K)))).exists
  obtain ⟨C, C0, slight⟩ := exists_slight d one
  refine ⟨C, C0, fun {P _ _ X H h k c} g s {N κ x m p q} w l a b => ?_⟩
  have am := w.am X.self; have := zero_le_one.trans w.one_le
  exact slight _ w.small w.big l am w.ample.cv (convex_add w.step (convex_smul am.cv (sub_nonneg.2 l₁))) (dom_trans am.cv (dom_trans am.cv a
    (w.dom (c' := 0) (convex_of (convex_smul am.cv le_rfl)) (convex_of (convex_smul w.ample.cv this))).neg le_rfl rfl)
    (b.mono (show IsConvex (((2 * K + 2 * d) * K) • h - _).1 from convex_of (convex_smul w.step (t := 2 * K + 2 * d) (by positivity)))).neg l₂)

theorem eventually_long : ∀ᶠ N in atTop, ∀ K, ∀ᶠ C : ℝ in atTop, ∀ {P : Type} [Divisors P] [EquationSet P] {X : Summit.Model P d} {H} {k h g : Deg H} {Y : X.Over} {R : ℕ} {M : ℕ → Y.Mod H}
    {M' : Y.Mod H} {U Z : ∀ j, GradedSubmodules (M j)} {V : ℕ → GradedSubmodules M'} {c κ ω δ'} {s : ℕ → Deg H} {δ : ℕ → ℝ} {f : ∀ j, Slide (M j) M' (s j)}, Window X N K k h c → IsSlim M' k κ ω →
    Dom (X.self.all.rich H) ((2 * K + 2 * d) • k) g → IsPair (V 0) (V R) h (ray h c N) δ' → (∀ j < R, Window X N K k h (c - s j) ∧ IsSlim (M j) k κ ω ∧
      IsPair (U j) (Z j) h (ray h (c - s j) N) (δ j) ∧ Step (f j) (U j) (Z j) (V j) (V (j + 1)) (ray h (c - s j) N) (δ j)) →
    IsSlight X k κ (C * (δ' + ∑ j ∈ range R, δ j)) (C * (R * ω))
      (shift g (hilbert h c (V R) - hilbert h c (V 0) - ∑ j ∈ range R, shift (-s j) (hilbert h (c - s j) (Z j) - hilbert h (c - s j) (U j)))) := by
  filter_upwards [exists_long d 1, eventually_ge_atTop 1] with N ⟨L, L0, long⟩ one K
  obtain ⟨B, B0, base⟩ := exists_base d (le_max_left 1 K)
  obtain ⟨S, S0, back⟩ := exists_return d K
  filter_upwards [eventually_ge_atTop (S * (2 * L)), eventually_ge_atTop (S * (L * B))] with C l₁ l₂ P _ _ X H k h g Y R M M' U Z V c κ ω δ' s δ f w slim dom ends steps
  have am := w.am Y
  replace base {M : Y.Mod H} {c} (w : Window X N K k h c) (s : IsSlim M k κ ω) : IsBase M h c κ (B * ω) :=
    have b := base s.old w.ample (w.am Y).cv w.one ((max_eq_right w.one_le).symm ▸ w.centre)
    ⟨b.1, b.2, b.3, b.4, s.kills, w.small⟩
  obtain ⟨φ, small, long⟩ := long w.big am (base w slim)
  have sum := (IsSmall.sum (s := range R) fun j m => have ⟨w, l, p, t⟩ := steps j (mem_range.1 m); long (sub_add_cancel c (s j)) (base w l) p.left p.right t).slightOn am.cv le_rfl
  refine (back _ g w slim.mem (dom_origin am.cv) dom sum fun a => ?_).mono ?_ (by have := slim.nonneg; grw [← l₂, sum_const, card_range, nsmul_eq_mul]; linarith only)
  · rw [sum_sub_distrib, sum_range_sub fun j => centred h c (V j)]
    simp only [centred, shift_apply, Pi.sub_apply, Finset.sum_apply, show a + (origin d h 0 + c - g) + g = a + origin d h c by simp only [origin]; module,
      show ∀ s, a + origin d h c + -s = a + origin d h (c - s) from fun _ => by simp only [origin]; module]
  have := slim.lengths; have p := ends.left.nonneg am
  have q : 0 ≤ ∑ j ∈ range R, δ j := sum_nonneg fun j m => have ⟨_, l, p, _⟩ := steps j (mem_range.1 m); have := l.lengths; p.left.nonneg am
  grw [sum_add_distrib, sum_range_sub fun j => φ (V j), ← mul_sum, le_of_abs_le (small ends.right), ← neg_le_of_abs_le (small ends.left), ← l₁]
  linarith only [mul_nonneg S0 (mul_nonneg L0 q)]

set_option maxHeartbeats 400000 in
theorem eventually_move : ∀ᶠ N in atTop, ∀ K, ∀ᶠ C : ℕ in atTop, ∀ {P : Type} [Divisors P] [EquationSet P] {X : Summit.Model P d} {H} {k h : Deg H} {Y : X.Over} {M : Y.Mod H} {Z : GradedSubmodules M}
    {c c' t A B κ ω δ}, Window X N K k h c → Window X N K k h c' → IsTest X t k A B κ → IsSlim M k κ ω →
    (∀ j ≤ C, IsNear (GradedSubmodules.mod Z) h (ray h (c + (j / C : ℝ) • (c' - c)) N) δ) → |t (hilbert h c' Z) - t (hilbert h c Z)| ≤ C * (A * δ + B * ω) := by
  obtain ⟨n, D, D0, move⟩ := exists_move d
  filter_upwards [eventually_ge_atTop n] with N long K
  obtain ⟨D', D0', move⟩ := move _ (le_max_left 1 K)
  obtain ⟨S, S0, back⟩ := exists_return d K
  obtain ⟨J, big⟩ := exists_nat_gt (K * K)
  have J0 : 0 < J := mod_cast (mul_self_nonneg K).trans_lt big
  filter_upwards [eventually_ge_atTop (2 * J), tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * J * (S * D)), tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * J * (S * D'))]
    with C l₀ l₁ l₂ P _ _ X H k h Y M Z c c' t A B κ ω δ w w' test slim near
  have am := w.am Y; have C0 : (0 : ℝ) < C := by norm_cast; omega
  obtain ⟨s, large, small⟩ : ∃ s, C ≤ 2 * J * s ∧ s * J ≤ C :=
    ⟨C / (2 * J) + 1, (Nat.lt_mul_div_succ C (by omega)).le, by linarith only [l₀, Nat.mul_div_le C (2 * J)]⟩
  let x (i : ℕ) : ℝ := (min (i * s) C : ℕ) / C
  have each (i) : |t (hilbert h (c + x (i + 1) • (c' - c)) Z) - t (hilbert h (c + x i • (c' - c)) Z)| ≤ A * (S * (D * δ)) + B * (S * (D' * ω)) := by
    have v (i) : Window X N K k h (c + x i • (c' - c)) :=
      have p : 0 ≤ x i := by positivity
      have q : 0 ≤ 1 - x i := sub_nonneg.2 (div_le_one_of_le₀ (by simp) C0.le)
      { w with first := convex_add (convex_smul w.first q) (convex_smul w'.first p), centre := convex_add (convex_smul w.centre q) (convex_smul w'.centre p) }
    rw [← map_sub]
    refine back 0 0 (v (i + 1)) slim.mem (.zero (convex_smul am.cv (by positivity))) (.zero (convex_smul w.ample.cv (by linarith only [w.one_le, d.cast_nonneg (α := ℝ)])))
      (move (c' := c + x (i + 1) • (c' - c)) w.small w.big slim w.ample am (convex_of (convex_smul am.cv le_rfl)) ?_ ((v i).start n) ((max_eq_right w.one_le).symm ▸ (v i).centre)
        ((near _ (min_le_right ..)).mono ray_mono)) (fun a => by rw [zero_add, sub_zero, shift_apply]) test
    have p : 0 ≤ x (i + 1) - x i := sub_nonneg.2 (by unfold x; gcongr; omega)
    have le : (x (i + 1) - x i) * (K * K) ≤ 1 := by
      have : ((min ((i + 1) * s) C : ℕ) : ℝ) ≤ s + (min (i * s) C : ℕ) := by rw [← Nat.cast_add, Nat.cast_le, add_one_mul]; omega
      grw [big.le]; rw [← sub_div, div_mul_eq_mul_div, div_le_one C0]; grw [sub_le_iff_le_add.2 this]
      exact_mod_cast small
    exact ((((w.dom (Y := Y) (convex_of (w'.start 0)) w'.centre).smul p).congr (smul_smul ..) rfl).of_le (y := 1) am.nef le).congr (one_smul ..) (by rw [add_sub_add_left_eq_sub, sub_smul])
  have sum := (abs_sum_le_sum_abs ..).trans (sum_le_card_nsmul (range (2 * J)) _ _ fun i _ => each i)
  rw [sum_range_sub fun i => t (hilbert h (c + x i • (c' - c)) Z), show x (2 * J) = 1 from (congrArg (fun n : ℕ => (n / C : ℝ)) (min_eq_right large)).trans (div_self C0.ne'),
    show x 0 = 0 by simp [x], one_smul, add_sub_cancel, zero_smul, add_zero, card_range, nsmul_eq_mul] at sum
  have := slim.lengths; push_cast at sum
  linarith only [sum, mul_le_mul_of_nonneg_right l₁ (mul_nonneg test.nonneg.1 ((near 0 (by omega)).nonneg am)), mul_le_mul_of_nonneg_right l₂ (mul_nonneg test.nonneg.2 slim.nonneg)]

theorem eventually_size : ∀ᶠ N in atTop, ∀ K, ∀ᶠ C : ℝ in atTop, ∀ {P : Type} [Divisors P] [EquationSet P] {X : Summit.Model P d} {H} {k h : Deg H} {Y : X.Over} {M : Y.Mod H} {U Z : GradedSubmodules M}
    {c t A B κ ω m}, Window X N K k h c → IsTest X t k A B κ → IsSlim M k κ ω → IsPair U Z h (ray h c N) m → (∀ a ∈ ray h c N, ex (Z.1 a) (U.1 a) ≤ m) →
    letI p := hilbert h c Z - hilbert h c U
    |t p| ≤ C * (A * m + B * ω) ∧ ∀ ε ∈ Set.Icc 0 K, ∀ ⦃s⦄, Dom (X.self.all.rich H) (ε • k) s → |t (shift s p) - t p| ≤ ε * C * (A * m + B * ω) := by
  filter_upwards [eventually_long d] with N long K
  obtain ⟨L, L0, long⟩ := ((eventually_ge_atTop 0).and (long K)).exists
  obtain ⟨S, S0, lagrange⟩ := exists_lagrange d (2 * K)
  filter_upwards [eventually_ge_atTop (2 * L), eventually_ge_atTop (S * (4 * L))] with C l₁ l₂ P _ _ X H k h Y M U Z c t A B κ ω m w test slim pair small
  have := slim.lengths; have m0 := pair.left.nonneg (w.am Y); have K0 := one_pos.trans_le w.one_le; have nef := w.ample.cv
  have pos := add_nonneg (mul_nonneg test.nonneg.1 m0) (mul_nonneg test.nonneg.2 slim.nonneg)
  have bound {g} (dom : Dom (X.self.all.rich H) ((2 * K + 2 * d) • k) g) : |t (shift g (hilbert h c Z - hilbert h c U))| ≤ 2 * L * (A * m + B * ω) := by
    have := long (R := 1) (U := fun _ => U) (Z := fun _ => U) (V := fun j => if j = 0 then U else Z) (δ := fun _ => m) (f := fun _ => .ofHom (𝟙 M)) w slim dom pair
      (fun j l => by
        obtain rfl : j = 0 := by omega
        rw [sub_zero]
        exact ⟨w, slim, ⟨le_rfl, pair.left, pair.left⟩, .of_hom _ ⟨le_rfl, pair.le⟩ ⟨(gc _).l_le le_rfl, (gc _).l_le pair.le⟩ fun a i =>
          ⟨(ex_mono le_rfl le_sup_left).trans (small a i), (sub_le_self _ (ex_nonneg ..)).trans ((Rk.real_self _).trans_le m0)⟩⟩) test
    simp only [sub_self, map_zero, sum_const_zero, sub_zero, one_ne_zero, ite_true, ite_false] at this
    rw [sum_range_one] at this; push_cast at this; linarith only [this, mul_nonneg L0 (mul_nonneg test.nonneg.2 slim.nonneg)]
  obtain ⟨E, e⟩ := exists_hilbert_eq h c Z; obtain ⟨F, f⟩ := exists_hilbert_eq h c U
  rw [e, f] at bound ⊢
  refine ⟨by grw [← l₁]; convert bound (.zero (convex_smul nef (by positivity))); ext; simp, fun ε i s dom => ?_⟩
  suffices ∀ x : ℚ, ε < x → x < 2 * K → |t (shift s (E.obj.chi - F.obj.chi)) - t (E.obj.chi - F.obj.chi)| ≤ x * C * (A * m + B * ω) by
    have C0 : 0 ≤ C := by linarith only [L0, l₁]
    refine ge_of_tendsto (x := nhdsWithin ε (.Ioi ε)) (((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const C).mul_const _)
      (Eventually.mono (Ioo_mem_nhdsGT (show ε < 2 * K by linarith only [i.2, K0])) fun y l => ?_)
    obtain ⟨x, p, q⟩ := exists_rat_btwn l.1
    grw [this x p (q.trans l.2), q]; rfl
  intro x p q
  have x0 := i.1.trans_lt p
  obtain ⟨u, le, eq⟩ := lagrange x ⟨x0.le, q.le⟩
  have am : IsAmple (X.self.all.rich H) ((x : ℝ)⁻¹ • ((x : ℝ) • k + s)) := .smul (by convert (w.ample.smul (sub_pos.2 p)).add dom.1 using 1; module) (inv_pos.2 x0)
  have far {g} (m : Dom (X.self.all.rich H) ((2 : ℝ) • k) g) {j} (l : j ∈ range d) := bound (g := -((x : ℝ) • k) + ((j + 1 : ℕ) : ℝ) • g) (dom_trans nef
    (Dom.refl (convex_smul nef x0.le)).neg ((m.smul (j + 1).cast_nonneg).congr (smul_smul ..) rfl) (by linarith only [q, Nat.cast_le (α := ℝ).2 (mem_range.1 l)]) rfl)
  replace eq {g} (a : IsAmple (Y.all.rich H) g) : shift (-((x : ℝ) • k) + (x : ℝ) • g) (E.obj.chi - F.obj.chi) =
      ∑ j ∈ range (d + 1), u j • shift (-((x : ℝ) • k) + (j : ℝ) • g) (E.obj.chi - F.obj.chi) := by
    ext b; simp only [Finset.sum_apply, Pi.smul_apply, shift_apply, Pi.sub_apply, ← add_assoc, eq E _ a, eq F _ a, smul_eq_mul, mul_sub, sum_sub_distrib]
  have main := congr(t $(eq am) - t $(eq w.ample))
  rw [smul_inv_smul₀ x0.ne', neg_add_cancel_left, neg_add_cancel, show shift (0 : Deg H) = .id by ext; simp, map_sum, map_sum, ← sum_sub_distrib, sum_range_succ'] at main
  simp only [map_smul, smul_eq_mul, ← mul_sub, Nat.cast_zero, zero_smul, sub_self, mul_zero, add_zero, LinearMap.id_apply] at main
  grw [main, weigh_le fun j l => (abs_sub ..).trans (add_le_add (far ((((Dom.refl (convex_smul nef x0.le)).add (dom.of_le w.ample.nef p.le)).smul (inv_pos.2 x0).le).congr
    (by rw [smul_add, inv_smul_smul₀ x0.ne', two_smul]) rfl) l) (far ((Dom.of_abs (x := 1) w.ample.nef (by simp)).congr rfl (one_smul ..)) l)), le, ← l₂]
  linarith only

end FormsAsCovers.Summit.Products.Rough.SmallEquations
