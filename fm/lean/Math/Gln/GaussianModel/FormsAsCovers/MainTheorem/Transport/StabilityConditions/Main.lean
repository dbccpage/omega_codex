import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.FineComplexes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.EvenSites
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.ConeSlicing
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.HilbertPolynomial

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Transport.Frame
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes GenericFibreTheory.Rational Finset Filter Topology Real ZeroObject
open FormsAsCovers.Summit.Model (dim reach)
open FormsAsCovers.Summit.Model.Over (Kernels)
open FormsAsCovers.Language.Thick (coh)
open Grand.Limit (Divisors)

section
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {A : Language.Rich 𝔸} {h k : G} {x c w : ℝ} {E F : 𝔸.Mod R}

theorem exists_light {𝒟 T} (d : ∀ δ ∈ 𝒟, IsDefect T δ) (b : Below A h c w F E) (n : IsNearlyRegularComplex A 𝒟 k (x / w) F) :
    ∃ w' ≤ 1, ∃ F', Below A h c w' F' E ∧ IsNearlyRegularComplex A 𝒟 k (x / w') F' ∧ w' • F'.obj.chi = w • F.obj.chi := by
  obtain ⟨j, l⟩ := pow_unbounded_of_one_lt w one_lt_two
  induction j generalizing w F with
  | zero => exact ⟨w, l.le, F, b, n, rfl⟩
  | succ j ih =>
    have t := IsExt.biprod F F; have := b.pos
    obtain ⟨w', l, F', u, v, e⟩ := ih (w := w / 2) (F := F ⊞ F) ⟨half_pos b.1, b.2, by grw [(isSize_size h).le_add t, ← b.3]; linarith,
      fun s p q e => by grw [(isSize_loss ..).le_add t, ← b.4 s p q e]; linarith⟩ (fun a m => by
        rw [show x / (w / 2) = x / w + x / w by field_simp; ring]
        refine ⟨tail_iff.1 fun J l => le_trans ?_ (add_le_add (tail_iff.2 (n m).1 J l) (tail_iff.2 (n m).1 J l)),
          fun δ i => ((d δ i).stray_sum (Ordinary.spaces 𝔸 R [] 0) F F a).trans (add_le_add ((n m).2 δ i) ((n m).2 δ i))⟩
        exact (sum_le_sum fun j _ => have := preservesBinaryBiproducts_of_preservesBiproducts (Ordinary.spaces 𝔸 R [] j ⋙ GrMod.eval 𝒜 _ a)
          ((len_congr ((Ordinary.spaces 𝔸 R [] j ⋙ GrMod.eval 𝒜 _ a).mapBiprod F F)).trans (len_biprod ..)).le).trans sum_add_distrib.le) (by rw [pow_succ] at l; linarith)
    exact ⟨w', l, F', u, v, e.trans (funext fun g => by simp only [Pi.smul_apply, smul_eq_mul, GenericFibreTheory.Test.additive_chi g t]; ring)⟩

end

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {h k : Deg H} {E N : Y.Cx H} {D : Set (P → ℝ)} {c C K : ℝ}

structure Within {Y' : X.Over} (h : Deg H) (c : ℝ) (F : Y'.Cx H) (E : Y.Cx H) : Prop where
  small : size h F ≤ c * size h E
  thin : ∀ θ ∈ Set.Ioc 0 1, thinAt h (θ / 2) F ≤ c * (thinAt h θ E + θ * size h E)
  along : ∀ θ ∈ Set.Ioc (0 : ℝ) 1, ∀ Z : Deg H, 0 ≤ Z.1 → Dom (Y.all.rich H) (θ • h) Z → along h Z F ≤ c * (along h Z E + θ * size h E)

theorem splits_of {I : Type} [Fintype I] {Y' : X.Over} (F : I → Y'.Cx H) (u : I → ℝ) (am : IsAmple (Y.all.rich H) k) (fine : ∀ i, IsFine D (K • h) (F i))
    (within : ∀ i, Within h C (F i) E) (le : (∑ i, |u i|) * C ≤ c) (chi : ∀ a, Dom (Y.all.rich H) k a → E.obj.chi a = ∑ i, u i * (F i).obj.chi a) [NeZero d] :
    Splits D h K c E := by
  have e := (Fintype.equivFin I).symm
  have bound (x : I → ℝ) {y} (p : 0 ≤ y) (l : ∀ i, x i ≤ C * y) : ∑ j, |u (e j)| * x (e j) ≤ c * y := by
    grw [e.sum_comp fun i => |u i| * x i, ← le, mul_assoc, sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (l i) (abs_nonneg _)
  have val g : (∑ i, u i • Grand.GradedComplexes.hilbert (F i)) g = ∑ i, u i * (F i).obj.chi g := by
    induction (univ : Finset I) using cons_induction with
    | empty => rfl
    | cons _ _ _ ih => rw [sum_cons, sum_cons, ← ih]; rfl
  have := size_nonneg h E
  refine ⟨_, fun _ => Y', fun j => F (e j), fun j => u (e j), fun _ => fine _, fun g => ?_, bound (fun i => size h (F i)) this fun i => (within i).1,
    fun θ l => bound (fun i => thinAt h (θ / 2) (F i)) (add_nonneg (thin_nonneg ..) (mul_nonneg l.1.le this)) fun i => (within i).2 θ l,
    fun θ l Z p q => bound (fun i => along h Z (F i)) (add_nonneg (loss_nonneg ..) (mul_nonneg l.1.le this)) fun i => (within i).3 θ l Z p q⟩
  rw [e.sum_comp fun i => u i * (F i).obj.chi g, ← val]
  exact DFunLike.congr_fun (polyFun_ext_range (p := Grand.GradedComplexes.hilbert E) am fun a i => (chi a i).trans (val a).symm) g

def coneLimitCostConstant (d : ℕ) (c : ℝ) : ℝ := (d + 1) * (2 + slope d * (d + 1)) * c

set_option maxHeartbeats 800000 in
theorem IsLimit.exists_fine {Q} (lim : IsLimit (Y.all.rich H) (defects Y H D) h (26 * K) c E Q) (big : X.IsBig H) (am : IsAmple (Y.all.rich H) h) (t : IsThick E)
    {T} (defect : ∀ δ ∈ defects Y H D, IsDefect T δ) (nonneg : ∀ Z ∈ D, 0 ≤ Z) (l : d + 1 ≤ K) :
    ∃ F : Y.flat.Cx H, IsFine D (K • h) F ∧ (∀ a, Dom (Y.all.rich H) (K • h) a → F.obj.chi a = Q a) ∧ Within h (coneLimitCostConstant d c) F E := by
  obtain ⟨_, _, x, k, lim⟩ := lim
  choose w light F below neat same using fun n => exists_light defect (k n).1 (k n).2
  simp only [← same] at lim; clear k same
  have K0 : 0 < K := d.cast_add_one_pos.trans_le l
  have c0 := (below 0).nonneg; have w0 n := (below n).pos; have := size_nonneg h E; have := slope_pos d
  obtain ⟨ε, ε0, lt, zero⟩ : ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ (∀ n : ℕ, x * (1 / (n + 1)) < ε n) ∧ Tendsto (fun q => ε q.1) tripleUltrafilter.1 (𝓝 0) :=
    ⟨fun n => (|x| + 1) * (1 / (n + 1)), fun _ => by positivity, fun _ => by beta_reduce; gcongr; linarith [le_abs_self x],
      (tendsto_of_le (c := |x| + 1) fun _ => (abs_of_pos (by positivity)).le).comp tendsto_stage⟩
  have bound {K a} (m : Dom (Y.all.rich H) (K • h) a) n : w n * len ((coh 0 (F n)).obj a) ≤ cost d K * (c * size h E) := by
    have := w0 n; have := cost_twist_constant_pos d K; grw [len_le_row, row_le am.nef m, mul_left_comm, (below n).size]
  have wide {a} (m : Dom (Y.all.rich H) (K • h) a) := m.of_le (y := 26 * K) am.nef (by linarith)
  choose M multiple _ even using fun n => exists_scaled (finite_rowsOf (F n)) (w0 n).le (light n)
  have m n : Scales (w n) (F n) (M n) := ⟨(w0 n).le, multiple n, fun _ => QuaternionForms.Rk_ne_top Module.Finite.fg_top _⟩
  have near n a (i : Dom (Y.all.rich H) (K • h) a) : w n * irreg (F n) a ≤ ε n ∧ NearEven (M n) a ⌈cost d K * (c * size h E) + 1⌉₊ (ε n) := by
    have p := div_pos (ε0 n) (w0 n); have := w0 n
    refine ⟨((le_div_iff₀' (w0 n)).1 (neat n (wide i)).1).trans (lt n).le, mul_div_cancel₀ (ε n) (w0 n).ne' ▸
      even n p.le (nearEven_of_lt ?_ ((length_gradedPoints_obj ..).trans_le (ENNReal.ofReal_le_natCast.2 (Nat.le_ceil _)))) ?_⟩
    · exact ((defect _ (.inl rfl)).ofReal ..).trans_lt ((ENNReal.ofReal_lt_ofReal_iff p).2 (((neat n (wide i)).2 _ (.inl rfl)).trans_lt (by gcongr; exact lt n)))
    · grw [(Nat.ceil_lt_add_one (len_nonneg _)).le, mul_add_one, bound i, light n, ← Nat.le_ceil]
  obtain ⟨L⟩ := Model.Over.nonempty_flat (M := fun q => M q.1) big (fun a => let ⟨K, i⟩ := (am.eventually a).exists
    ⟨_, fun q => (ENNReal.ofReal_toReal ((m _).3 a)).ge.trans (ENNReal.ofReal_le_natCast.2 ((((m _).dim_eq a).trans_le (bound i _)).trans (Nat.le_ceil _)))⟩)
    (areThick am t (fun _ => m _) (fun _ => below _) (fun _ => (ε0 _).le) zero fun q a i => near q.1 a (i.of_le am.nef l))
  obtain ⟨R⟩ := L.rounding (am.smul K0) fun 𝔸 _ a i => by
    have k n := (m n).gap_le fun p l => (neat n ((i p l).congr (smul_smul ..) rfl)).1
    refine squeeze_zero (fun _ => (k _).1) (fun q => (k _).2.trans ?_) (mul_zero (defectConstantCost d) ▸ zero.const_mul _)
    rw [mul_left_comm, mul_div_cancel₀ _ (w0 _).ne']; exact mul_le_mul_of_nonneg_left (lt _).le (by unfold defectConstantCost; positivity)
  have kernels θ (i : θ ∈ Set.Ioc (0 : ℝ) 1) n (j : n ∈ range (d + 1)) : Kernels L.mod (n • h) ((θ / 2) • h) (c * (thinAt h θ E + θ * size h E)) := by
    obtain ⟨δ, δ0, nef⟩ := id am
    have p := half_pos i.1
    refine kernels_flat L (fun _ => (ε0 _).le) zero (fun q => (near q.1 _ (dom_row (v := 0) am.nef j l (.zero (by simpa using am.nef))).1).2) big (mul_pos p δ0)
      (am.smul p).nef fun q => ((m _).kernels (below _) i.1.le i.2 (.refl (am.smul i.1).nef) j).1.anti ((m _).3 _) ?_
    rw [show θ • h - ((θ / 2) • h + (θ / 2 * δ) • (convex P).polar H) = (θ / 2) • (h - δ • (convex P).polar H) by module]
    exact (Y.all.rich H).nef.smul_mem p.le nef
  have total {f : ℕ → ℝ} {y} (l : ∀ n ∈ range (d + 1), f n ≤ y) : ∑ n ∈ range (d + 1), f n ≤ (d + 1) * y := by simpa using sum_le_card_nsmul _ _ _ l
  have small : size h R.cx ≤ (d + 1) * (c * size h E) := (size_eq_sum ..).trans_le <| total fun n j =>
    (R.row_eq (dom_row (v := 0) am.nef j l (.zero (by simpa using am.nef))).1).trans_le <| le_of_tendsto' (L.tendsto_dim _) fun q => by
      have := w0 q.1
      grw [(m _).dim_eq, len_le_row, ← (below q.1).size, size_eq_sum, ← single_le_sum (fun _ _ => Tests.Mods.row_nonneg) j]
  refine ⟨R.cx, ⟨R.regular fun _ => id, R.isThick am l fun η p => ?_, R.isOver (fun a i => isOver_flat L (fun _ => (ε0 _).le) zero fun q => (near q.1 a i).2) ?_⟩,
    fun a i => ?_, ?_, fun θ i => ?_, fun θ i Z pos dom => ?_⟩
  · have two : Tendsto (fun θ : ℝ => 2 * θ) (𝓝[>] 0) (𝓝[>] 0) := by simpa using TendstoNhdsWithinIoi.const_mul (two_pos (α := ℝ)) (tendsto_id (x := 𝓝[>] (0 : ℝ)))
    filter_upwards [two.eventually (Ioc_mem_nhdsGT one_pos), two.eventually ((((t.tendsto am.nef).add
      ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (size h E))).const_mul c).eventually_le_const (u := η) (by simpa))] with θ i le n j
    simpa only [mul_div_cancel_left₀ θ two_ne_zero] using (kernels _ i n j).mono le
  · intro Z mem a i b _ e
    obtain ⟨g, rfl⟩ := (Equiv.addLeft a).surjective b
    obtain rfl : Z = g.1 := add_left_cancel e
    have one := nonneg _ mem
    rw [← add_sub_cancel_left a g] at one
    refine (L.reach_mod (Y.flat.all.one one)).trans ?_
    rw [map_one, ← map_one Y.seq]
    refine tendsto_nhds_unique (L.tendsto_reach (s := 1) fun _ => Y.all.one one) (squeeze_zero (fun _ => Model.reach_nonneg) (fun q => ?_) zero)
    rw [(m _).reach_eq, add_sub_cancel_left, ← stray_support]
    exact ((le_div_iff₀' (w0 _)).1 ((neat _ (wide i)).2 _ (.inr ⟨g, mem, rfl⟩))).trans (lt _).le
  · rw [R.chi_eq i, eq_comm, ← sub_eq_zero]
    refine tendsto_nhds_unique (((tendsto_pi_nhds.1 lim a).comp tendsto_stage).sub (L.tendsto_dim a)) (squeeze_zero_norm (fun q => ?_) zero)
    have := w0 q.1
    change |w q.1 * (F q.1).obj.chi a - _| ≤ _
    grw [(m _).dim_eq, ← mul_sub, abs_mul, abs_of_pos this, abs_chi_le, (near _ a i).1]
  · grw [small, coneLimitCostConstant, ← sub_nonneg]; ring_nf; positivity
  · have := thin_nonneg (injective Y H) h (θ • h) E; have := i.1
    grw [R.thinAt_le am l (half_pos i.1).le (by linarith [i.2]) (by positivity) (kernels θ i), small, coneLimitCostConstant, ← sub_nonneg]; ring_nf; positivity
  have := loss_nonneg h Z (Y.all.of Z 1) E; have := i.1
  refine (loss_eq_sum ..).trans_le ((total (y := c * (along h Z E + θ * size h E)) fun n j => ?_).trans (by rw [coneLimitCostConstant, ← sub_nonneg]; ring_nf; positivity))
  obtain ⟨a, b⟩ := dom_row am.nef j l (dom.of_le am.nef i.2)
  rw [← add_sub_cancel_left (n • h) Z] at pos
  have e := L.reach_mod (Y.flat.all.one pos)
  rw [map_one, ← map_one Y.seq, reach, add_sub_cancel_left, ← gauge_eq, ← erank_eq] at e
  rw [R.lossAt_eq a b, e]
  exact le_of_tendsto' (((L.tendsto_dim _).add (L.tendsto_dim _)).sub ((L.tendsto_reach (s := 1) fun _ => Y.all.one pos).const_mul 2))
    fun q => ((m _).loss_le j Z 1).trans ((below _).loss _ i.1.le i.2 dom)

variable {z : Fin (d + 1) → ℂ} {σ : Stability (Y.Cx H)}

def tiny (d : ℕ) (C : ℝ) : ℝ := (12 * C * (d + 1))⁻¹

theorem tiny_spec (one : 1 ≤ C) : 0 < tiny d C ∧ C * tiny d C ≤ 1 / 12 ∧ (4 * d + 8) * tiny d C ≤ 1 := by
  have := d.cast_nonneg (α := ℝ)
  unfold tiny; refine ⟨by positivity, ?_, ?_⟩ <;> rw [mul_inv_le_iff₀ (by positivity)] <;> nlinarith

theorem seen_of_fine (n : IsFine D h N) (f : IsSharp (Y.all.rich H) h C z σ) (s : AreSmall Y D (tiny d C • h)) :
    Seen (Y.all.rich H) σ (defects Y H D) (tiny d C • h) ((2 * tiny d C) • h) N := by
  obtain ⟨p, -, l⟩ := tiny_spec (d := d) f.one_le
  have nef := (f.ample.smul p).nef
  exact .seen_of_isNearlyRegularComplex (s.isDefect nef) nef nef (n.isNearlyRegularComplex_of_isFine (k := ((4 * d + 7) * tiny d C) • h) s
    ((Dom.of_abs (y := 1 - (4 * d + 7) * tiny d C) f.ample.nef (by rw [abs_of_pos p]; linarith)).congr (by module) rfl)) (by convert zero_mem (Y.all.rich H).nef; module)

theorem IsSharp.kills (f : IsSharp (Y.all.rich H) h C z σ) (s : AreSmall Y D (tiny d C • h)) (n : IsFine D h N) {Z : Deg H} (m : Z.1 ∈ D) :
    Shear.sec (Y.all.cen Z 1) Z N = 0 := let ⟨p, l, _⟩ := tiny_spec (d := d) f.one_le
  (seen_of_fine n f s).sec f p l (s.dom m) ((f.narrow n.regular).mono (by linarith [pi_gt_three]) (by linarith [pi_gt_three])) (.inr ⟨Z, m, rfl⟩)

set_option maxHeartbeats 400000 in
theorem eventually_rounds (d : ℕ) [NeZero d] (K : ℝ) {z : Fin (d + 1) → ℂ} (one : 1 ≤ C) (sum : ∑ n, z n = 1)
    (all : ∀ (i : Case d) (h : i.G), IsAmple i.A h → ∃ σ : Stability (i.𝔸.Mod i.c.R), IsSharp i.A h C z σ) :
    ∀ᶠ c in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {h} {σ : Stability (Y.Cx H)}, X.IsBig H →
      IsSharp (Y.all.rich H) h C z σ → Rounds h K c σ := by
  obtain ⟨κ0, κ1, -⟩ := tiny_spec (d := d) one
  obtain ⟨k, long, le⟩ := (tendsto_natCast_atTop_atTop.eventually ((eventually_ge_atTop (d + 1 : ℝ)).and (eventually_ge_atTop K))).exists
  obtain ⟨m, m1, coarse⟩ := (tendsto_natCast_atTop_atTop.eventually ((eventually_ge_atTop (1 : ℝ)).and
    (eventually_ge_atTop (2 * (C * ((d + 5) * (26 * k + (26 * k + 1 + d)))))))).exists
  obtain ⟨U, -, first⟩ := exists_quot d (p := turned z 1 (-(π / 4))) (by simp [eval_turned sum]) 1
  choose u deg second using fun i => exists_quot d (p := .X ^ (26 * k + 1) * turned z m (angle i)) (by simpa [eval_turned sum] using cos_angle i) U
  let I := near d ×ˢ range (d + 1)
  filter_upwards [eventually_ge_atTop (cutCostErrorConstant d C), eventually_ge_atTop (tiny d C)⁻¹,
    eventually_ge_atTop ((∑ i ∈ I, |(u i.1).coeff i.2|) * coneLimitCostConstant d (2 * partCostConstant d m C * cost d (26 * k + 1 + d)))] with c c₁ c₂ c₃ P _ X Y H h σ big f
  have c0 := (inv_pos.2 κ0).trans_le c₂
  have small {D} (s : AreSmall Y D (c⁻¹ • h)) : AreSmall Y D (tiny d C • h) := fun Z m => (s Z m).imp_right (.imp fun _ => .imp_right (·.of_le f.ample.nef (inv_le_of_inv_le₀ κ0 c₂)))
  have nef := (f.ample.smul κ0).nef
  obtain ⟨σ', f'⟩ : ∃ σ' : Stability (Y.Cx H), IsSharp (Y.all.rich H) ((m : ℝ) • h) C z σ' := all ⟨Y.all.rich H, ⟨Y.Cᵐᵒᵖ⟩⟩ _ (f.ample.smul (one_pos.trans_le m1))
  have key {D} {A B E : Y.Cx H} (s : AreSmall Y D (tiny d C • h)) (t : IsExt A B E) (thick : IsThick E)
      (seen : ∀ W ∈ [A, B], Seen (Y.all.rich H) σ (defects Y H D) (tiny d C • h) ((2 * tiny d C) • h) W ∧ σ.Between (-(2 * π / 3)) (π / 6) W) : Splits D h K c E := by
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
  have seen {D N A} (s : AreSmall Y D (tiny d C • h)) (n : IsFine D h N) (a : IsPart σ N A) := (seen_of_fine n f s).made f (s.isDefect nef) κ0.le κ1 a.1
  refine ⟨f.isFrame (moves Y H) c₁, fun s n a b t e => key (small s) t e (by simpa using ⟨⟨seen (small s) n a, a.2⟩, seen (small s) n b, b.2⟩),
    fun {D N A Z} s n a zero e => key (small s) (.zero_id (isZero_zero _) A) e ?_, fun s n => f.kills (small s) n⟩
  replace s := small s
  obtain ⟨⟨x, p⟩, y, q⟩ := And.intro (seen (fun _ m => s _ (.inr m)) n a) (seen_of_sec (k := tiny d C • h) f κ0 κ1 (s.dom (.inl rfl)) a.2 zero)
  refine List.forall_mem_cons.2 ⟨⟨.seen_of_isNearlyRegularComplex (h := tiny d C • h + (4 * (d + 1) : ℝ) • tiny d C • h + (2 * tiny d C) • h) (s.isDefect nef) nef nef (.zero (s.isDefect nef))
    (by convert zero_mem (Y.all.rich H).nef; module), .zero (isZero_zero _), .zero (isZero_zero _)⟩, List.forall_mem_singleton.2 ⟨⟨max x y, fun ε pos L => ?_⟩, a.2⟩⟩
  rintro _ (rfl | ⟨g, e | m, rfl⟩) a i
  · exact (p ε pos L _ (.inl rfl) a i).trans (by gcongr; simp)
  · exact (q ε pos L _ (by rw [Subtype.ext e]; rfl) a i).trans (by gcongr; simp)
  · exact (p ε pos L _ (.inr ⟨g, m, rfl⟩) a i).trans (by gcongr; simp)

theorem exists_rounds (d : ℕ) [NeZero d] (K : ℝ) : ∀ᶠ c in atTop, 1 ≤ c ∧ ∀ ⦃P : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄ ⦃H : (convex P).Convex⦄ ⦃h : Deg H⦄, X.IsBig H →
    IsAmple (X.self.all.rich H) h → ∀ Y : X.Over, ∃ σ : Stability (Y.Cx H), Rounds h K c σ := by
  obtain ⟨C, z, one, sum, all⟩ := exists_sharp d
  filter_upwards [eventually_ge_atTop 1, eventually_rounds d K one sum all] with c l e
  exact ⟨l, fun _ _ _ H h big am Y => (all ⟨Y.all.rich H, ⟨Y.Cᵐᵒᵖ⟩⟩ h am).imp fun _ => e big⟩

end FormsAsCovers.Summit.Transport.Frame
