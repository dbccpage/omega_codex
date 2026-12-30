import Gln.GaussianModel.FormsAsCovers.SheafTests.PatchIndependence
import Mathlib.Analysis.PSeries

noncomputable section
namespace FormsAsCovers.Tests
open Filter Topology Space Sheaves Finset
variable {P Λ ι L : Type} [PseudoMetricSpace Λ] {k : ℕ} {Y : Space P}

theorem Objects.IsTest.tsum {T : Sheaves P} {Q} {c : ι → ℝ} {t : ι → T.Ob → ℝ} (h : ∀ l, T.IsTest Q (c l) (t l)) (s : Summable c) :
    (∀ M, Q M → Summable (t · M)) ∧ T.IsTest Q (∑' l, c l) fun M => ∑' l, t l M :=
  have m (M) (q : Q M) : Summable (t · M) := (s.mul_right (T.mass M)).of_norm_bounded fun l => (h l).le q
  ⟨m, fun _ _ _ e a b c => by simpa only [(h _).1 e a b c] using (m _ a).tsum_add (m _ c), tsum_nonneg fun l => (h l).2,
    fun {M} q => tsum_of_norm_bounded (f := (t · M)) (s.hasSum.mul_right _) fun l => (h l).le q⟩

structure Atlas.Net (A : Atlas Y k Λ ι L) where
  chart : ℕ → ι
  bump : ℕ → L → ℝ
  smooth (l) : bump l ∈ A.smooth
  mem (l x) : bump l x ∈ Set.Icc 0 1
  core (l) : (bump l).support ⊆ A.core (chart l)
  finite (i) : ∃ n, ∀ p, 0 < (A.patch i).e p → ∃ l < n, bump l (A.point i p) = 1

namespace Atlas.Net
variable {A : Atlas Y k Λ ι L} (N : A.Net) {f g : L → ℝ} {S : Set L} {B D H : P → ℝ} {c K : ℝ} {m d : ℕ} {i : ι}

def part (l : ℕ) : L → ℝ := N.bump l * ∏ j ∈ range l, (1 - N.bump j)

def term (T : Sheaves P) (f : L → ℝ) (B : P → ℝ) (χ : T.Ob → ℝ) (l : ℕ) : T.Ob → ℝ :=
  (A.patch (N.chart l)).test T (A.weight (N.chart l) (N.part l * f)) B χ

def test (T : Sheaves P) (f : L → ℝ) (B : P → ℝ) (χ : T.Ob → ℝ) (M : T.Ob) : ℝ := ∑' l, N.term T f B χ l M

def Decays (f : L → ℝ) (d : ℕ) (K : ℝ) : Prop := 0 < K ∧ ∀ (l : ℕ) x, (∀ j < l, N.bump j x ≠ 1) → |f x| ≤ K / (l + 1) ^ d

structure Rapid (S : Set L) (f : L → ℝ) : Prop where
  smooth : f ∈ A.smooth
  support : f.support ⊆ S
  decays (d : ℕ) : ∃ K, N.Decays f d K

def Bounded (H : P → ℝ) (m : ℕ) : Prop := ∀ l : ℕ, (A.patch (N.chart l)).Bounded ((l + 1 : ℝ) ^ m • H)

theorem part_smooth (l) (h : f ∈ A.smooth) : N.part l * f ∈ A.smooth :=
  mul_mem (mul_mem (N.smooth l) (prod_mem fun j _ => sub_mem (one_mem _) (N.smooth j))) h

theorem part_core (l f) : (N.part l * f).support ⊆ A.core (N.chart l) := fun _ z => N.core l (left_ne_zero_of_mul (left_ne_zero_of_mul z))

theorem prod_eq_zero {l j x} (h : j < l) (e : N.bump j x = 1) : (∏ j ∈ range l, (1 - N.bump j)) x = 0 := by
  rw [Finset.prod_apply]; exact Finset.prod_eq_zero (mem_range.2 h) (by simp [e])

theorem part_eq_zero {l j x} (h : j < l) (e : N.bump j x = 1) : N.part l x = 0 := by rw [part, Pi.mul_apply, N.prod_eq_zero h e, mul_zero]

theorem sum_part (n) : ∑ l ∈ range n, N.part l = 1 - ∏ j ∈ range n, (1 - N.bump j) := by
  induction n with
  | zero => simp
  | succ n i => rw [sum_range_succ, prod_range_succ, i, part]; ring

theorem abs_part (l x) : |N.part l x| ≤ 1 := by
  rw [part, Pi.mul_apply, Finset.prod_apply, abs_mul, abs_prod]
  refine (mul_le_of_le_one_left (by positivity) ?_).trans (prod_le_one₀ (by simp) fun j _ => ?_)
  · have := N.mem l x; grind
  · have := N.mem j x; simp only [Pi.sub_apply, Pi.one_apply]; grind

theorem isFar (b : A.Admits S B c) (s : f ∈ A.smooth) (z : f.support ⊆ S) : ∀ᶠ T in Y.rich, ∀ l a χ, T.IsTest (T.LiesOn B) a χ →
    (A.patch (N.chart l)).IsFar T (A.weight (N.chart l) (N.part l * f)) B χ (N.term T f B χ l) :=
  eventually_countable_forall.2 fun l => (Patch.isFar _ (b.patch (N.part_smooth l s) (N.part_core l f) fun _ h => z (right_ne_zero_of_mul h))).mono
    fun _ h a χ t => h a χ (t.mono fun _ m => m.mono (by simp))

theorem vanishes (b : A.Admits S B c) (s : f ∈ A.smooth) (z : f.support ⊆ S) (d : D ∈ Y.Div) (hK : 0 ≤ K)
    (le : ∀ i p, 0 < D p → 0 < (A.patch i).e p → A.point i p ∈ A.core i → f (A.point i p) ≠ 0 → D p ≤ K * (A.patch i).main p) :
    ∀ᶠ T in Y.rich, ∀ a χ, T.IsTest (T.LiesOn B) a χ → ∀ M, T.LiesOn B M → T.LiesOn D M → N.test T f B χ M = 0 := by
  filter_upwards [N.isFar b s z, eventually_countable_forall.2 fun l => (A.patch (N.chart l)).vanishes (w := A.weight (N.chart l) (N.part l * f)) b.div d hK
    fun p q e z => by rw [weight_eq (N.part_smooth l s) e] at z; exact le _ p q e (N.part_core l f z) (right_ne_zero_of_mul z)] with T far zero a χ t M x y
  simp [test, fun l => zero l a χ _ (t.mono fun _ m => m.mono (by simp)) (far l a χ t) M x y]

theorem exists_sum (i) : ∃ n, ∀ p, 0 < (A.patch i).e p → ∑ l ∈ range n, N.part l (A.point i p) = 1 ∧ ∀ l ∉ range n, N.part l (A.point i p) = 0 :=
  (N.finite i).imp fun n h p q => by
    obtain ⟨j, l, e⟩ := h p q
    exact ⟨by rw [← Finset.sum_apply, sum_part, Pi.sub_apply, N.prod_eq_zero l e]; simp, fun _ m => N.part_eq_zero (l.trans_le (by simpa using m)) e⟩

theorem hasSum_form (s : f ∈ A.smooth) (d : B ∈ Y.Div) (i r r') : ∀ᶠ T in Y.rich, ∀ a χ, T.IsTest (T.LiesOn B) a χ → ∀ M, T.LiesOn B M →
    HasSum (fun l => T.op ((A.patch i).form (A.weight i (N.part l * f)) r r') χ M) (T.op ((A.patch i).form (A.weight i f) r r') χ M) := by
  obtain ⟨n, h⟩ := N.exists_sum i
  let F : Weight Λ →+ Y.Chow B := .mk' (fun w => Y.toChow B ((A.patch i).form w r r')) fun w w' =>
    by rw [← map_add, toChow_eq]; simpa using (A.patch i).form_linear (w := w) (w' := w') 1 1
  have e := map_sum F (fun l => A.weight i (N.part l * f)) (range n)
  simp only [show ∀ w, F w = Y.toChow B ((A.patch i).form w r r') from fun _ => rfl] at e
  rw [(A.patch i).form_eq (w' := A.weight i f) fun p q => by simp [weight_eq s q, weight_eq (N.part_smooth _ s) q, ← sum_mul, (h p q).1],
    ← map_sum, toChow_eq] at e
  filter_upwards [eventually_null e d] with T z a χ t M m
  have := z t m
  simp only [map_sub, map_sum, LinearMap.sub_apply, LinearMap.sum_apply, Pi.sub_apply, Finset.sum_apply, sub_eq_zero] at this
  refine this ▸ hasSum_sum_of_ne_finset_zero fun l o => ?_
  rw [(A.patch i).form_eq (w' := 0) fun p q => by simp [weight_eq (N.part_smooth _ s) q, (h p q).2 l o]]
  simp [Patch.form, show ∀ u, weigh (A.patch i).label 0 u = 0 from fun u => funext fun _ => zero_mul _, op_X, Sheaves.log, shift_zero]

theorem cycle (b : A.Admits S B c) (s : f ∈ A.smooth) (z : f.support ⊆ S) (al : A.Alone i f) :
    ∀ᶠ T in Y.rich, ∀ r r' a χ, T.IsTest (T.LiesOn B) a χ → ∀ M, T.LiesOn B M → T.LiesOn ((A.patch i).piece r r') M →
      N.test T f B χ M = T.op ((A.patch i).form (A.weight i f) r r') χ M := by
  refine eventually_all.2 fun r => eventually_all.2 fun r' => ?_
  filter_upwards [N.isFar b s z, N.hasSum_form s b.div i r r', eventually_countable_forall.2 fun l =>
    Atlas.cycle (j := i) (N.part_smooth l s) (N.part_core l f) (fun j p x y z => al j p x y (right_ne_zero_of_mul z)) b.div r r'] with T far sum cyc a χ t M x y
  exact (tsum_congr fun l => cyc l a χ _ t (far l a χ t) M x y).trans (sum a χ t M x).tsum_eq

theorem isFar_test (b : A.Admits S B c) (s : f ∈ A.smooth) (z : f.support ⊆ S) (core : f.support ⊆ A.core i) :
    ∀ᶠ T in Y.rich, ∀ a χ, T.IsTest (T.LiesOn B) a χ → (A.patch i).IsFar T (A.weight i f) B χ (N.test T f B χ) := by
  obtain ⟨⟨n, h⟩, m, hm⟩ := And.intro (N.exists_sum i) (exists_nat_ge c)
  filter_upwards [N.isFar b s z, N.cycle b s z (alone_of_core core), N.vanishes b s z ((A.patch i).part_div b.div m none) b.pos.le fun j p _ q x y => by
      have := b.le j p q x (z y); have := (A.le q (core y)).1; dsimp [Patch.part]; nlinarith [b.pos],
    eventually_countable_forall.2 fun l : {l // l ∉ range n} => (A.patch (N.chart l)).vanishes (w := A.weight (N.chart l) (N.part l * f)) b.div b.div le_rfl
      fun p _ q z => by
        rw [weight_eq (N.part_smooth l s) q] at z
        obtain ⟨x, y⟩ := A.le q (core (right_ne_zero_of_mul z))
        exact (left_ne_zero_of_mul z (y ▸ (h p (q.trans_le x)).2 l l.2)).elim] with T far cyc main zero a χ t
  have e {M} (x : T.LiesOn B M) : N.test T f B χ M = ∑ l ∈ range n, N.term T f B χ l M :=
    tsum_eq_sum fun l o => zero ⟨l, o⟩ a χ _ (t.mono fun _ m => m.mono (by simp)) (far l a χ t) M x x
  exact ⟨fun _ _ _ ext x y z => by simp only [e x, e y, e z, (far _ a χ t).1 ext x y z, sum_add_distrib], fun x y => cyc _ _ a χ t _ x y, m,
    fun M x => main a χ t M (x.mono fun p _ => sub_le_self _ (mul_nonneg m.cast_nonneg ((A.patch i).isLabel.nonneg p))) x⟩

theorem exists_bound (h : N.Bounded H m) (C : ℕ) : ∃ (d : ℕ) (E : ℝ), ∀ {S B c f K}, A.Admits S B c → Y.ConvexOn {p | 0 < B p} (-B) →
    f ∈ A.smooth → f.support ⊆ S → N.Decays f d K → ∀ᶠ T in Y.rich, T.C = C → ∀ (R a : ℝ) χ, 1 ≤ R → R • T.H - H ∈ T.Nef → T.IsTest (T.LiesOn B) a χ →
      (∀ M, T.LiesOn B M → Summable (N.term T f B χ · M)) ∧ T.IsTest (T.LiesOn B) (E * R ^ d * K * a) (N.test T f B χ) := by
  obtain ⟨n, price⟩ := price_exists_degreeNormBound_eq_pow C
  have sum : Summable fun l : ℕ => ((l + 1 : ℝ) ^ 2)⁻¹ := by simpa using (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
  refine ⟨(m + 1) * (n * k) + 2, (∑' l : ℕ, ((l + 1 : ℝ) ^ 2)⁻¹) * (k * 2 ^ (n * k)), fun {S B c f K} b cv s z ⟨pos, dec⟩ => ?_⟩
  filter_upwards [N.isFar b s z, eventually_countable_forall.2 fun l : ℕ => (A.patch (N.chart l)).isTest (h l) b.div b.nonneg cv
    (s := K / (l + 1) ^ ((m + 1) * (n * k) + 2))
    (w := (K / (l + 1) ^ ((m + 1) * (n * k) + 2)) • ((K / (l + 1) ^ ((m + 1) * (n * k) + 2))⁻¹ • A.weight (N.chart l) (N.part l * f)).clip) (by positivity)
    fun x => by grw [Weight.smul_apply, abs_mul, Weight.abs_clip_apply_le_one, mul_one, abs_of_pos (by positivity)]] with T far le eq R a χ o nef t
  rw [mul_assoc, mul_assoc, mul_assoc, ← tsum_mul_right]
  refine Objects.IsTest.tsum (fun l => (le l ((l + 1) ^ m * R) a χ _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp)) o)
    (by rw [mul_smul, ← smul_sub]; exact T.Nef.smul_mem (by positivity) nef) (t.mono fun _ m => m.mono (by simp))
    ((far l a χ t).congr fun p q => (Weight.mul_clip_inv_smul_of_abs_le (by positivity) ?_).symm)).of_le ?_) (sum.mul_right _)
  · rw [weight_eq (N.part_smooth l s) q, Pi.mul_apply]
    by_cases z : N.part l (A.point (N.chart l) p) = 0
    · rw [z, zero_mul, abs_zero]; positivity
    · grw [abs_mul, N.abs_part, one_mul, dec l _ fun j h e => z (N.part_eq_zero h e)]
  · have := t.2
    grw [price T eq, ← pow_le_pow_right₀ o (show n * k ≤ (m + 1) * (n * k) + 2 by nlinarith [(m * (n * k)).zero_le]),
      pow_le_pow_right₀ (a := (l + 1 : ℝ)) (by simp) m.le_succ]
    apply le_of_eq
    rw [pow_add (l + 1 : ℝ) (_ * _) 2]
    simp only [mul_pow, ← pow_mul, Nat.succ_eq_add_one, mul_assoc]
    field_simp

theorem Bounded.convex {N : A.Net} (h : N.Bounded H m) : H ∈ Y.Convex := by
  simpa using ((h 0).left ⟨0, two_pos.trans_le (A.patch (N.chart 0)).two_le⟩).convex

theorem isTest (h : N.Bounded H m) (b : A.Admits S B c) (cv : Y.ConvexOn {p | 0 < B p} (-B)) (r : N.Rapid S f) :
    ∀ᶠ T in Y.rich, ∃ E, ∀ a χ, T.IsTest (T.LiesOn B) a χ →
      (∀ M, T.LiesOn B M → Summable (N.term T f B χ · M)) ∧ T.IsTest (T.LiesOn B) (E * a) (N.test T f B χ) := by
  choose d E le using N.exists_bound h
  choose K dec using r.decays
  filter_upwards [eventually_countable_forall.2 fun C => le C b cv r.1 r.2 (dec _), eventually_absorbs h.convex] with T le ⟨R, o, nef⟩
  exact ⟨_, fun a χ => le _ rfl R a χ o nef⟩

theorem linear (h : N.Bounded H m) (b : A.Admits S B c) (cv : Y.ConvexOn {p | 0 < B p} (-B)) (x : N.Rapid S f) (y : N.Rapid S g) (r s : ℝ) :
    ∀ᶠ T in Y.rich, ∀ a χ, T.IsTest (T.LiesOn B) a χ → ∀ M, T.LiesOn B M → N.test T (r • f + s • g) B χ M = r * N.test T f B χ M + s * N.test T g B χ M := by
  have sm : r • f + s • g ∈ A.smooth := add_mem (A.smooth.smul_mem x.1 r) (A.smooth.smul_mem y.1 s)
  filter_upwards [N.isTest h b cv x, N.isTest h b cv y, N.isFar b x.1 x.2, N.isFar b y.1 y.2,
    N.isFar b sm (Function.support_subset_iff'.2 fun p n => by simp [Function.support_subset_iff'.1 x.2 p n, Function.support_subset_iff'.1 y.2 p n]),
    eventually_countable_forall.2 fun l => (A.patch (N.chart l)).unique b.div, eventually_countable_forall.2 fun l =>
      (A.patch (N.chart l)).linear b.div (A.weight (N.chart l) (N.part l * f)) (A.weight (N.chart l) (N.part l * g)) r s]
    with T ⟨_, u⟩ ⟨_, v⟩ f₁ f₂ f₃ uniq lin a χ t M on
  refine (tsum_congr fun l => ?_).trans ((((u a χ t).1 M on).hasSum.mul_left r).add (((v a χ t).1 M on).hasSum.mul_left s)).tsum_eq
  exact uniq l _ χ _ _ (f₃ l a χ t) ((lin l a χ _ _ (t.mono fun _ m => m.mono (by simp)) (f₁ l a χ t) (f₂ l a χ t)).congr fun p q => by
    simp [weight_eq (N.part_smooth l sm) q, weight_eq (N.part_smooth l x.1) q, weight_eq (N.part_smooth l y.1) q]; ring) M on

theorem linear_chi (h : N.Bounded H m) (b : A.Admits S B c) (cv : Y.ConvexOn {p | 0 < B p} (-B)) (x : N.Rapid S f) :
    ∀ᶠ T in Y.rich, ∀ a a' χ χ' (r s : ℝ), T.IsTest (T.LiesOn B) a χ → T.IsTest (T.LiesOn B) a' χ' → ∀ M, T.LiesOn B M →
      N.test T f B (r • χ + s • χ') M = r * N.test T f B χ M + s * N.test T f B χ' M := by
  filter_upwards [N.isTest h b cv x, N.isFar b x.1 x.2, eventually_countable_forall.2 fun l => (A.patch (N.chart l)).unique b.div]
    with T ⟨_, u⟩ far uniq a a' χ χ' r s t t' M on
  refine (tsum_congr fun l => ?_).trans ((((u a χ t).1 M on).hasSum.mul_left r).add (((u a' χ' t').1 M on).hasSum.mul_left s)).tsum_eq
  exact uniq l _ _ _ _ (far l _ _ ((t.smul r).add (t'.smul s))) ((far l a χ t).linear (far l a' χ' t') r s) M on

theorem test_mono (b : A.Admits S B c) (b' : A.Admits S D K) (s : f ∈ A.smooth) (z : f.support ⊆ S) (m : ℕ) (le : ∀ p, 0 < D p → D p ≤ m * B p) :
    ∀ᶠ T in Y.rich, ∀ a χ, T.IsTest (T.LiesOn B) a χ → ∀ M, T.LiesOn D M → N.test T f D χ M = N.test T f B χ M := by
  filter_upwards [N.isFar b s z, N.isFar b' s z, eventually_countable_forall.2 fun l => (A.patch (N.chart l)).unique b'.div] with T far far' uniq a χ t M on
  exact tsum_congr fun l => uniq l _ χ _ _ (far' l a χ (t.mono fun _ x => x.of_le m le)) ((far l a χ t).mono m le) M on

end Atlas.Net
end FormsAsCovers.Tests
