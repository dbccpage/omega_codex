import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.ValuationLowerBounds
import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.ApproximateInjectivity

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations Maass RankTwoForms MeasureTheory MulOpposite Filter Topology Set SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep Small deep_zero_iff)
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {A : Leaf.Annulus} {W : Walls m} {D : Divisor (m + 1)} {I : Type}
  {Z : AnnulusStageData L A} {l : Filter I} {S T : I → L.Fun} {a b : I → G × Pt (m + 1) → Bop K} {N : ℕ} {x : I → Bop K}

theorem mild_low (d : D ∈ poles W) (B) : Mild A W (low · D - B) :=
  ⟨fun y => (y.slow_low d).map (continuous_sub_right B), fun γ _ o => by rw [low_smul o]⟩

theorem mild_const (c : ℝ) : Mild A W fun _ => c := ⟨fun _ => .const c, by simp⟩

theorem View.Null.sum {V : View Z l} {α : Type*} {s : Finset α} {f : α → I → G × Pt (m + 1) → L.Fun} (h : ∀ j ∈ s, V.Null W (f j)) : V.Null W (∑ j ∈ s, f j) :=
  s.sum_induction f _ (fun _ _ => .add) (fun q => .of_forall fun _ _ _ => .of_le .zero q.pos.le) h

theorem View.Null.sub {V : View Z l} {f g : I → G × Pt (m + 1) → L.Fun} (h : V.Null W f) (k : V.Null W g) : V.Null W (f - g) :=
  sub_eq_add_neg f g ▸ h.add fun q => (k q).mono fun _ k x i => by simpa using (k x i).smul Deep.one.neg

variable (A) in
def Bdd (l : Filter I) (N : ℕ) (S : I → L.Fun) : Prop := ∀ q : Request A (coords m), ∀ᶠ i in l, Good q ((N : ℝ) • border m) N (S i)

theorem border_smul_mem [Fence W] (t : ℝ) : t • border m ∈ poles W := Submodule.smul_mem _ _ border_mem

theorem Bdd.sec (h : Bdd A l N S) : Sec A (coords m) l S := ⟨_, border_smul_mem _, smul_nonneg N.cast_nonneg border_nonneg, _, h⟩

theorem Bdd.times (h : Bdd A l N S) (d : ∀ᶠ i in l, Deep 0 (x i)) : Bdd A l N (times S x) := fun q => by
  filter_upwards [h q, d] with _ h d using Good.stable.smul h (deep_zero_iff.1 d)

theorem Sec.bdd : Sec A (coords m) l S → ∀ᶠ N in atTop, Bdd A l N S
  | ⟨_, d, _, B, h⟩ => (tendsto_natCast_atTop_atTop.eventually ((eventually_le_border d).and (eventually_ge_atTop B))).mono fun _ l q =>
    (h q).mono fun _ h => h.widen d (border_smul_mem _) l.1 l.2

variable [m.AtLeastTwo]

variable (L) in
theorem exists_repeat [Fence W] (d : D ∈ poles W) (n : 0 ≤ D.deg) (B) (q : Request A W) : ∃ (r : Request A W) (k : ℕ), ∀ S : ℕ → L.Fun, (∀ j < k, Good r D B (S j)) →
    ∃ j < k, ∃ (x : Bop K) (u : ℕ → Bop K), Shrinks x q.err ∧ (∀ i, Deep 0 (u i)) ∧
      (op x • S j - ∑ i ∈ .range j, op (u i) • S i).IsBoundedByPow univ q.set fun _ => pw q.depth := open ValuedField in by
  obtain ⟨μ, p, i⟩ := q.inner
  obtain ⟨ν, o, l⟩ := exists_margin p
  obtain ⟨n, Y, θ, y, t, h⟩ := L.montel (gauss m) Nat.AtLeastTwo.prop o (hasPoles d) n ((inner_shrink ν ν).2 (inner_mono i l)) (q.depth + B)
  obtain ⟨T, cT, iT, sub⟩ := Stage.exists_room L.countable
  obtain ⟨f, -, h⟩ := h (L.sites ∪ T) (L.countable.union cT) subset_union_left (iT.mono (by grind))
  obtain ⟨k, big⟩ := exists_nat_gt (θ * n / q.err)
  let r : Request A W := .add ⟨Y, ⟨ν, o, by simpa using y⟩, θ, 1, one_pos⟩ (-B)
  replace h S (g : Good r D B S) := h _ (g.scale (.power B)).1 (by simpa [coarseBound_zero_eq_gauss_bound] using (g.scale (.power B)).2)
  let col : L.Fun →+ K.Map Unit (Fin n) := .mk' (fun φ => Bop.toMap (.of fun i _ => (Bop.power K B).1 * f i φ)) fun _ _ => by
    rw [← Bop.toMap_add]; simp only [map_add, mul_add]; rfl
  have mul (x : Bop K) (φ) : col (op x • φ) = (col φ).comp (Bop.val x) := by ext; simp [col, Bop.toMap_apply]
  refine ⟨r, k, fun S g => by_contra fun bad => ?_⟩
  suffices ∀ j ≤ k, ∃ (κ : Type) (_ : Finite κ) (b : K.Map κ (Fin n)), b.act (ball 0) ∈ Icc (ball θ) (ball 0) ∧ j * q.err ≤ len (b.act (ball 0)) (ball θ) ∧
      ∀ v : K.Map Unit κ, v.act (ball 0) ≤ ball 0 → ∃ u : ℕ → Bop K, (∀ i, Deep 0 (u i)) ∧ (b.comp v - col (∑ i ∈ .range j, op (u i) • S i)).act (ball 0) ≤ ball θ by
    obtain ⟨_, _, b, x, y, _⟩ := this k le_rfl
    exact ((div_lt_iff₀ q.pos).1 big).not_ge (y.trans ((len_mono_left x.2 _).trans (by simp [len_ball_ball t])))
  intro j l; induction j with
  | zero => exact ⟨_, inferInstance, scalarMap θ, by simpa using ball_le_ball t, by simp, fun v l => ⟨0, fun _ => .zero, by simpa using (twist θ).mono l⟩⟩
  | succ j ih =>
    obtain ⟨κ, _, b, ⟨lo, hi⟩, long, lift⟩ := ih (by omega)
    have int : (col (S j)).act (ball 0) ≤ ball 0 := Bop.act_toMap_le fun i _ => ((h _ (g j l)).1 i).of_eq (by simp [(commute_power B _).eq])
    obtain near | far := le_total (len ((col (S j)).act (ball 0)) (b.act (ball 0))) q.err
    · obtain ⟨x, sx, le⟩ := exists_shrinks (col (S j)) (M := b.act (ball 0)) (by within)
      obtain ⟨v, p, e⟩ := SteinbergRankThree.exists_comp_of_act_le (a := col (op x • S j)) (b := b) (by rwa [mul, act_comp])
      obtain ⟨u, du, z⟩ := lift v p
      rw [e, ← map_sub] at z
      refine (bad ⟨j, l, x, u, sx.mono near, du, le_of_power_smul_le ((h _ (Good.stable.sub (Good.stable.smul (g j l) sx.norm_le) (Finset.sum_induction _ _
        (fun _ _ => Good.stable.add) Good.stable.zero fun i m => Good.stable.smul (g i (by grind)) (deep_zero_iff.1 (du i))))).2 fun i => Bop.deep_iff.2 ?_)⟩).elim
      generalize op x • S j - _ = φ at z ⊢
      convert map_le_ball (.pull fun _ : Unit => i) z; rw [← act_ofMat, ← act_comp, Bop.lattice]; congr 1; ext; simp [col, Bop.toMap_apply, (commute_power B _).eq]
    refine ⟨Unit ⊕ κ, inferInstance, (col (S j)).comp (.ofMat .fst) + b.comp (.ofMat .snd), ?_, ?_, fun v p => ?_⟩
    · rw [act_join]; exact ⟨le_sup_of_le_right lo, sup_le int hi⟩
    · rw [act_join, len_sup_eq _ _ _ (within_ball (sup_le int hi) θ), sup_of_le_left lo]; push_cast; linarith
    obtain ⟨u, du, z⟩ := lift (.comp (.ofMat .snd) v) (by simpa using map_le_ball _ p)
    have w : ((Lin.Map.ofMat .fst).comp v).act (ball 0) ≤ ball 0 := by simpa using map_le_ball _ p
    refine ⟨fun i => if i < j then u i else .mk _ ⟨0, w⟩, fun i => by dsimp only; split; exacts [du i, Bop.deep_iff.2 w], ?_⟩
    rw [Finset.sum_range_succ, Finset.sum_congr rfl (g := fun i => op (u i) • S i) (by simp +contextual), map_add, mul]
    convert z using 2; ext; simp; abel

namespace AnnulusStageData
variable (Z)

def test (k N θ e) : Z.Test k N θ e := (Z.nonempty_test k N θ e).some

def Basic (l : Filter I) (a : I → G × Pt (m + 1) → Bop K) : Prop := ∃ (B : ℝ) (n : I → ℕ), Tendsto n l atTop ∧ (∀ᶠ i in l, a i ∈ Z.Frac B (n i)) ∧
  ∀ k N θ e, ∀ᶠ i in l, ∃ X ∈ (Z.test k N θ e).lists, Z.Passes X (Z.test k N θ e).δ (a i) (Z.modulus (a i) B (n i))

end AnnulusStageData

namespace View
variable (V : View Z l)

def InjOn (a : I → G × Pt (m + 1) → Bop K) (X : Set (Pt (m + 1))) (μ : ℝ) : Prop := ∀ {N θ : ℕ} {S T : I → L.Fun}, Bdd A l N S → Sec A (coords m) l T →
  V.Carries (coords m) a S T → (∀ᶠ i in l, (T i).IsBoundedByPow univ X fun _ => pw θ) → ∀ Y, A.Inner μ (coords m) Y → ∀ ε > 0,
    ∀ᶠ i in l, ∃ x : Bop K, Shrinks x ε ∧ (op x • S i).IsBoundedByPow univ Y (denominatorBound ((N + 1 : ℝ) • border m) (-θ))

def Inj (a : I → G × Pt (m + 1) → Bop K) : Prop := ∀ ν > 0, ∀ μ > ν, ∃ X ⊆ A.zone ν (coords m) 1, Leaf.Bounded X ∧ V.InjOn a X μ

variable {V} [Grows l]

theorem Acts.injOn {V₀ : View Z l} (h : V₀.Acts (coords m) a)
    (pass : ∀ k N θ e, ∀ᶠ i in l, ∃ X ∈ (Z.test k N θ e).lists, Z.Passes X (Z.test k N θ e).δ (a i) (V₀.U i, V₀.r i)) (k) :
    V.InjOn a (Z.core k) (2 * gap k + margin k) := fun {N θ S T} s t c small Y y ε pos => by
  have tame := h.1
  obtain ⟨x, T', thin, t', c'⟩ := h.out s.sec
  obtain ⟨D, d, nn, C, good⟩ := t'.add (t.times (x := -x) (thin.deep.mono fun _ => .neg))
  obtain ⟨e, lt⟩ := exists_nat_one_div_lt (show 0 < ε / 4 by positivity)
  let τ := Z.test k (N + 1) (θ + N) e
  have core := Z.interior_core k
  have int : Interior A (coords m) Y := ⟨_, by linarith [margin_pos k, gap_pos k], y⟩
  obtain ⟨r, bound⟩ := exists_bound L Z.isOpen Z.nonempty Z.subset d (deg_nonneg nn) C (mild_const θ) (core.ask 0 (ε / 4))
  obtain ⟨M, deep⟩ := tame.deep core
  obtain ⟨r', ext⟩ := extend L (border_smul_mem N) (deg_nonneg (smul_nonneg N.cast_nonneg border_nonneg)) N ((core.union int).ask (θ + |M|) (ε / 4)) (margin_pos k) one_pos
  filter_upwards [good r, c' r.half, c.times thin.deep r.half, c' (core.ask θ _ τ.pos), thin (ε / 4) (by positivity), s r', small, deep, pass k (N + 1) (θ + N) e]
    with i good c₁ c₂ c₃ sx s small deep ⟨X, mem, pass⟩
  obtain ⟨x₁, s₁, same⟩ := bound _ good (V₀.U i ∩ V.U i, min (V₀.r i) (V.r i)) (inter_mem (V₀.mem i) (V.mem i)) (lt_min (V₀.pos i) (V.pos i)) fun z j => by
    change Weak _ _ _ _ _
    exact (((((c₁ z j).smul Deep.one.neg).onto (smul_set_mono (inter_subset_left (t := V.U i))) (Y' := blob z.2 (min (V₀.r i) (V.r i))) (by simp +contextual [blob])).mono le_rfl
      (r' := pw r.depth) (by simp)).add ((c₂ z j).onto (smul_set_mono inter_subset_right) (by simp +contextual [blob]))).cast (by simp [times, sub_eq_add_neg]; abel)
  obtain ⟨r, inner, out⟩ := τ.out mem pass (tame.off i) Y y
  obtain ⟨x₂, S', s₂, g, near⟩ := ext _ (Good.stable.smul s (sx.mul s₁).norm_le) (r.add (-N)) inner
  obtain ⟨x₃, s₃, le⟩ := out (op (Bop.power K N).1 • S') (by simpa [add_smul] using g.scale (.power N)) fun z j => by
    have u := ((c₃ z j).onto le_rfl (inter_subset_left (t := Z.core k))).smul (deep_zero_iff.2 (s₁.mul s₂).norm_le)
    have v := ((Stable.le ..).smul (same.add ((Stable.le ..).smul small (sx.mul s₁).norm_le)) s₂.norm_le).add (((near.onto subset_union_left).left (tame.off i z)).weaken
      fun _ _ => by grw [deep_iff_nnnorm_le_power.1 (deep z j)]; simp [← pw_add]; linarith [neg_abs_le M])
    exact (((u.mono le_rfl (r' := pw θ) (by simp)).add (.of_le (v.onto inter_subset_right) le_rfl)).smul (.power N)).cast (by simp [times, mul_smul, smul_sub]; abel)
      (b := by simp [← pw_add, add_comm])
  refine ⟨_, (((sx.mul s₁).mul s₂).mul s₃).mono (by dsimp only [Interior.ask]; linarith), ?_⟩
  refine Eq.subst (motive := fun S : L.Fun => S.IsBoundedByPow _ _ _) ?_ <| ((le.smul (Bop.power K N)⁻¹.1).weaken (w := denominatorBound ((N + 1 : ℝ) • border m) (-θ)) fun _ _ => by grw [deep_iff_nnnorm_le_power.1 (.power_inv _)]; simp [denominatorBound, ← mul_assoc, ← pw_add]).sub
    ((((Stable.le ..).smul near s₃.norm_le).onto subset_union_right).weaken fun z j => by
      have := low_anti (W := coords m) (int.log_ne j) (zero_mem _) (border_smul_mem (N + 1)) (smul_nonneg (by positivity) border_nonneg)
      rw [int.divisorWeight_eq_powNeg_of_interior (border_smul_mem _) j]; grw [← negPower_anti (sub_le_sub_right this _)]; simp)
  simp [smul_sub, smul_smul, ← op_mul, (commute_power N x₃).eq]

theorem _root_.SteinbergForms.Filling.Stokes.AnnulusStageData.Basic.injOn (h : Z.Basic l a) (tame : Z.Tame l a) (k) : V.InjOn a (Z.core k) (2 * gap k + margin k) := by
  obtain ⟨B, n, top, frac, pass⟩ := h
  let V₀ : View Z l := ⟨_, _, fun i => (Z.modulus_pos (a i) B (n i)).1, fun i => (Z.modulus_pos (a i) B (n i)).2,
    squeeze_zero (fun _ => (Z.modulus_pos ..).2.le) (fun _ => Z.modulus_le ..) (tendsto_one_div_add_atTop_nhds_zero_nat.comp top)⟩
  intro _ _ _ _; exact (Acts.frac (V := V₀) top (frac.mono fun _ h => ⟨h, le_rfl⟩) tame.off).injOn pass k

theorem _root_.SteinbergForms.Filling.Stokes.AnnulusStageData.Basic.inj (h : Z.Basic l a) (tame : Z.Tame l a) : V.Inj a := fun _ p _ l =>
  let ⟨k, x, y⟩ := exists_level p.le l
  ⟨_, inter_subset_right.trans (A.zone_mono x le_rfl), (Z.inner_core k).1, fun a b c d Y i => h.injOn tame k a b c d Y (inner_mono i y)⟩

variable [l.NeBot]

omit [Grows l] in
theorem InjOn.mul {X ν μ} (h : V.InjOn a X ν) (k : V.Inj b) (u : Z.Tame l a) (v : V.Acts (coords m) b) (p : 0 < ν) (lt : ν < μ) :
    V.InjOn (a * b) X μ := fun {N θ S T} s t c small Y y ε pos => by
  obtain ⟨x, T', thin, t', c'⟩ := v.out s.sec
  obtain ⟨M, bdd⟩ := t'.bdd.exists
  obtain ⟨X', sub, bX, k⟩ := k ν p μ lt
  have : V.Carries (coords m) a T' (times T x) := fun q => by
    obtain ⟨e, deep⟩ := u.deep q.interior
    filter_upwards [c.times thin.deep q.half, c' (q.half.add (-e)), deep] with i c c' d z j
    simpa [left_mul (u.off ..) (v.off ..)] using ((((c' z j).smul Deep.one.neg).left (u.off i z) (d z j)).mono le_rfl (by simp [← pw_add])).add (c z j)
  obtain ⟨w, H⟩ := (h bdd (t.times thin.deep) this (small.mp (thin.deep.mono fun _ d h => (Stable.le ..).smul h (deep_zero_iff.1 d))) X' ⟨bX, 1, one_pos, sub⟩ (ε / 3) (by positivity)).choice
  have d := H.mono fun _ h => deep_zero_iff.2 h.1.norm_le
  filter_upwards [H, thin (ε / 3) (by positivity), k ((s.times thin.deep).times d) (t'.times d) (c'.times d)
    (H.mono fun _ h => h.2.weaken fun _ i => gauss_divisorWeight_smul_border_le_powNeg p.le (sub i) (by positivity)) Y y (ε / 3) (by positivity)] with i ⟨sw, _⟩ sx ⟨z, sz, le⟩
  exact ⟨_, ((sx.mul sw).mul sz).mono (by linarith), by simpa [times, mul_smul] using le⟩

omit [Grows l] in
theorem Inj.mul (h : V.Inj a) (k : V.Inj b) (u : Z.Tame l a) (v : V.Acts (coords m) b) : V.Inj (a * b) := fun ν p _ l =>
  let ⟨c, x, y⟩ := exists_between l; let ⟨X, s, b, h⟩ := h ν p c x; ⟨X, s, b, h.mul k u v (p.trans x) y⟩

omit [Grows l] in
theorem InjOn.pow {X ν μ} (first : V.InjOn a X ν) (inj : V.Inj a) (h : V.Acts (coords m) a) (p : 0 < ν) (lt : ν < μ) (e) : V.InjOn (a ^ (e + 1)) X μ := by
  have this (e) : V.Inj (a ^ (e + 1)) := by
    induction e with
    | zero => rwa [zero_add, pow_one]
    | succ e c => rw [pow_succ]; exact Inj.mul c inj (h.1.pow (e + 1)) h
  cases e with
  | zero => rw [zero_add, pow_one]; intro _ _ _ _ a b c d Y i; exact first a b c d Y (inner_mono i lt.le)
  | succ e => rw [pow_succ']; intro _ _ _ _; exact InjOn.mul first (this e) h.1 (h.pow (e + 1)) p lt

omit [l.NeBot] in
theorem Acts.chain (h : V.Acts (coords m) a) (g : Z.ValuationGe₂ (coords m) l a 0) (s : Bdd A l N S) (k : ℕ) : ∃ (x : _) (T : ℕ → _), Thin l x ∧ T 0 = times S x ∧
    (∀ j, Bdd A l N (T j)) ∧ ∀ j < k, V.Carries (coords m) a (T j) (T (j + 1)) := by
  induction k generalizing S with
  | zero => exact ⟨1, fun _ => S, .one, by simp, fun _ => s, by simp⟩
  | succ k ih =>
    obtain ⟨x, T, tx, ⟨_, _, _, _, t⟩, o, c⟩ := h.obeys (φ := 0) (ψ := (low · ((N : ℝ) • border m) - N)) (g.mono fun _ => le_rfl) s.sec (fun Y y => (s (y.ask 0)).mono fun _ h => h.2.weaken fun _ i =>
      (y.divisorWeight_eq_powNeg_of_interior (border_smul_mem _) i _).le) (mild_const 0) (mild_low (border_smul_mem N) N)
    obtain ⟨y, U, ty, e, b, k⟩ := ih (S := T) fun q => (t q).mp ((o _ q.interior).mono fun _ o t => ⟨t.1, o.weaken fun _ i => by
      simp only [zero_add, q.interior.divisorWeight_eq_powNeg_of_interior (border_smul_mem _) i, le_rfl]⟩)
    exact ⟨_, fun | 0 => times S (x * y) | j + 1 => U j, tx.mul ty, rfl, fun j => by cases j; exacts [s.times (tx.mul ty).deep, b _],
      fun | 0, _ => by dsimp only; rw [e, times_mul]; exact c.times ty.deep | j + 1, l => by dsimp only; exact k j (by omega)⟩

omit [Grows l] [l.NeBot] [m.AtLeastTwo] in
theorem carries_one (S) : V.Carries W 1 S S := by simpa using! carries_const (V := V) (W := W) 1 S

theorem Inj.onto {𝒰 : Ultrafilter I} [Grows 𝒰.1] {V : View Z 𝒰.1} (inj : V.Inj a) (h : V.Acts (coords m) a) (g : Z.ValuationGe₂ (coords m) 𝒰 a 0) (s : Bdd A 𝒰 N S)
    (q : Request A (coords m)) : ∃ x T, Bdd A 𝒰 N T ∧ (∀ φ, V.Low S φ → V.Low T φ) ∧ ∀ᶠ i in 𝒰, Shrinks (x i) q.err ∧ ∀ y ∈ Z.O ×ˢ q.set,
      Weak (y.1 • V.U i) (blob y.2 (V.r i)) q.err (pw q.depth) (times S x i - L.left (a i y) (T i)) := by
  have := q.pos
  obtain ⟨Y, near, y⟩ := q.interior.around
  obtain ⟨μ, μ0, inner⟩ := id y
  obtain ⟨X, sub, bX, first⟩ := inj (μ / 4) (by positivity) (μ / 2) (by linarith)
  obtain ⟨C, big⟩ := exists_abs_le y.bounded (y.slow_low (border_smul_mem (N + 1)))
  obtain ⟨θ, deep⟩ := exists_nat_ge (q.depth + C)
  obtain ⟨r, M, rep⟩ := exists_repeat L (border_smul_mem N) (deg_nonneg (smul_nonneg N.cast_nonneg border_nonneg)) N (Interior.ask ⟨_, by positivity, bX, 1, one_pos, sub⟩ θ (q.err / 3))
  obtain ⟨x, T, thin, start, bdd, chain⟩ := h.chain g s M
  obtain ⟨j, lt, H⟩ := (𝒰.eventually_exists_mem_iff (finite_lt_nat M)).1 (((finite_lt_nat M).eventually_all.2 fun j _ => bdd (M - j) r).mono
    fun i => rep fun j => T (M - j) i)
  obtain ⟨w, H⟩ := H.choice
  obtain ⟨u, H⟩ := H.choice
  have dw := H.mono fun _ h => deep_zero_iff.2 h.1.norm_le
  have du (e) := H.mono fun _ h => h.2.1 e
  have pow (e f) (l : f + e ≤ M) : V.Carries (coords m) (a ^ e) (T f) (T (f + e)) := by
    induction e with
    | zero => exact carries_one _
    | succ e c => exact pow_succ' a e ▸ (chain _ l).mul (c (by omega)) h.1 (h.1.pow e)
  have inj' := InjOn.pow first inj h (half_pos μ0) (half_lt_self μ0)
  let Φ (n) := times (T (n - j)) w - ∑ e ∈ .range j, times (T (n - e)) (u · e)
  have good (n) : Bdd A 𝒰 N (Φ n) := fun q => by
    filter_upwards [(bdd (n - j)).times dw q, (Finset.range j).eventually_all.2 fun e _ => (bdd (n - e)).times (du e) q] with i a b
    simpa [Φ] using Good.stable.sub a (Finset.sum_induction _ _ (fun _ _ => Good.stable.add) Good.stable.zero b)
  replace lt : j < M := lt
  have c : V.Carries (coords m) (a ^ (M - j - 1 + 1)) (Φ j) (Φ M) := by
    have this (e) (l : e ≤ j) : V.Carries (coords m) (a ^ (M - j - 1 + 1)) (T (j - e)) (T (M - e)) := by
      rw [show M - e = j - e + (M - j - 1 + 1) by omega]; exact pow _ _ (by omega)
    refine Eq.subst (motive := V.Null _) ?_ <| Null.sub ((this j le_rfl).times dw) (.sum fun e m => (this e (Finset.mem_range.1 m).le).times (du e))
    ext1; ext1; simp [Φ]; abel
  obtain ⟨z, H'⟩ := (inj' _ (good j) (good M).sec c (H.mono fun _ h => by simpa [Φ, times] using! h.2.2) Y inner (q.err / 3) (by positivity)).choice
  have dz := H'.mono fun _ h => deep_zero_iff.2 h.1.norm_le
  refine ⟨x * w * z, times (∑ e ∈ .range j, times (T (j - e - 1)) (u · e)) z, .times (fun q => ?_) dz, fun φ low => .times (Finset.sum_induction _ (V.Low · φ)
    (fun _ _ => .add) .zero fun e _ => .times ?_ (du e)) dz, ?_⟩
  · filter_upwards [(Finset.range j).eventually_all.2 fun e _ => (bdd (j - e - 1)).times (du e) q] with i b
    simpa using Finset.sum_induction _ _ (fun _ _ => Good.stable.add) Good.stable.zero b
  · suffices ∀ e ≤ M, V.Low (T e) φ from this _ (by omega)
    intro e l; induction e with
    | zero => exact start ▸ low.times thin.deep
    | succ e k => simpa using (chain e l).low h.1 g (k (by omega)) (bdd e).sec
  filter_upwards [H', H, thin (q.err / 3) (by positivity), V.tendsto.eventually (eventually_blob near), dz,
    Null.sum (s := .range j) (fun e _ => (chain (j - e - 1) (by omega)).times (du e)) q] with i ⟨sz, le⟩ ⟨sw, _⟩ sx near dz c
  refine ⟨((sx.mul sw).mul sz).mono (add_thirds _).le, fun p m => ?_⟩
  replace c := c p m
  rw [Finset.sum_congr rfl fun e m => by rw [show j - e - 1 + 1 = j - e by grind]] at c
  refine ((Weak.of_le (r := pw q.depth) ((le.weaken fun z i => by
    rw [y.divisorWeight_eq_powNeg_of_interior (border_smul_mem _) i]; exact negPower_anti (by linarith [abs_le.1 (big z i)])).onto (near _ m.2)) le_rfl).add
      ((c.smul dz.neg).mono le_rfl (by simp))).cast ?_
  simp [Φ, start, times, mul_smul, smul_sub, Finset.smul_sum]; abel

end View
end SteinbergForms.Filling.Stokes
