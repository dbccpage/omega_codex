import Gln.GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.Main
import Gln.GaussianModel.FormsAsCovers.SheafTests.SumOverPatches

noncomputable section
namespace FormsAsCovers.Tests
open Filter Topology Space Sheaves Finset
open MvPolynomial (X)
variable {P Λ ι L : Type} [PseudoMetricSpace Λ] {k : ℕ} {Y : Space P} {T : Sheaves P} {Q : T.Ob → Prop} {B D H Z z Ω : P → ℝ}

theorem Sheaves.hasSum_map_tsum_of_bounded_linear {Φ : (T.Ob → ℝ) → ℝ} {E : ℝ} (le : ∀ a χ, T.IsTest Q a χ → |Φ χ| ≤ E * a)
    (add : ∀ a a' χ χ', T.IsTest Q a χ → T.IsTest Q a' χ' → Φ (χ + χ') = Φ χ + Φ χ') {c : ℕ → ℝ} {t : ℕ → T.Ob → ℝ}
    (h : ∀ l, T.IsTest Q (c l) (t l)) (s : Summable c) : HasSum (fun l => Φ (t l)) (Φ fun M => ∑' l, t l M) := by
  have tail (n) : T.IsTest Q (∑' l, c (l + n)) ((fun M => ∑' l, t l M) - ∑ l ∈ range n, t l) := by
    have x := (Objects.IsTest.tsum (fun l => h (l + n)) ((summable_nat_add_iff n).2 s)).2
    have e {M} (m : Q M) : ((fun M => ∑' l, t l M) - ∑ l ∈ range n, t l) M = ∑' l, t (l + n) M := by
      simp [← ((Objects.IsTest.tsum h s).1 M m).sum_add_tsum_nat_add n]
    exact ⟨fun _ _ _ y a b c => by rw [e a, e b, e c]; exact x.additive y a b c, x.nonneg, fun m => e m ▸ x.le m⟩
  have e (n) : Φ ((fun M => ∑' l, t l M) - ∑ l ∈ range n, t l) = (Φ fun M => ∑' l, t l M) - ∑ l ∈ range n, Φ (t l) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ (Φ <| t ·), ← sub_sub, ← ih, eq_sub_iff_add_eq, ← add _ _ _ _ (tail _) (h n), sum_range_succ, ← sub_sub, sub_add_cancel]
  refine ((s.mul_left E).of_norm_bounded fun l => le _ _ (h l)).hasSum_iff_tendsto_nat.2 (tendsto_iff_dist_tendsto_zero.2 ?_)
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_comm ..).trans_le (e n ▸ le _ _ (tail n) :)) (by simpa using (tendsto_sum_nat_add c).const_mul E)

theorem Sheaves.IsThick.hasSum_act (q : T.IsThick Q) {t : ι → T.Ob → ℝ} {s : T.Ob → ℝ} (h : ∀ M, Q M → HasSum (t · M) (s M)) (x) {M} (m : Q M) :
    HasSum (fun l => T.act x (t l) M) (T.act x s M) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ a b => simpa using a.add b
  | single u c => simpa using (h _ (q.twist u m)).mul_left c

theorem Patch.isFar_tests_comm (π π' : Patch Y k Λ) (d : Z ∈ Y.Div) : ∀ᶠ T in Y.rich, ∀ w w' χ t t' s s', π.IsFar T w Z χ t → π'.IsFar T w' Z χ t' →
    π.IsFar T w Z t' s → π'.IsFar T w' Z t s' → ∀ M, T.LiesOn Z M → s M = s' M := by
  filter_upwards [eventually_countable_forall.2 fun n => (eventually_cover _ d (π.part_div d n) _ (π.exists_part Z n)).and <|
    Filter.eventually_all.2 fun x => eventually_cover _ (inf_div d (π.part_div d n x)) (π'.part_div d n) (2 * n + 2) fun p s =>
      (π'.exists_part Z n p (lt_min_iff.1 s).1).imp fun _ => inf_le_left.trans] with T cover w w' χ t t' s s' a a' b b' M m
  obtain ⟨n, ⟨e, e'⟩, f, f'⟩ := (a.eventually_main.and a'.eventually_main).and (b.eventually_main.and b'.eventually_main) |>.exists
  have {π : Patch Y k Λ} {w χ t x D} (f : π.IsFar T w Z χ t) (z : ∀ M, T.LiesOn (Z - (n : ℝ) • π.e) M → t M = 0) (l : D ≤ Z ⊓ π.part Z n x)
      (M) (m : T.LiesOn D M) : t M = T.op (x.elim 0 fun x => π.form w x.1 x.2) χ M := by
    cases x
    · simpa using z M (m.mono fun p _ => (l p).trans inf_le_right)
    · exact f.cycle (m.mono fun p _ => (l p).trans inf_le_left) (m.mono fun p _ => (l p).trans inf_le_right)
  have add := b.additive.sub b'.additive
  refine sub_eq_zero.1 ((cover n).1 _ add (fun x => (cover n).2 x _ (add.mono fun _ m => m.mono fun _ _ => inf_le_left) fun y N m => ?_) M m)
  have l : Z ⊓ π.part Z n x ⊓ π'.part Z n y ≤ Z ⊓ π'.part Z n y := inf_le_inf_right _ inf_le_left
  rw [Pi.sub_apply, this b f inf_le_left N m, this b' f' l N m, (thick_liesOn _).op_congr (this a e inf_le_left) _ m,
    (thick_liesOn _).op_congr (this a' e' l) _ m, ← op_mul, ← op_mul, mul_comm, sub_self]

namespace Atlas.Net
variable {A : Atlas Y k Λ ι L} (N : A.Net) {f g v : L → ℝ} {S S' : Set L} {c c' : ℝ} {m : ℕ} (h : N.Bounded H m)
include h

theorem exists_terms (b : A.Admits S Z c) (cv : Y.ConvexOn {p | 0 < Z p} (-Z)) (r : N.Rapid S f) : ∀ᶠ T in Y.rich, ∃ E : ℕ → ℝ, Summable E ∧
    ∀ l a χ, T.IsTest (T.LiesOn Z) a χ → T.IsTest (T.LiesOn Z) (E l * a) (N.term T f Z χ l) := by
  choose K pos dec using r.decays
  filter_upwards [N.isFar b r.smooth r.support, eventually_absorbs h.convex, eventually_countable_forall.2 fun d : ℕ => have := pos d
    eventually_countable_forall.2 fun l : ℕ => (A.patch (N.chart l)).isTest (h l) b.div b.nonneg cv (s := K d / (l + 1) ^ d)
      (w := (K d / (l + 1) ^ d) • ((K d / (l + 1) ^ d)⁻¹ • A.weight (N.chart l) (N.part l * f)).clip) (by positivity)
      fun x => by grw [Weight.smul_apply, abs_mul, Weight.abs_clip_apply_le_one, mul_one, abs_of_pos (by positivity)]] with T far ⟨R, o, nef⟩ le
  obtain ⟨n, price⟩ := price_exists_degreeNormBound_eq_pow T.C
  have sum : Summable fun l : ℕ => ((l + 1 : ℝ) ^ 2)⁻¹ := by simpa using (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
  have := pos (m * n * k + 2)
  refine ⟨_, sum.mul_left (k * (2 * R) ^ (n * k) * K (m * n * k + 2)), fun l a χ t => (le (m * n * k + 2) l ((l + 1) ^ m * R) a χ _
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp)) o) (by rw [mul_smul, ← smul_sub]; exact T.Nef.smul_mem (by positivity) nef)
    (t.mono fun _ m => m.mono (by simp)) ((far l a χ t).congr fun p q => (Weight.mul_clip_inv_smul_of_abs_le (by positivity) ?_).symm)).of_le (le_of_eq ?_)⟩
  · rw [weight_eq (N.part_smooth l r.smooth) q, Pi.mul_apply]
    by_cases z : N.part l (A.point (N.chart l) p) = 0
    · rw [z, zero_mul, abs_zero]; positivity
    · grw [abs_mul, N.abs_part, one_mul, dec _ l _ fun j h e => z (N.part_eq_zero h e)]
  · simp only [price T rfl, mul_pow, pow_add, pow_mul]; field_simp

theorem comm (b : A.Admits S Z c) (b' : A.Admits S' Z c') (cv : Y.ConvexOn {p | 0 < Z p} (-Z)) (x : N.Rapid S f) (y : N.Rapid S' g) :
    ∀ᶠ T in Y.rich, ∀ a χ, T.IsTest (T.LiesOn Z) a χ → ∀ M, T.LiesOn Z M → N.test T f Z (N.test T g Z χ) M = N.test T g Z (N.test T f Z χ) M := by
  filter_upwards [N.exists_terms h b cv x, N.exists_terms h b' cv y, N.isFar b x.smooth x.support, N.isFar b' y.smooth y.support, N.isTest h b' cv y,
    N.linear_chi h b' cv y, eventually_countable_forall.2 fun l => ((A.patch (N.chart l)).unique b.div).and <|
      eventually_countable_forall.2 fun l' => (A.patch (N.chart l)).isFar_tests_comm (A.patch (N.chart l')) b.div]
    with T ⟨E, s, t⟩ ⟨E', s', t'⟩ far far' ⟨K, total⟩ lin comm a χ test M on
  refine Eq.trans (tsum_congr fun l => ?_) (hasSum_map_tsum_of_bounded_linear (Φ := (N.test T g Z · M)) (E := K * T.mass M) (fun a χ t => ((total a χ t).2.le on).trans_eq (by ring))
    (fun a a' χ χ' t t' => by simpa using lin a a' χ χ' 1 1 t t' M on) (t · a χ test) (s.mul_right a)).tsum_eq
  refine (hasSum_map_tsum_of_bounded_linear (Φ := (N.term T f Z · l M)) (E := E l * T.mass M) (fun a χ x => ((t l a χ x).le on).trans_eq (by ring))
    (fun a a' χ χ' t t' => (comm l).1 _ _ _ (_ + _) (far l _ _ (t.add t')) (by simpa using (far l _ _ t).linear (far l _ _ t') 1 1) M on)
    (t' · a χ test) (s'.mul_right a)).tsum_eq.symm.trans (tsum_congr fun l' => ?_)
  exact (comm l).2 l' _ _ _ _ _ _ _ (far l a χ test) (far' l' a χ test) (far l _ _ (t' l' a χ test)) (far' l' _ _ (t l a χ test)) M on

def Crossing (f g v : L → ℝ) (D z Ω B : P → ℝ) (ξ : ι → P → ℝ) : Prop := Y.Formally z Ω D fun T F => F.In (T.LiesOn (D ⊓ z)) → ∀ a χ, T.IsTest (T.LiesOn (D ⊓ z)) a χ →
  HasSum (fun l => F.signed B (T.op (X (ξ (N.chart l)) ^ (k - 1)) (N.term T (v * f) (D ⊓ z) χ l)))
    (F.signed B (N.test T g (D ⊓ z) (N.test T f (D ⊓ z) χ)))

theorem crossing {ξ : ι → P → ℝ} {C : ℝ} (b : A.Admits S D c) (b' : A.Admits S' (D ⊓ z) c') (cv : Y.ConvexOn {p | 0 < (D ⊓ z) p} (-(D ⊓ z)))
    (x : N.Rapid S f) (y : N.Rapid S' g) (s : v ∈ A.smooth) (dz : z ∈ Y.Div) (nz : 0 ≤ z) (big : Below z Ω) (small : B ∈ Y.small .univ Ω)
    (flat : X B ∈ Y.null (D ⊓ z)) (hC : 0 ≤ C)
    (loc : ∀ o x, ∃ U ∈ 𝓝 x, ∀ w i j, ∀ F ∈ Y.Div, F ≤ D ⊓ z ⊓ (A.patch o).piece i j →
      (∀ p, 0 < F p → C * z p < (A.patch o).e p ∧ (A.patch o).label p ∈ U) → X (ξ o) - X ((A.patch o).a i) ∈ Y.null F ∧
      ((∃ p, 0 < F p ∧ A.point o p ∈ S) → (A.patch o).Crosses (N.test · g (D ⊓ z)) (A.weight o v) w (D ⊓ z) Ω B F i j)) :
    N.Crossing f g v D z Ω B ξ := by
  have bZ : A.Admits S (D ⊓ z) c := ⟨b'.div, b'.nonneg, b.pos, fun i p e c s => inf_le_left.trans (b.le i p e c s)⟩
  have one (l) := (A.patch (N.chart l)).crossing (N.test · g (D ⊓ z)) (ξ := ξ (N.chart l)) (v := A.weight (N.chart l) v)
    (b.patch (N.part_smooth l x.smooth) (N.part_core l f) ((Function.support_mul_subset_right ..).trans x.support)) dz nz big small flat hC fun u _ => by
      refine (loc (N.chart l) u).imp fun U e => ⟨e.1, fun i j F d le deep => ?_⟩
      refine (e.2 _ i j F d le deep).imp_right fun cr => (em _).elim cr fun n => Patch.crosses_of_zero _ _ d le small fun p q => ?_
      rw [weight_eq (N.part_smooth l x.smooth) ((mul_nonneg hC (nz p)).trans_lt (deep p q).1)]
      exact mul_eq_zero_of_right _ (not_not.1 fun e => n ⟨p, q, x.support e⟩)
  have bound (l) := (A.patch (N.chart l)).exists_weight_le (A.weight (N.chart l) (N.part l * (v * f)))
  choose K pos bound using bound
  refine (Formally.all one).mp ?_
  filter_upwards [N.comm h bZ b' cv x y, N.exists_terms h bZ cv x, N.isTest h b' cv y, N.isFar bZ x.smooth x.support,
    N.isFar bZ (mul_mem s x.smooth) ((Function.support_mul_subset_right ..).trans x.support), eventually_small small,
    eventually_absorbs h.convex, eventually_countable_forall.2 fun l => have := pos l
      (A.patch (N.chart l)).isTest (h l) bZ.div bZ.nonneg cv (s := K l + 1)
      (w := (K l + 1) • ((K l + 1)⁻¹ • A.weight (N.chart l) (N.part l * (v * f))).clip) (by positivity)
      fun x => by grw [Weight.smul_apply, abs_mul, Weight.abs_clip_apply_le_one, mul_one, abs_of_pos (by positivity)]]
    with T comm ⟨E, sum, terms⟩ ⟨_, total⟩ far far' small ⟨R, o, nef⟩ le F each on a χ test
  have test' := (total a χ test).2
  have e (l) := each l (N.term T f (D ⊓ z) (N.test T g (D ⊓ z) χ) l) (N.term T (v * f) (D ⊓ z) χ l) ⟨χ, by
      simp only [List.forall_mem_cons]
      exact ⟨⟨_, test⟩, ⟨_, test'⟩, ⟨_, terms l _ _ test'⟩, ⟨_, le l ((l + 1) ^ m * R) a χ _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp)) o)
        (by rw [mul_smul, ← smul_sub]; exact T.Nef.smul_mem (by positivity) nef) (test.mono fun _ m => m.mono fun _ _ => inf_le_left)
        ((far' l a χ test).congr fun p q => (Weight.mul_clip_inv_smul_of_abs_le (by linarith [pos l]) (by linarith [bound l p q])).symm)⟩, nofun⟩,
    far l _ _ test', (far' l a χ test).congr fun p q => by
      rw [Weight.mul_apply, weight_eq s q, weight_eq (N.part_smooth l x.smooth) q, weight_eq (N.part_smooth l (mul_mem s x.smooth)) q]
      exact mul_left_comm ..⟩
  have {G} (d : T.Eff G ∧ Below G Ω) := (thick_liesOn (D ⊓ z)).hasSum_act (s := N.test T g (D ⊓ z) (N.test T f (D ⊓ z) χ)) (fun M m =>
    ((Objects.IsTest.tsum (terms · _ _ test') (sum.mul_right _)).1 M m).hasSum_iff.2 (comm a χ test M m)) (T.todd G) (on d.1 d.2)
  simp only [← e]
  exact (this small.pos).sub (this small.neg)

end Atlas.Net
end FormsAsCovers.Tests
