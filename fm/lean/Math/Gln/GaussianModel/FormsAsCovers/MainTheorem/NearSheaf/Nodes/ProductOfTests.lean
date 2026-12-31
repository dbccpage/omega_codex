import Gln.GaussianModel.FormsAsCovers.NearClass.CrossingNumbers.Node
import Gln.GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.BandFormula

noncomputable section

namespace FormsAsCovers.Summit.Near

open Filter FormsAsCovers.Tests FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves FormsAsCovers.Near.Cross
open MvPolynomial (X)

section

variable {P Λ ι L : Type} [PseudoMetricSpace Λ] {k : ℕ} {Y : Space P} {z B : P → ℝ}

theorem form_mul (π : Patch Y k Λ) (w v i j) :
    π.form w i j * π.form v i j - (k : Tests.Poly P) * (X (π.a i) ^ (k - 1) * π.form (v * w) i j) ∈ Y.null (π.piece i j) := by
  have sq : π.theta i j * (π.theta i j - (k : Tests.Poly P) * X (π.a i) ^ (k - 1)) ∈ Y.null (π.piece i j) := by
    have a := null_mono (D' := π.piece i j) (π.left.pow π.isLabel.div i) fun p _ => sub_le_sub_left le_sup_left _
    have b := null_mono (D' := π.piece i j) (π.right.pow π.isLabel.div j) fun p _ => sub_le_sub_left le_sup_right _
    obtain ⟨g, e, -⟩ := exists_geom_sub (X (π.a i) : Tests.Poly P) (-X (π.b j)) (X (π.a i)) k
    rw [← geom_sum₂_self, ← geom, Patch.theta, e, ← neg_sub, neg_mul_comm, ← mul_assoc, geom_mul, neg_pow]
    exact Ideal.mul_mem_right _ _ (sub_mem a (Ideal.mul_mem_left _ _ b))
  have n := Space.mem_null.1 <| π.isLabel.null (D := π.piece i j) ((π.freezes_form (v * w) i j).mul (π.theta i j - (k : Tests.Poly P) * X (π.a i) ^ (k - 1)))
    (fun p _ => π.piece_le i j p) fun x => ⟨_, univ_mem, by simpa only [mul_assoc, Set.preimage_univ, Set.indicator_univ] using Ideal.mul_mem_left _ _ sq⟩
  have a := π.move_form (ψ := v) (w := w) (i := i) (j := j) (π.left.div i) (π.below_a i) fun p _ => π.piece_le i j p
  have b := π.move_form (ψ := v) (w := w) (i := i) (j := j) (π.right.div j) (π.below_b j) fun p _ => π.piece_le i j p
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' π.two_le
  rw [Patch.theta, geom_succ] at n
  rw [Patch.form.eq_1 π v]
  simp only [Space.mem_null, map_mul, map_sub, map_add, map_geom, map_neg, map_pow, mk_X, map_natCast, Nat.add_sub_cancel, Nat.add_one_sub_one] at n ⊢
  linear_combination n + geom (m + 1) (Y.cls _ (π.a i)) (-Y.cls _ (π.b j)) * a - (-Y.cls _ (π.b j)) ^ m * b

variable {A : Atlas Y k Λ ι L} (N : A.Net) (j : ι) (d : z ∈ Y.Div) (n : 0 ≤ z) {f v φ : L → ℝ} {S S' : Set L} {c c' : ℝ}

theorem X_sub_X_mem_null_indicator {U : Set P} {e e' a a' E E' b b' : P → ℝ} (h : X a - X a' ∈ Y.null (U.indicator ((e - a) ⊓ (e' - a')))) (da : a ∈ Y.Div) (da' : a' ∈ Y.Div)
    (db : b ∈ Y.Div) (db' : b' ∈ Y.Div) (l : ∀ p, b p < E p → b p = a p ∧ E p ≤ e p) (l' : ∀ p, b' p < E' p → b' p = a' p ∧ E' p ≤ e' p) :
    X b - X b' ∈ Y.null (U.indicator ((E - b) ⊓ (E' - b'))) := by
  have on {p} (q : 0 < U.indicator ((E - b) ⊓ (E' - b')) p) := (lt_min_iff.1 (indicator_pos.1 q).2).imp (l p <| sub_pos.1 ·) (l' p <| sub_pos.1 ·)
  rw [← toChow_eq, mk_X, mk_X, cls_congr (fun _ q => (on q).1.1) db da, cls_congr (fun _ q => (on q).2.1) db' da']
  refine toChow_eq.2 (null_indicator h fun p q => ⟨?_, (indicator_pos.1 q).1⟩)
  rw [Set.indicator_of_mem (indicator_pos.1 q).1]
  exact min_le_min (sub_le_sub (on q).1.2 (on q).1.1.ge) (sub_le_sub (on q).2.2 (on q).2.1.ge)

variable (A) in
def extra : Atlas Y k Λ (Option ι) L where
  patch o := o.elim (clip (A.patch j) d n) A.patch
  point o := A.point (o.getD j)
  core o := o.elim ∅ A.core
  le := by
    rintro (_ | a) (_ | b) p q m
    exacts [m.elim, m.elim, (A.le (lt_min_iff.1 q).1 m).imp_left (min_le_left ..).trans, A.le q m]
  left a b r s := by
    refine X_sub_X_mem_null_indicator (A.left _ _ r s) (Patch.left _ |>.div r) (Patch.left _ |>.div s) (Patch.left _ |>.div r) (Patch.left _ |>.div s) ?_ ?_ <;>
      [cases a; cases b] <;> simp only [clip, Option.elim, Option.getD, Pi.inf_apply] <;> grind
  right a b r s := by
    refine X_sub_X_mem_null_indicator (A.right _ _ r s) (Patch.right _ |>.div r) (Patch.right _ |>.div s) (Patch.right _ |>.div r) (Patch.right _ |>.div s) ?_ ?_ <;>
      [cases a; cases b] <;> simp only [clip, Option.elim, Option.getD, Pi.inf_apply] <;> grind

theorem smooth_extra (s : f ∈ A.smooth) : f ∈ (extra A j d n).smooth
  | none => (s j).imp fun _ h p q => h p (lt_min_iff.1 q).1
  | some i => s i

theorem cycle_on (b : A.Admits S B c) (s : v ∈ A.smooth) (sub : v.support ⊆ S)
    (alone : ∀ i p, 0 < z p → 0 < (A.patch i).e p → 0 < (A.patch j).e p → v (A.point i p) ≠ 0 → A.point i p = A.point j p) (r r') :
    ∀ᶠ T in Y.rich, ∀ ⦃a χ⦄, T.IsTest (T.LiesOn B) a χ → ∀ M, T.LiesOn (B ⊓ (clip (A.patch j) d n).piece r r') M →
      N.test T v B χ M = T.op ((A.patch j).form (A.weight j v) r r') χ M := by
  let N' : (extra A j d n).Net := ⟨(N.chart ·), N.bump, fun l => smooth_extra j d n (N.smooth l), N.mem, N.core, fun
    | none => (N.finite j).imp fun _ h p q => h p (lt_min_iff.1 q).1 | some i => N.finite i⟩
  filter_upwards [N'.cycle (i := none) ⟨b.1, b.2, b.3, fun | none => fun _ _ => False.elim | some i => b.4 i⟩ (smooth_extra j d n s) sub (fun
      | none => fun _ _ _ _ => rfl | some i => fun p x y => alone i p (lt_min_iff.1 y).2 x (lt_min_iff.1 y).1),
    (clip_piece_le_and_form_sub_mem_null (A.patch j) d n (A.weight j v) r r').2 _ (inf_div b.1 (Patch.piece_div _ r r')) fun _ _ => inf_le_right] with T e null a χ t M m
  have := null (t.mono fun _ m => m.mono fun _ _ => inf_le_left) m
  simp only [map_sub, LinearMap.sub_apply, Pi.sub_apply, sub_eq_zero] at this
  rw [this, Patch.form_eq (clip (A.patch j) d n) (w' := (extra A j d n).weight none v) fun p q =>
    (Atlas.weight_eq s (lt_min_iff.1 q).1).trans (Atlas.weight_eq (i := none) (smooth_extra j d n s) q).symm]
  exact e r r' a χ t M (m.mono fun _ _ => inf_le_left) (m.mono fun _ _ => inf_le_right)

theorem term_test (b : A.Admits S B c) (b' : A.Admits S' B c') (sf : f ∈ A.smooth) (sv : v ∈ A.smooth) (sφ : φ ∈ A.smooth) (x : f.support ⊆ S) (y : v.support ⊆ S')
    (one : ∀ x, f x ≠ 0 → φ x = 1)
    (alone : ∀ i j p, 0 < (A.patch i).e p → 0 < (A.patch j).e p → v (A.point i p) ≠ 0 → φ (A.point j p) ≠ 0 → A.point i p = A.point j p) (l : ℕ) {ξ}
    (xi : ∀ i j, X ξ - X ((A.patch (N.chart l)).a i) ∈ Y.null ((A.patch (N.chart l)).piece i j)) :
    ∀ᶠ T in Y.rich, ∀ ⦃a a' χ⦄, T.IsTest (T.LiesOn B) a χ → T.IsTest (T.LiesOn B) a' (N.test T v B χ) → ∀ M, T.LiesOn B M →
      N.term T f B (N.test T v B χ) l M = k * T.op (X ξ ^ (k - 1)) (N.term T (v * f) B χ l) M := by
  set o := N.chart l
  set π := A.patch o
  have d := sup_div (π.isLabel.weigh_div (A.weight o φ) π.isLabel.div (.of_le π.isLabel.nonneg le_rfl)) (zero_mem _)
  let ρ := clip π d le_sup_right
  obtain ⟨m, big⟩ := exists_nat_ge c
  have zero {g : L → ℝ} (s : g ∈ A.smooth) (sub : ∀ x, g x ≠ 0 → f x ≠ 0) := π.vanishes (w := A.weight o (N.part l * g)) b.div (ρ.part_div b.div m none) b.pos.le
    fun p _ e ne => by
      rw [Atlas.weight_eq (N.part_smooth l s) e] at ne
      have k := sub _ (right_ne_zero_of_mul ne)
      change B p - m * min (π.e p) (max (A.weight o φ (π.label p) * π.e p) 0) ≤ _
      rw [Atlas.weight_eq sφ e, one _ k, one_mul, min_eq_left le_sup_left]
      nlinarith [b.le o p e (N.part_core l g ne) (x k)]
  have le (i j) := (clip_piece_le_and_form_sub_mem_null π d le_sup_right 0 i j).1
  have null {i j ζ} (h : ζ ∈ Y.null (π.piece i j)) := h _ (inf_div b.div (ρ.piece_div i j)) fun p q => inf_le_right.trans (le i j p (lt_min_iff.1 q).2)
  filter_upwards [eventually_cover _ b.div (ρ.part_div b.div m) _ (ρ.exists_part B m), zero sf fun _ => id, zero (mul_mem sv sf) fun _ => right_ne_zero_of_mul,
    N.isFar b sf x, N.isFar b (mul_mem sv sf) ((Function.support_mul_subset_right ..).trans x), eventually_all.2 fun i => eventually_all.2 fun j =>
      (cycle_on N o d le_sup_right b' sv y (fun i p q x y z => alone i o p x y z fun e => by simp [weigh, π, Atlas.weight_eq sφ y, e] at q) i j).and <|
        null (sub_mem (form_mul π (A.weight o (N.part l * f)) (A.weight o v) i j) (Ideal.mul_mem_left _ (k : Tests.Poly P)
          (Ideal.mul_mem_right (π.form (A.weight o v * A.weight o (N.part l * f)) i j) _ (Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow _ _ (k - 1)) (xi i j)))))]
    with T cover z z' far far' each a a' χ t t' M on
  replace far := far l _ _ t'; replace far' := far' l _ _ t
  have down {F M} (h : T.LiesOn (B ⊓ F) M) : T.LiesOn B M := h.mono fun _ _ => inf_le_left
  have side {F M} (h : T.LiesOn (B ⊓ F) M) : T.LiesOn F M := h.mono fun _ _ => inf_le_right
  refine sub_eq_zero.1 (cover _ (far.1.sub (((thick_liesOn B).additive_op far'.1 _).smul k)) ?_ M on)
  rintro (_ | ⟨i, j⟩) M h <;> rw [Pi.sub_apply, Pi.smul_apply]
  · rw [z _ _ _ (t'.mono fun _ => down) far M (down h) (side h), (thick_liesOn _).op_congr (χ' := 0) (fun M h => z' _ _ _ (t.mono fun _ => down) far' M (down h) (side h)) _ h]
    simp
  replace h : T.LiesOn (B ⊓ ρ.piece i j) M := h
  rw [far.cycle (down h) ((side h).mono (le i j)), (thick_liesOn _).op_congr ((each i j).1 t) _ h,
    (thick_liesOn (B ⊓ ρ.piece i j)).op_congr (fun M h => far'.cycle (down h) ((side h).mono (le i j))) _ h, ← op_mul, ← op_mul,
    π.form_eq (w := A.weight o (N.part l * (v * f))) (w' := A.weight o v * A.weight o (N.part l * f)) fun p q => by
      rw [Weight.mul_apply, Atlas.weight_eq sv q, Atlas.weight_eq (N.part_smooth l sf) q, Atlas.weight_eq (N.part_smooth l (mul_mem sv sf)) q]; exact mul_left_comm ..]
  have := (each i j).2 (t.mono fun _ => down) h
  rwa [sub_sub, ← mul_add, ← add_mul, add_sub_cancel, map_sub, LinearMap.sub_apply, ← map_natCast MvPolynomial.C, op_mul (ζ := .C _), op_C] at this

end

open FormsAsCovers.Tests.Global NumberField
open Grand (HasField Fld frank)

variable {n N : ℕ} {P : Type} [Grand.Limit.Divisors P] {S : Set P} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N]

theorem charts_term_test {c τ} (K : Charts S (n := n) c τ N) {f v : Lattices n N → ℝ} {σ C B} (b : K.atlas.Admits {z | |spot z - σ| ≤ 1 / 4} B C)
    (sf : f ∈ K.atlas.smooth) (sv : v ∈ K.atlas.smooth) (x : f.support ⊆ {z | |spot z - σ| ≤ 1 / 4}) (y : v.support ⊆ {z | |spot z - σ| ≤ 1 / 4}) (l : ℕ) :
    ∀ᶠ T in (space S).rich, ∀ ⦃a a' χ⦄, T.IsTest (T.LiesOn B) a χ → T.IsTest (T.LiesOn B) a' (K.net.test T v B χ) → ∀ M, T.LiesOn B M →
      K.net.term T f B (K.net.test T v B χ) l M = frank n * T.op (X (K.xi (K.net.chart l)) ^ (frank n - 1)) (K.net.term T (v * f) B χ l) M := by
  let φ : ContDiffBump σ := ⟨1 / 4, 1 / 3, by norm_num, by norm_num⟩
  refine term_test K.net b b sf sv (K.smooth_profile (ψ := φ) φ.contDiff) x y (fun _ z => φ.one_of_mem_closedBall (x z)) (fun i j p e e' z z' => K.point_eq e e' ?_) l (K.xi_null _)
  have a : |spot (K.point i p) - σ| ≤ 1 / 4 := y z
  have b : |spot (K.point j p) - σ| < 1 / 3 := φ.support_eq.le z'
  rw [abs_lt]; constructor <;> linarith [abs_le.1 a, abs_lt.1 b, Real.log_two_gt_d9]

end FormsAsCovers.Summit.Near
