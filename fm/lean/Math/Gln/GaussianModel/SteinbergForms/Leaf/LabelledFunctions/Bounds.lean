import Gln.GaussianModel.SteinbergForms.Leaf.LabelledFunctions.BipolarTheorem

noncomputable section
namespace SteinbergForms.Leaf.Setting
open GaussianFoundations Maass RankTwoForms Filter MeasureTheory MulOpposite Labelled
open SteinbergRankThree (Bop AdicField ordOp scalarOp)
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open scoped NNReal Pointwise MatrixGroups

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K n Γ G} {φ ψ : L.Fun} {Z Z' : Set G} {Y V : Set (Pt n)} {v w : Pt n → ℝ≥0} {s t : Stage}
  {f : ∀ i, L.Idx i → Pt n → Cl} {q : ∀ i, (Pt n → Cl) → L.Idx i → Cl} {α : Type*}

def Fun.IsBoundedByPow (φ : L.Fun) (Z : Set G) (Y : Set (Pt n)) (w : Pt n → ℝ≥0) : Prop :=
  ∀ ε > 0, ∃ s, ∃ Z' ⊇ Z, MeasurableSet Z' ∧ L.only Z' φ ∈ L.span s fun i => {f | ∀ z ∈ Y, ‖f z‖₊ ≤ (w z + ε) ^ σ.N i}

protected def Fun.Analytic (φ : L.Fun) (Y : Set (Pt n)) : Prop := ∃ s, φ ∈ L.span s fun _ => {f | s.Analytic Y f}

variable (L) in
abbrev under (s : Stage) (Y : Set (Pt n)) (w : Pt n → ℝ≥0) : AddSubgroup L.Fun := L.span s fun i => {f | ∀ z ∈ Y, ‖f z‖₊ ≤ w z ^ σ.N i}

theorem under_mono (l : s ≤ t) (a : V ⊆ Y) (b : ∀ z ∈ V, v z ≤ w z) : L.under s Y v ≤ L.under t V w :=
  span_le_span l <| .of_forall fun _ _ h _ _ z m => by simpa using (h z (a m)).trans (pow_le_pow_left' (b z m) _)

theorem under_le (l : s ≤ t) : L.under s Y w ≤ L.under t Y w := under_mono l subset_rfl (by simp)

theorem smul_mem_under (h : φ ∈ L.under s Y w) (x : Bop K) : op x • φ ∈ L.under s Y (‖x‖₊ * w ·) := by
  obtain rfl | z := eq_or_ne x 0; · simp
  obtain ⟨c, g⟩ := exists_gauge σ (nnnorm_pos.2 z)
  refine span_mono (fun _ => .of_forall fun i => ?_) (smul_mem_smul h g le_rfl)
  rintro _ ⟨f, h, rfl⟩ - - z m; simpa [mul_pow] using mul_le_mul' (g.le i) (h z m)

theorem isWide_below (p : ∃ c > 0, ∀ z ∈ Y, c ≤ w z) : IsWide s fun i => (below s.1 Y (w · ^ σ.N i) : Set (Pt n → Cl)) :=
  p.imp fun _ => .imp_right fun p => .of_forall fun _ _ _ h z m => (h z).trans (pow_le_pow_left' (p z m) _)

theorem span_analytic_le (l : s ≤ t) : (L.span s fun _ => {f | s.Analytic Y f}) ≤ L.span t fun _ => {f | t.Analytic Y f} :=
  span_le_span l <| .of_forall fun _ _ h _ m => (Stage.analytic_mono m).mul (.mono h l)

private theorem norm_le_of_mul {a : Bop K} {r : ℝ≥0} {C : ℝ} (p : 0 < r) (h : ∀ x : Bop K, ‖x‖₊ ≤ r⁻¹ → ‖a * x‖ ≤ C) (σ) [AdicField σ K] : ‖a‖ ≤ C * r := by
  obtain ⟨c, g⟩ := exists_gauge σ p
  have := norm_mul_le_of_le (h _ (g.norm_inv_le K)) (g.norm_le K)
  rwa [mul_assoc, ← (SteinbergRankThree.commute_scalarOp c _).eq, SteinbergRankThree.scalarOp_mul_inv (.of_forall g.ne) g.ord g.ord_inv, mul_one] at this

namespace Fun

theorem le_of_mem_span (h : φ ∈ L.span s fun i => {f | ∀ z ∈ Y, ‖f z‖₊ ≤ w z ^ σ.N i}) : φ.IsBoundedByPow Z Y w :=
  fun _ _ => ⟨s, .univ, by simp, .univ, only_mem (under_mono le_rfl subset_rfl (by simp) h) .univ⟩

theorem le_ofRow (a : IsRow s f) (h : ∀ᶠ i in σ.𝒰, ∀ u, ∀ z ∈ Y, ‖f i u z‖₊ ≤ w z ^ σ.N i) : (L.ofRow s f).IsBoundedByPow Z Y w := le_of_mem_span (ofRow_mem a h)
theorem analytic_ofRow (a : IsRow s f) (h : ∀ᶠ i in σ.𝒰, ∀ u, s.Analytic Y (f i u)) : (L.ofRow s f).Analytic Y := ⟨s, ofRow_mem a h⟩

theorem exists_le (φ : L.Fun) : ∃ C, φ.IsBoundedByPow .univ .univ fun _ => C := by
  obtain ⟨J, _, f, x, h, e⟩ := mem_span_iff.1 (mem_span_univ (s := (⊥, L.level)) φ le_rfl)
  exact (IsRow.prod fun j => (h j).1).bdd.imp fun _ k => le_of_mem_span <|
    mem_span_iff.2 ⟨J, _, f, x, fun j => ⟨(h j).1, k.mono fun _ k u z _ => k (j, u) z, (h j).2.2⟩, e⟩

namespace IsBoundedByPow

theorem zero : (0 : L.Fun).IsBoundedByPow Z Y w := le_of_mem_span (s := ⊥) (zero_mem _)

theorem mono (h : φ.IsBoundedByPow Z Y v) (a : Z' ∩ L.window ⊆ Z) (b : V ⊆ Y) (c : ∀ z ∈ V, v z ≤ w z) : φ.IsBoundedByPow Z' V w := fun ε p => by
  obtain ⟨s, X, l, m, h⟩ := h ε p
  have k := m.union L.measurable_window.compl
  refine ⟨s, _, by grind, k, under_mono le_rfl b (v := (v · + ε)) (by simpa) ?_⟩
  have := only_inter (L := L) k L.measurable_window
  rw [Set.union_inter_distrib_right] at this; simp [only_inter m L.measurable_window] at this; exact this ▸ h

theorem empty : φ.IsBoundedByPow Z ∅ w := φ.exists_le.elim fun _ h => h.mono (by simp) (by simp) (by simp)
theorem empty_left : φ.IsBoundedByPow ∅ Y w := fun _ _ => ⟨⊥, ∅, by simp⟩

theorem of_forall_pos (h : ∀ ε > 0, φ.IsBoundedByPow Z Y (w · + ε)) : φ.IsBoundedByPow Z Y w := fun ε p => by simpa only [add_assoc, add_halves] using h _ (half_pos p) _ (half_pos p)

theorem both (h : φ.IsBoundedByPow Z Y v) (k : ψ.IsBoundedByPow Z V w) {ε} (p : 0 < ε) :
    ∃ s, ∃ X ⊇ Z, MeasurableSet X ∧ L.only X φ ∈ L.under s Y (v · + ε) ∧ L.only X ψ ∈ L.under s V (w · + ε) := by
  obtain ⟨⟨s, X, l, m, h⟩, t, X', l', m', k⟩ := And.intro (h ε p) (k ε p)
  exact ⟨s ⊔ t, X ∩ X', Set.subset_inter l l', m.inter m', under_le le_sup_left (by rw [Set.inter_comm, ← only_only m' m]; exact only_mem h m'),
    under_le le_sup_right (only_only (φ := ψ) m m' ▸ only_mem k m)⟩

theorem add (h : φ.IsBoundedByPow Z Y w) (k : ψ.IsBoundedByPow Z Y w) : (φ + ψ).IsBoundedByPow Z Y w := fun _ p => by
  obtain ⟨s, X, l, m, h, k⟩ := h.both k p; exact ⟨s, X, l, m, by rw [map_add]; exact add_mem h k⟩

theorem neg (h : φ.IsBoundedByPow Z Y w) : (-φ).IsBoundedByPow Z Y w := by simpa only [IsBoundedByPow, map_neg, neg_mem_iff] using h
theorem sub (h : φ.IsBoundedByPow Z Y w) (k : ψ.IsBoundedByPow Z Y w) : (φ - ψ).IsBoundedByPow Z Y w := sub_eq_add_neg φ ψ ▸ h.add k.neg
theorem sum {t : Finset α} {φ : α → L.Fun} (h : ∀ j ∈ t, (φ j).IsBoundedByPow Z Y w) : (∑ j ∈ t, φ j).IsBoundedByPow Z Y w := t.sum_induction φ (·.IsBoundedByPow Z Y w) (fun _ _ => add) zero h

theorem either {U u} (h : φ.IsBoundedByPow Z Y v) (k : φ.IsBoundedByPow Z V w) (l : ∀ z ∈ U, z ∈ Y ∧ v z ≤ u z ∨ z ∈ V ∧ w z ≤ u z) : φ.IsBoundedByPow Z U u := fun ε p => by
  obtain ⟨s, X, a, m, h, k⟩ := h.both k p
  refine ⟨s, X, a, m, span_mono (fun _ => .of_forall fun i f h _ _ z m => ?_)
    (mem_span_inf (Λ := fun _ => below _ _ _) (M := fun _ => below _ _ _) h k (isWide_below ⟨ε, p, by simp⟩))⟩
  obtain ⟨m, l⟩ | ⟨m, l⟩ := l z m <;> grw [← l]
  exacts [h.1 z m, h.2 z m]

theorem union (h : φ.IsBoundedByPow Z Y w) (k : φ.IsBoundedByPow Z V w) : φ.IsBoundedByPow Z (Y ∪ V) w := h.either k (by simp)
theorem inf (h : φ.IsBoundedByPow Z Y v) (k : φ.IsBoundedByPow Z Y w) : φ.IsBoundedByPow Z Y (v ⊓ w) := h.either k (by simp +contextual [le_total])

theorem union_left (h : φ.IsBoundedByPow Z Y w) (k : φ.IsBoundedByPow Z' Y w) : φ.IsBoundedByPow (Z ∪ Z') Y w := fun ε p => by
  obtain ⟨⟨s, X, l, m, h⟩, t, X', l', m', k⟩ := And.intro (h ε p) (k ε p)
  refine ⟨s ⊔ t, _, by grind, m.union (m.compl.inter m'), ?_⟩
  rw [only_union m (m.compl.inter m') (disjoint_compl_right.mono_right Set.inter_subset_left), only_inter m.compl m']
  exact add_mem (under_le le_sup_left h) (only_mem (under_le le_sup_right k) m.compl)

theorem smul (h : φ.IsBoundedByPow Z Y w) (x : Bop K) : (op x • φ).IsBoundedByPow Z Y (‖x‖₊ * w ·) := fun ε p => by
  obtain ⟨δ, p, e⟩ := exists_pos_mul_lt p ‖x‖₊
  obtain ⟨s, X, l, m, h⟩ := h δ p
  exact ⟨s, X, l, m, (L.only X).map_smul .. ▸ under_mono le_rfl subset_rfl (by simp [mul_add, e.le]) (smul_mem_under h x)⟩

theorem left (h : φ.IsBoundedByPow Z Y w) {c : Bop K} (o : c.On L.sitesᶜ) : (L.left c φ).IsBoundedByPow Z Y (‖c‖₊ * w ·) := fun ε p => by
  obtain ⟨δ, p, e⟩ := exists_pos_mul_lt p ‖c‖₊
  obtain ⟨s, X, l, m, h⟩ := h δ p
  refine ⟨s, X, l, m, ?_⟩
  rw [← Module.End.mul_apply, ← (commute_left_only o m).eq]
  exact map_mem (L.left c) h fun f a b => left_ofRow o ▸ under_mono le_rfl subset_rfl (by simp [mul_add, e.le]) (smul_mem_under (ofRow_mem a b) c)

theorem act (h : φ.IsBoundedByPow Z Y w) (γ) : (L.act γ φ).IsBoundedByPow (L.toG γ • Z) (L.toSL γ • Y) fun z => w ((L.toSL γ)⁻¹ • z) := fun ε p => by
  obtain ⟨s, X, l, m, h⟩ := h ε p
  obtain ⟨t, h⟩ := (eventually_act_mem h γ).exists
  refine ⟨t, _, Set.smul_set_mono l, L.measurable_smul m _, ?_⟩
  rw [← Module.End.mul_apply, ← act_only γ m]
  exact h _ fun i f h c _ z m => by simpa using h _ (Set.mem_smul_set_iff_inv_smul_mem.1 m)

theorem mul (h : φ.IsBoundedByPow Z Y w) {f : σ → Pt n → Cl} (r : IsRow s fun i (_ : Unit) => f i) (l : ∀ᶠ i in σ.𝒰, ∀ z ∈ Y, ‖f i z‖₊ ≤ v z ^ σ.N i) :
    (L.mul f φ).IsBoundedByPow Z Y (v * w) := fun ε p => by
  obtain ⟨C, b⟩ := r.bdd
  obtain ⟨δ, p, e⟩ := exists_pos_mul_lt p C
  obtain ⟨t, X, a, m, h⟩ := h δ p
  refine ⟨s ⊔ t, X, a, m, ?_⟩
  rw [← Module.End.mul_apply, (commute_only_mul m r).eq]
  refine span_mono (fun _ => ?_) (mul_mem_span (under_le le_sup_right h) (r.mono le_sup_left))
  filter_upwards [l, b] with i l b; rintro _ ⟨g, h, rfl⟩ - - z m
  have : ‖f i z‖₊ ≤ min (v z) C ^ σ.N i := min_rec' (_ ≤ · ^ σ.N i) (l z m) (b () z)
  show ‖f i z * g z‖₊ ≤ (v z * w z + ε) ^ _; grw [nnnorm_mul, this, h z m, ← mul_pow, mul_add, ← e]; gcongr <;> simp

theorem transfer (h : φ.IsBoundedByPow Z Y v) (a : φ.Analytic Y) (k : ∀ ε > 0, ∃ δ > 0, ∀ s : Stage, ∀ᶠ N : ℕ in atTop, ∀ f, s.Analytic Y f →
    (∀ z ∈ Y, ‖f z‖₊ ≤ (v z + δ) ^ N) → ∀ z ∈ V, ‖f z‖₊ ≤ (w z + ε) ^ N) : φ.IsBoundedByPow Z V w := fun ε p => by
  obtain ⟨δ, p, k⟩ := k ε p
  obtain ⟨⟨s, X, l, m, h⟩, t, a⟩ := And.intro (h δ p) a
  exact ⟨s ⊔ t, X, l, m, span_mono (fun _ => (σ.tendsto_N.eventually (k (s ⊔ t))).mono fun _ k f h _ _ => k f h.1 h.2) <|
    mem_span_inf (Λ := fun _ => ⟨⟨⟨{f | (s ⊔ t).Analytic Y f}, Stage.Analytic.add⟩, Stage.Analytic.const (zero_mem _)⟩, fun c _ => (Stage.Analytic.const c.2.1).mul⟩)
      (M := fun _ => below _ _ _) (only_mem (span_analytic_le le_sup_right a) m) (under_le le_sup_left h) (isWide_below ⟨δ, p, by simp⟩)⟩

theorem mem_span (h : φ.IsBoundedByPow .univ Y w) (a : s.Fixes (· ∈ Y)) (b : s.Fixes (Y.indicator w)) {ε} (p : 0 < ε) (l : L.level ≤ s.2 := by assumption) :
    φ ∈ L.span s fun i => {f | ∀ z ∈ Y, ‖f z‖₊ ≤ (w z + ε) ^ σ.N i} := by
  obtain ⟨t, X, e, -, h⟩ := h _ (half_pos p)
  obtain ⟨D⟩ := exists_descent n (le_sup_left (a := s) (b := t))
  rw [Set.univ_subset_iff.1 e, only_univ] at h
  refine span_descend l le_sup_left D (fun C => ?_) (under_le le_sup_right h)
  filter_upwards [absorb σ D.C C (half_pos p)] with i k f h j u c _ z m
  simpa [add_assoc] using k _ (w z + ε / 2) (u z) (D.proj_le j fun τ y e => by
    have o : y ∈ Y := (a e).mp m
    rw [show w z = w y by simpa [m, o] using b e]; exact h y o)

theorem eq_zero (h : φ.IsBoundedByPow .univ .univ 0) : φ = 0 := ext fun q => by
  let s : Stage := (⊥, L.level)
  obtain ⟨T, t⟩ := exists_terms q 1 s
  choose _ C b using fun a => (L.pullTest a q).bdd s 1
  have (x : Bop K) : ‖L.test q (op x • φ)‖ ≤ T.sup C := by
    refine norm_map_le ((h.smul x).mem_span (s := s) (fun _ _ _ _ => rfl) (fun _ _ _ _ => by simp) one_pos le_rfl) _ fun f r m => ?_
    refine (norm_mul_le_of_le (?_ : ‖L.test q (L.raw 1 f)‖ ≤ _) norm_cut).trans (mul_one _).le
    rw [(hasSum_test_labelledRow r 1 q).unique (hasSum_sum_of_ne_finset_zero (t f r))]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (T.sup C).2 fun a i => ?_
    split; swap; · simp
    refine (norm_mul_le_of_le (L.label.norm_move a) ?_).trans (one_mul _).le
    rw [← pair_pullTest]; refine SteinbergRankThree.norm_ordOp_le _ (T.sup C).2 ?_
    filter_upwards [b a, r.1, m] with _ b r m u v using ((b _ ⟨r v, by simpa using m v⟩ u).2.trans (pow_le_pow_left' (T.le_sup i) _) :)
  rw [map_zero, ← nnnorm_eq_zero, ← le_zero_iff]; refine le_of_forall_gt fun ε p => ?_
  obtain ⟨δ, p, l⟩ := exists_pos_mul_lt p (T.sup C)
  exact lt_of_le_of_lt (norm_le_of_mul p (fun x _ => this x) σ) l

end IsBoundedByPow

theorem le_only (m : MeasurableSet Z') : (L.only Z' φ).IsBoundedByPow Z Y w ↔ φ.IsBoundedByPow (Z ∩ Z') Y w := forall₂_congr fun _ _ => exists_congr fun _ =>
  ⟨fun ⟨X, l, k, h⟩ => ⟨_, Set.inter_subset_inter_left _ l, k.inter m, only_only (φ := φ) k m ▸ h⟩, fun ⟨X, l, k, h⟩ => ⟨_, by grind, k.union m.compl, by
    rw [only_only (k.union m.compl) m, show (X ∪ Z'ᶜ) ∩ Z' = Z' ∩ X by grind, ← only_only m k]; exact only_mem h m⟩⟩

theorem IsBoundedByPow.only (h : φ.IsBoundedByPow Z Y w) (m : MeasurableSet Z') : (L.only Z' φ).IsBoundedByPow Z Y w := (le_only m).2 (h.mono (by grind) subset_rfl (by simp))

theorem IsBoundedByPow.read {r : ℝ≥0} (h : φ.IsBoundedByPow Z Y (r * w ·)) (m : MeasurableSet Z) (a : s.Fixes (· ∈ Y)) (b : s.Fixes (Y.indicator w)) (p : ∃ c > 0, ∀ z ∈ Y, c ≤ w z)
    (l : L.level ≤ s.2) (t : IsTest s q) (k : ∀ᶠ i in σ.𝒰, ∀ f ∈ s.bdd n, (∀ z ∈ Y, ‖f z‖₊ ≤ w z ^ σ.N i) → ∀ u, ‖q i f u‖₊ ≤ 1) :
    ‖L.cut s.2 Z * L.read s q φ‖ ≤ r := by
  obtain ⟨c, o, p⟩ := p
  refine le_of_forall_pos_le_add fun ε e => ?_
  lift ε to ℝ≥0 using e.le
  have z : 0 < r + ε := add_pos_of_nonneg_of_pos zero_le e
  refine (norm_le_of_mul z (fun x u => ?_) σ).trans (one_mul _).le
  have := ((le_only m).2 ((Set.univ_inter Z).symm ▸ h)).mem_span a (fun _ _ _ h => by simp only [Set.indicator_const_mul, b h]) (mul_pos e o)
  rw [← read_only m]; refine (congrArg norm ((L.read s q).map_smul (op x) _)).ge.trans <| norm_read_le (r := 1)
    (under_mono (w := w) le_rfl subset_rfl (fun y m => ?_) (smul_mem_under this x)) t (k.mono fun _ k f a b => by simpa using k f b a)
  grw [u, p y m, ← add_mul, inv_mul_cancel_left₀ z.ne']

theorem exists_denominatorInv {J : Type} [Finite J] (S : J → L.Fun) (m : MeasurableSet Z) (p : ∃ c > 0, ∀ z ∈ Y, c ≤ w z) (l : L.level ≤ s.2) :
    ∃ (k : ℕ) (q : Fin k → _), (∀ j, IsTest s (q j) ∧ ∀ᶠ i in σ.𝒰, ∀ f, (∀ z ∈ Y, ‖f z‖₊ ≤ w z ^ σ.N i) → ∀ u, ‖q j i f u‖₊ ≤ 1) ∧
      ∀ φ ∈ Submodule.span (Bop K)ᵐᵒᵖ (.range S), ∀ r > (0 : ℝ≥0), (∀ j, ‖L.cut s.2 Z * L.read s (q j) φ‖ ≤ r) → φ.IsBoundedByPow Z Y (r * w ·) := by
  choose I _ f x h e using fun j => mem_span_iff.1 (mem_span_univ (S j) l)
  obtain ⟨k, ⟨E⟩⟩ := Finite.exists_equiv_fin (Σ j, I j)
  let g a := Sigma.uncurry f (E.symm a)
  obtain ⟨q, t, b⟩ := exists_tests_of_isWide (f := g) (fun _ => (h ..).1) (isWide_below p)
  refine ⟨k, q, t, fun φ i r p l => ?_⟩
  have : φ ∈ L.span s (hull s g ·) := by
    refine Submodule.span_induction ?_ (zero_mem _) (fun _ _ _ _ => add_mem) (fun x φ _ h => ?_) i
    · rintro _ ⟨j, rfl⟩
      exact mem_span_iff.2 ⟨_, _, _, _, fun a => ⟨(h ..).1, .of_forall fun i u => by
        have := mem_hull (s := s) g (E ⟨j, a⟩) i u; rwa [show g (E ⟨j, a⟩) = f j a from congrArg (Sigma.uncurry f) (E.symm_apply_apply _)] at this, (h ..).2.2⟩, e j⟩
    obtain ⟨c, g⟩ := exists_gauge σ (r := ‖x.unop‖₊ + 1) (by positivity)
    refine span_mono (fun _ => .of_forall fun i => ?_) (smul_mem_smul (x := x.unop) h g (by simp))
    rintro _ ⟨f, h, rfl⟩ - -; exact Submodule.smul_mem (R := s.1.field) _ ⟨_, g.mem i _⟩ h
  obtain ⟨c, g⟩ := exists_gauge σ p
  refine Set.univ_inter Z ▸ (le_only m).1 (le_of_mem_span (span_mono (fun _ => .of_forall fun i f h _ _ z m => ?_)
    (b _ _ le_rfl g.ord_inv (fun i => inv_mem (g.mem i _)) _ (only_mem this m) fun j => g.norm_inv_mul (read_only (φ := φ) m ▸ l j))))
  grw [mul_pow, ← g.le i]; simpa [inv_mul_le_iff₀ (nnnorm_pos.2 (g.ne i))] using h.2 z m

theorem exists_matrix {J : Type} [Fintype J] (S : J → L.Fun) (m : MeasurableSet Z) (a : s.Fixes (· ∈ Y)) (b : s.Fixes (Y.indicator w)) (p : ∃ c > 0, ∀ z ∈ Y, c ≤ w z) :
    ∃ (k : ℕ) (a : Matrix (Fin k) J (Bop K)), ∀ x, ∀ r > (0 : ℝ≥0), (∑ j, op (x j) • S j).IsBoundedByPow Z Y (r * w ·) ↔ ∀ i, ‖a.mulVec x i‖ ≤ r := by
  obtain ⟨t, l, u⟩ := (L.eventually_level.and (eventually_ge_atTop s)).exists
  obtain ⟨k, q, h, e⟩ := exists_denominatorInv S m p l
  refine ⟨k, .of fun i j => L.cut t.2 Z * L.read t (q i) (S j), fun x r o => ?_⟩
  simpa [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] using Iff.intro (fun k i => IsBoundedByPow.read k m (a.mono u) (b.mono u) p l (h i).1 ((h i).2.mono fun _ h f _ => h f))
    (e (∑ j, op (x j) • S j) ((Submodule.mem_span_range_iff_exists_fun _).2 ⟨_, rfl⟩) r o)

namespace Analytic

theorem zero : (0 : L.Fun).Analytic Y := ⟨⊥, zero_mem _⟩
theorem subset (h : φ.Analytic Y) (l : V ⊆ Y) : φ.Analytic V := h.imp fun _ h => span_mono (fun _ => .of_forall fun _ _ h _ _ => Stage.Analytic.subset h l) h

theorem add (h : φ.Analytic Y) (k : ψ.Analytic Y) : (φ + ψ).Analytic Y :=
  let ⟨⟨s, h⟩, t, k⟩ := And.intro h k; ⟨s ⊔ t, add_mem (span_analytic_le le_sup_left h) (span_analytic_le le_sup_right k)⟩

theorem neg (h : φ.Analytic Y) : (-φ).Analytic Y := h.imp fun _ => neg_mem
theorem sub (h : φ.Analytic Y) (k : ψ.Analytic Y) : (φ - ψ).Analytic Y := sub_eq_add_neg φ ψ ▸ h.add k.neg
theorem sum {t : Finset α} {φ : α → L.Fun} (h : ∀ j ∈ t, (φ j).Analytic Y) : (∑ j ∈ t, φ j).Analytic Y := t.sum_induction φ (·.Analytic Y) (fun _ _ => add) zero h

theorem smul (h : φ.Analytic Y) (x : Bop K) : (op x • φ).Analytic Y := h.imp fun _ h => by
  obtain ⟨c, g⟩ := exists_gauge σ (r := ‖x‖₊ + 1) (by positivity)
  refine span_mono (fun _ => .of_forall fun i => ?_) (smul_mem_smul h g (by simp))
  rintro _ ⟨f, h, rfl⟩ - -; exact (Stage.Analytic.const (g.mem i _)).mul h

theorem only (h : φ.Analytic Y) (m : MeasurableSet Z) : (L.only Z φ).Analytic Y := h.imp fun _ h => only_mem h m

theorem act (h : φ.Analytic Y) (γ) : (L.act γ φ).Analytic (L.toSL γ • Y) := by
  obtain ⟨s, h⟩ := h
  obtain ⟨t, k⟩ := s.exists_comp (L.toSL γ)⁻¹.1 1
  simp only [Shtuka.translate_one] at k
  exact ((eventually_act_mem h γ).and (eventually_ge_atTop t)).exists.imp fun _ h => h.1 _ fun _ f a _ m =>
    (Stage.analytic_mono m).mul (((k Y f a).mono h.2).subset fun _ => Set.mem_smul_set_iff_inv_smul_mem.1)

theorem mem_span (h : φ.Analytic Y) (a : s.Fixes (· ∈ Y)) (l : L.level ≤ s.2 := by assumption) : φ ∈ L.span s fun _ => {f | s.Analytic Y f} :=
  h.elim fun _ h => (exists_descent n le_sup_left).elim fun D => span_descend l le_sup_left D
    (fun _ => .of_forall fun _ _ h j _ _ m => (Stage.analytic_mono m).mul (D.analytic a h j)) (span_analytic_le le_sup_right h)

theorem left (h : φ.Analytic Y) {c : Bop K} (o : c.On L.sitesᶜ) : (L.left c φ).Analytic Y := h.elim fun _ h =>
  span_induction h (by simpa using zero) (fun _ _ => by simpa using add) fun _ x a b _ => by simpa [left_ofRow o] using ((analytic_ofRow a b).smul c).smul x

theorem mul {F : σ → Pt n → Cl} (h : φ.Analytic Y) (r : IsRow s fun i (_ : Unit) => F i) (a : ∀ᶠ i in σ.𝒰, s.Analytic Y (F i)) : (L.mul F φ).Analytic Y :=
  h.elim fun t h => ⟨s ⊔ t, mem_span_mono (mul_mem_span (span_analytic_le le_sup_right h) (r.mono le_sup_left)) <|
    a.mono fun _ a => Set.forall_mem_image.2 fun _ => (a.mono le_sup_left).mul⟩

end Analytic
end Fun
end SteinbergForms.Leaf.Setting
