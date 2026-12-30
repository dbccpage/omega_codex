import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Cells.SubquotientBrackets

noncomputable section

namespace FormsAsCovers.Summit.Prime.Inner.Folding.Deep
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Labels Filter Topology Maass
open GaussianFoundations.TestsBoundedBy (even odd)
open Ground.Cell (limit)
open Generic (Scale reach)

local notation "late" => hyperfilter ℕ

variable {B : Ground} {P ν : Type} [Grand.Limit.Divisors P] {d : ℕ} [NeZero d] [Width d] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} [Fintype ν] [DecidableEq ν]
  {𝔸 : ν → Window 𝕐 H d} {R : Inner 𝕐 H A} {h : B.SplitsAt tripleUltrafilter} {g : ν → Deg H} {F : R.Folding fun l : Finset (Fin (d + 1)) × ν => g l.2 + l.1.card • (𝔸 l.2).h} {p : R.Poles h}
  {D : Scale ℕ (𝕐.all.rich H)} {S : F.Deep p D} {c c' : B.Cell tripleUltrafilter} {X Y Z : c.Sub} {X' Y' : c'.Sub} {T U : Set Site} {a : ℕ → ℝ} {r : ℝ} [Generic.HasStandard (𝕐.all.axes H)]
  [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)]

variable (d) in
abbrev tupleTestConstant : ℝ := |(Scale.slack d + 6 * reach d ^ 2) * width d| * (d + 2)

variable (x : S.tuple.IsTrue c X) (y : S.tuple.IsTrue c Y) (l : X ≤ Y)

section
variable (mem : ∀ m, a m ∈ Set.Icc 0 1) (lim : Tendsto a late (𝓝 r))
include x y l mem lim

set_option maxHeartbeats 800000 in
theorem alike (x' : S.tuple.IsTrue c' X') (y' : S.tuple.IsTrue c' Y') (l' : X' ≤ Y') (u : U.Countable) (out : Disjoint B.sites U) (flaw : S.tuple.cellKoszulLength c X Y = r * S.tuple.cellKoszulLength c' X' Y')
    (same : ∀ᶠ m in late, ∀ ⦃α β : Type⦄ [Fintype α] [Fintype β] (M : Matrix α β (Op A.L)) ⦃T e f e' f'⦄, T.Countable → (∀ i j, M i j ∈ S.tuple.ops ∧ Lies Uᶜ (M i j)) → U ⊆ T →
      (e * e = e ∧ Op.range e = X m ∧ Lies (.range odd ∪ even '' (B.rows ∪ T)) e) → (f * f = f ∧ Op.range f = Y m ∧ Lies (.range odd ∪ even '' (B.rows ∪ T)) f) →
      (e' * e' = e' ∧ Op.range e' = X' m ∧ Lies (.range odd ∪ even '' (B.rows ∪ T)) e') → (f' * f' = f' ∧ Op.range f' = Y' m ∧ Lies (.range odd ∪ even '' (B.rows ∪ T)) f') →
      QuaternionForms.Mx.rk (M.map fun z => (1 - e) * c.loc m (A.ι z) * f) = a m * QuaternionForms.Mx.rk (M.map fun z => (1 - e') * c'.loc m (A.ι z) * f')) (s) :
    |S.σ s c X Y - r * S.σ s c' X' Y'| ≤ tupleTestConstant d * S.tuple.cellKoszulLength c X Y := by
  refine le_mul_of_gt (fun η (o : _ < η) => ?_)
  have one := flawed x y l o; have two := flawed x' y' l' (lt_add_of_pos_right _ (half_pos (sub_pos.2 o)))
  let C (k : Bool) : B.Cell tripleUltrafilter := Bool.rec c' c k
  have := D.alike (R := fun k m => (Op ((C k).Λ m).L)ᵐᵒᵖ) (M := fun k => S.module (C k)) (fun k => S.reading (C k)) (η := (d + 2) * η)
    (X := fun k => S.sub (c := C k) (Bool.rec X' X k)) (Y := fun k => S.sub (c := C k) (Bool.rec Y' Y k)) (c := fun k => Bool.rec (fun m => ⟨a m, (mem m).1⟩) 1 k) (x := fun k => Bool.rec r 1 k)
    (e := fun k => (d + 2) * Bool.rec (motive := fun _ => ℝ) (S.tuple.cellKoszulLength c' X' Y' + (η - S.tuple.cellKoszulLength c X Y) / 2) η k) (Bool.rec ⟨steady x', steady y', two⟩ ⟨steady x, steady y, one⟩)
    (Bool.rec (S.filter ▸ lim) tendsto_const_nhds) ?_ ?_ s
  · refine (one_mul (S.σ s c X Y) ▸ this).trans ?_
    rw [tupleTestConstant, mul_assoc |_|]; exact mul_le_mul_of_nonneg_right (le_abs_self _) one.1.le
  · rw [S.filter]
    filter_upwards [(lim.mul_const (S.tuple.cellKoszulLength c' X' Y')).eventually_le_const (lt_add_of_pos_right _ (half_pos (sub_pos.2 o)))] with m k
    refine Bool.rec ⟨(mem m).2, (mul_left_comm ..).trans_le (mul_le_mul_of_nonneg_left (show a m * (_ + _) ≤ η by nlinarith [(mem m).2]) (by positivity))⟩ (by simp)
  obtain ⟨⟨T₁, a₁, b₁, s₁, -⟩, ⟨T₂, a₂, b₂, s₂, -⟩, ⟨T₃, a₃, b₃, s₃, -⟩, T₄, a₄, b₄, s₄, -⟩ := And.intro x (And.intro y (And.intro x' y'))
  obtain ⟨T, few, far, sub, l₁, l₂, l₃, l₄⟩ : ∃ T : Set Site, T.Countable ∧ Disjoint B.sites T ∧ U ⊆ T ∧ T₁ ⊆ T ∧ T₂ ⊆ T ∧ T₃ ⊆ T ∧ T₄ ⊆ T :=
    ⟨_, u.union (a₁.union (a₂.union (a₃.union a₄))), out.union_right (b₁.union_right (b₂.union_right (b₃.union_right b₄))), by simp only [← Set.union_subset_iff, subset_rfl]⟩
  refine (same.filter_mono (congrArg _ S.filter).le).mono fun m same α β _ _ i j t k => ?_
  obtain ⟨M, ops, rank⟩ := F.exists_ranks p (fun q => S.reaches m _ (i q).2) (fun q => S.reaches m _ (j q).2) (Weak.Cone.mem_up <| k · ·) few (far.mono_left Set.subset_union_left)
  have get {c : B.Cell tripleUltrafilter} {X : c.Sub} {V} (s : c.IsSub (B.rows ∪ V) X) (l : V ⊆ T) := exists_proj ((s.mono (Set.union_subset_union_right B.rows l)).lies m)
  obtain ⟨⟨e, p₁⟩, ⟨f, p₂⟩, ⟨e', p₃⟩, f', p₄⟩ := And.intro (get s₁ l₁) (And.intro (get s₂ l₂) (And.intro (get s₃ l₃) (get s₄ l₄)))
  have v := rank (kept x p₁.1 p₁.2.1) (kept y p₂.1 p₂.2.1) p₁.1 p₁.2.2 p₂.2.2; have w := rank (kept x' p₃.1 p₃.2.1) (kept y' p₄.1 p₄.2.1) p₃.1 p₃.2.2 p₄.2.2
  rw [← F.parts_eq p p₁.1 p₁.2.1, ← F.parts_eq p p₂.1 p₂.2.1, ← gauge_eq, same M few (fun i j => (ops i j).imp_right (·.mono (Set.compl_subset_compl.2 sub))) sub p₁ p₂ p₃ p₄] at v
  rw [← F.parts_eq p p₃.1 p₃.2.1, ← F.parts_eq p p₄.1 p₄.2.1, ← gauge_eq] at w
  have cv (a : Generic.window (D.κ m) (D.h m) (reach d)) : Grand.Limit.IsConvex a.1.1 := by
    obtain ⟨_, n, one, rfl | ⟨z, o, rfl⟩⟩ := a <;> have := (convex P).Convex.nsmul_mem (D.ample m).nef n
    · exact this
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.1 one).1
    exact (congrArg (· ∈ (𝕐.all.rich H).nef) (by rw [succ_nsmul, add_sub_assoc] : (n + 1) • D.h m - z.g = n • D.h m + (D.h m - z.g))).mpr
      (add_mem (nsmul_mem (D.ample m).nef n) (S.tiny m z o))
  rw [gauge_eq, ← Weak.Cone.rank_shift S.cv (cv <| i ·) (cv <| j ·) k, ← gauge_eq] at v w
  refine ⟨_, ENNReal.ofReal_ne_top, Bool.rec ?_ ((one_mul _).trans v)⟩
  rw [ENNReal.ofReal_mul (mem m).1, ← w, ENNReal.ofReal_eq_coe_nnreal (mem m).1]; rfl

theorem alike_space {z} (k : S.tuple.IsKernel T z) (u : U.Countable) (out : Disjoint B.sites U)
    (same : ∀ᶠ m in late, ∀ ⦃w⦄, B.IsLocal w → Lies Uᶜ w → Keeps (c.loc m w) (c.space (A.ι z) m) → exc (img (c.loc m w) (Y m)) (X m) = a m * rk (img (c'.loc m w) (c'.space (A.ι z) m))) (s) :
    |S.σ s c X Y - r * S.σ s c' ⊥ (c'.space (A.ι z))| ≤ tupleTestConstant d * (S.tuple.err z.ker * r) ∧ 0 ≤ S.tuple.err z.ker * r := by
  have le : irregularity S.tuple.d ⊥ z.ker * r ≤ S.tuple.err z.ker * r := mul_le_mul_of_nonneg_right le_sup_left (ge_of_tendsto' lim (mem · |>.1))
  refine And.imp (le_trans · (mul_le_mul_of_nonneg_left le (by positivity))) (le_trans · le) ?_
  have true (c : B.Cell tripleUltrafilter) : S.tuple.IsTrue c (c.space (A.ι z)) := c.part_ker z ▸ Tuple.IsSub.isTrue h ⟨_, k.isSubOn⟩
  have flaw : S.tuple.cellKoszulLength c X Y = r * S.tuple.cellKoszulLength c' ⊥ (c'.space (A.ι z)) := tendsto_nhds_unique_of_eventuallyEq (S.tuple.tendsto_irregularity_cellKoszulLength ..) (lim.mul (S.tuple.tendsto_irregularity_cellKoszulLength ..)) <| same.mono fun m e => by
    have one (c : B.Cell tripleUltrafilter) : c.loc m 1 = 1 := (h.loc c m).map_one
    have := e h.ring.one_mem (.of_fixed smul_one) (by simp [one, Keeps])
    simp only [one, img_one, excess_of_ge₂ (l m)] at this
    simp [irregularity, this, e (S.tuple.isLocal S.tuple.d_mem) (A.ι.lies_iff.2 (S.tuple.d_lies.mono out.subset_compl_right)) (keeps_d (true c) m)]; ring
  rw [show irregularity S.tuple.d ⊥ z.ker * r = S.tuple.cellKoszulLength c X Y by rw [flaw, Tuple.cellKoszulLength, ← c'.part_ker, c'.limit_part h, show limit (⊥ : c'.Sub) = ⊥ from ultralimit_bot .., Tuple.irregularity_emb', mul_comm]]
  refine ⟨alike x y l mem lim .bot (true c') bot_le (u.union k.1) (out.union_right k.2) flaw (same.mono fun m same α β _ _ M V e f e' f' v ops sub p₁ p₂ p₃ p₄ => ?_) s, tuple_koszulLength_nonneg x y l⟩
  obtain ⟨n, w, loc, off, fold⟩ := h.exists_fold (T := U) (x := M.map A.ι) (fun i j => ⟨S.tuple.isLocal (ops i j).1, A.ι.lies_iff.2 ((ops i j).2.mono (by simp))⟩)
    ((B.countable.mono Set.subset_union_left).union v) (Set.subset_union_of_subset_right (Set.subset_union_left.trans sub) _)
  refine (fold c m ((lying _ _).sub_mem (one_mem _) p₁.2.2) p₂.2.2).trans (.trans ?_ (congrArg _ (fold c' m ((lying _ _).sub_mem (one_mem _) p₃.2.2) p₄.2.2).symm))
  rw [mul_assoc, mul_assoc, norm_one_sub_mul_eq_excess p₁.1, norm_one_sub_mul_eq_excess p₃.1, ← img_range, ← img_range, p₁.2.1, p₂.2.1, p₃.2.1, p₄.2.1, same loc off ?_]
  · simp [mul_left_comm]
  obtain ⟨q, i, range, on⟩ := exists_proj (((c.isSub_space ((B.countable.mono Set.subset_union_left).union k.1) (A.ι.lies_iff.2 k.lies)).mono
    (Set.union_subset_union_right B.rows (Set.subset_union_right.trans sub))).lies m)
  have iff w : (1 - q) * w * q = 0 ↔ Keeps w (c.space (A.ι z) m) := by rw [← norm_eq_zero, mul_assoc, norm_one_sub_mul_eq_excess i, ← img_range, range, excess_eq_zero₂]; rfl
  have := fold c m ((lying _ _).sub_mem (one_mem _) on) on
  rw [QuaternionForms.Mx.rk_eq_zero.2 (show (M.map A.ι).map ((1 - q) * c.loc m · * q) = 0 from Matrix.ext fun i j => (iff _).2 (let ⟨_, e⟩ := keeps_ker.1 (k.keeps _ (ops i j).1 ((ops i j).2.mono (by simp)))
    (S.tuple.isLocal (ops i j).1).keeps_space h (by simpa only [map_mul] using congrArg A.ι e) m))] at this
  exact (iff _).1 (norm_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left (by positivity)))

end

include x y l in
theorem tuple_koszulLength_triangle (k : Y ≤ Z) : S.tuple.cellKoszulLength c X Z ≤ S.tuple.cellKoszulLength c X Y + S.tuple.cellKoszulLength c Y Z :=
  le_of_tendsto_of_tendsto' (S.tuple.tendsto_irregularity_cellKoszulLength ..) ((S.tuple.tendsto_irregularity_cellKoszulLength ..).add (S.tuple.tendsto_irregularity_cellKoszulLength ..)) fun m => by
    have := excess_mono₃ (le_refl (img (c.loc m (A.ι S.tuple.d)) (Z m))) (sup_le (keeps_d y m) (l m))
    simp only [irregularity, exc, ← sup_assoc, sup_eq_left.2 (img_mono (k m))] at this ⊢; linarith

theorem tuple_koszulLength_le_add_dist (V : Tuple A) (X Y X' Y' : c.Sub) : V.cellKoszulLength c X Y ≤ V.cellKoszulLength c X' Y' + 3 * (dist (limit X) (limit X') + dist (limit Y) (limit Y')) := by
  simp only [Tuple.cellKoszulLength, irregularity, dist_eq_excess_add_excess]
  generalize limit X = X, limit Y = Y, limit X' = X', limit Y' = Y', c.lim A V.d = a
  linarith [excess_triangle₄ (img a Y') (img a Y) X', excess_triangle₄ (img a Y) X X', Stable.exc_img_img_le a Y' Y, rk_le_rk_add_excess Y Y', rk_le_rk_add_excess X' X, exc_nonneg X X', exc_nonneg X' X,
    exc_nonneg Y Y', exc_nonneg Y' Y]

theorem scaled {u v e : ℝ} (k : |u - r * v| ≤ tupleTestConstant d * e ∧ 0 ≤ e) : |-u / unit d - r * (-v / unit d)| ≤ price d * e := by
  rw [show -u / unit d - r * (-v / unit d) = -(u - r * v) / unit d by ring, abs_div, abs_neg, abs_of_pos unit_pos, price, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (k.1.trans (mul_le_mul_of_nonneg_right (by rw [add_right_comm]; exact le_add_of_nonneg_left (by positivity)) k.2)) unit_pos.le

variable (S) in
set_option maxHeartbeats 600000 in
def test : S.tuple.Test (price d) :=
  have pos := unit_pos (d := d)
  have near {c : B.Cell tripleUltrafilter} {X Y X' Y'} (x : S.tuple.IsTrue c X) (y : S.tuple.IsTrue c Y) (x' : S.tuple.IsTrue c X') (y' : S.tuple.IsTrue c Y') :
      |S.σ (-1) c X Y - S.σ (-1) c X' Y'| ≤ unit d * (dist (limit X) (limit X') + dist (limit Y) (limit Y')) :=
    (near x y x' y' _).trans (by gcongr; rw [unit, add_assoc]; exact le_add_of_nonneg_right (by positivity))
  have add s {c : B.Cell tripleUltrafilter} {X Y Z} (x : S.tuple.IsTrue c X) (y : S.tuple.IsTrue c Y) (z : S.tuple.IsTrue c Z) (l : X ≤ Y) (k : Y ≤ Z) : S.σ s c X Z ≤ S.σ s c X Y + S.σ s c Y Z :=
    (S.reading c).add (D.extends_bracket _ s).1 (steady x) (steady y) (steady z) (S.sub_mono l) (S.sub_mono k)
  { t := fun c X Y => -S.σ (-1) c X Y / unit d
    bound := fun {c X Y} x y l => by
      have := near x y x x
      rwa [show S.σ (-1) c X X = 0 from (S.reading c).zero _ (D.extends_bracket _ _).1, dist_self, dist_comm, dist_of_le (show limit X ≤ limit Y from ultralimit_mono₄ (by first | exact l | exact .of_forall l)), sub_zero, zero_add, ← div_le_iff₀' pos,
        ← abs_of_pos pos, ← abs_neg, ← abs_div] at this
    near := fun x y x' y' _ _ => by rw [div_add' _ _ _ pos.ne']; gcongr; linarith [neg_le_of_abs_le (near x y x' y')]
    add := fun x y z l k => by rw [← add_div]; gcongr ?_ / _; linarith [add (-1) x y z l k]
    upper := fun c => by
      let u (X Y : c.Sub) := (S.σ 1 c X Y + 6 * reach d ^ 2 * width d * (d + 2) * S.tuple.cellKoszulLength c X Y) / unit d
      have short {X Y X' Y'} (x : S.tuple.IsTrue c X) (y : S.tuple.IsTrue c Y) (x' : S.tuple.IsTrue c X') (y' : S.tuple.IsTrue c Y') :
          u X Y ≤ u X' Y' + (dist (limit X) (limit X') + dist (limit Y) (limit Y')) := by
        simp only [u]; rw [div_add' _ _ _ pos.ne']; gcongr ?_ / _; grw [tuple_koszulLength_le_add_dist _ X Y X' Y', unit]
        linarith [le_of_abs_le (Deep.near x y x' y' 1), dist_nonneg (x := limit X) (y := limit X'), dist_nonneg (x := limit Y) (y := limit Y')]
      have each X₀ Y₀ : ∃ v, ∀ {X Y}, S.tuple.IsTrue c X → S.tuple.IsTrue c Y → limit X = X₀ → limit Y = Y₀ → v = u X Y := by
        by_contra! no
        obtain ⟨X, Y, x, y, rfl, rfl, -⟩ := no 0
        obtain ⟨X', Y', x', y', e, f, n⟩ := no (u X Y)
        exact n (le_antisymm (by simpa only [e, f, dist_self, add_zero] using short x y x' y') (by simpa only [e, f, dist_self, add_zero] using short x' y' x y))
      choose v e using each
      replace e {X Y} x y := @e _ _ X Y x y rfl rfl
      refine ⟨v, fun X Y x y l => ⟨?_, fun Z z k => ?_, fun X' Y' x' y' _ => by rw [e x y, e x' y']; exact short x y x' y'⟩⟩
      · have := abs_le.1 (close x y l); have z := tuple_koszulLength_nonneg x y l
        rw [e x y, ← sub_div, price, div_mul_eq_mul_div]
        exact ⟨div_nonneg (by linarith) pos.le, by gcongr ?_ / _; linarith [show 0 ≤ |(Scale.slack d + 6 * reach d ^ 2) * width d| * (d + 2) * S.tuple.cellKoszulLength c X Y by positivity]⟩
      · rw [e x y, e x z, e y z, ← add_div]; refine div_le_div_of_nonneg_right ?_ pos.le; grw [tuple_koszulLength_triangle x y l k]; linarith [add 1 x y z l k]
    iso := fun {c X Y} x y => by
      have := near₁ (x.lattice y).1 x y (x.lattice y).2 inf_le_right le_sup_left (-1)
      rw [show limit (X ⊔ Y) = limit X ⊔ limit Y from ultralimit_sup .., show limit (X ⊓ Y) = limit X ⊓ limit Y from ultralimit_inf .., excess_of_ge₂ inf_le_left, ← excess_eq_rank_sub_rank_inf₂,
        show exc (limit X ⊔ limit Y) (limit Y) = exc (limit X) (limit Y) by simp [exc], two_mul, sub_self, mul_zero, abs_nonpos_iff, sub_eq_zero] at this
      rw [this, sub_self, abs_zero]; exact mul_nonneg price_bracketErrorConstant_pos.le (tuple_koszulLength_nonneg y (x.lattice y).2 le_sup_right)
    piece := fun {c c' T U Z Z' z} k o far => by
      have out := far.mono_left Set.subset_union_left
      have top : S.tuple.IsTrue c (c.space (A.ι z)) := c.part_ker z ▸ Tuple.IsSub.isTrue h ⟨_, o.isSubOn⟩
      rw [mul_assoc]
      exact scaled (alike_space (top.lattice (.value k.1 out k.left)).1 (top.lattice (.value k.1 out k.right)).1 (inf_le_inf_left _ k.le) (a := fun m => exc (Z' m) (Z m))
        (fun _ => ⟨exc_nonneg .., (excess_le_rk₂ ..).trans (rk_le_one _)⟩) (((tendsto_rk_ultralimit _ Z').sub (tendsto_rk_ultralimit _ Z)).congr fun m => (excess_of_ge₂ (k.le m)).symm) o k.1 out
        (h.excess_piece_eq_mul_rk k (A.ι.lies_iff.2 (o.lies.mono ((Set.union_subset_union_left _ Set.subset_union_left).trans far.subset_compl_right)))) _)
    spectator := fun c T x y z o l e => by
      obtain ⟨U, sub, u, l⟩ := l.exists_countable
      have far := Set.subset_compl_iff_disjoint_left.1 sub; have out := far.mono_left Set.subset_union_left
      have v : S.tuple.IsKernel U z := ⟨u, out, l.mono Set.subset_union_right, fun a _ o => keeps_ker.2 ⟨_, Apart.commute ⟨U, l, o⟩⟩⟩
      have true {x : Op A.L} (k : S.tuple.IsSub x.ker) : S.tuple.IsTrue c (c.space (A.ι x)) := c.part_ker x ▸ k.isTrue h
      have both := ((true ⟨_, o.isSubOn⟩).lattice (true ⟨_, v.isSubOn⟩)).1
      have lim (x : Op A.L) : limit (c.space (A.ι x)) = c.emb A x.ker := c.part_ker x ▸ c.limit_part h _
      have := near .bot (true (x := y) (e ▸ (Tuple.IsSub.lattice ⟨_, o.isSubOn⟩ ⟨_, v.isSubOn⟩).1)) .bot both
      rw [show limit (c.space (A.ι x) ⊓ c.space (A.ι z)) = limit _ ⊓ limit _ from ultralimit_inf .., lim, lim, lim, e, show c.emb A (x.ker ⊓ z.ker) = c.emb A x.ker ⊓ c.emb A z.ker by simp, dist_self, dist_self, add_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at this
      rw [this, mul_assoc]
      refine scaled (alike_space .bot both bot_le (a := fun m => rk (c.space (A.ι z) m)) (fun _ => ⟨rk_nonneg _, rk_le_one _⟩)
        (by simpa [show ulim _ _ = _ from lim z, Op.rk_ker] using tendsto_rk_ultralimit late (c.space (A.ι z))) o u out (.of_forall fun m w loc off _ => ?_) _)
      simpa using h.rk_spectator c m loc u off (A.ι.lies_iff.2 (o.lies.mono ((Set.union_subset_union_left _ Set.subset_union_left).trans far.subset_compl_right))) (A.ι.lies_iff.2 l)
    twist := fun c π q γ X same x x' => by
      have flaw : S.tuple.cellKoszulLength ((c.twist γ).along π q) ⊥ X = S.tuple.cellKoszulLength (c.along π q) ⊥ X := congrArg (fun a => irregularity (ultralimitOperator a) _ _) (funext fun m => same m _ S.tuple.d_mem)
      simpa only [one_mul] using scaled (r := 1) ⟨flaw ▸ alike (c' := c.along π q) (a := fun _ => 1) (U := ∅) .bot x' bot_le (by simp) tendsto_const_nhds .bot x bot_le (by simp) (by simp)
        (flaw.trans (one_mul _).symm) (.of_forall fun m α β _ _ M _ e f e' f' _ ops _ p₁ p₂ p₃ p₄ => by
          have zero {e : Op (c.Λ m).L} (r : e.range = ⊥) : e = 0 := norm_eq_zero.1 (by rw [← Op.rk_range, r, rk_bot])
          have le {f f' : Op (c.Λ m).L} (N : Matrix α β (Op (c.Λ m).L)) : f' ∣ f → QuaternionForms.Mx.rk (N.map (· * f)) ≤ QuaternionForms.Mx.rk (N.map (· * f')) := by
            classical
            rintro ⟨t, rfl⟩; exact le_trans (le_of_eq (congrArg _ (by ext : 1; simp [mul_assoc]))) (QuaternionForms.Mx.rk_mul_le_left _ (Matrix.diagonal fun _ => t))
          rw [zero p₁.2.1, zero p₃.2.1, one_mul]
          exact .trans (congrArg _ (Matrix.ext fun i j => congrArg ((1 - 0) * · * f) (same m _ (ops i j).1)))
            ((le (M.map fun z => ((1 - 0) * (c.along π q).loc m (A.ι z) : Op ((c.along π q).Λ m).L)) (dvd_of_le p₄.1 (p₂.2.1.trans p₄.2.1.symm).le)).antisymm (le _ (dvd_of_le p₂.1 (p₄.2.1.trans p₂.2.1.symm).le)))) (-1),
        tuple_koszulLength_nonneg .bot x bot_le⟩ }

theorem test_apply (c X Y) : S.test.t c X Y = -S.σ (-1) c X Y / unit d := rfl

end FormsAsCovers.Summit.Prime.Inner.Folding.Deep
