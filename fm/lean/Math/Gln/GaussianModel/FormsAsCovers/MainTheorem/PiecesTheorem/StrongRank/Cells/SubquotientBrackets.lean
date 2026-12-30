import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Cells.GenericKernel
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Cells.BracketTest
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.RankAxioms

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Inner.Folding
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Finset Maass Matrix Summit.Prime.Strong Summit.Weak.Cone
open GaussianFoundations.TestsBoundedBy (even odd spare)
open Ground.Cell (limit)
open Generic (gap koszul)
open scoped ENNReal

local notation "Cvx" => Grand.Limit.IsConvex

variable {B : Ground} {P ν : Type} [Limit.Divisors P] {d N K W m : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} [Fintype ν] [DecidableEq ν]
  {𝔸 : ν → Window 𝕐 H d} {R Q : Inner 𝕐 H A} {h : B.SplitsAt tripleUltrafilter} {g : ν → Deg H} {F : Q.Folding fun l : Finset (Fin (d + 1)) × ν => g l.2 + #l.1 • (𝔸 l.2).h} {p : Q.Poles h}
  {f : 𝕐.C →ₒ B.E} {Θ : Ray 𝕐 H N} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {c : B.Cell tripleUltrafilter} {X Y Z X₁ Y₁ : c.Sub} {a : Deg H} {C l L ε : ℝ}

structure Term (F : Q.Folding fun l : Finset (Fin (d + 1)) × ν => g l.2 + #l.1 • (𝔸 l.2).h) (p : Q.Poles h) (R : Inner 𝕐 H A) (f : 𝕐.C →ₒ B.E) (Θ : Ray 𝕐 H N) (W : ℕ) where
  x : ν → Fin (d + 1) → Subring.center 𝕐.Ring
  val (k i) : 𝕐.all.value ((𝔸 k).x i) = x k i
  o : Deg H
  cv : Cvx o.1
  rows : ∀ n ∈ Icc 1 W, ∃ k, g k = n • Θ.𝔹.h + o ∧ 𝔸 k = .of Θ.𝔹
  poles : p.Mem Θ.Φ Θ.y ∧ p.Mem Θ.z 1 ∧ p.Mem (Θ.Φ - Θ.z) Θ.y
  ready : R.IsReady h f Θ
  π : R.Map Q
  site : Q.site = R.site
  full (c : B.Cell tripleUltrafilter) (m) {a : Deg H} : Cvx a.1 → Mx.rk (Q.on c m a a 1) ≤ Mx.rk ((π.app a).map (c.loc m <| A.ι ·))

theorem odd_hide {x} (loc : B.IsLocal x) (l : Lies B.rows x) : Lies (.range odd) (Q.hide (c.loc m x)) := by
  rw [Q.hide_eq (Weak.lies_of_spare (B.countable.mono Set.subset_union_left) fun g f => (loc.loc_smul g).symm.trans (congrArg (c.loc m) (l.fixed f)))]; exact lies_range_odd_oddEmbedding _

theorem odd_into (O : CellChoice f c) {x} (l : Lies (.range odd) x) : Lies (.range odd) (O.φ m x) := by
  let _ := O.consts m
  simpa using Weak.lies_of_spare (x := O.φ m x) Set.countable_empty fun g _ => ((O.C m).isCopy_into.smul g x).symm.trans (congrArg _ (l.fixed (by simp)))

theorem spare_mulVec {K α β : Type} [OpField K] [Fintype β] {M : Matrix α β K} (l : ∀ i j, Lies (.range odd) (M i j)) (g : 𝔖) (v) : M *ᵥ spare g • v = spare g • (M *ᵥ v) :=
  funext fun i => by simp [mulVec, dotProduct, smul_sum, fun j => (l i j).fixed (g := spare g) (by simp)]

theorem invariant_whole (q : Cvx a.1) (e : Op (c.Λ m).L) : Weak.Invariant (rowOf (F.whole p e) q) := by
  have scalar {a b : Deg H} (y : Subring.center _) (J : Joins a b fun _ => y.1) i j : Lies (.range odd) ((Q.cone h c m).act a b y i j) :=
    odd_hide (Q.isLocal J i j) (A.ι.lies_iff.2 (((lies_scalar y J).apply i).apply j))
  rintro t _ ⟨v, l, rfl⟩
  obtain ⟨w, val⟩ := ((Q.cone h c m).range_val q).ge (Weak.Invariant.img (scalar 1 (.one q)) t _ (((Q.cone h c m).range_val q).le ⟨v, rfl⟩))
  refine ⟨w, (mem_whole q).2 (mem_hull.2 ?_), val⟩
  rintro i u y _ s k rfl n
  have j := Poles.joins k (F.isConvex i)
  have inv : Weak.Invariant (Mx.img ((Q.cone h c m).act _ _ y * F.slice c m e i)) := .img fun x z => ((lies_mul (lies_pi.2 fun x => lies_pi.2 (scalar y j x))
    (lies_mul (M := Q.see c m (F.col i)) (N := diagonal fun _ : Unit => od e) (lies_pi.2 fun x => lies_pi.2 fun z => odd_hide (F.col_mem (h := h) i x z).1 (A.ι.lies_iff.2 (((F.lies_col i).apply x).apply z)))
      (lies_pi.2 fun _ => lies_pi.2 fun _ => lies_range_odd_oddEmbedding e))).apply x).apply z
  refine Set.mem_of_eq_of_mem ?_ (inv t _ (mem_hull.1 ((mem_whole q).1 l) k rfl (𝕐.hasSwaps.copy t⁻¹ n)))
  rw [val, Q.cone_smul h c m q j.2 n]; exact funext fun _ => by simp [mulVec, dotProduct, smul_sum]

namespace Term
variable (S : F.Term p R f Θ W) (O : CellChoice f c)

theorem mem (k i) : (S.x k i).1 ∈ 𝕐.all.sec (𝔸 k).h := S.val k i ▸ Tests.Filtration.value_mem ((𝔸 k).mem i)

def tuple : Tuple A := F.tupleAt p (blocks.koszul g (𝔸 · |>.h) S.x S.mem) (blocks.koszul_sq ..) (blocks.lies_koszul ..)

theorem nef (Θ : Ray 𝕐 H N) (n : ℕ) : Cvx (n • Θ.𝔹.h).1 := (convex P).Convex.nsmul_mem (Weak.isConvex_of_ample Θ.ample.1) n

abbrev weak := O.weak ((S.ready.twist S.cv).weak c) rfl

abbrev onto (m) := S.π.onto (h := h) S.cv c m (O.φ m) S.site (S.full c m)

theorem copies (m) : ((Q.cone h c m).twist S.cv).Copies (O.φ m) (((Q.cone h c m).twist S.cv).map (O.φ m)) := fun _ _ _ => ⟨1, by simp [Weak.Cone.map]⟩

def lower (X : c.Sub) (m) := larger (((Q.cone h c m).twist S.cv).map (O.φ m)) (O.φ m) (Weak.Cone.closure (shift S.cv (F.parts p X m)))

def sub (X : c.Sub) : (S.weak O).Parts := fun m => (S.onto O m).pull (S.lower O X m)

theorem sub_mono (l : X ≤ Y) : S.sub O X ≤ S.sub O Y := fun m => (S.onto O m).mono (larger_mono fun a => Rk.closure_mono (shift_mono _ (F.parts_mono p l m) a))

theorem rowOf_lower (X m) (q : Cvx a.1) : rowOf (S.lower O X m) q = Robustness.Values.grow (O.φ m) (Rk.closure (rowOf (F.parts p X m) (up S.cv q))) := by
  have := ((Q.cone h c m).twist S.cv).isLat q
  rw [lower, rowOf_larger _ (S.copies O m), ← rowOf_shift S.cv _ q]; exact congrArg _ (map_closure ..)

theorem Rk_sub (X Y m) (q : Cvx a.1) : Rk ((S.sub O Y m).row a) ((S.sub O X m).row a) = Rk ((F.parts p Y m).row (a + S.o)) ((F.parts p X m).row _) :=
  ((S.onto O m).same.gap q).trans (((S.copies O m).same.gap q).trans (gap_shift _ q))

theorem invariant_sub (X m) (q : Cvx a.1) : Weak.Invariant (rowOf (S.sub O X m) q) := fun t _ ⟨v, l, e⟩ => by
  subst e
  let D := ((R.twist S.cv).cone h c m).map (O.φ m); have r := up S.cv q
  obtain ⟨w, val⟩ := (D.range_val q).ge (Weak.Invariant.img (fun i j => odd_into O (odd_hide (Q := R) (R.isLocal (.one r) i j)
    (A.ι.lies_iff.2 (((lies_scalar 1 (.one r)).apply i).apply j)))) t _ ((D.range_val q).le ⟨v, rfl⟩))
  obtain ⟨M, e⟩ := Weak.exists_odd_img (Rk.closed_closure _) (invariant_whole (F := F) (p := p) r (proj X m)).closure
  have inv : Weak.Invariant (rowOf (S.lower O X m) q) := by rw [rowOf_lower, parts, ← e, Robustness.Values.grow_img]; exact .img fun _ _ => odd_into O (lies_range_odd_oddEmbedding _)
  refine ⟨w, ((S.onto O m).row_pull q).ge ((congrArg (· ∈ rowOf (S.lower O X m) q) (?_ : (S.onto O m).app _ *ᵥ D.val q w = spare t • ((S.onto O m).app _ *ᵥ D.val q v))).mpr
    (inv t _ (((S.onto O m).row_pull q).le l))), val⟩
  exact (congrArg (_ *ᵥ ·) val).trans (spare_mulVec (fun i j => odd_into O (odd_hide (Q := R) (S.π.isLocal i j r).1 (A.ι.lies_iff.2 (S.π.isLocal i j r).2))) ..)

theorem isOdd (X) : O.IsOdd _ rfl (S.sub O X) := fun m _ => S.invariant_sub O X m

variable {S O} (x : S.tuple.IsTrue c X) (y : S.tuple.IsTrue c Y)

include x in
theorem kept {e} (i : e * e = e) (r : e.range = X m) : F.IsKept p c m e := fun a n =>
  let ⟨_, j, q, k⟩ := dvd_of_isTrue (R := Q) c m x
  (map_dvd Grand.Variety.od (dvd_of_le i (q.trans r.symm).le)).trans ((k a n).trans (mul_dvd_mul_left _ (map_dvd _ (dvd_of_le j (r.trans q.symm).le))))

variable (S O) in
theorem steady (X) : (S.weak O).Steady (S.sub O X) := fun m z n a (q : Cvx a.1) => by
  obtain ⟨y, k, e⟩ : ∃ y, p.Mem z.g y ∧ 𝕐.all.value z.x = y := by
    obtain rfl | (n : z ∈ (Θ.D.κ m).unit) := n; exact ⟨_, S.poles.1, Tests.Filtration.value_of (p.sec S.poles.1)⟩
    rw [Θ.on.kind] at n; obtain rfl := n; exact ⟨1, S.poles.2.1, (congrArg _ (ite_eq_left Θ.le.1)).trans (Tests.Filtration.value_of (𝕐.all.one Θ.le.1))⟩
  have r : Cvx (a + z.g : Deg H).1 := up (p.isConvex k) q; have mem (a : Deg H) : z.x ∈ 𝕐.all.deg H (a + z.g - a) := by rw [add_sub_cancel_left]; exact z.mem
  have act a : (Q.module h c m).act a (a + z.g) z.x = ModuleCat.ofHom ((Q.cone h c m).step (Model.Over.mem_step (p.sec k) a)) := by rw [(Q.cone h c m).act_eq (mem a)]; simp only [e]
  have := ((Q.cone h c m).twist S.cv).isLat q; have := ((Q.cone h c m).twist S.cv).isLat r; have := (((Q.cone h c m).twist S.cv).map (O.φ m)).isLat q
  refine (S.onto O m).steady q r (mem a) (((S.weak O).weak m).unit q z n rfl).2 (LinearMap.ker_eq_bot.1 (le_bot_iff.1 (saturated_bot ?_)))
    (larger_steady (S.copies O m) (fun g => e ▸ central_fixed g y) q r (mem a) ((map_closure ..).trans (congrArg _ (shift_steady _ q r (mem a) ?_))))
  · rw [ker_map _ _ q r (mem a), ker_twist _ _ q r (mem a), add_right_comm, act]; exact Rk.eq_zero (LinearMap.ker_eq_bot.2 (Poles.bijective c m k _).1).le
  rw [add_right_comm, act]
  exact (congrArg _ (Submodule.ext fun _ => (step_iff k (up S.cv q)).symm)).trans (Submodule.map_comap_eq_of_surjective (Poles.bijective c m k _).2 _)

include x y

theorem sum_eq (m) : exc (Y m) (X m) = ∑ l : Finset (Fin (d + 1)) × ν, (Rk ((F.parts p Y m).row (g l.2 + #l.1 • (𝔸 l.2).h)) ((F.parts p X m).row _)).toReal := by
  have := sum_Rk (kept x (proj_spec X m).1 (proj_spec X m).2) (kept y (proj_spec Y m).1 (proj_spec Y m).2)
  rw [Rk_idem (by rw [← map_mul, (proj_spec X m).1]), ← Grand.Variety.od.map_one, ← map_sub, ← map_mul, rank_hom, Deep.norm_one_sub_mul_eq_excess (proj_spec X m).1, (proj_spec X m).2, (proj_spec Y m).2] at this
  exact (ENNReal.toReal_ofReal (exc_nonneg ..)).symm.trans (this ▸ ENNReal.toReal_sum (ENNReal.sum_ne_top.1 (this ▸ ENNReal.ofReal_ne_top)))

theorem gap_le (x₁ : S.tuple.IsTrue c X₁) (y₁ : S.tuple.IsTrue c Y₁) (l : X ≤ X₁) (k : Y ≤ Y₁) (m) {n} (i : n ∈ Icc 1 W) : letI a := n • Θ.𝔹.h
    gap (S.sub O Y m) (S.sub O X m) a + gap (S.sub O Y₁ m) (S.sub O X₁ m) a - 2 * gap (S.sub O Y m) (S.sub O X₁ m) a ≤ exc (Y m) (X m) + exc (Y₁ m) (X₁ m) - 2 * exc (Y m) (X₁ m) := by
  obtain ⟨t, e, -⟩ := S.rows n i
  rw [sum_eq x y, sum_eq x₁ y₁, sum_eq x₁ y, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine le_trans ?_ (single_le_sum (fun q _ => ?_) (mem_univ (∅, t)))
  · rw [show g t + #((∅ : Finset (Fin (d + 1))), t).1 • (𝔸 t).h = n • Θ.𝔹.h + S.o by simp [e]]; simp only [← S.Rk_sub O _ _ m (nef Θ n)]; simp only [← gauge_eq]; exact le_rfl
  have fin := (Q.cone h c m).ne_top (F.isConvex q)
  rw [sub_nonneg, two_mul]
  exact add_le_add (ENNReal.toReal_mono (fin _ _) (Rk.anti_right (F.parts_mono p l m _))) (ENNReal.toReal_mono (fin _ _) (Rk.mono_left (F.parts_mono p k m _)))

theorem flawed (l : X ≤ Y) {η} (o : S.tuple.cellKoszulLength c X Y < η) : ∀ᶠ m in Θ.D.𝒰, ∀ n ∈ Icc 1 W, koszul Θ.𝔹 ((S.sub O Y m).mod (S.sub O X m)) (n • Θ.𝔹.h) ≤ .ofReal ((d + 2) * η) :=
  ((Tuple.tendsto_homology h x y l).eventually_le_const o).filter_mono (congrArg _ Θ.on.filter).le |>.mono fun m o n i => by
    obtain ⟨k, e, axes⟩ := S.rows n i
    have := koszul_le S.mem S.val (kept x (proj_spec X m).1 (proj_spec X m).2) (kept y (proj_spec Y m).1 (proj_spec Y m).2) (proj_spec Y m).1
      (dvd_of_le (proj_spec Y m).1 (by simpa only [proj_spec] using l m)) axes
    rw [e, (proj_spec X m).2, (proj_spec Y m).2, ← ENNReal.ofReal_nsmul] at this
    have low : Cvx (n • Θ.𝔹.h - Θ.𝔹.h).1 := by obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (mem_Icc.1 i).1; rw [succ_nsmul, add_sub_cancel_right]; exact nef Θ n
    refine ((koszul_congr (S.onto O m).same _ (Weak.isConvex_of_ample Θ.ample.1) low).trans ((koszul_congr (S.copies O m).same _ (Weak.isConvex_of_ample Θ.ample.1) low).trans
      (koszul_eq (π := (· + S.o)) (add_right_comm · · _) (by rw [zero_add]; exact S.cv) (gap_shift S.cv) (rank_shift S.cv · · ·) Θ.𝔹 (Weak.isConvex_of_ample Θ.ample.1) low))).trans_le ?_
    exact this.trans (ENNReal.ofReal_le_ofReal (by rw [nsmul_eq_mul]; push_cast; gcongr; exact o))

variable (μ : O.StrongRankData K Θ.D C l L ε Θ.Φ) (ρ : (S.weak O).FiniteModuleReading (K + 2 * d + 2)) (wide : N + (K + 2 * d + 2) ≤ W)
include wide

theorem near (x₁ : S.tuple.IsTrue c X₁) (y₁ : S.tuple.IsTrue c Y₁) (l : X ≤ X₁) (k : Y ≤ Y₁) (s) : |μ.τ s (ρ.mod (S.sub O Y) (S.sub O X)) - μ.τ s (ρ.mod (S.sub O Y₁) (S.sub O X₁))| ≤
    (K + 2 * d + 2 : ℕ) ^ 2 * (exc (limit Y) (limit X) + exc (limit Y₁) (limit X₁) - 2 * exc (limit Y) (limit X₁)) :=
  have lim (X Y : c.Sub) := (tendsto_exc_ultralimit (hyperfilter ℕ) X Y).mono_left (congrArg _ Θ.on.filter).le
  le_mul_of_gt fun _ o => ρ.near (μ.rank s) (S.steady O _) (S.steady O _) (S.steady O _) (S.steady O _) (S.sub_mono O l) (S.sub_mono O k) <|
    ((((lim Y X).add (lim Y₁ X₁)).sub ((lim Y X₁).const_mul 2)).eventually_le_const o).mono fun m o _ i => (gap_le x y x₁ y₁ l k m (Icc_subset_Icc_right (by omega) i)).trans o

theorem close (le : X ≤ Y) : |μ.τ 1 (ρ.mod (S.sub O Y) (S.sub O X)) + μ.τ (-1) (ρ.mod (S.sub O Y) (S.sub O X))| ≤
    C * (CellChoice.loss d K * (N * ((d + 2) * S.tuple.cellKoszulLength c X Y)) + ε * exc (limit Y) (limit X)) := by
  refine ge_of_tendsto (((show Continuous fun t : ℝ => C * (CellChoice.loss d K * (N * ((d + 2) * (S.tuple.cellKoszulLength c X Y + t))) + ε * (exc (limit Y) (limit X) + t)) by
    fun_prop).tendsto' 0 _ (by simp)).mono_left (nhdsWithin_le_nhds (s := .Ioi 0))) (eventually_nhdsWithin_of_forall fun t (z : 0 < t) => ?_)
  have := Tuple.bracket_defect_nonneg h x y le
  refine (CellChoice.StrongRankData.exists_complex μ _ rfl (S.ready.twist S.cv).sound ((S.ready.twist S.cv).uniform O K) ρ (S.isOdd O Y) (S.steady O X) (S.steady O Y) (by positivity)
    (add_nonneg (exc_nonneg ..) z.le) ((flawed x y le (lt_add_of_pos_right _ z)).mono fun _ k n i => k n (Icc_subset_Icc_right (by omega) i)) ?_).1
  exact (((tendsto_exc_ultralimit (hyperfilter ℕ) Y X).mono_left (congrArg _ Θ.on.filter).le).eventually_le_const (lt_add_of_pos_right _ z)).mono fun m o n i => by
    have := gap_le (O := O) x y y y le le_rfl m (Icc_subset_Icc_right (by omega) i)
    have zero : gap (S.sub O Y m) (S.sub O Y m) (n • Θ.𝔹.h) = 0 := congrArg ENNReal.toReal (QuaternionForms.Gauge.eq_zero _ le_rfl)
    exact le_trans (by simpa [zero] using! this) o

end Term

end FormsAsCovers.Summit.Prime.Inner.Folding
