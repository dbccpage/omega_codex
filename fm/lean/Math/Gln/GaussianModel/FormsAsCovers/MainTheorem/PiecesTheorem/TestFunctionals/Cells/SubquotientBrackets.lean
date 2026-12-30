import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Cells.KoszulHomologyBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Cells.Ranks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Cells.ConeTwist

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Inner.Folding
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Labels Filter Topology Finset Maass
open GaussianFoundations.TestsBoundedBy (even odd)
open Ground.Cell (limit)
open Generic (Scale withUnit reach)
open scoped ENNReal

variable {B : Ground} {P ν : Type} [Grand.Limit.Divisors P] {d N : ℕ} [NeZero d] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} [Fintype ν] [DecidableEq ν]
  {𝔸 : ν → Window 𝕐 H d} {R : Inner 𝕐 H A} {h : B.SplitsAt tripleUltrafilter} {g : ν → Deg H} (F : R.Folding fun l : Finset (Fin (d + 1)) × ν => g l.2 + #l.1 • (𝔸 l.2).h) (p : R.Poles h)
  (D : Scale ℕ (𝕐.all.rich H))

local notation "late" => hyperfilter ℕ

variable (R h) in
abbrev _root_.FormsAsCovers.Summit.Prime.Inner.algebra (c : B.Cell tripleUltrafilter) (m) : Algebra ℚ (Op (c.Λ m).L) :=
  let φ := ((h.loc c m).comp ((A.ι.comp R.κ).toRingHom.codRestrict _ fun x => R.isLocal_κ h ⟨x, rfl⟩)).comp (R.j.toRingHom.comp (𝕐.flat.full.change.j.toRingHom.comp (algebraMap ℚ 𝕏.k)))
  φ.toAlgebra' fun q x => (((isUnit_iff_ne_zero (a := (q.den : ℚ))).2 (by simp)).map φ).mul_right_cancel (by
    rw [mul_assoc x, ← map_mul, Rat.mul_den_eq_num, map_natCast, (Nat.commute_cast x _).right_comm, ← map_natCast φ, ← map_mul, Rat.mul_den_eq_num, map_intCast, Int.cast_comm])

variable [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)]

variable (d) in
class Width where
  N : ℕ
  wide : reach d ≤ N
  reads {ι : Type} {𝒰 : Ultrafilter ι} {L : ι → Robustness.Ranks.Stage d} (M : Generic.Weak N 𝒰 L) : Nonempty (M.FiniteModuleReading (reach d))

instance (priority := low) : Width d := Nonempty.some <| let ⟨N, k, l⟩ := ((Generic.eventually_nonempty_reading d (reach d)).and (eventually_ge_atTop (reach d))).exists; ⟨N, l, k⟩

variable [Width d]

variable (d) in
abbrev width : ℕ := Width.N d

variable (d) in
def unit : ℝ := reach d ^ 2 + 3 * (6 * reach d ^ 2 * width d * (d + 2)) + 1

variable (d) in
def price : ℝ := (2 * (6 * reach d ^ 2 * width d * (d + 2)) + |(Scale.slack d + 6 * reach d ^ 2) * width d| * (d + 2) + 1) / unit d

theorem unit_pos : 0 < unit d := by unfold unit; positivity

theorem price_bracketErrorConstant_pos : 0 < price d := div_pos (by positivity) unit_pos

structure Deep (F : R.Folding fun l : Finset (Fin (d + 1)) × ν => g l.2 + #l.1 • (𝔸 l.2).h) (p : R.Poles h) (D : Scale ℕ (𝕐.all.rich H)) where
  filter : D.𝒰 = late
  x : ν → Fin (d + 1) → Subring.center 𝕐.Ring
  val (k i) : 𝕐.all.value ((𝔸 k).x i) = x k i
  𝔹 : RamanujanBound.Axes (𝕐.all.deg H) d
  o : Deg H
  cv : Grand.Limit.IsConvex o.1
  rows : ∀ n ∈ Icc 1 (width d), ∃ k, g k = n • 𝔹.h + o ∧ 𝔸 k = .of 𝔹
  reaches (m) : ∀ a ∈ Generic.window (D.κ m) (D.h m) (reach d), Reaches (fun l : Finset (Fin (d + 1)) × ν => g l.2 + #l.1 • (𝔸 l.2).h) p (a + o)
  y : RamanujanBound.Axes.Form (𝕐.all.deg H)
  w : ℕ → ℕ
  pole (m) : ∀ z ∈ insert y (D.κ m).unit, ∃ s, p.Mem z.g s ∧ 𝕐.all.value z.x = s
  nef : Grand.Limit.IsConvex 𝔹.h.1
  eq (m) : 𝔹.h + w m • y.g = D.h m
  pos (m) : 0 < w m
  tiny (m) : ∀ z ∈ (D.κ m).unit, D.h m - z.g ∈ (𝕐.all.rich H).nef
  small (m) : Robustness.Ranks.Kind.Small (A := 𝕐.all.rich H) { D.κ m with unit := insert y (D.κ m).unit } ((width d : ℝ)⁻¹ • D.h m)
  weak (c : B.Cell tripleUltrafilter) (m) : Generic.IsWeak (𝕐.all.rich H) { D.κ m with unit := insert y (D.κ m).unit } (D.h m) (R.module h c m)
  socle (c : B.Cell tripleUltrafilter) {n : ℕ} (k : ℕ) : 1 ≤ n → Tendsto (fun m => Grand.ParametrisedFamilies.gauge _ (⨅ j, ((R.module h c m).act (n • 𝔹.h + o) (n • 𝔹.h + k • 𝔹.h + o) (𝔹.x j ^ k)).hom.ker) ⊥) D.𝒰 (𝓝 0)
  deep (c : B.Cell tripleUltrafilter) {n : ℕ} {ε : ℝ≥0∞} : 1 ≤ n → 0 < ε → ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ᶠ m in D.𝒰, ∀ s ∈ (D.κ m).U, s ∈ 𝕐.all.deg H (θ • D.h m) →
    Grand.ParametrisedFamilies.gauge _ ((R.module h c m).act (n • D.h m + o) (n • D.h m + θ • D.h m + o) s).hom.ker ⊥ ≤ ε

variable {c c' : B.Cell tripleUltrafilter} {X Y Z X₁ Y₁ : c.Sub} {X' Y' : c'.Sub} {m : ℕ} {T U : Set Site}

theorem le_mul_of_gt {a b C : ℝ} (k : ∀ η, b < η → a ≤ C * η) : a ≤ C * b :=
  ge_of_tendsto ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := .Ioi b))).const_mul _) (eventually_nhdsWithin_of_forall k)

def proj (Z : c.Sub) (m) := (exists_idem (Z m)).choose

theorem proj_spec (Z : c.Sub) (m) : proj Z m * proj Z m = proj Z m ∧ (proj Z m).range = Z m := (exists_idem (Z m)).choose_spec

theorem dvd_of_le {e f : Op (c.Λ m).L} (i : f * f = f) (l : e.range ≤ f.range) : f ∣ e :=
  ⟨e, Op.ext fun v => ((Op.mem_range_idem i (v := fun _ => e v)).1 (l (by simp))).symm⟩

def parts (Z : c.Sub) (m) := F.whole p (proj Z m)

theorem parts_mono (l : X ≤ Y) : F.parts p X ≤ F.parts p Y := fun m => whole_mono (dvd_of_le (proj_spec Y m).1 (by simpa only [proj_spec] using l m))

theorem parts_eq {e} (i : e * e = e) (r : e.range = X m) : F.parts p X m = F.whole p e :=
  part_ext (whole_mono (dvd_of_le i ((proj_spec X m).2.trans r.symm).le)) (whole_mono (dvd_of_le (proj_spec X m).1 (r.trans (proj_spec X m).2.symm).le))

namespace Deep
variable {F p D} (S : F.Deep p D)

theorem mem (k i) : (S.x k i).1 ∈ 𝕐.all.sec (𝔸 k).h := S.val k i ▸ Tests.Filtration.value_mem ((𝔸 k).mem i)

def tuple : Tuple A := F.tupleAt p (blocks.koszul g (𝔸 · |>.h) S.x S.mem) (blocks.koszul_sq ..) (blocks.lies_koszul ..)

set_option maxHeartbeats 800000 in
abbrev module (c : B.Cell tripleUltrafilter) : Generic.Weak (width d) D.𝒰 fun m => D.stage (Op (c.Λ m).L)ᵐᵒᵖ m :=
  have cv n : Grand.Limit.IsConvex ((n : ℕ) • S.𝔹.h).1 := (convex P).Convex.nsmul_mem S.nef n
  { V := fun m => ((R.cone h c m).twist S.cv).module, 𝔹 := fun _ => S.𝔹, y := fun _ => S.y, w := S.w, nef := fun _ => S.nef, eq := S.eq, pos := S.pos, tiny := S.tiny, small := S.small
    weak := fun m => Weak.Cone.isWeak_twist S.cv (S.weak c m) (D.ample m).nef (S.small m).2
    bounded := fun n => ⟨_, fun m => (Model.reach_one.symm.trans ((Weak.Cone.reach_eq _ (cv n) (cv n) (𝕐.all.one_mem_sub _)).trans
      (((R.cone h c m).reach_eq (Weak.Cone.up S.cv (cv n)) (Weak.Cone.up S.cv (cv n)) (𝕐.all.one_mem_sub _)).symm.trans
        (Model.reach_one.trans (R.dim_module h c m (Weak.Cone.up S.cv (cv n))))))).le⟩
    socle := fun {n} k one => (S.socle c k one).congr fun m => by
      rw [gauge_eq, gauge_eq]
      exact (Weak.Cone.socle_twist (R.cone h c m) S.cv (cv n) (Weak.Cone.up (cv k) (cv n)) fun j => by rw [add_sub_cancel_left]; exact SetLike.pow_mem_graded k (S.𝔹.mem j)).symm
    deep := fun {n _} one z => ((S.deep c one z).and self_mem_nhdsWithin).mono fun θ ⟨k, o⟩ => k.mono fun m k s i mem => (k s i mem).trans_eq' <| by
      have p : Grand.Limit.IsConvex (n • D.h m).1 := (convex P).Convex.nsmul_mem (D.ample m).nef n
      rw [gauge_eq, gauge_eq]
      exact (Weak.Cone.ker_twist (x := s) (R.cone h c m) S.cv p (Weak.Cone.up (o := θ • D.h m) (Grand.Limit.Divisors.smul_mem (le_of_lt o) (D.ample m).nef) p) (by rwa [add_sub_cancel_left])).symm }

def sub (X : c.Sub) : (S.module c).Parts := fun m => Weak.Cone.shift S.cv (F.parts p X m)

theorem sub_mono (l : X ≤ Y) : S.sub X ≤ S.sub Y := fun m => Weak.Cone.shift_mono _ (F.parts_mono p l m)

theorem gap_sub (X Y : c.Sub) (m) (n : ℕ) :
    Generic.gap (S.sub Y m) (S.sub X m) (n • S.𝔹.h) = (Grand.ParametrisedFamilies.gauge _ ((F.parts p Y m).row (n • S.𝔹.h + S.o)) ((F.parts p X m).row _)).toReal :=
  congrArg ENNReal.toReal ((gauge_eq ..).trans ((Weak.Cone.gap_shift S.cv (a := n • S.𝔹.h) ((convex P).Convex.nsmul_mem S.nef n)).trans (gauge_eq ..).symm))

def reading (c : B.Cell tripleUltrafilter) : (S.module c).FiniteModuleReading (reach d) := (Width.reads _).some

def σ (s : ℤˣ) (c : B.Cell tripleUltrafilter) (X Y : c.Sub) : ℝ := D.bracket (R := fun m => (Op (c.Λ m).L)ᵐᵒᵖ) s ((S.reading c).mod (S.sub Y) (S.sub X))

variable {S} (x : S.tuple.IsTrue c X) (y : S.tuple.IsTrue c Y)

include x in
theorem kept {e} (i : e * e = e) (r : e.range = X m) : F.IsKept p c m e := fun a n =>
  let ⟨_, j, q, k⟩ := dvd_of_isTrue (R := R) c m x
  (map_dvd Grand.Variety.od (dvd_of_le i (q.trans r.symm).le)).trans ((k a n).trans (mul_dvd_mul_left _ (map_dvd _ (dvd_of_le j (r.trans q.symm).le))))

include x in
theorem steady : (S.module c).Steady (S.sub X) := fun m z n a cv => by
  obtain ⟨s, k, e⟩ := S.pole m z n
  refine Weak.Cone.shift_steady _ cv (Weak.Cone.up (o := z.g) ((S.small m).2 z n) cv) (by rw [add_sub_cancel_left]; exact z.mem) ?_
  replace cv := Weak.Cone.up S.cv cv
  rw [add_right_comm]
  rw [(R.cone h c m).act_eq (by rw [add_sub_cancel_left]; exact z.mem)]; simp only [e]
  exact (congrArg _ (Submodule.ext fun _ => (step_iff k cv).symm)).trans (Submodule.map_comap_eq_of_surjective (Poles.bijective c m k _).2 _)

theorem norm_one_sub_mul_eq_excess {e f : Op (c.Λ m).L} (i : e * e = e) : ‖(1 - e) * f‖ = exc f.range e.range := by
  rw [← Op.rk_range, ← img_range, rk_img]; congr 1; ext v; rw [Op.mem_range_idem i]; simpa [sub_eq_zero] using eq_comm

include x y

set_option maxHeartbeats 800000 in
theorem near₁ (x₁ : S.tuple.IsTrue c X₁) (y₁ : S.tuple.IsTrue c Y₁) (l : X ≤ X₁) (k : Y ≤ Y₁) (s) :
    |S.σ s c X Y - S.σ s c X₁ Y₁| ≤ reach d ^ 2 * (exc (limit Y) (limit X) + exc (limit Y₁) (limit X₁) - 2 * exc (limit Y) (limit X₁)) := by
  have sum {X Y} (x : S.tuple.IsTrue c X) (y : S.tuple.IsTrue c Y) m :
      exc (Y m) (X m) = ∑ l : Finset (Fin (d + 1)) × ν, (Grand.ParametrisedFamilies.gauge _ ((F.parts p Y m).row (g l.2 + #l.1 • (𝔸 l.2).h)) ((F.parts p X m).row _)).toReal := by
    have := sum_Rk (kept x (proj_spec X m).1 (proj_spec X m).2) (kept y (proj_spec Y m).1 (proj_spec Y m).2)
    rw [Rk_idem (by rw [← map_mul, (proj_spec X m).1]), ← Grand.Variety.od.map_one, ← map_sub, ← map_mul, rank_hom, norm_one_sub_mul_eq_excess (proj_spec X m).1, (proj_spec X m).2, (proj_spec Y m).2] at this
    simp only [gauge_eq]
    exact (ENNReal.toReal_ofReal (exc_nonneg ..)).symm.trans (this ▸ ENNReal.toReal_sum (ENNReal.sum_ne_top.1 (this ▸ ENNReal.ofReal_ne_top)))
  have lim (X Y : c.Sub) := Maass.tendsto_exc_ultralimit late X Y
  refine le_mul_of_gt (fun η o =>
    (S.reading c).near (D.extends_bracket _ s).1 (steady x) (steady y) (steady x₁) (steady y₁) (S.sub_mono l) (S.sub_mono k) ?_)
  refine ((((lim Y X).add (lim Y₁ X₁)).sub ((lim Y X₁).const_mul 2)).eventually_le_const o).filter_mono (congrArg _ S.filter).le |>.mono fun m o n i => o.trans' ?_
  obtain ⟨t, e, -⟩ := S.rows n (Icc_subset_Icc_right Width.wide i)
  rw [sum x y, sum x₁ y₁, sum x₁ y, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine le_trans ?_ (single_le_sum (fun q _ => ?_) (mem_univ (∅, t)))
  · rw [show g t + #((∅ : Finset (Fin (d + 1))), t).1 • (𝔸 t).h = n • S.𝔹.h + S.o by simp [e]]; simp only [← S.gap_sub]; exact le_rfl
  have fin (U V : Submodule (Op (c.Λ m).L)ᵐᵒᵖ ((R.module h c m).obj (g q.2 + #q.1 • (𝔸 q.2).h))) : Grand.ParametrisedFamilies.gauge (Op (c.Λ m).L)ᵐᵒᵖ U V ≠ ∞ := by
    rw [gauge_eq, ← QuaternionForms.Rk.map_eq ((R.cone h c m).val_injective (F.isConvex q))]; exact QuaternionForms.Rk.ne_top _ _
  rw [sub_nonneg, two_mul]
  exact add_le_add (ENNReal.toReal_mono (fin _ _) (QuaternionForms.Gauge.anti_right _ (F.parts_mono p l m _))) (ENNReal.toReal_mono (fin _ _) (QuaternionForms.Gauge.mono_left _ (F.parts_mono p k m _)))

theorem near (x₁ : S.tuple.IsTrue c X₁) (y₁ : S.tuple.IsTrue c Y₁) (s) : |S.σ s c X Y - S.σ s c X₁ Y₁| ≤ reach d ^ 2 * (dist (limit X) (limit X₁) + dist (limit Y) (limit Y₁)) := by
  have u := (x.lattice x₁).2; have v := (y.lattice y₁).2
  grw [abs_sub_le _ (S.σ s c (X ⊔ X₁) (Y ⊔ Y₁)), near₁ x y u v le_sup_left le_sup_left, abs_sub_comm, near₁ x₁ y₁ u v le_sup_right le_sup_right, ← mul_add]
  gcongr _ * ?_
  rw [show limit (X ⊔ X₁) = limit X ⊔ limit X₁ from ultralimit_sup .., show limit (Y ⊔ Y₁) = limit Y ⊔ limit Y₁ from ultralimit_sup .., dist_eq_excess_add_excess, dist_eq_excess_add_excess]
  have k (X Y X₁ Y₁ : c.L.Sub Unit) : exc Y X + exc (Y ⊔ Y₁) (X ⊔ X₁) - 2 * exc Y (X ⊔ X₁) ≤ exc X₁ X + exc Y₁ Y := by
    have e (X Y : c.L.Sub Unit) : exc (X ⊔ Y) X = exc Y X := by simp [exc, sup_comm]
    linarith [excess_triangle₄ Y (X ⊔ X₁) X, excess_triangle₄ (Y ⊔ Y₁) Y (X ⊔ X₁), e X X₁, e Y Y₁]
  have := k (limit X₁) (limit Y₁) (limit X) (limit Y); rw [sup_comm (limit X₁), sup_comm (limit Y₁)] at this
  linarith [k (limit X) (limit Y) (limit X₁) (limit Y₁)]

omit y in
theorem keeps_d (m) : Keeps (c.loc m (A.ι S.tuple.d)) (X m) := let ⟨_, _, far, _, k⟩ := x; k _ S.tuple.d_mem (S.tuple.d_lies.mono far.subset_compl_right) m

omit x y in
theorem _root_.FormsAsCovers.Summit.Prime.Tuple.tendsto_irregularity_cellKoszulLength (V : Tuple A) (X Y : c.Sub) : Tendsto (fun m => irregularity (c.loc m (A.ι V.d)) (X m) (Y m)) late (𝓝 (V.cellKoszulLength c X Y)) := by
  have := Maass.tendsto_exc_ultralimit late (fun m => img (c.loc m (A.ι V.d)) (Y m)) X
  rw [← img_ultralimitOperator] at this
  exact ((Maass.tendsto_rk_ultralimit _ Y).sub (Maass.tendsto_rk_ultralimit _ X)).sub (this.const_mul 2)

omit x y in
theorem _root_.FormsAsCovers.Summit.Prime.Tuple.loc_sq (V : Tuple A) (h : B.SplitsAt tripleUltrafilter) : c.loc m (A.ι V.d) * c.loc m (A.ι V.d) = 0 :=
  (map_mul (h.loc c m) ⟨_, V.isLocal V.d_mem⟩ ⟨_, V.isLocal V.d_mem⟩).symm.trans
    ((congrArg (c.loc m) (show A.ι V.d * A.ι V.d = 0 by rw [← map_mul, V.d_sq, map_zero])).trans (h.loc c m).map_zero)

theorem tendsto_homology (l : X ≤ Y) : Tendsto (fun m => homology (c.loc m (A.ι S.tuple.d)) (X m) (Y m)) late (𝓝 (S.tuple.cellKoszulLength c X Y)) :=
  (S.tuple.tendsto_irregularity_cellKoszulLength X Y).congr fun m => (homology_eq (S.tuple.loc_sq h) (l m) (keeps_d x m) (keeps_d y m)).symm

theorem tuple_koszulLength_nonneg (l : X ≤ Y) : 0 ≤ S.tuple.cellKoszulLength c X Y := ge_of_tendsto' (tendsto_homology x y l) fun _ => exc_nonneg ..

set_option maxHeartbeats 800000 in
theorem flawed (l : X ≤ Y) {η} (o : S.tuple.cellKoszulLength c X Y < η) : 0 < (d + 2) * η ∧ (S.module c).KoszulHomologyLE (S.sub Y) (S.sub X) ((d + 2) * η) :=
  ⟨mul_pos (by positivity) ((tuple_koszulLength_nonneg x y l).trans_lt o), ((tendsto_homology x y l).eventually_le_const o).filter_mono (congrArg _ S.filter).le |>.mono fun m o n i => by
    obtain ⟨k, e, axes⟩ := S.rows n i
    have := koszul_le S.mem S.val (kept x (proj_spec X m).1 (proj_spec X m).2) (kept y (proj_spec Y m).1 (proj_spec Y m).2) (proj_spec Y m).1
      (dvd_of_le (proj_spec Y m).1 (by simpa only [proj_spec] using l m)) axes
    rw [e, (proj_spec X m).2, (proj_spec Y m).2, ← ENNReal.ofReal_nsmul] at this
    refine (Weak.Cone.koszul_eq (π := (· + S.o)) (add_right_comm · · _) (by rw [zero_add]; exact S.cv) (Weak.Cone.gap_shift S.cv) (Weak.Cone.rank_shift S.cv · · ·) S.𝔹 S.nef (by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (mem_Icc.1 i).1
      exact (congrArg (fun a : Deg H => Grand.Limit.IsConvex a.1) (sub_eq_of_eq_add (succ_nsmul S.𝔹.h n))).mpr ((convex P).Convex.nsmul_mem S.nef n))).trans_le ?_
    exact this.trans (ENNReal.ofReal_le_ofReal (by rw [nsmul_eq_mul]; push_cast; gcongr; exact o))⟩

theorem close (l : X ≤ Y) : |S.σ 1 c X Y + S.σ (-1) c X Y| ≤ 6 * reach d ^ 2 * width d * ((d + 2) * S.tuple.cellKoszulLength c X Y) :=
  ge_of_tendsto (((tendsto_id.mono_left (nhdsWithin_le_nhds (s := .Ioi _))).const_mul _).const_mul _) (eventually_nhdsWithin_of_forall fun _ o =>
    D.close (S.reading c) (steady x) (steady y) (flawed x y l o).1 (flawed x y l o).2)

end Deep

end FormsAsCovers.Summit.Prime.Inner.Folding
