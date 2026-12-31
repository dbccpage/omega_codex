import Gln.GaussianModel.RankTwo.MainComponent.Frames.ConstantGaussExponent.GaussPointsAgree
import Gln.GaussianModel.RankTwo.MainComponent.Frames.ConstantGaussExponent.HeckeEquidistribution
import Gln.GaussianModel.RankTwo.Points.Grid.RowBezoutBound
import Gln.GaussianModel.RankTwo.Points.Rows.Bezout
import Gln.GaussianModel.RankTwo.Points.Rows.Algebraic
import Gln.GaussianModel.RankTwo.Points.Skew.RigidFamilies

noncomputable section
namespace RankTwoForms.Component.Steady
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology Points Points.Grid Points.Balance Finset ValuedField
open scoped BigOperators

theorem tendsto_of_abs {P : Type*} {w : Weight P} {f : P → ℝ} (h : (w fun z => |f z|) ≤ 0) (b : Bdd f) : Tendsto f w.ae (𝓝 0) :=
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 <| by
    simpa using (w.eq_zero_iff (f := (|f ·|)) (by simp)).1 (h.antisymm (w.nonneg (by simp)))

theorem abs_sub_mean_le {P : Type*} (w : Weight P) [w.IsMean] {f : P → ℝ} (b : Bdd f) (c : ℝ) : (w fun z => |f z - w f|) ≤ 2 * w fun z => |c - f z| := by
  have h := w.mono fun z => abs_sub_le (f z) c (w f)
  have k := w.abs_sub_le (f := fun _ => c) (g := f)
  simp only [Weight.map_add, Weight.const, Weight.IsMean.mass_eq, one_mul, abs_sub_comm _ c] at h k; linarith

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} {A : F.Pt → F.K.Sub Unit} {Y Z : F.K.Mod Unit} {a b d k v : ℝ}

theorem uniform_gap (h : F.Algebraic ⊤ A d) (l : Y ≲ Z) :
    Uniform F fun g => F.index fun n => gap A Y Z fun i => ofLine (F.p i) (g i) (gaussRoot (F.p i) ^ n i) := fun ε p => by
  obtain ⟨k, q, l⟩ := l.exists_pos
  have p : 0 < ε / k / 3 := by positivity
  obtain ⟨B, f, -, near⟩ := h 1 one_pos _ p
  obtain ⟨C, holder⟩ := f.holder
  obtain ⟨δ, pos, small⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (((by fun_prop : Continuous fun x : ℝ => C * √x).tendsto' 0 0 (by simp)).eventually_le_const p)
  refine ⟨δ, pos, fun v g m => F.index.abs_sub_le_const fun n => ?_⟩
  have key {z z'} (e : dist (F.valueOf B z) (F.valueOf B z') ≤ ε / k / 3) : gap A Y Z z' - gap A Y Z z ≤ ε := by
    have : exc (A z) (A z') ≤ ε / k := (excess_le_dist₂ ..).trans <| by
      linarith [dist_triangle4 (A z) (F.valueOf B z) (F.valueOf B z') (A z'), eventually_top.1 near z, dist_comm (A z') _ ▸ eventually_top.1 near z']
    exact sub_le_iff_le_add'.2 ((Skew.len_le_add_excess q.le l (A z) _).trans (add_le_add_right ((le_div_iff₀' q).1 this) _))
  have key {z z'} (e : dist (F.valueOf B z) (F.valueOf B z') ≤ ε / k / 3) := abs_sub_le_iff.2 ⟨key ((dist_comm ..).trans_le e), key e⟩
  apply key
  have := f.hasLim
  simp only [Far.valueOf, onFar, ofLine, mul_assoc, Pi.mul_apply]
  refine F.limit.dist_lim_le (m.mono fun i m => ?_)
  exact (holder i (v i) _ _).trans (small (by rwa [mem_closedBall_zero_iff, Real.norm_of_nonneg (Lattices.move_nonneg _)]))

variable (F) in
def onLine (φ : F.Pt → ℝ) (l : F.I → Lattices.Lat) (y : F.I → ℕ) : ℝ := F.slope fun n => φ (F.gaussPt (fun i => rowBasis (l i) (y i)) n)

variable [HasModels F] [HasLim A] (h : F.gaussRows.Bezout A d) (rank : ∀ z, exc ⊤ (A z) = v) (hk : 0 < k) (le : Y ≤ ball 0) (ge : ball k ≤ Y)
include h rank hk le ge

theorem mean_sub_onLine : (F.lattice fun l => F.slope fun y => F.slope fun n =>
    |gap A (ball 0) Y (F.gaussPt (fun i => rowBasis (l i) (y i)) n) - onLine F (gap A (ball 0) Y) l y|) ≤ 0 := by
  obtain ⟨c, near⟩ := exists_part_near h rank hk le ge
  have b : Bdd (gap A (ball 0) Y) := bdd_gap (by within)
  refine ge_of_tendsto (tendsto_id.const_div_atTop (2 * c)) ((eventually_gt_atTop 0).mono fun u p => ?_)
  have often : ∃ᶠ C in F.grids.filter, ∀ ω n, C.cone (ω, n) = C.cone (ω, 0) ∧ C.pt (ω, n) = C.pt (ω, 0) :=
    fun k => F.grids.neBot.ne <| eventually_false_iff_eq_bot.1 <| eventually_grid.2 <|
    (eventually_grid.1 k).mono fun _ k => k.mono fun _ k => k.mono fun _ k => k.mono fun _ k E =>
      k { E with cone ω := E.cone (ω.1, 0), diagonal _ := E.diagonal _, plot ω := E.plot (ω.1, 0) } fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨C, same, near, ⟨r⟩, -⟩ := (often.and_eventually ((near u u p.le le_rfl).and (Nets.eventually_nonempty F.grids))).exists
  have d : Bdd (part A (ball 0) Y (ball (u + k)) u) := by unfold part; fun_prop (disch := within)
  let f (ω) := part A (ball 0) Y (ball (u + k)) u ⟨net C ω, r, 1⟩
  have e (ω n) : f (ω, n) = f (ω, 0) := congrArg₂ (fun c p => part A (ball 0) Y (ball (u + k)) u ⟨⟨C.ρ, C.γ, C.sites, C.μ, C.pos, c, p⟩, r, 1⟩)
    (same ω n).1 (same ω n).2
  have d : Bdd f := d.comp _
  have key := (F.lattice.prod (F.slope.sequence.prod F.slope.sequence)).mono fun ω =>
    abs_sub_mean_le F.slope (f := fun n => u * gap A (ball 0) Y (F.gaussPt (fun i => rowBasis (ω.1 i) (ω.2.1 r i)) n)) (by fun_prop) (f (ω, 0))
  rw [id, le_div_iff₀' p]
  refine le_trans (le_of_eq ?_) (key.trans ?_)
  · simp only [Weight.const_mul, ← mul_sub, abs_mul, abs_of_pos p, Weight.prod_apply, Weight.const, Weight.IsMean.mass_eq, one_mul]
    exact congrArg _ (Weight.congr _ fun _ => (F.slope.sequence_eval r _).symm)
  · rw [Weight.const_mul]
    exact mul_le_mul_of_nonneg_left (le_of_eq_of_le (Weight.congr _ fun ω => F.slope.congr fun n => by rw [← e ω n]; rfl) (near r 1)) zero_le_two

variable {𝒩 : Nets F.K F.w} (lim : 𝒩.IsLimit F.grids) (row : 𝒩.ElementaryDivisorCountLE A (ball 0) b) (col : 𝒩.swap.ElementaryDivisorCountLE A (ball 0) a)
include lim row col

theorem var_onLine : (F.lattice fun l => F.slope.var (onLine F (gap A (ball 0) Y) l)) ≤ 0 := by
  have mem (z) : gap A (ball 0) Y z ∈ Set.Icc 0 k := ⟨len_nonneg .., (len_le_mul_card hk.le (le_sup_of_le_left (a := Y) (by simpa))).trans (by simp)⟩
  set φ := gap A (ball 0) Y; set V := F.lattice _
  have d := Bdd.of_mem mem
  have mem (l y) : onLine F φ l y ∈ Set.Icc 0 k := F.slope.mem_Icc fun _ => mem _
  have pair {n} {r r' : Fin n} (ne : r ≠ r') : V / k ≤ drawMean F fun ω =>
      (φ (F.gaussPt (fun i => rowBasis (ω.1.1 i) (ω.1.2.1 r i)) ω.2) - φ (F.gaussPt (fun i => rowBasis (ω.1.1 i) (ω.1.2.1 r' i)) ω.2))⁺ := by
    rw [div_le_iff₀ hk, ← Weight.mul_const]
    refine le_of_eq_of_le ?_ ((drawMean F).mono (fun ω => mul_le_mul (le_posPart _) (mem ω.1.1 (ω.1.2.1 r)).2 (mem _ _).1
      (posPart_nonneg _)) (.mul (by fun_prop) (.of_mem fun _ => mem ..)))
    simp only [drawMean, Weight.prod_apply]
    refine F.lattice.congr fun l => .trans ?_ ((F.slope.sequence_apply fun y => (onLine F φ l (y r) - onLine F φ l (y r')) * onLine F φ l (y r)).symm.trans ?_)
    · simp only [sub_mul, Weight.map_sub]
      rw [F.slope.pow_mul_eval (onLine F φ l) (onLine F φ l) ne.symm, F.slope.pow_eval fun y => onLine F φ l y * onLine F φ l y, Weight.var_eq]; simp only [sq]
    · simp [onLine]
  by_contra! pos
  refine (le_zero_of_excess (δ := V / k / 2) h rank hk le ge lim row col <| eventually_grid_of <| .of_forall fun M =>
    (eventually_ge_atTop 2).mono fun n two _ _ E r => ?_).not_gt (by positivity)
  have two : (2 : ℝ) ≤ n := mod_cast two
  refine le_trans ?_ (expect_le_expect (f := fun r' => V / k - if r = r' then V / k else 0) fun r' _ => ?_)
  · have : V / k / n ≤ V / k / 2 := by gcongr
    rw [expect_sub_distrib, expect_const ⟨r, mem_univ _⟩, expect_eq_sum_div_card]; simp; linarith
  · split
    · subst r'; simp
    · exact (sub_zero _).trans_le (pair ‹_›)

theorem tendsto_gap {d} (alg : F.Algebraic ⊤ A d) : ∃ c, Tendsto (gap A (ball 0) Y) F.gauss.ae (𝓝 c) := by
  have one := mean_sub_onLine h rank hk le ge; have two := var_onLine h rank hk le ge lim row col
  have v : ball 0 ≲ Y := by within
  have d := bdd_gap (A := A) v
  have ⟨C, b⟩ := d
  obtain ⟨c, three⟩ := (uniform_gap alg v).exists_tendsto (C := C) fun _ => Weight.abs_le_const _ fun _ => b _
  set φ := gap A (ball 0) Y
  have b (l y) : |onLine F φ l y| ≤ C := Weight.abs_le_const _ fun _ => b _
  have d' : Bdd fun x : _ × _ => onLine F φ x.1 x.2 - F.slope (onLine F φ x.1) := .sub ⟨C, fun _ => b ..⟩ ⟨C, fun _ => Weight.abs_le_const _ (b _)⟩
  let u := (F.lattice.prod F.slope).prod F.slope
  let pt (x : ((F.I → Lattices.Lat) × (F.I → ℕ)) × (F.I → ℕ)) := F.gaussPt (fun i => rowBasis (x.1.1 i) (x.1.2 i)) x.2
  have one := tendsto_of_abs (w := u) (f := fun x => φ (pt x) - onLine F φ x.1.1 x.1.2) one ((d.comp _).sub ⟨C, fun _ => b ..⟩)
  have two := tendsto_of_sq (w := F.lattice.prod F.slope) (c := 0) (le_antisymm (by simpa only [sub_zero] using! two)
    (Weight.nonneg _ (fun _ => sq_nonneg _) ((d'.sub (.const 0)).pow 2))) d'
  have fst {P Q : Type} (w : Weight P) (v : Weight Q) [v.IsMean] : Tendsto Prod.fst (w.prod v).ae w.ae :=
    ((Weight.ae_map ..).symm.trans (congrArg _ (by ext; simp))).le
  refine ⟨c, ?_⟩
  rw [show F.gauss = u.map pt by ext; simp [Far.gauss, Far.w_apply, crossing, u, pt]; rfl, Weight.ae_map, tendsto_map'_iff]
  simpa using! (one.add ((two.add (three.comp (fst ..))).comp (fst ..))).congr (f₂ := φ ∘ pt) fun x =>
    (congrArg _ (sub_add_cancel (onLine F φ x.1.1 x.1.2) (F.slope (onLine F φ x.1.1)))).trans (sub_add_cancel ..)

end RankTwoForms.Component.Steady

namespace RankTwoForms.Points.Far
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology ValuedField Balance

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω}
  {Y : Coordinate W} {R : S.Realises Y} {f : SitedFieldEmbedding S.const.lin F.K} [Grid.HasModels F] {s : Multiset Member} {a : ℝ}

theorem exists_tendsto_len (col : F.grids.swap.RowBound ((F.sample R f).plain s) a) : ∀ k ≥ 0, ∀ Y ≤ ball 0, ball k ≤ Y →
    ∃ c, Tendsto (fun z => len Y (ball k ⊔ sub (((F.sample R f).plain s).kernel z))) F.gauss.ae (𝓝 c) := fun k p Y le ge => by
  have alg (l) := F.algebraic_plain l R f s
  have rank (z) := (F.sample R f).rank_plain (s := s) (z := z)
  have top : ((F.sample R f).plain s).source = ⊤ := eq_of_le_of_rk_le le_top (by simpa using! (F.sample R f).size_plain (s := s) |>.ge)
  generalize (F.sample R f).plain s = X at *
  have h := (alg _).bezout.grids
  have row := Component.Grids.Gauss.Bezout.rowBound (X := X) (Γ := F.gaussRows) (b := Member.degree s 0) (by simpa [funext rank] using h) (by simp [funext rank])
  obtain ⟨𝒩, lim⟩ := Nets.exists_isLimit F.grids
  have row := lim.deg row; have col := lim.swap.deg col
  simp only [Nets.Deg, Samp.rank, top, lat_top] at row col rank
  obtain ⟨c, t⟩ := Component.Steady.tendsto_gap (k := k + 1) h rank (by positivity) le (ge.trans' (by gcongr; simp)) lim row col (alg ⊤)
  refine ⟨_, (t.const_sub (k * (1 / 2) ^ s.card)).congr fun z => sub_eq_of_eq_add' ?_⟩
  have e := congrFun ((gap_self (A := X.kernel) p (.refl _)).symm.trans (gap_add (by simpa) le)) z
  simpa only [span_ball, rank, twist_ball, add_zero] using! e

end RankTwoForms.Points.Far
