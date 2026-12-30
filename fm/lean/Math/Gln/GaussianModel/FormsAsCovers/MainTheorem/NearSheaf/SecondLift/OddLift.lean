import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.SumsOfTwists
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.OddMaps
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.FieldExtension.TameProduct
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.ThickAlongDivisor
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.DirectImage

set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Near.Second

open CategoryTheory QuaternionForms Grand Grand.Limit RamanujanBound RamanujanBound.Axes Finset Model Model.Over Filter Topology Tests.Filtration
open GaussianFoundations.Laurent (OpField Lies)
open GaussianFoundations.TestsBoundedBy (odd)
open Grand.Lift (Carrier)
open Language.Thick (coh)

variable {P R L : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} (Y : X.Over) {H h : (convex P).Convex} (e : Deg h = Deg H) [Ring R] [Algebra ℚ R] [BigLength R] [OpField L]

abbrev oddMap : Y.all.Map Y.all h H := ⟨(Submodule.inclusion e.le).toAddMonoidHom, Y.oddCopy, oddCopy_mem⟩

variable {Y} in
theorem oddCopy_central (x : Subring.center Y.Ring) : Y.oddCopy x = x := by
  obtain ⟨γ, k⟩ := exists_oddCopy_eq x.1
  obtain ⟨θ, -, θ', -, i, l⟩ := Y.hasSwaps γ x.1
  rw [k, ← l, Subring.mem_center_iff.1 x.2, mul_assoc, i, mul_one]

theorem isProper_oddMap : (oddMap Y e).IsProper := ⟨fun x => (oddCopy_central x).symm ▸ x.2, by
  have k (s : Y.Ring) : Y.again.ring s = s := funext fun n => congr($(GaussianFoundations.Laurent.UltraPower.map_id (F := Y.F)) (s n))
  simpa only [k, oddCopy_central] using! (Y.again.isProper (H := h) (H' := H) (polar e).2).spans⟩

def oddAxes := (isProper_oddMap Y e).axes

variable {Y} in
theorem oddAxes_of {g : Deg h} {s} (m : s ∈ Y.all.sec g) : (oddAxes Y e).ring (Y.all.of g s) = Y.all.of ((oddAxes Y e).deg g) (Y.oddCopy s) := (oddMap Y e).alg_of m

instance : Fact (oddAxes Y e).Affine := ⟨fun j => ((oddAxes Y e.symm).noZero j).imp fun n m => by
  refine Set.mem_of_eq_of_mem ((oddAxes Y e).ring.map_pow ..).symm (Ideal.mem_comap.1 <|
    Ideal.span_le.2 (Set.range_subset_iff.2 fun i => Ideal.mem_comap.2 (Ideal.subset_span (Set.mem_range.2 ⟨i, ?_⟩))) m)
  have m := value_mem ((Y.all.axes H).mem i)
  have z : Y.oddCopy (Y.all.value ((Y.all.axes H).x i)) = Y.all.value ((Y.all.axes H).x i) := oddCopy_central ⟨_, Subring.mem_center_iff.2 fun s => ((frame Y H).central i s).symm⟩
  have := of_value ((Y.all.axes H).mem i)
  generalize Y.all.value ((Y.all.axes H).x i) = s at *
  rw [← this, oddAxes_of e.symm m, z, oddAxes_of e (g := (oddAxes Y e.symm).deg _) m, z]; rfl⟩

variable {Y} [NeZero d] (V : Carrier Y.C R) {E : Y.Cx H} {γ : Deg h}

local notation "𝐟" => oddAxes Y e
local notation "𝐠" => AxesMap.deg 𝐟 (Axes.h (Y.all.axes h))
local notation "Ψ" => wildTensorOnComplex V 𝐟 𝐠

def pushed : PolyFun (Deg H) →ₗ[ℝ] PolyFun (Deg h) := PolyFun.comap (Submodule.inclusion e.le).toAddMonoidHom (polar e)

theorem hilbert_lift_eq_mlen_smul (E) : GradedComplexes.hilbert ((Ψ).obj E) = (moduleLength R V.V).toReal • pushed e (GradedComplexes.hilbert E) :=
  polyFun_ext fun a _ => .trans (finsum_congr fun j => (congrArg (_ * ·.toReal) (hl_derive_eq_mlen_mul V 𝐟 𝐠 E.obj a j)).trans (by rw [ENNReal.toReal_mul, mul_left_comm]; rfl))
    (mul_finsum ..).symm

theorem deg_sub (a b) : (𝐟).deg b + 𝐠 - ((𝐟).deg a + 𝐠) = (𝐟).deg (b - a) := (add_sub_add_right_eq_sub ..).trans rfl

open Transport in
theorem eventually_isoError (k : Transport.IsThick E) {v a : Deg H} {K η : ℝ} (n : IsConvex v.1) (dom : Dom (Y.all.rich H) (K • v) a) (p : 0 < η) (j) : ∀ᶠ θ : ℝ in 𝓝[>] 0,
    ∀ b c : Deg H, Dom (Y.all.rich H) v (b - a) → c - b = θ • v → ∀ s ∈ Y.all.sec ↑(c - b), IsUnit s → isoError ((coh j E).act b c (Y.all.of (c - b) s)) ≤ η := by
  filter_upwards [((k.tendsto (h := v) n).const_mul (cost d (K + 1))).eventually_le_const (u := η) (by simpa)] with θ l b c near eq s m u
  rw [eq] at m ⊢; rw [eq_add_of_sub_eq' eq]
  exact (isoError_le_lossAt ..).trans ((cost_lossAt_le_const_mul_loss (A := Y.all.rich H) (K := K + 1) (h := v) n ((dom.add near).congr (by module) (by module)) ..).trans
    ((mul_le_mul_of_nonneg_left (loss_le_thin (U := injective Y H) ⟨_, s, m, u, rfl⟩ (of_mem ..)) (cost_twist_constant_pos ..).le).trans l))

theorem thickOn_lift_of_isThick (k : Transport.IsThick E) (pos : 0 ≤ γ.1) : FormsAsCovers.Near.ThickOn (Y.all.cox h) γ ((Ψ).obj E) := by
  have size := len_coh_onCx V 𝐟 𝐠 E
  have rk := fun j {a b x} => rank_coh_act_onCx V 𝐟 𝐠 E j (a := a) (b := b) (x := x)
  generalize (Ψ).obj E = N at *
  refine Language.Thick.thick_along (comm := Language.Thick.commute_tower Y.tower) (show (Y.narrow h).IsThickComplex _ from fun j a => .of_forall fun t => ?_) (fun _ => Y.exists_central) pos
  generalize a + t • (Y.all.axes h).h = a
  refine forall₂_and.1 fun ε p => eventually_and.1 ?_
  obtain ⟨η, p, l⟩ := exists_pos_mul_lt p (moduleLength R V.V).toReal
  obtain ⟨K, dom⟩ := ((Transport.IsAmple.polar (A := Y.all.rich h)).eventually (a + (Y.all.axes h).h)).exists
  filter_upwards [eventually_isoError k (v := polar e) (a := (𝐟).deg a + 𝐠) (K := K) h.2 dom p j, Ioo_mem_nhdsGT one_pos] with θ k mem
  have zero : Transport.Dom (Y.all.rich H) (polar e) 0 := .zero h.2
  have down : Transport.Dom (Y.all.rich H) (polar e) (-(θ • polar e)) :=
    (Transport.Dom.of_abs (A := Y.all.rich H) (h := polar e) (x := θ) (y := 1) h.2 ((abs_of_pos mem.1).trans_le mem.2.le)).neg.congr (one_smul ..) rfl
  have key {b c : Deg h} {s u} (x : Transport.Dom (Y.all.rich H) (polar e) u) (m : s ∈ Y.all.sec ↑(c - b)) (unit : IsUnit s) (q : (𝐟).deg (b - a) = u) (q' : (𝐟).deg (c - b) = θ • polar e) :
      isoError ((coh j N).act b c (Y.all.of (c - b) s)) ≤ ε := by
    have := k ((𝐟).deg b + 𝐠) ((𝐟).deg c + 𝐠) (by rwa [deg_sub, q]) (by rw [deg_sub, q']) (Y.oddCopy s) (by rw [deg_sub]; exact oddCopy_mem m) (unit.map _)
    rw [deg_sub, isoError_eq] at this
    rw [isoError_eq, size, size, rk j (of_mem ..), oddAxes_of e m]
    linear_combination (moduleLength R V.V).toReal * this + l.le
  constructor <;> rintro _ ⟨s, ⟨m, u⟩, rfl⟩
  · have := key (b := a) (c := a + θ • (Y.all.axes h).h) zero (by rwa [add_sub_cancel_left]) u (by rw [sub_self]; rfl) (by rw [add_sub_cancel_left]; rfl)
    rw [isoError_eq, add_sub_cancel_left] at this
    change _ ≤ rank ((coh j N).act _ _ (Y.all.of (θ • (Y.all.axes h).h) s)) + _
    linarith only [this, rank_le_tgt ((coh j N).act a (a + θ • (Y.all.axes h).h) (Y.all.of (θ • (Y.all.axes h).h) s))]
  · have := key (b := a - θ • (Y.all.axes h).h) (c := a) down (by rwa [sub_sub_cancel]) u (by rw [sub_sub_cancel_left]; rfl) (by rw [sub_sub_cancel]; rfl)
    rw [isoError_eq, sub_sub_cancel] at this
    change _ ≤ rank ((coh j N).act _ _ (Y.all.of (θ • (Y.all.axes h).h) s)) + _
    linarith only [this, rank_le_src ((coh j N).act (a - θ • (Y.all.axes h).h) a (Y.all.of (θ • (Y.all.axes h).h) s))]

theorem isTame (F : Y.Sheaf H) (A : ∀ a, Frame Y.C ((((𝐟).res _).obj (F.M.twist 𝐠)).obj a)) (Θ : Y.C →+* L) (pos : 0 ≤ γ.1) :
    (rowsOf A Θ).IsTame γ (Y.all.axes h).h (pushed e F.hilbert) := by
  have rk {a b : Deg h} (m : 1 ∈ Y.all.sec ↑(b - a)) : Mx.rk ((rowsOf A Θ).act a b (Y.all.of (b - a) 1)) = Model.reach F.M ((𝐟).deg a + 𝐠) ((𝐟).deg b + 𝐠) 1 := by
    refine (Frame.rk_copy ..).trans ?_
    rw [res_act 𝐟 _ (of_mem ..), oddAxes_of e m, Model.reach, deg_sub, Y.oddCopy.map_one]; rfl
  refine ⟨fun {g} c => ?_, fun {g} c => ?_, fun {g} c => ?_⟩
  · have _ (a : Deg h) : IsLat Y.C ((((𝐟).res _).obj (F.M.twist 𝐠)).obj a) := F.plain.space _
    have := (good_iff_exact (g := g)).1 (fun n => (AxesMap.Affine.good_iff (f := 𝐟) (M := F.M.twist 𝐠) Fact.out).2 (good_twist.2 (F.regular _
      (Set.mem_of_eq_of_mem (add_right_comm g.1 ..) ((convex P).Convex.add_mem c (nsmul_mem h.2 n)))))) 0
    rw [zero_smul, add_zero] at this
    exact splits_rowsOf A Θ this
  · have := rk (Y.all.one_mem_sub g)
    rw [sub_self, of_one, reach_one] at this
    exact this.trans (F.hilbert_eq (g := (𝐟).deg g + 𝐠) c).symm
  rw [add_sub_cancel_right] at c
  have convex : IsConvex ((𝐟).deg g + 𝐠).1 := Divisors.add_mem c h.2
  rw [show pushed e F.hilbert g = dim F.M ((𝐟).deg g + 𝐠) from F.hilbert_eq convex]
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ?_
  obtain ⟨η, z, k⟩ := F.isThickCx.exists_le ((𝐟).deg g + 𝐠) 0 p
  filter_upwards [eventually_slight ((𝐟).deg γ) z, eventually_slight γ one_pos, eventually_mem_nhdsWithin] with δ s t (o : 0 < δ)
  have one : 1 ∈ Y.all.sec ↑(g + δ • γ - g) := Y.all.one (by rw [add_sub_cancel_left]; exact smul_nonneg o.le pos)
  replace k := k ((𝐟).deg g + 𝐠) ((𝐟).deg (g + δ • γ) + 𝐠) (by rw [sub_self, ← zero_smul ℝ]; exact slight_smul (by simpa using z.le))
    (by rw [deg_sub, add_sub_cancel_left]; exact s) 1 (by rw [deg_sub]; exact one) isUnit_one
  rw [F.isoError_coh convex (Set.mem_of_eq_of_mem (show g.1 + δ • γ.1 + h.1 = g.1 + ((1 : ℝ) • h.1 + δ • γ.1) by module) ((Summit.convex P).Convex.add_mem c t.1)),
    loss_eq (F.finite _) (F.finite _)] at k
  rw [show ((Y.all.cox h).form (δ • γ)).x = Y.all.of (g + δ • γ - g) 1 by rw [add_sub_cancel_left]; exact ite_eq_left (smul_nonneg o.le pos), rk one,
    Metric.mem_closedBall, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 (reach_le_left (F.finite _)))]
  linarith only [k, reach_le_right (a := (𝐟).deg g + 𝐠) (s := 1) (F.finite ((𝐟).deg (g + δ • γ) + 𝐠))]

theorem isTame_corner {F : Copy.Rows L (Y.all.deg h)} {c χ} (t : F.IsTame γ c χ) {x : L} (i : x * x = x) : (F.map (Copy.corner i)).IsTame γ c (‖x‖ • χ) := by
  refine ⟨fun m => ?_, fun m => (Copy.rk_part ..).trans (congrArg _ (t.rank m)), fun m => ((t.thick m).const_mul _).congr fun _ => (Copy.rk_part ..).symm⟩
  obtain ⟨u, v, k⟩ := t.splits m
  refine ⟨fun T U => (u T U).map (Copy.corner i), fun T U => (v T U).map (Copy.corner i), fun T U => .trans ?_ ((congrArg (Matrix.map · (Copy.corner i)) (k T U)).trans ?_)⟩
  · ext; simp [Matrix.sum_apply, Matrix.mul_apply]
  · split <;> simp

variable (d) in
abbrev width : ℕ := (scale d).b₁.toNat + 1

set_option maxHeartbeats 1000000 in
theorem exists_kernels [Algebra ℚ L] {ℓ} (small : HasNorm Y γ ℓ (slack d)) (pos : 0 ≤ γ.1) {M : Y.Mod H} (tidy : Tidy M) (A : Shown M) (T : Y.C →+* L)
    (o : ∀ {x}, Lies (.range odd) x → Lies (.range odd) (T x)) {C : ℕ} (many : width d ≤ C) (big : Copy.share (scale d) * price (scale d) * (2 * (scale d).C ^ 2) ≤ C) :
    ∃ (Z : Near.Copy L) (ρ : Hall.Angles.RankFn (Y.Cx H)), IsHeart C (polar e) (Copy.share (scale d) • euler Y e ℓ) ρ ∧ (∀ E : Y.Cx H, ∀ᶠ j : ℤ in cofinite, ρ.dim (E⟦j⟧) = 0) ∧
      Nonempty (Second.Kernels 𝐟 (width d) A.frame {g | IsConvex g.1} (Z.T.comp (T.comp (regroupRingHom Y))) (rankOf ρ)) := by
  choose D same proj using small.exists_deformedStability pos 1 (by simp)
  have tame (j : Index {g : Deg H | IsConvex g.1}) := isTame e (tidy.twists j.2.2).sheaf (frames 𝐟 A.frame j.2.1) (T.comp (regroupRingHom Y)) pos
  have lifts {F : Copy.Rows L (Y.all.deg h)} {χ} (t : F.IsTame γ (Y.all.axes h).h χ) : F.Lifts D ((charge h Y + (1 : ℝ) • ℓ) χ) := fun R _ _ _ V =>
    ⟨⟨fun n => t.good V (Divisors.add_mem (nsmul_mem h.2 n) h.2), (t.cx V).2, (same R).ge _ (by apply Copy.Rows.IsTame.thickOn <;> exact t)⟩,
      (Copy.len_heart _).trans ((proj R _).trans ((congrArg _ (show GradedComplexes.hilbert (t.cx V) = (moduleLength R V.V).toReal • χ by apply Copy.Rows.IsTame.hilbert <;> exact t)).trans (LinearMap.map_smul ..)))⟩
  obtain ⟨Z⟩ := Copy.nonempty_lifted (deform := D) (E := fun j : Index {g : Deg H | IsConvex g.1} => rowsOf (frames 𝐟 A.frame j.2.1) (T.comp (regroupRingHom Y)))
    (fun j => on_frames 𝐟 A.frame (T.comp (regroupRingHom Y)) (fun a b g x m k i j => o <| A.lies_mat A (fun c v => by
      obtain ⟨s, n, rfl⟩ := exists_of m
      have l : Y.oddCopy s ∈ Y.all.sec ↑(b - a) := k ▸ oddCopy_mem n
      rw [oddAxes_of e n, k]
      refine (mul_mul (toEven_mem (const_mem_sub ..)) l v).trans (.trans ?_ (mul_mul l (toEven_mem (const_mem_sub ..)) v).symm)
      rw [show Y.toEven (Y.const c) * Y.oddCopy s = Y.oddCopy s * Y.toEven (Y.const c) from funext fun _ => (Variety.evenEmbedding_apart_oddEmbedding ..).commute]) i j) _)
    fun j _ i => (LinearMap.map_smul ..).subst (lifts (isTame_corner (tame j) i))
  let V : Carrier Y.C Z.R := ⟨Z.M.V, Z.M.φ.comp (T.comp (regroupRingHom Y)), Z.M.fin⟩
  have mem {E} (k : Transport.IsThick E) := (same Z.R).ge _ (thickOn_lift_of_isThick e V k pos)
  refine ⟨Z.toCopy, ranks (D Z.R) (𝕂 := Y.all.cox h) pos (same _) V 𝐟, ⟨fun {E} k => ranks_euler _ _ _ _ (V := V) Z.pos (mem k) ?_,
    fun {_ g} k dom _ => ranks_outside _ _ _ (𝕃 := Y.all.rich h) (g := Submodule.inclusion e.ge g) dom 𝐟 (V := V) Z.pos big le_sup_right many (mem k),
    fun {E g} _ dom => ranks_size _ _ _ (𝕃 := Y.all.rich h) (g := Submodule.inclusion e.ge g) dom 𝐟 (V := V) Z.pos big E⟩, ranks_bounded _ _ _ _ _,
    nonempty_kernels Z _ _ (fun j => (tidy.twists j.2.2).sheaf.cx.2) (fun j => (lifts (tame j) _ _).1) fun u k i j => o (A.lies_mat A (fun c v => ?_) i j)⟩
  · exact (proj _ _).trans ((congrArg _ (hilbert_lift_eq_mlen_smul e V E)).trans ((LinearMap.map_smul ..).trans (congrArg (fun x => _ * (charge h Y + x) (pushed e (GradedComplexes.hilbert E))) (one_smul ℝ ℓ))))
  · simp only [Model.Over.mul, sub_self]; exact u.comm k k _ v

end FormsAsCovers.Summit.Near.Second
