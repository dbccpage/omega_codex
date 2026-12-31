import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Interior.SubmoduleLimit

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand.Variety Filter Topology Products Products.Rough Finset
open Grand.Limit (Divisors IsConvex)
open Transport (Dom IsAmple cost cost_twist_constant_pos)
open Language.Thick (coh)
open Prime.Split (len_sq rank_sq)
open scoped NNReal

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} [NeZero d] {F Ω ι : Type} [OpField F] [OpField Ω]
  {E : Y.Sheaf H} [HasLengths E.M] {L : Model.Over.Flat fun _ => E.M} [Consts Y.C F] [Serves Y.C F] {S : Prime.Yoneda.Exchange Y.C F} {T : Prime.Yoneda.NearSectionPair H S} {φ : F →ₒ Ω}
  {W : Prime.Yoneda.Plane S φ T.reserved} {U : GradedSubmodules E.M} {b h o z z' : Deg H} {𝒰 : Ultrafilter ι} {m p : ι → ℝ} {e δ : ℝ} {f g : Deg H → ℝ}

section
open Transport RamanujanBound.Axes Tests.Filtration

theorem exists_charted {t : Deg H} (am : IsAmple (Y.all.rich H) t) : ∃ (𝔸 : _) (x : Fin (d + 1) → Subring.center Y.Ring), Lat.Divides Y x t (d • t.1) ∧ Transport.Same (Y.all.axes H) 𝔸 ∧ 𝔸.h = t ∧
    ∀ i, (x i).1 ∈ Y.all.sec t ∧ 𝔸.x i = Y.all.of t (x i) := by
  obtain ⟨x, chart, m, -⟩ := Y.all.params am.cv
  obtain ⟨n, l⟩ := (tendsto_natCast_atTop_atTop.eventually ((IsAmple.polar (A := Y.all.rich H)).eventually ((d + 1) • t))).exists
  replace l : IsConvex (n • Tests.Space.polar H - (d + 1) • t : Deg H).1 := convex_of l.minus (by rw [Nat.cast_smul_eq_nsmul]; rfl)
  refine ⟨am.axesOf (Y.all.of t <| x ·) (fun _ => Tests.Filtration.of_mem ..) fun i y => (Subring.mem_center_iff.1 (Y.all.cen t (x i)).2 y).symm, x, FormsAsCovers.Summit.Products.Spans.divides_of_isChart Y chart,
    same_of_left am fun j => ⟨n, ?_⟩, rfl, fun i => ⟨m i, rfl⟩⟩
  obtain ⟨s, k, e⟩ := Tests.Filtration.exists_of (SetLike.pow_mem_graded n ((Y.all.axes H).mem j))
  obtain ⟨b, p, rfl⟩ := Summit.Model.exists_sum_of_koszul (N := fun j => Y.all.sec ((n • Tests.Space.polar H - (d + 1) • t : Deg H).1 + j • t.1))
    (Y.sec_le (sub_add_cancel (n • Tests.Space.polar H : Deg H).1 ((d + 1) • t.1)).ge k) fun _ => Summit.Model.Over.koszul_of_isChart chart l
  have eq : n • Tests.Space.polar H - (d + 1) • t + d • t + t = n • Tests.Space.polar H := by module
  rw [← e]
  refine (sum_induction _ (fun s => s ∈ Y.all.sec (n • Tests.Space.polar H : Deg H) ∧ Y.all.of (n • Tests.Space.polar H) s ∈ Ideal.span (.range (Y.all.of t <| x ·)))
    (fun _ _ u v => ⟨add_mem u.1 v.1, Tests.Filtration.of_add u.1 v.1 ▸ add_mem u.2 v.2⟩) ⟨zero_mem _, by
      rw [left_eq_add.1 ((congrArg _ (add_zero 0).symm).trans (Tests.Filtration.of_add (zero_mem (Y.all.sec (n • Tests.Space.polar H : Deg H))) (zero_mem _)))]; exact zero_mem _⟩
    fun i _ => ⟨eq ▸ Y.all.mul (p i) (m i), ?_⟩).2
  rw [Tests.Filtration.of_mul (g := n • Tests.Space.polar H - (d + 1) • t + d • t) (p i) (m i) eq]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

end

open Prime.Yoneda
open Free (act)
open Model.Over hiding Flat

omit [NeZero d] in
theorem multiple (c : IsConvex h.1) (n : ℕ) : IsConvex (n • h).1 := nsmul_mem (S := cone H) c n

theorem defect_sq_le_defect_whole (𝔸 : Axes (Y.all.deg H) d) : Robustness.Ranks.koszulHomologyLength₃ 𝔸 (Prime.Split.sq ⊤ U) b ≤ submoduleKoszulLength 𝔸.cen 𝔸.h (Prime.Split.whole U) b := by
  have one (a b) (e : b = a) : (U.1 b).comap (E.M.act a b 1).hom = U.1 a ∧ (Submodule.map (E.M.act a b 1).hom ⊤).map (U.1 b).mkQ = ⊤ := by subst e; simp
  have := Prime.Split.defect_subquotient_comap_le (a := b) (Z := ⊤) (T := Prime.Split.whole U) 𝔸 (.central E.M 0 1) fun a => (one a _ (add_zero a)).2
  rwa [show (Shifted.central E.M 0 1).comap U = U from GradedSubmodules.ext fun a => (one a _ (add_zero a)).1, add_zero] at this

variable (T o f) in
structure HasRates : Prop where
  unit {a b : Deg H} {n φ} : (X.val n · φ) = (b - a).1 → f a = f b
  rate {b : Deg H} : IsConvex b.1 → ∃ r, Grows (fun v => f (b + o + T.deg v)) r

variable (T o f b δ) in
def Often : Prop := ∃ᶠ i : ℕ in atTop, f (b + o + T.deg (i, i)) ≤ δ * i ^ 2

theorem HasRates.add_mul (x : HasRates T o f) (y : HasRates T o g) (c : ℝ) : HasRates T o fun a => f a + c * g a :=
  ⟨fun e => by rw [x.unit e, y.unit e], fun p => let ⟨_, a⟩ := x.rate p; let ⟨_, b⟩ := y.rate p; ⟨_, (Tendsto.add a (b.const_mul c)).congr fun _ => by ring⟩⟩

theorem HasRates.shift (x : HasRates T o f) (c : IsConvex h.1) : HasRates T o fun a => f (a + h) :=
  ⟨fun e => x.unit (by rwa [add_sub_add_right_eq_sub]), fun {b} p => by simpa only [add_right_comm _ h] using x.rate (b := b + h) (Divisors.add_mem p c)⟩

theorem HasRates.le (x : HasRates T o f) (c : IsConvex b.1) (l : Often T b o δ f) : ∃ r ≤ δ, Grows (fun v => f (b + o + T.deg v)) r := (x.rate c).imp fun _ k =>
  ⟨isClosed_Iic.mem_of_frequently_of_tendsto ((l.and_eventually (eventually_gt_atTop 0)).mono fun i ⟨l, p⟩ => (div_le_iff₀ (by positivity : (0 : ℝ) < i * i)).2 (l.trans_eq (by ring)))
    (Tendsto.comp k tendsto_atTop_diagonal), k⟩

variable (L W o z z' 𝒰 m p e) in
structure IsDyadic : Prop where
  taut : IsTaut E.M
  pencils : W.HasPencils
  order : Nonempty (Order Y.C F)
  rows : ∀ b : Deg H, IsConvex b.1 → T.Ample L (b + o)
  start : IsConvex o.1
  fit : IsFit L T
  slant : Slant X (0 : Deg H).1 z.1 z'.1 e
  small : e ≤ 2
  legs : AreLegs z z' T
  ray : IsRay 𝒰 m p
  whole : ∃ α β : ℕ, ∀ i, ∃ a b : ℕ, m i + p i = (β + 1) * 2 ^ a ∧ m i = (α + 1) * 2 ^ b

namespace IsDyadic
variable (bed : IsDyadic L W o z z' 𝒰 m p e)
include bed

local notation "𝐥" => long 0 0 z z' m p

theorem le : ∀ᶠ i in 𝒰, m i ≤ p i := bed.ray.eventually (.of_forall eventually_ge_atTop)

theorem eventually_of_grows {r} (x : HasRates T o f) (k : Grows (fun v => f (b + o + T.deg v)) r) (l : r ≤ δ) (pos : 0 < δ) {t : ℕ} (one : 0 < t) :
    ∀ᶠ i in 𝒰, f (b + o + t • 𝐥 i) ≤ 4 * t ^ 2 * (δ * (p i * m i)) := by
  obtain ⟨⟨a, b⟩, k⟩ := eventually_atTop.1 (k.eventually_le_const (l.trans_lt (lt_two_mul_self pos)))
  filter_upwards [bed.ray.eventually (q := fun m _ => (a : ℝ) ⊔ b ≤ m) ((eventually_ge_atTop _).mono fun _ l => .of_forall fun _ => l), bed.le] with i big le
  obtain ⟨u, v, e₁, e₂⟩ : ∃ u v : ℕ, m i + p i = u ∧ m i = v := let ⟨α, β, k⟩ := bed.whole; let ⟨a, b, k⟩ := k i; ⟨(β + 1) * 2 ^ a, (α + 1) * 2 ^ b, mod_cast k⟩
  obtain ⟨⟨_, _, same⟩, m0, p0⟩ := And.intro (bed.legs (t * u) (t * v)) (bed.ray.pos i)
  specialize k (t * u, t * v) ⟨le_mul_of_one_le_of_le one (Nat.cast_le.1 ((le_of_max_le_left big).trans (by linarith))), le_mul_of_one_le_of_le one (Nat.cast_le.1 ((le_of_max_le_right big).trans e₂.le))⟩
  dsimp only at k
  rw [Nat.cast_mul, Nat.cast_mul, ← e₁, ← e₂, div_le_iff₀ (by positivity)] at k
  refine le_of_eq_of_le (x.unit (same.trans ?_)) (k.trans ?_)
  · ext; simp [twists, whole_apply, ← e₁, ← e₂]; ring
  nth_grw 1 [le]; linarith only

theorem eventually_le (x : HasRates T o f) (c : IsConvex b.1) (l : Often T b o δ f) (pos : 0 < δ) {t : ℕ} (one : 0 < t) :
    ∀ᶠ i in 𝒰, f (b + o + t • 𝐥 i) ≤ 4 * t ^ 2 * (δ * (p i * m i)) := let ⟨_, l, k⟩ := x.le c l; bed.eventually_of_grows x k l pos one

variable (fg : ∀ a, (U.1 a).FG)
include fg

theorem rates_row : HasRates T o (Prime.Split.row U) := by
  refine ⟨fun e => (ex_of_le le_top).trans ((congrArg₂ _ (dim_eq_of_unit_twist (⊤ : GradedSubmodules E.M) e) (dim_eq_of_unit_twist U e)).trans (ex_of_le le_top).symm), fun c => ?_⟩
  choose r k using fun V : GradedSubmodules (moved ((Function.Embedding.refl _).trans T.free) L) => exists_hasRate V bed.pencils bed.rows bed.order.some c
  exact ⟨_, (Tendsto.sub (k ⊤) (k (lift L _ U))).congr fun v => (sub_div ..).symm.trans (congrArg (· / _) ((ex_of_le le_top).symm.trans (row_lift bed.fit.big bed.taut fg)))⟩

set_option maxHeartbeats 800000 in
theorem hasRates_defect {y : Fin (d + 1) → Subring.center Y.Ring} (mem : ∀ j, (y j).1 ∈ Y.all.sec h) (cv : IsConvex h.1) : HasRates T o (submoduleKoszulLength (Y.all.cen h <| y ·) h U) := by
  refine ⟨defect_eq_of_unit_twist _ _, fun {b} c => ?_⟩
  let J := Function.Embedding.refl Site
  simp only [← defect_lift_eq (L := L) (J := J.trans T.free) bed.fit.big bed.taut fg mem]
  generalize lift L (J.trans T.free) U = V
  have row (A : Finset (Fin (d + 1))) : IsConvex (b + #A • h).1 := Divisors.add_mem c (multiple cv _)
  have f (A B : Finset _) : (T.room Set.countable_empty).Fresh (b + #A • h + o) (b + #B • h + o) (QuaternionForms.move T.free fun _ => (Koszul.coef y B A).1) :=
    mover_center J (Koszul.coef y B A) ▸ fresh_left _ (by simp) (by rw [add_sub_add_right_eq_sub, add_sub_add_left_eq_sub]; exact coef_sec mem A B)
  choose s rate using fun A => exists_hasRate V bed.pencils bed.rows bed.order.some (row A)
  obtain ⟨r, grows⟩ := exists_grows bed.pencils bed.rows row bed.order.some
      (M := fun v => (Submodule.pi .univ fun A => V.1 (b + Finset.card A • h + o + T.deg v)).map (NearSectionPair.push L (fun B A => (f A B).free.maps E.M) v)) (by
    rintro v w z m _ ⟨_, ⟨x, k, rfl⟩, rfl⟩
    refine ⟨fun j => act L _ _ (Y.steady z) (x j), fun j _ => keeps_scalar (by simpa using m) (k j trivial), funext fun r => ?_⟩
    rw [NearSectionPair.on_scalar, NearSectionPair.push_apply, NearSectionPair.push_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(f j r).lim, (f j r).lim, Free.act_act L (steady_mem (by simpa using m)) (f j r).mem, Free.act_act L (f j r).mem (steady_mem (by simpa using m)), (NearSectionPair.commute_steady z _).eq])
  refine ⟨_, ((tendsto_finsetSum .univ fun A _ => rate A).sub (grows.const_mul 2)).congr fun v => ?_⟩
  rw [← Finset.sum_div, mul_div, ← sub_div]
  refine congrArg (· / _) (.trans (congrArg (fun f => _ - 2 * dm (Submodule.map f _)) (LinearMap.ext fun w => funext fun B => ?_))
    (defect_koszul_rows V mem (c := fun A => b + #A • h + o + T.deg (Prime.Yoneda.whole v)) fun _ => by abel).symm)
  rw [NearSectionPair.push_apply, LinearMap.pi_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun A _ => by rw [(f A B).lim, moved_act _ L (coef_sec mem A B) (by abel), left_trans, mover_center]; rfl

omit bed fg in
theorem defect_whole (𝔸) [Transport.Same (Y.all.axes H) 𝔸] (x : IsConvex 𝔸.h.1) (y : IsConvex b.1) : submoduleKoszulLength 𝔸.cen 𝔸.h (Prime.Split.whole U) b = submoduleKoszulLength 𝔸.cen 𝔸.h U b := by
  have k := Rough.submoduleKoszulLength_map_two_of_three (z := 𝔸.cen) 𝔸.mem (GradedSubmodules.proj U) ⊤ b
  rw [(isSheaf_of E).submoduleKoszulLength_top_eq_zero 𝔸 x y, show ⊤ ⊓ pre (GradedSubmodules.proj U) ⊥ = U from GradedSubmodules.ext fun _ => (top_inf_eq _).trans (Submodule.ker_mkQ _),
    show GradedSubmodules.map (GradedSubmodules.proj U) ⊤ = ⊤ from GradedSubmodules.ext fun _ => (Submodule.map_top _).trans (Submodule.range_mkQ _)] at k
  linarith only [k.2.1, k.2.2]

set_option maxHeartbeats 1200000 in
theorem eventually_smooth (R : ℕ) (c : IsConvex b.1) (am : IsAmple (Y.all.rich H) h) (pos : 0 < δ)
    (flaws : ∀ j ≤ slantCount d R, ∀ 𝔸 [Transport.Same (Y.all.axes H) 𝔸], 𝔸.h = h → Often T (b + j • h) o δ (submoduleKoszulLength 𝔸.cen h (Prime.Split.whole U))) :
    ∀ᶠ i in 𝒰, ∀ 𝔸 [Transport.Same (Y.all.axes H) 𝔸] (y : Fin (d + 1) → Subring.center Y.Ring), 𝔸.h = h + 𝐥 i → (∀ j, (y j).1 ∈ Y.all.sec 𝔸.h ∧ 𝔸.x j = Y.all.of 𝔸.h (y j)) →
      ∀ k ≤ R, ∀ t ≤ R, 0 < t → Robustness.Ranks.koszulHomologyLength₃ 𝔸 (Prime.Split.sq ⊤ U) (b + o + k • h + t • 𝐥 i) ≤ (2 * longTwistFlawConstantCost d R + 1) * (δ * (p i * m i)) := by
  obtain ⟨𝔹, x, div, _, rfl, eq⟩ := exists_charted am
  let K := torsion (.refl _) L T
  have tors : ∀ ⦃a : Deg H⦄, IsConvex a.1 → K.1 a = T.generic (L := L) ⊥ a := fun _ _ => rfl
  have null := isTorsion _ L T E.regular bed.fit.thick bed.fit.big bed.slant bed.legs tors bed.fit.null
  have row (j : ℕ) : IsConvex (b + j • 𝔹.h).1 := Divisors.add_mem c (multiple am.nef j)
  have row' (j : ℕ) : IsConvex (b + o + j • 𝔹.h).1 := Divisors.add_mem (Divisors.add_mem c bed.start) (multiple am.nef j)
  have main := (exists_defect_map_proj_le d (2 * R + 3)).choose_spec.choose_spec.2 (o := b + o) (N := lift L _ U) bed.slant (bed.small.trans (by norm_cast; omega)) null (Divisors.add_mem c bed.start) am.nef div
    (fun j => (exists_hasRate (lift L _ U) bed.pencils bed.rows bed.order.some (row j)).imp fun _ k =>
      (add_right_comm b _ o ▸ k).hasRank bed.fit bed.slant bed.legs tors ⟨0, 1, Y.all.one (by simp [twists]), isUnit_one⟩ (row' j))
    (fun j l => ((bed.hasRates_defect fg (eq · |>.1) am.nef).le (row j) ((flaws j (slantCount_def d R ▸ l) 𝔹 rfl).mono fun i l => by
      rwa [defect_whole (b := b + j • 𝔹.h + o + T.deg (i, i)) 𝔹 am.nef
        (Divisors.add_mem (Divisors.add_mem (row j) bed.start) (T.isConvex (by simp [Prod.le_def]))),
        show 𝔹.cen = (Y.all.cen 𝔹.h <| x ·) from funext fun j => Subtype.ext (eq j).2] at l)).imp fun _ => .imp_right fun k => k.congr fun v => by
          obtain ⟨_, _, k⟩ := bed.legs v.1 v.2
          dsimp only; rw [defect_lift_eq bed.fit.big bed.taut fg (eq · |>.1)]
          exact congrArg (· / _) (defect_eq_of_unit_twist _ _ (k.trans (by ext; simp [twists, whole_apply]; ring))).symm) pos.le (lt_two_mul_self pos)
  have tiny (k t : ℕ) := eventually_imp_distrib_left.2 fun p : 0 < t => bed.eventually_of_grows (f := (dm <| K.1 ·)) (b := b + k • 𝔹.h) (δ := δ / 2 ^ (d + 1) / (4 * t ^ 2))
    ⟨dim_eq_of_unit_twist K, fun c => ⟨_, bed.fit.null (Divisors.add_mem c bed.start)⟩⟩ (bed.fit.null (Divisors.add_mem (row k) bed.start)) (by positivity) (by positivity) p
  filter_upwards [bed.ray.eventually main, bed.ray.fits 1 (R := 2 * R + 3) (by omega), (Set.finite_Iic R).eventually_all.2 fun t (l : t ≤ R) => bed.ray.fits t (R := 2 * R + 3) (by omega),
    (Set.finite_Iic (R + (d + 1))).eventually_all.2 fun k _ => (Set.finite_Iic (R + (d + 1))).eventually_all.2 fun t _ => tiny k t] with i main one fits tiny 𝔸 _ y deg same k lk t lt t0
  have leg : IsConvex (𝐥 i).1 := by rw [long, zero_add]; simpa using bed.slant.isConvex one.nonneg
  replace main := main one (fits t lt) k (by omega) 𝔸 (by simp [deg])
  rw [← longTwistFlawConstantCost_def, show twists 0 z z' (t * m i, t * (m i + p i), t * m i) = t • 𝐥 i by ext; simp [twists]; ring] at main
  have cen : 𝔸.cen = (Y.all.cen 𝔸.h <| y ·) := funext fun j => Subtype.ext (same j).2
  grw [defect_sq_le_defect_whole, defect_whole (b := b + o + k • 𝔹.h + t • 𝐥 i) 𝔸 (deg ▸ Divisors.add_mem am.nef leg) (Divisors.add_mem (row' k) (multiple leg t)), cen,
    ← defect_lift_eq (L := L) (J := (Function.Embedding.refl _).trans T.free) bed.fit.big bed.taut fg (same · |>.1), ← cen, (Rough.submoduleKoszulLength_map_two_of_three (z := 𝔸.cen) 𝔸.mem (GradedSubmodules.proj K) _ _).1, main,
    show submoduleKoszulLength 𝔸.cen 𝔸.h _ _ ≤ _ from (sub_le_self _ (mul_nonneg two_pos.le (ex_nonneg ..))).trans_eq (Prime.Split.dim_chains _),
    sum_le_card_nsmul _ _ (δ / 2 ^ (d + 1) * (p i * m i)) fun A _ => ?_]
  · exact le_of_eq (by simp; field_simp; ring)
  have := card_finset_fin_le A
  exact (dim_submodule_mono (inf_le_right.trans (Submodule.ker_mkQ (K.1 _)).le)).trans (le_of_eq_of_le (congrArg (dm <| K.1 ·) (by rw [deg]; ext; simp [twists]; ring))
    ((tiny (k + #A) (Nat.add_le_add lk this) (t + #A) (Nat.add_le_add lt this) (by omega)).trans_eq (by field_simp)))

end IsDyadic
end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
