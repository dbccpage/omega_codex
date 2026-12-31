import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.DataFromHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.InteriorSplitting

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Term
open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Powers Model Model.Over
open Products.Lat (Stage Mult Presented Leg Dir Margins)
open Products.Steps (tick)
open Yoneda (Sites ClosureSquareData Decides)
open FormsAsCovers.Summit.Prime.Ends (Ready StepScaleParameters corner generic)
open UltraPower (diag)
open Closed

local notation "Cv" => Grand.Limit.IsConvex

open Products.Generic (relations)

variable {P ι : Type} [Limit.Divisors P] {d : ℕ} {X : Model P d} {H : (convex P).Convex}

theorem coker_sup {K A : Type} [OpField K] [AddCommGroup A] [Module Kᵐᵒᵖ A] [IsLat K A] (p f : Module.End Kᵐᵒᵖ A) :
    Products.xs ⊤ (f.range ⊔ p.ker) = Yoneda.len p - Yoneda.len (p ∘ₗ f) := by
  rw [Products.xs, ← Submodule.comap_map_eq, ← Rk.map_left, Submodule.map_top, ← LinearMap.range_comp]; exact (Yoneda.mass_sub (LinearMap.range_comp_le_range ..)).symm

theorem _root_.FormsAsCovers.Summit.Prime.Ends.Lim.excess_top_range_sup_pi_eq {Y : X.Over} {M : Y.Mod H} {V : Ends.Wide Y H} [∀ a, IsLat Y.C (M.obj a)] [∀ a, IsLat Y.flat.C (V.obj a)] (J : Ends.Lim M V) {α : Type} [Fintype α]
    {a : α → Deg H} {Z : ∀ i, Submodule _ (M.obj (a i))} {Z' : ∀ i, Submodule _ (V.obj (a i))} (fills : ∀ i, J.Fills (Z i) (Z' i)) (f : Module.End Y.Cᵐᵒᵖ (∀ i, M.obj (a i)))
    (g : Module.End Y.flat.Cᵐᵒᵖ (∀ i, V.obj (a i))) (sends : ∀ (v : _ → ∀ i, M.obj (a i)) j, g (fun i => J.vec _ (v · i)) j = J.vec _ fun q => f (v q) j) :
    Products.xs ⊤ (g.range ⊔ .pi .univ Z') = Products.xs ⊤ (f.range ⊔ .pi .univ Z) := by
  choose p Q s x y using (fills · |>.exists_ker)
  have key (f : Module.End Y.Cᵐᵒᵖ (∀ i, M.obj (a i))) (g : Module.End Y.flat.Cᵐᵒᵖ (∀ i, V.obj (a i)))
      (k : ∀ (v : _ → ∀ i, M.obj (a i)) j, g (fun i => J.vec _ (v · i)) j = J.vec _ fun q => f (v q) j) : Yoneda.len (.piMap Q ∘ₗ g) = Yoneda.len (.piMap p ∘ₗ f) := by
    obtain ⟨U, e, t⟩ := J.map (a := a) (b := a) fun _ => .piMap p ∘ₗ f
    refine .trans (congrArg _ (LinearMap.ext fun v => funext fun j => ?_)) (tendsto_nhds_unique t tendsto_const_nhds)
    choose w eq using fun i => J.onto _ (v i)
    obtain rfl := funext eq
    exact ((congrArg (Q j) (k (fun q i => w i q) j)).trans (s j _)).trans (e (fun q i => w i q) j).symm
  rw [show Submodule.pi .univ Z = (LinearMap.piMap p).ker by ext; simp [funext_iff, ← x], show Submodule.pi .univ Z' = (LinearMap.piMap Q).ker by ext; simp [funext_iff, ← y], coker_sup, coker_sup]
  exact congrArg₂ _ (key .id .id fun _ _ => rfl) (key f g sends)

theorem map_block {Y : X.Over} (M : Y.Mod H) {α I G : Type} [Fintype α] [AddCommGroup G] (a : α → Deg H) (s) (v : I → _) (j) (f : (I → M.obj (a j)) →+ G) :
    f (fun q => Model.block M a a s (v q) j) = ∑ i, f fun q => (M.act (a i) (a j) (s j i)).hom (v q i) := by
  rw [← map_sum]; exact congrArg f (funext fun q => by simp [Model.block])

theorem map_coef {A B G : Type} [CommRing A] [CommRing B] [AddCommGroup G] {k : ℕ} (f : A →+ G) (g : B →+ G) {x : Fin k → A} {y : Fin k → B} {U T}
    (h : U.card = T.card + 1 → ∀ i, f (x i) = g (y i)) : f (RamanujanBound.Koszul.coef x U T) = g (RamanujanBound.Koszul.coef y U T) := by
  simp only [RamanujanBound.Koszul.coef, map_sum]
  refine Finset.sum_congr rfl fun i m => ?_
  split
  exacts [by rw [map_zsmul, map_zsmul, h (‹_ = T› ▸ (Finset.card_erase_add_one m).symm)], by rw [map_zero, map_zero]]

set_option maxHeartbeats 1000000 in
theorem _root_.FormsAsCovers.Summit.Prime.Ends.Lim.fault_eq {Y : X.Over} {M : Y.Mod H} {V : Ends.Wide Y H} (space : ∀ a, IsLat Y.C (M.obj a)) (flat : ∀ a, IsLat Y.flat.C (V.obj a)) (J : Ends.Lim M V) {k : ℕ}
    {a : Finset (Fin k) → Deg H} {e} (step : ∀ U T, U.card = T.card + 1 → a U = a T + e) {Z : ∀ a, Submodule _ (M.obj a)} {Z' : ∀ a, Submodule _ (V.obj a)} (fills : ∀ a, J.Fills (Z a) (Z' a))
    (act p q r) (x : Fin k → Subring.center (Y.all.Alg H)) (y : Fin k → Subring.center (Y.flat.all.Alg H)) : letI N : Y.flat.Mod H := ⟨V.obj, act, p, q, r⟩
    (∀ j a, J.Sends (M.act a (a + e) (x j)).hom (N.act a (a + e) (y j)).hom) →
      2 * Products.xs ⊤ ((Model.block N a a (RamanujanBound.Koszul.coef y · · |>.1)).range ⊔ .pi .univ (Z' <| a ·)) - Products.xs ⊤ (Submodule.pi .univ (Z' <| a ·)) =
      2 * Products.xs ⊤ ((Model.block M a a (RamanujanBound.Koszul.coef x · · |>.1)).range ⊔ .pi .univ (Z <| a ·)) - Products.xs ⊤ (Submodule.pi .univ (Z <| a ·)) := fun sends => by
  have key := J.excess_top_range_sup_pi_eq (a := a) (fills <| a ·)
  refine congrArg₂ (2 * · - ·) (key _ _ fun v U => ?_) (by simpa only [LinearMap.range_zero, bot_sup_eq] using key 0 0 fun _ _ => (map_zero _).symm)
  rw [map_block M a _ v U (J.vec _)]
  refine (LinearMap.sum_apply ..).trans (Finset.sum_congr rfl fun T _ => ?_)
  obtain ⟨f, i⟩ : ∃ f : Subring.center (Y.flat.all.Alg H) →+ V.obj (a U), ∀ z, f z = (act (a T) (a U) z.1).hom (J.vec _ (v · T)) :=
    ⟨.mk' (fun z : Subring.center (Y.flat.all.Alg H) => (act (a T) (a U) z.1).hom (J.vec _ (v · T))) fun s t => by rw [Subring.coe_add, map_add]; rfl, fun _ => rfl⟩
  obtain ⟨g, l⟩ : ∃ g : Subring.center (Y.all.Alg H) →+ V.obj (a U), ∀ z, g z = J.vec _ fun q => (M.act (a T) (a U) z.1).hom (v q T) :=
    ⟨.mk' (fun z : Subring.center (Y.all.Alg H) => J.vec _ fun q => (M.act (a T) (a U) z.1).hom (v q T))
      fun s t => by rw [← (J.vec _).map_add, Subring.coe_add, (M.act _ _).map_add]; rfl, fun _ => rfl⟩
  refine (i _).symm.trans ((map_coef f g (x := y) (y := x) (U := U) (T := T) fun c j => ?_).trans (l _))
  rw [i, l, step U T c]; exact sends j _ _

variable [NeZero d] {F : Products.Lat.Frame ι X H} {E : Stage F} {h : Ready E} {ν ν' : Mult ι} {g : Products.Lat.Point}

section
variable {N₀ N} (k : h.Follows ν ν' N₀ N) {p : Presented ((E.pow ν').pow ν)} {L : Leg ι}
include k

set_option maxHeartbeats 800000 in
theorem fault_copy (g x θ n i) : (h.site ν ν' p N g L).fault x θ (fun _ _ => N) n i = Products.Generic.Site.fault ⟨p, L, N₀, g⟩ x θ (fun _ _ => N₀) n i :=
  letI M := ((h.stage.pow ν').pow ν).M n
  Ends.Lim.fault_eq (Y := E.Y n) (V := h.all ν ν' n) (h.taut_pow ν ν' n).space (((h.stage.pow ν').pow ν).isTame.plain n).space (h.lim ν ν' n) (e := F.deg (x.i.by θ) n)
    (a := fun U => F.deg ((h.site ν ν' p N g L).far i + U.card • x.i.by θ) n) (fun _ _ e => by rw [e, succ_nsmul, ← add_assoc, F.deg_add _ (x.i.by θ)]) (k n).2 M.2 M.3 M.4 M.5
    (fun j => (E.Y n).all.cen (F.deg (x.i.by θ) n) ((((E.pow ν').pow ν).vertex x θ j).1 n)) (fun j => (E.Y n).flat.all.cen (F.deg (x.i.by θ) n) ((((h.stage.pow ν').pow ν).vertex x θ j).1 n))
    (h.sends_vertex ν ν' n x θ)

theorem isSmooth_of_copy {M m} (s : (h.site ν ν' p N g L).IsSmooth M m) : Products.Generic.Site.IsSmooth ⟨p, L, N₀, g⟩ M m :=
  have e (n a) := have := (h.taut_pow ν ν' n).space; ((k n).2 a).Rk_eq
  ⟨fun a x b y => Eventually.mono (s.size a x b y) fun n => (·.mono fun _ => (e n _).ge.trans),
    s.large.imp fun _ => .imp_right <| .imp fun _ => .imp_right (·.mono fun n => (·.mono fun _ => (e n _).le.trans')),
    fun b x a t y z => Eventually.mono (s.first b x a t y z) fun n => (·.mono fun i => (fault_copy k _ _ _ n i).ge.trans),
    fun b x a t y z => Eventually.mono (s.second b x a t y z) fun n => (·.mono fun i => (fault_copy k _ _ _ n i).ge.trans)⟩

end

section
variable {Y : X.Over} {R Ω : Type} [OpField R] [OpField Ω] [Consts Y.C R] [Serves Y.C R] {Ξ : Yoneda.Exchange Y.C R} {T : Yoneda.NearSectionPair H Ξ} {B : Ground} {A : B.Tame tripleUltrafilter} {N : Sites T A}
  {φ : R →ₒ Ω} {M Q : Y.Mod H} {L : Flat fun _ => Q} {o : Deg H} {k l : Deg H → ℕ}

theorem sees_raise (Γ : Yoneda.Standard Ξ φ T.reserved) (clears : T.Clears) (big : X.IsBig H) (taut : IsTaut Q) {j : ℕ} {R : ∀ a : Deg H, Cv a.1 → N.Row L (a + o) (k a)} {g u}
    (h : Interior.Sees M (Sites.inner R) g u) (R' : ∀ a : Deg H, Cv a.1 → N.Row L (a + (j • T.deg 1 + o)) (l a)) : Interior.Sees M (Sites.inner R') g u := fun α β _ _ a b s p q mem => by
  classical
  have t := ((Sites.tendsto_blockRank Γ clears big taut R p q fun j i => ⟨p i, q j, fun _ => mem j i⟩).comp (tendsto_add_atTop_nat j)).mul
    (((tendsto_const_div_atTop_nhds_zero_nat (j : ℝ)).const_add 1).pow 2)
  rw [add_zero, one_pow, mul_one] at t
  refine (h p q mem).mono_right (congrArg 𝓝 (tendsto_nhds_unique_of_eventuallyEq t (Sites.tendsto_blockRank Γ clears big taut R' p q fun j i => ⟨p i, q j, fun _ => mem j i⟩)
    ((eventually_gt_atTop 0).mono fun n z => ?_))).le
  have e (x) : x + o + T.deg ((n + j : ℕ), (n + j : ℕ)) = x + (j • T.deg 1 + o) + T.deg (n, n) := by
    rw [show (((n + j : ℕ), (n + j : ℕ)) : ℝ × ℝ) = ((n : ℝ), (n : ℝ)) + j • 1 by ext <;> simp, map_add, map_nsmul]; abel
  simp only [Function.comp, e]; push_cast; field_simp

end

omit [NeZero d] in
theorem eventually_ample {s t} (r : Presented E) (pos : g.Pos) (zero : r.e none = 0) (has : r.Has (g + Dir.two.by t + Dir.one.by s)) {e} (tiny : F.Tiny e)
    (ample : ∀ n, ∃ δ > (0 : ℝ), Cv (e n - δ • Tests.Space.polar H).1) : ∀ᶠ n in F.𝒰, ∃ δ > (0 : ℝ), ∀ x ∈ Ends.shifts r s t n, Cv (F.deg g n + (x - δ • Tests.Space.polar H)).1 := by
  have null (n) : F.deg 0 n = 0 := by simp [Products.Lat.Frame.deg]
  have add {p a} (k : F.Near p a) : F.Near p (a + e) := (Products.Lat.Frame.Tiny.add k tiny).congr fun n => add_sub_right_comm ..
  have z : F.Near 0 0 := fun θ p => .of_forall fun n => by simpa [null] using! Limit.Divisors.smul_mem p.le (F.convex_deg 1 n)
  have first : F.Near 0 (r.u none).shift := Eq.subst (motive := (F.Near · (r.u none).shift)) zero (r.u none).near
  filter_upwards [eventually_all.2 fun i => eventually_room (g := g + Dir.two.by t + Dir.one.by s) (fun j => (has.2 (some i) j).trans_eq (by rw [zero]; exact add_zero _)) (add (r.u _).near) first,
    eventually_room has.1 (add z) first, eventually_room pos (add z) z] with n a b c
  refine (ample n).imp fun δ => .imp_right fun k => ?_
  have use {x y : Deg H} (c : Cv x.1) (eq : y = x + (e n - δ • Tests.Space.polar H)) : Cv y.1 := eq ▸ c.add k
  rintro _ (rfl | rfl | ⟨i, rfl⟩)
  exacts [use c (by simp only [Pi.add_apply, Pi.zero_apply]; abel), use b (by simp only [F.deg_add, Pi.add_apply, Pi.zero_apply]; abel), use (a i) (by simp only [F.deg_add, Pi.add_apply]; abel)]

variable {P₀ : Type} [FormsAsCovers.Graph.Meets 1 P₀] {𝕃 : Lin} [World 𝕃] [Arith 𝕃] {W : Counted P₀} {A : W.Atlas} {pull : (P₀ → ℝ) → P → ℝ} {f : A.model.Lower X pull} {𝔽 : CoverField 𝕃} [IsCover 𝔽]
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] {z : Zone (Weil 𝕃) Γ} {rows shared : Set Site} {count : (rows ∪ shared).Countable}
  {apart : Disjoint rows shared} {inf : rows.Infinite} {J : Job h ν ν'} {κ : Type} [Fintype κ] {θ γ : ℝ} {D α b : ℕ} {n : ι} {i : Op (Far.Const 𝕃) →ₒ (E.Y n).C} {home : ClosureSquareData i}
  {Φ : Floor H f home 𝔽} {C : ℕ → ℕ} {e : Products.Lat.Point} {s t : ℚ≥0}

namespace Job.Data
variable (T : J.Data z count apart inf κ θ γ D α b n Φ) (fits : Φ.Fits F z count apart inf C n α (J.β n) J.L.f)

def face {o : Deg H} (high : Cv (o - Φ.baseComparison₃.deg 1).1) : Interior.Face o (T.V.odd.ker 1) (Φ.sites z count apart inf) :=
  have gen {a : Deg H} (k : Cv a.1) : Φ.baseComparison₃.Generates T.V.L (a + o) := (Φ.base.hasPencils Φ.U Φ.Λ Φ.dom).of_taut (v := 1) F.big T.V.taut
    (((Yoneda.isFed (((E.pow ν').pow ν).isTame.regular n)).quot _).multiple T.V.multiple T.V.taut.1) _ one_pos one_pos (by rw [add_sub_assoc]; exact k.add high)
  ⟨F.big, fits.clears, ⟨_, _, _, ⟨Φ.line.1⟩⟩, T.V.Q, T.V.taut, CategoryTheory.CategoryStruct.id _, fun _ => Function.surjective_id, fun _ => by rw [T.V.odd.ker_one]; rfl, T.V.L,
    (⌈Φ.baseComparison₃.limit T.V.Q <| · + o⌉₊), fun _ k => ((Φ.sites z count apart inf).nonempty_row (gen k) ((gen k).nonempty_limit _).some).some, fun _ => rfl⟩

variable (eq : J.g = g + e ∧ e .slow = 0) (late : 0 < g .fast ∧ (J.L.f / g .fast : ℝ) ≤ J.β n)

include eq in
theorem corner_eq (deg) : Prime.Ends.corner F J.g n deg - F.deg e n = Prime.Ends.corner F g n deg := by
  rw [Prime.Ends.corner, eq.1, show Function.update (g + e) .slow 0 = Function.update g .slow 0 + e from funext fun i => by cases i <;> simp [eq.2], F.deg_add, Prime.Ends.corner]; abel

include fits in
theorem ample_raised {x : Deg H} {δ : ℝ} (pos : 0 < δ) (one : g .slow = 1) (k : Cv (F.deg g n + (x - δ • Tests.Space.polar H)).1) :
    Transport.IsAmple ((E.Y n).all.rich H) (α • Φ.baseComparison₃.deg 1 + Prime.Ends.corner F g n (Φ.baseComparison₃.legs true) + x) :=
  isAmple_of pos (by rw [add_sub_assoc, add_assoc]; exact corner_room one fits.slow (fits.same (α + 1) 0).2.2 k)

set_option maxHeartbeats 1600000 in
def view (r : Presented ((E.pow ν').pow ν)) (same : J.N₀ = relations r s t) (j : ℕ)
    (am : ∀ x ∈ Ends.shifts r s t n, Transport.IsAmple ((E.Y n).all.rich H) (j • Φ.baseComparison₃.deg 1 + Prime.Ends.corner F g n (Φ.baseComparison₃.legs true) + x)) :
    Interior.View (⟨J.p, J.L, J.N₀, g⟩ : Products.Generic.Site ((E.pow ν').pow ν)) n :=
  have high := corner_high (T := Φ.baseComparison₃) g fits.fast (by simpa only [Nat.cast_zero, Nat.cast_one] using (fits.same 0 1).2.1) late.1 late.2
  have m0 : 0 < T.m' := (div_pos J.pos.1 (mul_pos two_pos J.pos.2.2.2)).trans_le T.mem.1
  { M := T.V.Q, lengths a := ⟨(T.V.taut.isOver a).finite⟩, odd := T.V.odd, w := T.m' / J.m, pos := div_pos m0 J.pos.1
    V := T.face fits (o := j • Φ.baseComparison₃.deg 1 + Prime.Ends.corner F g n (Φ.baseComparison₃.legs true))
      (by rw [add_sub_assoc]; exact Limit.Divisors.add_mem ((convex P).Convex.nsmul_mem (Φ.baseComparison₃.isConvex zero_le_one) j) high)
    sees := by
      have k {o} (val : Prime.Ends.corner F J.g n (Φ.baseComparison₃.legs true) - F.deg e n = o) (high : Cv (o - Φ.baseComparison₃.deg 1).1) : Interior.Sees (Y := E.Y n) (Products.GradedSubmodules.quot (J.N₀ n))
          (Sites.inner (T.face fits high).R) (fun i => F.deg (J.site.far i) n - F.deg e n) fun i => J.m * J.site.unit n i / T.m' := by
        subst val
        exact T.twists.sees_below m0.ne' Φ.line.1 fits.clears (Φ.base.hasPencils Φ.U Φ.Λ Φ.dom) F.big (Yoneda.isFed (((E.pow ν').pow ν).isTame.regular n)) _
          (Near.Second.convex_of high (Φ.baseComparison₃.isConvex zero_le_one) zero_le_one (by module))
      specialize k (corner_eq eq _) high
      rw [show (fun i => F.deg (J.site.far i) n - F.deg e n) = fun i => F.deg (Products.Generic.Site.far ⟨J.p, J.L, J.N₀, g⟩ i) n from
        funext fun i => by simp only [Products.Generic.Site.far, eq.1, F.deg_add]; abel,
        show (fun i => J.m * J.site.unit n i / T.m') = fun i => J.site.unit n i / (T.m' / J.m) from funext fun i => by rw [div_div_eq_mul_div, mul_comm]] at k
      exact sees_raise Φ.line.1 fits.clears F.big T.V.taut k _
    passes p q k := (Eq.subst (motive := fun N : ((E.pow ν').pow ν).Sub => Interior.Passes (Y := E.Y n) (Products.GradedSubmodules.quot (N n)) _ _ _) same.symm
      (Interior.passes_relations r s t n am p q k)).multiple T.V.multiple T.V.pos.le }

end FormsAsCovers.Summit.Prime.Term.Job.Data
