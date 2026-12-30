import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.TestFunctionals.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.TestFunctionals.ThinnessRate
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.PencilExactness

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Products.Union Tests.Filtration
open Summit.Model (dim)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {E : Stage F} {g : Point} {η : ℝ}

namespace Frame

variable (F)

def narrow : Filter (ℚ≥0 × ι) := (𝓝[>] 0).curry F.𝒰

def Within (x : ℚ≥0 × ι) (a : Deg H) : Prop := IsConvex a.1 ∧ IsConvex ((x.1 : ℝ) • F.deg 1 x.2 - a).1

theorem within_zero (x) : F.Within x 0 := ⟨(convex P).Convex.zero_mem, conv (Divisors.smul_mem x.1.cast_nonneg (F.convex_deg 1 x.2))⟩

theorem within_deg (x : ℚ≥0 × ι) {c} (l : c ≤ x.1) : F.Within x (F.deg (fun _ => c) x.2) :=
  ⟨F.convex_deg .., conv (F.convex_sub (g := fun _ => c) (e := 1) (s := 1) (t := x.1) (fun _ => by simpa) x.2)⟩

end Frame

theorem tendsto_limUnder_of_abs {α : Type} {U : Ultrafilter α} {f : α → ℝ} {C : ℝ} (h : ∀ᶠ x in U, |f x| ≤ C) : Tendsto f U (𝓝 (limUnder U f)) :=
  let ⟨x, _, k⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds' (U.map f) (h.mono fun _ => abs_le.1); tendsto_nhds_limUnder ⟨x, k⟩

theorem excess_bot_le_map_add_ker {K V U : Type} [OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] [Module.Finite Kᵐᵒᵖ V] [AddCommGroup U] [Module Kᵐᵒᵖ U] (f : V →ₗ[Kᵐᵒᵖ] U) (A) :
    xs A ⊥ ≤ xs (.map f A) ⊥ + xs f.ker ⊥ := by rw [relLength_map_left]; exact relLength_triangle₂ ..

namespace Stage

variable (E) in
theorem narrow_ker (g) (p : 0 < η) : ∀ᶠ x in F.narrow, ∀ ⦃a v⦄, F.Within x a → F.Within x v → ∀ ⦃s⦄, s ∈ (E.Y x.2).all.sec v → IsUnit s → ∀ ⦃b c⦄,
    F.deg g x.2 + a = b → b + v = c → xs ((E.M x.2).act b c ((E.Y x.2).all.of v s)).hom.ker ⊥ ≤ η * E.unit x.2 := by
  obtain ⟨K, below⟩ := F.below_deg g
  obtain ⟨κ, q : 0 < κ, h⟩ := (eventually_mem_nhdsWithin.and (E.eventually_kernels (K + 1))).exists
  obtain ⟨m, h⟩ := h.exists
  have lim : Tendsto (fun c : ℚ≥0 => m * (c : ℝ) ^ κ) (𝓝[>] 0) (𝓝 0) := ((((Real.continuous_rpow_const q.le).const_mul m).comp
    (Rat.continuous_coe_real.comp continuous_subtype_val)).tendsto' (0 : ℚ≥0) _ (show m * ((0 : ℚ≥0) : ℝ) ^ κ = 0 by simp [q.ne'])).mono_left nhdsWithin_le_nhds
  refine eventually_curry_iff.2 (((lim.eventually_le_const p).and (Ioc_mem_nhdsGT one_pos)).mono fun c i => (h.and below).mono ?_)
  rintro n ⟨h, k⟩ a v l w s mem u _ _ rfl rfl
  have := (h (F.deg g n + a) (Divisors.add_mem k.1 l.1) (conv (Divisors.add_mem (Divisors.add_mem k.2 l.2)
    (Divisors.smul_mem (c := 1 - c) (sub_nonneg.2 (mod_cast i.2.2)) (F.convex_deg 1 n))))).2 c (mod_cast i.2.1) v w.2 s mem u
  have e := Model.ker_eq (M := E.M n) (a := F.deg g n + a) (b := F.deg g n + a + v) (s := s) (Rk_finite ⊤ ⊥)
  rw [add_sub_cancel_left] at e
  exact e.trans_le (by nlinarith [i.1, E.pos n])

theorem narrow_of_tendsto {f : ι → ℝ} {r} (h : Tendsto (fun n => f n / E.unit n) F.𝒰 (𝓝 r)) (p : 0 < η) :
    ∀ᶠ x in F.narrow, (r - η) * E.unit x.2 ≤ f x.2 ∧ f x.2 ≤ (r + η) * E.unit x.2 :=
  eventually_curry_iff.2 (.of_forall fun _ => (h.eventually (Icc_mem_nhds (sub_lt_self r p) (lt_add_of_pos_right r p))).mono fun n l =>
    ⟨(le_div_iff₀ (E.pos n)).1 l.1, (div_le_iff₀ (E.pos n)).1 l.2⟩)

variable (g) (Z Z' : E.Sub)

theorem narrow_lower (p : 0 < η) : ∀ᶠ x in F.narrow, ∀ ⦃a⦄, F.Within x a → (Z.size g - 2 * η) * E.unit x.2 ≤ xs ((Z x.2).1 (F.deg g x.2 + a)) ⊥ := by
  filter_upwards [E.narrow_ker g p, narrow_of_tendsto (f := fun n => xs _ ⊥) (Z.tendsto_size g) p] with x k s a l
  obtain ⟨z, m, u⟩ := (E.Y x.2).exists_central l.1
  have := (excess_bot_le_map_add_ker _ ((Z x.2).1 (F.deg g x.2))).trans (add_le_add (relLength_mono₂ (Submodule.map_le_iff_le_comap.2 ((Z x.2).2 ..)) le_rfl) (k (F.within_zero x) l m u (add_zero _) rfl))
  linarith [s.1]

theorem size_above (p : 0 < η) : ∀ᶠ c : ℚ≥0 in 𝓝[>] 0, Z.size g - 2 * η ≤ Z.size (g + fun _ => c) :=
  (eventually_curry_iff.1 (narrow_lower g Z p)).mono fun c h => ge_of_tendsto (Z.tendsto_size _) (h.mono fun n k => by
    rw [term_eq, le_div_iff₀ (E.pos n), F.deg_add]; exact k (F.within_deg (c, n) le_rfl))

theorem isBounded_above : IsBoundedUnder (· ≤ ·) (𝓝[>] 0) fun c : ℚ≥0 => Z.size (g + fun _ => c) :=
  isBoundedUnder_of_eventually_le (a := (d + 1) * Z.size (g + 1)) <| mem_of_superset (Ioc_mem_nhdsGT one_pos) fun c i =>
    le_of_tendsto_of_tendsto' (Z.tendsto_size _) ((Z.tendsto_size _).const_mul _) fun n =>
      term_lower Z (F.convex_deg ..) (conv (F.within_deg (1, n) i.2).2 (by simp [F.deg_add]))

theorem jump_nonneg : 0 ≤ jump g Z := le_of_forall_pos_le_add fun _ p => by
  linarith [le_limsup_of_frequently_le (size_above g Z (half_pos p)).frequently (isBounded_above g Z), jump.eq_1 g Z]

theorem narrow_upper (p : 0 < η) : ∀ᶠ x in F.narrow, ∀ ⦃a⦄, F.Within x a → xs ((Z x.2).1 (F.deg g x.2 + a)) ⊥ ≤ (Z.size g + jump g Z + 2 * η) * E.unit x.2 := by
  have h : ∀ᶠ x in F.narrow, term (F.deg (g + fun _ => x.1)) Z ⊥ x.2 ≤ Z.size g + jump g Z + η := eventually_curry_iff.2 <|
    (eventually_lt_of_limsup_lt (b := Z.size g + jump g Z + η) (by simpa [jump]) (isBounded_above g Z)).mono fun c l => (Z.tendsto_size (g + fun _ => c)).eventually_le_const l
  filter_upwards [E.narrow_ker g p, h] with x k s a l
  obtain ⟨z, m, u⟩ := (E.Y x.2).exists_central l.2
  rw [term_eq, div_le_iff₀ (E.pos _), show (fun _ => x.1) = x.1 • (1 : Point) by ext : 1; simp, F.deg_add, F.deg_smul] at s
  have := (excess_bot_le_map_add_ker _ ((Z x.2).1 _)).trans (add_le_add ((relLength_mono₂ (Submodule.map_le_iff_le_comap.2 ((Z x.2).2 ..)) le_rfl).trans s)
    (k l ⟨l.2, conv l.1⟩ m u rfl (add_add_sub_cancel ..)))
  linarith

theorem narrow_coker (p : 0 < η) : ∀ᶠ x in F.narrow, ∀ ⦃a⦄, F.Within x a → ∀ ⦃s⦄, s ∈ (E.Y x.2).all.sec a → IsUnit s →
    xs ((Z x.2).1 (F.deg g x.2 + a)) (((Z x.2).1 (F.deg g x.2)).map ((E.M x.2).act _ _ ((E.Y x.2).all.of a s)).hom) ≤ (jump g Z + 4 * η) * E.unit x.2 := by
  filter_upwards [E.narrow_ker g p, narrow_of_tendsto (f := fun n => xs _ ⊥) (Z.tendsto_size g) p, narrow_upper g Z p] with x k s up a l z m u
  rw [relLength_of_le₂ (Submodule.map_le_iff_le_comap.2 ((Z x.2).2 ..))]
  linarith [(excess_bot_le_map_add_ker _ ((Z x.2).1 (F.deg g x.2))).trans (add_le_add le_rfl (k (F.within_zero x) l m u (add_zero _) rfl)), s.1, up l]

theorem excess_le_of_within (p : 0 < η) : ∀ᶠ x in F.narrow, ∀ ⦃a⦄, F.Within x a →
    xs ((Z x.2).1 (F.deg g x.2 + a)) ((Z' x.2).1 _) ≤ (exc g (.principal Z) (.principal Z') + jump g Z + 5 * η) * E.unit x.2 := by
  filter_upwards [narrow_coker g Z p, narrow_of_tendsto (f := fun n => xs _ _) (tendsto_excess₂ g Z Z') p] with x k s a l
  obtain ⟨z, m, u⟩ := (E.Y x.2).exists_central l.1
  linarith [(relLength_triangle₂ _ _ ((Z' x.2).1 _)).trans (add_le_add (k l m u) ((relLength_map_left ..).trans_le ((relLength_mono₂ le_rfl ((Z' x.2).2 ..)).trans s.2)))]

variable {g Z} in
theorem jump_le {r} (h : ∀ᶠ c : ℚ≥0 in 𝓝[>] 0, Z.size (g + fun _ => c) ≤ Z.size g + r) : jump g Z ≤ r :=
  sub_le_iff_le_add'.2 (limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ (size_above g Z one_pos)) h)

theorem jump_sup : jump g (Z ⊔ Z') ≤ jump g Z + jump g Z' := le_of_forall_pos_le_add fun η p => jump_le <| by
  replace p : 0 < η / 9 := by positivity
  refine (eventually_curry_iff.1 (((narrow_coker g Z p).and (narrow_coker g Z' p)).and (narrow_of_tendsto (f := fun n => xs _ ⊥) ((Z ⊔ Z').tendsto_size g) p))).mono
    fun c h => le_of_tendsto (Sub.tendsto_size ..) (h.mono fun n k => ?_)
  have l := F.within_deg (c, n) le_rfl
  obtain ⟨z, m, u⟩ := (E.Y n).exists_central l.1
  rw [term_eq, div_le_iff₀ (E.pos n), F.deg_add]
  exact (relLength_triangle₂ ..).trans ((add_le_add ((relLength_sup_le₂ ..).trans (add_le_add ((relLength_mono₂ le_rfl (Submodule.map_mono le_sup_left)).trans (k.1.1 l m u))
    ((relLength_mono₂ le_rfl (Submodule.map_mono le_sup_right)).trans (k.1.2 l m u)))) ((relLength_map_left ..).trans_le ((relLength_mono₂ le_rfl bot_le).trans k.2.2))).trans_eq (by ring))

variable {g Z} in
theorem Sub.IsTame.jump (h : Z.IsTame g) : jump g Z = 0 := (jump_nonneg g Z).antisymm' <| le_of_forall_gt_imp_ge_of_dense fun η p => jump_le <| by
  by_contra! bad
  choose c big small using fun m : ℕ => (bad.and_eventually (Ioc_mem_nhdsGT (Nat.one_div_pos_of_nat (n := m)))).exists
  have l m := (Z.tendsto_size _).eventually_const_lt (big m)
  obtain ⟨f, t, l⟩ := F.exists_diagonal l
  have near : F.Near g fun n => F.deg (g + fun _ => c (f n)) n := fun θ z => (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp t).eventually_le_const z).mono fun n k => by
    simp only [Pi.sub_apply, F.deg_add, add_sub_cancel_left]
    exact ⟨Divisors.add_mem (Divisors.smul_mem z.le (F.convex_deg ..)) (F.convex_deg ..), conv (F.convex_sub (g := fun _ => c (f n)) (e := 1) (s := 1) (t := θ)
      (fun _ => by simpa using (NNRat.cast_le.2 (small (f n)).2).trans (by simpa using k)) n)⟩
  linarith [ge_of_tendsto (h near) (l.mono fun _ => le_of_lt)]

variable (x : F.Axis) (t : ℚ≥0)

theorem fault_top : fault (E.vertex x t) g Z ⊤ = fault (E.vertex x t) g ⊥ Z := congrArg (limUnder _) <| funext fun n => show exactnessDefectAt x t g Z ⊤ n = exactnessDefectAt x t g ⊥ Z n by
  have e := ker_koszul (W := E) x t g n
  simp only [exactnessDefectAt_eq, Pi.bot_apply, GradedSubmodules.bot_apply, Submodule.pi_univ_bot, Pi.top_apply, GradedSubmodules.top_apply, Submodule.pi_top, Submodule.map_top]
  generalize E.koszul x t n _ = D at *
  generalize (Submodule.pi .univ fun T : Finset (Fin (x.r + 1)) => (Z n).1 (F.deg (g + T.card • x.i.by t) n)) = S
  have i := relLength_index D
  rw [← e] at i ⊢
  rw [relLength_map_left, Submodule.comap_bot, relLength_eq_sub_inf S D.ker, relLength_eq_sub_inf D.ker S, inf_comm, relLength_of_le₂ le_top]
  congr 1; linarith [relLength_of_le₂ (le_top (a := D.ker))]

theorem exactnessDefectAt_le (n) : exactnessDefectAt x t g ⊥ Z' n ≤ exactnessDefectAt x t g ⊥ Z n +
    ∑ T : Finset (Fin (x.r + 1)), (term (F.deg (g + T.card • x.i.by t)) Z' Z n + 2 * term (F.deg (g + T.card • x.i.by t)) Z Z' n) := by
  simp only [exactnessDefectAt_eq, term_eq, ← mul_div_assoc, ← add_div, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← relLength_pi₂]
  refine div_le_div_of_nonneg_right ?_ (E.pos n).le
  have key (S S' B) (D := E.koszul x t n fun T => F.deg (g + T.card • x.i.by t) n) : xs S' B - 2 * xs (.map D S') B ≤ xs S B - 2 * xs (.map D S) B + (xs S' S + 2 * xs S S') := by
    linarith [relLength_triangle₂ S' S B, relLength_triangle₂ (.map D S) (.map D S') B, relLength_map_le₂ D S S']
  exact key _ _ _ _

theorem tendsto_fault : Tendsto (exactnessDefectAt x t g ⊥ Z) F.𝒰 (𝓝 (fault (E.vertex x t) g Z ⊤)) := by
  rw [fault_top]
  exact tendsto_limUnder_of_abs <| ((tendsto_finsetSum .univ fun (T : Finset (Fin (x.r + 1))) _ => (tendsto_excess₂ (g + T.card • x.i.by t) Z ⊥).add
    ((tendsto_excess₂ (g + T.card • x.i.by t) ⊥ Z).const_mul 2)).eventually_le_const (lt_add_one _)).mono fun n h =>
      (abs_of_nonneg (exactnessDefectAt_nonneg x t g Z n)).trans_le ((exactnessDefectAt_le g ⊥ Z x t n).trans (add_le_of_nonpos_of_le (by simp [exactnessDefectAt_eq, xs]) h))

theorem fault_nonneg : 0 ≤ fault (E.vertex x t) g Z ⊤ := ge_of_tendsto' (tendsto_fault ..) (exactnessDefectAt_nonneg x t g Z)

theorem fault_le : fault (E.vertex x t) g Z' ⊤ ≤ fault (E.vertex x t) g Z ⊤ + ∑ T : Finset (Fin (x.r + 1)), 2 * gap (g + T.card • x.i.by t) (.principal Z) (.principal Z') :=
  (le_of_tendsto_of_tendsto' (tendsto_fault ..) ((tendsto_fault ..).add (tendsto_finsetSum _ fun _ _ => (tendsto_excess₂ ..).add ((tendsto_excess₂ ..).const_mul 2)))
    (exactnessDefectAt_le g Z Z' x t)).trans (add_le_add le_rfl (Finset.sum_le_sum fun T _ => by rw [gap]; linarith [excess_nonneg₃ (g + T.card • x.i.by t) (.principal Z') (.principal Z)]))

end Stage

theorem fault_twist {Y : X.Over} {M : Y.Mod H} (Z : GradedSubmodules M) {k} (z : Fin k → Subring.center (Y.all.Alg H)) {e a g} {b : Finset (Fin k) → Deg H} (h : ∀ T, a + T.card • e + g = b T) :
    Rough.fault z e (GradedSubmodules.mod (GradedSubmodules.twist Z g)) a = ∑ T, xs (Z.1 (b T)) ⊥ - 2 * xs (.map (Model.block M b b fun U T => (Koszul.coef z U T).1) (.pi .univ (Z.1 <| b ·))) ⊥ := by
  have key (x) : Model.blockRank (GradedSubmodules.mod Z) b b x = xs (.map (Model.block M b b x) (.pi .univ (Z.1 <| b ·))) ⊥ := by
    have c v : (fun U => (Model.block (GradedSubmodules.mod Z) b b x v U).1) = Model.block M b b x (v · |>.1) := funext fun U => by
      rw [Model.block_apply, Model.block_apply]; exact Submodule.coe_sum ..
    refine congrArg ENNReal.toReal ((Rk.map_eq (f := .piMap fun T => (Z.1 (b T)).subtype) (.piMap fun _ => Subtype.val_injective) _ _).symm.trans
      (congrArg₂ _ (le_antisymm ?_ ?_) (Submodule.map_bot _)))
    · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨_, fun T _ => (v T).2, (c v).symm⟩
    · rintro _ ⟨v, m, rfl⟩; exact ⟨_, ⟨fun T => ⟨v T, m T trivial⟩, rfl⟩, c _⟩
  rw [← key]; cases funext h
  exact congrArg (· - _) (Finset.sum_congr rfl fun T _ => (dim_eq _).trans (congrArg ENNReal.toReal (Rk.top_bot_subtype _)))

namespace Stage

variable (g) (Z : E.Sub)

theorem narrow_fault (y : F.Axis) (t) (p : 0 < η) : ∀ᶠ x in F.narrow, ∀ ⦃a⦄, F.Within x a → ∀ ⦃b c⦄, b + c = F.deg g x.2 + a →
    Rough.fault (fun j => (E.Y x.2).all.cen (F.deg (y.i.by t) x.2) ((E.vertex y t j).1 x.2)) (F.deg (y.i.by t) x.2) (GradedSubmodules.mod (GradedSubmodules.twist (Z x.2) c)) b ≤
      (fault (E.vertex y t) g Z ⊤ + η + ∑ T : Finset (Fin (y.r + 1)), (jump (g + T.card • y.i.by t) Z + 5 * η)) * E.unit x.2 := by
  let r (T : Finset (Fin (y.r + 1))) := g + T.card • y.i.by t
  filter_upwards [narrow_of_tendsto (E := E) ((tendsto_fault g Z y t).congr (exactnessDefectAt_eq y t g ⊥ Z)) p, eventually_all.2 fun T => E.narrow_ker (r T) p,
    eventually_all.2 fun T => narrow_upper (r T) Z p, eventually_all.2 fun T => narrow_of_tendsto (f := fun n => xs _ ⊥) (Z.tendsto_size (r T)) p] with x f k up s a l b c e
  obtain ⟨z, m, u⟩ := (E.Y x.2).exists_central l.1
  rw [fault_twist (b := fun T => F.deg (r T) x.2 + a) _ _ fun T => by
    rw [add_right_comm, e, F.deg_add, ← Nat.cast_smul_eq_nsmul ℚ≥0 _ (y.i.by t), F.deg_smul]; push_cast; module]
  let v := LinearMap.piMap fun T => ((E.M x.2).act (F.deg (r T) x.2) (F.deg (r T) x.2 + a) ((E.Y x.2).all.of a z)).hom
  have ker : xs v.ker ⊥ ≤ ∑ _ : Finset (Fin (y.r + 1)), η * E.unit x.2 := le_trans (relLength_mono₂ (by exact fun _ m T _ => congrFun m T) Submodule.pi_univ_bot.le)
    ((relLength_pi₂ ..).trans_le (Finset.sum_le_sum fun T _ => k T (F.within_zero x) l m u (add_zero _) rfl))
  have rank := (excess_bot_le_map_add_ker v (.map (E.koszul y t x.2 _) (.pi .univ fun T => (Z x.2).1 _))).trans (add_le_add
    (relLength_mono₂ (A' := .map (E.koszul y t x.2 _) (.pi .univ fun T => (Z x.2).1 _)) (by
      rintro _ ⟨_, ⟨w, m, rfl⟩, rfl⟩
      refine ⟨v w, fun T _ => GradedSubmodules.act_mem _ (m T trivial) _ _, funext fun U => ?_⟩
      simp only [v, LinearMap.coe_piMap, Pi.map_apply, Model.block_apply, map_sum]
      exact Finset.sum_congr rfl fun T _ => (Shifted.central (E.M x.2) _ _).comm (add_sub_cancel ..) (by abel) _ _) le_rfl) ker)
  have size := Finset.sum_le_sum (s := .univ) fun T _ => add_le_add (up T l) (s T).1
  replace f := f.2
  simp only [relLength_pi₂] at f
  simp only [Pi.bot_apply, GradedSubmodules.bot_apply, Submodule.pi_univ_bot, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, fun n (r : ℝ) => nsmul_eq_mul n r] at f size rank ⊢
  linarith

theorem narrow_single (p : 0 < η) : ∀ᶠ x in F.narrow, ∀ ⦃a v⦄, F.Within x a → F.Within x v → F.Within x (a + v) → ∀ ⦃z : Subring.center (E.Y x.2).Ring⦄,
    z.1 ∈ (E.Y x.2).all.sec v → IsUnit z.1 → ∀ ⦃b c⦄, b + c = F.deg g x.2 + a →
      Rough.fault (fun _ : Fin 1 => (E.Y x.2).all.cen v z) v (GradedSubmodules.mod (GradedSubmodules.twist (Z x.2) c)) b ≤ (jump g Z + 6 * η) * E.unit x.2 := by
  filter_upwards [E.narrow_ker g p, narrow_upper g Z p, narrow_lower g Z p] with x k up low a v l₁ l₂ l₃ z m u b c e
  let r (T : Finset (Fin 1)) := F.deg g x.2 + (a + T.card • v)
  rw [fault_twist (b := r) _ _ fun T => by rw [add_right_comm, e, add_assoc], Fintype.sum_eq_add ∅ {0} (by decide) (fun T h => absurd h (by revert T; decide))]
  set D := Model.block (E.M x.2) r r _
  have rank := (excess_bot_le_map_add_ker _ ((Z x.2).1 (r ∅))).trans (add_le_add ((relLength_mono₂ (B' := .map _ ⊥) (by
    rintro _ ⟨w, m, rfl⟩
    refine ⟨_, ⟨Pi.single ∅ w, Submodule.le_comap_single_pi ((Z x.2).1 <| r ·) m, rfl⟩, ?_⟩
    rw [LinearMap.proj_apply, Model.block_apply, Finset.sum_eq_single ∅] <;> simp +contextual [Koszul.coef, Koszul.sign, cen]) (Submodule.map_bot _).le).trans
      (relLength_map_le₂ (.proj {0}) (.map D (.pi .univ ((Z x.2).1 <| r ·))) ⊥)) (k l₁ l₂ m u (b := r ∅) (c := r {0}) (by simp [r]) (by simp [r, add_assoc])))
  linarith [up (a := a + Finset.card {(0 : Fin 1)} • v) (by simpa), low (a := a + Finset.card (∅ : Finset (Fin 1)) • v) (by simpa)]

end Stage

end FormsAsCovers.Summit.Products.Lat
