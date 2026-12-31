import Gln.GaussianModel.RankTwo.Lift.NearModule.Defs
import Gln.GaussianModel.RankTwo.Lift.NearModule.Limit.CountableTests
import Gln.GaussianModel.RankTwo.Lift.NearModule.Limit.SlowGrowthDiagonals
import Gln.GaussianModel.RankTwo.Points.Statement
import Gln.GaussianModel.RankTwo.Points.FixedPoints.Statement
import Gln.GaussianModel.RankTwo.Points.Legs.Defs
import Gln.GaussianModel.RankTwo.Points.RandomPoints.Sequences
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Basic

noncomputable section
namespace RankTwoForms.Lift.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Planes Points Filter Topology ValuedField
open Stable (countableTests)

theorem tendsto_restrict {I : Type} {P : I → Type} {𝒰 : Ultrafilter I} (w : ∀ i, Weight (P i)) [∀ i, (w i).IsMean] (s : ∀ i, Set (P i))
    {f : ∀ i, P i → ℝ} {F} (t : ∀ x : ∀ i, P i, Tendsto (fun i => f i (x i)) 𝒰 (𝓝 (F x))) (b : Bdd F := by fun_prop) :
    Tendsto (fun i => (w i).restrict (s i) (f i)) 𝒰 (𝓝 ((Weight.ulim 𝒰 w).restrict {x | ∀ᶠ i in 𝒰, x i ∈ s i} F)) := by
  simp only [Weight.restrict_apply]
  refine Weight.tendsto_ultralimit₃ w (fun x => ?_) (b.indicator _)
  by_cases h : ∀ᶠ i in 𝒰, x i ∈ s i
  · rw [Set.indicator_of_mem (by exact h)]; exact (t x).congr' (h.mono fun _ m => by simp [m])
  · rw [Set.indicator_of_notMem (by exact h)]; exact tendsto_const_nhds.congr' ((Ultrafilter.eventually_not.2 h).mono fun _ m => by simp [m])

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω}
  {Y : Coordinate W} (R : S.Realises Y) (𝒩 : Net) {α ι : Type} [Finite α] [Finite ι] {θ ε : ℝ}
set_option linter.unusedSectionVars false

theorem tendsto_test_rk {T A : Type} {K : Lin} [Tensor K] {l : Filter T} {k : SubField Ω} {j : PartialFieldEmb k K} {B : T → A → K.Sub Unit} {X : A → Ω.Sub Unit}
    (h : TendsToType l (fun _ => j) B X) (t : Test) {a : T → Lattices.G → Member → K.Sub Unit} {z : T → Member → K.Sub Unit} {z' : Member → Ω.Sub Unit}
    (p : ∀ g m, Tracks l (fun _ => j) B X (fun i => a i g m) (S.value g m)) (q : ∀ m, Tracks l (fun _ => j) B X (z · m) (z' m)) :
    Tendsto (fun i => rk ((t.block (a i) fun _ => z i).map t.mat)) l (𝓝 (rk ((t.block S.value fun _ => z').map t.mat))) :=
  h.tendsto_rk ((Tracks.sigma fun a => .copy (by dsimp only; cases (t.x a).1; exacts [p _ _, q _]) _).map _)

theorem pow_of_one {P : Type} (w : Weight P) {n} (o : n = 1) (f) : w.pow n f = w fun z => f fun _ => z := by
  subst o; exact w.congr fun z => congrArg f (funext fun i => by rw [i.eq_zero]; rfl)

namespace Net

variable (Y) in
abbrev member (p : Leg) (x : 𝒩.P) : Member → L.Sub Unit := Y.member (.ofPoint (𝒩.point x.1 x.2) p 1)

abbrev above (U : Set Lattices.Lat) (c : ℕ) := (𝒩.w c).restrict {k | ↑(𝒩.point c k) ∈ U}

variable (S Y) in
structure Serves (s : Set (Far W)) (𝒜 : Set (Set Lattices.Lat)) : Prop where
  filter : 𝒩.l = atTop
  univ : .univ ∈ 𝒜
  countable : 𝒜.Countable
  type : TendsToType 𝒩.most (fun _ => .refl S.const) (fun x => S.value (𝒩.point x.1 x.2)) S.member
  law {α : Type} [Finite α] (m : α → Member) {U θ ε} : U ∈ 𝒜 → 0 < θ → 0 < ε → ∀ᶠ c in atTop, ∀ F ∈ s, ∀ p X,
    |(F.w.restrict (F.plane ⁻¹' U) fun z => exc X (redMod θ (blockOf (F.value Y.toRules z) p m))) -
      𝒩.above U c fun k => exc X (redMod θ (blockOf (fun m => F.limit.lim fun i => 𝒩.member Y (F.p i).leg ⟨c, k⟩ m) p m))| ≤ ε

theorem exists_serves {s 𝒜} (h : NetsOn S Y.toRules s) (c : Set.Countable 𝒜) (m : ∀ U ∈ 𝒜, MeasurableSet U) (u : .univ ∈ 𝒜) : ∃ 𝒩, Serves S Y 𝒩 s 𝒜 := by
  have := c.to_subtype
  obtain ⟨n, g, t, l⟩ := h (fun U : 𝒜 => U.1.indicator fun _ => 1) (fun U => measurable_const.indicator (m _ U.2)) fun _ => (Bdd.const _).indicator _
  refine ⟨⟨atTop, n, g⟩, rfl, u, c, t, fun m U θ ε u o e => (l m ⟨U, u⟩ θ o ε e).mono fun _ h F k p X => ?_⟩
  have e (g) (p : RayPrime) : Problem.ofPoint g p.leg 1 = far p (g, 0) := by ext : 1 <;> simp
  simp only [member, e]
  exact h F k p X

theorem Serves.tendsto_rk {𝒩 s 𝒜} (h : Serves S Y 𝒩 s 𝒜) {t : Test} (o : t.n = 1) :
    Tendsto (fun c => 𝒩.w c fun k => rk ((t.block S.value fun _ => S.value (𝒩.point c k)).map t.mat)) atTop (𝓝 (t.generic S)) := by
  have a := tendsto_test_rk h.type t (a := fun _ => S.value) (fun g m => .const (S.const_value g m)) .gen
  have b := ultrafilterLimitMean_eq ((tendsto_test_rk S.tendsto t (a := fun _ => S.value) (fun g m => .const (S.const_value g m)) .gen).mono_left Nat.hyperfilter_le_atTop)
  convert h.filter ▸ Descent.tendsto_mean a using 2
  exact (pow_of_one _ o _).trans b

end Net

theorem dist_member_le (m) (e : 0 < ε) :
    ∀ᶠ u in 𝓝 m, ∀ g (p : RayPrime), dist (Y.member (.ofPoint g p.leg 1) u) (Y.member (.ofPoint g p.leg 1) m) ≤ ε :=
  (eventually_near_member m (div_pos (pow_pos e 2) Y.C_pos)).mono fun _ n _ p => (dist_comm ..).trans_le <|
    le_of_sq_le_sq ((Y.dist_near (n _)).trans_eq (mul_div_cancel₀ _ Y.C_pos.ne')) e.le

theorem lim_blockOf (F : Far W) (P : F.I → Problem) (p : α → Equiv.Perm Site) (m) :
    (F.limit.lim fun i => blockOf (Y.member (P i)) p m) = blockOf (fun m => F.limit.lim fun i => Y.member (P i) m) p m := by
  simp [blockOf]

theorem exists_map_redMod {K : Lin} [Tensor K] [ValuedField K] (X : (K.Red θ).Sub ι) : ∃ C : K.Sub (ι ⊕ ι), (redMod θ C).map .snd = X := by
  obtain ⟨C, e⟩ := exists_image (raiseMod X)
  refine ⟨C, ?_⟩
  rw [← fibMod_lat, ← fibMod_map _ (lat_le_ball C), ← fibMod_raiseMod X, ← fibMod_inf_ball (raiseMod X), ← e, relImage, ← map_inf_comap,
    inf_right_comm, inf_comm, lat]
  congr 3; ext; simp [ball, Sum.forall]

namespace Run
variable (r : Run W)

abbrev pt (i) (k : Fin (𝒩.size (r.c i) + 1)) : 𝒩.P := ⟨r.c i, k⟩

abbrev const : SitedFieldEmbedding S.const.lin (FieldUltrapower r.𝒰 L) := (R.atLegs r.isFar_one.generic).toSitedFieldEmbedding

abbrev seqs : Sample S (r.const R) where
  P := ∀ i, Fin (𝒩.size (r.c i) + 1)
  value z m := ulim r.𝒰 fun i => 𝒩.member Y (r.p i).leg (r.pt 𝒩 i (z i)) m
  on_value _ _ := R.sites_eq ▸ on_ultralimit (.of_forall fun _ => Y.on _)
  rk_value _ _ := (r.limit.rk_lim _).symm.trans (r.rk_member ..)

abbrev mean := Weight.ulim r.𝒰 fun i => 𝒩.w (r.c i)

abbrev above (U : Set Lattices.Lat) := (r.mean 𝒩).restrict {z | ∀ᶠ i in r.𝒰, ↑(𝒩.point (r.c i) (z i)) ∈ U}

end Run

section
variable (p : α → Equiv.Perm Site) (m : α → Member) (o : 0 < θ) (F : Far W) (C : F.I → L.Sub ((Σ _ : α, Unit) ⊕ Σ _ : α, Unit)) [HasLim C]

variable (Y θ) in
@[irreducible] def Net.test (x : PrimePlace L) (C : L.Sub ((Σ _ : α, Unit) ⊕ Σ _ : α, Unit)) (y : 𝒩.P) : ℝ :=
  letI B := blockOf (𝒩.member Y x.1.leg y) p m
  testAt (power W x.1 1) x.2 θ (Mat.snd.comp .fst + .snd) (C.prod B) - rk B

include o

theorem Net.tendsto_test (y : F.I → 𝒩.P) : Tendsto (fun i => 𝒩.test Y θ p m (F.p i, F.v i) (C i) (y i)) F.𝒰
    (𝓝 (exc ((redMod θ (F.limit.lim C)).map .snd) (redMod θ (blockOf (fun m => F.limit.lim fun i => 𝒩.member Y (F.p i).leg (y i) m) p m)))) := by
  have := (F.limit.tendsto_test_lim (Mat.snd.comp .fst + .snd) (fun i => (C i).prod (blockOf (𝒩.member Y (F.p i).leg (y i)) p m)) o).sub
    (F.limit.tendsto_rk fun i => blockOf (𝒩.member Y (F.p i).leg (y i)) p m)
  rw [F.limit.lim_prod, test_eq_rk _ _ o, Lax.map_prod, map_prod_comp_add, lim_blockOf] at this
  unfold Net.test; rwa [exc, Spec.rk_eq]

theorem Net.tendsto_above (U c) : Tendsto (fun i => 𝒩.above U c fun k => 𝒩.test Y θ p m (F.p i, F.v i) (C i) ⟨c, k⟩) F.𝒰 (𝓝 (𝒩.above U c fun k =>
    exc ((redMod θ (F.limit.lim C)).map .snd) (redMod θ (blockOf (fun m => F.limit.lim fun i => 𝒩.member Y (F.p i).leg ⟨c, k⟩ m) p m)))) := by
  simp only [(𝒩.above U c).apply_fintype]
  exact tendsto_finsetSum _ fun k _ => (𝒩.tendsto_test p m o F C fun _ => ⟨c, k⟩).const_mul _

end

namespace Net.Serves
variable {𝒩} [HasCopies L] {Θ : Integers.Theta L} {t : ℕ → ℝ} {s 𝒜 U} (h : 𝒩.Serves S Y s 𝒜) (typ : s ∈ typicalFar W)
  (same : ∀ p, Θ.primes.div p = W.primes.div p) (l : Tendsto t atTop atTop)
include h typ same l

theorem slow_law (u : U ∈ 𝒜) (p : α → Equiv.Perm Site) (m) (o : 0 < θ) : ∀ᶠ r in slow W Θ t, r.toFar ∈ s → ∀ X,
    (r.w.restrict (r.plane ⁻¹' U) fun z => exc X (redMod θ (blockOf (r.value Y.toRules z) p m))) =
      r.above 𝒩 U fun z => exc X (redMod θ (blockOf (fun m => r.limit.lim fun i => 𝒩.member Y (r.p i).leg (r.pt 𝒩 i (z i)) m) p m)) := by
  have main {a b : ∀ r : Run W, (r.K.Red θ).Sub (Σ _ : α, Unit) → ℝ} (h : ∀ ε > 0, ∀ᶠ r in slow W Θ t, r.toFar ∈ s → ∀ X, |a r X - b r X| ≤ 4 * ε) :
      ∀ᶠ r in slow W Θ t, r.toFar ∈ s → ∀ X, a r X = b r X := (eventually_forall_pos h fun l h k X => (h k X).trans (by linarith)).mono
    fun r h k X => eq_of_forall_dist_le fun ε e => (h (ε / 4) (by positivity) k X).trans (by linarith)
  refine main fun ε e => ?_
  obtain ⟨b, early⟩ := (h.law m u o e).exists
  let q (c x) := ∀ C, |𝒩.above U c (fun k => 𝒩.test Y θ p m x C ⟨c, k⟩) - 𝒩.above U b fun k => 𝒩.test Y θ p m x C ⟨b, k⟩| ≤ 3 * ε
  have near : ∀ᶠ c in atTop, ∀ᶠ y in usual Θ t, q c y.2 := by
    refine (h.law m u o e).mono fun c late => usual_of_typical same l (Eventually.mono typ fun F k _ => Weight.eventually_forall fun C => ?_)
    refine ((𝒩.tendsto_above p m o F C U c).sub (𝒩.tendsto_above p m o F C U b)).abs.eventually_le_const ?_
    have x := abs_le.1 (early F k p ((redMod θ (F.limit.lim C)).map .snd)); have y := abs_le.1 (late F k p ((redMod θ (F.limit.lim C)).map .snd))
    exact abs_lt.2 ⟨by linarith [x.1, y.2], by linarith [x.2, y.1]⟩
  filter_upwards [slow_eventually near] with r near k X
  obtain ⟨C, rfl⟩ := exists_map_redMod X
  obtain ⟨C, _, rfl⟩ := r.limit.exists_lim C
  have a := tendsto_restrict (fun i => 𝒩.w (r.c i)) (fun i => {k | ↑(𝒩.point (r.c i) k) ∈ U}) (f := fun i k => 𝒩.test Y θ p m (r.x i) (C i) ⟨_, k⟩)
    fun z => 𝒩.tendsto_test p m o r.toFar C fun i => ⟨_, z i⟩
  replace a := le_of_tendsto (a.sub (𝒩.tendsto_above (Y := Y) p m o r.toFar C U b)).abs (near.mono fun i h => h (C i))
  have b := early _ k p ((redMod θ (r.limit.lim C)).map .snd)
  exact (abs_sub_le _ _ _).trans ((add_le_add b ((abs_sub_comm ..).trans_le a)).trans_eq (by ring))

theorem slow_hasType : ∀ᶠ r in slow W Θ t, r.toFar ∈ s → ∀ f, r.IsGood R f →
    (r.seqs R 𝒩).HasType (r.mean 𝒩) ∧ ((r.seqs R 𝒩).push r.limit.point f).HasType (r.mean 𝒩) := by
  have c : (countableTests S).Countable := Set.countable_range _
  have legs : Tendsto (fun y : ℕ × PrimePlace L => (y.2.1.leg, (1 : Leg))) (usual Θ t) genericLegs :=
    (GenericLegs.far_iff.2 (by simpa [Function.comp_def, Real.exp_log (prime_pos _)] using Real.tendsto_exp_atTop.comp (tendsto_log_usual l))).mono_right le_sup_left
  have up (T : Test) (o : T.n = 1) := slow_tendsto (W := W) (Θ := Θ) (t := t) (k := h.tendsto_rk o)
    (u := fun c y => 𝒩.w c fun k => rk ((T.block (fun g => Y.member (.ofPoint g y.2.1.leg 1)) fun _ => 𝒩.member Y y.2.1.leg ⟨c, k⟩).map T.mat))
    fun c => by
      simp only [Weight.uniform_apply]
      exact (tendsto_finsetSum _ fun k _ => (tendsto_test_rk R.fixed T (fun g m => .gen ((⟨g, 0⟩ : Anchor), m))
        fun m => .gen ((⟨𝒩.point c k, 0⟩ : Anchor), m)).comp legs).div_const _
  filter_upwards [(eventually_countable_ball c).2 fun T _ => eventually_imp_distrib_left.2 (up T), (eventually_countable_ball c).2 fun T _ =>
    eventually_countable_forall.2 fun n : ℕ => h.slow_law typ same l h.univ T.p (fun a => (T.x a).2) n.cast_add_one_pos] with r up law k f good
  have cont : (r.seqs R 𝒩).IsContinuous (r.mean 𝒩) := fun m ε e => (dist_member_le (Y := Y) m e).mono fun _ d => .of_forall fun _ =>
    le_of_tendsto' (tendsto_dist_ultralimit ..) fun _ => d ..
  have comm (X : S.const.lin.Sub Unit) : r.limit.point (r.const R X) = f X := by
    simpa using ((Far.embeds_iff.1 good.embeds).eq_point r.isFar_one.generic (S.const.incl_mem X)).symm
  have le (T) (m : T ∈ countableTests S) (o : T.n = 1) : (r.seqs R 𝒩).meanRank (r.mean 𝒩) T ≤ T.generic S := by
    rw [Sample.meanRank, pow_of_one _ o]
    refine (tendsto_nhds_unique (Weight.tendsto_ultralimit₃ _ fun z => ?_) (up T m o)).le
    have e (i) : (T.block (fun g => Y.member (.ofPoint g (r.p i).leg 1)) fun _ => 𝒩.member Y (r.p i).leg ⟨_, z i⟩) = sigma fun a =>
        perm (T.p a) (Y.member (.ofPoint ((T.x a).1.elim id fun _ => 𝒩.point _ (z i)) (r.p i).leg 1) (T.x a).2) :=
      congrArg Lin.Sub.sigma (funext fun a => by dsimp only; cases (T.x a).1 <;> rfl)
    simp only [e]
    convert tendsto_rk_ultralimit r.𝒰 _ using 3; swap; infer_instance
    rw [ultralimit_map₂, ultralimit_sigma]
    refine congrArg (fun X => (Lin.Sub.sigma X).map T.mat) (funext fun a => ?_)
    rw [ultralimit_perm]; dsimp only; cases (T.x a).1 <;> simp
  have ge (T) (m : T ∈ countableTests S) := good.generic.le_meanRank (Q := (r.seqs R 𝒩).push r.limit.point f) (w := r.mean 𝒩) T fun n C => by
    simpa [Run.above, ValuedLimit.point_ultralimit₂] using law T m n k C
  exact ⟨Sample.hasType_push (y := (SitedFieldEmbedding.id _).toPoint) cont comm (fun _ => rfl) (fun m X => by grw [Lax.map_le]; simp) le ge,
    Sample.hasType_push cont comm comm (fun _ _ => le_rfl) le ge⟩

theorem slow_alike : ∀ᶠ r in slow W Θ t, r.toFar ∈ s → ∀ f, r.IsGood R f → ∀ U ∈ 𝒜, ∀ (α : Type) [Finite α] (p : α → Equiv.Perm Site) (m), ∀ θ > 0,
    SameMeanRanks (r.w.restrict (r.plane ⁻¹' U)) (r.above 𝒩 U) (fun z => redMod θ (blockOf (r.value Y.toRules z) p m))
      fun z => redMod θ (blockOf (((r.seqs R 𝒩).push r.limit.point f).value z) p m) := by
  filter_upwards [h.slow_hasType R typ same l, (eventually_countable_ball h.countable).2 fun U u => eventually_countable_forall.2 fun k =>
    eventually_countable_forall.2 fun m : Fin k → ℕ => eventually_countable_forall.2 fun n : ℕ =>
      h.slow_law typ same l u 1 (TopologicalSpace.denseSeq Member ∘ m) n.cast_add_one_pos] with r type law k f good U u α _ p m θ o
  refine alike_blocks (Q := r.sample R f) good.generic.type (type k f good).2 (Weight.restrict_le _ _) (Weight.restrict_le _ _) (fun c m n => ?_) p m o
  have e : (r.w.restrict (r.plane ⁻¹' U)).mass = (r.above 𝒩 U).mass := by
    have := law U u 1 0 0 k ⊤
    have e (P m) := r.rk_member Y.toRules P m; unfold Far.member at e
    norm_num [excess_of_ge₂ le_top, blockOf, Far.value, e, -Lax.map_sigma] at this ⊢; exact this
  exact ⟨e, fun X => by simpa only [excess_eq_rank_sub_rank_inf₂, Weight.map_sub, Weight.const, e, sub_right_inj, inf_comm X, ValuedLimit.point_ultralimit₂] using law U u c m n k X⟩

end Net.Serves
end RankTwoForms.Lift.Near
