import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.ConversionStep
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.ProductsWithLine

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.StrongRankDescent

open CategoryTheory QuaternionForms RamanujanBound Ram Filter Topology Robustness Robustness.Link Robustness.Link.Wide
open GaussianFoundations.Laurent (OpField)
open Summit.Model (blockRank)
open Products.Rough (Finite')
open Robustness.Covers (Cvx)
open FormsAsCovers.Shear (tw)
open Grand.Limit (Divisors)
open scoped Grand.GradedComplexes

variable {P ι : Type} [Divisors P] {d N k : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {H' : (convex (P × ℝ)).Convex} {η : ℝ}
  {K : ι → Type} [∀ i, OpField (K i)] [∀ i, Algebra ℚ (K i)]

structure Lined (Y : X.Over) (D₀ : Scales ι (X.self.all.rich H)) (D₁ : Scales ι (X.line.self.all.rich H')) (N k : ℕ) (t : ι → Transport.Test H') (l₀ l₁ : ℝ) where
  z : Deg H
  B : ι → Deg H
  𝒵₀ : ι → Set (Deg H)
  𝒵₁ : ι → Set (Deg H')
  a : ι → Deg H'
  pull : H.1 ∘ Prod.fst ∈ Deg H'
  filter : D₁.𝒰 = D₀.𝒰
  low : Kept Y D₀ N 𝒵₀ fun _ => {z}
  high : Kept X.line.self D₁ N 𝒵₁ fun _ => ∅
  supportCondition (i : ι) : B i ∈ 𝒵₀ i ∧ (onLines X).deg pull (B i) ∈ 𝒵₁ i ∧ ∀ y ∈ 𝒵₀ i, ∃ j : ℕ, (B i).1 ≤ (y + j • z).1
  middle (i : ι) : ∀ y ∈ 𝒵₁ i, ∃ x ∈ 𝒵₀ i, x.1 = (y.1 ⟨·, 0⟩)
  above (i : ι) : Cvx ((2 : ℝ) • D₁.h i - (onLines X).deg pull (D₀.h i)) ∧ Cvx (D₁.h i - (onLines X).deg pull z)
  points (i : ι) : Cvx (a i) ∧ Cvx (D₁.h i - a i) ∧ ∀ p, (a i).1 (p, 0) = 0
  hilbert (i : ι) {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] (Q : (X.line.self.all.axes H').Mod R) : l₁ * D₁.t i Q = t i fun c => Q.obj.chi (c - (2 * (d + 1) + 3 + k) • D₁.h i)
  slope : ∀ᶠ i in D₀.𝒰, ∀ ⦃R : Type⦄ [Ring R] [Algebra ℚ R] [BigLength R] ⦃Q : (X.line.self.all.axes H').Mod R⦄, (kindOf _ (𝒵₁ i) {(onLines X).deg pull z}).Has (D₁.h i) Q →
    t i Q.obj.chi = l₀ * (D₀.t i ((onLines X).cx pull ((tw _ _ (a i)).obj Q)) - D₀.t i ((onLines X).cx pull ((tw _ _ 0).obj Q)))

theorem has_more {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {E : (Y.all.axes H).Mod R} {h z B : Deg H} {𝒵} (s : Suits N h 𝒵 {z}) (b : B ∈ 𝒵) (l : ∀ y ∈ 𝒵, ∃ j : ℕ, B.1 ≤ (y + j • z).1) :
    (Generic.kind Y z B).Has h E → (kindOf Y.all 𝒵 {z}).Has h E := fun k => by
  have mul {x y : Deg H} (p : 0 ≤ x.1) (q : 0 ≤ y.1) : (Y.all.cox H).form (x + y) = (Y.all.cox H).form x * (Y.all.cox H).form y := Grand.GradedComplexes.form_ext (by simp) <| by
    rw [Grand.GradedComplexes.mul_x, (form_eq p).2, (form_eq q).2, (form_eq (a := x + y) (add_nonneg p q)).2, ← Tests.Filtration.of_mul (Y.all.one p) (Y.all.one q) rfl, one_mul]
  refine ⟨k.thick, ?_, by rintro _ ⟨_, rfl, rfl⟩; exact k.unit _ rfl⟩
  rintro _ ⟨y, m, rfl⟩
  obtain ⟨⟨j, l⟩, p, -⟩ := And.intro (l y m) (s.kill y m)
  refine Generic.kills_iff.1 ?_
  clear m
  induction j generalizing y with
  | zero => exact (Generic.kills_iff.2 (k.kill _ rfl)).of_dvd ⟨_, by rw [← mul (y := y - B) (s.kill B b).1 (by simpa using l), add_sub_cancel]⟩
  | succ j ih =>
    have z0 := (s.pole z rfl).1.2
    replace ih := ih (y + z) (by rwa [add_assoc, ← succ_nsmul']) (add_nonneg p z0)
    rw [mul p z0, Grand.GradedComplexes.kills_mul] at ih
    have := k.unit _ rfl
    have away : Tests.Mods.Avoids ((Y.all.cox H).form z) E.obj := (ObjectProperty.ι _).map_isIso (Shear.sec ((Y.all.cox H).form z).cen ((Y.all.cox H).form z).g E)
    have := away.eq_zero ih
    exact this

theorem Kept.multiple {D : Scales ι (X.self.all.rich H)} {𝒵 𝒱} (kept : Kept Y D N 𝒵 𝒱) {U V : ∀ i, GrMod (X.self.all.deg H) (ModuleCat.{0} (K i)ᵐᵒᵖ)} {x y w : ι → ℝ} (v : D.Reads η V x)
    (u : D.Reads η U y) (pos : 0 < η) (k : ∀ i, w i ∈ Set.Icc 0 1 ∧ Multiple {a | Cvx a} (w i) (V i) (U i) ∧ Generic.IsOnto (U i) (D.κ i) (D.h i) (Generic.reach d)) :
    ∀ᶠ i in D.𝒰, |x i - w i * y i| ≤ Generic.Scale.slack d * η + η := by
  refine (v.same (c := 1) (c' := fun i => ⟨w i, (k i).1.1⟩) u pos.le pos (.of_forall fun i => ⟨⟨le_rfl, (k i).1.2⟩, ⟨by simp, mul_le_of_le_one_left pos.le (k i).1.2⟩, (k i).2.2⟩) ?_).mono
    fun _ l => by simpa using! l
  obtain ⟨⟨_, _, _, p⟩, _, _, _, q⟩ := And.intro v u
  filter_upwards [p, q] with i p q α β _ _ a b s _
  have _ j : Finite' (K i) ((V i).obj (b j)) := ⟨p.1.finite (b j).2⟩
  have _ j : Finite' (K i) ((U i).obj (b j)) := ⟨q.1.finite (b j).2⟩
  obtain ⟨t, o, e⟩ := exists_block (F := X.self.all) (a · |>.1) (b · |>.1) fun j l => s l j
  refine ⟨.ofReal (blockRank (V i) (a ·) (b ·) fun j l => s l j), ENNReal.ofReal_ne_top, (one_mul _).trans ((gauge_eq ..).trans (ENNReal.ofReal_toReal (Rk.ne_top _ _)).symm), ?_⟩
  rw [e, (k i).2.1 (fun l => (kept.row (a l).2).1) (fun j => (kept.row (b j).2).1) o, ← e, ENNReal.ofReal_mul (k i).1.1, gauge_eq]
  exact congrArg₂ _ (ENNReal.ofReal_eq_coe_nnreal _).symm (ENNReal.ofReal_toReal (Rk.ne_top _ _)).symm

theorem Lined.deep_push {D₀ : Scales ι (X.self.all.rich H)} {D₁ : Scales ι (X.line.self.all.rich H')} {t l₀ l₁} (Λ : Lined Y D₀ D₁ N k t l₀ l₁) {Q : ∀ i, (X.line.self.all.axes H').Mod (K i)ᵐᵒᵖ}
    (deep : AreDeep (H := fun _ => H') D₀.𝒰 D₁.h Λ.𝒵₁ (fun _ => {(onLines X).deg Λ.pull Λ.z}) (fun _ => X.line.self.all) Q) {o : ι → Deg H'} (p : ∀ i, Cvx (o i) ∧ Cvx (D₁.h i - o i)) :
    AreDeep (H := fun _ => H) D₀.𝒰 D₀.h Λ.𝒵₀ (fun _ => {Λ.z}) (fun _ => X.self.all) fun i => (onLines X).cx Λ.pull ((tw _ _ (o i)).obj (Q i)) := fun ε z => by
  have x := Proper.price_directImageConstant_pos (d := d) (d' := d + 1); have y := Transport.cost_twist_constant_pos (d + 1) 2
  obtain ⟨δ, δ0, lt⟩ := exists_pos_mul_lt z (Proper.price d (d + 1) * Transport.cost (d + 1) 2)
  filter_upwards [(show Tendsto (· * 2 : ℝ → ℝ) (𝓝[>] 0) (𝓝[>] 0) by simpa using TendstoNhdsWithinIoi.mul_const two_pos (tendsto_id (x := 𝓝[>] (0 : ℝ)))).eventually (deep δ δ0),
    Ioc_mem_nhdsGT one_half_pos] with θ k ⟨θ0, θ1⟩
  refine k.mono fun i ⟨has, le⟩ => ?_
  have nef := (Λ.high.suits i).nef
  refine ⟨has_more (Λ.low.suits i) (Λ.supportCondition i).1 (Λ.supportCondition i).2.2 ((onLines X).has_cx _ ((Λ.low.suits i).pole _ rfl).1.2 ((Λ.low.suits i).kill _ (Λ.supportCondition i).1).1 (D₀.ample i).nef (D₁.ample i)
    (has_tw (D₁.ample i) ⟨has.thick, fun _ e => has.kill _ ⟨_, (Λ.supportCondition i).2.1, e.symm⟩, fun _ e => has.unit _ ⟨_, rfl, e.symm⟩⟩ _)),
    ((onLines X).gauge_directImage_le (p := (2 : ℝ) • D₁.h i) _ (D₀.ample i).nef (nef.smul zero_le_two) (.of_nef (Summit.Line.isConvex_fst (D₀.ample i).nef) (Λ.above i).1)
      (.of_nef (p i).1 (((p i).2.add nef).congr (b := (2 : ℝ) • D₁.h i - o i))) ⟨θ0.le, θ1⟩).trans ?_⟩
  have dom : Transport.Dom (X.line.self.all.rich H') ((2 : ℝ) • D₁.h i) ((2 : ℝ) • D₁.h i) := Covers.In.of (nef.smul zero_le_two) Cvx.zero.congr
  grw [← lt, mul_assoc, ← le, Hodge.thinOf, Transport.thin_le (D₁.ample i).nef dom, Transport.size_le (D₁.ample i).nef dom, smul_smul, Ranks.Kind.gauge, mul_add (Transport.cost ..)]
  gcongr _ * (?_ + ?_); rfl
  linarith only [mul_nonneg θ0.le (mul_nonneg y.le (Transport.size_nonneg (D₁.h i) (Q i)))]

omit [NeZero d] in
theorem below_add {h a : Deg H} {n R : ℕ} (c : Cvx h) (l : n + k ≤ R) (m : Cvx (n • h - a)) : Cvx (R • h - (a + k • h)) :=
  (m.add (c.smul (sub_nonneg.2 (Nat.cast_le.2 l)))).congr (by push_cast; module)

def shortConvexRows (h : Deg H) (p : Deg H') (n : ℕ) : Set (Deg H') := {c | Cvx c ∧ ∃ j ∈ Set.Icc 1 n, (c.1 ⟨·, 0⟩) = (j • h).1 ∧ breadth c ≤ (j + 1 : ℕ) * breadth p}

omit [NeZero d] in
theorem SmallSlopeLinePolarisation.add_nsmul_mem_band {h : Deg H} {p c : Deg H'} {ε m n} (s : SmallSlopeLinePolarisation h p N ε) (l : m + k ≤ n) : c ∈ shortConvexRows h p m → c + k • p ∈ shortConvexRows h p n := fun ⟨cv, j, ⟨_, _⟩, e, b⟩ =>
  ⟨(cv.add (s.nef.smul k.cast_nonneg)).congr, j + k, ⟨by omega, by omega⟩, by rw [add_smul]; exact congrArg₂ (· + k • ·) e s.mid, by
    rw [map_add, map_nsmul, nsmul_eq_mul]; push_cast at b ⊢; linarith⟩

omit [NeZero d] in
theorem SmallSlopeLinePolarisation.ray_subset_band {h : Deg H} {p : Deg H'} {ε} (s : SmallSlopeLinePolarisation h p N ε) : ray p k ⊆ shortConvexRows h p k := Set.forall_mem_image.2 fun j l =>
  ⟨(s.nef.smul j.cast_nonneg).congr, j, l, congrArg (j • ·) s.mid, by simp [add_mul, breadth_nonneg s.nef]⟩

set_option maxHeartbeats 1600000 in
theorem exists_round (d k : ℕ) [NeZero d] : ∃ n : ℕ, ∃ C ≥ (1 : ℝ), ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H H'} [Fact (X.IsBig H.1)]
    {D₀ : Scales ι (X.self.all.rich H)} {D₁ : Scales ι (X.line.self.all.rich H')} {N t l₀ l₁ ε η y} (Λ : Lined Y D₀ D₁ N k t l₀ l₁) (s : ∀ i, SmallSlopeLinePolarisation (D₀.h i) (D₁.h i) N ε)
    {𝕋 : ι → Summit.Near.EvenSiteBaseChange Y} {T : ∀ i, ShiftRepresentation (𝕋 i).base.flat} (w : ∀ i, Wheel ((s i).toCircleProduct (T i)).toShiftRepresentation) {K : ι → Type} [∀ i, OpField (K i)] [∀ i, Algebra ℚ (K i)]
    {W : ∀ i, GrMod (Y.wide.deg H) (ModuleCat.{0} (K i)ᵐᵒᵖ)}, n ≤ N → 0 < η → Mild D₀.𝒰 D₀.h Λ.𝒵₀ (fun _ => {Λ.z}) W → D₀.Reads η (R := fun i => (K i)ᵐᵒᵖ) (byTerms <| W ·) y →
    (∀ᶠ i in D₀.𝒰, ∀ c ∈ shortConvexRows (D₀.h i) (D₁.h i) n, kos Rk ((w i).long (W i)) (D₁.ample i).axes.cen (D₁.h i) c ≤ .ofReal η) →
    (Mild D₁.𝒰 D₁.h Λ.𝒵₁ (fun _ => ∅) fun i => (w i).long (W i)) ∧ ∃ x, D₁.Reads (C * η) (R := fun i => (K i)ᵐᵒᵖ) (fun i => ((w i).long (W i)).twist ((2 * (d + 1) + 3 + k) • D₁.h i)) x ∧
      ∀ᶠ i in D₀.𝒰, |l₁ * x i - l₀ * (width (s i).L (slopes (Λ.a i)) * y i)| ≤ |l₀| * (C * η) := by
  obtain ⟨R, eq⟩ : ∃ R, 2 * Generic.reach d + 1 + Generic.reach (d + 1) + (2 * (d + 1) + 3 + k) = R := ⟨_, rfl⟩
  obtain ⟨n, serves, n0⟩ := ((eventually_serves (d + 1) R).and (eventually_gt_atTop 0)).exists
  obtain ⟨c, c1, large⟩ := exists_ge_ge (1 : ℝ) (n * ((d + 1 : ℕ) + 2))
  obtain ⟨C, C1, big⟩ := exists_ge_ge c (2 * (Generic.Scale.slack d * c + c))
  refine ⟨R + n, C, c1.trans C1, fun {P ι} _ X Y H H' _ D₀ D₁ N t l₀ l₁ ε η y Λ s 𝕋 T w K _ _ W le pos mild reads reg => ?_⟩
  have nN : n ≤ N := by omega
  have R₀ : 2 * Generic.reach d + 1 ≤ R := by omega
  have R₁ : Generic.reach (d + 1) + (2 * (d + 1) + 3 + k) ≤ R := by omega
  let π := (onLines X).deg Λ.pull
  have flat x : slopes (π x) = 0 := (HasSlopes.of_eq (w := 0) x.1 fun _ _ _ => by simp [π]).eq
  have cv {x} (c : Cvx x) : Cvx (π x) := Summit.Line.isConvex_fst c
  have pole i := ((Λ.low.suits i).pole _ rfl).1
  have long := mild.long (𝒵' := Λ.𝒵₁) (𝒱' := fun _ => {π Λ.z}) w (fun i => ((s i).mid_eq _).1)
    (fun i => (le_mul_of_one_le_left (breadth_nonneg (s i).nef) (Nat.one_le_cast.2 (n0.trans_le nN))).trans (s i).short)
    (fun i z m => ⟨((Λ.high.suits i).kill z m).1, let ⟨_, k, e⟩ := Λ.middle i z m; Set.mem_of_eq_of_mem (Subtype.ext e.symm) k⟩)
    fun i _ e => e ▸ ⟨⟨cv (pole i).1, fun _ => (pole i).2 _⟩, flat _, rfl⟩
  have fin i a (c : Cvx a) : elen (((w i).long (W i)).obj a) ≠ ⊤ := Rk_ne_top (long.space i c).fg_top _
  obtain ⟨Q, deep, shades⟩ := AreBoundedUniformlyThick.round (F := fun _ => X.line.self.all) (H := fun _ => H') serves (long.areFirm fun i =>
    { (Λ.high.suits i).mono n0 nN with pole := fun _ e => e ▸ ⟨⟨cv (pole i).1, fun _ => (pole i).2 _⟩, (Λ.above i).2⟩ }) (fun _ => D₁.moves) (fun _ => X.line.self.exists_central)
    (D₁.ample · |>.axes) fun _ => rfl
  replace shades : ∀ᶠ i in D₀.𝒰, Generic.IsNearIsoOnRows (c * η) ((w i).long (W i)) (Q i) {c | Cvx (R • D₁.h i - c)} (shortConvexRows (D₀.h i) (D₁.h i) R) := reg.mono fun i reg =>
    (shades i η pos.le).mono le_rfl (fun a m => ⟨m.1, List.forall_mem_cons.2 ⟨fun _ l => reg _ ((s i).add_nsmul_mem_band (Nat.add_le_add_left l R)
      ((s i).ray_subset_band ⟨1, ⟨le_rfl, le_of_add_le_right R₀⟩, one_smul ..⟩)), List.forall_mem_singleton.2 fun _ l => reg _ ((s i).add_nsmul_mem_band (Nat.add_le_add_left l R) m)⟩⟩)
      (by grw [← mul_assoc, large])
  have c0 : 0 < c * η := by positivity
  have push {o : ι → Deg H'} (p : ∀ i, Cvx (o i) ∧ Cvx (D₁.h i - o i) ∧ ∀ p, (o i).1 (p, 0) = 0) :
      ∀ᶠ i in D₀.𝒰, |D₀.t i ((onLines X).cx Λ.pull ((tw _ _ (o i)).obj (Q i))) - width (s i).L (slopes (o i)) * y i| ≤ Generic.Scale.slack d * (c * η) + c * η := by
    refine Λ.low.multiple (V := fun i => ((onLines X).map Λ.pull).res (((w i).long (W i)).twist (o i))) (Λ.low.reads (fun ε z => ?_) c0.le (fun i a c => fin i _ ((cv c).add (p i).1))
      (shades.mono fun i k => ((k.twist (o i)).direct ((onLines X).proper Λ.pull).axes).mono (fun a m => ?_) ?_)) (reads.mono (le_mul_of_one_le_left pos.le c1)) c0 fun i =>
      ⟨width_mem, (w i).multiple (fun c => ⟨Rk_ne_top (mild.space i c).fg_top _⟩) _ (p i).1 (Subtype.ext (funext (p i).2.2)),
        Λ.low.kind i ▸ onto_res _ (Λ.low.suits i) (onto_res _ (Λ.low.suits i) (mild.onto (Λ.low.suits i) _))⟩
    · exact Λ.deep_push deep (fun i => (p i).imp_right And.left) ε z
    · have := ((cv m).add (p i).2.1).add (((Λ.above i).1.smul (Generic.reach d).cast_nonneg).add ((s i).nef.smul (sub_nonneg.2 (Nat.cast_le.2 R₀))))
      rw [map_sub, map_nsmul] at this; exact this.congr (b := R • D₁.h i - (π a + o i)) (by push_cast; module)
    rintro _ ⟨j, l, rfl⟩
    refine ⟨(cv ((Λ.low.suits i).nef.smul j.cast_nonneg).congr).add (p i).1, j, ⟨l.1, by have := l.2; omega⟩, funext fun x => add_eq_left.2 ((p i).2.2 x), ?_⟩
    have b := breadth_nonneg (p i).2.1
    change breadth (π _ + o i) ≤ _
    rw [map_sub] at b; rw [map_add, show breadth (π _) = 0 + 0 from congrArg (fun w : ℝ × ℝ => w.1 + w.2) (flat _)]
    push_cast; nlinarith only [b, mul_nonneg j.cast_nonneg (breadth_nonneg (s i).nef)]
  have loose : AreDeep (H := fun _ => H') D₁.𝒰 D₁.h Λ.𝒵₁ (fun _ => ∅) (fun _ => X.line.self.all) Q :=
    Λ.filter ▸ fun ε p => (deep ε p).mono fun _ k => k.mono fun _ k => ⟨⟨k.1.thick, k.1.kill, Set.forall_mem_image.2 nofun⟩, k.2⟩
  refine ⟨Λ.filter ▸ { long with unit := fun _ _ _ => nofun }, _, 
    (Λ.high.reads (U := fun i => ((w i).long (W i)).twist ((2 * (d + 1) + 3 + k) • D₁.h i)) (deep_tw loose D₁.ample fun i => in_nsmul (s i).nef (2 * (d + 1) + 3 + k)) c0.le
    (fun i a c => fin i _ (c.add (a := a) (Values.convex_nsmul (e := D₁.h i) (s i).nef (2 * (d + 1) + 3 + k)))) (Λ.filter ▸ shades.mono fun i l => (l.twist _).mono
      (fun a m => below_add (s i).nef R₁ m)
      fun _ m => (s i).ray_subset_band (ray_add m R₁))).mono (by gcongr), ?_⟩
  filter_upwards [push Λ.points, push (o := 0) fun i => ⟨.zero, by simpa using (s i).nef, fun _ => rfl⟩, Λ.slope, (deep 1 one_pos).exists.choose_spec] with i x z slope has
  rw [Λ.hilbert, show (fun c => _) = (Q i).obj.chi from funext fun c => by simp [Axes.Large.chi], slope has.1, ← mul_sub, abs_mul]
  rw [Pi.zero_apply, map_zero, show width (s i).L 0 = 0 by simp [width], zero_mul] at z
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_le] at x z ⊢; constructor <;> linarith only [x.1, x.2, z.1, z.2, mul_le_mul_of_nonneg_right big pos.le]

end FormsAsCovers.Summit.Prime.StrongRankDescent
