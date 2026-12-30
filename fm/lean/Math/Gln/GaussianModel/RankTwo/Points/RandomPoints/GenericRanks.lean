import Gln.GaussianModel.RankTwo.Points.RandomPoints.Sequences
import Gln.GaussianModel.RankTwo.Points.RandomPoints.SmallNumbers.Main
import Gln.GaussianModel.RankTwo.Points.Values.CountableTests
import Gln.GaussianModel.RankTwo.GenericSurface.UltrapowerEmbedding
import Gln.GaussianModel.RankTwo.GenericSurface.Basic

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology MeasureTheory
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L Ω : Lin} [World L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {I : Type} {P : I → ℕ} {s : I → Leg} {c : ℝ}

theorem pow_prod_apply {α β : Type} (w : Weight α) (v : Weight β) [v.IsFinite] {n} (f : (Fin n → α × β) → ℝ) :
    (w.prod v).pow n f = w.pow n fun x => v.pow n fun y => f fun k => (x k, y k) := by
  induction n with
  | zero => exact congrArg f (Subsingleton.elim ..)
  | succ n h =>
    simp only [Weight.pow_succ_apply, Weight.prod_apply, h, Weight.IsFinite.comm v (w.pow n)]
    congr! 10 with a x b y k; cases k using Fin.cases <;> rfl

namespace Test
variable (t : Test)

omit [Complete Ω] in
theorem rk_map_block {a z} (h : ∀ g m, rk (a g m : Ω.Sub Unit) = 1 / 2) (k : ∀ i m, rk (z i m : Ω.Sub Unit) = 1 / 2) :
    rk ((t.block a z).map t.mat) = Nat.card t.α / 2 - rk (t.block a z ⊓ .ker t.mat) := by
  have := Fintype.ofFinite t.α
  have e : ∀ x m, rk (Sum.elim a z x m) = 1 / 2 := Sum.rec h k
  rw [eq_sub_iff_add_eq', rk_exact]; simp [blockOf, rk_sigma, e, div_eq_mul_inv]

theorem tendsto_block (𝒰 : Ultrafilter ℕ) (a : ℕ → G → Member → L.Sub Unit) (z : ℕ → Fin t.n → Member → L.Sub Unit) :
    Tendsto (fun i => rk ((t.block (a i) (z i)).map t.mat)) 𝒰
      (𝓝 (rk ((t.block (K := FieldUltrapower 𝒰 L) (fun g m => ulim 𝒰 (a · g m)) fun k m => ulim 𝒰 (z · k m)).map t.mat))) := by
  have e x m : (ulim 𝒰 fun i => Sum.elim (a i) (z i) x m) = Sum.elim (fun g m => ulim 𝒰 (a · g m)) (fun k m => ulim 𝒰 (z · k m)) x m := by cases x <;> rfl
  simpa only [block, blockOf, ultralimit_map₂, ultralimit_sigma, ultralimit_perm, e] using tendsto_rk_ultralimit 𝒰 fun i => (t.block (a i) (z i)).map t.mat

abbrev atLeg (Y : Rules W) (s : Leg) (z : Fin t.n → G × Qbar) : L.Sub (Σ _ : t.α, Unit) :=
  t.block (fun g => Y.member (.ofPoint g s 1)) fun k => Y.member ⟨(z k).1, s, 1, (z k).2⟩

abbrev entry (a : t.α) : Entry (Fin t.n) := ((t.x a).1.map (⟨·, 0⟩) id, (t.x a).2)

def rank (Y : Rules W) : ℝ := Nat.card t.α / 2 - Y.generic t.p t.entry (.ker t.mat)

theorem tendsto_rank (σ : SmallNumbers W) (Y : Coordinate W) {l : Filter I} (p : Tendsto P l atTop) (far : Tendsto (fun i => (s i : ℝ)) l atTop)
    (le : ∀ᶠ i in l, s i ≤ c * P i) :
    Tendsto (fun i => (σ.points (P i)).pow t.n fun z => |rk ((t.atLeg Y.toRules (s i) z).map t.mat) - t.rank Y.toRules|) l (𝓝 0) := by
  refine (tendsto_zero_iff_le fun _ => Weight.IsFinite.nonneg _ fun _ => abs_nonneg _).2 fun ε e => ?_
  obtain ⟨M, pos, b⟩ := (by fun_prop : Bdd fun X : L.Sub t.κ => |rk X - t.rank Y.toRules|).exists_pos
  obtain ⟨C, -, vol⟩ := volume_altitude
  obtain ⟨R, r, tight⟩ := ((eventually_gt_atTop 0).and (((((tendsto_pow_atTop two_ne_zero).const_div_atTop C).const_mul (t.n : ℝ)).mul_const M).eventually_le_const
    (u := ε / 2) (by simpa))).exists
  obtain ⟨δ, d, h⟩ := (scattered Y).test t.p t.entry (K := .ker t.mat) (3 * R) (Class.comap _ (Class.bot _)) _ (half_pos e)
  obtain ⟨η, o, small⟩ := exists_pos_mul_lt d c
  have legs : Tendsto (fun i => (s i, (1 : Leg))) l farLegs := tendsto_comap_iff.2 (far.atTop_div_const (Leg.pos 1))
  filter_upwards [legs.eventually h, p.eventually (σ.scattered η o), le, far.eventually_gt_atTop 0, p.eventually_gt_atTop 0] with i h scat le s0 p0
  have rare : ((netLaw (P i)).pow t.n).prob {B | ∃ k, 3 * R < size (B k)} ≤ t.n * (C / R ^ 2) := by
    refine (Weight.prob_exists_le ..).trans ((Finset.sum_le_card_nsmul _ _ (C / R ^ 2) fun k _ => ?_).trans (by simp))
    refine (Weight.pow_eval (netLaw _) (f := {B | 3 * R < size B}.indicator fun _ => 1) k).trans_le (((Weight.prob_ofMeasure_le _).trans (vol R r)).trans' ?_)
    exact Weight.prob_mono (.ofMeasure volume) (s := {Λ | 3 * R < size (net (P i) Λ)}) fun Λ (l : 3 * R < size (net (P i) Λ)) =>
      show R ≤ altitude Λ by linarith [size_net (P i) Λ]
  rw [pow_prod_apply]
  refine (Weight.le_add_prob _ (g := fun _ => ε / 2) (c := M) {B : Fin t.n → G | ∃ k, 3 * R < size (B k)} (fun B n => ?_)
    fun _ _ => Weight.le_const _ fun _ => (le_of_abs_le (b _)).trans (by linarith)).trans (by grw [rare, tight]; simp)
  convert h (σ.law (P i)) (fun z => (scat z).trans (by grw [← small, Leg.coe_one]; field_simp; linarith)) B (by simpa using n) using 3 with z
  rw [t.rk_map_block (by simp [Rules.member, Y.rk_val]) (by simp [Rules.member, Y.rk_val]), rank, sub_sub_sub_cancel_left, abs_sub_comm]
  unfold block blockOf entry; dsimp only; congrm |rk (Lin.Sub.sigma (fun a => ?_) ⊓ _) - _|; cases (t.x a).1 <;> rfl

variable {Y : Coordinate W} (R : S.Realises Y)
include R

theorem generic_le_rank (h : ∀ a, (t.x a).1.isRight) : t.generic S ≤ t.rank Y.toRules := by
  refine (Weight.le_of_forall_pos _ (g := fun _ => t.rank Y.toRules) fun ε e => ?_).trans (by simp)
  have real : Tendsto (fun r : ℝ => (Leg.exp (r, 0), (1 : Leg))) atTop farLegs := tendsto_comap_iff.2 (Real.tendsto_exp_atTop.atTop_div_const (Leg.pos 1))
  replace real := real.mono_right (z := genericLegs) le_sup_left
  obtain ⟨ξ, o, le⟩ := Y.hasGeneric.generic_le t.α t.n ε e
  filter_upwards [Weight.ae_pow (ultrafilterLimitMean (hyperfilter ℕ)) (n := t.n) (ae_ultrafilterLimitMean.le.trans Nat.hyperfilter_le_atTop (eventually_all.2 fun a => R.ex_generic (t.x a).2 ξ o))] with k ex
  have lim := (R.fixed t.p (fun a => (⟨(t.x a).1.elim id (S.generic ∘ k), 0⟩, (t.x a).2)) (.ker t.mat) (Class.comap _ (Class.bot _))).comp real
  rw [t.rk_map_block (by simp) (by simp), rank, sub_add, sub_le_sub_iff_left, sub_le_iff_le_add]
  refine (ge_of_tendsto (lim.add_const ε) ?_).trans_eq (by unfold block blockOf; dsimp only; congr! 6 with a; cases (t.x a).1 <;> rfl)
  filter_upwards [real.eventually (eventually_all.2 fun i => eventually_all.2 (ex i))] with r ex
  refine (le t.p t.entry (.ker t.mat) ⟨fun i => S.generic (k i) * dil (1 / .exp (r, 0)), .exp (r, 0), 1⟩ (Class.comap _ (Class.bot _)) fun a => ?_).trans_eq ?_
  · obtain ⟨i, e⟩ := Sum.isRight_iff.1 (h a)
    simpa only [Rules.surplus, Entry.letter, Rows.problem, e, Sum.map_inr, Sum.getLeft?_inr, Y.hasGeneric.least_moving, sub_zero] using! ex i a
  unfold blockOf Rules.entry Rows.problem; dsimp only; congrm rk (Lin.Sub.sigma (fun a => ?_) ⊓ ?_) + _
  · cases (t.x a).1 <;> rfl
  · simp

theorem rank_eq_of_one (h : t.n = 1) : t.rank Y.toRules = t.generic S := by
  obtain ⟨_, p, x, f⟩ := t
  subst h
  let y := entry ⟨1, p, x, f⟩
  have one : Tendsto (fun c : Rows (Fin 1) => (⟨c.B 0, c.s, c.w, 0⟩ : Problem)) (genericRows fun _ => 1) (genericLimit 1) := fun A h =>
    eventually_genericRows.2 ((eventually_bind.1 h).mono fun _ h => by simpa only [successive, eventually_bind, eventually_pure] using! h)
  have a := tendsto_nhds_unique (Y.hasGeneric.tendsto_generic (fun _ => 1) p y (K := .ker f) (Class.comap _ (Class.bot _)))
    (((R.moving 1 p (fun a => Entry.letter (y a)) (.ker f) (Class.comap _ (Class.bot _))).comp one).congr fun c => by
      dsimp only [Function.comp, blockOf]; congrm rk (Lin.Sub.sigma (fun a => ?_) ⊓ ?_)
      · dsimp only [y, entry]; rcases x a with ⟨_ | i, m⟩; rfl; rw [Fin.eq_zero i]; rfl
      · simp)
  have b := S.tendsto.tendsto_rk (.map (.sigma fun a => .copy (Y := fun k => Sum.elim S.value (fun _ : Fin 1 => S.value (S.generic k)) (x a).1 (x a).2)
    (X := S.letter (Entry.letter (y a))) (by dsimp only [y, entry]; rcases x a with ⟨g | _, m⟩; exacts [.const (S.const_value g m), .gen m]) (p a)) f)
  refine .trans ?_ ((ultrafilterLimitMean_eq (b.mono_left Nat.hyperfilter_le_atTop)).symm.trans (by simp [generic, Weight.pow_succ_apply, Fin.eq_zero]))
  have e : ∀ x, rk (S.letter x) = 1 / 2 := by rintro ⟨_ | _, _⟩ <;> simp [Members.letter]
  rw [rank, a, sub_eq_iff_eq_add']; refine .trans ?_ (rk_exact ..).symm
  classical rw [@rk_sigma _ _ _ (.ofFinite _)]; simp [e, div_eq_mul_inv, ← Nat.card_eq_fintype_card]

theorem exists_sample : ∃ (K : Lin) (_ : Tensor K) (f : SitedFieldEmbedding S.const.lin K) (Q : Sample S f) (w : Weight Q.P), w.IsMean ∧ Q.IsContinuous w ∧
    ∀ t : Test, (w.pow t.n fun z => rk ((Q.block t z).map t.mat)) = t.rank Y.toRules := by
  obtain ⟨σ⟩ := nonempty_smallNumbers W
  obtain ⟨𝒰, big⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have real : ∀ᶠ i : ℕ in 𝒰, (i : ℝ) = Leg.real i := ((eventually_gt_atTop 0).filter_mono big).mono fun i p => (Leg.coe_real (mod_cast p)).symm
  have far := ((tendsto_natCast_atTop_atTop (R := ℝ)).mono_left big).congr' real
  have legs : Tendsto (fun i : ℕ => (Leg.real i, (1 : Leg))) 𝒰 farLegs := tendsto_comap_iff.2 (far.atTop_div_const (Leg.pos 1))
  replace legs := legs.mono_right (z := genericLegs) le_sup_left
  obtain ⟨f, val⟩ : ∃ f : SitedFieldEmbedding S.const.lin (FieldUltrapower 𝒰 L), ∀ g m, f (S.const.toLin (S.value g m)) = ulim 𝒰 fun i : ℕ => Y.member (.ofPoint g (.real i) 1) m :=
    ⟨(R.atLegs (𝒰 := 𝒰) (l := fun i => (.real i, 1)) legs).toSitedFieldEmbedding, fun g m =>
      (congrArg (fun X => R.atLegs legs X) (show S.const.incl (S.const.toLin (S.value g m)) = S.value g m by simp [S.const_value g m])).trans (R.atLegs_value ..)⟩
  refine ⟨FieldUltrapower 𝒰 L, inferInstance, f, ⟨ℕ → G × Qbar, fun z m => ulim 𝒰 fun i : ℕ => Y.member ⟨(z i).1, .real i, 1, (z i).2⟩ m,
    fun _ _ => R.sites_eq ▸ on_ultralimit (.of_forall fun _ => Y.on _), fun _ _ => rk_ultralimit_eq (by simp [Rules.member, Y.rk_val])⟩,
    .ulim 𝒰 σ.points, inferInstance, fun m ε e => ?_, fun t => ?_⟩
  · refine (eventually_near_member m (div_pos (pow_pos e 2) Y.C_pos)).mono fun u n => .of_forall fun z => ?_
    dsimp only
    refine le_of_tendsto (tendsto_dist_ultralimit 𝒰 _ _) (.of_forall fun i => le_of_sq_le_sq ?_ e.le)
    exact (Y.dist_near (n ⟨(z i).1, .real i, 1, (z i).2⟩).symm).trans_eq (mul_div_cancel₀ _ Y.C_pos.ne')
  simp only [Sample.block, val]
  have lim := ((Weight.isLimit_ultralimit 𝒰 σ.points).pow t.n).tendsto (f := fun i z => rk ((t.atLeg Y.toRules (.real i) z).map t.mat))
    (fun z => t.tendsto_block 𝒰 (fun i g => Y.member (.ofPoint g (.real i) 1)) fun i k => Y.member ⟨(z i k).1, .real i, 1, (z i k).2⟩) (.rk _)
  refine tendsto_nhds_unique lim (tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) (t.tendsto_rank σ Y (P := fun i => i) (c := 1) big far (real.mono fun _ e => by linarith)))
  refine le_of_eq_of_le ?_ (Weight.abs_le _); simp [Real.dist_eq]

theorem rank_eq : t.rank Y.toRules = t.generic S := by
  obtain ⟨K, _, f, Q, w, _, c, mean⟩ := exists_sample R
  have h := Q.generic_map_of_tests c (fun t _ o => ((mean t).trans (t.rank_eq_of_one R o)).le) fun t _ r => (t.generic_le_rank R r).trans (mean t).ge
  rw [← mean, ← Stable.limitMean_pow_testRank f, ← h.pow_eq (Stable.isJoint_testRank _ t), Weight.map_pow]; rfl

end Test
end RankTwoForms.Points
