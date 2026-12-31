import Gln.GaussianModel.RankTwo.Points.RandomPoints.Sequences
import Gln.GaussianModel.RankTwo.Points.RandomPoints.LiouvilleInequality.TermDefects
import Gln.GaussianModel.RankTwo.Points.RandomPoints.LiouvilleInequality.RandomNearLeg
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.LiouvilleInequality

noncomputable section
namespace RankTwoForms.Points.RandomLegLoss
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology MeasureTheory Real
open GaussianFoundations.Motives (Qbar)
open Mass (IsTerm)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {α ι κ : Type} [Fintype α] [Finite ι] [Finite κ] {n : ℕ} {θ : ℝ}
  (σ : SmallNumbers W) (Y : Rules W) (i : α → Fin n) (m : α → Member) {X : Term α ι} (f : Mat ι κ) {ω : α → ℝ}

def legSize (k : Fin 2) (m : Member) : ℝ := m.scale k * (1 + m.skew) * size m.g

theorem legSize_pos (k m) : 0 < legSize k m := mul_pos (mul_pos (m.pos k) (by linarith [m.skew_nonneg])) (size_pos _)

structure HasWeights (X : Term α ι) (f : Mat ι κ) (ω : α → ℝ) : Prop where
  term : IsTerm X
  nonneg : 0 ≤ ω
  le (A : α → L.Sub Unit) : (∀ a, Bdl (A a) ∧ On Y.sites (A a) ∧ rk (A a) = 1 / 2) →
    ht (X L A) - ht (X L A ⊓ .ker f) - ht ((X L A).map f) ≤ ∑ a, ω a * ht (A a)

theorem exists_weights (h : IsTerm X) : ∃ ω, HasWeights Y X f ω := (exists_ht_le L h).imp fun ω k => ⟨h, k.1, fun A b => by
  have x := bdl_of_isTerm h (b · |>.1)
  linarith [k.2 A (b · |>.1), ht_nonneg (Bdl.map (f := f) x), ht_nonneg (show Bdl (X L A ⊓ .ker f) by in_class)]⟩

theorem exists_mean_ht_le : ∃ C > 0, ∀ m, ∀ᶠ P : ℕ in atTop, ∀ y : LogLeg, y.1 ∈ Set.Icc 0 2 →
    (σ.points P fun z => ht (Y.member ⟨z.1, .exp y * .real P, 1, z.2⟩ m)) ≤ C * legSize 0 m * P := by
  obtain ⟨⟨C, pos, h⟩, D, net⟩ := And.intro σ.size netLaw_log_size
  have := Y.C_pos
  refine ⟨Y.C * C * exp 2 * (|D| + 3), by positivity, fun m => ?_⟩
  have a := m.pos 0; have b := m.pos 1; have s := m.skew_nonneg; have g := two_le_size m.g
  filter_upwards [h, eventually_gt_atTop 0, (tendsto_natCast_atTop_atTop.const_mul_atTop a).eventually_ge_atTop (m.scale 1)] with P h p far y ⟨lo, hi⟩
  have e : (m.leg 0 * (.exp y * .real P) : Leg) = m.scale 0 * (exp y.1 * P) := by rw [Leg.coe_mul, Leg.coe_mul, Leg.coe_real (mod_cast p)]; rfl
  calc
    _ ≤ netLaw P fun B => σ.law P fun _ => Y.C * (C * (m.scale 0 * (exp 2 * P)) * (size m.g + log (size B) + (m.skew + 2))) := by
      refine Weight.IsFinite.mono (netLaw P) fun B => Weight.IsFinite.mono_ae (σ.law P) (h.mono fun z h => (Y.ht_le (h _ _ _ ?_)).trans ?_) <;>
        simp only [e, mul_one, m.coe_leg]
      · grw [← one_le_exp lo]; simpa
      rw [show m.scale 0 * (exp y.1 * P) / m.scale 1 / P = m.scale 0 / m.scale 1 * exp y.1 by field_simp, log_mul (x := _ / _) (by positivity) (by positivity)]
      have := Problem.half_le_log_size (m.g * B)
      gcongr _ * (_ * (_ * (exp ?_ * _)) * (?_ + ?_))
      · grw [log_le_log (size_pos _) (size_mul_le ..), log_mul (size_pos _).ne' (size_pos _).ne', log_le_self (size_pos m.g).le]
      · grw [abs_add_le, log_exp, abs_of_nonneg lo, hi]; rfl
    _ ≤ Y.C * (C * (m.scale 0 * (exp 2 * P)) * ((|D| + 3) * ((1 + m.skew) * size m.g))) := by
      simp only [Weight.const, Weight.const_mul, Weight.map_add, Weight.IsMean.mass_eq, one_mul]
      gcongr _ * (_ * ?_)
      have : m.skew + size m.g ≤ (1 + m.skew) * size m.g := by nlinarith
      nlinarith [net P, le_abs_self D, abs_nonneg D]
    _ = _ := by unfold legSize; ring

def atLeg (y : LogLeg) (z : Fin n → G × Qbar) (a : α) : L.Sub Unit := Y.member ⟨(z (i a)).1, .exp y, 1, (z (i a)).2⟩ (m a)

variable [Sheaves L] [Places L]

theorem lossOf_mem (V v θ) (A : L.Sub ι) : lossOf (testAt V v) θ f A ∈ Set.Icc (0 : ℝ) (Nat.card κ) :=
  ⟨by simp [lossOf], (sub_le_self _ (testAt_nonneg ..)).trans (rk_le_card _)⟩

theorem dyadicMean_loss_le (P : ℕ) (p : 0 < θ) {A : L.Sub ι} (b : Bdl A) :
    (dyadicMean W P fun p v => lossOf (testAt (power W p 1) v) θ f A) ≤ (ht A - ht (A ⊓ .ker f) - ht (A.map f)) / θ / P := by
  refine div_le_div_of_nonneg_right ((le_div_iff₀ p).2 ?_) P.cast_nonneg
  grw [← sum_integral_lossAt_le f (S := dyadic P) (fun p _ => placeLaw_power W p one_pos) (fun _ _ _ _ => power_inf zero_le_one zero_le_one) b, Finset.sum_mul]
  refine Finset.sum_le_sum fun q _ => ?_
  rw [divisorDegree_power, one_mul, mul_assoc, mul_comm _ θ]
  exact mul_le_mul_of_nonneg_left ((placeLaw_power W q one_pos).mul_integral_loss_le f b θ) (by positivity)

def smallLoss (X : Term α ι) (f : Mat ι κ) (θ : ℝ) (P : ℕ) (p : RayPrime) (v : L.Place) (y : LogLeg) : ℝ :=
  (σ.points P).pow n fun z => lossOf (testAt (power W p 1) v) θ f (X L (atLeg Y i m y z))

omit [Fintype α] in
theorem gentle_smallLoss (h : IsTerm X) (θ) : Gentle (smallLoss σ Y i m X f θ) where
  mem := ⟨_, fun _ _ _ _ => Weight.mem_Icc _ fun _ => lossOf_mem ..⟩
  measurable _ _ _ := Weight.IsFinite.measurable _ fun _ => by unfold lossOf; fun_prop
  holder := by
    obtain ⟨c, h⟩ := exists_dist_le L h
    refine ⟨c * √Y.C, fun P p v x y => Weight.abs_sub_le_const _ fun z => ?_⟩
    rw [mul_assoc, ← sqrt_mul Y.C_pos.le]
    refine le_trans ?_ (h (atLeg Y i m x z) (atLeg Y i m y z) _ fun a => le_sqrt_of_sq_le (Y.dist_near ?_))
    · exact (LipschitzWith.of_le_add (loss_testAt_le_add f (power W p 1) v θ)).dist_le_mul _ _ |>.trans_eq (one_mul _)
    exact .of_legs (by simp [dist_eq_norm']) (by simp)

theorem exists_smallLoss_le : ∃ C > 0, ∀ {ν : Weight (Far W)}, IsFarLaw ν → ∀ {α ι κ : Type} [Fintype α] [Finite ι] [Finite κ] {n} (i : α → Fin n) (m)
    {X} {f : Mat ι κ} {ω θ}, HasWeights Y X f ω → 0 < θ →
    (nearLog fun x => ν (along (smallLoss σ Y i m X f θ) x)) ≤ C / θ * ∑ a, ω a * legSize 0 (m a) := by
  obtain ⟨C, pos, k⟩ := exists_mean_ht_le σ Y
  refine ⟨(6 * classDeg * logHaar.real farBox + 1) * C, by positivity, fun l α _ _ _ _ _ n i m X f ω θ h p => ?_⟩
  have : 0 ≤ ∑ a, ω a * legSize 0 (m a) := Finset.sum_nonneg fun a _ => mul_nonneg (h.nonneg a) (legSize_pos ..).le
  rw [mul_div_assoc, mul_assoc (_ + _)]
  refine ((gentle_smallLoss σ Y i m f h.term θ).mean_le l ?_).trans (mul_le_mul_of_nonneg_right (lt_add_one _).le (by positivity))
  filter_upwards [eventually_all.2 fun a => k (m a), eventually_gt_atTop 0] with P k q y o
  calc
    _ = (σ.points P).pow n fun z => dyadicMean W P fun p v => lossOf (testAt (power W p 1) v) θ f (X L (atLeg Y i m (y + (Leg.real P).log) z)) := by
      simp only [dyadicMean, Weight.div_const, Weight.map_sum, Weight.const_mul]
      congr! 3
      exact Weight.IsFinite.integral _ fun _ => (integrable_const _).sub (integrable_testAt ..)
    _ ≤ (σ.points P).pow n fun z => (∑ a, ω a * ht (atLeg Y i m (y + (Leg.real P).log) z a)) / θ / P := Weight.IsFinite.mono _ fun z => by
      grw [dyadicMean_loss_le f P p (bdl_of_isTerm h.term (A := atLeg Y i m _ z) fun _ => Y.bdl _), h.le (atLeg Y i m _ z) fun _ => ⟨Y.bdl _, Y.on _, Y.rk_val _⟩]
    _ ≤ (∑ a, ω a * (C * legSize 0 (m a) * P)) / θ / P := by
      simp only [Weight.div_const, Weight.map_sum, Weight.const_mul]
      gcongr with a
      exacts [h.nonneg a, ((σ.points P).pow_eval _ (i a)).trans_le (k a y o.1)]
    _ = _ := by simp only [Finset.sum_div, Finset.mul_sum]; congr! 1; field_simp

theorem exists_small_le : ∃ C > 0, ∀ {ν : Weight (Far W)}, IsFarLaw ν → ∀ {α ι κ : Type} [Fintype α] [Finite ι] [Finite κ] {n} (i : α → Fin n) (m : α → Member)
    {X} {f : Mat ι κ} {ω θ}, HasWeights Y X f ω → 0 < θ →
    (nearLog fun x => ν fun F => (F.small σ fun j => dyadicBase (F.p j)).pow n fun z =>
      lossMod θ f (X F.K fun a => F.value Y (z (i a)) (m a * .ofLegs (.exp x) 1))) ≤ C / θ * ∑ a, ω a * legSize 0 (m a) := by
  obtain ⟨C, pos, k⟩ := exists_smallLoss_le σ Y
  refine ⟨C, pos, fun {ν} l α _ κ _ _ _ n i m X f ω θ h p => ?_⟩
  have := l.isMean
  obtain ⟨_, _, _, _, g, T, t, le⟩ := exists_lossMod_le (L := L) (κ := κ) h.term
  obtain ⟨ω', h'⟩ := exists_weights Y g t
  have lim := (((tendsto_const_nhds (x := C)).div_atTop tendsto_id).mul_const (∑ a, ω' a * legSize 0 (m a))).const_add (C / θ * ∑ a, ω a * legSize 0 (m a))
  rw [zero_mul, add_zero] at lim
  refine ge_of_tendsto lim ((eventually_gt_atTop 0).mono fun θ' q => le_trans ?_ (add_le_add (k l i m h p) (k l i m h' q)))
  have b {S : Type _} (x : S → LogLeg) (F : S → Far W) := ((gentle_smallLoss σ Y i m f h.term θ).bdd x F).add ((gentle_smallLoss σ Y i m g t θ').bdd x F)
  simp only [← Weight.map_add]
  refine (nearLog.prod ν).mono (f := fun o => (o.2.small σ fun j => dyadicBase (o.2.p j)).pow n fun z =>
    lossMod θ f (X o.2.K fun a => o.2.value Y (z (i a)) (m a * .ofLegs (.exp o.1) 1))) (fun (x, F) => ?_) (.of_mem fun _ => Weight.mem_Icc _ fun _ => lossMod_mem ..) (b Prod.fst Prod.snd)
  have b {ι κ : Type} [Finite ι] [Finite κ] (X : Term α ι) (f : Mat ι κ) (θ) : Bdd fun z : F.I → Fin n → G × Qbar =>
      ultrafilterLimitMean F.𝒰 fun j => lossOf (testAt (power W (F.p j) 1) (F.v j)) θ f (X L (atLeg Y i m (x + (F.p j).leg.log) (z j))) :=
    .of_mem fun _ => Weight.mem_Icc _ fun _ => lossOf_mem ..
  have e {ι κ : Type} [Finite ι] [Finite κ] (X : Term α ι) (f : Mat ι κ) (θ) : along (smallLoss σ Y i m X f θ) x F = _ :=
    ultrafilterLimitMean_eq (((Weight.isLimit_ultralimit F.𝒰 fun j => σ.points (dyadicBase (F.p j))).pow n).tendsto (fun _ => tendsto_ultrafilterLimitMean _ _ (.of_mem fun _ => lossOf_mem ..)) (b X f θ))
  dsimp only
  rw [e, e, ← Weight.map_add, Weight.map_pow, Weight.map_apply, Weight.map_apply]
  refine Weight.mono _ (fun z => ?_) (.of_mem fun _ => lossMod_mem ..) (((b X f θ).add (b T g θ')).comp _)
  have (a : α) : HasLim fun j => atLeg Y i m (x + (F.p j).leg.log) (z · j) a := .of_on Y.countable fun _ => Y.on _
  convert le F.limit (fun j => atLeg Y i m (x + (F.p j).leg.log) (z · j)) f p q with a
  simp only [Far.value_fromLine, Far.member]
  simp [atLeg, Rules.member, Member.problem, Leg.exp_add, mul_assoc]

end RankTwoForms.Points.RandomLegLoss
