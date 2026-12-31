import Gln.GaussianModel.SteinbergForms.Sheets.Valuations.FrobeniusContraction
import Gln.GaussianModel.MaassForms.Reduction.ValuationRanks.Main
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Main
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.TestAtPlace

noncomputable section

namespace SteinbergForms.Sheets
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms ValuedField Filter Topology
open Maass.Reduction.ValuationRanks.Valuations (Numbers Sound ScalesPos ord likely_sound eq_iff_rk)
variable {L : Lin} [World L] [Sheaves L] [Places L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow}
  {V : L.Div} {v : L.Place} {p : Nat.Primes}

theorem Valuations.exists_of_sound (N : GaussianFoundations.Integers.Cover Θ Z) {n : Numbers V} {o : 0 < ord V v} (h : Sound Θ p (n.powers o)) :
    ∃ (Ω : Lin) (_ : Tensor Ω) (_ : ValuedField Ω) (x : PartialFieldEmb N.field Ω) (k : Flat N x.toPPoint) (φ : Z), Z.pos φ = Real.log p ∧ φ ∈ k.reduce.periods ∧
      Z.HasLength k.reduce.periods (Real.log p) ∧ (∀ u ∈ k.reduce.periods, u ∈ N.act.periods v) ∧ ScalesOrdersByNorm N x φ ∧
      ∀ ⦃θ : ℝ⦄, 0 < θ → ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) X, test θ f (x X) = testAt V v θ f X := by
  obtain ⟨A, -⟩ := ValuedLimit.exists_of_places (hyperfilter ℕ) (fun _ => L) (θ := fun _ => 1) (fun _ => n) (fun _ => v) (.of_forall fun _ => ⟨o, one_pos⟩)
  have e {θ : ℝ} (z : 0 < θ) {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) X : test θ f (A.diagPoint X) = testAt V v θ f X :=
    tendsto_nhds_unique (A.tendsto_test f (fun _ => X) z) (by simp)
  have full {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X} (a : N.field X) : rk (X.map f) ≤ rk ((A.diagPoint X).map f) := by
    refine le_of_tendsto (h.tendsto_atTop N.galExt f a) ((eventually_gt_atTop 0).mono fun s z => ?_)
    grw [← Prevaluation.ofPlace_count, Prevaluation.ofPlace_count_le n o z (lt_add_one s)]
    have := (((tendsto_id (x := atTop)).const_div_atTop (s + 1)).const_sub 1).mul_const (Remote.rkAt v (ord V v * (s + 1)) f X)
    rw [sub_zero, one_mul] at this
    exact le_of_tendsto this ((eventually_gt_atTop _).mono fun θ l => (mul_rkAt_le_testAt V v f X (by positivity) l).trans
      ((e (by linarith) f X).ge.trans (test_le_rk_map _ _ (by linarith))))
  obtain ⟨x, e⟩ : ∃ x : PartialFieldEmb N.field A.K, ∀ ⦃θ : ℝ⦄, 0 < θ → ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) X, test θ f (x X) = testAt V v θ f X :=
    ⟨(A.diagPoint.toPPoint N.field).toPartialFieldEmb fun _ _ _ _ a b => by simpa [← Lin.Sub.sup_eq_map] using full (.fst + .snd) (N.field.prod a b), @e⟩
  have k : Flat N x.toPPoint := fun _ _ _ _ f X c => ge_of_tendsto (tendsto_test_zero ..) (eventually_nhdsWithin_of_forall fun θ z => by simp [e z, c])
  obtain ⟨φ, per, pos, mul, agree⟩ := h.frobenius p.2.one_lt N
  have m : φ ∈ k.reduce.periods := fun ι _ X a => eq_iff_rk.2 ⟨by simp [a, N.act.mem], by
    rw [k.reduce.rk_eq a, ← k.reduce.map_prod (N.act.mem φ a) a]
    refine ge_of_tendsto (agree a).2 (eventually_nhdsWithin_of_forall fun θ z => (rk_map_red_le_test _ (x _) (half_pos z)).trans ?_)
    grw [e (half_pos z), testAt_le_rkAt _ _ _ _ (half_pos z).le, Prevaluation.le_ofPlace_count n o (half_pos z) (half_lt_self z), Prevaluation.ofPlace_count]⟩
  have sub u (m : u ∈ k.reduce.periods) : u ∈ N.act.periods v := fun ι _ X a => eq_iff_rk.2 ⟨by simp [a], by
    have := (eq_iff_rk.1 (m ι X a)).2
    rw [k.reduce.rk_eq a, ← k.reduce.map_prod (N.act.mem u a) a] at this
    rw [Spec.rk_eq, ← Lax.map_prod]
    exact le_trans (ge_of_tendsto (tendsto_test_zero _ (x _)) (eventually_nhdsWithin_of_forall fun θ z => (rk_val_le_testAt ..).trans (e z _ _).ge)) this⟩
  refine ⟨_, _, _, x, k, φ, pos, m, k.reduce.hasLength p.2 m pos fun all => ?_, sub, fun θ z ι κ _ _ f X a => ?_, e⟩
  · obtain ⟨s, t, ne⟩ := h.moved
    obtain ⟨u, m, e⟩ := all (s - t)
    exact ne (by simpa [N.act_theta, e] using sub u m _ _ (N.le (Θ.mem t)))
  have q := prime_pos p
  have s := mul.rOn N.act.constants_le (fun _ _ _ _ a b => by rw [per _ _ a, per _ _ b]) f a
  simp only [← Prevaluation.ofPlace_count] at s
  rw [Flow.exp, pos, Real.exp_log q, e z, e (mul_pos z q), ← Prevaluation.ofPlace_test n o z, ← Prevaluation.ofPlace_test n o (mul_pos z q)]
  generalize Prevaluation.ofPlace n o = w at s
  have : ScalesPos 1 (fun t => w.count (t * θ) f X) fun t => w.count (t * (θ * p)) f (N.act φ X) := fun a b y l => by
    simpa only [one_mul, mul_comm (p : ℝ), mul_assoc] using s (mul_pos y z) (mul_lt_mul_of_pos_right l z)
  exact intervalIntegral.integral_congr_ae ((this.ae_eq ((w.monotone_count f X).comp (monotone_mul_right_of_nonneg z.le))).mono fun t h m => by
    simpa using (h (by simpa using m.1)).symm)

theorem eventually_contracts (n : ∀ p, Numbers (Θ.primes.div p)) : ∀ᶠ p : Nat.Primes in cofinite, Contracts Θ (Real.log p) := by
  filter_upwards [GaussianFoundations.Integers.exists_of_likely (likely_sound n)] with p ⟨v, o, s⟩ Z N Ω _ _ x φ h pos θ z ι κ _ _ f X a
  obtain ⟨_, _, _, x', k, u, e, m, l, -, d, -⟩ := Valuations.exists_of_sound N s
  obtain ⟨g, c, t⟩ := h.exists_translates k (pos ▸ l)
  obtain rfl := t.period_eq h m (e.trans pos.symm)
  have b := N.act.mem g⁻¹ a
  have y := div_pos z t.pos
  have := ((t.test_eq f (N.act.mem _ b) (mul_pos y (Z.exp_pos _))).symm.trans (d y f b)).trans (t.test_eq f b y)
  rw [mul_right_comm (θ / c), div_mul_cancel₀ _ t.pos.ne', Flow.exp, e, ← pos] at this
  simpa [a, N.act.mem, N.act.one_apply, mul_assoc, Flow.exp] using this

end SteinbergForms.Sheets
