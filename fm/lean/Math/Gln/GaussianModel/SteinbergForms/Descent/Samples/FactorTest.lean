import Gln.GaussianModel.SteinbergForms.Descent.Samples.WeightFaces

noncomputable section

namespace SteinbergForms.Descent.Sample
open SteinbergRankThree.Picard.Slices Angles Angle Angle.Form Filter Topology Real Finset MeasureTheory

variable {I : Type} [DecidableEq I] {C : Type 1} [Triangles C] {ν : Type*} {F G U u W : Form I} {J S : Finset I} {e e' : Finset I → ℝ}

theorem sum_powerset_union {M : Type} [AddCommMonoid M] {A B : Finset I} (d : Disjoint A B) (f : Finset I → M) :
    ∑ S ∈ (A ∪ B).powerset, f S = ∑ S ∈ A.powerset, ∑ T ∈ B.powerset, f (S ∪ T) := by
  induction A using Finset.induction generalizing f with
  | empty => simp
  | insert k A n ih =>
    rw [disjoint_insert_left] at d
    simp only [insert_union, sum_powerset_insert n, sum_powerset_insert (notMem_union.2 ⟨n, d.1⟩), ih d.2]

def eulerCentralCharge (F : Form I) (e : Finset I → ℝ) : ℂ := ∑ S ∈ F.coins.powerset, (F.log S).exp * e S

theorem evaluation_add_eq_mul (d : Disjoint F.coins G.coins) {f : Finset I → ℝ} (m : ∀ S ⊆ F.coins, ∀ T ⊆ G.coins, f (S ∪ T) = e S * e' T) :
    eulerCentralCharge (F + G) f = eulerCentralCharge F e * eulerCentralCharge G e' := by
  rw [eulerCentralCharge, eulerCentralCharge, eulerCentralCharge, add_coins, sum_powerset_union d, sum_mul_sum]
  refine sum_congr rfl fun S s => sum_congr rfl fun T t => ?_
  rw [disjoint_left] at d; rw [mem_powerset] at s t
  rw [m S s T t, add_log, F.congr (T := S) (by grind), G.congr (S := S ∪ T) (T := T) (by grind), Complex.exp_add]; push_cast; ring

theorem evaluation_stretch {z : ℂ} (p : 0 < z.im) : eulerCentralCharge (F.stretch z) e = (eulerCentralCharge F e).re + z * (eulerCentralCharge F e).im := by
  simp only [eulerCentralCharge, stretch_coins, Complex.re_sum, Complex.im_sum, Complex.ofReal_sum, mul_sum, ← sum_add_distrib]; congr! 1 with S
  have : (F.log S).exp * Complex.exp (-(F.log S).im * Complex.I) = exp (F.log S).re := by
    rw [← Complex.exp_add, Complex.ofReal_exp]; congr 1; apply Complex.ext <;> simp
  rw [stretch_log, ← Stretch.ratio, Complex.exp_add, Complex.exp_log (Stretch.ratio_ne _ p), Stretch.ratio, mul_left_comm, this]
  simp [Complex.exp_re, Complex.exp_im]; ring

variable [Fintype I] (K : Conditions I C)

theorem tendsto_integral {l : Filter ν} [l.NeBot] [l.IsCountablyGenerated] {v : ν → Weight I} {w} (s : ∀ᶠ x in l, (v x).IsStable) (t : Tendsto v l (𝓝 w)) (A E) :
    Tendsto (fun x => ∫ θ in A, (K.σ (v x)).h θ E) l (𝓝 (∫ θ in A, (K.σ w).h θ E)) := by
  obtain ⟨a, ha⟩ := eventually_atBot.1 (eventually_all.2 fun S => (K.σ (.single S)).h_atBot E)
  obtain ⟨b, hb⟩ := eventually_atTop.1 (eventually_all.2 fun S => (K.σ (.single S)).h_atTop E)
  obtain ⟨R, lt⟩ := exists_gt ‖w‖
  obtain ⟨M, m⟩ := exists_gt ((K.σ w).mass E)
  refine tendsto_integral_filter_of_dominated_convergence ((Set.Icc (a - R) (b + R)).indicator fun _ => M)
    (.of_forall fun _ => (continuous_h ..).aestronglyMeasurable) ?_ (((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc).integrableOn)
    (.of_forall fun θ => (tendsto_χ K s t _ E).add (tendsto_χ K s t _ E))
  filter_upwards [s, t.norm.eventually_lt_const lt, (tendsto_mass K s t E).eventually_le_const m] with x s lt m
  refine .of_forall fun θ => ?_
  rw [norm_of_nonneg (h_nonneg ..), Set.indicator]; split
  · exact (h_le_mass ..).trans m
  refine (h_le_sum K s θ E).trans_eq (sum_eq_zero fun S _ => ?_)
  have : |(v x S).2| ≤ R := (norm_snd_le _).trans ((norm_le_pi_norm (v x) S).trans lt.le)
  obtain o | o : θ - (v x S).2 ≤ a ∨ b ≤ θ - (v x S).2 := by grind
  exacts [mul_eq_zero_of_right _ (ha _ o S), mul_eq_zero_of_right _ (hb _ o S)]

theorem tendsto_integral_real {u v : Weight I} (s : u.IsStable) (s' : v.IsStable) (J) : (u.real.mul v J).IsStable ∧ ∀ A E,
    Tendsto (fun t : ℝ => ∫ θ in A, (K.σ ((u.stretch (t * Complex.I)).mul v J)).h θ E) (𝓝[>] 0) (𝓝 (∫ θ in A, (K.σ (u.real.mul v J)).h θ E)) := by
  let w : Weight I := fun S => ((u S).1 * |cos (u S).2|, if cos (u S).2 = 0 then (u S).2 else π * round ((u S).2 / π))
  have st : ∀ᶠ t : ℝ in 𝓝[>] 0, ((u.stretch (t * Complex.I)).mul v J).IsStable := eventually_nhdsWithin_of_forall fun t p => (s.stretch (by simpa using p)).mul J s'
  have T : Tendsto (fun t : ℝ => (u.stretch (t * Complex.I)).mul v J) (𝓝[>] 0) (𝓝 (w.mul v J)) := tendsto_pi_nhds.2 fun S =>
    .prodMk_nhds (.mul_const _ (.const_mul _ ((Continuous.tendsto' (by fun_prop) _ _ (by simp [Complex.norm_exp, -Complex.ofReal_cos])).mono_left
      nhdsWithin_le_nhds))) ((Stretch.tendsto_angle _).add_const _)
  have e : Same (w.mul v J) (u.real.mul v J) := fun S => by simp +contextual [w, Weight.mul, Weight.real]
  rw [← e.σ_eq K (stable_limit st T)]
  exact ⟨e.stable (stable_limit st T), tendsto_integral K st T⟩

theorem exists_tails_real (hu : u.IsBlockProduct) (hW : W.IsBlockProduct) (l : u.coins ⊆ J) (s : S ⊆ J) (d : Disjoint J W.coins) {σ : Angles C} (c : σ.HasCuts)
    (m : Moves σ (K.at (u + W) S) (-1) 1) : ∃ M > 0, ∀ E,
      (K.σ ((u.on S).real.mul W.weight J)).above 3 E ≤ M * σ.above 0 E ∧ (K.σ ((u.on S).real.mul W.weight J)).below (-3) E ≤ M * σ.below 0 E := by
  obtain ⟨M, _, le⟩ := m.mass_le
  obtain ⟨k, _, uni⟩ := exists_uniform.{1} (s := 3 - (1 + π / 2)) (by linarith [pi_lt_four])
  obtain ⟨_, _, P⟩ := pencil_stretch K hu hW (d.mono_left l) S
  refine ⟨k * M, by positivity, fun E => ?_⟩
  have key : ∀ᶠ t : ℝ in 𝓝[>] 0, (K.σ (((u.on S).stretch (t * Complex.I)).mul W.weight J)).above 3 E ≤ k * M * σ.above 0 E ∧
      (K.σ (((u.on S).stretch (t * Complex.I)).mul W.weight J)).below (-3) E ≤ k * M * σ.below 0 E := by
    filter_upwards [Ioc_mem_nhdsGT one_pos] with t ⟨p, q⟩
    have i : 0 < (t * Complex.I).im := by simpa
    obtain ⟨β, b, T⟩ := exists_turns (z := Complex.I) (c := π / 2 * Complex.I) (by simp) i (by simp [pi_pos.le, pi_div_two_pos.le])
      (by rw [← sub_one_mul]; simp; norm_cast; rw [norm_eq_abs, abs_lt]; constructor <;> linarith)
    have x := P.moves T
    rw [← on_stretch _ i, on_mul (by exact l) s d]; rw [stretch_I] at x
    simpa using! uni (η := 1 + π / 2) (M := M) c ((m.trans x).mono (by simp; linarith [b.2]) (by simp)) (by positivity)
      (fun E => (P.mass_mono p q E).trans (by simpa using le E)) 0 E
  have T := (tendsto_integral_real K (stable_on hu.stable S) hW.stable J).2
  exact ⟨le_of_tendsto (T _ E) (key.mono fun _ => And.left), le_of_tendsto (T _ E) (key.mono fun _ => And.right)⟩

structure Pure (F : Form I) (e : Finset I → ℝ) (l : Filter ν) (c : ν → ℝ) (E : ν → C) : Prop where
  pos (x) : 0 < c x
  charge : ∀ S ⊆ F.coins, Tendsto (fun x => (K.σ (.single S)).Z (E x) / c x) l (𝓝 (e S))
  narrow : Nil l c fun x => dev (K.at F ∅) 0 (E x)

namespace Pure
variable {K} {l : Filter ν} {c : ν → ℝ} {E : ν → C}

theorem tendsto (H : Pure K F e l c E) (s : G.weight.IsStable) (u : G.coins ⊆ F.coins) : Tendsto (fun x => (K.at G ∅).Z (E x) / c x) l (𝓝 (eulerCentralCharge G e)) := by
  refine (tendsto_finsetSum _ fun S m => (H.charge S ((mem_powerset.1 m).trans u)).const_mul (G.log S).exp).congr fun x => ?_
  rw [at_Z K s, sum_div, ← Fintype.sum_ite_mem]; congr! 1 with S
  by_cases m : S ⊆ G.coins <;> simp [m, mul_div_assoc]

theorem bdd (H : Pure K F e l c E) (s : F.weight.IsStable) : Bdd l c fun x => (K.at F ∅).mass (E x) := by
  obtain ⟨M, p, u⟩ := exists_norm_sub_le (K.at F ∅) one_half_pos
  refine (((((nil_iff H.pos).2 (H.tendsto s le_rfl)).add (H.narrow.mul p)).bdd.add (Bdd.self.mul (norm_nonneg (eulerCentralCharge F e)))).mul zero_le_two).mono fun x => ?_
  have a := u 0 (E x)
  have b := norm_sub_norm_le ((K.at F ∅).Z (E x)) (eulerCentralCharge F e * c x)
  grw [norm_sub_rev, ← norm_sub_norm_le] at a
  simp [abs_of_nonneg (mass_nonneg ..), abs_of_pos (H.pos x)] at a b ⊢; linarith

theorem corner (H : Pure K (U + W) e l c E) (hU : U.IsBlockProduct) (hW : W.IsBlockProduct) (d : Disjoint U.coins W.coins) {a b : Finset I → ℝ}
    (m : ∀ S ⊆ U.coins, ∀ T ⊆ W.coins, e (S ∪ T) = a S * b T) (z : (eulerCentralCharge W b).im = 0) (s : S ⊆ U.coins) (n : ℤ) :
    Nil l c fun x => (K.at W S).h (n * π) (E x) := by
  have two : 0 < ((2 : ℝ) * Complex.I).im := by simp
  have st := (hU.add hW d).stable
  have B := H.bdd st
  have err : Nil l c fun x => ‖(K.at (U + W.stretch ((2 : ℝ) * Complex.I)) ∅).Z (E x) - (K.at (U + W) ∅).Z (E x)‖ := by
    have := (H.tendsto (G := U + W.stretch _) (stable_add hU.stable ((hW.good K).stretch two).stable d) le_rfl).sub (H.tendsto st le_rfl)
    rw [evaluation_add_eq_mul (G := W.stretch _) d m, evaluation_add_eq_mul d m, evaluation_stretch two, z, show eulerCentralCharge W b = (eulerCentralCharge W b).re from Complex.ext rfl z] at this
    simp only [← sub_div] at this; simpa using (nil_iff H.pos).2 this
  have gap : Nil l c fun x => (K.at (U + W) ∅).mass (E x) - ((K.at (U + W) ∅).Z (E x)).re := B.nil fun ε p => by
    obtain ⟨M, q, u⟩ := exists_norm_sub_le (K.at (U + W) ∅) p
    exact ⟨_, H.narrow.mul q, fun x => by grw [← u, norm_sub_rev, ← Complex.re_le_norm]; simp [seen]⟩
  obtain ⟨M, pM, le⟩ := hU.mass_le.{1}
  obtain ⟨α, β, P⟩ := pencil_stretch K hW hU d.symm ∅
  simp only [add_comm _ U] at P le
  refine B.nil fun ε p => ?_
  obtain ⟨t, o, big⟩ := ((eventually_ge_atTop 1).and (eventually_ge_atTop (M / ε))).exists
  have pt : 0 < t := by positivity
  refine ⟨_, ((gap.add err).mul (M := M * t) (by positivity)).add (err.mul (M := M / t) (by positivity)), fun x => ?_⟩
  have x₁ := le C K W (t * Complex.I) hW (by simpa) d.symm S (E x)
  rw [at_congr K (F := U + _) (S := S) (T := ∅) (by simp; grind)] at x₁
  have x₂ := (K.at (W.stretch (t * Complex.I)) S).h_le_mass (n * π) (E x)
  nth_rw 1 [Conditions.at, on_stretch _ (by simpa), h_stretch K (stable_on hW.stable S) pt, ← Conditions.at] at x₂
  have x₃ := P.mass_sub_le norm_one o (E x)
  have x₄ := P.Z_eq (z := Complex.I) (by simp) (E x)
  simp only [stretch_I, one_mul] at x₃ x₄
  have x₅ := (Complex.re_le_norm _).trans ((K.at (U + W) ∅).norm_Z_le_mass (E x))
  have x₆ := abs_le.1 (Complex.abs_re_le_norm ((K.at (U + W) ∅).Z (E x) - α (E x)))
  rw [show (K.at (U + W.stretch ((2 : ℝ) * Complex.I)) ∅).Z (E x) - (K.at (U + W) ∅).Z (E x) = (K.at (U + W) ∅).Z (E x) - α (E x) by
    rw [P.Z_eq two, x₄]; push_cast; ring]
  rw [Complex.sub_re] at x₆; rw [div_le_iff₀ p] at big
  have := (K.at (U + W) ∅).mass_nonneg (E x)
  refine le_of_mul_le_mul_left ?_ pt
  simp only [mul_add t, ← mul_assoc, mul_div_cancel₀ _ pt.ne']
  linear_combination x₁ + x₂ + M * x₃ + M * x₅ + M * x₆.1 + M * t ^ 2 * x₆.2 + (K.at (U + W) ∅).mass (E x) * big

theorem real (H : Pure K (U + W) e l c E) (hU : U.IsBlockProduct) (hW : W.IsBlockProduct) (d : Disjoint U.coins W.coins) {a b : Finset I → ℝ}
    (m : ∀ S ⊆ U.coins, ∀ T ⊆ W.coins, e (S ∪ T) = a S * b T) (z : (eulerCentralCharge W b).im = 0) (hu : u.IsBlockProduct) (sub : u.coins ⊆ U.coins) (s : S ⊆ U.coins)
    (mv : Moves (K.at (U + W) ∅) (K.at (u + W) S) (-1) 1) : Nil l c fun x => dev (K.σ ((u.on S).real.mul W.weight U.coins)) 0 (E x) := by
  have st := (tendsto_integral_real K (stable_on hu.stable S) hW.stable U.coins).1
  have key (n : ℤ) : Nil l c fun x => (K.σ ((u.on S).real.mul W.weight U.coins)).h (n * π) (E x) := by
    refine Nil.mono ?_ fun x => (h_le_h (le_pins K st U.coins) _ _).trans_eq (sum_h ..)
    refine .sum fun T t => ?_
    rw [mem_powerset] at t
    have p : 0 ≤ ((u.on S).real T).1 := mul_nonneg (stable_nonneg (stable_on hu.stable S) _) (abs_nonneg _)
    have e : Same ((W.on T).turn ((u.on S).real T).1 ((u.on S).real T).2) (pin ((u.on S).real.mul W.weight U.coins) U.coins T) := fun R => by
      rw [← zero_add W, ← on_mul (F := 0) (by simp) t d, zero_add, on_zero]
      simp only [pin, show (∀ k ∈ U.coins, k ∈ R ↔ k ∈ T) ↔ R ∩ U.coins = T by simp only [Finset.ext_iff]; grind]
      by_cases e : R ∩ U.coins = T <;> simp [Weight.turn, Weight.mul, Weight.single, e, add_comm]
    rw [← e.σ_eq K ((stable_on hW.stable T).turn _ p)]
    refine ((H.corner hU hW d m z t (n - round ((u.on S T).2 / π))).mul p).mono fun x => le_of_eq ?_
    simp only [Angles.h, K.χ_turn _ _ _ (stable_on hW.stable T) p, Conditions.at]; simp only [Weight.real]; push_cast; ring_nf
  obtain ⟨M, pM, le⟩ := exists_tails_real K hu hW sub s d ((hU.add hW d).cuts K ∅) mv
  obtain ⟨N, pN, cross⟩ := exists_cross zero_le_three pi_gt_three
  refine (((H.narrow.mul pM.le).add ((key 0).add (key (-1)))).mul pN.le).mono fun x => ?_
  have := cross (K.σ ((u.on S).real.mul W.weight U.coins)) 0 (E x)
  simp [dev] at this ⊢
  linear_combination this.1 + this.2 + N * (le (E x)).1 + N * (le (E x)).2

end Pure
end SteinbergForms.Descent.Sample
