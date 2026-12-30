import Gln.GaussianModel.RankTwo.Heights.Main
import Gln.GaussianModel.RankTwo.SignComparison.FarClasses.LimitRelations

noncomputable section
namespace RankTwoForms.Heights.Complete
open GaussianFoundations hiding red
open GaussianFoundations.Galois Maass Planes ValuedField Component Points Descent Thick Congruence Same.Side Filter Topology MeasureTheory Set Real

theorem NearLimit.values_leg {Ω K : Lin} [Tensor Ω] [GaussianFoundations.Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f}
    {I : Type} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {γ σ δ t u} {V : ValuedProd 𝒰 (fun _ => K) δ} {f'} (h : NearLimit (Q.turn t) γ σ V f') (g : Q.IsGeneric γ)
    {A : Ω.Sub Unit} {a : I → _} (turn : Tendsto u 𝒰 (𝓝 t))
    (v : ∀ i, letI s := Leg.exp (Real.log (σ i), u i); (Q.leg s).Values γ (fnOver S (legEmb S f s) A) (a i)) : h.valued.Values A a := by
  choose b w using fun i => (h.generic.twist (.act S (.of 1 (σ i)))).type.exists_values (fnOver_mem S _ A)
  have e (i) : (γ fun z => dist (b i z) (a i z)) = dist (S.act (nearTurn t) A) (S.act (nearTurn (u i)) A) := by
    refine (g.mean_dist ((g.values_twist _).1 ((h.generic.values_twist _).1 (w i))) ((g.values_twist _).1 (v i))).trans (((fnEmb S f).dist_eq ..).trans ?_)
    rw [← (S.act (.of 1 (σ i))).dist_eq (S.act (nearTurn t) A)]
    simp only [Symmetry.act_emb, ← of_mul_nearTurn, ← S.act.mul_apply, Member.comm_of_g (nearTurn_g _) (.of ..)]
  refine h.valued.stages.value.congr (h.values w) (squeeze_zero (fun _ => dist_nonneg) (fun _ => (redMod _).toSpec.dist_le ..) (Descent.tendsto_inMean ?_ (.dist (L := K) ..)))
  simp only [sub_zero, abs_dist, e, dist_comm (S.act (nearTurn t) A)]
  exact tendsto_iff_dist_tendsto_zero.1 ((((S.act.continuous A).comp continuous_nearTurn).tendsto t).comp (turn.comp h.valued.index))

variable {τ : Scale} {L Ω E : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Θ : Integers.Theta L} {Q : Square Θ}
  [Tensor Ω] [GaussianFoundations.Complete Ω] [Tensor E] [GaussianFoundations.Complete E] [IsRich E] {S : GenericSurface Ω} {C : Coordinate W} {R : S.Realises C}
  {j : SitedFieldEmbedding S.const.lin E} {F : Far W}

section
variable [Q.Crossings] {𝒢 : Ground Q R j} (𝒜 : 𝒢.AtPrime F) (𝓕 : Frames F.surface)

set_option maxHeartbeats 800000 in
theorem hasSharp [HasCopies L] [Imitations Q] [Q.HasMembers C] [ValuedLimits] [Counted F.surface] (w : (𝒜.withFrames 𝓕).Q.IsGeneric F.surface.w)
    (gauss : (𝒜.withFrames 𝓕).Q.IsGeneric F.surface.g) (ranks : (𝒜.withFrames 𝓕).Q.KeepsRanks F.surface.g) (bound : 𝓕.CastelnuovoBound (𝒜.withFrames 𝓕).Q)
    (boxes : 𝓕.NearBoxes (𝒜.withFrames 𝓕).Q) (choice : HasChoices 𝒜 𝓕) : HasSharp Θ R (𝒜.withFrames 𝓕) := by
  intro φ type half η small G tG
  obtain ⟨𝔟⟩ := nonempty_boxes w gauss bound boxes
  have tθ := sqrt_zero ▸ 𝔟.tendsto.sqrt
  obtain ⟨ρ, c, slow⟩ := choice _ 𝔟.bounds.spare φ type half η small G tG _ tθ
  have pv : 0 < 1 - 2 * η - ∫ Λ, φ Λ ^ 2 := by
    have := integral_mono_of_nonneg (μ := volume) (.of_forall fun Λ => sq_nonneg (φ Λ)) (integrable_const _) (.of_forall fun Λ => sq_le_sq' (abs_le.1 (half Λ)).1 (abs_le.1 (half Λ)).2)
    norm_num at this; linarith [small.2]
  obtain ⟨D, 𝒴, pos, late, h⟩ := c.exists_pads_off_sites pv ((𝔟.tendsto.eventually (ge_mem_nhds one_pos)).mono fun k l => le_sqrt_of_sq_le (by nlinarith [𝔟.θ_pos k]))
  have more (k : ℕ) : ∀ᶠ y in 𝓕.complete (c.kind k), letI τ := c.kind k; letI v := c.μ k * c.r k ^ 2; τ.Valid ∧ 0 < v ∧ v ≤ 𝓕.vol τ →
      y.2 ≤ y.1.lat ∧ y.1.share F.surface.g (fun _ => τ.k) y.2 ≤ 1 / (k + 1) * c.θ k ∧ (1 - 1 / (k + 1)) * c.θ k * v ≤ y.1.hull F.surface (τ.k + c.θ k) v y.2 :=
    eventually_imp_distrib_left.2 fun ⟨v, p, l⟩ => by
      have e : 0 < 1 / (k + 1) * c.θ k := mul_pos Nat.one_div_pos_of_nat (c.θ_mem k).1
      filter_upwards [𝓕.eventually_holds _ e, 𝓕.le_hull' v (c.θ_mem k).1.le p l (mul_pos e p)] with y ⟨x, h⟩ lo
      exact have := h.le; ⟨this, (x.gauss_le _ ..).trans h.defect, by linarith⟩
  refine ⟨c.toKinds, c.θ, _, _, c.θ_mem, c.tendsto, c.vol.mono fun _ => And.left, slow, fun ε => cost_eventually_max_mul_le_exp (c := c.cost) (by simpa only [c.r_eq] using c.cost_le),
    fun k => inter_mem (late k) (𝓕.eventually_move (𝒜.withFrames 𝓕).Q (more k)), fun y mem A => ?_⟩
  obtain ⟨g, ε, m, n, M, tε, tm, valid, stage⟩ := h y (mem · |>.1)
  let k i := indexOf (A.σ i).1
  have tk : Tendsto k A.𝒰 atTop := tendsto_indexOf.comp A.tendsto
  have ratio : Tendsto (fun i => c.r (k i) ^ 2 / exp (A.σ i).1) A.𝒰 (𝓝 1) := by simpa only [c.r_eq] using! tendsto_ratio.comp A.tendsto
  have lim (n) : HasLim fun i => perm g (c.Ψ (k i) n) :=
    (exists_lies_family fun k => sub (perm g (c.Ψ k n))).elim fun _ h => .of_on h.1 fun i => lies_sub.1 (h.2 (k i))
  obtain ⟨r₀, p₀, t₀, thin⟩ := Thick.exists_flat (B := fun i => max (c.cost (k i)) 0 * (A.σ i).1) (Ψ := fun i n => perm g (c.Ψ (k i) n))
    (.of_forall fun i => (c.θ_mem (k i)).1) ((A.tendsto.eventually_ge_atTop 0).mono fun _ => mul_nonneg (le_max_right ..)) fun m ε e η p =>
      ((tk.eventually (c.eventuallyBound m ε e)).and ((A.tendsto.const_mul_atTop p).eventually_ge_atTop 1)).mono fun i h =>
        (moduleBound_perm 𝒜 h.1 g).mono le_rfl le_rfl le_rfl ((le_max_left _ 0).trans ((le_mul_of_one_le_right (le_max_right ..) h.2).trans_eq (mul_left_comm ..)))
  obtain ⟨r, r01, above, tr, error, deep⟩ : ∃ r : A.I → ℝ, (∀ i, r i ∈ Ioc 0 1) ∧ r₀ ≤ᶠ[A.𝒰] r ∧ Tendsto r A.𝒰 (𝓝 0) ∧ Tendsto (fun i => ε (k i) / r i) A.𝒰 (𝓝 0) ∧
      Tendsto (fun i => √(𝔟.θ (k i)) / r i) A.𝒰 (𝓝 0) := by
    obtain ⟨r, p, t, h⟩ := exists_slow_pos fun r (p : 0 < r) => have p := lt_min p one_pos
      (t₀.eventually (ge_mem_nhds p)).and (tk.eventually ((tε.eventually (ge_mem_nhds (mul_pos p p))).and (tθ.eventually (ge_mem_nhds (mul_pos p p)))))
    replace p (i) := lt_min (p i) one_pos
    replace t := squeeze_zero (p · |>.le) (fun _ => min_le_left ..) t
    exact ⟨_, fun i => ⟨p i, min_le_right ..⟩, h.mono fun _ h => h.1, t,
      squeeze_zero' (.of_forall fun i => div_nonneg (valid _).1 (p i).le) (h.mono fun i h => (div_le_iff₀ (p i)).2 h.2.1) t,
      squeeze_zero' (.of_forall fun i => div_nonneg (sqrt_nonneg _) (p i).le) (h.mono fun i h => (div_le_iff₀ (p i)).2 h.2.2) t⟩
  obtain ⟨flat, cheap⟩ := thin r above tr
  have δ0 (i) := mul_pos (r01 i).1 (c.θ_mem (k i)).1
  have δθ (i) := mul_le_of_le_one_left (c.θ_mem (k i)).1.le (r01 i).2
  replace deep : Tendsto (fun i => 𝔟.θ (k i) / (r i * c.θ (k i))) A.𝒰 (𝓝 0) := squeeze_zero' (.of_forall fun i => (div_pos (𝔟.θ_pos _) (δ0 i)).le)
    ((tk.eventually c.deep).mono fun i l => by
      rw [div_mul_eq_div_div_swap, div_le_div_iff_of_pos_right (r01 i).1, div_le_iff₀ (c.θ_mem _).1]
      exact (mul_self_sqrt (𝔟.θ_pos _).le).ge.trans (mul_le_mul_of_nonneg_left l (sqrt_nonneg _))) deep
  obtain ⟨V, -⟩ := exists_valuedProd (𝒰 := A.𝒰) (K := fun _ => F.K) (.of_forall δ0)
  let e := (far (isTrivial_near 𝒜) V (.of_forall δ0)).comp A.incl
  obtain ⟨t, -, turn⟩ := (isCompact_closedBall 0 _).ultrafilter_le_nhds' (A.𝒰.map fun i => (A.σ i).2) (A.turn.choose_spec.mono fun _ => mem_closedBall_zero_iff.2)
  have near : NearLimit ((𝒜.withFrames 𝓕).Q.turn t) F.surface.g (fun i => c.r (k i) ^ 2) V (e.comp A.f) := by
    refine ⟨gauss.twist _, ranks.twist _, (tendsto_pow_atTop two_ne_zero).comp (c.tendsto_r.comp tk), fun i => ⟨δ0 i, (δθ i).trans (c.θ_mem _).2⟩, fun X => ?_⟩
    rw [lim_nearEmb _ V (fun _ => pow_pos (c.r_pos _) 2) ratio turn]
    have := far_atLegs 𝒜 V (.of_forall δ0) (.of_forall fun i => (δθ i).trans (c.θ_mem _).2) A.tendsto A.generic (S.const.incl_mem X)
    rw [← A.comm] at this
    exact this.symm.trans (congrArg (red ·) (by unfold Symmetry.const; rfl))
  obtain ⟨μ, hμ, tμ⟩ := isCompact_Icc.ultrafilter_le_nhds' (A.𝒰.map (c.μ <| k ·)) (tk.eventually (c.vol.mono fun _ h => h.2.2))
  have μ0 := pv.trans_le hμ.1
  replace error : Tendsto (fun i => ε (k i) * c.θ (k i) / (r i * c.θ (k i))) A.𝒰 (𝓝 0) := error.congr fun i => (mul_div_mul_right _ _ (c.θ_mem _).1.ne').symm
  obtain ⟨Y, l, p, degree, generates, hull, unit, tu, d, rel⟩ := c.exists_presented near gauss pos tε tm valid stage tk tμ ⟨μ0, hμ.2⟩ δθ error deep
  obtain ⟨imitation⟩ := nonempty_imitation 𝒜 V (.of_forall δ0) (.of_forall fun i => (near.depth i).2) (A := A.toCoeff) (f := e.comp A.f) A.incl ⟨e, rfl⟩ rfl
    (fun Z z => have := z.hasLim; A.low Z z.mem (by simpa only [one_mul] using z.low 1 one_pos)) Y l.top (rel · |>.1) (𝔟.countable.image g) d (rel · |>.2) flat cheap
  refine ⟨⟨⟨V.K.Res, e.comp A.f⟩, ⟨e, rfl⟩, Y, degree, p.meaning, generates, ⟨μ, μ, hull, μ0, μ0.le, by simpa only [sq, mul_self_div_self] using hμ.1⟩, imitation⟩,
    ⟨⟨⟨k, (n <| k ·), fun i => c.r (k i) ^ 2, fun i => r i * c.θ (k i), t, turn, ratio, ratio, ?_, ?_, ?_, l.top, near.valued, rfl, fun _ => rfl, fun X => (near.emb X).symm,
      fun X => (far_apply (isTrivial_near 𝒜) V (.of_forall δ0) (A.incl X)).symm, l.target, (tk.eventually stage).mono fun _ h => h.2.1.rank.le, fun t => t.2, fun t q => ?_⟩,
      fun _ => rfl, δθ, M, l, unit ▸ tu, fun t => ⟨by simp [l.top], t⟩, p.multiplies (Valued.generic_stages _),
      by simpa only [unit, inv_inv] using hull, near.values_leg gauss, fun t q => ?_, fun t q => ?_⟩⟩⟩
  · filter_upwards [deep.eventually (ge_mem_nhds one_pos), tk.eventually 𝔟.le_θ] with i a b
    exact ⟨c.r_eq _ ▸ b.trans ((div_le_one (δ0 i)).1 a), (near.depth i).2⟩
  · rw [← unit] at tu; exact tu.congr' ((tk.eventually stage).mono fun i h => by dsimp only; rw [h.2.1.rank]; ring)
  · dsimp only; rw [unit, inv_mul_le_one₀ μ0]; exact hμ.1
  · filter_upwards [tk.eventually stage, error.eventually (ge_mem_nhds q)] with i ⟨x, s, _⟩ small
    exact s.presents.elim (lower_presentation · (l.sites i) (δθ i) ((div_le_iff₀ (δ0 i)).1 small) x.rank_pos.le)
  · simp only [unit, inv_inv]
    filter_upwards [tk.eventually (c.vol.and (c.raise _ (half_pos q))), Tendsto.eventually tμ (ge_mem_nhds (lt_add_of_pos_right μ (half_pos q)))] with i ⟨⟨v, _⟩, up⟩ b
    exact (𝓕.dim_le_vol v (c.θ_mem _).1).trans (up.trans (by gcongr ?_ * _; linarith))
  · have q5 : 0 < t / 5 := by positivity
    filter_upwards [stage, c.vol, tε.eventually_le_const q5, tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const q5] with k ⟨x, s, _⟩ ⟨v, eq, big, _⟩ a b V w D deep Λ q h all
    have d0 := mul_pos (pv.trans_le big) (pow_pos (c.r_pos k) 2); have θ0 := (c.θ_mem k).1
    refine (hullAt_copy (e := t / 5) (k := (c.kind k).k) s x θ0 d0 (valid k).1 a (fun g U u l => ?_) w deep q all).trans_eq (by ring)
    obtain ⟨i, j, lo⟩ := (mem k).2.2 g U u l ⟨v, d0, eq.ge⟩
    exact ⟨i, j.trans (by gcongr), le_trans (by gcongr) lo⟩

end

variable [HasCopies L] {𝒢 : Ground Q R j} {𝒜 : 𝒢.AtPrime F}

theorem _root_.RankTwoForms.Heights.Ground.AtPrime.Ready.hasSharp (h : 𝒜.Ready) (same : ∀ p, Θ.primes.div p = W.primes.div p) :
    HasSharp Θ R (𝒜.withFrames (h.fits one_pos).frames) :=
  have := Q.hasMembers same C
  have ⟨_, s, b⟩ := h.exists_sections one_pos
  have cheap := Legs.hasPresentations (𝓛 := h.legs one_pos) (h.fits _) le_rfl one_pos s b (h.hasMultipliers _) (h.hasPoles _) (h.hasGauss _)
    (h.hasExponents _) (Legs.hasExactBlocks (h.fits _) (h.hasFrames _)) (Thick.embAt_principalPosition 𝒜)
  have f := h.fits one_pos; have w := h.typical.fits.generic; have g := h.typical.fits.gauss
  RankTwoForms.Heights.Complete.hasSharp 𝒜 _ w g h.typical.isSkew.ranks_gauss (Frames.castelnuovo f.frames_algebraic h.near h.typical.isSkew.shares_gauss f.frames_blocks f.frames_absorbsBoth)
    (Near.nearBoxes f.frames_algebraic h.near) fun _ s _ t half _ η _ slow _ deep =>
      ⟨1, exists_choice cheap t half η (fun σ _ n => (Pads.exists_at s w g σ n).imp fun _ a => ⟨a, Pads.At.pad (ℋ := (h.legs one_pos).toHuge) a f w g⟩) slow deep⟩

end RankTwoForms.Heights.Complete
