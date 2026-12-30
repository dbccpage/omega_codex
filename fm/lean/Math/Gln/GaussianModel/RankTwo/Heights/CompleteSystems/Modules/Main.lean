import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Modules.LimitFieldModule
import Gln.GaussianModel.RankTwo.Heights.SurfaceAtLargePrime
import Gln.GaussianModel.RankTwo.Heights.TaylorLayers.FarModuleApproximation
import Gln.GaussianModel.RankTwo.Heights.TaylorLayers.DepthChoice
import Gln.GaussianModel.RankTwo.Heights.TaylorLayers.GroundFieldReduction

noncomputable section
namespace RankTwoForms.Heights.Complete
open GaussianFoundations hiding red
open GaussianFoundations.Galois Maass Planes ValuedField Component Points Descent Thick Congruence Filter Topology MeasureTheory Set Real

section
variable {Ω K : Lin} [Tensor Ω] [GaussianFoundations.Complete Ω] [Tensor K] [ValuedField K] {α ι κ I : Type} [Finite ι] [Finite κ] {T : Set Site} {ε : ℝ}

@[simps] def moveModule (g : Equiv.Perm Site) (y : FinModule K α ι) : FinModule K α ι := ⟨move g y.lattice, fun i => move g (y.rel i), y.unit⟩

theorem alike_move {y : FinModule K α ι} {y' : FinModule K α κ} (h : FinModule.Alike T ε y y') (g : Equiv.Perm Site) :
    FinModule.Alike (g '' T) ε (moveModule g y) (moveModule g y') := by
  obtain ⟨S, Z, Z', Γ, l, a, b, z, z', o, p, e, m⟩ := h
  refine ⟨g '' S, perm g Z, perm g Z', move g Γ, image_mono l, ⟨Lies.image a.1 g, fun i => Lies.image (a.2 i) g⟩, ⟨Lies.image b.1 g, fun i => Lies.image (b.2 i) g⟩,
    g.image_compl S ▸ On.image z g, g.image_compl S ▸ On.image z' g, g.image_compl T ▸ Lies.image o g, by simpa using p, by simpa using e,
    by simpa using (move g).mono m.le, by simpa using m.fst.move g, by simpa using m.snd.move g, fun i => by simpa using (m.image i).move g,
    fun i => by simpa using (m.preimage i).move g⟩

theorem lim_nearEmb {S : GenericSurface Ω} (f : SitedFieldEmbedding S.const.lin K) {𝒰 : Ultrafilter I} {δ s : I → ℝ} {σ : I → LogLeg} {t} (V : ValuedProd 𝒰 (fun _ => K) δ) (p : ∀ i, 0 < s i)
    (h : Tendsto (fun i => s i / exp (σ i).1) 𝒰 (𝓝 1)) (k : Tendsto (fun i => (σ i).2) 𝒰 (𝓝 t)) (X : S.const.lin.Sub ι) :
    (V.lim fun i => nearEmb S (turnEmb t S f) (s i) X) = V.lim fun i => f ((Symmetry.act S (.ofLegs 1 (.exp (σ i)))).const X) := by
  obtain ⟨T, c, o⟩ := Site.exists_large (eventually_on X)
  have : HasLim fun i => f ((Symmetry.act S (.ofLegs 1 (.exp (σ i)))).const X) := .of_on c fun _ => f.on (SitedFieldEmbedding.on _ o)
  refine congrArg (V.point ·) (dist_eq_zero.1 (tendsto_nhds_unique (tendsto_dist_ultralimit 𝒰 _ _) ?_))
  have one : Tendsto (fun i => Member.ofLegs 1 (.exp (Real.log (s i / exp (σ i).1), t - (σ i).2))) 𝒰 (𝓝 1) := by
    rw [nhds_induced, tendsto_comap_iff]
    exact .prodMk_nhds (by simp) (tendsto_pi_nhds.2 (Fin.forall_fin_two.2 ⟨by simp,
      (Leg.continuous_exp.tendsto' _ _ (by simp [Prod.mk_zero_zero])).comp ((h.log one_ne_zero).prodMk_nhds (k.const_sub t))⟩))
  refine (tendsto_iff_dist_tendsto_zero.1 (((S.act.continuous (S.const.incl X)).tendsto 1).comp one)).congr fun i => ?_
  rw [← (S.act (.ofLegs 1 (.exp (σ i)))).dist_eq]
  simp only [SitedFieldEmbedding.comp_apply, f.dist_eq, ← S.const.incl.dist_eq, Symmetry.incl_const, Symmetry.act_emb, Function.comp, ← S.act.mul_apply]
  refine congrArg₂ (fun a b => dist (S.act a (S.const.incl X)) (S.act b (S.const.incl X))) ?_ ?_ <;>
    ext : 1 <;> simp [funext_iff, nearTurn, Leg.ext_iff, Prod.ext_iff, Real.log_div (p i).ne']

def indexOf (σ : ℝ) : ℕ := ⌊exp (σ / 2)⌋₊

theorem tendsto_root : Tendsto (fun σ => exp (σ / 2)) atTop atTop := tendsto_exp_atTop.comp (tendsto_id.atTop_div_const two_pos)

theorem tendsto_indexOf : Tendsto indexOf atTop atTop := tendsto_nat_floor_atTop.comp tendsto_root

theorem tendsto_ratio : Tendsto (fun σ => (indexOf σ + 1 : ℝ) ^ 2 / exp σ) atTop (𝓝 1) := by
  convert ((tendsto_nat_floor_div_atTop.add tendsto_inv_atTop_zero).comp tendsto_root).pow 2 using 2 with σ
  · simp only [Function.comp_apply, ← one_div, ← add_div, div_pow, ← exp_nat_mul, indexOf]; ring_nf
  · simp

theorem cost_eventually_max_mul_le_exp {c : ℕ → ℝ} (h : ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop, c k ≤ (k + 1) ^ (2 + ε)) (e : 0 < ε) :
    ∀ᶠ σ in atTop, max (c (indexOf σ)) 0 * σ ≤ exp ((1 + ε) * σ) := by
  have e4 : 0 < ε / 4 := by positivity
  filter_upwards [tendsto_indexOf.eventually (h ε e), eventually_gt_atTop 0, (tendsto_id.const_mul_atTop e4).eventually_ge_atTop (2 + ε),
    (tendsto_exp_mul_div_rpow_atTop 1 _ e4).eventually_ge_atTop 1] with σ h p (l : _ ≤ _ * σ) big
  have : (indexOf σ + 1 : ℝ) ≤ exp (σ / 2 + 1) := by
    rw [exp_add, indexOf]; nlinarith [Nat.floor_le (exp_pos (σ / 2)).le, one_le_exp (half_pos p).le, add_one_le_exp (1 : ℝ)]
  grw [this, ← exp_mul] at h; rw [rpow_one, one_le_div p] at big
  exact (mul_le_mul (max_le h (exp_pos _).le) big p.le (exp_pos _).le).trans (by rw [← exp_add, exp_le_exp]; linarith)

end

variable {τ : Scale} {L Ω E : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings]
  [Tensor Ω] [GaussianFoundations.Complete Ω] [Tensor E] [GaussianFoundations.Complete E] [IsRich E] {S : GenericSurface Ω} {C : Coordinate W} {R : S.Realises C}
  {j : SitedFieldEmbedding S.const.lin E} {𝒢 : Ground Q R j} {F : Far W} (𝒜 : 𝒢.AtPrime F) (𝓕 : Frames F.surface)

theorem moduleBound_perm {T ρ m δ ε H Ψ} (h : IsPresentedOnInterval 𝒜 T ρ m δ ε H Ψ) (g : Equiv.Perm Site) : IsPresentedOnInterval 𝒜 (g '' T) ρ m δ ε H fun n => perm g (Ψ n) := by
  obtain ⟨Φ, ξ, ℓ, v, θ, O, cost, a, b, c, d, e, f, big, h⟩ := h
  refine ⟨fun n => perm g (Φ n), ξ, ℓ, v, θ, O, fun n => (cost n).perm g, a, b, c, d, e, f, big, fun u m => ?_⟩
  convert alike_move (h u m) g using 1 <;> simp [moveModule, FinModule.presented, funext_iff, Option.forall]

def HasChoices : Prop := ∀ 𝔭 : Pads S, 𝔭.Spare → ∀ φ, IsType φ → (∀ Λ, |φ Λ| ≤ 1 / 2) → ∀ η ∈ Ioc 0 (1 / 8), ∀ g, Tendsto g atTop atTop → ∀ θ₀, Tendsto θ₀ atTop (𝓝 0) →
  ∃ (ρ : ℝ) (c : Choice 𝔭 (𝒜.withFrames 𝓕).Q 𝓕 φ (1 - 2 * η - ∫ Λ, φ Λ ^ 2) θ₀ (IsPresentedOnInterval 𝒜 𝔭.sites ρ)), c.Slow η g

theorem hasModules [HasCopies L] [Imitations Q] [Q.HasMembers C] [ValuedLimits] [Counted F.surface] (w : (𝒜.withFrames 𝓕).Q.IsGeneric F.surface.w)
    (gauss : (𝒜.withFrames 𝓕).Q.IsGeneric F.surface.g) (ranks : (𝒜.withFrames 𝓕).Q.KeepsRanks F.surface.g) (bound : 𝓕.CastelnuovoBound (𝒜.withFrames 𝓕).Q)
    (boxes : 𝓕.NearBoxes (𝒜.withFrames 𝓕).Q) (choice : HasChoices 𝒜 𝓕) : (𝒜.withFrames 𝓕).HasModules R Θ := by
  intro φ type half η small G tG
  obtain ⟨𝔟⟩ := nonempty_boxes w gauss bound boxes
  have tθ := sqrt_zero ▸ 𝔟.tendsto.sqrt
  obtain ⟨ρ, c, slow⟩ := choice _ 𝔟.bounds.spare φ type half η small G tG _ tθ
  have pv : 0 < 1 - 2 * η - ∫ Λ, φ Λ ^ 2 := by
    have := integral_mono_of_nonneg (μ := volume) (.of_forall fun Λ => sq_nonneg (φ Λ)) (integrable_const _) (.of_forall fun Λ => sq_le_sq' (abs_le.1 (half Λ)).1 (abs_le.1 (half Λ)).2)
    norm_num at this; linarith [small.2]
  obtain ⟨D, 𝒴, pos, late, h⟩ := c.exists_pads_off_sites pv ((𝔟.tendsto.eventually (ge_mem_nhds one_pos)).mono fun k l => le_sqrt_of_sq_le (by nlinarith [𝔟.θ_pos k]))
  refine ⟨c.toKinds, _, 𝒴, slow, fun ε => cost_eventually_max_mul_le_exp (c := c.cost) (by simpa only [c.r_eq] using c.cost_le), late, fun y mem A => ?_⟩
  obtain ⟨g, ε, m, n, M, tε, tm, valid, stage⟩ := h y mem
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
    ⟨⟨k, (n <| k ·), fun i => c.r (k i) ^ 2, fun i => r i * c.θ (k i), t, turn, ratio, ratio, ?_, ?_, ?_, l.top, near.valued, rfl, fun _ => rfl, fun X => (near.emb X).symm,
      fun X => (far_apply (isTrivial_near 𝒜) V (.of_forall δ0) (A.incl X)).symm, l.target, (tk.eventually stage).mono fun _ h => h.2.1.rank.le, fun t => t.2, fun t q => ?_⟩⟩⟩
  · filter_upwards [deep.eventually (ge_mem_nhds one_pos), tk.eventually 𝔟.le_θ] with i a b
    exact ⟨c.r_eq _ ▸ b.trans ((div_le_one (δ0 i)).1 a), (near.depth i).2⟩
  · rw [← unit] at tu; exact tu.congr' ((tk.eventually stage).mono fun i h => by dsimp only; rw [h.2.1.rank]; ring)
  · dsimp only; rw [unit, inv_mul_le_one₀ μ0]; exact hμ.1
  · filter_upwards [tk.eventually stage, error.eventually (ge_mem_nhds q)] with i ⟨x, s, _⟩ small
    exact s.presents.elim (lower_presentation · (l.sites i) (δθ i) ((div_le_iff₀ (δ0 i)).1 small) x.rank_pos.le)

end RankTwoForms.Heights.Complete
