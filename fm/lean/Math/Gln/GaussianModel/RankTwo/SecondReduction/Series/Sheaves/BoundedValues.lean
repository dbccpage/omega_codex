import Gln.GaussianModel.RankTwo.SecondReduction.Series.Sheaves.BoundedSubspaceField
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Taylor.SeriesOfFunction

noncomputable section
namespace RankTwoForms.Integers.HugePrime
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField Square

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] {W : AllFields τ L}
  {ι : Type} [Finite ι] (Φ : HugePrime Q W) [Q.Interpolation] [HasCopies L]

theorem exact_tr {X : L.Sub Unit} {x : ℝ} (a : Q.curve.Alg X) (b : Bdl X) (s : SlopesGe 0 ⊥ X x) : Φ.Exact fun u => lat (Φ.diag (Φ.far (Θ.tr · X) u)) := by
  obtain ⟨S, c, o⟩ := exists_on X
  have m := Q.mem_of_alg a; have f := (IsFn₂.tr (Q := Q) m).toIsFn
  refine ⟨S, fun _ u => lat (Φ.far (Θ.tr · X) u), c, .of_series (fun _ => .far f fun t => (Θ.tr t).on m o) (fun θ p ε e => ?_) fun _ _ ψ g => ?_,
    fun _ _ => by simp only [Φ.pow.limMod_lat scale_one, ValuedPow.diag_apply]⟩
  · have q : 0 < θ + 1 := by positivity
    obtain ⟨d, d0, h⟩ := Metric.uniformContinuous_iff_le.1 (Φ.uniformContinuous_far f) _ (div_pos e q)
    refine ⟨d, d0, .of_forall fun _ u u' _ _ l => (len_mono_right _ (sup_le_sup_left (ball_le_ball (lt_add_one θ).le) _) (lat_le_ball _).within_sup).trans ?_⟩
    rw [len_lat_sup_ball (lat_le_ball _) _ q.le, ← mul_excMod _ _ q, ← le_div_iff₀' q]
    exact (reducedExcess_le_excess _ _ q).trans ((excess_le_dist₂ ..).trans (h ((dist_eq_norm ..).trans_le l)))
  · filter_upwards [eventually_ge_atTop (mass ψ - x)] with w big
    refine ⟨0, fun ε e => .of_forall fun _ => ?_⟩
    filter_upwards [eventually_wide S w, eventually_off S] with G l k
    have n : Neutral (G.raw.Γ X ⊓ G.T w) := Neutral.inf (G.raw.neutral_Γ _) (G.neutral_T w)
    have q : IsSubbundlePair ⊥ X := ⟨Bdl.bot, b, bot_le⟩
    have := g.profile.mass_nonneg
    exact ⟨_, isTaylor_Γ a (On.mono o k) g.profile g.continuous l e (by rw [s.h0_eq q (by linarith), s.h0_eq q (by linarith), rk_bot]; linarith), n.1,
      by simp, by simp [n.2]⟩

theorem bounded_code (s u) : Φ.bounded (Φ.diag (Φ.far (Θ.tr · (Θ.A s)) u)) := by
  refine (isBounded_iff.2 ⟨by rw [ValuedPow.diag_apply]; exact Φ.lim_mem_closure_consts_of_plain fun _ => Φ.plain_tr (Θ.mem s) u, fun v _ θ p => ?_⟩).bounded
  obtain ⟨X, a, b, e⟩ : ∃ X, Q.curve.Alg X ∧ Bdl X ∧ Φ.far (Θ.tr · (Θ.A s)) u = Φ.far (Θ.tr · X) v :=
    ⟨_, Q.curve.alg_code (posFlow.of (s + u - v)), Q.curve.bdl _, by
      rw [show Q.curve.A (posFlow.of (s + u - v)) = Θ.A (s + u - v) from Q.code _]; simp only [far, Θ.tr_code]; congr! 3; abel⟩
  have q : IsSubbundlePair ⊥ X := ⟨Bdl.bot, b, bot_le⟩
  have k (x) : Q.curve.Alg (step ⊥ X x) := Q.curve.square.alg_step (Class.bot _) a q x
  have t : Tendsto (fun x => Φ.diag (Φ.far (Θ.tr · (step ⊥ X x)) v)) atBot (𝓝 (Φ.diag (Φ.far (Θ.tr · X) v))) :=
    tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (by simp) (fun x => by
      have m := Q.mem_of_alg a; have m' := Q.mem_of_alg (k x)
      have := Φ.hasLim (IsFn₂.tr m).toIsFn v; have := Φ.hasLim (IsFn₂.tr m').toIsFn v
      rw [Emb.dist_eq]; exact Φ.limit.dist_lim_le (.of_forall fun _ => ((Θ.tr _).dist_eq m' m).le)) (tendsto_iff_dist_tendsto_zero.1 (tendsto_step_atBot q))
  exact e ▸ isClosed_closure.mem_of_tendsto (((continuous_lat_sup_ball p).tendsto _).comp t) (.of_forall fun x => sup_ball_mem p.le <| subset_closure
    ⟨_, Φ.exact_tr (k x) (bundle_step q x) (slopesGe_step q x), fun _ _ => ModOver.lat <| by
      rw [ValuedPow.diag_apply]; exact Φ.lim_mem_closure_consts_of_plain fun _ => Φ.plain_tr (Q.mem_of_alg (k x)) _, rfl⟩)

omit [Q.Interpolation] in
theorem bounded_diag_baseSubspace (X : L.Sub ι) : Φ.bounded (Φ.diag (Φ.old X)) :=
  (((Φ.bounded.preimage Φ.diag).preimage Φ.baseSubspaceEmb).closed ι).closure_subset_iff.2
    (fun X (b : Bdl X) => show Φ.bounded (Φ.diag _) by rw [ValuedPow.diag_apply]; exact bounded_of_ht fun _ => ⟨b, le_rfl⟩) (Degrees.dense X)

theorem bounded_tr {X : L.Sub ι} (x : Θ.field X) (u) : Φ.bounded (Φ.diag (Φ.far (Θ.tr · X) u)) := by
  let σ := ((Φ.limit.point.toPPoint ⊤).comp (PartialFieldEmb.ulim Φ.𝒰 fun i => Θ.tr (u + (Φ.p i).frob)).toPPoint fun _ _ _ _ => trivial).toPartialFieldEmb
    fun _ _ X Y x y => by
      change _ ≤ rk (Φ.far (Θ.tr · X) u ⊔ Φ.far (Θ.tr · Y) u)
      have m := Θ.field.sup x y; have := Φ.hasLim (IsFn₂.tr m).toIsFn u
      simp only [← Φ.far_sup (IsFn₂.tr x).toIsFn (IsFn₂.tr y).toIsFn, ← PHom.map_sup _ x y]
      exact Φ.limit.le_rk_lim (.of_forall fun _ => ((Θ.tr _).rk_eq m).ge)
  exact ((GaussianFoundations.Integers.fieldOf_le (F := σ.preimage (Φ.bounded.preimage Φ.diag))).2 ⟨fun _ _ X n => ⟨Θ.neutral_mem n,
    show Φ.bounded (Φ.diag (Φ.far (Θ.tr · X) u)) by simpa only [Θ.tr_neutral _ n, far_const] using Φ.bounded_diag_baseSubspace X⟩,
      fun s => ⟨Θ.mem s, Φ.bounded_code s u⟩⟩ x).2

theorem bounded_diag_far {P} {A : Posn → L.Sub ι} (a : Q.IsFn P A) (u) : Φ.bounded (Φ.diag (Φ.far A u)) := by
  refine ((Φ.bounded.preimage Φ.diag).closed ι).closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)
  obtain ⟨R, ⟨κ, _, X, Y, f, -, y, r⟩, near⟩ := a.exists_rat (half_pos e)
  obtain rfl := funext r
  have b : Q.IsFn ⊤ (Θ.tr · Y) := .tr y
  have := Φ.hasLim a u; have := Φ.hasLim b u
  refine ⟨Φ.far (fun t => (X ⊓ Θ.tr t Y).map f) u, ?_, (Φ.limit.dist_lim_le ((Φ.tendsto_leg u).eventually near)).trans_lt (half_lt_self e)⟩
  rw [Φ.far_map (P := ⊤) (by is_fn), Φ.far_inf (P := ⊤) (by is_fn) b]
  exact (Φ.bounded.preimage Φ.diag).map (f := f) ((Φ.bounded.preimage Φ.diag).inf (Φ.bounded_diag_baseSubspace X) (Φ.bounded_tr y u))

end RankTwoForms.Integers.HugePrime
