import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.Statement
import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.LineRule
import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.BezoutTameness
import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.HullAtInfinity
import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.CommonSections
import Gln.GaussianModel.RankTwo.Leaf.Tube.LengthComparison

noncomputable section
namespace RankTwoForms.Leaf.Place
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology Lattices MeasureTheory Integers.Jensen Congruence
open Congruence.Rows (Small mean)

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} (V : Place 𝓛.toFunctions K) (X : Marked 𝓛)
  {m : ℕ} {t : ℚ} {𝒰 : Ultrafilter ℝ} {r n d h η : ℝ} {D : ℕ → ℝ}

theorem proper_factors : Proper V.factors := by
  rintro _ _ ⟨rfl, ε, ⟨a, b⟩, rfl⟩
  exact ⟨zero_le_one, ε, a, fun _ => by rw [V.polys.rk_kernel (by simp) a.le b.le (by simp)]; simp⟩

theorem meanJets_ball (pos : 0 < m) (g) {θ : ℝ} (θ0 : 0 ≤ θ) : V.meanJets X m t g (ball 0) (ball θ) = θ * X.r g := by
  have l : Tube.Layer 𝒜 θ (ball 0 : K.Mod Unit) (ball θ) := ⟨θ0, ball_le_ball θ0, by simp, by simp, by simp⟩
  simpa [Tube.jetLen, meanJets, len_of_le] using (l.add_swap (V := V) (X := X) (ρ := t) (Ultrafilter.of_le generic) pos (by simp) (Class.bot _) g).1

theorem steady_meanJets (pos : 0 < m) : Steady 𝒜.sites (V.meanJets X m t) := by
  have le {θ} {L : K.Mod Unit} (o : Lies 𝒜.sitesᶜ L) (l : ball θ ≤ L) : twist θ (V.polyLat m t) ≤ L • V.polyLat m t := by
    have := V.lies_polyLat m t; rw [← ball_smul]; exact smul_le_left l
  refine ⟨fun {θ L} g θ0 o l => ⟨div_nonneg (len_nonneg ..) (by simp), ?_⟩, m, fun g => V.emb (X.jet g m),
    V.emb.continuous.comp ((continuous_comap _).comp (X.continuous_jets m)), fun {θ L} θ0 o l g g' => ?_⟩
  · refine le_trans ?_ ((V.meanJets_ball X (t := t) pos g θ0).trans_le (mul_le_of_le_one_right θ0 (X.r_mem g).2))
    simp only [meanJets, ball_smul]; have := le o l; gcongr
  rw [meanJets, meanJets, ← sub_div, abs_div, ball_smul, twist_zero]
  exact (div_le_self (abs_nonneg _) (mod_cast pos)).trans (Leaf.abs_len_sup_sub_le θ0 (le o l) ..)

theorem _root_.RankTwoForms.Integers.Jensen.Bezout.nonneg {p 𝓕 T jets} (b : Bezout (K := K) p 𝒰 𝓕 T jets r d) : 0 ≤ d := by
  obtain ⟨_, _, _, _, small, -⟩ := (b.exists.choose_spec 1 one_pos).exists
  obtain ⟨_, h, -⟩ := small.exists
  exact (integral_nonneg h.nonneg).trans h.le

variable {V X} {H : Heights 𝓛.toFunctions} {O : Origin V} (S : Sheets H O) (link : O.Linked) (u : (𝒰 : Filter ℝ) ≤ atTop) (t0 : 0 ≤ t) (r0 : 0 < r)
  (rank : (mean 𝒰 fun g => |X.r g - r|) = 0)
include link u t0 r0 rank

theorem Algebraic.lineRule {k : ℕ} (alg : V.Algebraic X r D) (sharp : X.Sharp H fun _ => n) (η0 : 0 < η) (η1 : η ≤ 1) (h0 : 0 ≤ h) (large : 24 ≤ η * V.p)
    (m0 : 0 < m) (deep : 4 * h < k * (t - S.critical)) (small : k / m + 2 * (n + 2) / k < η / 2) (deg : (1 + η) * D m < d) (γ) :
    Rows.LineRule V.p 𝒰 (S.point t) V.factors ⊤ (fun z => perm γ (V.tube X z)) r d h η := by
  have gen := (S.over t).generic
  have b := alg m m0 t t0 𝒰 u
  refine b.lineRule u V.proper_factors X.countable (V.models.sites ▸ V.polys.countable) X.disjoint.symm (V.on_tube X) (Tube.isSystem V X gen r0 rank)
    (fun g => by rw [V.meanJets_ball X m0 g zero_le_one, one_mul]; exact tendsto_nhds_unique (Tube.tendsto_excess_tube V X gen g) (tendsto_ultrafilterLimitMean _ _))
    (fun M w off => ⟨fun g => r⁻¹ * Tube.error V (S.point t) X m t M h g, ?_, fun {R L L' e T} g lies onR o o' e0 top bot mem => ?_⟩) η0 η1 h0 large b.nonneg deg γ
  · have eq : mean 𝒰 X.r = r := by simpa [rank, sub_eq_zero] using (mean 𝒰).abs_le (f := (X.r · - r))
    exact (Rows.eventually_small u (fun g => (Tube.error_mem gen m0 w g).1) ((Tube.mean_error_le S link u sharp m0 w off h0 deep).trans_lt
      (show _ < r * (η / 2) by rw [eq]; gcongr)) (Tube.measurable_error gen m0 w) (Tube.bdd_error gen m0 w)).mono
      fun _ s => (s.const_mul (by positivity)).mono (le_of_eq (by field))
  convert Tube.compares_error (V := V) (X := X) (ρ := t) (h := h) (g := g) gen m0 w lies onR ⟨e0, mem.2, mem.1, o, o'⟩ (bot.trans mem.1) (twist_le_iff.2 top) using 1
  · have := V.lies_polyLat m t
    rw [Tube.gap, Tube.jetLen, meanJets, sup_smul_eq]; simp [sup_assoc, sup_comm (sub _)]
  · field

theorem powerRule {a b C : ℝ} (alg : ∀ k > 0, ∃ σ fix, V.Algebraic ((X.pow k).copy σ fix) (r ^ k) fun m => k * a + C * (k * b + m)) (sharp : X.Sharp H fun _ => n)
    (η0 : 0 < η) (η1 : η ≤ 1) (h0 : 0 ≤ h) (n0 : 0 ≤ n) (C0 : 0 ≤ C) (large : 24 ≤ η * V.p) (lt : S.critical < t)
    (deg : (1 + η) * (a + C * (b + 140 * (h / (t - S.critical) + n + 1) / η ^ 2)) < d) : Rows.PowerRule V.p 𝒰 (S.point t) V.factors ⊤ (V.tube X) r d h η := by
  intro j N A j0 _ same
  obtain ⟨σ, fix, alg⟩ := alg j j0
  rw [← V.sampledSystem_tube_pow, ← V.sample_tube_copy _ σ fix, eq_comm, sample_eq_iff] at same
  obtain ⟨γ, rfl, eq⟩ := same
  simp only [Lax.map_top, top_inf_eq] at eq ⊢
  obtain rfl := funext eq
  have κ := sub_pos.2 lt
  obtain ⟨x, x0, rfl⟩ : ∃ x ≥ 0, x * (t - S.critical) = h := ⟨h / _, by positivity, div_mul_cancel₀ h κ.ne'⟩
  have ceil {x : ℝ} (h : 0 ≤ x) : ∃ k : ℕ, x ≤ k ∧ k ≤ x + 1 := ⟨_, Nat.le_ceil x, (Nat.ceil_lt_add_one h).le⟩
  have pos : 0 < 16 * (n + 2) / η := by positivity
  obtain ⟨k, k₁, k₂⟩ := ceil (x := 4 * x + 16 * (n + 2) / η) (by positivity)
  obtain ⟨m, m₁, m₂⟩ := ceil (x := 4 * k / η) (by positivity)
  have k0 : (0 : ℝ) < k := by linarith
  have m0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) m₁
  have j1 : (1 : ℝ) ≤ j := mod_cast j0
  refine alg.lineRule S link u t0 (by positivity) (le_antisymm ?_ (Weight.nonneg _ (by simp))) ((sharp.pow j).copy σ fix) η0 η1 (by positivity) large (k := j * k)
    (Nat.mul_pos j0 (Nat.cast_pos.1 m0)) ?_ ?_ ?_ γ
  · refine ((mean 𝒰).mono (g := fun g => |X.r g - r| * j * max 1 |r| ^ (j - 1)) fun g => ?_).trans (by simp [rank])
    grw [Marked.copy_r, Marked.pow_r, abs_pow_sub_pow_le, abs_of_nonneg (X.r_mem g).1]; gcongr; exact (X.r_mem g).2
  · calc _ = j * (4 * x) * (t - S.critical) := by ring
      _ < _ := by push_cast; gcongr; linarith
  · calc _ ≤ (j * k / (j * m) + 2 * (j * n + j * 2) / (j * k) : ℝ) := by push_cast; gcongr; linarith
      _ = k / m + 2 * (n + 2) / k := by field
      _ ≤ k / (4 * k / η) + 2 * (n + 2) / (16 * (n + 2) / η) := by gcongr; linarith
      _ < _ := by field_simp; norm_num
  have : m ≤ 140 * (x + n + 1) / η ^ 2 := by grw [m₂, k₂]; field_simp; nlinarith
  rw [mul_div_cancel_right₀ _ κ.ne'] at deg
  calc _ = j * ((1 + η) * (a + C * (b + m))) := by push_cast; ring
    _ < _ := by grw [this]; gcongr

variable [BaseClaim] [Complete F] [IsRich F] (alg : V.Algebraic X r D) (lt : S.critical < t)
include alg lt

theorem smallLosses : (((mean 𝒰).prod (ultrafilterLimitMean (S.point t))).restrict {z | Affine V.p z.1}).MeanLossTendstoZero (V.tube X) := by
  have gen := (S.over t).generic
  refine Integers.Jensen.smallLosses (by simp) fun R cR η pos => ?_
  obtain ⟨m, near, m0⟩ := ((Tube.integral_gap_le S link X lt (η := η / 16) (by positivity)).and (eventually_gt_atTop 0)).exists
  have b := alg m m0 t t0 𝒰 u
  have st := V.steady_meanJets X (t := t) m0
  rw [← mul_div_cancel₀ η (show (16 : ℝ) ≠ 0 by simp)]
  refine b.tame u X.countable (V.models.sites ▸ V.polys.countable) X.disjoint.symm r0 b.nonneg V.proper_factors
    (fun δ pos => by simpa only [V.meanJets_ball X m0 _ zero_le_one, one_mul] using Rows.eventually_small u (by simp) (rank.trans_lt pos)) (V.on_tube X)
    ⟨st, .of_forall fun ρ θ L θ0 off mem => ?_⟩ (Tube.tubeContinuous V X gen)
    (fun g => tendsto_loss V (X.fn_fn g) X.countable X.disjoint (X.on_fn g) (S.over t) gen) (by positivity) cR
  have l : Tube.Layer 𝒜 θ (ball 0) L := ⟨θ0, mem.2, by simpa using mem.1, by simp, off⟩
  have c := l.continuous_gap (V := V) (X := X) (m := m) (ρ := t) (R := ⊥) gen
  replace near (g) := near g θ _ _ l (by simp)
  rw [show Tube.gap V (S.point t) X m t ⊥ (ball 0) L = fun g => V.meanJets X m t g (ball 0) L - Rows.tubeLen (S.point t) (V.tube X) (ball 0) L g from
    funext fun _ => Tube.gap_bot] at c near
  rw [Rows.integral_horo ρ _ c.abs.measurable ((Bdd.of_mem (st.mem · θ0 off mem.1)).sub (Rows.bdd_tubeLen _ _ (ball_within mem.1 0))).abs]
  refine (integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) (integrable_const _) (.of_forall fun y => ?_)).trans
    ((integral_const _).trans_le (mul_le_of_le_one_left (by positivity) measureReal_le_one))
  simpa only [← horo_add, zero_add] using near (horo y 0)

theorem eventually_hull_le {M : K.Mod Unit} {Λ : ℝ} (w : M ≲ ball 0) (pos : 0 ≤ Λ) : ∀ᶠ θ in atTop,
    ((mean 𝒰).prod (ultrafilterLimitMean (S.point t))).hull Λ (span M) (V.tube X) ≤ ((mean 𝒰).prod (ultrafilterLimitMean (S.point t))).hullAt θ Λ M (V.tube X) + Λ * (2 * r / V.p) :=
  Integers.Jensen.eventually_hull_le (smallLosses S link u t0 r0 rank alg lt) (share_infinity_lt _ (Tube.isSystem V X (S.over t).generic r0 rank) u) w pos

theorem eventually_loss_le (Y) : ∀ᶠ θ in atTop, ((mean 𝒰).prod (ultrafilterLimitMean (S.point t)) fun z => exc Y (V.tube X z) - excMod θ Y (V.tube X z)) ≤ 2 * r / V.p :=
  Integers.Jensen.eventually_loss_le (smallLosses S link u t0 r0 rank alg lt) (share_infinity_lt _ (Tube.isSystem V X (S.over t).generic r0 rank) u) Y

end RankTwoForms.Leaf.Place
