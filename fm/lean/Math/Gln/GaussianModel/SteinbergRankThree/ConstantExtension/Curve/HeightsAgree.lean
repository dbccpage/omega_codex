import Gln.GaussianModel.RankTwo.BaseChange.Slopes.HeightCompatibility

noncomputable section
namespace SteinbergRankThree.Constants
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms RankTwoForms.Slopes Lin.Sub Filter Topology

variable {Ω Ω' : Lin} [Tensor Ω] {Y : Ω.Sub Unit} {u v x γ : ℝ}

variable (Ω) in
structure Padded where
  const : SubField Ω
  field : SubField Ω
  le : const ≤ field
  rich : const.Rich
  swaps : const.Swaps field
  height : Height const field
  neBot {x : ℝ} : 0 < x → (good height x).NeBot

namespace Padded
variable [Complete Ω] {V : Padded Ω}

abbrev frames (V : Padded Ω) : Frames V.const V.field := Slopes.frames V.height V.neBot

section
variable [Tensor Ω'] [Complete Ω'] {k : SubField Ω'} [Plenty k] (j : Slopes.Ext V.const V.field k)

theorem tilt_le (y : V.field Y) {M} (m : Bdl M) (u0 : 0 ≤ u) (x0 : 0 < x) (g : 0 < γ) (g1 : γ < 1) :
    (j.frames V.frames).tilt u x (j.emb Y) ≤ ht M + x * (rk Y - rk M) + (x + u) * (exc M (V.height.emb Y) / γ + 8 * γ) :=
  le_of_forall_pos_le_add fun ε e => by
    have := V.neBot x0
    have := le_of_tendsto (x := good _ x) (j.cost_tendsto_tilt_frameExtension V.frames y u0 x0) (good_upper x0 y m (by positivity) g g1 e)
    linear_combination this + 4 * γ * (x + u) * (rk_nonneg M + rk_nonneg Y)

theorem tilt_le_of_le (y : V.field Y) {M} (m : Bdl M) (l : M ≤ V.height.emb Y) (u0 : 0 ≤ u) (x0 : 0 < x) :
    (j.frames V.frames).tilt u x (j.emb Y) ≤ ht M + x * (rk Y - rk M) := le_of_forall_pos_le_add fun ε e => by
  obtain ⟨γ, g, g1, g2⟩ := exists_small ((small (ε := 1 / 2) id).and (small (ε := ε) ((x + u) * 8 * ·)))
  have := tilt_le j y m u0 x0 g (g1.trans_lt one_half_lt_one)
  rw [excess_eq_zero₂.2 l, zero_div] at this
  linarith

theorem mem_closure {ι : Type} [Finite ι] {Y : Ω.Sub ι} (y : V.field Y) : (j.frames V.frames).finiteHeightClass.closure (j.emb Y) := by
  have unit {Y : Ω.Sub Unit} (y : V.field Y) : (j.frames V.frames).finiteHeightClass.closure (j.emb Y) := Class.closure_iff.2 fun ε e => by
    obtain ⟨γ, g, g1, g2⟩ := exists_small ((small (ε := 1 / 2) id).and (small (ε := ε / 2) fun γ => γ * γ + 18 * γ))
    obtain ⟨M, m, d⟩ := Degrees.dense.exists_dist_lt (V.height.emb Y) (mul_pos g g)
    obtain ⟨x, x0, big⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.atTop_mul_const (half_pos e)).eventually_gt_atTop (ht M))).exists
    have up := tilt_le j y m x0.le x0 g (g1.trans_lt one_half_lt_one)
    generalize j.frames V.frames = 𝓐 at up ⊢
    obtain ⟨X, le⟩ := 𝓐.exists_le x0.le x0 (j.emb Y)
    refine ⟨X, ⟨_, le⟩, lt_of_mul_lt_mul_left ?_ x0.le⟩
    have a := rk_le_rk_add_excess (V.height.emb Y) M
    rw [dist_eq_excess_add_excess] at d ⊢
    have b : exc M (V.height.emb Y) / γ ≤ γ := (div_le_iff₀ g).2 (by linarith [exc_nonneg (V.height.emb Y) M])
    rw [V.height.emb.rk_eq y] at a
    rw [id] at big
    linear_combination (𝓐.gauge x0.le x0).nonneg X + le x0.le x0 + up + big + x * (a + d.le + exc_nonneg M (V.height.emb Y) + 2 * b + g2)
  cases isEmpty_or_nonempty ι
  · rw [show j.emb Y = ⊤ by ext x; simp [Subsingleton.elim x 0]]; exact Class.top _
  obtain ⟨S, count, o⟩ := exists_on Y
  obtain ⟨Φ, p, c, o'⟩ := V.rich.ample.exists_packing ι count
  have f := V.le c
  have h := unit (Class.pack _ f y)
  rw [Change.emb_pack j.emb f y] at h
  exact mem_of_pack (Change.isPacking_emb j.emb f p) (Class.le_closure _ ⟨0, Frames.le_const _ (j.const c)⟩) (On.indep_compl (j.emb.on y o) (j.emb.on f o')) h

end

theorem agrees [World Ω'] {k : SubField Ω'} [Plenty k] (j : Slopes.Ext V.const V.field k) (H : (j.frames V.frames).Computes) (σ : SitedFieldEmbedding Ω' Ω)
    (m : ∀ ⦃ι : Type⦄ [Finite ι] (X : Ω'.Sub ι), V.field (σ X)) (inv : ∀ X : Ω'.Sub Unit, j.emb (σ X) = X) (const : ∀ X : Ω'.Sub Unit, k X → V.const (σ X))
    {Y : Ω'.Sub Unit} (y : Bdl Y) : Bdl (V.height.emb (σ Y)) ∧ ht (V.height.emb (σ Y)) = ht Y := by
  have r : V.const.Rich := V.rich
  obtain ⟨e, he⟩ : ∃ e : SitedFieldEmbedding Ω' V.height.L, ∀ X : Ω'.Sub Unit, V.height.emb (σ X) = e X := ⟨V.height.emb.after σ m, fun _ => rfl⟩
  have up {X : Ω'.Sub Unit} {M u x} (b : Bdl M) (l : M ≤ e X) (u0 : 0 ≤ u) (x0 : 0 < x) : (j.frames V.frames).tilt u x X ≤ ht M + x * (rk X - rk M) := by
    simpa only [inv, σ.rk_eq] using tilt_le_of_le j (m X) b (he X ▸ l) u0 x0
  have same {X : Ω'.Sub Unit} (b : Bdl X) (c : Bdl (e X)) : ht (e X) = ht X := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε ε0 => ?_) (H.2 fun _ _ p q => by simpa using up c le_rfl p q).2
    have d : 0 < ε / 3 := by positivity
    obtain ⟨x, x0, a₀, a₁⟩ := ((eventually_gt_atTop 0).and <| (((tendsto_h0 ⟨c, Class.top _, le_top⟩).comp tendsto_neg_atTop_atBot).eventually_le_const d).and
      ((tendsto_h1 (subquotient_bot_of_bdl c)).eventually_le_const d)).exists
    have := V.neBot x0
    have := ge_of_tendsto (x := good _ x) (b := x * (1 - rk X) + ht (e X) - ε) (j.cost_tendsto_tilt_frameExtension V.frames (m X) x0.le x0) <|
      (good_lower x0 (m X) c x0.le le_rfl d).mono fun P lo => by
        obtain ⟨S, s, eq⟩ := P.exists_sections V.const (add_pos x0 x0).le (σ X)
        specialize lo S s
        rw [he, dist_self, e.rk_eq] at lo
        rw [Slopes.pow_unit] at eq
        dsimp at a₀
        have := P.r_pos
        exact le_of_mul_le_mul_left (by linear_combination lo - eq + P.r * (a₀ + a₁)) P.r_pos
    rw [inv, σ.rk_eq] at this
    linarith [H.tilt_le b x0.le x0]
  have bounded {X : Ω'.Sub Unit} {v} (b : Bdl X) (v0 : 0 < v) (g : SlopesGe 0 ⊥ X (-v)) : Bdl (e X) := by
    refine (Change.ht_le_iff (c := v + 2)).2 (fun Λ => ?_) |>.1
    have x0 := add_pos v0 one_pos
    have l : (0 : ℝ) ≤ Λ := Λ.cast_nonneg
    obtain ⟨δ, d, d₁⟩ := exists_small (small (ε := 1) (· * (1 + 2 * Λ)))
    have := V.neBot x0
    obtain ⟨P, a, ⟨R, o, o'⟩, ⟨B, bB, -, near, -, -, -, hB, -⟩, C, c, gen⟩ := ((isFrame _ _).mem.and <| (good_indep _ _ (σ X)).and <|
      (good_moved V.height x0 (m X) ⊥ d).and (eventually_map.1 (H.generates b g v0 (lt_add_one v) d))).exists
    have fC := Class.sup _ (m C) a; have fX := Class.sup _ (m X) a
    rw [j.pad_r a, j.pad_A a, Slopes.pow_unit, ← inv C, ← inv X, ← j.emb.map_sup (m C) a, ← j.emb.map_sup (m X) a, j.emb.dist_eq fC fX,
      ← V.height.emb.dist_eq fC fX, V.height.emb.map_sup (m C) a] at gen
    have n := V.height.neutral (const C c)
    have t := tiltHt_le l (Bdl.sup n.1 bB) (V.height.emb (σ X ⊔ P.A))
    grw [dist_triangle _ (V.height.emb (σ C) ⊔ V.height.emb P.A), gen, dist_sup_sup, dist_self, near, ht_sup_le n.1 bB, n.2, hB] at t
    have raw {A} (a : V.field A) : (sys ⊤ A).rank * V.height.tilt (sys ⊤ A) Λ = tiltHt Λ (V.height.emb A) := by
      simpa only [Sys.rank_sys, PHom.map_top, top_inf_eq] using V.height.excess_mul_tilt_eq_tiltHt V.const.top a l
    rw [← he, ← raw (m X)]
    obtain z | z := (sys ⊤ (σ X)).rank_nonneg.eq_or_lt
    · rw [← z, zero_mul]; positivity
    have oX : (sys ⊤ (σ X)).Over V.const V.field := ⟨by simp, by simpa using m X, z⟩
    have oP : (sys ⊤ P.A).Over V.const V.field := by simp [a, P.rk_lt]
    have h4 := V.height.tilt_incl r (Sys.incl_mul r V.swaps _ oP) oX (oX.mul oP) l
    rw [← raw fX, ← inf_idem ⊤, ← sys_mul (Class.top _) o (Class.top _) o', Sys.rank_mul, Sys.rank_sys ⊤ P.A, excess_top_unit, ← Pad.r] at t
    have := P.r_pos
    exact le_of_mul_le_mul_left (by linear_combination t + P.r * ((sys ⊤ (σ X)).rank * h4 + d₁)) P.r_pos
  have bdl {X : Ω'.Sub Unit} (b : Bdl X) : Bdl (e X) ∧ ht (e X) = ht X := by
    have s := subquotient_bot_of_bdl b
    have := bdl_and_height_le_of_tendsto ((e.continuous.tendsto _).comp (tendsto_step_atBot s)) (tendsto_const_nhds (x := ht X)) <|
      ((eventually_lt_atBot 0).mono fun v v0 =>
        have c := bounded (bundle_step s v) (neg_pos.2 v0) (by simpa using slopesGe_step s v)
        And.intro c ((same (bundle_step s v) c).trans_le ((ht_step_le_right s v).trans
          (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg v0.le (sub_nonneg.2 (rk_mono (step_le s v)))))))).frequently
    exact ⟨this.1, same b this.1⟩
  exact he Y ▸ bdl y

end Padded
end SteinbergRankThree.Constants
