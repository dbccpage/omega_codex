import Gln.GaussianModel.RankTwo.BaseChange.Slopes.FrameExtension
import Gln.GaussianModel.RankTwo.BaseChange.Slopes.EmbeddingInvariance
import Gln.GaussianModel.RankTwo.BaseChange.Slopes.FramesOfHeight
import Gln.GaussianModel.RankTwo.BaseChange.Slopes.Boxes
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.TiltedHeights
import Gln.GaussianModel.RankTwo.TameSystems.Norm.SubspaceTails

noncomputable section
namespace RankTwoForms.Slopes
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Norms Lin.Sub Filter Topology

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] (V : Variety Ω (Fin 2)) (i : Fin 2) {Y : Ω.Sub Unit} {u v x γ : ℝ}

abbrev fibre : Frames V.const V.field := frames (V.height i) (good_neBot V i)

theorem Frames.Computes.skewHt [World Ω'] {k : SubField Ω'} [Plenty k] {𝓐 : Frames k ⊤} (H : 𝓐.Computes) (u0 : 0 ≤ u) (x0 : 0 < x) (Y : Ω'.Sub Unit) :
    skewHt u x Y = 𝓐.tilt u x Y :=
  le_antisymm ((H.exists_tilt u0 x0 Y).elim fun _ h => (skewHt_le u0 x0.le h.1 Y).trans h.2) (le_skewHt fun _ b => H.le_add b u0 x0 Y)

namespace Ext
variable {V}

section
variable [Tensor Ω'] [Complete Ω'] {k : SubField Ω'} [Plenty k] (j : Ext V.const V.field k)

theorem tilt_le (y : V.field Y) {M} (m : Bdl M) (u0 : 0 ≤ u) (x0 : 0 < x) (g : 0 < γ) (g1 : γ < 1) :
    (j.frames (fibre V i)).tilt u x (j.emb Y) ≤ ht M + x * (rk Y - rk M) + (x + u) * (exc M ((V.height i).emb Y) / γ + 8 * γ) :=
  le_of_forall_pos_le_add fun ε e => by
    have := good_neBot V i x0
    have := le_of_tendsto (x := good _ x) (j.cost_tendsto_tilt_frameExtension (fibre V i) y u0 x0) (good_upper x0 y m (by positivity) g g1 e)
    linear_combination this + 4 * γ * (x + u) * (rk_nonneg M + rk_nonneg Y)

theorem tilt_le_of_le (y : V.field Y) {M} (m : Bdl M) (l : M ≤ (V.height i).emb Y) (u0 : 0 ≤ u) (x0 : 0 < x) :
    (j.frames (fibre V i)).tilt u x (j.emb Y) ≤ ht M + x * (rk Y - rk M) := le_of_forall_pos_le_add fun ε e => by
  obtain ⟨γ, g, g1, g2⟩ := exists_small ((small (ε := 1 / 2) id).and (small (ε := ε) ((x + u) * 8 * ·)))
  have := j.tilt_le i y m u0 x0 g (g1.trans_lt one_half_lt_one)
  rw [excess_eq_zero₂.2 l, zero_div] at this
  linarith

theorem mem_closure {ι : Type} [Finite ι] {Y : Ω.Sub ι} (y : V.field Y) : (j.frames (fibre V i)).finiteHeightClass.closure (j.emb Y) := by
  have unit {Y : Ω.Sub Unit} (y : V.field Y) : (j.frames (fibre V i)).finiteHeightClass.closure (j.emb Y) := Class.closure_iff.2 fun ε e => by
    obtain ⟨γ, g, g1, g2⟩ := exists_small ((small (ε := 1 / 2) id).and (small (ε := ε / 2) fun γ => γ * γ + 18 * γ))
    obtain ⟨M, m, d⟩ := Degrees.dense.exists_dist_lt ((V.height i).emb Y) (mul_pos g g)
    obtain ⟨x, x0, big⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.atTop_mul_const (half_pos e)).eventually_gt_atTop (ht M))).exists
    have up := j.tilt_le i y m x0.le x0 g (g1.trans_lt one_half_lt_one)
    generalize j.frames (fibre V i) = 𝓐 at up ⊢
    obtain ⟨X, le⟩ := 𝓐.exists_le x0.le x0 (j.emb Y)
    refine ⟨X, ⟨_, le⟩, lt_of_mul_lt_mul_left ?_ x0.le⟩
    have a := rk_le_rk_add_excess ((V.height i).emb Y) M
    rw [dist_eq_excess_add_excess] at d ⊢
    have b : exc M ((V.height i).emb Y) / γ ≤ γ := (div_le_iff₀ g).2 (by linarith [exc_nonneg ((V.height i).emb Y) M])
    rw [(V.height i).emb.rk_eq y] at a
    rw [id] at big
    linear_combination (𝓐.gauge x0.le x0).nonneg X + le x0.le x0 + up + big + x * (a + d.le + exc_nonneg M ((V.height i).emb Y) + 2 * b + g2)
  cases isEmpty_or_nonempty ι
  · rw [show j.emb Y = ⊤ by ext x; simp [Subsingleton.elim x 0]]; exact Class.top _
  obtain ⟨Φ, p, c, S, o, o'⟩ := V.exists_indep_packing ι Y
  have f := V.le c
  have h := unit (Class.pack _ f y)
  rw [Change.emb_pack j.emb f y] at h
  exact mem_of_pack (Change.isPacking_emb j.emb f p) (Class.le_closure _ ⟨0, Frames.le_const _ (j.const c)⟩) (On.indep_compl (j.emb.on y o) (j.emb.on f o')) h

end

theorem agrees [World Ω'] {k : SubField Ω'} [Plenty k] (j : Ext V.const V.field k) (H : (j.frames (fibre V i)).Computes) (σ : SitedFieldEmbedding Ω' Ω)
    (m : ∀ ⦃ι : Type⦄ [Finite ι] (X : Ω'.Sub ι), V.field (σ X)) (inv : ∀ X : Ω'.Sub Unit, j.emb (σ X) = X) (const : ∀ X : Ω'.Sub Unit, k X → V.const (σ X))
    (u0 : 0 ≤ u) (x0 : 0 < x) (Y : Ω'.Sub Unit) : letI e := (V.height i).emb
    (Bdl Y → Bdl (e (σ Y)) ∧ ht (e (σ Y)) = ht Y) ∧ (j.frames (fibre V i)).tilt u x Y ≤ skewHt u x (e (σ Y)) := by
  have r : V.const.Rich := ⟨V.packings, V.swaps.mono le_rfl V.le⟩
  obtain ⟨e, he⟩ : ∃ e : SitedFieldEmbedding Ω' (V.height i).L, ∀ X : Ω'.Sub Unit, (V.height i).emb (σ X) = e X := ⟨(V.height i).emb.after σ m, fun _ => rfl⟩
  have up {X : Ω'.Sub Unit} {M u x} (b : Bdl M) (l : M ≤ e X) (u0 : 0 ≤ u) (x0 : 0 < x) : (j.frames (fibre V i)).tilt u x X ≤ ht M + x * (rk X - rk M) := by
    simpa only [inv, σ.rk_eq] using j.tilt_le_of_le i (m X) b (he X ▸ l) u0 x0
  have same {X : Ω'.Sub Unit} (b : Bdl X) (c : Bdl (e X)) : ht (e X) = ht X := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε ε0 => ?_) (H.2 fun _ _ p q => by simpa using up c le_rfl p q).2
    have d : 0 < ε / 3 := by positivity
    obtain ⟨x, x0, a₀, a₁⟩ := ((eventually_gt_atTop 0).and <| (((tendsto_h0 ⟨c, Class.top _, le_top⟩).comp tendsto_neg_atTop_atBot).eventually_le_const d).and
      ((tendsto_h1 (subquotient_bot_of_bdl c)).eventually_le_const d)).exists
    have := good_neBot V i x0
    have := ge_of_tendsto (x := good _ x) (b := x * (1 - rk X) + ht (e X) - ε) (j.cost_tendsto_tilt_frameExtension (fibre V i) (m X) x0.le x0) <|
      (good_lower x0 (m X) c x0.le le_rfl d).mono fun P lo => by
        obtain ⟨S, s, eq⟩ := P.exists_sections V.const (add_pos x0 x0).le (σ X)
        specialize lo S s
        rw [he, dist_self, e.rk_eq] at lo
        rw [pow_unit] at eq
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
    have := good_neBot V i x0
    obtain ⟨P, a, ⟨R, o, o'⟩, ⟨B, bB, -, near, -, -, -, hB, -⟩, C, c, gen⟩ := ((isFrame _ _).mem.and <| (good_indep _ _ (σ X)).and <|
      (good_moved (V.height i) x0 (m X) ⊥ d).and (eventually_map.1 (H.generates b g v0 (lt_add_one v) d))).exists
    have fC := Class.sup _ (m C) a; have fX := Class.sup _ (m X) a
    rw [j.pad_r a, j.pad_A a, pow_unit, ← inv C, ← inv X, ← j.emb.map_sup (m C) a, ← j.emb.map_sup (m X) a, j.emb.dist_eq fC fX,
      ← (V.height i).emb.dist_eq fC fX, (V.height i).emb.map_sup (m C) a] at gen
    have n := (V.height i).neutral (const C c)
    have t := tiltHt_le l (Bdl.sup n.1 bB) ((V.height i).emb (σ X ⊔ P.A))
    grw [dist_triangle _ ((V.height i).emb (σ C) ⊔ (V.height i).emb P.A), gen, dist_sup_sup, dist_self, near, ht_sup_le n.1 bB, n.2, hB] at t
    have raw {A} (a : V.field A) : (sys ⊤ A).rank * (V.height i).tilt (sys ⊤ A) Λ = tiltHt Λ ((V.height i).emb A) := by
      simpa only [Sys.rank_sys, PHom.map_top, top_inf_eq] using (V.height i).excess_mul_tilt_eq_tiltHt V.const.top a l
    rw [← he, ← raw (m X)]
    obtain z | z := (sys ⊤ (σ X)).rank_nonneg.eq_or_lt
    · rw [← z, zero_mul]; positivity
    have oX : (sys ⊤ (σ X)).Over V.const V.field := ⟨by simp, by simpa using m X, z⟩
    have oP : (sys ⊤ P.A).Over V.const V.field := by simp [a, P.rk_lt]
    have h4 := (V.height i).tilt_incl r (Sys.incl_mul r V.swaps _ oP) oX (oX.mul oP) l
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
  have keeps : KeepsSlopes Unit e.toEmb := H.keepsSlopes e bdl bdl fun {X v} b v0 g => slopesGe_zero.2 fun M c _ l => by
    have := le_of_tendsto' (H.tendsto_ht b) fun n => (H.nth_le b g v0 n).trans (up c l n.cast_nonneg v0)
    rw [(bdl b).2, e.rk_eq]; linarith
  rw [he]
  refine ⟨bdl, le_skewHt fun B b => ?_⟩
  revert Y
  exact le_of_le_on_bundle (fun Y y => keeps.le_skew b y u0 x0.le fun X c => H.le_add c u0 x0 Y) (((j.frames (fibre V i)).gauge u0 x0).continuous u0 x0.le)

end Ext

theorem count (y : V.field Y) (u0 : 0 ≤ u) (x0 : 0 < x) : letI e := (V.height i).emb
    Tendsto (fun P : Pad Ω => P.cost V.const (x + u) Y) (good (V.height i) x) (𝓝 (x * (1 - rk Y) + skewHt u x (e Y))) ∧
      ∃ X, V.field X ∧ Bdl (e X) ∧ ht (e X) + u * exc X Y + x * exc Y X ≤ skewHt u x (e Y) := by
  have := plenty V.le V.packings V.swaps
  let j := Ext.toLin ⟨.refl _, V.le, id, fun _ _ _ => rfl⟩ V.le fun _ _ _ => id
  have inv {ι : Type} [Finite ι] (X : V.field.lin.Sub ι) : j.emb (V.field.incl X) = X := V.field.toLin_incl X
  let := (j.frames (fibre V i)).world fun ι _ X => inv X ▸ j.mem_closure i (V.field.incl_mem X)
  have H : (j.frames (fibre V i)).Computes := Frames.height_le_iff _
  have main := j.agrees i H V.field.incl (fun _ _ => V.field.incl_mem) inv (fun _ => id) u0 x0
  obtain ⟨Y, rfl⟩ := V.field.exists_incl y
  obtain ⟨X, b, best⟩ := Frames.Computes.exists_tilt H u0 x0 Y
  obtain ⟨c, eq⟩ := (main X).1 b
  have f := V.field.incl_mem X
  refine ⟨?_, _, f, c, by simpa only [eq, Emb.excess_hom_eq] using best.trans (main Y).2⟩
  suffices h : skewHt u x ((V.height i).emb (V.field.incl Y)) = (j.frames (fibre V i)).tilt u x (j.emb (V.field.incl Y)) from h ▸ j.cost_tendsto_tilt_frameExtension (fibre V i) y u0 x0
  rw [inv]
  exact le_antisymm ((skewHt_le u0 x0.le c _).trans (by simpa only [eq, (V.height i).emb.exc_apply_apply f y, (V.height i).emb.exc_apply_apply y f, Emb.excess_hom_eq] using best)) (main Y).2

end RankTwoForms.Slopes
