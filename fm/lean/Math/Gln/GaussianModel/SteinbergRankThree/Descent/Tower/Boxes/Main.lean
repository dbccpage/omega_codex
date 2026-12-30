import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Boxes.SkewPowerBlock
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Boxes.ProductGrowth.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Boxes.Ideal.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Boxes.NearlyConstantJets.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Boxes.TameQuotient.Main
import Gln.GaussianModel.SteinbergRankThree.Surface.Uniqueness.Product
import Gln.GaussianModel.RankTwo.Multipliers.Tails.RigidSum

noncomputable section
namespace SteinbergRankThree.Descent.Tower.Boxes
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Hodge Hodge.Variety
open RankTwoForms (Fun)
variable {G : HaarGroup} {B : Base G} (R : B.Ruling) {L : RankTwoForms.Ground} {γ ε : ℝ} {C A K : B.Ω.Sub Unit} {T : Frame B.Ω G B.P} {α : Profile G} {a : Fin 2}

theorem exists_emb (f : R.ground.Hom L) (u n) :
    ∃ e : PartialFieldEmb B.v.field (Fun L.k), ∀ {N A}, B.v.field N → B.v.field A → R.lift f u (sys N A) n = sys (e N) (e A) := by
  let φ := R.flow.fn (Real.log (u n))
  refine ⟨((Fun.map f.emb).toPartialFieldEmb ⊤).comp (R.emb.comp φ.emb fun _ _ _ => φ.field) fun _ _ _ _ => trivial, fun {N A} x y => ?_⟩
  change (Fun.map f.emb).sysMap (((sys N A).map φ.emb.toPPoint).map R.emb.toPPoint) = _
  rw [Sys.map_sys _ x y, Sys.map_sys _ (by exact φ.field x) (by exact φ.field y), SitedFieldEmbedding.sysMap_sys]; rfl

theorem lift_quot (c : B.v.field C) (k : B.v.field K) (a : B.v.field A) (le : K ≤ A) (f : R.ground.Hom L) (u n) :
    Maass.Cut.IsQuot (R.lift f u (sys C A) n) (R.lift f u (sys C K) n) ∧ (R.lift f u (sys C K) n).rank = exc C K ∧
      (R.lift f u (sys C A) n).rank = exc C A ∧ (R.lift f u (sys C A) n).size = rk C := by
  obtain ⟨e, h⟩ := exists_emb R f u n
  simp only [h c k, h c a, Sys.rank_sys, Sys.size_sys]
  exact ⟨⟨_, _, _, inf_le_of_right_le (excess_eq_zero₂.1 ((e.exc_apply_apply k a).trans (excess_eq_zero₂.2 le))), rfl, rfl⟩, e.exc_apply_apply c k, e.exc_apply_apply c a, e.rk_eq c⟩

variable (a γ T C α) in
structure Good : Prop where
  fits : B.v.tower.Fits T α
  small : B.S.nhd ∈ 𝓝ˢ (tsupport α)
  wide : B.S.bound * α.peak < T.width
  peak : α.peak ≤ γ
  share : (1 - γ) * exc T.space (T.K B.v.pt α) ≤ exc C (T.K B.v.pt α)
  pad (i) : R.N i ⬝ B.V.cls (sys T.space (T.K B.v.pt α)) ≤ 1 + 2 * γ
  skew : R.N a ⬝ B.V.cls (sys C (T.K B.v.pt α)) ≤ 2 * γ
  long : 1 ≤ R.N (1 - a) ⬝ B.V.cls (sys C (T.K B.v.pt α))
  quot (A : B.Ω.Sub Unit) : T.K B.v.pt α ≤ A → B.V.Finite (sys T.space A) → exc T.space (T.K B.v.pt α) ≤ 2 * exc T.space A →
    R.N a ⬝ B.V.chern (sys C A) + exc T.space A ≤ R.N a ⬝ B.V.chern (sys T.space A) + γ * exc T.space (T.K B.v.pt α)

theorem exists_good (a) (g : 0 < γ) : ∃ T : Frame B.Ω G B.P, T.width = 1 + γ ∧ ∃ C ≤ T.space, B.v.const C ∧ ∀ᶠ α in thin G, Good R γ C T α a := by
  obtain ⟨ε, e, small⟩ := Degree.exists_small (b := 0) (fun ε => max (ε - γ) (max (‖R.N a‖ * ε - γ) (‖R.N (1 - a)‖ * ε - γ))) (by simpa)
  simp only [max_lt_iff, sub_neg] at small
  obtain ⟨T, m, w, C, le, c, h⟩ := R.exists_ideal a g e one_pos
  have deg (i) : R.N i ⬝ B.H = 1 := (Hodge.dot_comm ..).trans (R.isNull i).degree
  have pad (i) := (((continuous_const (y := R.N i)).hodgeDot continuous_id).tendsto _).comp (B.v.tower.tendsto_pad m)
  refine ⟨T, w, C, le, c, ?_⟩
  filter_upwards [h, Level.thin_bot ▸ B.v.tower.thin_fits m, tendsto_peak_thin.eventually_le_const g,
    Level.thin_bot ▸ (⊥ : Level G).thin_support (nhdsSet_singleton.le (interior_mem_nhds.2 B.S.nhd_mem)),
    (tendsto_peak_thin.const_mul B.S.bound).eventually_lt_const (u := T.width) (by simpa using T.width_pos),
    Level.thin_bot ▸ eventually_all.2 fun i => (pad i).eventually_le_const (u := 1 + 2 * γ) (by rw [id, dot_smul, show _ ⬝ B.v.tower.H = _ from deg i]; linarith)]
    with α ⟨share, near, quot, _⟩ fits peak supp wide pad
  have near (i) := abs_le.1 ((abs_dot_le (R.N i) _).trans (mul_le_mul_of_nonneg_left near (norm_nonneg _)))
  simp only [dot_sub, dot_add, dot_smul, deg] at near
  have cross : R.N (1 - a) ⬝ R.N a = 1 := by fin_cases a; exacts [(Hodge.dot_comm ..).trans R.N_dot, R.N_dot]
  have r := exc_nonneg T.space (T.K B.v.pt α)
  exact ⟨fits, subset_interior_iff_mem_nhdsSet.1 supp, wide, peak, by grw [← share, small.1], pad, by linarith [(near a).2, (R.isNull a).null],
    by linarith [(near (1 - a)).1], fun A l x k => (quot A l x k).trans (by grw [small.1])⟩

variable {R} in
theorem Good.deg_le (h : Good R γ C T α a) (g0 : 0 ≤ γ) (g1 : γ ≤ 1 / 4) (c : B.v.const C) (le : C ≤ T.space) (ge : T.K B.v.pt α ≤ A)
    (x : B.V.Finite (sys T.space A)) (near : exc A (T.K B.v.pt α) ≤ γ * exc T.space (T.K B.v.pt α))
    (ht : ∀ i, R.N i ⬝ B.V.chern (sys T.space A) ≤ R.N i ⬝ B.V.chern (sys T.space (T.K B.v.pt α)) + γ * exc T.space (T.K B.v.pt α)) :
    exc T.space (T.K B.v.pt α) ≤ 2 * exc C A ∧ ∀ i, R.N (1 - i) ⬝ B.V.cls (sys C A) ≤ (Pi.single a 1 : Fin 2 → ℝ) i + 10 * γ := by
  have r := (Sys.over_sys.1 h.fits.over).2.2
  have big : (1 - 2 * γ) * exc T.space (T.K B.v.pt α) ≤ exc C A := by linarith [h.share, excess_triangle₄ C A (T.K B.v.pt α)]
  have half : exc T.space (T.K B.v.pt α) ≤ 2 * exc C A := by nlinarith
  refine ⟨half, fun i => le_of_mul_le_mul_left ?_ (show 0 < exc C A by linarith)⟩
  have q := h.quot A ge x (by grw [half, le])
  have s := (R.isNull (1 - i)).nef.dot_le (chern_add_le x c le)
  have p := mul_nonneg (exc_nonneg T.space (A ⊔ C)) ((R.isNull (1 - i)).nef.dot_nonneg (nef_cls (sys T.space (A ⊔ C))))
  simp only [chern, dot_add, dot_smul, Sys.rank_sys] at ht q s
  obtain rfl | n := eq_or_ne i a
  · rw [Pi.single_eq_same]
    linear_combination s + p + ht (1 - i) + exc T.space (T.K B.v.pt α) * h.pad (1 - i) + big + 5 * γ * half
  · rw [Pi.single_eq_of_ne n, show 1 - i = a by omega]
    linear_combination q + ht a + exc T.space (T.K B.v.pt α) * h.pad a + excess_triangle₄ T.space A (T.K B.v.pt α) + near + 5 * γ * half

theorem exists_block {s} (ample : B.v.Ample s) (e : 0 < ε) (a) : ∃ C > 0, ∃ Y ∈ s, ∀ (L : RankTwoForms.Ground) (f : R.ground.Hom L) (u : ℕ → ℕ),
    Tendsto u (hyperfilter ℕ) atTop → ∃ (w t : ℕ) (N A A' : ℕ → (Fun L.k).Sub Unit),
      RankTwoForms.Tails.IsBlock (L.scaled u) a ε C w t (fun n => sys (N n) (A n)) (fun n => sys (N n) (A' n)) ∧
        (L.scaled u).Rational (fun n => sys (N n) (A n)) ∧ A ≤ A' ∧ Steady L u (Fun.map f.emb (R.emb Y)) N A A' := by
  obtain ⟨δ, ⟨d0, d1⟩, block⟩ := exists_isBlock e
  obtain ⟨γ₁, g₁, count⟩ := R.count d0
  obtain ⟨γ, g0, gd, gc⟩ : ∃ γ > 0, 10 * γ ≤ δ ∧ 10 * γ ≤ γ₁ := ⟨min δ γ₁ / 10, by positivity, by simp [mul_div_cancel₀]⟩
  obtain ⟨T, w, C, le, const, good⟩ := exists_good R a g0
  obtain ⟨α, h, outside⟩ := (good.and (Uniqueness.thin_outside good)).exists
  have r := (Sys.over_sys.1 h.fits.over).2.2
  have share {φ} (k : Good R γ C T φ a) : exc T.space (T.K B.v.pt φ) ≤ 2 * exc C (T.K B.v.pt φ) := by
    nlinarith only [k.share, exc_nonneg T.space (T.K B.v.pt φ), gd, d1]
  have finite {φ} (k : Good R γ C T φ a) : B.V.Finite (sys C (T.K B.v.pt φ)) :=
    Polarised.Finite.sub k.fits.finite const le (by linarith [share k, (Sys.over_sys.1 k.fits.over).2.2])
  obtain ⟨τ, t0, c₁, p₁, tilt⟩ := R.exists_le_tilt (finite h) d0
  obtain ⟨c, c0, block⟩ := block τ t0
  obtain ⟨η, n0, small⟩ := Degree.exists_small (b := 0)
    (fun η => max (η - γ * exc T.space (T.K B.v.pt α)) (max (η - c₁) (4 * η * c - δ * exc T.space (T.K B.v.pt α)))) (by simp [g0, r, p₁, d0])
  simp only [max_lt_iff, sub_neg] at small
  obtain ⟨A, b, ge, -, x, b1, near, ht, upper⟩ := R.exists_tame h.fits.mem h.fits.fits h.small h.wide h.fits.ne_zero n0
  have near' := (le_mul_of_one_le_right (exc_nonneg ..) (one_le_pow₀ b1)).trans near
  obtain ⟨half, deg⟩ := h.deg_le g0.le (by linarith) const le ge x (by linarith) fun i => by linarith [ht i]
  have y := x.sub const le (by linarith)
  obtain ⟨m, m0, mb, block⟩ := block b b1
  obtain ⟨M, count⟩ := count m m0
  obtain ⟨M', pos, block⟩ := block M
  have unit := T.unit_pos
  obtain ⟨φ, k : Good R γ C T φ a, inside, area⟩ := outside (η / b ^ 2 / T.unit) (by positivity)
  have field := (Sys.over_sys.1 x.over).2.1
  obtain ⟨Y, mem, steady⟩ := R.exists_steady ample h.fits.mem k.fits.fits inside const le field ge m
  refine ⟨M', pos, Y, mem, fun L f u top => ?_⟩
  have lift := lift_quot R (B.v.tower.le_field (B.v.tower.const_le const)) (B.v.field_K h.fits.mem φ) field ((T.K_anti _ inside.le).trans ge) f u
  have rat := R.rational_lift (finite k) f top
  have rank : exc C (T.K B.v.pt φ) ≤ (1 + δ / m) * exc C A := by
    have layer : exc (T.K B.v.pt α) (T.K B.v.pt φ) ≤ η / b ^ 2 := (T.exc_le _ inside.le).trans ((le_div_iff₀' unit).1 (by linarith))
    have : 2 * (η / b ^ 2) ≤ δ / m * exc C A := by
      have := exc_nonneg C A
      grw [mb]; field_simp; linear_combination small.2.2.le / 2 + δ * half / 2
    linarith [excess_triangle₄ C A (T.K B.v.pt α), excess_triangle₄ C (T.K B.v.pt α) (T.K B.v.pt φ), (le_div_iff₀ (by positivity)).2 near]
  obtain ⟨w, t, block⟩ := block _ _ (L.scaled u) a _ (R.lift f u (sys C A))
    { rational := rat
      quot := .of_forall fun n => by simpa only [lift n, true_and]
      upper := upper C le const (by linarith) L f u top
      size := ⟨rk C / exc C A, .of_forall fun n => by simp [lift n, show exc C A ≠ 0 by linarith]⟩
      deg i := by rw [R.deg_lift y f top]; linarith [deg i]
      tilt := by linarith [tilt A ge y (by linarith [excess_triangle₄ C A (T.K B.v.pt α)]) L f u top a, h.long]
      count := count a T φ C k.fits (by linarith) (by linarith [k.peak]) le const (share k) (by linarith [k.skew]) L f u top }
  obtain ⟨N, K, K', e, e', steady⟩ := steady L f u top
  exact ⟨w, t, N, K, K', e ▸ e' ▸ block, e ▸ rat.pow m, steady⟩

theorem _root_.SteinbergRankThree.Descent.Base.Ruling.blocks (M : Members R.ground) (ample : B.v.Ample {Y | ∃ m, M.member m = R.emb Y}) : M.Blocks := fun ε e => by
  choose C pos Y mem h using exists_block R ample e
  choose s eq using mem
  refine ⟨max (C 0) (C 1), lt_max_of_lt_left (pos 0), s, fun L f u top a => ?_⟩
  obtain ⟨w, t, N, A, A', block, rat, le, steady⟩ := h a L f u top
  exact ⟨w, t, N, A, A', block.mono (by fin_cases a <;> simp), rat, .of_forall le, eq a ▸ steady⟩

end SteinbergRankThree.Descent.Tower.Boxes
