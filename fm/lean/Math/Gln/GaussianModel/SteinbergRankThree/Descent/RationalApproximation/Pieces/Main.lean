import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Pieces.Powers
import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.FullSystems.Lemmas

noncomputable section
namespace SteinbergRankThree.Descent.Pieces
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties RankTwoForms Filter Topology

variable {K F : RankTwoForms.Ground} {e : K.Hom F} {c : ℝ} {D : F.S.Prim}

theorem length_eq_zero {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {ξ : 𝓕.Cl} (n : Nef ξ)
    (d : 𝓕.dot 𝓕.rulings ξ ≤ 2 * c) (v : 𝓕.vol ξ = c ^ 2) : ‖ξ - c • 𝓕.rulings‖ = 0 := by
  rw [vol_eq_dot] at v
  have eq : 𝓕.dot 𝓕.rulings ξ = 2 * c := d.antisymm (le_of_sq_le_sq (by linarith [two_mul_dot_self_le ξ]) n.total_nonneg)
  rw [← sq_eq_zero_iff, length_sq]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, OnSurface.dot_comm ξ 𝓕.rulings, eq, dot_rulings_self]
  linarith

theorem exists_pieces (a : Walled e (fun _ => c, D)) (b : Walled e (fun _ => c, -D)) (big : ‖D‖ < c) :
    ∃ (u : ℕ → ℕ) (N : ℕ → _) (R A : ℕ → _) (Y Z : _), letI 𝓕 := F.S.V.family.scale u; letI 𝓖 := K.S.V.family.scale u
      letI X (n) := sys (N n) (Fun.map e.emb (A n)); letI P (n) := sys (R n) (A n)
      Tendsto u (hyperfilter ℕ) atTop ∧ (∀ n, F.S.V.const (N n) ∧ K.S.V.const (R n) ∧ K.S.V.field (A n) ∧ N n ≤ Fun.map e.emb (R n)) ∧
      (∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, Sparse (K.S.V.field.image (Fun.map e.emb)) (N n) (Fun.map e.emb (A n))
        (exc (N n) (Fun.map e.emb (A n)) / exc (R n) (A n)) (ε * exc (N n) (Fun.map e.emb (A n)))) ∧
      Full 𝓕 X ∧ Inverse 𝓕 X Y Z ∧ 𝓖.Rational P ∧ ∑ i, 𝓖.deg P i ≤ ∑ i, 𝓕.deg X i ∧
      ∀ W, F.S.Fixed W → 𝓕.dot (𝓕.cls fun n => W ^ u n) (𝓕.cls X) = Surf.dot (F.S.cls W) (fun _ => c, D) := by
  have c0 := (norm_nonneg D).trans_lt big
  have v0 : 0 < c ^ 2 - ‖D‖ ^ 2 := sub_pos.2 (by gcongr)
  have e0 (m : ℕ) : 0 < 1 / (m + 1 : ℝ) := Nat.one_div_pos_of_nat
  have zero := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Nat.hyperfilter_le_atTop
  choose u gt V W sv sw stage using fun m => exists_stage a b big (e0 m) m
  have p m : 0 < u m := (gt m).pos
  have top := (tendsto_atTop_mono (fun m => (gt m).le) tendsto_id).mono_left Nat.hyperfilter_le_atTop
  replace sv := shows_of_ripe_of_tendsto_zero sv p zero
  replace sw := shows_of_ripe_of_tendsto_zero sw p zero
  obtain ⟨X, Z, P, σ, τ, tσ, τ1, x, ⟨z, dz⟩, ⟨r, dr⟩, hx, hz, term⟩ := exists_diagonal p e0 zero (sq_nonneg _) fun m => (stage m).some
  choose σ0 sub share s E lies dense small using term
  choose N R A n cr fa le eX eP sparse using lies
  let 𝓕 := F.S.V.family.scale u
  have rv := sv.1.rational
  have ry := sw.1.rational
  obtain ⟨full, vol⟩ := full_of_hull z (by positivity) (z.vol_le_sq dz) hz
  rw [Fin.sum_univ_two] at dz
  have box : BoxLike 𝓕 Z := ⟨full, ((Cycles.vol_cls_le z).trans_eq (Fin.prod_univ_two _)).antisymm (by
    rw [vol]; nlinarith [sq_nonneg (𝓕.deg Z 0 - 𝓕.deg Z 1), 𝓕.deg_nonneg Z 0, 𝓕.deg_nonneg Z 1])⟩
  have cz := length_eq_zero (.cls Z) ((dot_rulings_cls z).trans_le dz) vol
  have cw := length_eq_zero (𝓕 := 𝓕) (c := 2 * c) (.add (.cls V) (.cls W))
    (by rw [map_add, dot_rulings_cls rv, dot_rulings_cls ry]; simp only [sv.deg_eq p, sw.deg_eq p]; linarith) <| by
      simp only [𝓕, vol_eq_dot, map_add, LinearMap.add_apply, sv.dot_eq sv p, sv.dot_eq sw p, sw.dot_eq sv p, sw.dot_eq sw p]
      simp [Surf.dot]; ring
  have vv : 𝓕.vol (𝓕.cls V) = c ^ 2 - ‖D‖ ^ 2 := by rw [vol_eq_dot, sv.dot_eq sv p, Surf.dot_self]; ring
  obtain ⟨ρ, -, tρ⟩ := exists_limit (f := fun m => (X m * W m).rank / (Z m).rank)
    (.of_forall fun m => ⟨div_nonneg (Sys.rank_nonneg _) (Sys.rank_nonneg _), div_le_one_of_le₀ (sub m).rank_le (Sys.rank_nonneg _)⟩)
  have τρ : τ ≤ ρ := le_of_tendsto_of_tendsto tσ tρ (z.over.mono fun m o => (le_div_iff₀ o.pos).2 (share m))
  obtain ⟨fx, inv, c₁, c₂⟩ := box.colon x ry (.of_forall sub) tρ (.cls V)
    (fun ξ _ => ((dot_eq_of_length cz ξ).trans (dot_eq_of_length cw ξ).symm).le) (vv ▸ v0) (sq_nonneg (2 * c))
    (vv ▸ hx.trans (mul_le_mul_of_nonneg_right τρ (hull_nonneg x (sq_nonneg _))))
  obtain rfl : τ = 1 := by
    have := ((fx.hull (sq_nonneg (2 * c))).trans_le (min_le_left ..)).trans ((Full.vol_mono (.cls _) (.cls _) c₁).trans_eq vv)
    exact τ1.2.antisymm ((le_mul_iff_one_le_left v0).1 (hx.trans (mul_le_mul_of_nonneg_left this τ1.1)))
  obtain rfl := funext eX
  obtain rfl := funext eP
  refine ⟨u, N, R, A, _, Z, top, fun m => ⟨n m, cr m, fa m, le m⟩, fun ε z => ?_, fx, inv, r, dr.trans_eq ?_,
    fun Y y => (c₁.dot_eq c₂ _).trans ((shows_pow y p top).dot_eq sv p)⟩
  · filter_upwards [(zero.div tσ one_ne_zero).eventually_le_const (u := ε) (by simpa), r.over,
      (((zero.add_const 1).div tσ one_ne_zero).sub_const 1).eventually_le_const (u := ε) (by simpa)] with m h₁ o h₂
    have d := dense m; have k := small m; have r0 := o.pos
    simp only [Sys.rank_sys, Pi.div_apply] at d k r0 h₁ h₂
    rw [← le_div_iff₀' (σ0 m)] at d k
    have x0 := exc_nonneg (N m) (Fun.map e.emb (A m))
    refine (sparse m).lower ⟨_, K.S.V.le (cr m), rfl⟩ ⟨_, fa m, rfl⟩ (le m) (by positivity) (by linear_combination k + mul_le_mul_of_nonneg_right h₁ x0) ?_
    rw [(Fun.map e.emb).excess_hom_eq, sub_mul, div_mul_cancel₀ _ r0.ne']
    linear_combination d + k + mul_le_mul_of_nonneg_right h₂ x0
  · rw [Fin.sum_univ_two, ← dot_rulings_cls fx.rational, c₁.dot_eq c₂, dot_rulings_cls rv, sv.deg_eq p, sv.deg_eq p, two_mul]

end SteinbergRankThree.Descent.Pieces
