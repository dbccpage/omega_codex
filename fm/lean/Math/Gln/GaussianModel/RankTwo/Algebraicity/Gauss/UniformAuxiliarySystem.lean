import Gln.GaussianModel.RankTwo.Algebraicity.Gauss.StableLoads
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.CostMonotonicity

noncomputable section
namespace RankTwoForms.Algebraicity₂.Gauss
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Lin.Sub Filter Topology

variable {F : Ground} {ι : Type} [Finite ι] {Λ ε : ℝ} {a : Fin 2 → ℝ} {X : Sys (Fun F.k)}

theorem hull_eq_box {B} (x : F.S.Fixed X) (b : F.S.V.family.Box B a) (p : ∀ i, 0 < a i) (l : 0 ≤ Λ) : F.S.V.hull X a Λ = F.S.V.family.hull (B * fun _ => X) Λ := by
  rw [← Variety.hullAt_family, (Variety.modest x.isOver).hullAt_eq b p l]

theorem cost_exists_system_bound_hull_sub_hull {R : (Fun F.k).Sub ι} (r : F.S.V.field R) : ∃ Z : Sys (Fun F.k), Z.Over F.S.V.const F.S.V.field ∧ ∃ C ≥ 0,
    ∀ {A : Ground} (f : F.Hom A) (b g) {M : Sys _} {Λ}, M.Over A.S.V.const ⊤ → 0 ≤ Λ →
      Change.cost A.S.V.const M Λ ((Fun.const _ b ⊓ Fun.map f.emb R).map g) ≤ C * ((lift f Z * M).hull A.S.V.const Λ - M.hull A.S.V.const Λ) := by
  obtain ⟨Φ, q, k, i⟩ := F.S.V.exists_indep_packing (ι ⊕ Unit) (R.prod (⊥ : (Fun F.k).Sub Unit))
  have r' : F.S.V.field (R.prod (⊥ : (Fun F.k).Sub Unit)) := by in_class
  have key {A : Ground} (f : F.Hom A) (b g) {M : Sys _} {Λ} (m : M.Over A.S.V.const ⊤) (l : 0 ≤ Λ) :
      Change.cost A.S.V.const M Λ ((Fun.const _ b ⊓ Fun.map f.emb R).map g) ≤ Nat.card (ι ⊕ Unit) * Change.cost A.S.V.const M Λ (Fun.map f.emb (pack Φ (R.prod ⊥))) := by
    obtain ⟨e, eq⟩ := f.change
    have h := (Change.cost_isMultiplicativeRankFunctional₂ m l).le_pack (Y := e (R.prod (⊥ : (Fun F.k).Sub Unit))) (.trans ⟨(relOfMat .inl).relSymm, Class.relSymm _ (by simp), by ext; simp [r]⟩
      ((Change.reaches_inf (A.S.const_eq ▸ SitedFieldEmbedding.range_self _ b) (e R)).trans (Change.reaches_map g _))) trivial
      (Change.isPacking_emb e.toPartialFieldEmb (F.S.V.le k) q) (e.const k) (e.toPPoint.indep r' (F.S.V.le k) i)
    rwa [← Change.emb_pack _ (F.S.V.le k) r', inf_comm, eq] at h
  have z := Class.pack _ (F.S.V.le k) r'
  generalize pack Φ _ = Z at z key
  simp only [Change.cost.eq_1 _ _ _ (Fun.map _ Z), excess_top_left, Emb.rk_eq, ← mul_assoc] at key
  obtain h | h := (rk_le_one Z).eq_or_lt
  · exact ⟨1, .one, 0, le_rfl, fun f b g _ _ m l => by simpa [h] using key f b g m l⟩
  exact ⟨_, over_quot z h, Nat.card (ι ⊕ Unit) * (1 - rk Z), by have := sub_pos.2 h; positivity, fun f b g _ _ m l => by simpa using key f b g m l⟩

theorem exists_near_hull {R : (Fun F.k).Sub ι} {w : ℝ} (x : X.Over F.S.V.const F.S.V.field) (r : F.S.V.field R) (g) (p : ∀ i, 0 < a i) (l : 0 ≤ Λ) (e : 0 < ε) (w0 : 0 < w) :
    ∃ T : Sys (Fun F.k), T.Over F.S.V.const F.S.V.field ∧ ∃ κ > 0, ∀ (A : Ground) (f : F.Hom A) (b), letI Y := (Fun.const _ b ⊓ Fun.map f.emb R).map g
      w ≤ 1 - rk Y → |(lift f T * (lift f X * sys ⊤ Y)).hull A.S.V.const (Λ * κ) / κ - A.S.V.hull (lift f X * sys ⊤ Y) a Λ| < ε := by
  obtain ⟨Z, z, C, c0, cost⟩ := cost_exists_system_bound_hull_sub_hull r
  obtain ⟨B, box⟩ := F.S.V.family.exists_box (a := 1) (by simp)
  obtain ⟨T, κ, t, s, fits⟩ := Varieties.exists_fits (fun _ : Unit => Variety.modest (x.mul z)) box p
  have u := t.unit_pos
  by_contra! bad
  obtain ⟨A, f, b, bad⟩ := choose_ground (Eventually.mono t.box.even.over fun n o => bad _ o _ (u n))
  let 𝓖 := family A
  let Y (n) := (Fun.const _ (b n) ⊓ Fun.map (f n).emb R).map g
  let c := changes f
  replace fits := c.fits t.box.even.over (Variety.modest (x.mul z)).over box.even.over u (fits ())
  rw [show (c.sys fun _ => X * Z) = (fun n => lift (f n) X) * fun n => lift (f n) Z by ext; simp [c, lift_mul _ x z], ← mul_assoc] at fits
  replace t := c.isPad t s
  replace box := c.box box
  have ox : 𝓖.Over fun n => lift (f n) X := .of_forall fun _ => over_lift _ x
  have oz : 𝓖.Over fun n => lift (f n) Z := .of_forall fun _ => over_lift _ z
  have oy : 𝓖.Over fun n => sys ⊤ (Y n) := bad.mono fun n h =>
    over_quot ((f n).change.field_eq ▸ Class.map _ (Class.inf _ (F.S.fieldOver_const _) (Surf.fieldOver_map r))) (sub_pos.1 (w0.trans_le h.1))
  have ot := t.box.even.over
  have new : 𝓖.Fits (c.sys B) (c.sys T * ((fun n => lift (f n) X) * fun n => sys ⊤ (Y n))) κ := fun η e => by
    rw [← mul_assoc]
    have om m := (ot.mul ox).mul (box.even.over.pow m)
    obtain l | l := le_total 1 η
    · exact .of_forall fun m => (hullIn_le (((ot.mul ox).mul oy).mul (box.even.over.pow m)) u (by positivity)).trans
        ((div_le_self (sq_nonneg _) l).trans (le_mul_of_one_le_left (sq_nonneg _) (by linarith)))
    obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e (C / w + 1)
    have cw := div_nonneg c0 w0.le
    refine (fits δ d).mono fun m few => ?_
    rw [mul_right_comm _ _ (c.sys B ^ m), mul_comm (_ * c.sys B ^ m)] at few ⊢
    have L : 0 ≤ m ^ 2 / η := by positivity
    have lim {Y} (y : 𝓖.Over Y) := tendsto_hullIn y u L
    have key := le_of_tendsto_of_tendsto ((lim (oy.mul (om m))).sub (lim (om m))) (((lim (oz.mul (om m))).sub (lim (om m))).const_mul (C / w)) <| by
      filter_upwards [om m, oy, bad] with n o y h
      have k := cost (f n) (b n) g o.top (mul_nonneg L (u n).le)
      rw [Change.cost, excess_top_left] at k
      simp only [← sub_div, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (u n).le
      rw [div_mul_eq_mul_div C, le_div_iff₀' w0]
      exact (mul_le_mul_of_nonneg_right h.1 (sub_nonneg.2 ((Sys.hull_le_mul (A n).S.rich o.source y (mul_nonneg L (u n).le)).trans_eq (congrArg (Sys.hull · _ _) (mul_comm ..))))).trans k
    have hi := (hullIn_mono (oz.mul (om m)) u L (by gcongr; nlinarith)).trans few
    have lo := (t.hullIn_box_pow box m).ge.trans ((hullIn_le_mul (ot.mul (box.even.over.pow m)) ox u (sq_nonneg _)).trans_eq (by rw [mul_right_comm]))
    have mid := hullIn_le_mul (om m) oz u L
    rw [mul_comm (_ * c.sys B ^ m)] at mid
    linear_combination key + mid + hi + C / w * (hi + lo + hullIn_mono (om m) u (sq_nonneg (m : ℝ)) (le_div_self (sq_nonneg _) e l)) + (m : ℝ) ^ 2 * small.le
  have lim := (tendsto_hullIn (ot.mul (ox.mul oy)) u l).sub (Volume.tendsto_term_hull (ox.mul oy) p l)
  rw [new.hullIn_eq_hullAt t box (ox.mul oy) (C := (X.rank * w)⁻¹) (bad.mono fun n h => (Sys.size_le_one _).trans <| by
    rw [one_le_inv_mul₀ (mul_pos x.pos w0), Pi.mul_apply, Sys.rank_mul, lift_eq, Sys.rank_map _ le_top x.top, Sys.rank_sys, excess_top_left]
    exact mul_le_mul_of_nonneg_left h.1 x.pos.le) l, sub_self] at lim
  obtain ⟨n, h, k⟩ := (bad.and (Metric.tendsto_nhds.1 lim ε e)).exists
  exact h.2.not_gt (by simpa [c, 𝓖] using! k)

theorem exists_uniform_pad {R : (Fun F.k).Sub ι} (x : X.Over F.S.V.const F.S.V.field) (r : F.S.V.field R) (g) (p : ∀ i, 0 < a i) (l : 0 < Λ) (e : 0 < ε) :
    ∃ (T : Sys _) (κ : ℝ), T.Over F.S.V.const F.S.V.field ∧ 0 < κ ∧ 1 ≤ Λ * κ ∧ ∀ {A : Ground} (f : F.Hom A) (b), letI Y := (Fun.const _ b ⊓ Fun.map f.emb R).map g
      |load (lift f T) (Λ * κ) Y / κ - stable f X a Λ Y| ≤ ε := by
  obtain ⟨T, t, κ, k, h⟩ := exists_near_hull x r g p l.le e (div_pos e l)
  refine ⟨T * X, max κ Λ⁻¹, t.mul x, by positivity, (inv_le_iff_one_le_mul₀' l).1 (le_max_right ..), fun {A} f b => ?_⟩
  have y : A.S.V.field ((Fun.const _ b ⊓ Fun.map f.emb R).map g) := f.change.field_eq ▸ Class.map _ (Class.inf _ (F.S.fieldOver_const _) (Surf.fieldOver_map r))
  specialize h A f b
  generalize (Fun.const _ b ⊓ Fun.map f.emb R).map g = Y at *
  rw [load, stable, mul_div_assoc, ← mul_sub, abs_mul, lift_mul f t x, mul_assoc, ← A.S.const_eq, abs_of_nonneg (sub_nonneg.2 (rk_le_one Y))]
  obtain z | z := (rk_le_one Y).eq_or_lt
  · simp [z, e.le]
  have o := (over_lift f x).mul (over_quot y z)
  have o' := (over_lift f t).mul o
  generalize lift f T * _ = M at *
  rw [show M.hull A.S.V.const (Λ * max κ Λ⁻¹) / max κ Λ⁻¹ = M.hull A.S.V.const (Λ * κ) / κ by
    obtain c | c := le_total Λ⁻¹ κ
    · rw [max_eq_left c]
    rw [max_eq_right c, Sys.hull, Sys.hull, unnormalisedHull_of_le_one o'.source (by positivity) mul_inv_le_one, unnormalisedHull_of_le_one o'.source (by positivity) (by grw [c]; exact mul_inv_le_one)]
    field_simp]
  obtain c | c := le_total (ε / Λ) (1 - rk Y)
  · exact (mul_le_of_le_one_left (abs_nonneg _) (by simp)).trans (h c).le
  obtain ⟨_, m⟩ := (Volume.term_hull_mem (Variety.modest o).over p l.le).exists
  simp only [Variety.family_unit, mul_one, one_pow, div_one] at m
  exact (mul_le_mul c (abs_sub_le_of_nonneg_of_le (div_nonneg (Sys.hull_nonneg (by positivity)) k.le) ((div_le_iff₀ k).2 (Sys.hull_le o'.source (by positivity))) m.1 m.2)
    (abs_nonneg _) (by positivity)).trans_eq (by field)

end RankTwoForms.Algebraicity₂.Gauss
