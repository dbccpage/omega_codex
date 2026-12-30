import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.Place
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.Centre

noncomputable section
namespace FormsAsCovers.Blur.Gauss
open Grand Grand.Mirror GaussianFoundations.Galois Maass Filter Topology Finset 𝔸
open GaussianFoundations hiding Spot red
open Far hiding res
open GaussianFoundations.Laurent (lin)
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Integers (constants)
open QuaternionForms (VField)
open FormsAsCovers.Blur.Contact (red Exact Lossless Moves IsContact halfModulus₂ mirror)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {ι : Type} [Finite ι]

section
variable {p : Nat.Primes} {𝕜 : Residue (matrices L) p}

structure Disc (x : Centre n 𝕜) (s : Spot (matrices L) p) where
  ε : Root p
  deep : s.ε.depth ≤ x.scale * ε.depth
  u : Fin n → Qbar
  mem : u ∈ linearAt x.g
  int (i) : IsIntegral ℤ (u i)

def Disc.point {x : Centre n 𝕜} {s} (D : Disc x s) : FarPoint n := ⟨x.g, x.α + D.ε.val • D.u⟩

variable (L p) in
def modelAt (k : ℕ) (s : ℝ) (x : FarPoint n) : FarModel L n := (x.model (matrices L)).scale ((p : ℕ) ^ k * s).log

omit [HasField n] in
theorem modelAt_eq (k) {s : ℝ} (z : 0 < s) (x : FarPoint n) (w : Pos) :
    modelAt L p k s x w = x.frame ((levels (matrices L)).frame ((p : ℕ) ^ k * s * (w * density x.g))).toActs w := by
  rw [modelAt, FarPoint.model_scale, Real.exp_log (mul_pos (pow_pos (Nat.cast_pos.2 p.2.pos) _) z)]

omit [HasField n] in
theorem whole_site {x : FarPoint n} (int : ∀ i, IsIntegral ℤ (x.α i)) {t} : IsLow p t → Whole (matrices L) p (x.site t)
  | ⟨N, u, m⟩ => Subring.sum_mem (whole _ p) fun i _ => RankTwoForms.Planes.Powers.mul (by
    obtain ⟨a, e, -⟩ := hasResidue_of_lattice (Pi.single i 1) u m
    obtain ⟨v, h⟩ := (Root.isUnit_add (W := matrices L) ⟨_, 1, one_ne_zero, pow_one _⟩ (a := N) (by simpa using u) 0).exists_left_inv
    have e : N * (t i : Qbar) = a := by simpa [dotProduct, Pi.single_apply] using congrArg (Rat.cast (K := Qbar)) e
    have h : (v * N : Qbar) = 1 := by simpa using congrArg Subtype.val h
    rw [← one_mul (t i : Qbar), ← h, mul_assoc, e]; exact (v * a).2) (.of_isIntegral (int i))

theorem Disc.dist_le {x : Centre n 𝕜} {s} (D : Disc x s) (θ w) {l} (low : Contact.Low p x.g l) :
    dist ((s.depth θ).red (modelAt L p s.level x.scale D.point w l)) ((s.depth θ).red (modelAt L p s.level x.scale x.1 w l)) ≤ 2 * θ * (#(vectors x.g l.1) / density x.g / w) := by
  have := θ.2; have := w.2; have := density_pos x.g; have := x.pos; have := p.2.pos
  have site : D.point.site = fun t => x.site t + D.ε.val * FarPoint.site ⟨x.g, D.u⟩ t := by
    ext; simp [FarPoint.site, point, mul_add, sum_add_distrib, mul_sum, mul_left_comm]
  simp only [modelAt_eq _ x.pos, FarPoint.frame, site]
  refine ((s.depth θ).dist_model_le _ D.ε.hasDepth (r := θ / (w * density x.g)) (by positivity) ?_ (fun t m => whole_site x.int (low t m))
    fun t m => whole_site (x := ⟨x.g, D.u⟩) D.int (low t m)).trans_eq (by ring)
  simp only [point]
  rw [RankTwoForms.Planes.Levels.scale_width _ (by positivity)]
  change θ * (_ * s.ε.depth) ≤ _
  grw [D.deep]; exact le_of_eq (by field_simp)

def both {K : Lin} (T T' : FarModel K n) : Pos ⊕ Pos → Cond n → K.Sub Unit := Sum.elim T T'

def drift (y x : Centre n 𝕜) (s : Spot (matrices L) p) (t : RankTest (Const L) (Pos ⊕ Pos) (Cond n)) (g : t.Frames → Equiv.Perm Site) (θ : Pos) : ℝ :=
  s.count θ (t.input (both (modelAt L p s.level y.scale y.1) (modelAt L p s.level x.scale x.1)) g) ((constants L).incl t.coeff) -
    rk (t.input (both (𝕜.pointModel y.1 y.scale) (𝕜.pointModel x.1 x.scale)) g ⊓ 𝕜.neutral t.coeff)

theorem tendsto_drift {l} (h : Computes l 𝕜.point) (y x : Centre n 𝕜) (t g θ) : Tendsto (drift y x · t g θ) l (𝓝 0) := by
  refine tendsto_sub_nhds_zero_iff.2 ?_
  convert h (fun k => t.input (both (modelAt L p k y.scale y.1) (modelAt L p k x.scale x.1)) g) (fun _ => (constants L).incl t.coeff) θ using 4
  · rw [show both (𝕜.pointModel y.1 y.scale) (𝕜.pointModel x.1 x.scale) = fun w l => 𝕜.lim fun k => both (modelAt L p k y.scale y.1) (modelAt L p k x.scale x.1) w l from
      funext (Sum.rec (fun _ => rfl) fun _ => rfl)]
    simp [Residue.lim, Layout.input, spread, directSumSub₂]
  · rw [ulim_const_eq_ultrapowerDiagonal]; exact (𝕜.point_udiag _).symm

end

theorem emb_eq_of_both {K K' : Lin} [Tensor K] [Complete K] [Tensor K'] [Complete K'] {j : SitedFieldEmbedding (Const L) K} {j' : SitedFieldEmbedding (Const L) K'} {S T S' T'}
    (s : IsGeneric (matrices L) j S) (t : IsGeneric (matrices L) j T) (s' : IsGeneric (matrices L) j' S') (t' : IsGeneric (matrices L) j' T')
    (same : SameCounts j (both S T) j' (both S' T')) {X Y : (Sht (matrices L) n).Sub ι} (h : s.emb X = t.emb Y) : s'.emb X = t'.emb Y := by
  refine eq_of_forall_dist_le fun ε z => ?_
  obtain ⟨e, a⟩ := Sht.exists_gap_lt X (show 0 < ε / 4 by positivity)
  obtain ⟨f, b⟩ := Sht.exists_gap_lt Y (show 0 < ε / 4 by positivity)
  have u := (e.relabel Sum.inl fun _ => id).apart_le_gap (f.relabel Sum.inr fun _ => id) j (both S T) (s.emb X)
  have v := (e.relabel Sum.inl fun _ => id).gap_le_apart (f.relabel Sum.inr fun _ => id) j' (both S' T') (s'.emb X)
  simp only [Formula.apart, Formula.rank, same _] at u v
  have : f.gap j' T' (s'.emb X) ≤ e.gap j' S' (s'.emb X) + (e.gap j S (s.emb X) + f.gap j T (s.emb X)) := v.trans (add_le_add_right u _)
  rw [s'.gap_emb, s.gap_emb, h, t.gap_emb] at this
  linarith [f.dist_le_gap j' T' (s'.emb X) (t'.emb Y), t'.gap_emb Y f]

variable {I F : Type} [VField F] {𝒰 : Ultrafilter I} {p : I → Nat.Primes} {𝕜 : ∀ i, Residue (matrices L) (p i)} {s : ∀ i, Spot (matrices L) (p i)}
  {π : Point (FieldUltrapower 𝒰 L) (lin F)} {x y : ∀ i, Centre n (𝕜 i)} {J : SitedFieldEmbedding (Const L) (lin F)}

instance (k : I → ℕ) (s : I → ℝ) (x : I → FarPoint n) (w l) : HasLim fun i => modelAt L (p i) (k i) (s i) (x i) w l :=
  .of_on (levels (matrices L)).finite.countable fun _ => (levels _).on_model

instance instHasLimUnitScaleModelMatrices (ξ : I → ℝ) (x : I → FarPoint n) (w l) : HasLim fun i => ((x i).model (matrices L)).scale (ξ i) w l :=
  .of_on (levels (matrices L)).finite.countable fun _ => (levels _).on_model

variable (s π) in
abbrev limAt (l : I → ℝ) (x : I → FarPoint n) : FarModel (lin F) n := fun w c => π (ulim 𝒰 fun i => modelAt L (p i) (s i).level (l i) (x i) w c)

namespace IsLimit
variable (Λ : IsLimit s π)
include Λ

omit [HasField n] in
theorem exists_const : ∃ J : SitedFieldEmbedding (Const L) (lin F), π.Over (.ulim 𝒰 fun _ => (constants L).incl) J ∧ Exact J := by
  have e θ {ι : Type} [Finite ι] (X Y : (Const L).Sub ι) : exc (red θ (π (ulim 𝒰 fun _ => (constants L).incl X))) (red θ (π (ulim 𝒰 fun _ => (constants L).incl Y))) = exc X Y :=
    tendsto_nhds_unique (Λ.tendsto ..) (tendsto_const_nhds.congr fun i => by
      rw [← Spot.excess_eq_excess_reduction, RankTwoForms.testAt_excess_eq_of_neutral _ _ _ ((constants L).incl_mem X) ((constants L).incl_mem Y), Emb.excess_hom_eq])
  exact ⟨(π.comp (SitedFieldEmbedding.ulim 𝒰 fun _ => (constants L).incl).toPoint).toSitedFieldEmbedding fun _ _ X Y => by simpa [exc] using (Λ.deep (e · X Y)).ge, ⟨fun _ => rfl⟩, fun θ _ _ => e θ⟩

theorem counts (o : π.Over (.ulim 𝒰 fun _ => (constants L).incl) J) (t g) (h : ∀ θ, Tendsto (fun i => drift (y i) (x i) (s i) t g θ) 𝒰 (𝓝 0)) :
    letI X := t.input (both (limAt s π (y · |>.scale) (y · |>.1)) (limAt s π (x · |>.scale) (x · |>.1))) g
    (∀ θ, (red θ).loss X (J t.coeff) = 0) ∧ rk (X ⊓ J t.coeff) = rk (t.input (both (fun w l => ulim 𝒰 fun i => (𝕜 i).pointModel (y i).1 (y i).scale w l)
      fun w l => ulim 𝒰 fun i => (𝕜 i).pointModel (x i).1 (x i).scale w l) g ⊓ SitedFieldEmbedding.ulim 𝒰 (fun i => (𝕜 i).neutral) t.coeff) := by
  let T i := both (modelAt L (p i) (s i).level (y i).scale (y i).1) (modelAt L (p i) (s i).level (x i).scale (x i).1)
  let S i := both ((𝕜 i).pointModel (y i).1 (y i).scale) ((𝕜 i).pointModel (x i).1 (x i).scale)
  have _ (w l) : HasLim (T · w l) := by cases w <;> dsimp [T, both] <;> infer_instance
  have _ (w l) : HasLim (S · w l) := by cases w <;> dsimp [S, both] <;> infer_instance
  have : HasLim fun i => t.input (T i) g := by unfold Layout.input spread directSumSub₂; infer_instance
  have : HasLim fun i => t.input (S i) g := by unfold Layout.input spread directSumSub₂; infer_instance
  rw [show both (limAt s π (y · |>.scale) (y · |>.1)) (limAt s π (x · |>.scale) (x · |>.1)) = fun w l => π (ulim 𝒰 (T · w l)) from funext (Sum.rec (fun _ => rfl) fun _ => rfl),
    show both (fun w l => ulim 𝒰 fun i => (𝕜 i).pointModel (y i).1 (y i).scale w l) (fun w l => ulim 𝒰 fun i => (𝕜 i).pointModel (x i).1 (x i).scale w l) =
      fun w l => ulim 𝒰 (S · w l) from funext (Sum.rec (fun _ => rfl) fun _ => rfl),
    show t.input _ g = π (ulim 𝒰 fun i => t.input (T i) g) by simp [Layout.input, spread, directSumSub₂],
    show t.input (fun w l => ulim 𝒰 (S · w l)) g = ulim 𝒰 fun i => t.input (S i) g by simp [Layout.input, spread, directSumSub₂], ← o.1, SitedFieldEmbedding.ultralimit_apply, SitedFieldEmbedding.ultralimit_apply, ← ultralimit_inf]
  have key θ := tendsto_nhds_unique (Λ.tendsto θ (fun i => t.input (T i) g) fun _ => (constants L).incl t.coeff) <|
    (((tendsto_rk_ultralimit 𝒰 fun i => t.input (T i) g).sub (tendsto_rk_ultralimit 𝒰 fun i => t.input (S i) g ⊓ (𝕜 i).neutral t.coeff)).sub (h θ)).congr fun i => by
      rw [excess_eq_rank_sub_rank_inf₂, Spec.rk_eq, drift, Spot.count]; ring
  have := Λ.deep key
  exact ⟨fun θ => by rw [Spec.loss_eq_exc_sub_exc, this, key, sub_self], by rw [excess_eq_rank_sub_rank_inf₂, Spec.rk_eq] at this; linarith⟩

theorem moves (h : Good 𝒰 x) (D : ∀ i, Disc (x i) (s i)) : Moves (limAt s π (x · |>.scale) (D · |>.point)) (limAt s π (x · |>.scale) (x · |>.1)) := fun θ w l => by
  have := θ.2; have := w.2
  rw [dist_eq_excess_add_excess]
  refine ge_of_tendsto (x := 𝓝[>] Contact.bulk l.1) (((tendsto_id.div_const w.1).const_mul _).mono_left inf_le_left) (eventually_nhdsWithin_of_forall fun c z =>
    le_of_tendsto ((Λ.tendsto ..).add (Λ.tendsto ..)) ?_)
  filter_upwards [h.far.eventually (Contact.eventually_card_lt l.1 z), eventually_low h.large (x · |>.integral) l] with i few low
  grw [← dist_eq_excess_add_excess, (D i).dist_le θ w low, few, id]

end IsLimit

theorem isGeneric_true (o : π.Over (.ulim 𝒰 fun _ => (constants L).incl) J) (good : Good 𝒰 x) (D : ∀ i, Disc (x i) (s i))
    (h : IsGeneric (matrices L) J (limAt s π (x · |>.scale) (D · |>.point))) :
    IsGeneric (matrices L) (.ulim 𝒰 fun _ => (constants L).incl) fun w l => ulim 𝒰 fun i => modelAt L (p i) (s i).level (x i).scale (D i).point w l := fun t =>
  ((t.value_le_point o _).trans_eq (h t)).antisymm <| le_of_forall_pos_le_add fun ε z => ge_of_tendsto ((Contact.tendsto_value ..).add_const ε) <|
    (eventually_le_count (x := (D · |>.point)) good.far (fun i => ⟨(x i).linear.stable, add_mem (x i).linear.mem (Submodule.smul_mem _ _ (D i).mem)⟩) t z).mono
      fun _ l => l.trans_eq (congrArg (· + ε) (FarPoint.sameCounts_scale _ _ _ t).symm)

theorem emb_values (o : π.Over (.ulim 𝒰 fun _ => (constants L).incl) J) (good : Good 𝒰 x) {α : I → _} (mem : ∀ i, α i ∈ linearAt (x i).g)
    (has : ∀ i j, (𝕜 i).Has (α i j) ((x i).red j)) (h : IsGeneric (matrices L) J (limAt s π (x · |>.scale) fun i => ⟨(x i).g, α i⟩))
    {X} {Y : ℝ → L.Sub ι} (v : Sht.HasValues X fun x : FarPoint n => Y (density x.g)) {S : Set Site} (c : S.Countable) (on : ∀ r, On S (Y r)) :
    h.emb X = π (ulim 𝒰 fun i => frob L ((p i : ℕ) ^ (s i).level * (x i).scale).log (Y (density (x i).g))) := by
  have lim (t : FarTest L n) := (Contact.tendsto_value 𝒰 (fun _ => (constants L).incl) (fun i => modelAt L (p i) (s i).level (x i).scale ⟨(x i).g, α i⟩) t).congr
    (f₂ := fun i => FarPoint.count (matrices L) ⟨(x i).g, α i⟩ t) fun i => FarPoint.sameCounts_scale _ _ _ t
  have h' : IsGeneric (matrices L) _ _ := fun t => ((t.value_le_point o _).trans_eq (h t)).antisymm (le_of_forall_pos_le_add fun ε z =>
    ge_of_tendsto ((lim t).add_const ε) (eventually_le_count (x := fun i => ⟨(x i).g, α i⟩) good.far (fun i => ⟨(x i).linear.stable, mem i⟩) t z))
  have gen : Tendsto (fun i => (⟨(x i).g, α i⟩ : FarPoint n)) 𝒰 (generic (matrices L) n) := (tendsto_generic_iff _).2 ⟨good.far, .of_forall fun i => ⟨(x i).linear.stable, mem i⟩,
    fun K k => by
      filter_upwards [good.inj k, good.large.eventually (eventually_isLow_of_compact k)] with i inj low a u b v e
      have r {t} m := has_site (𝕜 := 𝕜 i) (x := ⟨(x i).g, α i⟩) (α := integerLift (x i).red) (by simpa using has i) (low _ t (x i).integral m)
      exact inj u v (has_unique (r u) (e ▸ r v)), fun t ε z =>
    (((h' t ▸ lim t).sub ((tendsto_leastCount _ t).comp (tendsto_stableRecedingFilter.2 ⟨good.far, .of_forall (x · |>.linear.stable)⟩))).eventually_le_const
      ((sub_self _).trans_lt z)).mono fun _ => sub_le_iff_le_add'.1⟩
  have : HasLim fun i => frob L ((p i : ℕ) ^ (s i).level * (x i).scale).log (Y (density (x i).g)) := .of_on c fun i => (frob L _).toPPoint.on (v.mem (x i).1) (on _)
  rw [h'.emb_point _ o h]
  exact congrArg (π ·) (h'.emb_eq_of_le fun e => (tendsto_nhds_unique (Contact.tendsto_gap ..) (((v.tendsto e).comp gen).congr fun i => (v.gap_frob ⟨(x i).g, α i⟩ ..).symm)).le)

variable [NeZero n]

theorem IsLimit.exists_emb (Λ : IsLimit s π) (o : π.Over (.ulim 𝒰 fun _ => (constants L).incl) J) (exact : Exact J) (good : Good 𝒰 x) (D : ∀ i, Disc (x i) (s i))
    (centre : IsGeneric (matrices L) J (limAt s π (x · |>.scale) (x · |>.1))) (lossless : Lossless J (limAt s π (x · |>.scale) (x · |>.1))) :
    ∃ h : IsGeneric (matrices L) J (limAt s π (x · |>.scale) (D · |>.point)), Exact h.emb ∧
      (∀ (θ) {ι : Type} [Finite ι] (X : Lin.Sub _ ι), dist (red θ (h.emb X)) (red θ (centre.emb X)) ≤ 2 * halfModulus₂ θ X) ∧
      ∀ {ι : Type} [Finite ι] {Z : L.Sub ι}, legField L n Z → h.emb (Sht.leg₁ L n Z) = centre.emb (Sht.leg₁ L n Z) ∧ h.emb (Sht.leg₂ L n Z) = centre.emb (Sht.leg₂ L n Z) := by
  have moves := Λ.moves good D
  have mem i : (D i).point.α ∈ linearAt (x i).g := add_mem (x i).linear.mem (Submodule.smul_mem _ _ (D i).mem)
  have has i j : (𝕜 i).Has ((D i).point.α j) ((x i).red j) := by
    have small : ‖(𝕜 i).num (D i).ε.val‖ < 1 := lt_of_pow_lt_pow_left₀ (D i).ε.order zero_le_one (by
      rw [← norm_pow, ← map_pow, Root.pow_eq, one_pow]; exact Residue.norm_prime_lt)
    refine add_zero ((x i).red j) ▸ has_add ((x i).has j) ?_
    simpa [Residue.Has] using mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) small (show ‖(𝕜 i).num ((D i).u j)‖ ≤ 1 from
      (Valuation.integer.integers (NormedField.valuation (K := PadicAlgCl (p i)))).mem_of_integral (((D i).int j).map (𝕜 i).num.toIntAlgHom).tower_top)
  have h : IsGeneric (matrices L) J (limAt s π (x · |>.scale) (D · |>.point)) := fun t => ((moves.value_le lossless t).trans_eq (centre t)).antisymm <|
    le_trans (le_of_forall_pos_le_add fun ε z => ge_of_tendsto ((Contact.tendsto_value ..).add_const ε) <|
      (eventually_le_count (x := (D · |>.point)) good.far (fun i => ⟨(x i).linear.stable, mem i⟩) t z).mono fun i l =>
        l.trans_eq (congrArg (· + ε) (FarPoint.sameCounts_scale _ _ _ t).symm)) (t.value_le_point o _)
  have l := moves.lossless lossless (h.sameCounts centre)
  refine ⟨h, l.exact exact h, fun θ ι _ X => l.dist_le exact h lossless _ moves X, fun {ι _ Z} z => ?_⟩
  obtain ⟨S, c, on⟩ := Site.exists_large (eventually_on Z)
  have key {X} (Y : ℝ → L.Sub ι) v on : h.emb X = centre.emb X :=
    (emb_values (Y := Y) o good mem has h v c on).trans (emb_values o good (x · |>.linear.mem) (x · |>.has) centre v c on).symm
  exact ⟨key (fun _ => Z) (Sht.hasValues_leg₁ n z) fun _ => on,
    key (fun r => frob L r.log Z) (Sht.hasValues_leg₂ n z) fun _ => (frob L _).toPPoint.on (legField_le_closure L n z) on⟩

theorem IsLimit.isContact (Λ : IsLimit s π) (o : π.Over (.ulim 𝒰 fun _ => (constants L).incl) J) (exact : Exact J) (gy : Good 𝒰 y) (gx : Good 𝒰 x)
    (small : ∀ t g θ, Tendsto (fun i => drift (y i) (x i) (s i) t g θ) 𝒰 (𝓝 0)) {l} (lin : l ∈ linearGL n) (det : absDet l = 1)
    (link : ∀ {ι : Type} [Finite ι] (X : Lin.Sub _ ι), gy.isGeneric.emb (Sht.act _ l X) = gx.isGeneric.emb (mirror L n X))
    (D : ∀ i, Disc (y i) (s i)) (D' : ∀ i, Disc (x i) (s i)) :
    ∃ (h : IsGeneric (matrices L) J (limAt s π (y · |>.scale) (D · |>.point))) (h' : IsGeneric (matrices L) J (limAt s π (x · |>.scale) (D' · |>.point))),
      Lossless J (limAt s π (y · |>.scale) (D · |>.point)) ∧ Lossless J (limAt s π (x · |>.scale) (D' · |>.point)) ∧
      IsContact (h.emb.comp (Sht.act _ l)) (h'.emb.comp (mirror L n)) := by
  have counts t g := Λ.counts o t g (small t g)
  have same : SameCounts _ (both _ _) J (both (limAt s π (y · |>.scale) (y · |>.1)) (limAt s π (x · |>.scale) (x · |>.1))) := fun t =>
    ((t.eventually_value _ _).and (t.eventually_value _ _)).exists.elim fun g h => h.1.symm.trans ((counts t g).2.trans h.2)
  have hy : IsGeneric (matrices L) J (limAt s π (y · |>.scale) (y · |>.1)) := fun t => (same (t.relabel .inl fun _ => id)).trans (gy.isGeneric t)
  have hx : IsGeneric (matrices L) J (limAt s π (x · |>.scale) (x · |>.1)) := fun t => (same (t.relabel .inr fun _ => id)).trans (gx.isGeneric t)
  have ly : Lossless J (limAt s π (y · |>.scale) (y · |>.1)) := fun t => .of_forall fun g => (counts (t.relabel .inl fun _ => id) g).1
  have lx : Lossless J (limAt s π (x · |>.scale) (x · |>.1)) := fun t => .of_forall fun g => (counts (t.relabel .inr fun _ => id) g).1
  have e {ι : Type} [Finite ι] (X : Lin.Sub _ ι) := emb_eq_of_both gy.isGeneric gx.isGeneric hy hx same (link X)
  obtain ⟨h, a, near, legs⟩ := Λ.exists_emb o exact gy D hy ly
  obtain ⟨h', a', near', legs'⟩ := Λ.exists_emb o exact gx D' hx lx
  refine ⟨h, h', (Λ.moves gy D).lossless ly (h.sameCounts hy), (Λ.moves gx D').lossless lx (h'.sameCounts hx), a.comp _, a'.comp _, by simp,
    fun {_ _ Z} z => ?_, fun {_ _ Z} z => ?_, fun θ _ _ X => ?_⟩
  · simpa only [SitedFieldEmbedding.comp_apply, Sht.act_leg₁ z, Contact.mirror_leg₁ z, legs z, legs' z] using e (Sht.leg₁ L n Z)
  · have : Sht.act _ l (Sht.leg₂ L n Z) = Sht.leg₂ L n Z := by simp [Sht.act_leg₂ z lin, det, ← Sht.flow_leg₂ z]
    simpa only [SitedFieldEmbedding.comp_apply, this, Contact.mirror_leg₂ z, legs z, legs' z] using e (Sht.leg₂ L n Z)
  · exact (dist_triangle_right ..).trans (add_le_add ((near θ _).trans_eq (by rw [Contact.modulus_act₂])) (by rw [e]; exact near' θ (mirror L n X)))

end FormsAsCovers.Blur.Gauss
