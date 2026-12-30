import Gln.GaussianModel.Foundations.Motives.Reductions.Basic

noncomputable section
namespace GaussianFoundations.Motives
open Lin.Sub Sheaf Places
variable {L : Lin} [World L] [Sheaves L] [Places L] [Locals L] {ι κ : Type} [Finite ι] [Finite κ] {V : L.Div} (v : L.Place) {a s b t c : ℝ}
  {S : Set Site} (h : IsLayer a s b) (Z Z' : (Loc v a).Sub ι)

theorem IsLayer.pos' (h : IsLayer a s b) : 0 < a := by linarith [h.1, h.2, h.3]

theorem IsLayer.lower (p : 0 < b) (l : b ≤ a) : IsLayer a 0 b := ⟨le_rfl, p, by simpa⟩

theorem layerAt_inf_top : layerAt v h (Z ⊓ (twistAt v a s).pow ι) = layerAt v h Z := by
  have : (twistAt v a (s + b)).pow ι ≤ (twistAt v a s).pow ι := by gcongr; linarith [h.pos]
  exact eq_of_le_of_rk_le (Lax.mono _ inf_le_left) (le_of_mul_le_mul_left (by simp [rk_layerAt, inf_assoc, inf_eq_right.2 this]) h.pos)

theorem layerAt_sup {Z} (l : Z ≤ (twistAt v a s).pow ι) (Z') : layerAt v h (Z ⊔ Z') = layerAt v h Z ⊔ layerAt v h Z' := by
  rw [← layerAt_inf_top, sup_inf_assoc_of_le _ l, Lin.Sub.sup_eq_map, layerAt_map, Lax.map_prod, ← Lin.Sub.sup_eq_map, layerAt_inf_top]
  exact fun x m => mem_pow.2 (Sum.rec (mem_pow.1 (l (mem_prod.1 m).1)) (mem_pow.1 (mem_prod.1 m).2.2))

theorem layerAt_sup_bot : layerAt v h (Z ⊔ (twistAt v a (s + b)).pow ι) = layerAt v h Z := by
  rw [sup_comm, layerAt_sup v h (by gcongr; linarith [h.pos])]; simp [twistAt_eq_bot h.pos]

def liftAt (Y : (Loc v b).Sub ι) : (Loc v a).Sub ι := (layerAt_surjective v h Y).choose ⊓ (twistAt v a s).pow ι ⊔ (twistAt v a (s + b)).pow ι

variable (Y Y' : (Loc v b).Sub ι)

@[simp] theorem layerAt_liftAt : layerAt v h (liftAt v h Y) = Y := by
  rw [liftAt, layerAt_sup_bot, layerAt_inf_top, (layerAt_surjective v h Y).choose_spec]

theorem le_liftAt : (twistAt v a (s + b)).pow ι ≤ liftAt v h Y := le_sup_right
theorem liftAt_le : liftAt v h Y ≤ (twistAt v a s).pow ι := sup_le inf_le_right (by gcongr; linarith [h.pos])

theorem excess_layerAt₂ {Z Z' : (Loc v a).Sub ι} (l : Z ≤ (twistAt v a s).pow ι) (k : (twistAt v a (s + b)).pow ι ≤ Z') :
    b * exc (layerAt v h Z) (layerAt v h Z') = a * exc Z Z' := by
  have := rk_sup_add_inf Z (Z' ⊓ (twistAt v a s).pow ι)
  rw [← inf_assoc, inf_eq_left.2 (inf_le_of_left_le l)] at this
  rw [exc, ← layerAt_sup v h l, mul_sub, rk_layerAt, rk_layerAt, inf_eq_right.2 k, inf_eq_right.2 (le_sup_of_le_right k), sup_inf_assoc_of_le _ l, excess_eq_rank_sub_rank_inf₂]
  linear_combination a * this

theorem mul_excess_layerAt_eq : b * exc (layerAt v h Z) (layerAt v h Z') = a * exc (Z ⊓ (twistAt v a s).pow ι) (Z' ⊔ (twistAt v a (s + b)).pow ι) := by
  rw [← excess_layerAt₂ v h inf_le_right le_sup_right, layerAt_inf_top, layerAt_sup_bot]

theorem mul_excess_layerAt_le : b * exc (layerAt v h Z) (layerAt v h Z') ≤ a * exc Z Z' := by
  have := h.pos'; rw [mul_excess_layerAt_eq]; gcongr; exacts [inf_le_left, le_sup_left]

theorem dist_layerAt_le : b * dist (layerAt v h Z) (layerAt v h Z') ≤ a * dist Z Z' := by
  simp only [dist_eq_excess_add_excess]; linarith [mul_excess_layerAt_le v h Z Z', mul_excess_layerAt_le v h Z' Z]

@[fun_prop] theorem continuous_layerAt : Continuous fun Z : (Loc v a).Sub ι => layerAt v h Z :=
  (LipschitzWith.of_dist_le' (K := a / b) fun Z Z' => by rw [div_mul_eq_mul_div, le_div_iff₀' h.pos]; exact dist_layerAt_le v h Z Z').continuous

theorem layerAt_le_iff {Z Z' : (Loc v a).Sub ι} :
    layerAt v h Z ≤ layerAt v h Z' ↔ Z ⊓ (twistAt v a s).pow ι ≤ Z' ⊔ (twistAt v a (s + b)).pow ι := by
  simpa [h.pos.ne', h.pos'.ne'] using congrArg (· = 0) (mul_excess_layerAt_eq v h Z Z')

theorem layerAt_inf {Z'} (k : (twistAt v a (s + b)).pow ι ≤ Z') : layerAt v h (Z ⊓ Z') = layerAt v h Z ⊓ layerAt v h Z' := by
  have l : (twistAt v a (s + b)).pow ι ≤ (twistAt v a s).pow ι := by gcongr; linarith [h.pos]
  refine eq_of_le_of_rk_le (Lax.inf_le ..) (le_of_mul_le_mul_left ?_ h.pos)
  have := mul_excess_layerAt_eq v h Z Z'
  rw [sup_eq_left.2 k, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, mul_sub, rk_layerAt, inf_right_comm] at this
  rw [rk_layerAt, inf_assoc Z Z' ((twistAt v a (s + b)).pow ι), inf_eq_right.2 k]; linarith

theorem liftAt_layerAt : liftAt v h (layerAt v h Z) = Z ⊓ (twistAt v a s).pow ι ⊔ (twistAt v a (s + b)).pow ι := by
  have e := layerAt_liftAt v h (layerAt v h Z)
  have l := (layerAt_le_iff v h).1 e.le; have k := (layerAt_le_iff v h).1 e.ge
  rw [inf_eq_left.2 (liftAt_le ..)] at l; rw [sup_eq_left.2 (le_liftAt ..)] at k
  refine le_antisymm ?_ (sup_le k (le_liftAt ..))
  rw [sup_comm, ← sup_inf_assoc_of_le _ (by gcongr; linarith [h.pos]), sup_comm]; exact le_inf l (liftAt_le ..)

theorem layerAt_comap (f : Mat κ ι) {Z} (k : (twistAt v a (s + b)).pow ι ≤ Z) : layerAt v h (Z.comap f) = (layerAt v h Z).comap f := by
  refine (Lax.comap_le ..).antisymm ((layerAt_liftAt v h _).ge.trans (Lax.mono _ (map_le_iff.1 ?_)))
  have l := liftAt_le v h ((layerAt v h Z).comap f)
  have := (layerAt_le_iff v h (Z' := Z)).1 ((layerAt_map v h f l).trans_le (map_le_iff.2 (layerAt_liftAt ..).le))
  rwa [sup_eq_left.2 k, inf_eq_left.2 (map_le_iff.2 (l.trans (pow_le_comap _ f)))] at this

theorem dist_liftAt : a * dist (liftAt v h Y) (liftAt v h Y') = b * dist Y Y' := by
  simp only [dist_eq_excess_add_excess, mul_add, ← excess_layerAt₂ v h (liftAt_le v h _) (le_liftAt v h _), layerAt_liftAt]

theorem rk_liftAt : a * rk (liftAt v h Y) = b * rk Y + Nat.card ι * (a - s - b) := by
  have := rk_layerAt v h (liftAt v h Y); have p := h.pos'
  rw [layerAt_liftAt, inf_eq_left.2 (liftAt_le ..), inf_eq_right.2 (le_liftAt ..), rk_pow, rk_twistAt v (add_nonneg h.1 h.2.le) h.le] at this
  rw [this]; field_simp; ring

@[simp] theorem liftAt_le_iff {Y Y' : (Loc v b).Sub ι} : liftAt v h Y ≤ liftAt v h Y' ↔ Y ≤ Y' := by
  simpa [inf_eq_left.2 (liftAt_le v h Y), sup_eq_left.2 (le_liftAt v h Y')] using (layerAt_le_iff v h (Z := liftAt v h Y) (Z' := liftAt v h Y')).symm

@[fun_prop] theorem continuous_liftAt : Continuous (liftAt (ι := ι) v h) :=
  (LipschitzWith.of_dist_le' (K := b / a) fun Y Y' => by rw [div_mul_eq_mul_div, le_div_iff₀' h.pos', dist_liftAt]).continuous

theorem on_layerAt {Z : (Loc v a).Sub ι} (o : On S Z) : On S (layerAt v h Z) :=
  let ⟨T, s, c, e⟩ := o; ⟨T, s, c, fun g f => by rw [← layerAt_perm, e g f]⟩

def layerMap : Flag.Map ((Loc v a).Sub Unit) ((Loc v b).Sub Unit) :=
  .ofQuot (fun Z => layerAt v h Z) (fun _ _ => (layerAt v h).mono) (by simp) (twistAt v a (s + b)) (twistAt v a s) (div_pos h.pos h.pos') fun Z => by
    rw [div_mul_eq_mul_div, rk_layerAt]; simp [h.pos'.ne']

@[simp] theorem layerMap_apply (Z) : layerMap v h Z = layerAt v h Z := rfl

theorem isQuot_layerMap : (layerMap v h).IsQuot (twistAt v a (s + b)) (twistAt v a s) (b / a) :=
  ⟨by gcongr; linarith [h.pos], div_pos h.pos h.pos', fun Z => by rw [div_mul_eq_mul_div, layerMap_apply, rk_layerAt]; simp [h.pos'.ne'],
    fun Z Z' l _ => layerAt_sup v h (by simpa) Z'⟩

@[simp] theorem map_layerMap (y : L.SubspaceFlag) : (y.map (redMap v a)).map (layerMap v h) = y.map (redMap v b) := by ext1; simp

variable {v}

theorem RegularPlace.layerAt_imAt (r : RegularPlace v) (h : IsLayer a 0 b) (F : L.Sheaf ι) : layerAt v h (imAt v a F) = imAt v b F := by
  simpa using r.layerAt_smul h (.zero v) F

theorem lower_le_iff (h : IsLayer a 0 b) {Z Z' : (Loc v a).Sub ι} : layerAt v h Z ≤ layerAt v h Z' ↔ Z ≤ Z' ⊔ (twistAt v a b).pow ι := by
  simp [layerAt_le_iff, twistAt_eq_top h.pos']

theorem lower_sup (h : IsLayer a 0 b) : layerAt v h (Z ⊔ Z') = layerAt v h Z ⊔ layerAt v h Z' :=
  layerAt_sup v h (by simp [twistAt_eq_top h.pos']) _

theorem RegularPlace.reductionLE_iff_twistAt (r : RegularPlace v) (p : 0 < s) (l : s ≤ a) {X Y : L.Sub Unit} :
    ReductionLE v s X Y ↔ redAt v a X ≤ redAt v a Y ⊔ twistAt v a s := by
  simpa [r.reductionLE_iff_redAt_le p] using lower_le_iff (.lower p l) (Z := redAt v a X) (Z' := redAt v a Y)

theorem ReductionLE.le_sup_twistAt {X Y : L.Sub Unit} (k : ReductionLE v s X Y) (r : RegularPlace v) (p : 0 < a) : redAt v a X ≤ redAt v a Y ⊔ twistAt v a s := by
  obtain q | q := le_or_gt s 0
  · simp [twistAt_eq_top p q]
  obtain l | l := le_total s a
  exacts [(r.reductionLE_iff_twistAt q l).1 k, le_sup_of_le_left ((k.mono l).le r p)]

end GaussianFoundations.Motives
