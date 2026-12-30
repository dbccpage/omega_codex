import Gln.GaussianModel.Foundations.Motives.Reductions.Stalks.Stalk

noncomputable section
namespace GaussianFoundations.Motives.Local.Build.Stalk
open Lin.Sub Filter Topology Places
open Sheaf hiding len
variable {L : Lin} [World L] [Sheaves L] {ι κ : Type} [Finite ι] [Finite κ] (R : Stalk L) (a : ℝ) {s b t : ℝ}

def full : Lin := (Ultra.exists_sited (hyperfilter ℕ) fun _ => R.quot a).choose

instance : Sited (R.full a) := (Ultra.exists_sited (hyperfilter ℕ) fun _ => R.quot a).choose_spec.choose

def ultra : Ultra (hyperfilter ℕ) (fun _ => R.quot a) (R.full a) := (Ultra.exists_sited (hyperfilter ℕ) fun _ => R.quot a).choose_spec.choose_spec.choose

instance : (R.ultra a).Termwise := (Ultra.exists_sited (hyperfilter ℕ) fun _ => R.quot a).choose_spec.choose_spec.choose_spec
instance : Complete (R.full a) := Ultra.complete (R.ultra a)

abbrev up : Emb (R.quot a) (R.full a) := Ultra.diag (R.ultra a)

theorem exists_red : ∃ φ : Spec L (R.full a), ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Bdl X → φ X = R.up a (R.cut a (R.loc (sheaf X))) :=
  exists_spec ((R.up a).toLax.comp (R.im₀ a)) fun h => by simp [im₀, cut_sheaf, rk_cut_gen, h]

def red : Spec L (R.full a) := (R.exists_red a).choose

variable {a}

theorem red_eq {X : L.Sub ι} (h : Bdl X) : R.red a X = R.up a (R.cut a (R.loc (sheaf X))) := (R.exists_red a).choose_spec h

theorem rk_tens_red {S} {Z : (R.full a).Sub ι} {Y : L.Sub κ} (z : On S Z) (y : On Sᶜ Y) : rk (Z.tens (R.red a Y)) = rk Z * rk Y := by
  obtain ⟨T, l, c, fix⟩ := z
  refine Reduction.on_induction (p := fun Y => rk (Z.tens (R.red a Y)) = rk Z * rk Y) c (On.mono y (Set.compl_subset_compl.2 l))
    (isClosed_eq (by fun_prop) (by fun_prop)) fun Y b y => ?_
  obtain ⟨B, l, cB, y⟩ := On.exists_countable y
  obtain ⟨Z, rfl⟩ := Ultra.surjective (R.ultra a) Z
  choose F e using fun n => (R.isCut a).surjective (Z n)
  choose A cA hA using fun n => R.sites.exists_fixed (F n)
  obtain ⟨g, f, d⟩ := Site.exists_move_off c (Set.countable_iUnion cA) cB (Set.subset_compl_iff_disjoint_left.1 l)
  rw [← fix g f, ← (R.ultra a).lim_perm g trivial, R.red_eq b, Ultra.diag_apply, ← (R.ultra a).lim_tens trivial trivial]
  refine tendsto_nhds_unique ((Ultra.tendsto_rk _ _).congr fun n => ?_) ((Ultra.tendsto_rk (R.ultra a) _).mul_const _)
  rw [← e, perm_cut, cut_sheaf]
  exact R.rk_cut_tens _ ((cA n).image g) (SiteAction.Supports.image (hA n) g) (On.compl y (d.mono_right (Set.image_mono (Set.subset_iUnion A n))).symm) b

variable (h : IsLayer a s b)

def layer : Lax (R.full a) (R.full b) := (exists_lax_lim (R.ultra a) (R.ultra b) (R.layer₀ h) _ (R.excess_stalkLayer_le h)).choose

theorem layer_lim (Z : ℕ → (R.quot a).Sub ι) : R.layer h ((R.ultra a).lim Z) = (R.ultra b).lim fun n => R.layer₀ h (Z n) :=
  (exists_lax_lim (R.ultra a) (R.ultra b) (R.layer₀ h) _ (R.excess_stalkLayer_le h)).choose_spec Z

theorem layer_up (F : R.lin.Sub ι) : R.layer h (R.up a (R.cut a F)) = R.up b (R.cut b (R.tw s F)) := by
  simp only [Ultra.diag_apply, layer_lim, layer₀_cut]

theorem exists_lim (Z : (R.full a).Sub ι) : ∃ F : ℕ → R.lin.Sub ι, (R.ultra a).lim (fun n => R.cut a (F n)) = Z := by
  obtain ⟨Z, rfl⟩ := Ultra.surjective (R.ultra a) Z
  choose F e using fun n => (R.isCut a).surjective (Z n)
  exact ⟨F, by simp only [e]⟩

theorem lim_inf_pow (Z : ℕ → (R.quot a).Sub ι) (T) : (R.ultra a).lim Z ⊓ (R.up a T).pow ι = (R.ultra a).lim fun n => Z n ⊓ T.pow ι := by
  rw [← Lax.map_pow]; exact ((R.ultra a).lim_inf trivial trivial).symm

theorem layer_map (f : Mat ι κ) {Z : (R.full a).Sub ι} (l : Z ≤ (R.up a (R.cut a (R.O s))).pow ι) : R.layer h (Z.map f) = (R.layer h Z).map f := by
  obtain ⟨F, rfl⟩ := R.exists_lim Z
  have le : s ≤ depth a := by rw [depth_eq] <;> linarith [h.nonneg, h.pos, h.le]
  rw [← inf_eq_left.2 l, lim_inf_pow, ← (R.ultra a).lim_map f trivial, layer_lim, layer_lim, ← (R.ultra b).lim_map f trivial]
  congr 1; funext n
  rw [← Lax.map_pow, ← R.cut_inf _ (R.pow_le le), ← (R.isCut a).map f (inf_le_right.trans (R.pow_le h.nonneg)), layer₀_cut, layer₀_cut, Hom.map_map]
  exact (R.isCut b).map f (by simp [R.tw_O])

variable [Places L] (v : L.Place)

structure IsAt : Prop where
  tw_zero {ι : Type} [Finite ι] (F : R.lin.Sub ι) : R.tw 0 F = F
  len_loc {ι : Type} [Finite ι] {a} (F : L.Sheaf ι) : RegularPlace v → 0 < a → R.len (R.loc F) a = lenTo F v a
  loc_smul {ι : Type} [Finite ι] {V t} (a s) (F : L.Sheaf ι) : RegularPlace v → HasOrder v V t →
    R.cut a (R.tw s (R.loc (ideal V • F))) = R.cut a (R.tw (s - t) (R.loc F))
  len_box {ι : Type} [Finite ι] {a} (t : ι → ℝ) {X : L.Sub ι} : ¬RegularPlace v → 0 < a → Bdl X →
    R.len (R.gen X ⊓ (box (fun i => R.O (t i)) ⊔ (R.O a).pow ι)) a = ∫ s in (0 : ℝ)..a, rk (X ⊓ box fun i => if t i ≤ s then ⊤ else ⊥)

omit [Sheaves L] [Places L] in
theorem continuous_integral_box (t : ι → ℝ) : Continuous fun X : L.Sub ι => ∫ s in (0 : ℝ)..a, rk (X ⊓ box fun i => if t i ≤ s then ⊤ else ⊥) := by
  refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ => Nat.card ι) (fun X => (Monotone.measurable fun s s' l => ?_).aestronglyMeasurable)
    (fun X => .of_forall fun _ _ => by simp [abs_of_nonneg, rk_le_card]) intervalIntegrable_const (.of_forall fun _ _ => by fun_prop)
  gcongr with i; by_cases k : t i ≤ s
  · simp [k, k.trans l]
  · simp [k]

variable {R v}

def IsAt.model (H : R.IsAt v) : Model v where
  lin := R.full
  red := R.red
  twist a t := R.up a (R.cut a (R.O t))
  im a := (R.up a).toLax.comp (R.im₀ a)
  layer := R.layer
  antitone_twist a _ _ l := (R.up a).mono ((R.cut a).mono (R.antitone l))
  rk_twist q l := by rw [Emb.rk_eq, R.rk_cut_O q l]
  perm_red a g := isBundle_induction (isClosed_eq (by fun_prop) (by fun_prop)) fun X b => by
    rw [R.red_eq b, R.red_eq ((subbundle_perm_iff g).2 b), ← Ultra.diag_perm, perm_cut, R.act_loc, move_sheaf]
  perm_twist a g t := by rw [← Ultra.diag_perm, perm_cut, R.act_O]
  perm_im a g F := by simp only [Lax.comp_apply, im₀]; rw [← Ultra.diag_perm, perm_cut, R.act_loc]
  rk_tens := R.rk_tens_red
  im_sheaf _ _ b := (R.red_eq b).symm
  im_map a f F := by simp only [Lax.comp_apply, im₀]; rw [R.loc_map, (R.isCut a).map f ((R.loc_mono le_top).trans R.loc_top.le), Hom.map_map]
  rk_im F r p := by simp only [Lax.comp_apply, im₀]; rw [Emb.rk_eq, R.mul_rk_cut _ p, H.len_loc F r p]
  im_ideal {a _ _} r _ o := congrArg (R.up a ·) (by simpa [H.tw_zero, R.loc_top, R.tw_O, im₀] using H.loc_smul a 0 (⊤ : L.Sheaf Unit) r o)
  rk_trivial {ι _ a} t X r p := by
    revert X
    refine isBundle_induction (isClosed_eq (by fun_prop) (continuous_integral_box t)) fun X b => ?_
    have := R.cut_inf (a := a) (R.gen X) (le_sup_right (a := box fun i => R.O (t i)))
    rw [cut_sup, depth_eq p] at this
    rw [← H.len_box t r p b, ← R.mul_rk_cut _ p, this, ← (R.up a).rk_eq, R.red_eq b, cut_sheaf]
    simp only [box_eq_pi, Hom.map_inf, Lax.map_reindex, Lax.map_pi]
  rk_layer {_ _ a s b} h Z := by
    obtain ⟨Z, rfl⟩ := Ultra.surjective (R.ultra a) Z
    rw [layer_lim, lim_inf_pow, lim_inf_pow]
    exact tendsto_nhds_unique (((Ultra.tendsto_rk _ _).const_mul b).congr fun n => R.rk_layer₀ h _)
      (((Ultra.tendsto_rk _ _).sub (Ultra.tendsto_rk _ _)).const_mul a)
  layer_map h f _ := R.layer_map h f
  layer_surjective {_ _ a s b} h Y := by
    obtain ⟨F, rfl⟩ := R.exists_lim Y
    exact ⟨(R.ultra a).lim fun n => R.cut a (R.tw (-s) (F n)), by simp only [layer_lim, layer₀_cut, R.tw_tw, neg_add_cancel, H.tw_zero]⟩
  layer_red {ι _ a s b} h := by
    have : Continuous fun Z : (R.full a).Sub ι => R.layer h Z := (LipschitzWith.of_dist_le' (K := a / b) fun X Y => by
      obtain ⟨X, rfl⟩ := Ultra.surjective (R.ultra a) X; obtain ⟨Y, rfl⟩ := Ultra.surjective (R.ultra a) Y
      rw [layer_lim, layer_lim]
      exact le_of_tendsto_of_tendsto' (Ultra.tendsto_dist _ _ _) ((Ultra.tendsto_dist _ _ _).const_mul _) fun n =>
        (add_le_add (R.excess_stalkLayer_le h _ _) (R.excess_stalkLayer_le h _ _)).trans (mul_add ..).ge).continuous
    exact isBundle_induction (isClosed_eq (this.comp (by fun_prop)) (by fun_prop)) fun X b => by
      rw [R.red_eq b, R.red_eq b, cut_sheaf, cut_sheaf, layer_up, R.tw_gen]
  layer_twist h t := by rw [layer_up, R.tw_O]
  layer_im h F r o := by simp only [Lax.comp_apply, im₀]; rw [layer_up, H.loc_smul _ _ F r o, sub_self, H.tw_zero]
  layer_perm {_ _ a s b} h g Z := by
    obtain ⟨F, rfl⟩ := R.exists_lim Z
    rw [← (R.ultra a).lim_perm g trivial, layer_lim, layer_lim, ← (R.ultra b).lim_perm g trivial]; simp only [perm_cut, layer₀_cut, R.act_tw]
  layer_layer h k l Z := by obtain ⟨F, rfl⟩ := R.exists_lim Z; simp only [layer_lim, layer₀_cut, R.tw_tw]

theorem IsAt.exists_model (H : R.IsAt v) : ∃ M : Model v, ∀ a, Complete (M.lin a) := ⟨H.model, fun a => inferInstanceAs (Complete (R.full a))⟩

end GaussianFoundations.Motives.Local.Build.Stalk
