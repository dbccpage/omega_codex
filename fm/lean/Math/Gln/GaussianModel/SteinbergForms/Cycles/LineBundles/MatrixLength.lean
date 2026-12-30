import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.UltraproductSections
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.Base

noncomputable section
namespace SteinbergForms.Twigs.Stage.Root
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology
open GaussianFoundations.Laurent (Op)

variable {G : DimGroup} {ι κ a b c : Type} [Fintype ι] [Finite κ] [Fintype a] [Fintype b] [Fintype c] {X : Stage G ι} (R : X.Root) {A : X.Big.Sub κ}
  {U : Set Site} {f : Matrix a b (Op X.Big)}

theorem exists_move (u : U.Countable) : ∃ g, Disjoint (R.move g).sites U := (Site.exists_disjoint R.countable u).imp fun _ d => d.symm

theorem exists_off {α : Type*} [Countable α] {L : α → Lin} [∀ a, Tensor (L a)] (A : ∀ a, (L a).Sub κ) : ∃ g, ∀ a, On (R.move g).sitesᶜ (A a) :=
  have ⟨_, u, o⟩ := Site.exists_large (eventually_countable_forall.2 fun a => eventually_on (A a))
  (R.exists_move u).imp fun _ d a => On.compl (o a) d

theorem rk_space : rk R.space = R.unit * widthVolume G R.width := rk_ultralimit_eq (by simpa [Tuple.rk_space, R.width_eq, widthVolume] using R.tendsto_unit.mul_const _)

def size (A : X.Big.Sub κ) : ℝ := rk ((R.move (R.exists_off fun _ : Unit => A).choose).Γ A) / R.unit

theorem rk_Γ_move {g h} (o : On (R.move g).sitesᶜ A) (q : On (R.move h).sitesᶜ A) : rk ((R.move g).Γ A) = rk ((R.move h).Γ A) := by
  obtain ⟨W, l, w, o⟩ := On.exists_countable (On.inter o q)
  simp only [Set.subset_inter_iff, Set.subset_compl_iff_disjoint_right] at l
  obtain ⟨k, x, y⟩ := Site.exists_glue₂ w (R.move g).countable 1 (h * g⁻¹) l.1 (by simpa [Set.image_image] using l.2)
  rw [← (perm k).rk_eq, ← Γ_move, On.fixed o x, move_move, ← mul_inv_cancel_left h (k * g), ← move_move, R.move_eq fun s m => by simp [y _ ⟨s, m, rfl⟩]]

theorem size_eq (o : On R.sitesᶜ A) : R.size A = rk (R.Γ A) / R.unit := by
  rw [size, R.rk_Γ_move (h := 1) ((R.exists_off fun _ : Unit => A).choose_spec ()) (by rwa [move_one]), move_one]

@[simp] theorem size_move (g) (A : X.Big.Sub κ) : (R.move g).size A = R.size A := by
  have := ((R.move g).exists_off fun _ : Unit => A).choose_spec ()
  rw [move_move] at this
  rw [size, move_move, R.rk_Γ_move this ((R.exists_off fun _ : Unit => A).choose_spec ())]; rfl

@[simp] theorem size_perm (g) (A : X.Big.Sub κ) : R.size (perm g A) = R.size A := by
  obtain ⟨h, o⟩ := R.exists_off fun _ : Unit => A
  rw [← R.size_move h, ← size_move _ g, size_eq _ (by simpa only [move_sites, g.image_compl] using On.image (o ()) g), Γ_move, ← R.size_move h,
    size_eq _ (o ())]; simp

def len (f : Matrix a b (Op X.Big)) : ℝ := Fintype.card b * widthVolume G R.width - R.size (mat f).ker

@[simp] theorem len_move (g) (f : Matrix a b _) : (R.move g).len f = R.len f := by rw [len, size_move]; rfl

theorem len_smul (g : Equiv.Perm Site) (f : Matrix a b _) : R.len (f.map (g • ·)) = R.len f := by
  rw [len, len, ← R.size_perm g (mat f).ker, Hom.map_preimage, Lax.map_bot, onMap_mat]; rfl

theorem on_ker (o : ∀ p q, On U (f p q).graph) : On U (mat f).ker := (hasMap_mat o).preimage (Class.bot _)

theorem len_eq (o : ∀ p q, On R.sitesᶜ (f p q).graph) : R.len f = exc (R.space.pow b) (R.Γ (mat f).ker) / R.unit := by
  have := R.unit_pos
  rw [len, R.size_eq (on_ker o), excess_of_ge₂ (R.Γ_le (on_ker o)), rk_pow, rk_space, Nat.card_eq_fintype_card]; field_simp

theorem len_mul {g : Matrix b c (Op X.Big)} (o : ∀ p q, On R.sitesᶜ (f p q).graph) (k : ∀ p q, X.const (g p q).graph)
    (o' : ∀ p q, On R.sitesᶜ (g p q).graph) : R.len (f * g) = exc ((mat g).image (R.space.pow c)) (R.Γ (mat f).ker) / R.unit := by
  rw [R.len_eq (f := f * g) fun p q => op_sum fun r => op_mul (o p r) (o' r q), mat_mul, Lin.Map.ker, Lin.Map.preimage_comp,
    R.Γ_preimage (on_ker o) (hasMap_mat k) (hasMap_mat o'), excess_inf_eq_of_le₂ le_rfl, excess_preimage₃]

@[simp] private def single [DecidableEq b] (q : b) : Mat Unit b := .of fun v r => if r = q then v () else 0

private theorem len_submatrix [DecidableEq b] (o : ∀ p q, On R.sitesᶜ (f p q).graph) (e : c → b) :
    R.len (f.submatrix id e) = exc (⨆ q ∈ Set.range e, R.space.map (single q)) (R.Γ (mat f).ker) / R.unit := by
  have m (P : Class X.Big) (p q : b) : P ((1 : Matrix b b (Op X.Big)) p q).graph := by
    rw [← mem_ops, Matrix.one_apply]; split; exacts [one_mem _, zero_mem _]
  rw [show f.submatrix id e = f * (1 : Matrix b b (Op X.Big)).submatrix id e by ext1; simp [Matrix.mul_apply, Matrix.one_apply],
    R.len_mul (g := .submatrix 1 id e) o (fun _ _ => m ..) fun _ _ => m .., iSup_range]
  congr 2
  refine le_antisymm (Lin.Map.image_le_iff.2 fun x h => Lin.Map.mem_preimage.2 ?_) (iSup_le fun q => map_le_iff.2 fun x h => ?_)
  · convert sum_mem (t := .univ) fun q _ => le_iSup (fun q => R.space.map (single (e q))) q
      (Lin.Sub.mem_map.2 ⟨_, mem_pow.1 h q, rfl⟩)
    ext; simp [Matrix.one_apply, DFunLike.ite_apply]
  classical
  refine Lin.Map.mem_image.2 ⟨Pi.single q (x ()), mem_pow.2 fun r => by by_cases k : r = q <;> simp [k, h], funext fun p => ?_⟩
  rw [mat_single]; simp [Matrix.one_apply, DFunLike.ite_apply]

def length : Length X.const where
  toFun := R.len
  zero {a b} _ _ := by
    rw [R.len_eq (f := 0) fun _ _ => op_zero, excess_eq_zero₂.2, zero_div]
    exact le_trans (by simp) ((R.inf_le_Γ (Class.top _) (Class.top _)).trans (R.sections_mono fun _ => by simp))
  mul_le {a b c} _ _ _ f g k := by
    obtain ⟨s, o⟩ := R.exists_off (Sum.elim (fun p : a × b => (f p.1 p.2).graph) fun p : b × c => (g p.1 p.2).graph)
    simp only [Sum.forall, Prod.forall, Sum.elim_inl, Sum.elim_inr] at o
    have := (R.move s).unit_pos
    grw [← R.len_move s, ← R.len_move s f, len_mul _ o.1 k o.2, len_eq _ o.1, image_pow_le (On.indep_compl (on_space _) (hasMap_mat o.2)).symm]
  submodular {a b c _ _ _} _ _ _ _ _ _ f g e₀ e₁ e₂ l u := by
    classical
    obtain ⟨s, o⟩ := R.exists_off (Sum.elim (fun p : a × b => (f p.1 p.2).graph) fun p : c × b => ((g * f) p.1 p.2).graph)
    simp only [Sum.forall, Prod.forall, Sum.elim_inl, Sum.elim_inr] at o
    rw [← R.len_move s, ← R.len_move s (f.submatrix id e₀), ← R.len_move s (f.submatrix id e₁), ← R.len_move s (.submatrix _ id e₂)]
    generalize R.move s = R at o
    have e := R.len_submatrix o.2 id
    rw [Matrix.submatrix_id_id] at e
    rw [e, R.len_submatrix o.1, R.len_submatrix o.1, R.len_submatrix o.2, ← add_div, ← add_div]
    have h {T A B C Z Z' : X.Big.Sub b} (t : T ≤ A ⊔ B) (l : C ≤ A) (k : C ≤ B) (z : Z ≤ Z') : exc T Z' + exc C Z ≤ exc A Z + exc B Z' := by
      have := excess_mono₃ (le_refl A) (sup_le_sup k z)
      rw [Jets.excess_sup_eq_sub₄, Jets.excess_sup_eq_sub₄, sup_eq_left.2 l] at this
      grw [t]; linarith
    exact div_le_div_of_nonneg_right (h (by rw [← iSup_union]; exact biSup_mono fun q _ => u q) (biSup_mono fun _ m => (l m).1) (biSup_mono fun _ m => (l m).2)
      (R.sections_mono (ker_le_mul g f))) R.unit_pos.le
  smul := R.len_smul
  const {a b} _ _ f c U k q u := by
    classical
    obtain ⟨s, o⟩ := R.exists_off (Option.elim' c.graph fun p : a × b => (f p.1 p.2).graph)
    simp only [Option.forall, Prod.forall, Option.elim'] at o
    rw [← R.len_move s, ← R.len_move s f]
    generalize R.move s = R at o
    have m {P : Class X.Big} (h : P c.graph) (p q : b) : P (Matrix.diagonal (fun _ => c) p q).graph := by
      rw [Matrix.diagonal_apply]; split; exacts [h, (ops _).zero_mem]
    have r : (mat (Matrix.diagonal fun _ : b => c)).image ⊤ = c.range.pow b := by
      ext; simp [Matrix.diagonal_apply, DFunLike.ite_apply, funext_iff, Classical.skolem]
    have := R.on_Γ (on_ker u); have := R.on_space; have := range_mem q; have := range_mem o.1
    rw [show f.map (c * ·) = f * Matrix.diagonal fun _ : b => c by ext1 p r; simp [(commute (u p r) q).eq], R.len_mul o.2 (m k) (m o.1), R.len_eq o.2,
      ← top_inf_eq (R.space.pow b), image_inf_pow (On.indep_compl R.on_space (hasMap_mat (m o.1))).symm .top_left, r, top_inf_eq, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂,
      inf_comm (c.range.pow b), inf_right_comm, rk_inf_pow (by sites), rk_inf_pow (by sites), Op.rk_range]; ring

end SteinbergForms.Twigs.Stage.Root
