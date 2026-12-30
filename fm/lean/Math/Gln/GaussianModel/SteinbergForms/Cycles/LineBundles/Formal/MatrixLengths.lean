import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.Formal.TensorCategory
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.Formal.Defs

noncomputable section
namespace SteinbergForms.Twigs.Base
open GaussianFoundations GaussianFoundations.Galois Maass Set Equiv Filter Topology Line
open GaussianFoundations.Laurent (Op)
open scoped Matrix Pointwise

variable {K : Lin} [Tensor K] [Complete K] [IsRich K] {G : DimGroup} {ι a b c d : Type} [Fintype ι] [DecidableEq ι] [Fintype a] [Fintype b] [Fintype c] [Fintype d]
  {B : Base K G ι} {X : Gen K} {w : ι → Width} {U : Set Site} {E E' : B.Line} {L : b → B.Line} {M : a → B.Line} {N : c → B.Line} {f : Matrix a b (Op K)}
  {h : Matrix b c (Op K)} {n : ℕ} {u : (Op K)ˣ}

set_option linter.unusedSectionVars false

theorem matrixRank_mul_le (f : Matrix a b (Op K)) (h : Matrix b c (Op K)) : marking₂ (f * h) ≤ marking₂ h := by
  rw [marking₂, mat_mul, Lin.Map.range, Lin.Map.image_comp]; exact Lin.Map.rk_image_le ..

theorem matrixRank_mul_le_left (f : Matrix a b (Op K)) (h : Matrix b c (Op K)) : marking₂ (f * h) ≤ marking₂ f := by
  rw [marking₂, mat_mul, Lin.Map.range, Lin.Map.image_comp]; exact rk_mono (Lin.Map.image_mono _ le_top)

variable (G) in
def vol (w : ι → Width) : ℝ := SteinbergForms.Forms.vol G.m fun s : ι × Fin 2 => w s.1 s.2

@[fun_prop] theorem continuous_vol : Continuous (vol G (ι := ι)) := by unfold vol SteinbergForms.Forms.vol; fun_prop

theorem vol_of_not (p : ¬0 ≤ w) : vol G w = 0 :=
  have ⟨j, k, l⟩ : ∃ j k, w j k < 0 := by simpa only [Pi.le_def, not_forall, not_le] using! p
  Finset.prod_eq_zero (Finset.mem_univ (j, k)) (by simp [l.le, G.m_pos.ne'])

theorem tendsto_volume_root_add (w : ι → Width) : Tendsto (fun n => widthVolume G (root n + w)) atTop (𝓝 (widthVolume G w)) :=
  ((show Continuous fun v : ι → Width => widthVolume G (v + w) by unfold widthVolume; fun_prop).tendsto' 0 _ (by simp)).comp tendsto_root

def secs (L : b → B.Line) : Set (b → Op K) := {v | ∀ j, v j ∈ Line.Hom 1 (L j)}

def lenOn (n : ℕ) (L : b → B.Line) (f : Matrix a b (Op K)) : ℝ := (B.len n).size ((f *ᵥ ·) '' secs L)

def length (L : b → B.Line) (f : Matrix a b (Op K)) : ℝ := limUnder (hyperfilter ℕ) (lenOn · L f)

open Classical in
def Line.mass (E : B.Line) (n : ℕ) : ℝ := if E.ok ∧ 0 ≤ E.width then widthVolume G (root n + E.width) else 0

open Classical in
def Line.vol (E : B.Line) : ℝ := if E.ok then Base.vol G E.width else 0

theorem tendsto_mass (E : B.Line) : Tendsto E.mass atTop (𝓝 E.vol) := by
  by_cases o : E.ok <;> by_cases p : 0 ≤ E.width <;> simp [funext (mass.eq_1 E), Line.vol, o, p, vol_of_not]
  exact (vol_eq p).symm.subst (motive := (Tendsto _ _ <| 𝓝 ·)) (tendsto_volume_root_add _)

theorem hom_eq (x : IsStar B.twigs X w) (i : (B.line X w).Iso E u) : (Line.Hom 1 E : Set (Op K)) = u.1 • (B.cl X.ops : Set (Op K)) := hom_line x.pos ▸
  Subset.antisymm (fun _ m => ⟨_, comp_mem i.2 m, u.mul_inv_cancel_left _⟩) (smul_set_subset_iff.2 fun _ => comp_mem i.1)

theorem eq_zero {x} (m : x ∈ Line.Hom 1 E) (p : ¬(E.ok ∧ 0 ≤ E.width)) : x = 0 := by_contra fun z => p ⟨(m.2 z).2, width_le m z⟩

theorem size_hom (E : B.Line) (n) : (B.len n).Bdd (ones (Line.Hom 1 E)) ∧ (B.len n).size (ones (Line.Hom 1 E)) = E.mass n := by
  rw [mass]; split_ifs with p
  · obtain ⟨X, u, x, -, i, -⟩ := Line.exists_star p.1 p.2 countable_empty (by simp)
    obtain ⟨b, l⟩ := (x.bdd n).of_cl (ones_subset le_rfl n)
    have k := b.image (row fun _ : Unit => u.1)
    have j := k.1.image (row fun _ : Unit => u⁻¹.1)
    simp only [← ones_smul, smul_smul, u.inv_mul, one_smul] at k j
    rw [hom_eq x i, ← x.size]; exact ⟨k.1, (k.2.trans l).antisymm ((b.subset fun _ m => subset_cl m).2.trans j.2)⟩
  have z : ones (Line.Hom 1 E : Set (Op K)) ⊆ {0} := fun _ m => funext fun _ => eq_zero m p
  exact ⟨Length.bdd ((finite_singleton _).subset z), Length.size_zero z⟩

theorem axes_subset {S : b → Set (Op K)} (l : ∀ j, S j ⊆ Line.Hom 1 (L j)) : axes S ⊆ secs L :=
  iUnion_subset fun j => image_subset_iff.2 fun _ m k => by by_cases e : k = j <;> simp [e, show _ ∈ Line.Hom 1 _ from l j m]

theorem size_sections_eq_sum_mass (L : b → B.Line) (n) : (B.len n).Bdd (secs L) ∧ (B.len n).size (secs L) = ∑ j, (L j).mass n := by
  obtain ⟨b, e⟩ := Length.size_axes fun j => (size_hom (L j) n).1
  have k := b.of_cl (S := secs L) fun _ m => Length.mem_cl_axes (Length.subset_cl <| m ·)
  exact ⟨k.1, (k.2.antisymm (k.1.subset (axes_subset fun _ => le_rfl)).2).trans (by simpa only [size_hom] using e)⟩

theorem bdd_image (L : b → B.Line) (f : Matrix a b (Op K)) (n) : (B.len n).Bdd ((f *ᵥ ·) '' secs L) := ((size_sections_eq_sum_mass L n).1.image f).1

theorem lenOn_eq {S : b → Set (Op K)} (l : ∀ j, S j ⊆ Line.Hom 1 (L j)) (k : ∀ j, ones (Line.Hom 1 (L j)) ⊆ (B.len n).cl (ones (S j))) (f : Matrix a b _) :
    lenOn n L f = (B.len n).size ((f *ᵥ ·) '' axes S) :=
  Length.size_congr (Length.image_cl f fun _ m => Length.mem_cl_axes fun j => k j (m j)) ((image_mono (axes_subset l)).trans Length.subset_cl)

theorem lenOn_line {X : b → Gen K} {w : b → ι → Width} (x : ∀ j, IsStar B.twigs (X j) (w j)) (f : Matrix a b _) :
    lenOn n (fun j => B.line (X j) (w j)) f = (B.len n).size ((f *ᵥ ·) '' axes (X · |>.ops)) :=
  lenOn_eq (fun j => hom_line (x j).pos ▸ subset_cl) (fun j => ones_subset (hom_line (x j).pos).le n) f

theorem tendsto_length (L : b → B.Line) (f : Matrix a b (Op K)) : Tendsto (lenOn · L f) (hyperfilter ℕ) (𝓝 (length L f)) := by
  obtain ⟨C, l⟩ := (tendsto_finsetSum .univ fun j _ => tendsto_mass (L j)).bddAbove_range
  obtain ⟨r, -, t⟩ := (isCompact_Icc (a := 0) (b := C)).ultrafilter_le_nhds' ((hyperfilter ℕ).map (lenOn · L f)) (Ultrafilter.mem_map.2 (univ_mem' fun n =>
    ⟨(bdd_image L f n).nonneg, ((size_sections_eq_sum_mass L n).1.image f).2.trans ((size_sections_eq_sum_mass L n).2.trans_le (l ⟨n, rfl⟩))⟩))
  exact tendsto_nhds_limUnder ⟨r, t⟩

theorem length_eq {r} (t : Tendsto (lenOn · L f) atTop (𝓝 r)) : length L f = r := tendsto_nhds_unique (tendsto_length ..) (t.mono_left Nat.hyperfilter_le_atTop)

def IsMap (L : b → B.Line) (M : a → B.Line) (f : Matrix a b (Op K)) : Prop := ∀ i j, f i j ∈ (L j).Hom (M i)

theorem IsMap.image (m : IsMap L M f) : (f *ᵥ ·) '' secs L ⊆ secs M := image_subset_iff.2 fun _ h i => sum_mem fun j _ => comp_mem (m i j) (h j)

theorem IsMap.mul (m : IsMap L M f) (k : IsMap N L h) : IsMap N M (f * h) := fun i l => sum_mem fun j _ => comp_mem (m i j) (k j l)

theorem image_mul (f : Matrix a b (Op K)) (h : Matrix b c (Op K)) (S) : ((f * h) *ᵥ ·) '' S = (f *ᵥ ·) '' ((h *ᵥ ·) '' S) := by simp [image_image]

theorem length_left (f : Matrix a b (Op K)) : length N (f * h) ≤ length N h := le_of_tendsto_of_tendsto' (tendsto_length ..) (tendsto_length ..) fun n =>
  (congrArg _ (image_mul ..)).trans_le ((bdd_image N h n).image f).2

theorem lenOn_right (m : IsMap N L h) : lenOn n N (f * h) ≤ lenOn n L f := ((bdd_image L f n).subset ((image_mul ..).trans_subset (image_mono m.image))).2

theorem length_right (m : IsMap N L h) : length N (f * h) ≤ length L f := le_of_tendsto_of_tendsto' (tendsto_length ..) (tendsto_length ..) fun _ => lenOn_right m

theorem length_kernel (m : IsMap N L h) (f : Matrix a b (Op K)) : length L f + length N h ≤ ∑ j, (L j).vol + length N (f * h) :=
  le_of_tendsto_of_tendsto' ((tendsto_length ..).add (tendsto_length ..))
    (((tendsto_finsetSum _ fun j _ => tendsto_mass (L j)).mono_left Nat.hyperfilter_le_atTop).add (tendsto_length ..)) fun n => by
      simpa only [(size_sections_eq_sum_mass L n).2, ← image_mul] using! (size_sections_eq_sum_mass L n).1.kernel m.image f

theorem lenOn_congr (e : E.ok) (e' : E'.ok) (w : E.width = E'.width) (o : ∀ p q, On (E.sites ∪ E'.sites)ᶜ (f p q).graph) :
    lenOn n (fun _ => E) f = lenOn n (fun _ => E') f := by
  classical
  obtain ⟨U, l, c, o⟩ := On.exists_countable_family fun p : a × b => o p.1 p.2
  obtain ⟨u, i, q⟩ := Line.exists_iso e e' w c (by sites)
  have le {E E' : B.Line} {u : (Op K)ˣ} (m : u.1 ∈ E.Hom E') (q : On Uᶜ u.1.graph) : lenOn n (fun _ => E) f ≤ lenOn n (fun _ => E') f := by
    refine le_trans ?_ (((bdd_image (fun _ => E) _ n).image (.diagonal fun _ : a => u⁻¹.1)).2.trans (lenOn_right (h := .diagonal fun _ => u.1)
      fun i j => by by_cases e : i = j <;> simp [e, m]))
    rw [← image_mul]; exact (congrArg (lenOn n _) (Matrix.ext fun i j => by simp [(commute (o (i, j)) q).eq])).le
  exact (le i.1 q).antisymm (le i.2 (op_inv q))

theorem le_lenOn (e : E.ok) (w : E.width = root n) (o : ∀ p q, On E.sitesᶜ (f p q).graph) (m) : B.len n f ≤ lenOn m (fun _ => E) f := by
  obtain ⟨X, x, q, κ, _, y, i, l⟩ := B.transfer f n m
  rw [lenOn_congr (E' := B.line X _) e x.pos w fun _ _ => by rw [sites_line, compl_union]; exact On.inter (o ..) (q ..)]
  exact l.trans ((bdd_image ..).le (range_subset_iff.2 fun k => ⟨_, axes_subset (fun _ => hom_line x.pos ▸ subset_cl) (mem_iUnion.2 ⟨k.1, _, i k.2, rfl⟩),
    by ext1; simp [twist]⟩))

theorem tendsto_root_len (e : E.ok) (w : E.width = root n) (o : ∀ p q, On E.sitesᶜ (f p q).graph) : Tendsto (lenOn · (fun _ => E) f) atTop (𝓝 (B.len n f)) := by
  have t := (((tendsto_volume_root_add (G := G) (root n : ι → _)).sub_const (widthVolume G (root n : ι → _))).const_mul (Fintype.card b : ℝ)).const_add (B.len n f)
  rw [sub_self, mul_zero, add_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (le_lenOn e w o) fun m => ?_
  obtain ⟨X, x, q, r, h, z, i, l⟩ := B.spans f n m
  have k := (size_sections_eq_sum_mass (fun _ : b => B.line X (root n)) m).1.kernel (B := cols h)
    (range_subset_iff.2 fun k j => (hom_line x.pos).ge ((x.subset_iff (S := {_})).2 (i j k) rfl)) f
  rw [← cols_mul, Length.size_cols, Length.size_cols, z, Length.zero, (size_sections_eq_sum_mass ..).2, ← lenOn,
    ← lenOn_congr (E' := B.line X _) e x.pos w fun _ _ => by rw [sites_line, compl_union]; exact On.inter (o ..) (q ..)] at k
  simp [mass, x.pos, x.nonneg] at k; linarith

theorem length_root (e : E.ok) (w : E.width = root n) (o : ∀ p q, On E.sitesᶜ (f p q).graph) : length (fun _ => E) f = B.len n f := length_eq (tendsto_root_len e w o)

theorem exists_sections {r} (l : r < lenOn n L f) (c : U.Countable) (d : ∀ j, Disjoint U (L j).sites) (o : ∀ p q, On Uᶜ (f p q).graph) :
    ∃ (c : Type) (_ : Fintype c) (h : Matrix b c (Op K)), IsMap 1 L h ∧ (∀ p q, On Uᶜ (h p q).graph) ∧ r < B.len n (f * h) := by
  by_contra! k
  refine l.not_ge (Length.size_le fun {κ} _ x s => ?_).2
  choose v m e using range_subset_iff.1 s
  obtain ⟨g, fix, same, q⟩ := exists_move c (countable_iUnion (L · |>.countable)) (by simpa) (fun p : a × b => o p.1 p.2) fun p : κ × b => v p.1 p.2
  rw [← (B.len n).smul g]
  convert k κ ‹_› (.of fun j q => g • v q j) (fun j q => by simpa [Line.smul_eq fun s m => fix s (mem_iUnion.2 ⟨j, m⟩)] using Line.smul_mem g (m q j)) fun j k => q (k, j)
  ext1 p q; simp [← show _ = x p q from congrFun (e q) p, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.smul_sum, same (p, _)]

theorem IsMap.twist (m : IsMap 1 L h) (e : E.ok) (d : ∀ j, Disjoint E.sites (L j).sites) (o : ∀ p q, On E.sitesᶜ (h p q).graph) : IsMap (fun _ => E) (L · * E) h :=
  fun j q => by simpa using twist_mem (m j q) e (by simpa using (d j).symm) (o j q)

theorem lenOn_le (e : E.ok) (w : E.width = root n) (d : ∀ j, Disjoint E.sites (L j).sites) (o : ∀ p q, On E.sitesᶜ (f p q).graph) :
    lenOn n L f ≤ length (L · * E) f := le_of_forall_lt fun _ l =>
  have ⟨_, _, h, m, q, l⟩ := exists_sections l E.countable d o
  l.trans_le ((length_root (f := f * h) e w fun _ _ => op_sum fun _ => op_mul (o ..) (q ..)).ge.trans (length_right (m.twist e d q)))

theorem length_twist (e : E.ok) (w : E.width = root n) (d : ∀ j, Disjoint E.sites (L j).sites) (o : ∀ p q, On E.sitesᶜ (f p q).graph)
    (l : ∀ j, (L j).ok ∧ 0 ≤ (L j).width) : length (L · * E) f = lenOn n L f := by
  classical
  refine (lenOn_le e w d o).antisymm' (le_of_forall_pos_le_add fun ε p => ?_)
  obtain ⟨_, _, h, m, q, k⟩ := exists_sections (f := (1 : Matrix b b _)) (sub_lt_self (lenOn n L _) p) E.countable d fun _ _ => by rw [Matrix.one_apply]; split <;> simp
  have := length_kernel (m.twist e d q) f
  grw [length_root e w q, length_root (f := f * h) e w fun _ _ => op_sum fun _ => op_mul (o ..) (q ..),
    (bdd_image L f n).le ((cols_mul f h).trans_subset (image_mono (range_subset_iff.2 fun q j => m j q)))] at this
  have v (j) : (L j * E).vol = (L j).mass n := by
    simpa [vol, Line.vol, mass, wellFormed_mul_iff, l, e, (d j).symm, w, add_comm] using! vol_eq (G := G) (add_nonneg (l j).2 fun j => (root_pos n j).le)
  simp [lenOn, size_sections_eq_sum_mass, v] at k this ⊢; linarith

theorem length_le (m : IsMap L M f) (l : ∀ i, (M i).width ≤ w) : length L f ≤ vol G w * marking₂ f := by
  classical
  by_cases p : 0 ≤ w
  swap; exact le_of_tendsto' (tendsto_length ..) fun n => (Length.size_zero (m.image.trans fun _ m => funext fun i =>
    eq_zero (m i) fun k => p (k.2.trans (l i)))).trans_le (by simp [vol_of_not p])
  obtain ⟨X, x, -⟩ := B.exists_star p countable_empty
  have (i : a) : ∃ u : (Op K)ˣ, ∀ s ∈ Line.Hom 1 (M i), u * s ∈ B.cl X.ops := by
    by_cases o : (M i).ok
    · obtain ⟨_, m, u, rfl⟩ := exists_unit (M := B.line X w) o x.pos (l i)
      exact ⟨u, fun _ k => (hom_line x.pos).le (comp_mem m k)⟩
    exact ⟨1, fun _ k => by simp [eq_zero k (o ·.1)]⟩
  choose u k using this
  rw [vol, vol_eq p]
  refine le_of_eq_of_le (congrArg _ (by ext1; simp)) ((length_left (h := Matrix.diagonal (u · |>.1) * f) (.diagonal fun i => (u i)⁻¹.1)).trans
    (le_of_tendsto_of_tendsto' (tendsto_length L _) (((tendsto_volume_root_add w).mono_left Nat.hyperfilter_le_atTop).mul_const _) fun n => ?_))
  refine (x.size_le n fun v h i => ?_).trans (mul_le_mul_of_nonneg_left (matrixRank_mul_le ..) (x.volume_root_add_pos n).le)
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]; exact k i _ (m.image ⟨v, h, rfl⟩ i)

theorem le_length (m : IsMap L M f) (l : ∀ j, w ≤ (L j).width) : vol G w * marking₂ f ≤ length L f := by
  classical
  by_cases p : 0 ≤ w
  swap; simpa [vol_of_not p] using ge_of_tendsto' (tendsto_length L f) fun n => (bdd_image ..).nonneg
  obtain ⟨X, x, -⟩ := B.exists_star p countable_empty
  have (j : b) : ∃ u ∈ (B.line X w).Hom (L j), ∃ v, ∀ i, f i j * u * v = f i j := by
    by_cases o : (L j).ok
    · obtain ⟨_, m, u, rfl⟩ := exists_unit (L := B.line X w) x.pos o (l j)
      exact ⟨u, m, u⁻¹.1, by simp⟩
    exact ⟨0, zero_mem _, 0, fun i => by simp [of_not_not fun z => o ((m i j).2 z).1]⟩
  choose u k v e using this
  rw [vol, vol_eq p]
  refine (le_of_tendsto_of_tendsto' (((tendsto_volume_root_add w).mono_left Nat.hyperfilter_le_atTop).mul_const _) (tendsto_length ..) fun n => ?_).trans
    (length_right (N := fun _ => B.line X w) (h := .diagonal u) fun i j => by by_cases e : i = j <;> simp [e, k])
  have := x.volume_root_add_pos n
  grw [lenOn_line fun _ => x, ← x.le_size, ← matrixRank_mul_le_left (f * _) (.diagonal v)]
  exact (congrArg (_ * marking₂ ·) (by ext1; simp [e])).le

theorem length_smul (g : Perm Site) : length (g • L) (f.map (g • ·)) = length L f := by
  suffices ∀ n, lenOn n (g • L) (f.map (g • ·)) = lenOn n L f by simp only [length, this]
  intro n
  rw [lenOn, lenOn, ← Length.size_map (φ := (g • ·)) ((B.len n).smul g) (_ '' secs L), show secs (g • L) = ((g • ·) ∘ ·) '' secs L from
    Subset.antisymm (fun v m => ⟨(g⁻¹ • v ·), fun j => by simpa using Line.smul_mem g⁻¹ (m j), by ext1; simp⟩) (image_subset_iff.2 fun v m j => by
      simpa using Line.smul_mem g (m j)),
    image_image, image_image]
  exact congrArg _ (image_congr fun _ _ => funext (by simp [Matrix.mulVec, dotProduct, Finset.smul_sum]))

theorem length_const {x : Op K} (k : B.const x.graph) (o : On Uᶜ x.graph) (s : ∀ j, (L j).sites ⊆ U) (q : ∀ i j, On U (f i j).graph) :
    length L (f.map (x * ·)) = ‖x‖ * length L f := by
  obtain ⟨V, l, c, o⟩ := On.exists_countable o
  have (j : b) : ∃ S : Set (Op K), S ⊆ Line.Hom 1 (L j) ∧ Line.Hom 1 (L j) ≤ B.cl S ∧ ∀ s ∈ S, On Vᶜ s.graph := by
    by_cases p : (L j).ok ∧ 0 ≤ (L j).width
    swap; exact ⟨∅, by simp, fun _ m => eq_zero m p ▸ zero_mem _, nofun⟩
    obtain ⟨X, u, x, d, i, o⟩ := Line.exists_star p.1 p.2 c (by sites [s j])
    exact ⟨u.1 • X.ops, hom_eq x i ▸ smul_set_mono subset_cl,
      (hom_eq x i).trans_subset (smul_set_subset_iff.2 fun _ m => mul_mem_cl m fun _ k => subset_cl ⟨_, k, rfl⟩),
      forall_mem_image.2 fun _ m => op_mul o (On.compl (X.on m) d)⟩
  choose S a b on using this
  refine tendsto_nhds_unique (tendsto_length ..) (((tendsto_length L f).const_mul _).congr fun n => ?_)
  rw [lenOn_eq a fun j => ones_subset (b j) n, lenOn_eq a fun j => ones_subset (b j) n, ← Length.size_image (φ := ((x * ·) ∘ ·)) (show 0 ≤ ‖x‖ from rk_nonneg _), image_image]
  · congr; ext : 2; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  refine fun g m => (B.len n).const (U := Vᶜ) k (by simpa) fun p r => ?_
  obtain ⟨_, i, e⟩ := m ⟨r, rfl⟩
  obtain ⟨j, y, m, rfl⟩ := mem_iUnion.1 i
  simpa [← show _ = g p r from congrFun e p] using op_mul (On.mono (q p j) (by sites)) (on j y m)

theorem length_blocks (L : b → B.Line) (N : c → B.Line) (f : Matrix a b (Op K)) (g : Matrix d c (Op K)) (h) :
    length (Sum.elim L N) (.fromBlocks f 0 0 g) = length L f + length N g ∧ length L f + length N g ≤ length (Sum.elim L N) (.fromBlocks f h 0 g) := by
  classical
  have le (h) : length L f + length N g ≤ length (Sum.elim L N) (.fromBlocks f h 0 g) :=
    le_of_tendsto_of_tendsto' ((tendsto_length ..).add (tendsto_length ..)) (tendsto_length ..) fun n => by
      have b := bdd_image (Sum.elim L N) (.fromBlocks f h 0 g) n
      have k := b.kernel (B := (Matrix.fromRows f (0 : Matrix d _ _) *ᵥ ·) '' secs L)
        (image_subset_iff.2 fun v m => ⟨Sum.elim v 0, Sum.rec m fun _ => zero_mem _, by simp [Matrix.fromBlocks_mulVec]⟩) (.fromCols (0 : Matrix d a _) 1)
      grw [Length.size_zero (S := _ '' (_ '' secs L)) (by simp), ← ((b.image _).1.subset (S := (g *ᵥ ·) '' secs N) (image_subset_iff.2 fun v m =>
        ⟨_, ⟨Sum.elim 0 v, Sum.rec (fun _ => zero_mem _) m, rfl⟩, by simp [Matrix.fromBlocks_mulVec]⟩)).2,
        ← ((bdd_image L (.fromRows f 0) n).image (.fromCols (1 : Matrix a a _) (0 : Matrix a d _))).2] at k
      simpa [image_image, lenOn, add_comm] using k
  refine ⟨(le 0).antisymm' (le_of_tendsto_of_tendsto' (tendsto_length ..) ((tendsto_length ..).add (tendsto_length ..)) fun n => ?_), le h⟩
  obtain ⟨⟨x, p⟩, y, q⟩ := And.intro ((bdd_image L f n).image (.fromRows (1 : Matrix a a _) (0 : Matrix d a _))) ((bdd_image N g n).image (.fromRows (0 : Matrix a d _) (1 : Matrix d d _)))
  have k := x.union_le y (empty_subset _) (empty_subset _)
  grw [Length.size_zero (empty_subset _), add_zero, p, q] at k
  refine ((x.union y).of_cl (image_subset_iff.2 fun v m => mem_preimage.2 ?_)).2.trans k
  rw [show Matrix.fromBlocks f 0 0 g *ᵥ v = ∑ i, ![Sum.elim (f *ᵥ v ∘ .inl) 0, Sum.elim 0 (g *ᵥ v ∘ .inr)] i by ext1 (_ | _) <;> simp [Matrix.fromBlocks_mulVec]]
  exact Length.sum_mem_cl (Fin.forall_fin_two.2 ⟨Length.subset_cl (.inl ⟨_, ⟨v ∘ .inl, (m <| .inl ·), rfl⟩, by simp⟩),
    Length.subset_cl (.inr ⟨_, ⟨v ∘ .inr, (m <| .inr ·), rfl⟩, by simp⟩)⟩)

end SteinbergForms.Twigs.Base
