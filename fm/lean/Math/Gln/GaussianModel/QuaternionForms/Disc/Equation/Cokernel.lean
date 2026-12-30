import Gln.GaussianModel.QuaternionForms.Disc.Equation.TowerMeasure

noncomputable section
namespace QuaternionForms.Equations
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open PowerSeries (X C)
open Series (inVar)
open scoped ENNReal PowerSeries Pointwise

variable {F D : Type} [VField F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] {S : Scaling F D} {A B P Q β : Profile D}
  {q : Const F} {b φ : (Const F)⟦X⟧} {u w : (𝒪 F)⟦X⟧} {a f : Pair F}

theorem exists_inVar_add (z : MvPowerSeries (Fin 2) (𝒪 F)) : ∃ r w, z = inVar 0 r + .X 1 * w := by
  obtain ⟨w, e⟩ : .X 1 ∣ z - inVar 0 (PowerSeries.mk fun n => z.coeff (.single 0 n)) := MvPowerSeries.X_dvd_iff.2 fun m e => by
    rw [show m = .single 0 (m 0) by ext i; fin_cases i <;> simp [e]]; simp
  exact ⟨_, w, sub_eq_iff_eq_add'.1 e⟩

variable [VComplete F] {Δ : Disc S}

structure Rescaled (Δ : Disc S) (β A : Profile D) (q : Const F) (b φ : (Const F)⟦X⟧) (u : (𝒪 F)⟦X⟧) (f : Pair F) : Prop where
  block : ConstBlock (Δ.K β) q b
  lies : Lies (range (Δ.frames 0)) (q, b)
  lies_vec : Lies (range (Δ.frames 0)) u
  lies_op : Lies (range (Δ.frames 0)) f
  apart : q ⫫ f
  ne : q ≠ 0
  mem : u ∈ Δ.K A
  red : Δ.residue.red.series u = φ
  square : ∀ w ∈ Δ.K A, ∃ r, atOrigin Δ.residue w - (𝒪.ofConst F).series φ * C r ∈ Δ.K β
  jet : IsJet (Δ.K β) (fun _ : Unit => b) u fun _ => f

set_option quotPrecheck false
local notation "q₁" => (C (𝒪.ofConst F (Δ.perm 1 • q)) : (𝒪 F)⟦X⟧)
local notation "f₁" => Δ.pair (Δ.perm 1 • f)
local notation "𝒟" => Δ.ideal (Δ.K β) 1 (Arg.var 0 : Arg 2 (𝒪.ofConst F))
local notation "𝒯" => 𝒟 ⊔ Δ.ideal (Δ.K A) (1 : Fin 2) (Arg.pt (Point.id F))

local notation "𝒩" => back (inVar 0) (vec Δ.toSeriesSpace 1 b) 𝒯

theorem tower_eq : 𝒯 = tower Δ.toSeriesSpace (Δ.K β.adj) (Δ.K A) 0 1 := congrArg (· ⊔ _) (Δ.𝒦_adj one_ne_zero)

namespace Rescaled

variable (h : Rescaled Δ β A q b φ u f)
include h

theorem two : IsBlock (inVar 0) 𝒟 q₁ (vec Δ.toSeriesSpace 1 b) := block_two (Δ.isKernel β) one_ne_zero h.lies h.block
theorem fresh : Δ.perm 1 • f ⫫ Δ.frames 0 := Δ.perm_apart (Δ.apart_others_of_lies h.lies_op) one_ne_zero
theorem fresh_const : Δ.perm 1 • q ⫫ Δ.frames 0 := Δ.perm_apart (Δ.apart_others_of_lies (lies_prod.1 h.lies).1) one_ne_zero
theorem apart_pair : Δ.perm 1 • q ⫫ f₁ := (Act.apply_apart (Δ.lies_pair.of_frame h.fresh_const).symm (h.apart.smul _).symm).symm
theorem comm : Commute q₁ f₁ := (Series.C_apart₁ (NHom.apart _ h.apart_pair)).comm

theorem jet_sub_mem (l : Lies (range (Δ.frames 0)) w) (j : IsJet (Δ.K β) (fun _ : Unit => b) w fun _ => a) :
    inVar 1 (Δ.perm 1 • w) - vec Δ.toSeriesSpace 1 b * inVar 0 (Δ.pair (Δ.perm 1 • a)) ∈ 𝒟 := by
  simpa using j.two (Δ.isKernel β) one_ne_zero (lies_prod.1 (lies_unit h.lies)).2 (Δ.apart_others_of_lies l)

theorem jet_mem (m : w ∈ Δ.K A) (l : Lies (range (Δ.frames 0)) w) (j : IsJet (Δ.K β) (fun _ : Unit => b) w fun _ => a) : Δ.pair (Δ.perm 1 • a) ∈ 𝒩 :=
  Submodule.mem_sup.2 ⟨_, neg_mem (h.jet_sub_mem l j), _, inVar_mem (j := 1) (Δ.isKernel A) (RIdeal.smul_mem_copy.2 m), by simp⟩

theorem colattice_columns : Colattice 𝒩 := by
  obtain ⟨_, _, _, H, l, -⟩ := exists_basis Δ.1 β.adj
  obtain ⟨_, _, _, G, k, -⟩ := exists_basis Δ.1 A
  have := (Δ.isKernel _).tower (Δ.isKernel _) zero_ne_one (y := .var 1) (x := .id F) (by simp) (by simp [Point.depth]) (by simp_all) H G
  rw [← tower, ← tower_eq, ← inVar_comp 0] at this
  obtain ⟨ι, H⟩ := exists_basis_back h.two le_sup_left this
  exact ⟨_, _, _, H.reindex (Fintype.equivFin _).symm⟩

omit h in
theorem origin_mem {z} (m : z ∈ 𝒟) : atOrigin Δ.residue z ∈ 𝒟 :=
  (Δ.series_ideal ((𝒪.ofConst F).comp Δ.residue.red) (c := 𝒪.ofConst F) (c' := 𝒪.ofConst F) (by ext1; simp) (.var 0)).le (RIdeal.mem_push _ m)

theorem square_two (m : w ∈ Δ.K A) {χ} (e : Δ.residue.red.series w = χ) (k : Lies (range (Δ.frames 0)) χ) :
    ∃ r, vec Δ.toSeriesSpace 1 χ - vec Δ.toSeriesSpace 1 φ * inVar 0 r ∈ 𝒟 := by
  obtain ⟨r, m⟩ := h.square _ m
  have l := Δ.residue.red.series.lies h.lies_vec
  have := (Δ.isKernel β).subst_mem (i := 1) m (.var 0 : Arg 2 (𝒪.ofConst F))
  rw [h.red] at l
  rw [atOrigin_apply, e, map_sub, map_mul, subst_vec one_ne_zero k, subst_vec one_ne_zero l, Δ.subst_C, Δ.arg_var] at this
  exact ⟨_, this⟩

theorem origin (m : w ∈ 𝒩) : ∃ r, q₁ * (atOrigin Δ.residue w - atOrigin Δ.residue f₁ * r) = 0 := by
  obtain ⟨g, e, l⟩ := (Δ.isKernel A).exists_img
  have key {χ} (d : Δ.residue.red.series g ∣ χ) (k : Lies (range (Δ.frames 0)) χ) :=
    d.elim fun t d => h.square_two (e.le (mul_mem_img g ((𝒪.ofConst F).series t))) (by simp [d]) k
  obtain ⟨n, d⟩ := Δ.exists_X_pow_mem_origin (c := .id _) A
  rw [PreDisc.ker, ← e, RIdeal.push_img, mem_img] at d
  rw [mem_back, SeriesSpace.IsKernel.ideal_eq e l, sup_comm, mem_img_sup] at m
  obtain ⟨z, m⟩ := m
  have lx (n : ℕ) : Lies (range (Δ.frames 0)) (X ^ n : (Const F)⟦X⟧) := lies_pow (.of_fixed (by simp))
  obtain ⟨r, k⟩ := span_of_powers (n := n) (f := vec Δ.toSeriesSpace 1 (Δ.residue.red.series g)) (φ := vec Δ.toSeriesSpace 1 φ) h.two exists_inVar_add
    (MvPowerSeries.commute_X _ _) (fun m _ => by simpa [vec, smul_pow'] using key (dvd_mul_right _ (X ^ m)) (lies_mul (NHom.lies _ l) (lx m)))
    (fun z m => (MvPowerSeries.commute_X z 1).eq ▸ RIdeal.mul_mem m _)
    (by simpa [vec, smul_pow'] using key (d.mul_right b) (lies_mul (lx n) (lies_prod.1 h.lies).2)) (atOrigin Δ.residue z)
  refine ⟨r, block_free h.two ?_⟩
  convert add_mem (add_mem (origin_mem m) k) (RIdeal.mul_mem (origin_mem (h.jet_sub_mem h.lies_vec h.jet)) (inVar 0 r)) using 1
  simp [← h.red, vec, atOrigin, Δ.subst_pt, NHom.comp_assoc, mul_sub, sub_mul, mul_assoc]

theorem columns_eq : 𝒩 = img (1 - q₁) ⊔ img f₁ := by
  have l : img (1 - q₁) ⊔ img f₁ ≤ 𝒩 :=
    sup_le ((back_self h.two).ge.trans fun _ m => Submodule.mem_sup_left (mem_back.1 m)) (img_le.2 (h.jet_mem h.mem h.lies_vec h.jet))
  have m : 1 - q₁ + f₁ * q₁ ∈ img (1 - q₁) ⊔ img f₁ := Submodule.add_mem_sup (self_mem_img _) (mul_mem_img _ _)
  refine l.antisymm' ((img_eq_of_origin Δ.residue h.colattice_columns (l m) fun w k => ?_).ge.trans (img_le.2 m))
  obtain ⟨r, e⟩ := h.origin k
  have o : atOrigin Δ.residue q₁ = q₁ := by simp [atOrigin]
  have c := o ▸ h.comm.map (atOrigin Δ.residue)
  have i := h.two.idem ()
  rw [map_add, map_sub, map_mul, map_one, o]
  generalize q₁ = p at *
  rw [mul_sub, sub_eq_zero, c.left_comm] at e
  refine ⟨(1 - p) * atOrigin Δ.residue w + p * r, ?_⟩
  simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_assoc, ← mul_assoc p p, i, ← e]; abel

theorem mem_columns : w ∈ 𝒩 ↔ q₁ * w ∈ img f₁ := by
  rw [h.columns_eq, mem_img_sup]
  have i := h.two.idem ()
  have c := h.comm
  generalize q₁ = p at *
  exact ⟨fun ⟨z, m⟩ => by simpa [mul_sub, ← mul_assoc, i] using c.mem_stab _ m, fun m => ⟨w, by simpa [sub_mul]⟩⟩

theorem colattice : Colattice (img f₁) := by
  obtain ⟨N, ⟨x, y⟩, e, p⟩ := exists_compression_apart ((smul_ne_zero_iff_ne _).2 h.ne) h.apart_pair
  let c := (Series.constHom Unit _).comp (𝒪.ofConst F)
  convert Finset.inf_induction (s := .univ) (f := fun i => RIdeal.colon 𝒩 (c (y i))) Δ.isKernel_top.colattice (fun _ h _ => h.inf)
    fun _ _ => h.colattice_columns.colon _
  ext w
  simp only [Submodule.mem_finsetInf, RIdeal.mem_colon, h.mem_columns]
  refine ⟨fun m i _ => h.comm.mem_stab _ ((c.apart ((prod_apart.1 p).2.apply i)).comm.mem_stab _ m), fun m => ?_⟩
  rw [← one_mul w, ← map_one c, ← e, map_sum, Finset.sum_mul]
  exact sum_mem fun i k => by simp only [map_mul, mul_assoc]; exact (c.apart ((prod_apart.1 p).1.apply i)).comm.mem_stab _ (m i k)

theorem spans (fit : β.adj.Fits A Q) : Δ.K Q ≤ img f₁ := by
  obtain ⟨g, e, l⟩ := (Δ.isKernel Q).exists_img
  refine e ▸ img_le.2 (mem_of_const_mul ((Series.constHom Unit _).comp (𝒪.ofConst F)) ((smul_ne_zero_iff_ne _).2 h.ne) h.apart_pair
    (l.of_frame h.fresh_const) (h.mem_columns.1 ?_))
  rw [mem_back, tower_eq]
  refine Δ.binomial (y := .pt (.id F)) fit zero_ne_one (by simp) (by simp) ?_
  simpa [vec, PreDisc.𝒦] using mul_inVar_mem (u := g) (Δ.isKernel Q) one_ne_zero ((𝒪.ofConst F).series.lies (lies_prod.1 h.lies).2) (by simp [← e])

theorem raises (fit : β.Fits P A) (B) : f₁ • Δ.K B ≤ Δ.K (B + P) := by
  obtain ⟨g, e, l⟩ := (Δ.isKernel B).exists_img
  obtain ⟨g', e', l'⟩ := (Δ.isKernel (B + P)).exists_img
  rw [← e, ← e', smul_img, img_le]
  exact mem_of_const_mul ((Series.constHom Unit _).comp (𝒪.ofConst F)) ((smul_ne_zero_iff_ne _).2 h.ne) (l'.of_frame h.fresh_const)
    (mul_apart h.apart_pair.symm (l.of_frame h.fresh_const).symm).symm
    (e' ▸ h.jet.mul_mem h.block (lies_unit h.lies) h.lies_vec fit h.mem (e ▸ self_mem_img g) ())

theorem len_eq (r : ‖q‖ = β.mass) (small : β.adj.mass ≤ 1) (k : a ⫫ Δ.frames) :
    SLen ⊤ (img f₁ ⊔ img (Δ.pair a)) = ∫⁻ σ, len ((S.move σ (.id F)).pair (.id F) a : F) ∂(β.mass⁻¹ • β.adj.conv A).measure := by
  have st := (Δ.isKernel β).arg₂_mem_stab (i := 1) (.var 0 : Arg 2 _) (.var 0) (.pt (.id F)) (by simp) k
  rw [← Δ.subst_pair (by simp) k, Δ.subst_pt] at st
  have p : Δ.pair a ⫫ (Δ.perm 1 • q, Δ.perm 1 • b) := (Δ.lies_perm h.lies 1).of_frame ((Δ.pair_apart_others k).symm.apply 0).symm
  obtain ⟨p, p'⟩ := apart_prod.1 p
  replace p' : inVar (0 : Fin 2) (Δ.pair a) ⫫ Δ.perm 1 • b := Series.inVar_apart p'
  replace p' : vec Δ.toSeriesSpace 1 b ⫫ inVar (0 : Fin 2) (Δ.pair a) := by simp only [vec, Fin.val_one]; apart
  have pos : 0 < β.mass := r ▸ norm_pos_iff.2 h.ne
  have := gauge_idem ((Series.constHom Unit _).comp (𝒪.ofConst F)) (J := img f₁ ⊔ img (Δ.pair a)) (q := Δ.perm 1 • q) SLen
    (fun x p => RIdeal.mem_stab_sup (NHom.apart _ (apart_prod.1 p).1).comm.mem_stab (NHom.apart _ (apart_prod.1 p).2).comm.mem_stab)
    (by rw [← smul_mul', show q * q = q from Const.ext (congrArg 𝒪.val (h.block.idem ()))]) ((smul_ne_zero_iff_ne _).2 h.ne)
    (apart_prod.2 ⟨h.apart_pair, p.symm⟩)
  rw [Profile.measure_smul, lintegral_smul_measure, ← len_tower Δ.1 small k, ← tower_eq, len_back h.two (le_sup_of_le_left le_sup_left),
    back_sup h.two le_sup_left (r := Δ.pair a) (by simpa using st)
      (by rw [sub_eq_zero.2 p'.symm.comm.eq]; simp),
    h.columns_eq, sup_assoc]
  erw [this]
  rw [smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), rank_smul, r, inv_mul_cancel₀ pos.ne']; simp

end Rescaled
end QuaternionForms.Equations
