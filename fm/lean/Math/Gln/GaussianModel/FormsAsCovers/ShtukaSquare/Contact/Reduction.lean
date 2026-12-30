import Gln.GaussianModel.AllRanks.Weight.Points.UltraproductLimit
import Gln.GaussianModel.AllRanks.AmbientModel.ErrorTermRules
import Gln.GaussianModel.QuaternionForms.Length.Theorems
import Gln.GaussianModel.QuaternionForms.Length.Matrix.UltraproductLimit
import Gln.GaussianModel.QuaternionForms.Length.Matrix.ChangeOfField
import Gln.GaussianModel.Foundations.Ultralimits.Quotient

noncomputable section

namespace FormsAsCovers.Blur.Contact

open Grand GaussianFoundations GaussianFoundations.Laurent Filter Topology Function MulOpposite Matrix
open QuaternionForms hiding red
open GaussianFoundations.Laurent.Converse (line mem_line line_le)

variable {E : Type} [VField E] {ι κ : Type} [Finite ι] [Finite κ] {θ θ' : {θ : ℝ // 0 < θ}} {X Y : (lin E).Sub ι}

variable (E ι) in
def vals : (ι → 𝒪 E) →ₗ[(𝒪 E)ᵐᵒᵖ] ι → E := ⟨⟨fun x i => x i, fun _ _ => rfl⟩, fun _ _ => rfl⟩

def lat (X : (lin E).Sub ι) : Submodule (𝒪 E)ᵐᵒᵖ (ι → 𝒪 E) := ((Converse.mod X).restrictScalars _).comap (vals E ι)

omit [Finite ι] in
theorem mem_lat {x} : x ∈ lat X ↔ (fun i => (x i : E)) ∈ X := .rfl

theorem saturated_lat (X : (lin E).Sub ι) : Saturated (lat X) := Gauge.Closed.comap (saturated_restrictScalars (saturated_iff_fg.2 (Converse.fg_mod X))) _

theorem exists_denominator (x : ι → E) : ∃ (c : 𝒪 E) (y : ι → 𝒪 E), IsUnit (c : E) ∧ (fun i => (y i : E)) = fun i => x i * c := by
  suffices ∃ c : E, 0 ≤ v c ∧ IsUnit c ∧ ∀ i, 0 ≤ v (x i * c) from let ⟨c, a, u, h⟩ := this; ⟨.mk c a, fun i => .mk _ (h i), u, rfl⟩
  classical
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∃ c : E, 0 ≤ v c ∧ IsUnit c ∧ ∀ i ∈ s, 0 ≤ v (x i * c) by simpa using this .univ
  refine Finset.induction ⟨1, by simp⟩ fun i s _ ⟨c, a, u, h⟩ => ?_
  obtain ⟨b, d, p, q, e⟩ := Valued.LengthLaw.exists_inverse_int (x i * c)
  refine ⟨c * d, v_mul_nonneg a q, u.mul (.of_mul_eq_one_right _ e), ?_⟩
  simp only [Finset.forall_mem_insert, ← mul_assoc]
  rw [add_mul, ← eq_sub_iff_add_eq] at e
  exact ⟨e ▸ le_v_sub (by simp) (v_mul_nonneg p q), fun j m => v_mul_nonneg (h j m) q⟩

theorem Rk_lat (X : (lin E).Sub ι) : Rk (lat X) ⊥ = .ofReal (rk X) := by
  induction X using Converse.coord_induction with
  | bot => rw [show lat (⊥ : (lin E).Sub ι) = ⊥ from bot_unique fun x h => funext fun i => 𝒪.ext (congrFun (Lin.Sub.mem_bot.1 (mem_lat.1 h)) i)]; simp
  | step X i ih =>
    rw [← Rk.map_add_ker (LinearMap.proj i), ← rk_exact (.pull fun _ : Unit => i) X, ENNReal.ofReal_add (rk_nonneg _) (rk_nonneg _), ← ih, add_comm]
    congr 1
    · congr 1; ext x; simp [mem_lat, funext_iff, ← 𝒪.coe_inj]
    obtain ⟨e, int, idem, h⟩ := exists_int_idem (X.map (.pull fun _ : Unit => i))
    obtain ⟨x, m, k⟩ := Lin.Sub.mem_map.1 (ran_le.1 h.le)
    obtain ⟨c, y, u, d⟩ := exists_denominator x
    rw [← h, rk_ran]
    refine le_antisymm ((Rk.mono_left (X' := img (𝒪.mk e int)) ?_).trans (by simp)) (le_trans ?_ (Rk.mono_left (X := img (y i)) ?_))
    · rintro _ ⟨z, m, rfl⟩
      exact mem_img.2 ⟨z i, 𝒪.ext ((ran_le_idem idem).1 (h ▸ ran_le.2 (Lin.Sub.mem_map.2 ⟨_, mem_lat.1 m, by ext; simp⟩))).symm⟩
    · simp [congrFun d i, show x i = e by simpa using congrFun k (), rank_mul_unit u]
    · exact img_le.2 ⟨y, mem_lat.2 (d ▸ Converse.mul_mem m _), rfl⟩

variable (E θ) in
abbrev Res : Type := 𝒪 E ⧸ mulϖ θ.1 (⊤ : RIdeal (𝒪 E))

variable (E ι θ) in
def res : (ι → 𝒪 E) →ₗ[(𝒪 E)ᵐᵒᵖ] ι → Res E θ := (Submodule.mkQ _).compLeft ι

omit [Finite ι] in
theorem res_surjective : Surjective (res E ι θ) := (Submodule.mkQ_surjective _).comp_left

theorem ker_res : (res E ι θ).ker = mulϖ θ ⊤ := by ext; simp [res, funext_iff]

theorem Len_res (X : (lin E).Sub ι) : Len ((lat X).map (res E ι θ)) ⊥ = .ofReal (θ * rk X) := by
  rw [Len.map_bot, ker_res, ← Len.self_inf, (saturated_lat X).inf_mulϖ, inf_top_eq, ENNReal.ofReal_mul θ.2.le, ← Rk_lat,
    ← saturated_bot_pi.Len_level (saturated_lat X).fg, sup_bot_eq]

theorem res_top : (lat (⊤ : (lin E).Sub ι)).map (res E ι θ) = ⊤ :=
  top_unique fun x _ => (res_surjective x).imp fun _ h => ⟨mem_lat.2 (by simp), h⟩

theorem Len_ne_top (N : Submodule (𝒪 E)ᵐᵒᵖ (ι → Res E θ)) : Len N ⊥ ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [← res_top, Len_res]; exact ENNReal.ofReal_ne_top) (Len.mono_left le_top)

variable (E θ) in
def prerank : Prerank (Lin.ofModule (𝒪 E)ᵐᵒᵖ (Res E θ)) where
  rank X := (Len (Lin.Sub.ofModule.symm X) ⊥).toReal / θ
  top := by rw [OrderIso.map_top, ← res_top, Len_res]; simp [θ.2.le, θ.2.ne']
  exact f X := by
    obtain ⟨X, rfl⟩ := Lin.Sub.ofModule.surjective X
    rw [← add_div, ← ENNReal.toReal_add (Len_ne_top _) (Len_ne_top _), Lin.Sub.map_ofModule, add_comm]
    simp only [OrderIso.symm_apply_apply]
    rw [← Len.map_add_ker (f.linearMap _) X]; congr 4
  mono h := div_le_div_of_nonneg_right (ENNReal.toReal_mono (Len_ne_top _) (Len.mono_left (Lin.Sub.ofModule.symm.monotone h))) θ.2.le

variable (θ) in
def red : Spec (lin E) (prerank E θ).Quot where
  toLax := (prerank E θ).proj.toLax.comp {
    toFun {ι} _ X := Lin.Sub.ofModule ((lat X).map (res E ι θ))
    map_top := by simp [res_top]
    map_bot := bot_unique <| by
      rintro _ ⟨x, h, rfl⟩
      simp [show x = 0 from funext fun i => 𝒪.ext (congrFun (Lin.Sub.mem_bot.1 (mem_lat.1 h)) i)]
    le_comap {ι κ _ _ f X Y} h := by
      rintro _ ⟨x, m, rfl⟩
      refine Lin.Sub.mem_comap.2 ⟨f.app x, mem_lat.2 ?_, funext fun k => (f.app_natural (Submodule.mkQ _).toAddMonoidHom x k).symm⟩
      convert Lin.Sub.mem_comap.1 (h (mem_lat.1 m)) using 1
      exact funext fun k => (f.app_natural (𝒪.incl E).toRingHom.toAddMonoidHom x k).symm }
  rk_eq X := ((prerank E θ).rk_proj _).trans (by simp [prerank, Len_res, θ.2.le, θ.2.ne'])

theorem excess_reduction_eq_len (X Y : (lin E).Sub ι) : .ofReal (θ * exc (red θ X) (red θ Y)) = Len (lat X) (mulϖ θ ⊤ ⊔ lat Y) := by
  have h := Len.sup_left ((lat Y).map (res E ι θ)) ((lat X).map (res E ι θ)) ⊥
  rw [sup_bot_eq, Len.map_left _ (lat X), Submodule.comap_map_eq, ker_res, sup_comm, sup_comm (lat Y)] at h
  have fin := (ENNReal.add_ne_top.1 (h ▸ Len_ne_top _)).2
  rw [show exc (red θ X) (red θ Y) = _ from (prerank E θ).excess_proj₂ _ _]
  simp only [prerank, OrderIso.map_sup, OrderIso.symm_apply_apply]
  rw [h, ENNReal.toReal_add (Len_ne_top _) fin, ← sub_div, add_sub_cancel_left, mul_div_cancel₀ _ θ.2.ne', ENNReal.ofReal_toReal fin]

attribute [irreducible] red

variable [Fintype ι] {e f : Matrix ι ι E}

structure IsProj (X : (lin E).Sub ι) (e : Matrix ι ι E) : Prop where
  int : 0 ≤ Mx.v e
  mem (x) : e *ᵥ x ∈ X
  fix {x} : x ∈ X → e *ᵥ x = x

omit [Finite ι] in
theorem vals_mulVec (a : Matrix ι ι (𝒪 E)) (x) : (fun i => ((a *ᵥ x) i : E)) = Mx.val a *ᵥ fun i => (x i : E) :=
  funext ((𝒪.incl E).toRingHom.map_mulVec a x)

omit [Finite ι] in
theorem mulVec_eq_sum {R : Type} [Ring R] (a : Matrix ι ι R) (x) : a *ᵥ x = ∑ j, op (x j) • (a · j) := by ext; simp [mulVec, dotProduct]

omit [Finite ι] in
theorem mulVec_mem (h : ∀ j, (e · j) ∈ X) (x) : e *ᵥ x ∈ X :=
  mulVec_eq_sum e x ▸ (Converse.mod X).sum_mem fun j _ => (Converse.mod X).smul_mem _ (h j)

theorem exists_isProj (X : (lin E).Sub ι) : ∃ e, IsProj X e := by
  classical
  obtain ⟨N, c, -⟩ := (saturated_lat X).exists_isCompl
  let p := (lat X).projection N c.symm
  let e : Matrix ι ι (𝒪 E) := .of fun i j => p (Pi.single j 1) i
  refine ⟨Mx.val e, Mx.v_val e, mulVec_mem fun j => mem_lat.1 (Submodule.projection_apply_mem c.symm _), fun {x} m => ?_⟩
  obtain ⟨d, y, u, k⟩ := exists_denominator x
  have : e *ᵥ y = y := by
    refine Eq.trans ?_ (Submodule.projection_apply_of_mem_left c.symm (mem_lat.2 (k ▸ Converse.mul_mem m _)))
    conv_rhs => rw [← one_mulVec y, mulVec_eq_sum, map_sum]
    rw [mulVec_eq_sum]; congr 1; ext1 j; rw [map_smul]; congr 1; change p _ = p _; congr 1; ext1 i; simp [Pi.single_apply, one_apply]
  have h := vals_mulVec e y
  rw [this, k] at h
  exact funext fun i => u.mul_right_cancel ((congrFun h i).trans (congrFun ((Mx.lin (Mx.val e)).map_smul (op (d : E)) x) i)).symm

namespace IsProj

theorem bot : IsProj (⊥ : (lin E).Sub ι) 0 := ⟨by simp, by simp, by simp +contextual⟩

omit [Finite ι] in
theorem idem (h : IsProj X e) : e * e = e := by classical exact ext_of_mulVec_single fun _ => by rw [← mulVec_mulVec, h.fix (h.mem _)]

protected theorem perm (h : IsProj X e) (g : 𝔖) : IsProj (perm g X) (g • e) := by
  have k x : (g • e) *ᵥ x = g • (e *ᵥ g⁻¹ • x) := by ext; simp [mulVec, dotProduct, Finset.smul_sum]
  exact ⟨by simpa using h.int, fun x => by simpa [Converse.perm_eq, k] using h.mem _, fun m => by rw [k, h.fix (Converse.mem_smul.1 m), smul_inv_smul]⟩

theorem excess_reduction_eq_card_sub (h : IsProj X e) (k : IsProj Y f) : exc (red θ X) (red θ Y) = Fintype.card ι - Mx.lenTo θ (e - f * e) / θ := by
  lift e to Matrix ι ι (𝒪 E) using h.int
  lift f to Matrix ι ι (𝒪 E) using k.int
  have fix {Z : (lin E).Sub ι} {a : Matrix ι ι (𝒪 E)} (h : IsProj Z (Mx.val a)) {x} (m : x ∈ lat Z) : a *ᵥ x = x :=
    funext fun i => 𝒪.ext (congrFun ((vals_mulVec a x).trans (h.fix (mem_lat.1 m))) i)
  have mem {Z : (lin E).Sub ι} {a : Matrix ι ι (𝒪 E)} (h : IsProj Z (Mx.val a)) x : a *ᵥ x ∈ lat Z := by rw [mem_lat, vals_mulVec]; exact h.mem _
  obtain ⟨q, hq⟩ : ∃ q : Module.End (𝒪 E)ᵐᵒᵖ (ι → 𝒪 E), ∀ x, q x = x - f *ᵥ x := ⟨.id - Mx.lin f, fun _ => rfl⟩
  have a : Mx.img (e - f * e) = (lat X).map q := by
    ext; simp only [Mx.mem_img, sub_mulVec, ← mulVec_mulVec, Submodule.mem_map, hq]
    exact ⟨fun ⟨x, m⟩ => ⟨e *ᵥ x, mem h x, m⟩, fun ⟨x, m, l⟩ => ⟨x, by rwa [fix h m]⟩⟩
  have b : (mulϖ θ.1 (⊤ : Submodule (𝒪 E)ᵐᵒᵖ (ι → 𝒪 E))).comap q = mulϖ θ.1 ⊤ ⊔ lat Y := by
    refine le_antisymm (fun x m => ?_) (sup_le (fun x m => ?_) fun x m => ?_)
    · rw [Submodule.mem_comap] at m; rw [Submodule.mem_sup]; exact ⟨q x, m, f *ᵥ x, mem k x, by simp [hq]⟩
    · obtain ⟨c, l, -, y, -, rfl⟩ := mem_mulϖ.1 m
      rw [Submodule.mem_comap, map_smul]; exact smul_mem_mulϖ l trivial
    · simp [hq, fix k m]
  have := excess_reduction_eq_len (θ := θ) X Y
  rw [← b, ← Len.map_left, ← a, Mx.Len_img_mulϖ, Mx.poleAt_eq_sub_lenTo (Mx.v_val _),
    ENNReal.ofReal_eq_ofReal_iff (mul_nonneg θ.2.le (exc_nonneg ..)) (sub_nonneg.2 (Mx.lenTo_le θ.2.le _)), Mx.val_sub, Mx.val_mul] at this
  have := θ.2; field_simp; linarith

theorem rk_eq (h : IsProj X e) : rk X = Fintype.card ι - Mx.lenTo 1 e := by simpa [Spec.rk_eq] using h.excess_reduction_eq_card_sub (θ := 1) bot

end IsProj

omit [Fintype ι]

variable (X Y)

@[simp] theorem excess_reduction_perm (g) : exc (red θ (perm g X)) (red θ (perm g Y)) = exc (red θ X) (red θ Y) := by
  have := Fintype.ofFinite ι
  obtain ⟨e, h⟩ := exists_isProj X
  obtain ⟨f, k⟩ := exists_isProj Y
  rw [h.excess_reduction_eq_card_sub k, (h.perm g).excess_reduction_eq_card_sub (k.perm g), ← Mx.lenTo_copy (a := e - f * e) g]
  congr 3; ext; simp [mul_apply, smul_sub, Finset.smul_sum]

@[simp] theorem dist_red_perm (g) : dist (red θ (perm g X)) (red θ (perm g Y)) = dist (red θ X) (red θ Y) := by simp [dist_eq_excess_add_excess]

theorem excess_reduction_mono (l : θ ≤ θ') : exc (red θ X) (red θ Y) ≤ exc (red θ' X) (red θ' Y) := by
  have := Fintype.ofFinite ι
  obtain ⟨e, h⟩ := exists_isProj X
  obtain ⟨f, k⟩ := exists_isProj Y
  rw [h.excess_reduction_eq_card_sub k, h.excess_reduction_eq_card_sub k, sub_le_sub_iff_left]
  simpa [Mx.lenTo_of_nonpos, neg_div] using (Mx.concaveOn_lenTo (e - f * e)).neg.secant_mono (a := 0) Set.self_mem_Ici θ.2.le θ'.2.le θ.2.ne' θ'.2.ne' l

theorem loss_anti (l : θ ≤ θ') : (red θ').loss X Y ≤ (red θ).loss X Y := by
  simp only [Spec.loss_eq_exc_sub_exc]; linarith [excess_reduction_mono X Y l]

theorem exc_red_ran_eq_lenQuot_div {e : E} (h : 0 ≤ v e) (i : e * e = e) (Y : (lin E).Sub Unit) : exc (red θ (ran e)) (red θ Y) = lenQuot θ Y e / θ := by
  have k {e : E} (h : 0 ≤ v e) (i : e * e = e) : IsProj (ran e) (diagonal fun _ => e) :=
    ⟨by simpa, by simp [mem_ran, mulVec_diagonal], fun m => let ⟨c, m⟩ := mem_ran.1 m; funext fun () => by rw [mulVec_diagonal, m, ← mul_assoc, i]⟩
  obtain ⟨f, h', i', rfl⟩ := exists_int_idem Y
  rw [(k h i).excess_reduction_eq_card_sub (k h' i'), (projAlong_one_sub h' i').lenQuot θ.2.le]; simp [sub_mul, sub_div, θ.2.ne']

end FormsAsCovers.Blur.Contact
