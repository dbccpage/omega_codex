import Gln.GaussianModel.SteinbergForms.Descent.Complexes.EulerCharacteristic

noncomputable section
namespace SteinbergForms.Descent
open GaussianFoundations Lin.Sub Cx

variable {Ω Ω' : Lin} {J I : Type} [Preorder J] [DecidableEq I]

namespace Shadow
variable {A E Q : Cx Ω J} (f : A.Hom E) (g : E.Hom Q) (n : ℤ) (j : J)

def image : Ω.Sub E.ι := (A.cycles n j).map f.mat ⊔ E.bounds n j

def kernel : Ω.Sub A.ι := A.cycles n j ⊓ (E.bounds n j).comap f.mat

theorem rk_push [Ranked Ω] {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : Ω.Sub ι) (Y) : rk (X.map f ⊔ Y) + rk (X ⊓ Y.comap f) = rk X + rk Y := by
  have a := rk_exact f (X ⊓ Y.comap f)
  rw [map_inf_comap, inf_assoc, inf_eq_right.2 (comap_mono f bot_le)] at a
  linarith [rk_exact f X, rk_sup_add_inf (X.map f) Y]

theorem rank_add_le [Ranked Ω] : f.rank n j + g.rank n j ≤ E.h n j + (g.comp f).rank n j := by
  have a := excess_triangle₄ ((E.cycles n j).map g.mat) ((image f n j).map g.mat) (Q.bounds n j)
  have b := excess_map_le₃ g.mat (E.cycles n j) (image f n j)
  have c : exc ((image f n j).map g.mat) (Q.bounds n j) ≤ (g.comp f).rank n j := by
    grw [image, Lin.Sub.map_sup, excess_sup_le₂, excess_eq_zero₂.2 (g.map_bounds n j), add_zero, map_map]; rfl
  rw [excess_of_ge₂ (b := image f n j) (sup_le (f.map_cycles n j) (E.bounds_le n j))] at b
  rw [f.rank_eq_sup, h_eq, ← image, Hom.rank]; linarith

end Shadow

namespace Test
open Shadow
variable (T : Test Ω I) {A E Q : Cx Ω (Finset I)} (f : A.Hom E) (g : E.Hom Q) (n : ℤ) (S : Finset I)

variable {T n S} in
theorem mem_act_iff {x} : x ∈ (T.act E).sub n S ↔
    (∀ i, (fun a => x (i, a)) ∈ T.sub) ∧ ∀ a, (fun i => x (i, a)) ∈ E.sub (n - T.deg a) (S \ T.coins ∪ T.corner a) := by simp

theorem sign_smul_sign {M : Type} [AddCommGroup M] (a) (x : M) : T.sign a • T.sign a • x = x := T.amb.sign_sign a x

theorem sign_mem {x} (h : x ∈ T.sub) : (fun a => T.sign a • x a) ∈ T.sub := T.oper.graded (j := ∅) (fun n _ => n.negOnePow) h

def signs (ι : Type) : Mat (ι × T.κ) (ι × T.κ) := .of fun x p => T.sign p.2 • x p

def actShift (E : Cx Ω (Finset I)) (m : ℤ) : (T.act (E.shift m)).Iso ((T.act E).shift m) where
  mat := T.signs _
  inv := T.signs _
  left x := by simp [signs, sign_smul_sign]
  right x := by simp [signs, sign_smul_sign]
  comm x := by ext p; simp [signs, app_smul, T.d_sign]; abel
  mem {n S x} h := by
    rw [mem_act_iff] at h
    simpa [signs] using ⟨fun i => T.sign_mem (h.1 i), fun a => add_sub_right_comm n m _ ▸ zsmul_mem (h.2 a) (T.sign a)⟩
  inv_mem {n S x} h := by
    replace h := mem_act_iff.1 h
    simpa [signs] using ⟨fun i => T.sign_mem (h.1 i), fun a => add_sub_right_comm n m _ ▸ zsmul_mem (h.2 a) (T.sign a)⟩

theorem kernel_inr : kernel (T.actHom f.inr) n S = image (T.actHom f) n S := by
  refine le_antisymm (fun x m => ?_) (sup_le (map_le_iff.2 fun x m => ⟨(T.actHom f).map_cycles n S ⟨x, m, rfl⟩, ?_⟩) (Hom.bounds_le_inf ..))
  · obtain ⟨y, m, e⟩ := mem_bounds.1 (mem_comap.1 m.2)
    rw [mem_act_iff] at m
    have l i a := congrFun e (.inl i, a)
    have r i a := congrFun e (.inr i, a)
    simp [actHom] at l r
    refine mem_sup.2 ⟨_, ⟨fun p => T.sign p.2 • y (.inl p.1, p.2), mem_cycles.2 ⟨mem_act_iff.2 ⟨fun i => T.sign_mem (m.1 (.inl i)), fun a => ?_⟩, ?_⟩, rfl⟩,
      _, ⟨fun p => y (.inr p.1, p.2), mem_act_iff.2 ⟨fun i => m.1 (.inr i), fun a => (mem_prod.1 (m.2 a)).2⟩, rfl⟩, ?_⟩
    · convert zsmul_mem (mem_prod.1 (m.2 a)).1 (T.sign a) using 2; ring
    · ext ⟨i, a⟩; simp [app_smul, T.d_sign, ← neg_add_eq_zero.1 (l i a)]
    · ext ⟨i, a⟩; simp [actHom, app_smul, ← r, add_assoc]
  obtain ⟨m, z⟩ := mem_cycles.1 m
  rw [mem_act_iff] at m
  refine mem_comap.2 (mem_bounds.2 ⟨fun p => p.1.elim (fun i => T.sign p.2 • x (i, p.2)) fun _ => 0,
    mem_act_iff.2 ⟨Sum.forall.2 ⟨fun i => T.sign_mem (m.1 i), fun _ => zero_mem _⟩, fun a => mem_prod.2 ⟨?_, zero_mem _⟩⟩, ?_⟩)
  · convert zsmul_mem (m.2 a) (T.sign a) using 2; ring; rfl
  ext ⟨i | i, a⟩
  · have := congrFun z (i, a)
    simp at this; simp [actHom, app_smul, T.d_sign, ← neg_eq_of_add_eq_zero_right this]
  · simp [actHom, app_smul, ← Pi.zero_def, sign_smul_sign]

theorem image_ofFibre : image (T.actHom f.ofFibre) n S = kernel (T.actHom f) n S := by
  refine le_antisymm (sup_le (map_le_iff.2 fun x m => ⟨(T.actHom f.ofFibre).map_cycles n S ⟨x, m, rfl⟩, ?_⟩) (Hom.bounds_le_inf ..)) fun x ⟨c, m⟩ => ?_
  · obtain ⟨m, z⟩ := mem_cycles.1 m
    rw [mem_act_iff] at m
    refine mem_comap.2 (mem_bounds.2 ⟨fun p => -(T.sign p.2 • x (.inr p.1, p.2)), mem_act_iff.2 ⟨fun i => neg_mem (T.sign_mem (m.1 (.inr i))), fun a => ?_⟩, ?_⟩)
    · convert neg_mem (zsmul_mem (mem_prod.1 (m.2 a)).2 (T.sign a)) using 2; ring
    ext ⟨i, a⟩
    have := congrFun z (.inr i, a)
    simp at this
    simp [actHom, ← Pi.neg_def, app_smul, T.d_sign, ← neg_eq_of_add_eq_zero_right this, sign_smul_sign]
  obtain ⟨y, m, e⟩ := mem_bounds.1 (mem_comap.1 m)
  obtain ⟨c, z⟩ := mem_cycles.1 c
  rw [mem_act_iff] at m c
  refine SetLike.le_def.1 le_sup_left ⟨fun p => p.1.elim (fun i => x (i, p.2)) fun i => -(T.sign p.2 • y (i, p.2)), mem_cycles.2
    ⟨mem_act_iff.2 ⟨Sum.forall.2 ⟨c.1, fun i => neg_mem (T.sign_mem (m.1 i))⟩, fun a => mem_prod.2 ⟨by simpa using c.2 a, ?_⟩⟩, ?_⟩, by simp [actHom]⟩
  · convert neg_mem (zsmul_mem (m.2 a) (T.sign a)) using 2; ring; rfl
  ext ⟨i | i, a⟩
  · simpa using congrFun z (i, a)
  have := congrFun e (i, a)
  simp [actHom] at this
  simp [← Pi.neg_def, app_smul, T.d_sign, ← this, sign_smul_sign]

theorem actHom_comp_app {M : Type} [AddCommGroup M] (x : A.ι × T.κ → M) :
    (T.actHom (g.comp f)).mat.app x = (T.actHom g).mat.app ((T.actHom f).mat.app x) := by simp [actHom]

theorem sub_act_map (φ : GaussianFoundations.Hom Ω Ω') (E : Cx Ω (Finset I)) : ((T.map φ).act (E.map φ)).sub n S = φ ((T.act E).sub n S) := by simp

theorem act_mem {P : Class Ω} (t : P T.sub) (e : ∀ n, ∀ R ⊆ T.coins, P (E.sub n (S \ T.coins ∪ R))) (n) : P ((T.act E).sub n S) :=
  P.inf (P.right t) (P.inter fun a => P.comap (e _ _ (T.corner_subset a)))

variable [Ranked Ω]

theorem h_act_shift (E : Cx Ω (Finset I)) (m) : (T.act (E.shift m)).h n S = (T.act E).h (n + m) S := by
  rw [(T.actShift E m).isQuasi.h_eq, h_shift]

theorem h_act_cone : (T.act f.cone).h n S =
    (T.act E).h n S - (T.actHom f).rank n S + ((T.act A).h (n + 1) S - (T.actHom f).rank (n + 1) S) := by
  rw [(T.coneIso f).isQuasi.h_eq, Hom.h_cone]

theorem rank_act_inr : (T.actHom f.inr).rank n S = (T.act E).h n S - (T.actHom f).rank n S := by
  rw [Hom.rank_eq_inf, ← kernel, kernel_inr, Hom.rank_eq_sup, h_eq, image]; ring

theorem rank_act_ofFibre : (T.actHom f.ofFibre).rank n S = (T.act A).h n S - (T.actHom f).rank n S := by
  rw [Hom.rank_eq_sup, ← image, image_ofFibre, Hom.rank_eq_inf, h_eq, kernel]; ring

theorem rank_act_comp : (T.actHom (g.comp f)).rank n S = ((T.actHom g).comp (T.actHom f)).rank n S := by
  unfold Hom.rank; congr 1; ext; exact exists_congr fun x => by rw [T.actHom_comp_app, Hom.comp_mat, Mat.comp_app]

end Test
end SteinbergForms.Descent
